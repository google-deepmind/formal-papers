module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison

/-!
# $\gamma$-Radonifying and Iterated $\gamma$-Radonifying Operators

Banach ideal $\gamma(H, Y)$ of $\gamma$-radonifying operators from a real Hilbert space $H$ into
a real Banach space $Y$, and iterated spaces $\gamma^i(H, Y)$ for all $i \in \mathbb{N}$.

## Main declarations

- `ContinuousLinearMap.gammaENorm`, `gammaOperatorGauge`: extended $\gamma$-radonifying gauge,
  ideal bounds, finite-rank evaluation, and Hilbert--Schmidt coincidence.
- `TauCeti.GammaRadonifyingOp`: Banach space $\gamma(H, Y)$, `toContinuousLinearMapL`, `rankOne`,
  `finiteRankSubmodule`, `compLeft`/`compRight`, and `equivHilbertSchmidt`.
- `TauCeti.IteratedGammaRadonifying`: recursive Banach spaces $\gamma^i(H, Y)$,
  `toContinuousMultilinearMap`, `pureTensor` with exact cross-norm, density, and witnesses.

## References

* Filippo de Feo, *$L^p_μ$-Normed Spaces of Bounded Multilinear Operator*, arXiv:2610.19151
  (2026) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

/-! ### Auxiliary Gaussian second-moment lemmas -/
section GaussianSecondMomentAux
open TauCeti
variable {ι Y Z : Type*} [Fintype ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma gaussianSecondMoment_comp_le (A : Y →L[ℝ] Z) (x : ι → Y) :
    gaussianSecondMoment (fun i ↦ A (x i)) ≤ ‖A‖ * gaussianSecondMoment x := by
  apply (sq_le_sq₀ (gaussianSecondMoment_nonneg _)
    (mul_nonneg (norm_nonneg A) (gaussianSecondMoment_nonneg _))).1
  rw [mul_pow, gaussianSecondMoment_sq, gaussianSecondMoment_sq, ← integral_const_mul]
  refine integral_mono (integrable_norm_sq_gaussianSum _)
    ((integrable_norm_sq_gaussianSum x).const_mul _) fun g ↦ ?_
  rw [show (∑ i, g i • A (x i)) = A (∑ i, g i • x i) by simp [map_sum], ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

private lemma integral_mul_coord_stdGaussian {n : ℕ} (i j : Fin n) :
    ∫ g : EuclideanSpace ℝ (Fin n), g i * g j
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = if i = j then 1 else 0 := by
  have hcov := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    IsGaussian.memLp_two_id (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [covarianceBilin_stdGaussian,
    show ∫ x : EuclideanSpace ℝ (Fin n), id x ∂stdGaussian _ = 0 from integral_id_stdGaussian]
    at hcov
  simp only [sub_zero, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
    one_mul] at hcov
  rw [← hcov]; change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j _⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; by_cases h : i = j <;> simp [h]

private lemma gaussianSecondMoment_single {n : ℕ} (a : Fin n) (y : Y) :
    gaussianSecondMoment (fun j : Fin n ↦ if j = a then y else 0) = ‖y‖ := by
  apply (sq_eq_sq₀ (gaussianSecondMoment_nonneg _) (norm_nonneg y)).1
  rw [gaussianSecondMoment_sq]
  simp_rw [show ∀ g : EuclideanSpace ℝ (Fin n),
    ‖∑ j : Fin n, g j • (if j = a then y else (0 : Y))‖ ^ 2 = (g a) ^ 2 * ‖y‖ ^ 2 by
    intro g; rw [Finset.sum_eq_single a]
    · simp [norm_smul, Real.norm_eq_abs, mul_pow]
    · intro j _ hja; simp [hja]
    · intro h; exact (h (Finset.mem_univ a)).elim]
  rw [integral_mul_const, show (∫ g : EuclideanSpace ℝ (Fin n), g a ^ 2
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))) = 1 by
    simpa [sq] using integral_mul_coord_stdGaussian a a, one_mul]

private lemma gaussianSecondMoment_fin_one (y : Y) :
    gaussianSecondMoment (fun _ : Fin 1 ↦ y) = ‖y‖ := by
  simp

private lemma gaussianSecondMoment_hilbert_sq {n : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (y : Fin n → K) :
    gaussianSecondMoment y ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := by
  rw [gaussianSecondMoment_sq]
  simp_rw [show ∀ g : EuclideanSpace ℝ (Fin n),
      ‖∑ i : Fin n, g i • y i‖ ^ 2 = ∑ i, ∑ j, (g i * g j) * ⟪y i, y j⟫_ℝ by
    intro g; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring]
  have hint (i j : Fin n) :
      Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ (g i * g j) * ⟪y i, y j⟫_ℝ)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id)).mul_const _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_mul_const, integral_mul_coord_stdGaussian]; simp

private lemma continuous_gaussianSecondMoment_comp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (e : Fin n → H) :
    Continuous (fun T : H →L[ℝ] Y ↦ gaussianSecondMoment (fun i ↦ T (e i))) := by
  have hsum (s : Finset (Fin n)) (x : Fin n → Y) :
      gaussianSecondMoment (fun j ↦ if j ∈ s then x j else 0) ≤ ∑ i ∈ s, ‖x i‖ := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
      exact (gaussianSecondMoment_zero (ι := Fin n) (Y := Y)).le
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, show (fun j ↦ if j ∈ insert a s then x j else 0) =
        (fun j ↦ if j = a then x a else 0) + (fun j ↦ if j ∈ s then x j else 0) by
        ext j; by_cases hja : j = a <;> simp [hja, ha]]
      exact (gaussianSecondMoment_add_le _ _).trans (by rw [gaussianSecondMoment_single]; linarith)
  refine (LipschitzWith.of_dist_le_mul (K := ∑ i : Fin n, ‖e i‖₊) fun A B ↦ ?_).continuous
  have hsub (U V : H →L[ℝ] Y) :
      gaussianSecondMoment (fun i ↦ U (e i)) - gaussianSecondMoment (fun i ↦ V (e i)) ≤
        (∑ i : Fin n, ‖e i‖) * ‖U - V‖ := by
    have hle := gaussianSecondMoment_add_le (fun i ↦ V (e i)) (fun i ↦ (U - V) (e i))
    have hadd : (fun i ↦ V (e i)) + (fun i ↦ (U - V) (e i)) = fun i ↦ U (e i) := by ext; simp
    have h0 : gaussianSecondMoment (fun i ↦ (U - V) (e i)) ≤ ∑ i, ‖(U - V) (e i)‖ := by
      simpa using hsum Finset.univ (fun i ↦ (U - V) (e i))
    have h1 : ∑ i, ‖(U - V) (e i)‖ ≤ (∑ i, ‖e i‖) * ‖U - V‖ := by
      rw [mul_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (U - V).le_opNorm _
    rw [hadd] at hle; linarith
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_sum, abs_le]; simp only [coe_nnNorm]
  exact ⟨by have hBA := hsub B A; rw [norm_sub_rev] at hBA; linarith, hsub A B⟩

end GaussianSecondMomentAux

/-! ### The extended $\gamma$-radonifying gauge on bounded operators -/
namespace ContinuousLinearMap

section GammaENorm
open TauCeti
variable {H H' Y Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The extended $\gamma$-radonifying gauge of $T : H \to_L Y$, defined as the supremum of Gaussian
second moments of $(T e_0, \dots, T e_{N-1})$ over finite orthonormal families $e$ in $H$. -/
def gammaENorm (T : H →L[ℝ] Y) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (e : Fin N → H) (_ : Orthonormal ℝ e),
    ENNReal.ofReal (gaussianSecondMoment (fun n ↦ T (e n)))

/-- Definitional expansion of `ContinuousLinearMap.gammaENorm`. -/
theorem gammaENorm_def (T : H →L[ℝ] Y) :
    T.gammaENorm = ⨆ (N : ℕ) (e : Fin N → H) (_ : Orthonormal ℝ e),
      ENNReal.ofReal (gaussianSecondMoment (fun n ↦ T (e n))) := (rfl)

/-- Every finite orthonormal family bounds the $\gamma$-gauge from below. -/
theorem ofReal_gaussianSecondMoment_le_gammaENorm (T : H →L[ℝ] Y) {N : ℕ}
    {e : Fin N → H} (he : Orthonormal ℝ e) :
    ENNReal.ofReal (gaussianSecondMoment (fun n ↦ T (e n))) ≤ T.gammaENorm :=
  le_iSup_of_le N (le_iSup_of_le e (le_iSup_of_le he le_rfl))

/-- Characterization of an upper bound on `ContinuousLinearMap.gammaENorm`. -/
theorem gammaENorm_le_iff {T : H →L[ℝ] Y} {c : ℝ≥0∞} :
    T.gammaENorm ≤ c ↔ ∀ (N : ℕ) (e : Fin N → H), Orthonormal ℝ e →
      ENNReal.ofReal (gaussianSecondMoment (fun n ↦ T (e n))) ≤ c := by
  simp only [gammaENorm_def, iSup_le_iff]

@[simp] theorem gammaENorm_zero : (0 : H →L[ℝ] Y).gammaENorm = 0 :=
  le_antisymm (gammaENorm_le_iff.2 fun N _ _ ↦ by
    rw [show (fun n : Fin N ↦ (0 : H →L[ℝ] Y) _) = (0 : Fin N → Y) from rfl,
      gaussianSecondMoment_zero, ENNReal.ofReal_zero]) bot_le

/-- Subadditivity of the extended $\gamma$-radonifying gauge. -/
theorem gammaENorm_add_le (S T : H →L[ℝ] Y) :
    (S + T).gammaENorm ≤ S.gammaENorm + T.gammaENorm :=
  gammaENorm_le_iff.2 fun _ _ he ↦
    (ENNReal.ofReal_le_ofReal (gaussianSecondMoment_add_le _ _)).trans <|
      (ENNReal.ofReal_add (gaussianSecondMoment_nonneg _)
        (gaussianSecondMoment_nonneg _)).trans_le <|
        add_le_add (S.ofReal_gaussianSecondMoment_le_gammaENorm he)
          (T.ofReal_gaussianSecondMoment_le_gammaENorm he)

/-- Absolute homogeneity of the extended $\gamma$-radonifying gauge. -/
@[simp] theorem gammaENorm_smul (c : ℝ) (T : H →L[ℝ] Y) :
    (c • T).gammaENorm = ‖c‖ₑ * T.gammaENorm := by
  simp only [gammaENorm_def]
  have hterm (N : ℕ) (e : Fin N → H) :
      ENNReal.ofReal (gaussianSecondMoment (fun n ↦ (c • T) (e n))) =
        ‖c‖ₑ * ENNReal.ofReal (gaussianSecondMoment (fun n ↦ T (e n))) := by
    rw [show (fun n ↦ (c • T) (e n)) = fun n ↦ c • T (e n) from rfl,
      gaussianSecondMoment_smul, ENNReal.ofReal_mul (abs_nonneg c),
      ← Real.norm_eq_abs, ofReal_norm]
  simp_rw [hterm, ← ENNReal.mul_iSup]

/-- The extended $\gamma$-radonifying gauge is invariant under negation. -/
@[simp] theorem gammaENorm_neg (T : H →L[ℝ] Y) : (-T).gammaENorm = T.gammaENorm := by
  simpa using gammaENorm_smul (-1 : ℝ) T

private lemma orthonormal_unit_fin_one {h : H} (hh : h ≠ 0) :
    Orthonormal ℝ (fun _ : Fin 1 ↦ ‖h‖⁻¹ • h) := by
  rw [orthonormal_iff_ite]; intro i j; have hij : i = j := Subsingleton.elim i j; subst hij
  simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hh).ne']

/-- The extended $\gamma$-radonifying gauge dominates the extended operator norm. -/
theorem enorm_le_gammaENorm (T : H →L[ℝ] Y) : ‖T‖ₑ ≤ T.gammaENorm := by
  refine T.opENorm_le_bound fun h ↦ ?_
  by_cases hh : h = 0
  · simp [hh]
  · have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
    have hle := T.ofReal_gaussianSecondMoment_le_gammaENorm (orthonormal_unit_fin_one hh)
    rw [gaussianSecondMoment_fin_one, map_smul, norm_smul, norm_inv, norm_norm,
      ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos,
      ofReal_norm, ofReal_norm] at hle
    calc ‖T h‖ₑ = ‖h‖ₑ * (‖h‖ₑ⁻¹ * ‖T h‖ₑ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (eNorm_ne_zero.2 hh) eNorm_ne_top, one_mul]
      _ ≤ ‖h‖ₑ * T.gammaENorm := by gcongr
      _ = T.gammaENorm * ‖h‖ₑ := mul_comm _ _

/-- The extended $\gamma$-radonifying gauge vanishes if and only if the operator is zero. -/
@[simp] theorem gammaENorm_eq_zero_iff (T : H →L[ℝ] Y) : T.gammaENorm = 0 ↔ T = 0 :=
  ⟨fun h ↦ T.opENorm_eq_zero_iff.mp (le_antisymm (h ▸ T.enorm_le_gammaENorm) bot_le),
    fun h ↦ h ▸ gammaENorm_zero⟩

/-- The extended $\gamma$-radonifying gauge is lower semicontinuous for the operator-norm
topology. -/
theorem lowerSemicontinuous_gammaENorm :
    LowerSemicontinuous (gammaENorm : (H →L[ℝ] Y) → ℝ≥0∞) :=
  lowerSemicontinuous_iSup fun _ ↦ lowerSemicontinuous_iSup fun e ↦
    lowerSemicontinuous_iSup fun _ ↦
      (ENNReal.continuous_ofReal.comp (continuous_gaussianSecondMoment_comp e)).lowerSemicontinuous

/-- Left ideal inequality: $\|A \circ T\|_\gamma \le \|A\| \cdot \|T\|_\gamma$. -/
theorem gammaENorm_comp_left_le (A : Y →L[ℝ] Z) (T : H →L[ℝ] Y) :
    (A ∘L T).gammaENorm ≤ ‖A‖ₑ * T.gammaENorm :=
  gammaENorm_le_iff.2 fun _ _ he ↦
    (ENNReal.ofReal_le_ofReal (gaussianSecondMoment_comp_le A _)).trans <| by
      rw [ENNReal.ofReal_mul (norm_nonneg A), ofReal_norm]
      gcongr; exact T.ofReal_gaussianSecondMoment_le_gammaENorm he

private lemma orthonormal_coe_basis {V : Submodule ℝ H} {ι : Type*} [Fintype ι]
    (bV : OrthonormalBasis ι ℝ V) : Orthonormal ℝ (fun k ↦ (bV k : H)) := by
  classical
  rw [orthonormal_iff_ite]; intro i j; simpa using orthonormal_iff_ite.1 bV.orthonormal i j

/-- Right ideal inequality: $\|T \circ B\|_\gamma \le \|T\|_\gamma \cdot \|B\|$. -/
theorem gammaENorm_comp_right_le [CompleteSpace H] [CompleteSpace H']
    (T : H →L[ℝ] Y) (B : H' →L[ℝ] H) :
    (T ∘L B).gammaENorm ≤ T.gammaENorm * ‖B‖ₑ := by
  refine gammaENorm_le_iff.2 fun N e he ↦ ?_
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range (fun n : Fin N ↦ B (e n)))
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let bV := stdOrthonormalBasis ℝ V
  have hcomp : gaussianSecondMoment (fun n ↦ T (B (e n))) ≤
      gaussianSecondMoment (fun k ↦ ‖B‖ • T (bV k : H)) :=
    gaussianSecondMoment_le_of_weakTwo_le _ _ fun f ↦ by
      let u : H := (InnerProductSpace.toDual ℝ H).symm (f ∘L T)
      let uV : V := V.orthogonalProjectionOnto u
      have hu (x : H) : f (T x) = ⟪u, x⟫_ℝ := by simp [u]
      have hproj (v : V) : ⟪u, (v : H)⟫_ℝ = ⟪uV, v⟫_ℝ := by simp [uV]
      calc ∑ n : Fin N, |f (T (B (e n)))| ^ 2
          = ∑ n : Fin N, ‖⟪B.adjoint (uV : H), e n⟫_ℝ‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [hu (B (e n)), hproj ⟨B (e n), Submodule.subset_span ⟨n, rfl⟩⟩,
                Submodule.coe_inner, ← adjoint_inner_left, Real.norm_eq_abs]
        _ ≤ ‖B.adjoint (uV : H)‖ ^ 2 := by
            simpa [real_inner_comm] using he.sum_inner_products_le (B.adjoint (uV : H))
        _ ≤ ‖B‖ ^ 2 * ‖uV‖ ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _) (B.adjoint.le_opNorm _) 2).trans_eq
              (by rw [mul_pow, adjoint.norm_map B]; rfl)
        _ = ‖B‖ ^ 2 * ∑ k : Fin (Module.finrank ℝ V), |f (T (bV k : H))| ^ 2 := by
            rw [← bV.sum_sq_norm_inner_right uV]; exact congrArg (‖B‖ ^ 2 * ·)
              (Finset.sum_congr rfl fun k _ ↦ by
                rw [hu (bV k : H), hproj (bV k), real_inner_comm, Real.norm_eq_abs])
        _ = ∑ k : Fin (Module.finrank ℝ V), |f (‖B‖ • T (bV k : H))| ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (norm_nonneg B), mul_pow]
  rw [gaussianSecondMoment_smul, abs_of_nonneg (norm_nonneg B), mul_comm] at hcomp
  refine (ENNReal.ofReal_le_ofReal hcomp).trans ?_
  rw [ENNReal.ofReal_mul (gaussianSecondMoment_nonneg _), ofReal_norm]
  gcongr; exact T.ofReal_gaussianSecondMoment_le_gammaENorm (orthonormal_coe_basis bV)

/-- Two-sided ideal inequality:
$\|A \circ T \circ B\|_\gamma \le \|A\| \cdot \|T\|_\gamma \cdot \|B\|$. -/
theorem gammaENorm_comp_comp_le [CompleteSpace H] [CompleteSpace H']
    (A : Y →L[ℝ] Z) (T : H →L[ℝ] Y) (B : H' →L[ℝ] H) :
    (A ∘L T ∘L B).gammaENorm ≤ ‖A‖ₑ * T.gammaENorm * ‖B‖ₑ :=
  (gammaENorm_comp_left_le A (T ∘L B)).trans <|
    (mul_le_mul_right (gammaENorm_comp_right_le T B) _).trans_eq (mul_assoc _ _ _).symm

/-- If $T : H \to_L Y$ vanishes on the orthogonal complement of the span of a finite orthonormal
family $b$, then its $\gamma$-radonifying gauge is attained exactly on $b$. -/
theorem gammaENorm_eq_of_orthonormal_span [CompleteSpace H]
    (T : H →L[ℝ] Y) {M : ℕ} {b : Fin M → H} (hb : Orthonormal ℝ b)
    (hker : ∀ x ∈ (Submodule.span ℝ (Set.range b))ᗮ, T x = 0) :
    T.gammaENorm = ENNReal.ofReal (gaussianSecondMoment (fun m ↦ T (b m))) := by
  refine le_antisymm (gammaENorm_le_iff.2 fun N e he ↦ ENNReal.ofReal_le_ofReal
    (gaussianSecondMoment_le_of_weakTwo_le _ _ fun f ↦ ?_))
    (T.ofReal_gaussianSecondMoment_le_gammaENorm hb)
  let u : H := (InnerProductSpace.toDual ℝ H).symm (f ∘L T)
  have hu (x : H) : f (T x) = ⟪u, x⟫_ℝ := by simp [u]
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hu_mem : u ∈ V := by
    rw [← V.orthogonal_orthogonal]; intro x hx
    rw [real_inner_comm, ← hu x, hker x hx, map_zero]
  let bV : OrthonormalBasis (Fin M) ℝ V := OrthonormalBasis.mkOfOrthogonalEqBot
    (v := fun m ↦ (⟨b m, Submodule.subset_span ⟨m, rfl⟩⟩ : V))
    (by rw [orthonormal_iff_ite]; intro i j; simpa using orthonormal_iff_ite.1 hb i j)
    ((Submodule.eq_bot_iff _).2 fun ⟨v, hv⟩ hvperp ↦ Subtype.ext <| inner_self_eq_zero.1 <|
      Submodule.span_induction (p := fun w _ ↦ ⟪v, w⟫_ℝ = 0)
        (by rintro _ ⟨m, rfl⟩; simpa [real_inner_comm] using
          hvperp ⟨b m, Submodule.subset_span ⟨m, rfl⟩⟩ (Submodule.subset_span ⟨m, rfl⟩))
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv)
  have hparseval : ∑ m : Fin M, ‖⟪bV m, (⟨u, hu_mem⟩ : V)⟫_ℝ‖ ^ 2 = ‖u‖ ^ 2 :=
    bV.sum_sq_norm_inner_right ⟨u, hu_mem⟩
  calc ∑ n : Fin N, |f (T (e n))| ^ 2
      = ∑ n : Fin N, ‖⟪e n, u⟫_ℝ‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ by
          rw [hu (e n), real_inner_comm, Real.norm_eq_abs]
    _ ≤ ‖u‖ ^ 2 := he.sum_inner_products_le u
    _ = ∑ m : Fin M, |f (T (b m))| ^ 2 := by
        rw [← hparseval]; exact Finset.sum_congr rfl fun m _ ↦ by
          rw [Real.norm_eq_abs, Submodule.coe_inner,
            show (bV m : H) = b m by simp [bV], real_inner_comm, hu (b m)]

/-- The extended $\gamma$-radonifying gauge of $x \mapsto \langle h, x \rangle y$ equals
$\|h\| \cdot \|y\|$. -/
@[simp] theorem gammaENorm_smulRight_innerSL [CompleteSpace H] (h : H) (y : Y) :
    ((innerSL ℝ h).smulRight y).gammaENorm = ‖h‖ₑ * ‖y‖ₑ := by
  by_cases hh : h = 0
  · subst hh; rw [show (innerSL ℝ (0 : H)).smulRight y = 0 by ext; simp, gammaENorm_zero]; simp
  · have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
    let u : H := ‖h‖⁻¹ • h
    rw [gammaENorm_eq_of_orthonormal_span _
      (show Orthonormal ℝ (fun _ : Fin 1 ↦ u) from orthonormal_unit_fin_one hh) fun x hx ↦ by
        have hhx : ⟪h, x⟫_ℝ = 0 := by
          rw [show h = ‖h‖ • u by simp [u, smul_smul, hpos.ne'],
            real_inner_smul_left, hx u (Submodule.subset_span ⟨0, rfl⟩), mul_zero]
        simp [hhx]]
    have hval : ((innerSL ℝ h).smulRight y) u = ‖h‖ • y := by
      change ⟪h, ‖h‖⁻¹ • h⟫_ℝ • y = ‖h‖ • y
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; congr 1; field_simp [hpos.ne']
    simp only [hval, gaussianSecondMoment_fin_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg h), ENNReal.ofReal_mul (norm_nonneg h), ofReal_norm]

/-- Every bounded operator with finite-dimensional range has finite $\gamma$-radonifying gauge. -/
theorem gammaENorm_lt_top_of_finiteDimensional_range [CompleteSpace H]
    (T : H →L[ℝ] Y) (hfin : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) :
    T.gammaENorm < ∞ := by
  let K : Submodule ℝ H := LinearMap.ker T.toLinearMap
  have : CompleteSpace K := (isClosed_eq T.continuous continuous_const).completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have : FiniteDimensional ℝ Kᗮ := FiniteDimensional.of_injective
    (LinearMap.codRestrict (LinearMap.range T.toLinearMap) (T.toLinearMap.comp Kᗮ.subtype)
      fun x ↦ ⟨x.val, rfl⟩)
    fun x y hxy ↦ Subtype.ext <| sub_eq_zero.1 <| inner_self_eq_zero.1 <|
      Submodule.inner_right_of_mem_orthogonal
        (by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
          show T x.val = T y.val from congrArg Subtype.val hxy, sub_self])
        (Submodule.sub_mem _ x.property y.property)
  let bV := stdOrthonormalBasis ℝ Kᗮ
  have hspan : Submodule.span ℝ (Set.range fun m ↦ (bV m : H)) = Kᗮ := by
    rw [show (Set.range fun m ↦ (bV m : H)) = Kᗮ.subtype '' Set.range bV.toBasis by ext; simp,
      ← Submodule.map_span, bV.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [T.gammaENorm_eq_of_orthonormal_span (orthonormal_coe_basis bV) fun x hx ↦ by
    rwa [hspan, K.orthogonal_orthogonal] at hx]
  exact ENNReal.ofReal_lt_top
end GammaENorm

section GammaOperatorGauge
variable (H Y : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The extended $\gamma$-radonifying gauge packaged as a `TauCeti.OperatorGauge`. -/
def gammaOperatorGauge : TauCeti.OperatorGauge ℝ H Y where
  toFun := gammaENorm; map_add_le' := gammaENorm_add_le
  map_smul' := gammaENorm_smul; enorm_le' := enorm_le_gammaENorm

@[simp] theorem gammaOperatorGauge_apply (T : H →L[ℝ] Y) :
    gammaOperatorGauge H Y T = T.gammaENorm := (rfl)

/-- When the target is complete, the full finite-$\gamma$-gauge carrier is a Banach space. -/
instance completeSpace_gammaOperatorGauge_carrier [CompleteSpace Y] :
    CompleteSpace (gammaOperatorGauge H Y).Carrier :=
  TauCeti.OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous lowerSemicontinuous_gammaENorm
end GammaOperatorGauge

/-! ### Coincidence with the Hilbert--Schmidt gauge for Hilbert targets -/
section HilbertTarget
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- For a real Hilbert target $K$, the extended $\gamma$-radonifying gauge coincides with the
Hilbert--Schmidt gauge of `TauCeti.OperatorIdealFamily.hilbertSchmidt`. -/
theorem gammaENorm_eq_hilbertSchmidt (T : H →L[ℝ] K) :
    T.gammaENorm = (TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).gauge T := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis ℝ K
  have hrpow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt T b]
  refine le_antisymm (gammaENorm_le_iff.2 fun N e he ↦ ?_) ?_
  · rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), hrpow, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (TauCeti.gaussianSecondMoment_nonneg _) 2,
      gaussianSecondMoment_hilbert_sq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ← T.hilbertSchmidtEnergy_adjoint b c, ContinuousLinearMap.hilbertSchmidtEnergy_def]
    calc ∑ n : Fin N, ENNReal.ofReal (‖T (e n)‖ ^ 2)
        = ∑ n : Fin N, ∑' j : κ, ‖⟪c j, T (e n)⟫_ℝ‖ₑ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ← c.tsum_eNorm_inner_sq]
      _ = ∑' j : κ, ∑ n : Fin N, ‖⟪c j, T (e n)⟫_ℝ‖ₑ ^ 2 :=
            (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ ≤ ∑' j : κ, ‖T.adjoint (c j)‖ₑ ^ 2 := _root_.tsum_le_tsum fun j ↦ by
            have h1 : ∑ n : Fin N, ‖⟪c j, T (e n)⟫_ℝ‖ₑ ^ 2 =
                ENNReal.ofReal (∑ n : Fin N, ‖⟪e n, T.adjoint (c j)⟫_ℝ‖ ^ 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
              exact Finset.sum_congr rfl fun n _ ↦ by
                rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ← adjoint_inner_left,
                  real_inner_comm]
            rw [h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
            exact ENNReal.ofReal_le_ofReal (he.sum_inner_products_le _)
  · rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), hrpow, ENNReal.rpow_two,
      ContinuousLinearMap.hilbertSchmidtEnergy_def, _root_.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let eqv : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let e : Fin s.card → H := fun n ↦ b (eqv n).val
    have he : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [e, ← Subtype.ext_iff, eqv.apply_eq_iff_eq] using
        orthonormal_iff_ite.1 b.orthonormal (eqv i).val (eqv j).val
    calc ∑ i ∈ s, ‖T (b i)‖ₑ ^ 2
        = ENNReal.ofReal (TauCeti.gaussianSecondMoment (fun n ↦ T (e n))) ^ 2 := by
            rw [← ENNReal.ofReal_pow (TauCeti.gaussianSecondMoment_nonneg _) 2,
              gaussianSecondMoment_hilbert_sq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
              ← Finset.sum_coe_sort s (fun i ↦ ‖T (b i)‖ₑ ^ 2),
              ← Equiv.sum_comp eqv (fun i : s ↦ ‖T (b i.val)‖ₑ ^ 2)]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
      _ ≤ T.gammaENorm ^ 2 :=
            pow_le_pow_left₀ zero_le (T.ofReal_gaussianSecondMoment_le_gammaENorm he) 2
end HilbertTarget
end ContinuousLinearMap

/-! ### The Banach space $\gamma(H, Y)$ of $\gamma$-radonifying operators -/
namespace TauCeti
section GammaCarrierDef
variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Rank-one operator $x \mapsto \langle h, x \rangle y$ in `(gammaOperatorGauge H Y).Carrier`. -/
def gammaCarrierRankOne (h : H) (y : Y) :
    (ContinuousLinearMap.gammaOperatorGauge H Y).Carrier :=
  ⟨(innerSL ℝ h).smulRight y, by
    rw [OperatorGauge.mem_finiteSubmodule, ContinuousLinearMap.gammaOperatorGauge_apply,
      ContinuousLinearMap.gammaENorm_smulRight_innerSL]
    exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top⟩

@[simp] theorem gammaCarrierRankOne_toContinuousLinearMap (h : H) (y : Y) :
    (gammaCarrierRankOne h y).toContinuousLinearMap = (innerSL ℝ h).smulRight y := (rfl)
variable (H Y)
/-- The finite-rank submodule inside `(gammaOperatorGauge H Y).Carrier`. -/
def gammaFiniteRankSubmodule :
    Submodule ℝ (ContinuousLinearMap.gammaOperatorGauge H Y).Carrier :=
  Submodule.span ℝ (Set.range fun p : H × Y ↦ gammaCarrierRankOne p.1 p.2)

/-- The space $\gamma(H, Y)$ of $\gamma$-radonifying operators, defined as the topological closure
of the finite-rank operators inside `(gammaOperatorGauge H Y).Carrier`. -/
abbrev GammaRadonifyingOp : Type _ := ↥(gammaFiniteRankSubmodule H Y).topologicalClosure
end GammaCarrierDef

namespace GammaRadonifyingOp
section Basic
variable {H H' Y Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Normed additive commutative group structure on $\gamma(H, Y)$ inherited from the closed
submodule of `(gammaOperatorGauge H Y).Carrier`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (GammaRadonifyingOp H Y) :=
  (gammaFiniteRankSubmodule H Y).topologicalClosure.normedAddCommGroup

/-- Real normed space structure on $\gamma(H, Y)$ inherited from the closed submodule of
`(gammaOperatorGauge H Y).Carrier`. -/
instance instNormedSpace : NormedSpace ℝ (GammaRadonifyingOp H Y) :=
  (gammaFiniteRankSubmodule H Y).topologicalClosure.normedSpace

/-- When $Y$ is a Banach space, $\gamma(H, Y)$ is a Banach space. -/
instance [CompleteSpace Y] : CompleteSpace (GammaRadonifyingOp H Y) :=
  (gammaFiniteRankSubmodule H Y).isClosed_topologicalClosure.completeSpace_coe

/-- The underlying bounded linear operator $H \to_L Y$ of a $\gamma$-radonifying operator. -/
def toContinuousLinearMap (T : GammaRadonifyingOp H Y) : H →L[ℝ] Y := T.val.toContinuousLinearMap

/-- Definitional expansion of `GammaRadonifyingOp.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_def (T : GammaRadonifyingOp H Y) :
    T.toContinuousLinearMap = T.val.toContinuousLinearMap := (rfl)

@[ext] theorem ext {S T : GammaRadonifyingOp H Y}
    (h : S.toContinuousLinearMap = T.toContinuousLinearMap) : S = T :=
  Subtype.ext (OperatorGauge.Carrier.ext h)

/-- The forgetful map $\gamma(H, Y) \to (H \to_L Y)$ is injective. -/
theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : GammaRadonifyingOp H Y → H →L[ℝ] Y) :=
  fun _ _ ↦ ext

@[simp] theorem toContinuousLinearMap_zero :
    (0 : GammaRadonifyingOp H Y).toContinuousLinearMap = 0 := (rfl)

@[simp] theorem toContinuousLinearMap_add (S T : GammaRadonifyingOp H Y) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := (rfl)

@[simp] theorem toContinuousLinearMap_neg (T : GammaRadonifyingOp H Y) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := (rfl)

@[simp] theorem toContinuousLinearMap_sub (S T : GammaRadonifyingOp H Y) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := (rfl)

@[simp] theorem toContinuousLinearMap_smul (c : ℝ) (T : GammaRadonifyingOp H Y) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := (rfl)

/-- The norm on $\gamma(H, Y)$ equals the real value of the extended $\gamma$-gauge. -/
theorem norm_eq_toReal_gammaENorm (T : GammaRadonifyingOp H Y) :
    ‖T‖ = T.toContinuousLinearMap.gammaENorm.toReal := OperatorGauge.Carrier.norm_def T.val

/-- The extended norm on $\gamma(H, Y)$ equals the extended $\gamma$-gauge. -/
@[simp] theorem enorm_eq_gammaENorm (T : GammaRadonifyingOp H Y) :
    ‖T‖ₑ = T.toContinuousLinearMap.gammaENorm := OperatorGauge.Carrier.enorm_eq_gauge T.val

/-- The operator norm is dominated by the $\gamma$-radonifying norm. -/
theorem norm_toContinuousLinearMap_le (T : GammaRadonifyingOp H Y) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ :=
  OperatorGauge.Carrier.norm_toContinuousLinearMap_le T.val

variable (H Y) in
/-- The canonical contractive inclusion $\gamma(H, Y) \hookrightarrow (H \to_L Y)$. -/
def toContinuousLinearMapL : GammaRadonifyingOp H Y →L[ℝ] H →L[ℝ] Y :=
  (OperatorGauge.Carrier.toContinuousLinearMapL (ContinuousLinearMap.gammaOperatorGauge H Y)).comp
    (gammaFiniteRankSubmodule H Y).topologicalClosure.subtypeL

@[simp] theorem toContinuousLinearMapL_apply (T : GammaRadonifyingOp H Y) :
    toContinuousLinearMapL H Y T = T.toContinuousLinearMap :=
  OperatorGauge.Carrier.toContinuousLinearMapL_apply T.val

/-- The canonical inclusion $\gamma(H, Y) \hookrightarrow (H \to_L Y)$ is a contraction. -/
theorem norm_toContinuousLinearMapL_le : ‖toContinuousLinearMapL H Y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa using norm_toContinuousLinearMap_le T

/-- Rank-one operator $h \otimes y \in \gamma(H, Y)$, $x \mapsto \langle h, x \rangle y$. -/
def rankOne (h : H) (y : Y) : GammaRadonifyingOp H Y :=
  ⟨gammaCarrierRankOne h y,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(h, y), rfl⟩)⟩

@[simp] theorem toContinuousLinearMap_rankOne (h : H) (y : Y) :
    (rankOne h y).toContinuousLinearMap = (innerSL ℝ h).smulRight y := (rfl)

@[simp] theorem rankOne_zero_left (y : Y) : rankOne (0 : H) y = 0 := by ext x; simp

@[simp] theorem rankOne_zero_right (h : H) : rankOne h (0 : Y) = 0 := by ext x; simp

@[simp] theorem rankOne_add_left (h₁ h₂ : H) (y : Y) :
    rankOne (h₁ + h₂) y = rankOne h₁ y + rankOne h₂ y := by ext x; simp [add_smul]

@[simp] theorem rankOne_add_right (h : H) (y₁ y₂ : Y) :
    rankOne h (y₁ + y₂) = rankOne h y₁ + rankOne h y₂ := by ext x; simp [smul_add]

@[simp] theorem rankOne_smul_left (c : ℝ) (h : H) (y : Y) :
    rankOne (c • h) y = c • rankOne h y := by ext x; simp [mul_smul]

@[simp] theorem rankOne_smul_right (c : ℝ) (h : H) (y : Y) :
    rankOne h (c • y) = c • rankOne h y := by
  ext x; change ⟪h, x⟫_ℝ • (c • y) = c • (⟪h, x⟫_ℝ • y); exact smul_comm _ _ _

/-- Exact cross-norm identity: $\|h \otimes y\|_{\gamma(H, Y)} = \|h\| \cdot \|y\|$. -/
theorem norm_rankOne (h : H) (y : Y) : ‖rankOne h y‖ = ‖h‖ * ‖y‖ := by
  rw [norm_eq_toReal_gammaENorm, toContinuousLinearMap_rankOne,
    ContinuousLinearMap.gammaENorm_smulRight_innerSL, ENNReal.toReal_mul, toReal_eNorm,
    toReal_eNorm]

variable (H Y) in
/-- The finite-rank submodule (span of rank-one operators $h \otimes y$) inside $\gamma(H, Y)$. -/
def finiteRankSubmodule : Submodule ℝ (GammaRadonifyingOp H Y) :=
  Submodule.span ℝ (Set.range fun p : H × Y ↦ rankOne p.1 p.2)

/-- Definitional expansion of `GammaRadonifyingOp.finiteRankSubmodule`. -/
theorem finiteRankSubmodule_def :
    finiteRankSubmodule H Y = Submodule.span ℝ (Set.range fun p : H × Y ↦ rankOne p.1 p.2) := by
  rfl

/-- Every rank-one operator `rankOne h y` belongs to `finiteRankSubmodule H Y`. -/
theorem rankOne_mem_finiteRankSubmodule (h : H) (y : Y) :
    rankOne h y ∈ finiteRankSubmodule H Y := by
  exact Submodule.subset_span ⟨(h, y), rfl⟩

/-- The finite-rank submodule is dense in $\gamma(H, Y)$. -/
theorem dense_finiteRankSubmodule :
    Dense (finiteRankSubmodule H Y : Set (GammaRadonifyingOp H Y)) := by
  rw [Metric.dense_iff]; intro T ε hε
  obtain ⟨S, hS, hdist⟩ := Metric.mem_closure_iff.1 T.property ε hε
  refine ⟨⟨S, Submodule.le_topologicalClosure _ hS⟩,
    by rwa [Metric.mem_ball, dist_comm], ?_⟩
  exact Submodule.span_induction (p := fun x hx ↦
      (⟨x, Submodule.le_topologicalClosure _ hx⟩ : GammaRadonifyingOp H Y) ∈
        finiteRankSubmodule H Y)
    (by rintro _ ⟨⟨h, y⟩, rfl⟩; exact Submodule.subset_span ⟨(h, y), rfl⟩)
    (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
    (fun c _ _ ↦ Submodule.smul_mem _ c) hS

private def mkIdealComp (f : (H →L[ℝ] Y) →ₗ[ℝ] H' →L[ℝ] Z) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ T : H →L[ℝ] Y, (f T).gammaENorm ≤ ENNReal.ofReal C * T.gammaENorm)
    (hrank : ∀ h y, ∃ h' z, f ((innerSL ℝ h).smulRight y) = (innerSL ℝ h').smulRight z)
    (T : GammaRadonifyingOp H Y) : GammaRadonifyingOp H' Z :=
  let L : (ContinuousLinearMap.gammaOperatorGauge H Y).Carrier →L[ℝ]
      (ContinuousLinearMap.gammaOperatorGauge H' Z).Carrier :=
    LinearMap.mkContinuous
      { toFun := fun S ↦ ⟨f S.toContinuousLinearMap, by
          rw [OperatorGauge.mem_finiteSubmodule, ContinuousLinearMap.gammaOperatorGauge_apply]
          exact (hbound _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.gauge_lt_top)⟩
        map_add' := fun _ _ ↦ OperatorGauge.Carrier.ext (map_add f _ _)
        map_smul' := fun _ _ ↦ OperatorGauge.Carrier.ext (map_smul f _ _) }
      C (fun S ↦ by
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg S)), ENNReal.ofReal_mul hC,
          ofReal_norm, ofReal_norm, OperatorGauge.Carrier.enorm_eq_gauge,
          OperatorGauge.Carrier.enorm_eq_gauge]; exact hbound S.toContinuousLinearMap)
  ⟨L T.val, by
    have himg : (gammaFiniteRankSubmodule H Y).map L.toLinearMap ≤
        gammaFiniteRankSubmodule H' Z := by
      rw [gammaFiniteRankSubmodule, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨h, y⟩, rfl⟩, rfl⟩; obtain ⟨h', z, heq⟩ := hrank h y
      change L (gammaCarrierRankOne h y) ∈ gammaFiniteRankSubmodule H' Z
      rw [show L (gammaCarrierRankOne h y) = gammaCarrierRankOne h' z from
        OperatorGauge.Carrier.ext heq]
      exact Submodule.subset_span ⟨(h', z), rfl⟩
    exact (closure_minimal (himg.trans subset_closure)
      (gammaFiniteRankSubmodule H' Z).isClosed_topologicalClosure)
      (image_closure_subset_closure_image L.continuous ⟨T.val, T.property, rfl⟩)⟩

/-- Left ideal composition $T \mapsto A \circ T$ on $\gamma(H, Y)$. -/
def compLeft (A : Y →L[ℝ] Z) (T : GammaRadonifyingOp H Y) : GammaRadonifyingOp H Z :=
  mkIdealComp { toFun := (A.comp ·), map_add' := A.comp_add, map_smul' := A.comp_smul }
    ‖A‖ (norm_nonneg A) (fun S ↦ by rw [ofReal_norm]; exact A.gammaENorm_comp_left_le S)
    (fun h y ↦ ⟨h, A y, by ext x; simp⟩) T

@[simp] theorem toContinuousLinearMap_compLeft (A : Y →L[ℝ] Z) (T : GammaRadonifyingOp H Y) :
    (compLeft A T).toContinuousLinearMap = A ∘L T.toContinuousLinearMap := (rfl)

private lemma norm_le_mul_of_gammaENorm {T : GammaRadonifyingOp H' Z} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : T.toContinuousLinearMap.gammaENorm ≤ ENNReal.ofReal a * ENNReal.ofReal b) :
    ‖T‖ ≤ a * b := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hb), ENNReal.ofReal_mul ha, ofReal_norm,
    enorm_eq_gammaENorm]; exact h

/-- Left ideal norm bound: $\|A \circ T\|_{\gamma(H, Z)} \le \|A\| \cdot \|T\|_{\gamma(H, Y)}$. -/
theorem norm_compLeft_le (A : Y →L[ℝ] Z) (T : GammaRadonifyingOp H Y) :
    ‖compLeft A T‖ ≤ ‖A‖ * ‖T‖ :=
  norm_le_mul_of_gammaENorm (norm_nonneg A) (norm_nonneg T) (by
    rw [ofReal_norm, ofReal_norm, enorm_eq_gammaENorm]; exact A.gammaENorm_comp_left_le _)

/-- Right ideal composition $T \mapsto T \circ B$ on $\gamma(H, Y)$. -/
def compRight (T : GammaRadonifyingOp H Y) (B : H' →L[ℝ] H) : GammaRadonifyingOp H' Y :=
  mkIdealComp { toFun := (·.comp B), map_add' := fun _ _ ↦ ContinuousLinearMap.add_comp _ _ B
                map_smul' := fun _ _ ↦ ContinuousLinearMap.smul_comp _ _ B }
    ‖B‖ (norm_nonneg B)
    (fun S ↦ by rw [ofReal_norm, mul_comm]; exact S.gammaENorm_comp_right_le B)
    (fun h y ↦ ⟨B.adjoint h, y, by ext x; simp [ContinuousLinearMap.adjoint_inner_left]⟩) T

@[simp] theorem toContinuousLinearMap_compRight (T : GammaRadonifyingOp H Y) (B : H' →L[ℝ] H) :
    (compRight T B).toContinuousLinearMap = T.toContinuousLinearMap ∘L B := (rfl)

/-- Right ideal norm bound: $\|T \circ B\|_{\gamma(H', Y)} \le \|T\|_{\gamma(H, Y)} \cdot \|B\|$. -/
theorem norm_compRight_le (T : GammaRadonifyingOp H Y) (B : H' →L[ℝ] H) :
    ‖compRight T B‖ ≤ ‖T‖ * ‖B‖ :=
  norm_le_mul_of_gammaENorm (norm_nonneg T) (norm_nonneg B) (by
    rw [ofReal_norm, ofReal_norm, enorm_eq_gammaENorm]
    exact T.toContinuousLinearMap.gammaENorm_comp_right_le B)
end Basic

section HilbertEquiv
variable (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private lemma mem_closure_finiteRank_hilbert
    (S : (ContinuousLinearMap.gammaOperatorGauge H K).Carrier) :
    S ∈ (gammaFiniteRankSubmodule H K).topologicalClosure := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨f, hf, -⟩ := b.existsUnique_columnOperator_eq fun htop ↦ by
    have hlt := S.gauge_lt_top
    rw [ContinuousLinearMap.gammaOperatorGauge_apply,
      ContinuousLinearMap.gammaENorm_eq_hilbertSchmidt,
      OperatorIdealFamily.gauge_hilbertSchmidt _ b, htop,
      ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have hcol (g : ℓ²(ι, K)) : (b.columnOperator g).gammaENorm = ‖g‖ₑ := by
    rw [ContinuousLinearMap.gammaENorm_eq_hilbertSchmidt,
      OperatorIdealFamily.gauge_hilbertSchmidt _ b, b.hilbertSchmidtEnergy_columnOperator,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one]
  let Φ : ℓ²(ι, K) →L[ℝ] (ContinuousLinearMap.gammaOperatorGauge H K).Carrier :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨b.columnOperator g, by
          rw [OperatorGauge.mem_finiteSubmodule, ContinuousLinearMap.gammaOperatorGauge_apply,
            hcol]; exact eNorm_lt_top⟩
        map_add' := fun _ _ ↦ OperatorGauge.Carrier.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ OperatorGauge.Carrier.ext (map_smul _ _ _) }
      1 (fun g ↦ by
        rw [one_mul]; change ‖(⟨b.columnOperator g, _⟩ :
          (ContinuousLinearMap.gammaOperatorGauge H K).Carrier)‖ ≤ ‖g‖
        rw [OperatorGauge.Carrier.norm_def, ContinuousLinearMap.gammaOperatorGauge_apply, hcol,
          toReal_eNorm])
  rw [show S = Φ f from OperatorGauge.Carrier.ext hf.symm]
  refine mem_closure_of_tendsto ((lp.hasSum_single ENNReal.ofNat_ne_top f).mapL Φ)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ ?_)
  rw [show Φ (lp.single 2 i (f i)) = gammaCarrierRankOne (b i) (f i) from
    OperatorGauge.Carrier.ext (b.columnOperator_single i (f i))]
  exact Submodule.subset_span ⟨(b i, f i), rfl⟩

/-- For a real Hilbert target $K$, $\gamma(H, K)$ is linearly isometrically equivalent to the
Hilbert--Schmidt carrier `((OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H K).Carrier`. -/
def equivHilbertSchmidt :
    GammaRadonifyingOp H K ≃ₗᵢ[ℝ]
      ((OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H K).Carrier where
  toFun T := ⟨T.toContinuousLinearMap, by
    rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
      ← ContinuousLinearMap.gammaENorm_eq_hilbertSchmidt]; exact T.val.gauge_lt_top⟩
  invFun S := ⟨⟨S.toContinuousLinearMap, by
    rw [OperatorGauge.mem_finiteSubmodule, ContinuousLinearMap.gammaOperatorGauge_apply,
      ContinuousLinearMap.gammaENorm_eq_hilbertSchmidt, ← OperatorIdealFamily.operatorGauge_apply]
    exact S.gauge_lt_top⟩, mem_closure_finiteRank_hilbert H K _⟩
  map_add' _ _ := OperatorGauge.Carrier.ext rfl; map_smul' _ _ := OperatorGauge.Carrier.ext rfl
  left_inv _ := ext rfl; right_inv _ := OperatorGauge.Carrier.ext rfl
  norm_map' T := by
    change ‖(⟨T.toContinuousLinearMap, _⟩ :
      ((OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H K).Carrier)‖ = ‖T‖
    rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      ← ContinuousLinearMap.gammaENorm_eq_hilbertSchmidt, ← norm_eq_toReal_gammaENorm]
variable {H K}
@[simp] theorem equivHilbertSchmidt_apply_toContinuousLinearMap (T : GammaRadonifyingOp H K) :
    (equivHilbertSchmidt H K T).toContinuousLinearMap = T.toContinuousLinearMap := (rfl)

@[simp] theorem equivHilbertSchmidt_symm_apply_toContinuousLinearMap
    (S : ((OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H K).Carrier) :
    ((equivHilbertSchmidt H K).symm S).toContinuousLinearMap = S.toContinuousLinearMap := (rfl)
end HilbertEquiv
end GammaRadonifyingOp

/-! ### Iterated $\gamma$-radonifying spaces $\gamma^i(H, Y)$ -/
section Iterated
universe u
variable (H Y : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Auxiliary inductive carrier bundling $\gamma^i(H, Y)$ with its normed space structures. -/
@[expose] def iteratedGammaSpace :
    ℕ → Σ (E : Type u) (_ : NormedAddCommGroup E), NormedSpace ℝ E
  | 0 => ⟨Y, inferInstance, inferInstance⟩
  | i + 1 =>
    let prev := iteratedGammaSpace i; let _ := prev.2.1; let _ := prev.2.2
    ⟨GammaRadonifyingOp H prev.1, inferInstance, inferInstance⟩

/-- The iterated $\gamma$-radonifying spaces $\gamma^i(H, Y)$ defined recursively by
$\gamma^0(H, Y) = Y$ and $\gamma^{i+1}(H, Y) = \gamma(H, \gamma^i(H, Y))$. -/
@[expose] def IteratedGammaRadonifying (i : ℕ) : Type u := (iteratedGammaSpace H Y i).1

namespace IteratedGammaRadonifying
instance instNormedAddCommGroup (i : ℕ) :
    NormedAddCommGroup (IteratedGammaRadonifying H Y i) := (iteratedGammaSpace H Y i).2.1

instance instNormedSpace (i : ℕ) :
    NormedSpace ℝ (IteratedGammaRadonifying H Y i) := (iteratedGammaSpace H Y i).2.2

instance instCompleteSpace [CompleteSpace Y] :
    ∀ i : ℕ, CompleteSpace (IteratedGammaRadonifying H Y i)
  | 0 => show CompleteSpace Y from inferInstance
  | i + 1 => by
    have _ := instCompleteSpace i
    change CompleteSpace (GammaRadonifyingOp H (IteratedGammaRadonifying H Y i)); infer_instance

/-- Equivalence between `IteratedGammaRadonifying H Y 0` and `Y`. -/
def zeroEquiv : IteratedGammaRadonifying H Y 0 ≃ₗᵢ[ℝ] Y := LinearIsometryEquiv.refl ℝ Y

/-- Equivalence between `IteratedGammaRadonifying H Y (i + 1)` and
`GammaRadonifyingOp H (IteratedGammaRadonifying H Y i)`. -/
def succEquiv (i : ℕ) :
    IteratedGammaRadonifying H Y (i + 1) ≃ₗᵢ[ℝ]
      GammaRadonifyingOp H (IteratedGammaRadonifying H Y i) := LinearIsometryEquiv.refl ℝ _

/-- The canonical contractive inclusion $\gamma^i(H, Y) \hookrightarrow \mathcal{L}^i(H, Y)$. -/
def toContinuousMultilinearMap :
    ∀ i : ℕ, IteratedGammaRadonifying H Y i →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ H) Y
  | 0 =>
    (LinearMap.mkContinuous
      { toFun := fun y ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ H) y
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      1 (fun _ ↦ by simp)).comp (zeroEquiv H Y).toLinearIsometry.toContinuousLinearMap
  | i + 1 =>
    let uncurry := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (i + 1) ↦ H) Y).symm.toLinearIsometry.toContinuousLinearMap
    let post := ContinuousLinearMap.compL ℝ H (IteratedGammaRadonifying H Y i)
      (ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ H) Y) (toContinuousMultilinearMap i)
    uncurry.comp (post.comp ((GammaRadonifyingOp.toContinuousLinearMapL H
      (IteratedGammaRadonifying H Y i)).comp
      (succEquiv H Y i).toLinearIsometry.toContinuousLinearMap))
variable {H Y}
@[simp] theorem toContinuousMultilinearMap_zero_apply (y : IteratedGammaRadonifying H Y 0)
    (m : Fin 0 → H) : toContinuousMultilinearMap H Y 0 y m = zeroEquiv H Y y := by
  simp [toContinuousMultilinearMap]

@[simp] theorem toContinuousMultilinearMap_succ_apply {i : ℕ}
    (T : IteratedGammaRadonifying H Y (i + 1)) (m : Fin (i + 1) → H) :
    toContinuousMultilinearMap H Y (i + 1) T m =
      toContinuousMultilinearMap H Y i ((succEquiv H Y i T).toContinuousLinearMap (m 0))
        (Fin.tail m) := by
  simp [toContinuousMultilinearMap, GammaRadonifyingOp.toContinuousLinearMapL_apply]

/-- The canonical inclusion $\gamma^i(H, Y) \hookrightarrow \mathcal{L}^i(H, Y)$ is a
contraction. -/
theorem norm_toContinuousMultilinearMap_le :
    ∀ (i : ℕ) (T : IteratedGammaRadonifying H Y i),
      ‖toContinuousMultilinearMap H Y i T‖ ≤ ‖T‖
  | 0, y => by
    simp only [toContinuousMultilinearMap, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMultilinearMap.norm_constOfIsEmpty, (zeroEquiv H Y).norm_map, le_refl]
  | i + 1, T => by
    have hi : ‖toContinuousMultilinearMap H Y i‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using norm_toContinuousMultilinearMap_le i z
    calc ‖toContinuousMultilinearMap H Y (i + 1) T‖
        = ‖(toContinuousMultilinearMap H Y i).comp
            (succEquiv H Y i T).toContinuousLinearMap‖ := by
          simp only [toContinuousMultilinearMap, ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            GammaRadonifyingOp.toContinuousLinearMapL_apply, ContinuousLinearMap.compL_apply,
            LinearIsometryEquiv.norm_map]
      _ ≤ ‖toContinuousMultilinearMap H Y i‖ *
            ‖(succEquiv H Y i T).toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖succEquiv H Y i T‖ :=
          mul_le_mul hi (GammaRadonifyingOp.norm_toContinuousLinearMap_le _)
            (norm_nonneg _) zero_le_one
      _ = ‖T‖ := by rw [one_mul, (succEquiv H Y i).norm_map]

/-- The canonical inclusion $\gamma^i(H, Y) \hookrightarrow \mathcal{L}^i(H, Y)$ is injective. -/
theorem toContinuousMultilinearMap_injective :
    ∀ i : ℕ, Function.Injective (toContinuousMultilinearMap H Y i)
  | 0 => fun _ _ h ↦ (zeroEquiv H Y).injective (by
      simpa [toContinuousMultilinearMap_zero_apply] using congrArg (fun f ↦ f Fin.elim0) h)
  | i + 1 => fun _ _ h ↦ (succEquiv H Y i).injective <| GammaRadonifyingOp.ext <| by
      ext x; apply toContinuousMultilinearMap_injective i; ext m
      simpa [toContinuousMultilinearMap_succ_apply, Fin.cons_zero, Fin.tail_cons] using
        congrArg (fun f ↦ f (Fin.cons x m)) h

/-- Pure rank-one tensor $h_0 \otimes \cdots \otimes h_{i-1} \otimes y \in \gamma^i(H, Y)$. -/
def pureTensor : ∀ {i : ℕ}, (Fin i → H) → Y → IteratedGammaRadonifying H Y i
  | 0, _, y => (zeroEquiv H Y).symm y
  | _ + 1, h, y =>
    (succEquiv H Y _).symm (GammaRadonifyingOp.rankOne (h 0) (pureTensor (Fin.tail h) y))

@[simp] theorem pureTensor_zero (h : Fin 0 → H) (y : Y) :
    zeroEquiv H Y (pureTensor h y) = y := (rfl)

@[simp] theorem pureTensor_succ {i : ℕ} (h : Fin (i + 1) → H) (y : Y) :
    succEquiv H Y i (pureTensor h y) =
      GammaRadonifyingOp.rankOne (h 0) (pureTensor (Fin.tail h) y) := (rfl)

/-- Action of a pure tensor as a continuous multilinear map:
$(h_0 \otimes \cdots \otimes h_{i-1} \otimes y)(k) = (\prod_t \langle h_t, k_t \rangle) y$. -/
@[simp] theorem toContinuousMultilinearMap_pureTensor :
    ∀ {i : ℕ} (h : Fin i → H) (y : Y) (k : Fin i → H),
      toContinuousMultilinearMap H Y i (pureTensor h y) k =
        (∏ t : Fin i, ⟪h t, k t⟫_ℝ) • y
  | 0, _, _, _ => by simp
  | i + 1, h, y, k => by
    rw [toContinuousMultilinearMap_succ_apply, pureTensor_succ,
      GammaRadonifyingOp.toContinuousLinearMap_rankOne, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul, smul_apply,
      toContinuousMultilinearMap_pureTensor (Fin.tail h) y (Fin.tail k), smul_smul,
      Fin.prod_univ_succ]; rfl

/-- Exact cross-norm identity:
$\|h_0 \otimes \cdots \otimes h_{i-1} \otimes y\|_{\gamma^i(H, Y)} = (\prod_t \|h_t\|) \|y\|$. -/
@[simp] theorem norm_pureTensor :
    ∀ {i : ℕ} (h : Fin i → H) (y : Y),
      ‖pureTensor h y‖ = (∏ t : Fin i, ‖h t‖) * ‖y‖
  | 0, _, _ => by rw [← (zeroEquiv H Y).norm_map]; simp
  | i + 1, h, y => by
    rw [← (succEquiv H Y i).norm_map, pureTensor_succ, GammaRadonifyingOp.norm_rankOne,
      norm_pureTensor (Fin.tail h) y, Fin.prod_univ_succ, mul_assoc]; rfl

/-- The linear span of the pure tensors $h_0 \otimes \cdots \otimes h_{i-1} \otimes y$ is dense
in $\gamma^i(H, Y)$ for every $i \in \mathbb{N}$. -/
theorem dense_span_pureTensor :
    ∀ i : ℕ,
      Dense (Submodule.span ℝ (Set.range fun p : (Fin i → H) × Y ↦ pureTensor p.1 p.2) :
        Set (IteratedGammaRadonifying H Y i))
  | 0 => by
    have htop : Submodule.span ℝ
        (Set.range fun p : (Fin 0 → H) × Y ↦ pureTensor p.1 p.2) = ⊤ :=
      eq_top_iff.2 fun y _ ↦ Submodule.subset_span ⟨(Fin.elim0, zeroEquiv H Y y), rfl⟩
    rw [htop]; exact dense_univ
  | i + 1 => by
    set S_i := Submodule.span ℝ (Set.range fun p : (Fin i → H) × Y ↦ pureTensor p.1 p.2)
    set S_succ :=
      Submodule.span ℝ (Set.range fun p : (Fin (i + 1) → H) × Y ↦ pureTensor p.1 p.2)
    have hrank (h : H) (z : IteratedGammaRadonifying H Y i) :
        (succEquiv H Y i).symm (GammaRadonifyingOp.rankOne h z) ∈ S_succ.topologicalClosure := by
      let ψ : IteratedGammaRadonifying H Y i →L[ℝ] IteratedGammaRadonifying H Y (i + 1) :=
        LinearMap.mkContinuous
          { toFun := fun w ↦ (succEquiv H Y i).symm (GammaRadonifyingOp.rankOne h w)
            map_add' := fun _ _ ↦ by rw [GammaRadonifyingOp.rankOne_add_right, map_add]
            map_smul' := fun _ _ ↦ by rw [GammaRadonifyingOp.rankOne_smul_right, map_smul]; rfl }
          ‖h‖ fun _ ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map,
              GammaRadonifyingOp.norm_rankOne, le_refl]
      have himg : S_i.map ψ.toLinearMap ≤ S_succ := by
        rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨⟨g, y⟩, rfl⟩, rfl⟩
        change ψ (pureTensor g y) ∈ S_succ
        rw [show ψ (pureTensor g y) = pureTensor (Fin.cons h g) y from
          (succEquiv H Y i).injective (by simp [ψ, pureTensor_succ])]
        exact Submodule.subset_span ⟨(Fin.cons h g, y), rfl⟩
      exact (closure_minimal (himg.trans subset_closure) S_succ.isClosed_topologicalClosure)
        (image_closure_subset_closure_image ψ.continuous ⟨z, dense_span_pureTensor i z, rfl⟩)
    have hfin : (GammaRadonifyingOp.finiteRankSubmodule H (IteratedGammaRadonifying H Y i)).map
        (succEquiv H Y i).symm.toLinearMap ≤ S_succ.topologicalClosure := by
      rw [GammaRadonifyingOp.finiteRankSubmodule, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨h, z⟩, rfl⟩, rfl⟩; exact hrank h z
    intro T; exact closure_minimal hfin S_succ.isClosed_topologicalClosure (by
      simpa using image_closure_subset_closure_image (succEquiv H Y i).symm.continuous
        ⟨succEquiv H Y i T, GammaRadonifyingOp.dense_finiteRankSubmodule _, by simp⟩)

/-- For fixed $y \in Y$, the pure-tensor map $(h_0, \ldots, h_{i-1}) \mapsto
h_0 \otimes \cdots \otimes h_{i-1} \otimes y$ is a continuous $\mathbb{R}$-multilinear map
into $\gamma^i(H, Y)$ of operator norm at most $\|y\|$. -/
def pureTensorMultilinear {i : ℕ} (y : Y) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ H) (IteratedGammaRadonifying H Y i) :=
  MultilinearMap.mkContinuous
    { toFun := fun k ↦ pureTensor k y
      map_update_add' := fun k j u v ↦ by
        apply toContinuousMultilinearMap_injective i
        ext m
        simp only [map_add, add_apply, toContinuousMultilinearMap_pureTensor]
        rw [← add_smul]
        congr 1
        have hupd : ∀ w : H,
            (fun t : Fin i ↦ ⟪Function.update k j w t, m t⟫_ℝ) =
              Function.update (fun t : Fin i ↦ ⟪k t, m t⟫_ℝ) j ⟪w, m j⟫_ℝ := fun w ↦ by
          ext t; by_cases htj : t = j <;> simp [htj]
        rw [hupd (u + v), hupd u, hupd v, Finset.prod_update_of_mem (Finset.mem_univ j),
          Finset.prod_update_of_mem (Finset.mem_univ j),
          Finset.prod_update_of_mem (Finset.mem_univ j), inner_add_left, add_mul]
      map_update_smul' := fun k j c u ↦ by
        apply toContinuousMultilinearMap_injective i
        ext m
        simp only [map_smul, smul_apply, toContinuousMultilinearMap_pureTensor]
        rw [smul_smul]
        congr 1
        have hupd : ∀ w : H,
            (fun t : Fin i ↦ ⟪Function.update k j w t, m t⟫_ℝ) =
              Function.update (fun t : Fin i ↦ ⟪k t, m t⟫_ℝ) j ⟪w, m j⟫_ℝ := fun w ↦ by
          ext t; by_cases htj : t = j <;> simp [htj]
        rw [hupd (c • u), hupd u, Finset.prod_update_of_mem (Finset.mem_univ j),
          Finset.prod_update_of_mem (Finset.mem_univ j), real_inner_smul_left, mul_assoc,
          RingHom.id_apply] }
    ‖y‖ fun k ↦ by
      simp only [MultilinearMap.coe_mk, norm_pureTensor, mul_comm ‖y‖, le_rfl]

@[simp, grind =]
theorem pureTensorMultilinear_apply {i : ℕ} (y : Y) (k : Fin i → H) :
    pureTensorMultilinear y k = pureTensor k y := by rfl

/-- The multilinear operator norm of `pureTensorMultilinear y` is at most $\|y\|$. -/
theorem norm_pureTensorMultilinear_le {i : ℕ} (y : Y) :
    ‖pureTensorMultilinear (H := H) (i := i) y‖ ≤ ‖y‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

/-- For fixed $y \in Y$, the pure-tensor map
$k \mapsto k_0 \otimes \cdots \otimes k_{i-1} \otimes y$ is continuous from $H^i$ into
$\gamma^i(H, Y)$. -/
theorem continuous_pureTensor_left {i : ℕ} (y : Y) :
    Continuous (fun k : Fin i → H ↦ pureTensor k y) := by
  exact (pureTensorMultilinear (H := H) (i := i) y).cont

/-- Non-vacuity witness at order $1$: unit pure tensor in $\gamma^1(\mathbb{R}, \mathbb{R})$. -/
theorem norm_pureTensor_real_one :
    ‖pureTensor (H := ℝ) (Y := ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) (1 : ℝ)‖ = 1 := by simp

/-- Non-vacuity witness at order $2$: unit pure tensor in $\gamma^2(\mathbb{R}, \mathbb{R})$. -/
theorem norm_pureTensor_real_two :
    ‖pureTensor (H := ℝ) (Y := ℝ) (fun _ : Fin 2 ↦ (1 : ℝ)) (1 : ℝ)‖ = 1 := by simp
end IteratedGammaRadonifying
end Iterated
end TauCeti

/-! ### Operator-level non-vacuity witnesses -/
namespace ContinuousLinearMap
/-- Positive non-vacuity witness: the identity on `ℝ` has $\gamma$-radonifying gauge $1$. -/
theorem gammaENorm_id_real : (ContinuousLinearMap.id ℝ ℝ).gammaENorm = 1 := by
  rw [show ContinuousLinearMap.id ℝ ℝ = (innerSL ℝ (1 : ℝ)).smulRight 1 by ext; simp,
    gammaENorm_smulRight_innerSL]; simp

/-- Negative non-vacuity witness: the identity on `ℓ²(ℕ, ℝ)` has infinite $\gamma$-gauge. -/
theorem gammaENorm_id_lp_two_eq_top :
    (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).gammaENorm = ∞ := by
  rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, ↑r = c := ⟨c.toNNReal, ENNReal.coe_toNNReal hc.ne⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) ^ 2)
  let e : Fin N → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n.val (1 : ℝ)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j; simp only [e, lp.inner_single_left, lp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Pi.single_eq_of_ne (mt Fin.ext hij)]
  calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (Real.sqrt N) := ENNReal.ofReal_le_ofReal (by
        rw [← Real.sqrt_sq r.coe_nonneg]; exact Real.sqrt_le_sqrt hN.le)
    _ = ENNReal.ofReal (TauCeti.gaussianSecondMoment (fun n : Fin N ↦ e n)) :=
        congrArg ENNReal.ofReal <| (sq_eq_sq₀ (Real.sqrt_nonneg _)
          (TauCeti.gaussianSecondMoment_nonneg _)).1 <| by
            rw [gaussianSecondMoment_hilbert_sq, Real.sq_sqrt (Nat.cast_nonneg N)]
            simp [e, lp.norm_single]
    _ ≤ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).gammaENorm :=
        (ContinuousLinearMap.id ℝ _).ofReal_gaussianSecondMoment_le_gammaENorm he
end ContinuousLinearMap
