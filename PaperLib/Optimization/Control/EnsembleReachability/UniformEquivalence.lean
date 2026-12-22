module

public import PaperLib.Optimization.Control.EnsembleReachability.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Instances.Matrix

/-!
# Uniform Ensemble Reachability Equivalences, Similarity Invariance, and Spectral Obstructions

This module develops the equivalence, structural invariance, and spectral obstruction theory for
uniform ensemble reachability of parameter-dependent linear systems `(A(θ), B(θ))` over `RCLike 𝕜`:

1. **Discrete ↔ polynomial equivalence**: `Matrix.polyForcedResponse_eq_controlTrajectory`,
   `Matrix.isPolynomialEnsembleReachable_of_discrete`, and
   `Matrix.isDiscreteUniformEnsembleReachable_iff_isPolynomialEnsembleReachable`.
2. **Continuous → polynomial transfer**: uniform Taylor approximation on compact `P`
   (`Matrix.exists_polyForcedResponse_norm_sub_continuousForcedResponse_lt`) and transfer theorems
   `Matrix.isPolynomialEnsembleReachable_of_continuous_at` and
   `Matrix.isPolynomialEnsembleReachable_of_continuous`.
3. **Four-way equivalence and final-time independence**: `Matrix.uniformEnsembleReachability_tfae`,
   `Matrix.isContinuousUniformEnsembleReachableAt_iff_of_pos`,
   `Matrix.isContinuousUniformEnsembleReachable_iff_forall_pos`, and
   `Matrix.isContinuousUniformEnsembleReachable_iff_isDiscrete`.
4. **Complete uniform ensemble reachability**: `Matrix.IsContinuousCompleteEnsembleReachableAt`
   and equivalence with uniform ensemble reachability
   (`Matrix.isContinuousCompleteEnsembleReachableAt_iff`).
5. **Finite discrete parameter spaces and parallel connection**: `Matrix.parallelBlockA`,
   `Matrix.parallelBlockB`, trajectory/polynomial slices, and controllability equivalences.
6. **Continuous similarity invariance**: conjugation by continuous nonsingular `T(θ)` on compact
   `P` preserves polynomial, discrete, and continuous uniform ensemble reachability.
7. **SISO `(N2)` spectral disjointness necessity**: for `m = Fin 1` over compact Hausdorff `P`,
   uniform ensemble reachability forces disjoint complexified spectra at distinct parameters.
8. **Exact reachability impossibility and witnesses**: Baire-category impossibility of exact
   polynomial, discrete, and $L^1$ continuous ensemble reachability on infinite compact Hausdorff
   `P` for `0 < n`, a positive `Bool`/`Fin 2` parallel witness, and the $k = 0$ harmonic oscillator
   witness on `[-1, 1]`.

## Main declarations

- `Matrix.polyForcedResponse_eq_controlTrajectory`,
  `Matrix.isPolynomialEnsembleReachable_of_discrete`,
  `Matrix.isDiscreteUniformEnsembleReachable_iff_isPolynomialEnsembleReachable`.
- `Matrix.exists_polyForcedResponse_norm_sub_continuousForcedResponse_lt`,
  `Matrix.isPolynomialEnsembleReachable_of_continuous_at`,
  `Matrix.isPolynomialEnsembleReachable_of_continuous`.
- `Matrix.uniformEnsembleReachability_tfae`,
  `Matrix.isContinuousUniformEnsembleReachableAt_iff_of_pos`,
  `Matrix.isContinuousUniformEnsembleReachable_iff_forall_pos`,
  `Matrix.isContinuousUniformEnsembleReachable_iff_isDiscrete`.
- `Matrix.IsContinuousCompleteEnsembleReachableAt`,
  `Matrix.isContinuousCompleteEnsembleReachableAt_def`,
  `Matrix.IsContinuousCompleteEnsembleReachableAt.isContinuousUniformEnsembleReachableAt`,
  `Matrix.isContinuousCompleteEnsembleReachableAt_iff_at`,
  `Matrix.isContinuousCompleteEnsembleReachableAt_iff`.
- `Matrix.parallelBlockA`, `Matrix.parallelBlockA_def`, `Matrix.parallelBlockA_apply`,
  `Matrix.parallelBlockB`, `Matrix.parallelBlockB_def`, `Matrix.parallelBlockB_apply`,
  `Matrix.controlTrajectory_parallelBlock`, `Matrix.polyForcedResponse_parallelBlock`,
  `Matrix.isControllable_parallelBlock_iff_isPolynomialEnsembleReachable`,
  `Matrix.isControllable_parallelBlock_iff_isDiscreteUniformEnsembleReachable`,
  `Matrix.isControllable_parallelBlock_iff_isContinuousUniformEnsembleReachable`,
  `Matrix.isControllable_parallelBlock_iff_isContinuousUniformEnsembleReachableAt`.
- `Matrix.polyForcedResponse_conj`, `Matrix.isPolynomialEnsembleReachable_conj_iff`,
  `Matrix.isDiscreteUniformEnsembleReachable_conj_iff`,
  `Matrix.isContinuousUniformEnsembleReachable_conj_iff`,
  `Matrix.isContinuousUniformEnsembleReachableAt_conj_iff`.
- `Matrix.IsPolynomialEnsembleReachable.disjoint_spectrum_complex_of_fin_one`,
  `Matrix.IsContinuousUniformEnsembleReachable.disjoint_spectrum_complex_of_fin_one`,
  `Matrix.IsContinuousUniformEnsembleReachableAt.disjoint_spectrum_complex_of_fin_one`,
  `Matrix.IsDiscreteUniformEnsembleReachable.disjoint_spectrum_complex_of_fin_one`,
  `Matrix.IsPolynomialEnsembleReachable.disjoint_spectrum_of_fin_one`,
  `Matrix.IsContinuousUniformEnsembleReachable.disjoint_spectrum_of_fin_one`,
  `Matrix.IsContinuousUniformEnsembleReachableAt.disjoint_spectrum_of_fin_one`,
  `Matrix.IsDiscreteUniformEnsembleReachable.disjoint_spectrum_of_fin_one`.
- `Matrix.not_exact_polyForcedResponse_of_infinite`,
  `Matrix.not_exact_controlTrajectory_of_infinite`,
  `Matrix.not_exact_continuousForcedResponse_of_infinite`,
  `Matrix.isUniformEnsembleReachable_bool_fin_two_witness`,
  `Matrix.harmonicOscillator_isControllable_not_ensembleReachable`.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

namespace Matrix

/-! ### 1. Discrete-time to polynomial equivalence -/

section DiscretePolyEquivalence

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

private lemma mulVec_eq_sum_col_smul {R a b : Type*} [Fintype b] [CommSemiring R]
    (M : Matrix a b R) (x : b → R) :
    M *ᵥ x = ∑ j : b, x j • M.col j := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Realizing a zero-initial-state $T$-step discrete trajectory `Matrix.controlTrajectory A B 0 u T`
as `Matrix.polyForcedResponse A B p` with time-reversed polynomial coefficients
$p_j(X) = \sum_{k=0}^{T-1} u(T - 1 - k)_j X^k$. -/
theorem polyForcedResponse_eq_controlTrajectory (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (u : ℕ → m → 𝕜) (T : ℕ) :
    polyForcedResponse A B
        (fun j ↦ ∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k) =
      controlTrajectory A B 0 u T := by
  rw [polyForcedResponse_def, controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add]
  calc
    ∑ j : m,
        Polynomial.aeval A
          (∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k) *ᵥ
          B.col j
      = ∑ j : m, ∑ k ∈ Finset.range T, u (T - 1 - k) j • (A ^ k *ᵥ B.col j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec]
    _ = ∑ k ∈ Finset.range T, ∑ j : m, u (T - 1 - k) j • (A ^ k *ᵥ B.col j) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range T, (A ^ k * B) *ᵥ u (T - 1 - k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mulVec_mulVec, mulVec_eq_sum_col_smul B (u (T - 1 - k)), Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (mulVec_smul _ _ _).symm
    _ = ∑ k ∈ Finset.range T, (A ^ (T - 1 - k) * B) *ᵥ u k := by
          rw [← Finset.sum_range_reflect (fun k ↦ (A ^ (T - 1 - k) * B) *ᵥ u k) T]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [show T - 1 - (T - 1 - k) = k by have := Finset.mem_range.1 hk; omega]

/-- Discrete-time uniform ensemble reachability implies polynomial ensemble reachability
unconditionally on any topological parameter space `P`. -/
theorem isPolynomialEnsembleReachable_of_discrete [TopologicalSpace P] {A : P → Matrix n n 𝕜}
    {B : P → Matrix n m 𝕜} (hdisc : IsDiscreteUniformEnsembleReachable A B) :
    IsPolynomialEnsembleReachable A B := by
  intro f ε hε
  obtain ⟨T, _, u, r, hr, hbound⟩ := hdisc f hε
  refine ⟨fun j ↦ ∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k,
    r, hr, fun θ ↦ ?_⟩
  rw [polyForcedResponse_eq_controlTrajectory]; exact hbound θ

/-- Unconditional equivalence between discrete-time uniform ensemble reachability and polynomial
ensemble reachability on any topological parameter space `P`. -/
theorem isDiscreteUniformEnsembleReachable_iff_isPolynomialEnsembleReachable [TopologicalSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} :
    IsDiscreteUniformEnsembleReachable A B ↔ IsPolynomialEnsembleReachable A B :=
  ⟨isPolynomialEnsembleReachable_of_discrete, isDiscreteUniformEnsembleReachable_of_poly⟩

end DiscretePolyEquivalence

/-! ### 2. Continuous-time to polynomial transfer -/

section ContinuousToPoly

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
  [TopologicalSpace P]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_exp_sub_partialSum_le (M : Matrix n n 𝕜) {R : ℝ} (hMR : ‖M‖ ≤ R)
    (N : ℕ) :
    ‖NormedSpace.exp M - ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • M ^ k‖ ≤
      Real.exp R - ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * R ^ k := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let f : ℕ → Matrix n n 𝕜 := fun k ↦ ((k.factorial : ℝ)⁻¹) • M ^ k
  let g : ℕ → ℝ := fun k ↦ ((k.factorial : ℝ)⁻¹) * R ^ k
  have hsum_M : HasSum f (NormedSpace.exp M) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hsum_R : HasSum g (Real.exp R) := by
    simpa [Real.exp_eq_exp_ℝ, g, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
  have hle : ∀ k : ℕ, ‖f k‖ ≤ g k := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := by positivity
    rw [norm_smul, Real.norm_of_nonneg hk]
    refine mul_le_mul_of_nonneg_left ?_ hk
    cases k with
    | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le (n := n) (𝕜 := 𝕜)
    | succ k =>
      exact (norm_pow_le' M (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg M) hMR _)
  have hsum_shift_R : Summable (fun k : ℕ ↦ g (k + N)) := (summable_nat_add_iff N).2 hsum_R.summable
  have hsum_shift_norm : Summable (fun k : ℕ ↦ ‖f (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hle (k + N)) hsum_shift_R
  have hdiff_M : NormedSpace.exp M - ∑ k ∈ Finset.range N, f k = ∑' k : ℕ, f (k + N) := by
    rw [← hsum_M.tsum_eq, ← hsum_M.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hdiff_R : Real.exp R - ∑ k ∈ Finset.range N, g k = ∑' k : ℕ, g (k + N) := by
    rw [← hsum_R.tsum_eq, ← hsum_R.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [hdiff_M, hdiff_R]
  exact (norm_tsum_le_tsum_norm hsum_shift_norm).trans
    (hsum_shift_norm.tsum_le_tsum (fun k ↦ hle (k + N)) hsum_shift_R)

open scoped Matrix.Norms.L2Operator in
private lemma exists_l2_opNorm_bound_of_continuous [CompactSpace P] {A : P → Matrix n n 𝕜}
    (hA : Continuous A) : ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ θ : P, ‖A θ‖ ≤ Ma := by
  let L : Matrix n n 𝕜 →ₗ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun r M ↦ by
        change Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (r • M) =
          r • Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
        exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) r
          (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M)).symm }
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (L.continuous_of_finiteDimensional.comp hA).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun θ ↦ by
    rw [Matrix.cstar_norm_def]; exact (hC θ (Set.mem_univ θ)).trans (le_max_left _ _)⟩

omit [DecidableEq n] in
private lemma exists_entry_sum_bound_of_continuous (Q : Type*) {a b : Type*} [TopologicalSpace Q]
    [CompactSpace Q] [Fintype a] [Fintype b] {M : Q → Matrix a b 𝕜} (hM : Continuous M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Q, ∑ i : a, ∑ j : b, ‖M q i j‖ ≤ C := by
  have hcont : Continuous fun q : Q ↦ ∑ i : a, ∑ j : b, ‖M q i j‖ :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hM)).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q ↦ ?_⟩
  have hq := hC q (Set.mem_univ q)
  rw [Real.norm_of_nonneg (by positivity)] at hq; exact hq.trans (le_max_left _ _)

private lemma norm_matrix_mulVec_le {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b 𝕜)
    (v : b → 𝕜) : ‖M *ᵥ v‖ ≤ (∑ i : a, ∑ j : b, ‖M i j‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hrow : ‖(M *ᵥ v) i‖ ≤ (∑ j : b, ‖M i j‖) * ‖v‖ := by
    change ‖∑ j : b, M i j * v j‖ ≤ _
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))
  exact hrow.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    (norm_nonneg v))

open scoped Matrix.Norms.L2Operator in
private lemma norm_mulVec_le_card_mul_l2_opNorm (M : Matrix n n 𝕜) (v : n → 𝕜) :
    ‖M *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  change ‖∑ j : n, M i j * v j‖ ≤ _
  calc
    ‖∑ j : n, M i j * v j‖ ≤ ∑ j : n, ‖M i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
    _ ≤ ∑ _ : n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
      (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

omit [DecidableEq n] in
private lemma intervalIntegrable_continuous_matrix_mulVec {M : ℝ → Matrix n m 𝕜} {T : ℝ}
    {u : ℝ → m → 𝕜} (hM : Continuous M) (hu : IntervalIntegrable u volume 0 T) :
    IntervalIntegrable (fun s ↦ M s *ᵥ u s) volume 0 T := by
  classical
  have heq : (fun s ↦ M s *ᵥ u s) =
      ∑ i : n, ∑ j : m, fun s ↦ (M s i j) • Pi.single (M := fun _ : n ↦ 𝕜) i (u s j) := by
    ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let proj : (m → 𝕜) →L[ℝ] (n → 𝕜) :=
    (LinearMap.single ℝ (fun _ : n ↦ 𝕜) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ 𝕜) j)
  have huj : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ 𝕜) i (u s j)) volume 0 T :=
    ⟨proj.integrable_comp hu.1, proj.integrable_comp hu.2⟩
  exact huj.continuousOn_smul
    ((continuous_apply j).comp ((continuous_apply i).comp hM)).continuousOn

omit [DecidableEq n] in
private lemma intervalIntegrable_mulVec_of_continuous {M : ℝ → Matrix n n 𝕜} (B : Matrix n m 𝕜)
    {T : ℝ} {u : ℝ → m → 𝕜} (hM : Continuous M) (hu : IntervalIntegrable u volume 0 T) :
    IntervalIntegrable (fun s ↦ M s *ᵥ (B *ᵥ u s)) volume 0 T := by
  have h := intervalIntegrable_continuous_matrix_mulVec
    (hM.matrix_mul (continuous_const (y := B))) hu
  exact ⟨h.1.congr_fun (fun s _ ↦ (mulVec_mulVec (u s) _ _).symm) measurableSet_Ioc,
    h.2.congr_fun (fun s _ ↦ (mulVec_mulVec (u s) _ _).symm) measurableSet_Ioc⟩

private lemma polyForcedResponse_eq_integral_partialSum (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    {T : ℝ} {u : ℝ → m → 𝕜} (hu : IntervalIntegrable u volume 0 T) (N : ℕ) :
    polyForcedResponse A B
        (fun j ↦ ∑ k ∈ Finset.range N,
          Polynomial.C
            (∫ s in (0 : ℝ)..T, (((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) *
          Polynomial.X ^ k) =
      ∫ s in (0 : ℝ)..T,
        (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • ((T - s : ℝ) • A) ^ k) *ᵥ (B *ᵥ u s) := by
  let proj : m → (m → 𝕜) →L[ℝ] 𝕜 := fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
  have hint_kj : ∀ (k : ℕ) (j : m), IntervalIntegrable
      (fun s : ℝ ↦ (((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) volume 0 T := fun k j ↦ by
    have huj : IntervalIntegrable (fun s ↦ u s j) volume 0 T :=
      ⟨(proj j).integrable_comp hu.1, (proj j).integrable_comp hu.2⟩
    have hcont : Continuous fun s : ℝ ↦ (((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) :=
      RCLike.continuous_ofReal.comp ((continuous_const (y := ((k.factorial : ℝ)⁻¹))).mul
        (((continuous_const (y := T)).sub continuous_id).pow k))
    exact huj.continuousOn_smul hcont.continuousOn
  let L : ℕ → m → 𝕜 →L[ℝ] (n → 𝕜) := fun k j ↦
    { toFun := fun c ↦ c • (A ^ k *ᵥ B.col j)
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun r c ↦ by
        change (r • c) • (A ^ k *ᵥ B.col j) = r • (c • (A ^ k *ᵥ B.col j))
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_smul,
          ← RCLike.real_smul_eq_coe_smul]
      cont := (continuous_id : Continuous fun c : 𝕜 ↦ c).smul continuous_const }
  have hint_vec : ∀ (k : ℕ) (j : m), IntervalIntegrable
      (fun s : ℝ ↦ ((((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) • (A ^ k *ᵥ B.col j))
      volume 0 T := fun k j ↦
    ⟨(L k j).integrable_comp (hint_kj k j).1, (L k j).integrable_comp (hint_kj k j).2⟩
  have hterm : ∀ (k : ℕ) (j : m),
      (∫ s in (0 : ℝ)..T, (((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) •
          (A ^ k *ᵥ B.col j) =
        ∫ s in (0 : ℝ)..T,
          ((((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) • (A ^ k *ᵥ B.col j) :=
    fun k j ↦ ((L k j).intervalIntegral_comp_comm (hint_kj k j)).symm
  rw [polyForcedResponse_def]
  calc
    ∑ j : m,
        Polynomial.aeval A
          (∑ k ∈ Finset.range N,
            Polynomial.C
              (∫ s in (0 : ℝ)..T, (((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) *
            Polynomial.X ^ k) *ᵥ B.col j
      = ∑ j : m, ∑ k ∈ Finset.range N,
          ∫ s in (0 : ℝ)..T,
            ((((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) • (A ^ k *ᵥ B.col j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec, hterm k j]
    _ = ∑ j : m, ∫ s in (0 : ℝ)..T, ∑ k ∈ Finset.range N,
          ((((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) • (A ^ k *ᵥ B.col j) :=
          Finset.sum_congr rfl fun j _ ↦
            (intervalIntegral.integral_finsetSum (fun k _ ↦ hint_vec k j)).symm
    _ = ∫ s in (0 : ℝ)..T, ∑ j : m, ∑ k ∈ Finset.range N,
          ((((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) • (A ^ k *ᵥ B.col j) := by
          refine (intervalIntegral.integral_finsetSum fun j _ ↦ ?_).symm
          have hsum := IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hint_vec k j
          exact ⟨hsum.1.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioc,
            hsum.2.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioc⟩
    _ = ∫ s in (0 : ℝ)..T,
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • ((T - s : ℝ) • A) ^ k) *ᵥ (B *ᵥ u s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [Finset.sum_comm, Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_pow, smul_mulVec, smul_mulVec, mulVec_eq_sum_col_smul B (u s),
            Matrix.mulVec_sum, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mulVec_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
            RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, smul_smul, RCLike.ofReal_mul]

/-- Uniform polynomial approximation of continuous-time forced responses on a compact parameter
space `P`: for continuous `(A, B)`, horizon `T`, interval-integrable control `u`, and `ε > 0`,
there exists a parameter-independent polynomial tuple `p : m → 𝕜[X]` approximating
`θ ↦ continuousForcedResponse (A θ) (B θ) T u` uniformly within `ε`. -/
theorem exists_polyForcedResponse_norm_sub_continuousForcedResponse_lt [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B)
    {T : ℝ} {u : ℝ → m → 𝕜} (hu : IntervalIntegrable u volume 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : m → 𝕜[X], ∀ θ : P,
      ‖polyForcedResponse (A θ) (B θ) p - continuousForcedResponse (A θ) (B θ) T u‖ < ε := by
  classical
  obtain ⟨Ma, hMa_nonneg, hMa⟩ := exists_l2_opNorm_bound_of_continuous hA
  obtain ⟨Mb, hMb_nonneg, hMb⟩ := exists_entry_sum_bound_of_continuous P hB
  let K : ℝ := (Fintype.card n : ℝ) * Mb * (∫ s in Ι (0 : ℝ) T, ‖u s‖) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ∫ s in Ι (0 : ℝ) T, ‖u s‖ := integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  let R : ℝ := |T| * Ma
  have hR_nonneg : 0 ≤ R := mul_nonneg (abs_nonneg T) hMa_nonneg
  have hsum_R : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * R ^ k) (Real.exp R) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
  have htend : Filter.Tendsto
      (fun N ↦ Real.exp R - ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * R ^ k)
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := Real.exp R)).sub hsum_R.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (div_pos hε hK_pos))).exists
  let p : m → 𝕜[X] := fun j ↦ ∑ k ∈ Finset.range N,
    Polynomial.C (∫ s in (0 : ℝ)..T, (((k.factorial : ℝ)⁻¹ * (T - s) ^ k : ℝ) : 𝕜) * u s j) *
      Polynomial.X ^ k
  refine ⟨p, fun θ ↦ ?_⟩
  let P_N : ℝ → Matrix n n 𝕜 := fun s ↦
    ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • ((T - s : ℝ) • A θ) ^ k
  have hP_cont : Continuous P_N := continuous_finsetSum _ fun k _ ↦
    (continuous_const (y := ((k.factorial : ℝ)⁻¹))).smul
      (((continuous_const (y := T).sub continuous_id).smul (continuous_const (y := A θ))).pow k)
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((T - s : ℝ) • A θ) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_continuous.comp
      ((continuous_const (y := T).sub continuous_id).smul (continuous_const (y := A θ)))
  have hP_int' := intervalIntegrable_mulVec_of_continuous (B θ) hP_cont hu
  have hexp_int' := intervalIntegrable_mulVec_of_continuous (B θ) hexp_cont hu
  have hdiff : polyForcedResponse (A θ) (B θ) p - continuousForcedResponse (A θ) (B θ) T u =
      ∫ s in (0 : ℝ)..T, (P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)) *ᵥ (B θ *ᵥ u s) := by
    rw [polyForcedResponse_eq_integral_partialSum (A θ) (B θ) hu N,
      continuousForcedResponse_def, ← intervalIntegral.integral_sub hP_int' hexp_int']
    exact intervalIntegral.integral_congr fun s _ ↦ (sub_mulVec _ _ _).symm
  have hsub_int : IntervalIntegrable
      (fun s ↦ (P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)) *ᵥ (B θ *ᵥ u s)) volume 0 T :=
    ⟨(hP_int'.sub hexp_int').1.congr_fun (fun s _ ↦ (sub_mulVec _ _ _).symm) measurableSet_Ioc,
      (hP_int'.sub hexp_int').2.congr_fun (fun s _ ↦ (sub_mulVec _ _ _).symm) measurableSet_Ioc⟩
  have h1 : ‖polyForcedResponse (A θ) (B θ) p - continuousForcedResponse (A θ) (B θ) T u‖ ≤
      ∫ s in Ι (0 : ℝ) T, ‖(P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)) *ᵥ (B θ *ᵥ u s)‖ :=
    hdiff ▸ intervalIntegral.norm_integral_le_integral_norm_uIoc
  let δ : ℝ := Real.exp R - ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * R ^ k
  have hδ_nonneg : 0 ≤ δ := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    exact (norm_nonneg _).trans
      (l2_opNorm_exp_sub_partialSum_le (0 : Matrix n n 𝕜) (R := R) (by simpa using hR_nonneg) N)
  have h2 : (∫ s in Ι (0 : ℝ) T,
        ‖(P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)) *ᵥ (B θ *ᵥ u s)‖) ≤
      ∫ s in Ι (0 : ℝ) T, (Fintype.card n : ℝ) * δ * Mb * ‖u s‖ := by
    refine setIntegral_mono_on hsub_int.norm.def'
      (hu.norm.def'.const_mul _) measurableSet_uIoc fun s hs ↦ ?_
    have hs_uIcc : s ∈ Set.uIcc (0 : ℝ) T := Set.uIoc_subset_uIcc hs
    have hTs_abs : |T - s| ≤ |T| := by
      rcases le_total 0 T with hT0 | hT0
      · rw [Set.uIcc_of_le hT0] at hs_uIcc
        rw [abs_of_nonneg (sub_nonneg.2 hs_uIcc.2), abs_of_nonneg hT0]; linarith [hs_uIcc.1]
      · rw [Set.uIcc_of_ge hT0] at hs_uIcc
        rw [abs_of_nonpos (sub_nonpos.2 hs_uIcc.1), abs_of_nonpos hT0]; linarith [hs_uIcc.2]
    open scoped Matrix.Norms.L2Operator in
    have hmat_bound : ‖P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)‖ ≤ δ := by
      let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
      rw [norm_sub_rev]
      refine l2_opNorm_exp_sub_partialSum_le ((T - s : ℝ) • A θ) ?_ N
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hTs_abs (hMa θ) (norm_nonneg _) (abs_nonneg T)
    open scoped Matrix.Norms.L2Operator in
    calc
      ‖(P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)) *ᵥ (B θ *ᵥ u s)‖
          ≤ (Fintype.card n : ℝ) * ‖P_N s - NormedSpace.exp ((T - s : ℝ) • A θ)‖ *
              ‖B θ *ᵥ u s‖ := norm_mulVec_le_card_mul_l2_opNorm _ _
      _ ≤ (Fintype.card n : ℝ) * δ * (Mb * ‖u s‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmat_bound (Nat.cast_nonneg _))
            ((norm_matrix_mulVec_le (B θ) (u s)).trans
              (mul_le_mul_of_nonneg_right (hMb θ) (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = (Fintype.card n : ℝ) * δ * Mb * ‖u s‖ := by ring
  have hI_nonneg : 0 ≤ ∫ s in Ι (0 : ℝ) T, ‖u s‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc
    ‖polyForcedResponse (A θ) (B θ) p - continuousForcedResponse (A θ) (B θ) T u‖
        ≤ (Fintype.card n : ℝ) * Mb * (∫ s in Ι (0 : ℝ) T, ‖u s‖) * δ :=
          (h1.trans h2).trans_eq (by rw [integral_const_mul]; ring)
    _ ≤ (Fintype.card n : ℝ) * Mb * (∫ s in Ι (0 : ℝ) T, ‖u s‖) * (ε / K) :=
          mul_le_mul_of_nonneg_left hN.le (by positivity)
    _ < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (div_pos hε hK_pos)
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

private lemma isPolynomialEnsembleReachable_of_approx [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
      ∃ T : ℝ, ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
        ∃ r < ε, ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤ r) :
    IsPolynomialEnsembleReachable A B := by
  rw [isPolynomialEnsembleReachable_iff_forall_lt hA hB]
  intro f ε hε
  obtain ⟨T, u, hu, r, hr, hbound⟩ := h f (half_pos hε)
  obtain ⟨p, hp⟩ := exists_polyForcedResponse_norm_sub_continuousForcedResponse_lt hA hB hu
    (half_pos hε)
  refine ⟨p, fun θ ↦ ?_⟩
  have htri : ‖polyForcedResponse (A θ) (B θ) p - f θ‖ ≤
      ‖polyForcedResponse (A θ) (B θ) p - continuousForcedResponse (A θ) (B θ) T u‖ +
        ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact (htri.trans_lt (add_lt_add (hp θ) ((hbound θ).trans_lt hr))).trans_eq (add_halves ε)

/-- On a compact parameter space `P`, continuous-time uniform ensemble reachability at any fixed
horizon `T` of a continuous pair `(A, B)` implies polynomial ensemble reachability. -/
theorem isPolynomialEnsembleReachable_of_continuous_at [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B)
    {T : ℝ} (hreach : IsContinuousUniformEnsembleReachableAt T A B) :
    IsPolynomialEnsembleReachable A B :=
  isPolynomialEnsembleReachable_of_approx hA hB fun f _ hε ↦
    let ⟨u, hu, r, hr, hbound⟩ := hreach f hε; ⟨T, u, hu, r, hr, hbound⟩

/-- On a compact parameter space `P`, continuous-time uniform ensemble reachability of a continuous
pair `(A, B)` implies polynomial ensemble reachability. -/
theorem isPolynomialEnsembleReachable_of_continuous [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B)
    (hreach : IsContinuousUniformEnsembleReachable A B) :
    IsPolynomialEnsembleReachable A B :=
  isPolynomialEnsembleReachable_of_approx hA hB fun f _ hε ↦
    let ⟨T, _, u, hu, r, hr, hbound⟩ := hreach f hε; ⟨T, u, hu, r, hr, hbound⟩

end ContinuousToPoly

/-! ### 3. Four-way equivalence and final-time independence -/

section FourWayEquivalence

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
  [TopologicalSpace P] [CompactSpace P]

/-- **Four-way uniform ensemble reachability equivalence**: on a compact parameter space `P` with
continuous `(A, B)` and any positive horizon `T > 0`, fixed-horizon continuous UER, continuous UER,
discrete UER, and polynomial ensemble reachability are all equivalent. -/
theorem uniformEnsembleReachability_tfae {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) {T : ℝ} (hT : 0 < T) :
    List.TFAE
      [IsContinuousUniformEnsembleReachableAt T A B,
       IsContinuousUniformEnsembleReachable A B,
       IsDiscreteUniformEnsembleReachable A B,
       IsPolynomialEnsembleReachable A B] := by
  tfae_have 1 → 2 := fun h ↦ h.isContinuousUniformEnsembleReachable hT
  tfae_have 2 → 4 := isPolynomialEnsembleReachable_of_continuous hA hB
  tfae_have 4 → 3 := isDiscreteUniformEnsembleReachable_of_poly
  tfae_have 3 → 4 := isPolynomialEnsembleReachable_of_discrete
  tfae_have 4 → 1 := fun h ↦ isContinuousUniformEnsembleReachableAt_of_poly hA hB h T hT
  tfae_finish

/-- Final-time independence: on a compact parameter space `P` with continuous `(A, B)`,
continuous-time uniform ensemble reachability at `T₁ > 0` is equivalent to that at `T₂ > 0`. -/
theorem isContinuousUniformEnsembleReachableAt_iff_of_pos {A : P → Matrix n n 𝕜}
    {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    IsContinuousUniformEnsembleReachableAt T₁ A B ↔
      IsContinuousUniformEnsembleReachableAt T₂ A B :=
  ((uniformEnsembleReachability_tfae hA hB hT₁).out 1 2).trans
    ((uniformEnsembleReachability_tfae hA hB hT₂).out 2 1)

/-- On a compact parameter space `P` with continuous `(A, B)`, continuous-time uniform ensemble
reachability holds if and only if it holds at every positive horizon `T > 0`. -/
theorem isContinuousUniformEnsembleReachable_iff_forall_pos {A : P → Matrix n n 𝕜}
    {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsContinuousUniformEnsembleReachable A B ↔
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B :=
  ⟨fun h _ hT ↦ ((uniformEnsembleReachability_tfae hA hB hT).out 2 1).mp h,
    fun h ↦ ((uniformEnsembleReachability_tfae hA hB zero_lt_one).out 1 2).mp (h 1 zero_lt_one)⟩

/-- On a compact parameter space `P` with continuous `(A, B)`, continuous-time uniform ensemble
reachability is equivalent to discrete-time uniform ensemble reachability. -/
theorem isContinuousUniformEnsembleReachable_iff_isDiscrete {A : P → Matrix n n 𝕜}
    {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsContinuousUniformEnsembleReachable A B ↔ IsDiscreteUniformEnsembleReachable A B :=
  (uniformEnsembleReachability_tfae hA hB zero_lt_one).out 2 3

end FourWayEquivalence

/-! ### 4. Complete uniform ensemble reachability -/

section CompleteReachability

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
  [TopologicalSpace P]

/-- A parameter-dependent system `(A, B)` is *continuously completely ensemble reachable at horizon
`T`* if every continuous initial profile `x₀ : C(P, n → 𝕜)` can be steered arbitrarily close in
uniform norm to every continuous terminal profile `f : C(P, n → 𝕜)` at time `T` by a single
parameter-independent interval-integrable control `u`. -/
def IsContinuousCompleteEnsembleReachableAt (T : ℝ) (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) : Prop :=
  ∀ (x₀ f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
    ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
      ∃ r < ε, ∀ θ : P,
        ‖NormedSpace.exp (T • A θ) *ᵥ x₀ θ + continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤
          r

/-- Defining proposition for `Matrix.IsContinuousCompleteEnsembleReachableAt`. -/
theorem isContinuousCompleteEnsembleReachableAt_def (T : ℝ) (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) :
    IsContinuousCompleteEnsembleReachableAt T A B =
      (∀ (x₀ f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          ∃ r < ε, ∀ θ : P,
            ‖NormedSpace.exp (T • A θ) *ᵥ x₀ θ +
              continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤ r) := rfl

/-- Complete continuous ensemble reachability at horizon `T` implies zero-state uniform ensemble
reachability at horizon `T`. -/
theorem IsContinuousCompleteEnsembleReachableAt.isContinuousUniformEnsembleReachableAt {T : ℝ}
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (h : IsContinuousCompleteEnsembleReachableAt T A B) :
    IsContinuousUniformEnsembleReachableAt T A B := fun f _ hε ↦
  let ⟨u, hu, r, hr, hbound⟩ := h 0 f hε
  ⟨u, hu, r, hr, fun θ ↦ by simpa using hbound θ⟩

/-- For continuous `A` on any topological parameter space `P`, complete continuous ensemble
reachability at horizon `T` is equivalent to uniform ensemble reachability at horizon `T`. -/
theorem isContinuousCompleteEnsembleReachableAt_iff_at {T : ℝ} {A : P → Matrix n n 𝕜}
    {B : P → Matrix n m 𝕜} (hA : Continuous A) :
    IsContinuousCompleteEnsembleReachableAt T A B ↔
      IsContinuousUniformEnsembleReachableAt T A B := by
  refine ⟨IsContinuousCompleteEnsembleReachableAt.isContinuousUniformEnsembleReachableAt,
    fun hreach x₀ f ε hε ↦ ?_⟩
  have hexp : Continuous fun θ : P ↦ NormedSpace.exp (T • A θ) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_continuous.comp ((continuous_const (y := T)).smul hA)
  let g : C(P, n → 𝕜) := ⟨fun θ ↦ f θ - NormedSpace.exp (T • A θ) *ᵥ x₀ θ,
    f.continuous.sub (hexp.matrix_mulVec x₀.continuous)⟩
  obtain ⟨u, hu, r, hr, hbound⟩ := hreach g hε
  refine ⟨u, hu, r, hr, fun θ ↦ ?_⟩
  simpa [g, add_sub_assoc, add_comm, sub_eq_add_neg, add_assoc] using hbound θ

/-- On a compact parameter space `P` with continuous `(A, B)` and positive horizon `T > 0`,
complete continuous ensemble reachability at horizon `T` is equivalent to uniform ensemble
reachability. -/
theorem isContinuousCompleteEnsembleReachableAt_iff [CompactSpace P] {T : ℝ}
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B)
    (hT : 0 < T) :
    IsContinuousCompleteEnsembleReachableAt T A B ↔ IsContinuousUniformEnsembleReachable A B :=
  (isContinuousCompleteEnsembleReachableAt_iff_at hA).trans
    ((uniformEnsembleReachability_tfae hA hB hT).out 1 2)

end CompleteReachability

/-! ### 5. Finite discrete parameter spaces and parallel connection -/

section ParallelConnection

/-- Block-diagonal parallel-connection state matrix `Matrix.blockDiagonal A` on `n × P`. -/
def parallelBlockA {P n 𝕜 : Type*} [Zero 𝕜] [DecidableEq P] (A : P → Matrix n n 𝕜) :
    Matrix (n × P) (n × P) 𝕜 := Matrix.blockDiagonal A

/-- Stacked parallel-connection input matrix on `(n × P) × m`. -/
def parallelBlockB {P n m 𝕜 : Type*} (B : P → Matrix n m 𝕜) : Matrix (n × P) m 𝕜 :=
  Matrix.of fun p j ↦ B p.2 p.1 j

/-- Defining matrix formula for `Matrix.parallelBlockA`. -/
theorem parallelBlockA_def {P n 𝕜 : Type*} [Zero 𝕜] [DecidableEq P] (A : P → Matrix n n 𝕜) :
    parallelBlockA A = Matrix.blockDiagonal A := rfl

/-- Entrywise evaluation of `Matrix.parallelBlockA`. -/
@[simp, grind =]
lemma parallelBlockA_apply {P n 𝕜 : Type*} [Zero 𝕜] [DecidableEq P] (A : P → Matrix n n 𝕜)
    (ik jk : n × P) : parallelBlockA A ik jk = if ik.2 = jk.2 then A ik.2 ik.1 jk.1 else 0 := rfl

/-- Defining matrix formula for `Matrix.parallelBlockB`. -/
theorem parallelBlockB_def {P n m 𝕜 : Type*} (B : P → Matrix n m 𝕜) :
    parallelBlockB B = Matrix.of fun p j ↦ B p.2 p.1 j := rfl

/-- Entrywise evaluation of `Matrix.parallelBlockB`. -/
@[simp, grind =]
lemma parallelBlockB_apply {P n m 𝕜 : Type*} (B : P → Matrix n m 𝕜) (p : n × P) (j : m) :
    parallelBlockB B p j = B p.2 p.1 j := rfl

section ParallelDynamics

variable {P n m 𝕜 : Type*} [Fintype P] [DecidableEq P] [Fintype n] [Fintype m]

private lemma parallelBlockA_mulVec [CommSemiring 𝕜] (A : P → Matrix n n 𝕜) (v : n × P → 𝕜)
    (i : n) (θ : P) : (parallelBlockA A *ᵥ v) (i, θ) = (A θ *ᵥ fun j ↦ v (j, θ)) i := by
  simp only [Matrix.mulVec, dotProduct, parallelBlockA_apply, ← Finset.univ_product_univ,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

omit [Fintype P] [DecidableEq P] [Fintype n] in
private lemma parallelBlockB_mulVec [CommSemiring 𝕜] (B : P → Matrix n m 𝕜) (v : m → 𝕜)
    (i : n) (θ : P) : (parallelBlockB B *ᵥ v) (i, θ) = (B θ *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct, parallelBlockB_apply]

/-- The discrete trajectory of the parallel connection `(parallelBlockA A, parallelBlockB B)` at
index `(i, θ)` agrees with the `θ`-slice trajectory `controlTrajectory (A θ) (B θ) 0 u T i`. -/
theorem controlTrajectory_parallelBlock [CommRing 𝕜] (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) (u : ℕ → m → 𝕜) (T : ℕ) (i : n) (θ : P) :
    controlTrajectory (parallelBlockA A) (parallelBlockB B) 0 u T (i, θ) =
      controlTrajectory (A θ) (B θ) 0 u T i := by
  induction T generalizing i with
  | zero => simp
  | succ k ih =>
    simp only [controlTrajectory_succ, Pi.add_apply, parallelBlockA_mulVec, parallelBlockB_mulVec]
    congr 1; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j]

/-- The polynomial forced response of `(parallelBlockA A, parallelBlockB B)` at index `(i, θ)`
agrees with `polyForcedResponse (A θ) (B θ) p i`. -/
theorem polyForcedResponse_parallelBlock [DecidableEq n] [RCLike 𝕜] (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) (p : m → 𝕜[X]) (i : n) (θ : P) :
    polyForcedResponse (parallelBlockA A) (parallelBlockB B) p (i, θ) =
      polyForcedResponse (A θ) (B θ) p i := by
  simp_rw [polyForcedResponse_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) (parallelBlockA A),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) (A θ)]
  simp_rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mulVec, smul_mulVec, Pi.smul_apply, Pi.smul_apply]
  congr 1
  have hpow : (parallelBlockA A) ^ k = parallelBlockA (fun θ' ↦ A θ' ^ k) := by
    rw [parallelBlockA_def, parallelBlockA_def, ← Matrix.blockDiagonal_pow]; rfl
  rw [hpow, parallelBlockA_mulVec]; simp [Matrix.mulVec, dotProduct, parallelBlockB_apply]

/-- For a finite discrete parameter space `P`, polynomial ensemble reachability of `(A, B)` is
equivalent to Kalman controllability of the parallel connection
`(parallelBlockA A, parallelBlockB B)`. -/
theorem isControllable_parallelBlock_iff_isPolynomialEnsembleReachable [DecidableEq n] [RCLike 𝕜]
    [TopologicalSpace P] [DiscreteTopology P] (A : P → Matrix n n 𝕜) (B : P → Matrix n m 𝕜) :
    IsControllable (parallelBlockA A) (parallelBlockB B) ↔ IsPolynomialEnsembleReachable A B := by
  refine ⟨fun hctrl f ε hε ↦ ?_, fun hpoly ↦ ?_⟩
  · obtain ⟨T, u, hu⟩ := isControllable_iff_forall_exists_control_zero.mp hctrl (fun (i, θ) ↦ f θ i)
    refine ⟨fun j ↦ ∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k,
      0, hε, fun θ ↦ ?_⟩
    have hpeq : polyForcedResponse (A θ) (B θ)
        (fun j ↦ ∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k) =
        f θ := by
      ext i
      rw [← polyForcedResponse_parallelBlock A B _ i θ, polyForcedResponse_eq_controlTrajectory, hu]
    rw [hpeq, sub_self, norm_zero]
  · rw [isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hclosed : IsClosed (reachableSubmodule (parallelBlockA A) (parallelBlockB B) :
        Set (n × P → 𝕜)) := Submodule.isClosed_of_finiteDimensional _
    rw [← SetLike.mem_coe, ← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let f : C(P, n → 𝕜) := ⟨fun θ i ↦ x (i, θ), continuous_of_discreteTopology⟩
    obtain ⟨p, r, hr, hbound⟩ := hpoly f hε
    refine ⟨polyForcedResponse (parallelBlockA A) (parallelBlockB B) p,
      polyForcedResponse_mem_reachableSubmodule _ _ p, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine ((pi_norm_le_iff_of_nonneg (le_max_right r 0)).2 fun ⟨i, θ⟩ ↦ ?_).trans_lt
      (max_lt hr hε)
    change ‖polyForcedResponse (parallelBlockA A) (parallelBlockB B) p (i, θ) - x (i, θ)‖ ≤ _
    rw [polyForcedResponse_parallelBlock]
    exact (norm_le_pi_norm (polyForcedResponse (A θ) (B θ) p - f θ) i).trans
      ((hbound θ).trans (le_max_left r 0))

/-- For a finite discrete parameter space `P`, discrete-time uniform ensemble reachability of
`(A, B)` is equivalent to Kalman controllability of `(parallelBlockA A, parallelBlockB B)`. -/
theorem isControllable_parallelBlock_iff_isDiscreteUniformEnsembleReachable [DecidableEq n]
    [RCLike 𝕜] [TopologicalSpace P] [DiscreteTopology P] (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) :
    IsControllable (parallelBlockA A) (parallelBlockB B) ↔
      IsDiscreteUniformEnsembleReachable A B :=
  (isControllable_parallelBlock_iff_isPolynomialEnsembleReachable A B).trans
    isDiscreteUniformEnsembleReachable_iff_isPolynomialEnsembleReachable.symm

/-- For a finite discrete parameter space `P`, continuous-time uniform ensemble reachability of
`(A, B)` is equivalent to Kalman controllability of `(parallelBlockA A, parallelBlockB B)`. -/
theorem isControllable_parallelBlock_iff_isContinuousUniformEnsembleReachable [DecidableEq n]
    [RCLike 𝕜] [TopologicalSpace P] [DiscreteTopology P] (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) :
    IsControllable (parallelBlockA A) (parallelBlockB B) ↔
      IsContinuousUniformEnsembleReachable A B :=
  (isControllable_parallelBlock_iff_isPolynomialEnsembleReachable A B).trans
    ((uniformEnsembleReachability_tfae (T := 1) continuous_of_discreteTopology
      continuous_of_discreteTopology zero_lt_one).out 4 2)

/-- For a finite discrete parameter space `P` and `T > 0`, fixed-horizon continuous uniform ensemble
reachability of `(A, B)` at `T` is equivalent to Kalman controllability of
`(parallelBlockA A, parallelBlockB B)`. -/
theorem isControllable_parallelBlock_iff_isContinuousUniformEnsembleReachableAt [DecidableEq n]
    [RCLike 𝕜] [TopologicalSpace P] [DiscreteTopology P] (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) {T : ℝ} (hT : 0 < T) :
    IsControllable (parallelBlockA A) (parallelBlockB B) ↔
      IsContinuousUniformEnsembleReachableAt T A B :=
  (isControllable_parallelBlock_iff_isPolynomialEnsembleReachable A B).trans
    ((uniformEnsembleReachability_tfae continuous_of_discreteTopology
      continuous_of_discreteTopology hT).out 4 1)

end ParallelDynamics

end ParallelConnection

/-! ### 6. Continuous similarity invariance -/

section SimilarityInvariance

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

/-- Algebraic transformation of `Matrix.polyForcedResponse` under invertible state-space
similarity conjugation `(T * A * T⁻¹, T * B)`. -/
theorem polyForcedResponse_conj (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) {T : Matrix n n 𝕜}
    (hT : IsUnit T.det) (p : m → 𝕜[X]) :
    polyForcedResponse (T * A * T⁻¹) (T * B) p = T *ᵥ polyForcedResponse A B p := by
  rw [polyForcedResponse_def, polyForcedResponse_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : ∀ k : ℕ, (T * A * T⁻¹) ^ k = T * A ^ k * T⁻¹ := fun k ↦ by
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv T hT]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      have hmid : (T * A ^ k * T⁻¹) * (T * A * T⁻¹) = T * A ^ k * (T⁻¹ * T) * A * T⁻¹ := by
        simp only [Matrix.mul_assoc]
      rw [hmid, Matrix.nonsing_inv_mul T hT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have haeval : Polynomial.aeval (T * A * T⁻¹) (p j) = T * Polynomial.aeval A (p j) * T⁻¹ := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) (T * A * T⁻¹),
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) A, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow k, Matrix.mul_smul, Matrix.smul_mul]
  have hcol : (T * B).col j = T *ᵥ B.col j := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [haeval, hcol, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT,
    Matrix.mul_one, ← mulVec_mulVec]

private lemma isPolynomialEnsembleReachable_conj_of [TopologicalSpace P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} {T : P → Matrix n n 𝕜}
    (hT : Continuous T) (hdet : ∀ θ : P, (T θ).det ≠ 0)
    (hpoly : IsPolynomialEnsembleReachable A B) :
    IsPolynomialEnsembleReachable (fun θ ↦ T θ * A θ * (T θ)⁻¹) (fun θ ↦ T θ * B θ) := by
  obtain ⟨C, _, hC⟩ := exists_entry_sum_bound_of_continuous P hT
  let M : ℝ := C + 1
  have hM_pos : 0 < M := by positivity
  have hTinv : Continuous fun θ : P ↦ (T θ)⁻¹ := Continuous.matrix_inv hT hdet
  intro f ε hε
  let g : C(P, n → 𝕜) := ⟨fun θ ↦ (T θ)⁻¹ *ᵥ f θ, hTinv.matrix_mulVec f.continuous⟩
  obtain ⟨p, r, hr, hbound⟩ := hpoly g (div_pos hε hM_pos)
  refine ⟨p, max r 0 * M, (mul_lt_mul_of_pos_right (max_lt hr (div_pos hε hM_pos)) hM_pos).trans_eq
    (div_mul_cancel₀ ε hM_pos.ne'), fun θ ↦ ?_⟩
  have hunit : IsUnit (T θ).det := (hdet θ).isUnit
  have hmul : T θ *ᵥ g θ = f θ := by simp [g, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
  rw [polyForcedResponse_conj (A θ) (B θ) hunit p, ← hmul, ← mulVec_sub]
  exact (norm_matrix_mulVec_le (T θ) _).trans ((mul_le_mul ((hC θ).trans (by linarith))
    ((hbound θ).trans (le_max_left r 0)) (norm_nonneg _) hM_pos.le).trans_eq (mul_comm _ _))

/-- Continuous similarity invariance of polynomial ensemble reachability on a compact parameter
space `P`. -/
theorem isPolynomialEnsembleReachable_conj_iff [TopologicalSpace P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} {T : P → Matrix n n 𝕜}
    (hT : Continuous T) (hdet : ∀ θ : P, (T θ).det ≠ 0) :
    IsPolynomialEnsembleReachable (fun θ ↦ T θ * A θ * (T θ)⁻¹) (fun θ ↦ T θ * B θ) ↔
      IsPolynomialEnsembleReachable A B := by
  refine ⟨fun h ↦ ?_, isPolynomialEnsembleReachable_conj_of hT hdet⟩
  have hTinv : Continuous fun θ : P ↦ (T θ)⁻¹ := Continuous.matrix_inv hT hdet
  have hdet_inv : ∀ θ : P, ((T θ)⁻¹).det ≠ 0 := fun θ ↦ by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (hdet θ)
  have hback := isPolynomialEnsembleReachable_conj_of hTinv hdet_inv h
  have hA_eq : (fun θ ↦ (T θ)⁻¹ * (T θ * A θ * (T θ)⁻¹) * (T θ)⁻¹⁻¹) = A := by
    funext θ
    have hunit : IsUnit (T θ).det := (hdet θ).isUnit
    rw [Matrix.nonsing_inv_nonsing_inv _ hunit]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hB_eq : (fun θ ↦ (T θ)⁻¹ * (T θ * B θ)) = B := by
    funext θ; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet θ).isUnit, Matrix.one_mul]
  rwa [hA_eq, hB_eq] at hback

/-- Continuous similarity invariance of discrete-time uniform ensemble reachability on a compact
parameter space `P`. -/
theorem isDiscreteUniformEnsembleReachable_conj_iff [TopologicalSpace P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} {T : P → Matrix n n 𝕜}
    (hT : Continuous T) (hdet : ∀ θ : P, (T θ).det ≠ 0) :
    IsDiscreteUniformEnsembleReachable (fun θ ↦ T θ * A θ * (T θ)⁻¹) (fun θ ↦ T θ * B θ) ↔
      IsDiscreteUniformEnsembleReachable A B := by
  simp only [isDiscreteUniformEnsembleReachable_iff_isPolynomialEnsembleReachable]
  exact isPolynomialEnsembleReachable_conj_iff hT hdet

/-- Continuous similarity invariance of continuous-time uniform ensemble reachability on a compact
parameter space `P`. -/
theorem isContinuousUniformEnsembleReachable_conj_iff [TopologicalSpace P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} {T : P → Matrix n n 𝕜}
    (hA : Continuous A) (hB : Continuous B) (hT : Continuous T) (hdet : ∀ θ : P, (T θ).det ≠ 0) :
    IsContinuousUniformEnsembleReachable (fun θ ↦ T θ * A θ * (T θ)⁻¹) (fun θ ↦ T θ * B θ) ↔
      IsContinuousUniformEnsembleReachable A B := by
  have hA' : Continuous fun θ ↦ T θ * A θ * (T θ)⁻¹ :=
    (hT.matrix_mul hA).matrix_mul (Continuous.matrix_inv hT hdet)
  exact ((uniformEnsembleReachability_tfae (T := 1) hA' (hT.matrix_mul hB) zero_lt_one).out 2 4)
    |>.trans ((isPolynomialEnsembleReachable_conj_iff hT hdet).trans
      ((uniformEnsembleReachability_tfae (T := 1) hA hB zero_lt_one).out 4 2))

/-- Continuous similarity invariance of fixed-horizon continuous-time uniform ensemble reachability
at positive horizon `τ > 0` on a compact parameter space `P`. -/
theorem isContinuousUniformEnsembleReachableAt_conj_iff [TopologicalSpace P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} {T : P → Matrix n n 𝕜}
    (hA : Continuous A) (hB : Continuous B) (hT : Continuous T) (hdet : ∀ θ : P, (T θ).det ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    IsContinuousUniformEnsembleReachableAt τ (fun θ ↦ T θ * A θ * (T θ)⁻¹) (fun θ ↦ T θ * B θ) ↔
      IsContinuousUniformEnsembleReachableAt τ A B := by
  have hA' : Continuous fun θ ↦ T θ * A θ * (T θ)⁻¹ :=
    (hT.matrix_mul hA).matrix_mul (Continuous.matrix_inv hT hdet)
  exact ((uniformEnsembleReachability_tfae hA' (hT.matrix_mul hB) hτ).out 1 4).trans
    ((isPolynomialEnsembleReachable_conj_iff hT hdet).trans
      ((uniformEnsembleReachability_tfae hA hB hτ).out 4 1))

end SimilarityInvariance

/-! ### 7. SISO `(N2)` spectral disjointness necessity -/

section SISOSpectralDisjointness

variable {P n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
  [TopologicalSpace P]

private lemma exists_left_eigenvector_of_mem_spectrum {M : Matrix n n ℂ} {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ M) : ∃ v : n → ℂ, v ≠ 0 ∧ Mᵀ *ᵥ v = lam • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff] at hlam
  obtain ⟨v, hv_ne, hv_eq⟩ := hlam
  refine ⟨v, hv_ne, ?_⟩
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, sub_mulVec, smul_mulVec,
    one_mulVec, sub_eq_zero] at hv_eq
  exact hv_eq.symm

private lemma transpose_aeval_mulVec_of_eigenvector {M : Matrix n n ℂ} {lam : ℂ} {v : n → ℂ}
    (hv : Mᵀ *ᵥ v = lam • v) (q : ℂ[X]) : (Polynomial.aeval M q)ᵀ *ᵥ v = q.eval lam • v := by
  have hpow : ∀ k : ℕ, (M ^ k)ᵀ *ᵥ v = lam ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Matrix.transpose_pow, pow_succ', ← mulVec_mulVec, ← Matrix.transpose_pow, ih,
        mulVec_smul, hv, smul_smul, mul_comm, pow_succ']
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) M,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) lam,
    Matrix.transpose_sum, Matrix.sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_smul, smul_mulVec, hpow k, smul_smul]

private lemma dotProduct_polyForcedResponse_of_eigenvector (A : Matrix n n 𝕜)
    (B : Matrix n (Fin 1) 𝕜) {lam : ℂ} {v : n → ℂ}
    (hv : ((A.map (algebraMap 𝕜 ℂ))ᵀ) *ᵥ v = lam • v) (p : Fin 1 → 𝕜[X]) :
    v ⬝ᵥ (fun i ↦ algebraMap 𝕜 ℂ (polyForcedResponse A B p i)) =
      ((p 0).map (algebraMap 𝕜 ℂ)).eval lam * (v ⬝ᵥ ((B.map (algebraMap 𝕜 ℂ)).col 0)) := by
  let ι : 𝕜 →+* ℂ := algebraMap 𝕜 ℂ
  have haeval : (Polynomial.aeval A (p 0)).map ι = Polynomial.aeval (A.map ι) ((p 0).map ι) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) A,
      Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))
        (A.map ι)]
    ext r c
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, Polynomial.coeff_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm : (A.map ι) ^ k = (A ^ k).map ι := by
      simpa only [ι.mapMatrix_apply] using (map_pow ι.mapMatrix A k).symm
    rw [hm, Matrix.map_apply]
  have hmap : (fun i ↦ ι (polyForcedResponse A B p i)) =
      Polynomial.aeval (A.map ι) ((p 0).map ι) *ᵥ (B.map ι).col 0 := by
    rw [polyForcedResponse_fin_one]; ext i; simp [Matrix.mulVec, dotProduct, ← haeval]
  rw [hmap, dotProduct_mulVec, ← mulVec_transpose,
    transpose_aeval_mulVec_of_eigenvector hv ((p 0).map ι), smul_dotProduct, smul_eq_mul]

/-- Necessary condition `(N2)` for single-input polynomial ensemble reachability: on a compact
Hausdorff parameter space `P`, distinct parameters must have disjoint complexified spectra. -/
theorem IsPolynomialEnsembleReachable.disjoint_spectrum_complex_of_fin_one
    [CompactSpace P] [T2Space P] {A : P → Matrix n n 𝕜} {B : P → Matrix n (Fin 1) 𝕜}
    (hreach : IsPolynomialEnsembleReachable A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ ((A θ₁).map (algebraMap 𝕜 ℂ)))
      (spectrum ℂ ((A θ₂).map (algebraMap 𝕜 ℂ))) := by
  by_contra hnot
  obtain ⟨lam, hlam₁, hlam₂⟩ := Set.not_disjoint_iff.1 hnot
  let ι : 𝕜 →+* ℂ := algebraMap 𝕜 ℂ
  obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ := exists_left_eigenvector_of_mem_spectrum hlam₁
  obtain ⟨v₂, hv₂_ne, hv₂_eig⟩ := exists_left_eigenvector_of_mem_spectrum hlam₂
  have hc_ne : ∀ {θ : P} {v : n → ℂ}, v ≠ 0 → ((A θ).map ι)ᵀ *ᵥ v = lam • v →
      v ⬝ᵥ ((B θ).map ι).col 0 ≠ 0 := fun {θ v} hv hAv hc0 ↦
    (isControllable_iff_pbh (K := ℂ)).mp
      ((isControllable_map_iff ι (A θ) (B θ)).2 (hreach.isControllable θ)) lam v hv hAv <| by
      ext j; rw [Subsingleton.elim j 0]; simpa [Matrix.mulVec, dotProduct, mul_comm] using hc0
  let c₁ : ℂ := v₁ ⬝ᵥ ((B θ₁).map ι).col 0
  let c₂ : ℂ := v₂ ⬝ᵥ ((B θ₂).map ι).col 0
  have hc₁ : c₁ ≠ 0 := hc_ne hv₁_ne hv₁_eig
  have hc₂ : c₂ ≠ 0 := hc_ne hv₂_ne hv₂_eig
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v₁ i₀ ≠ 0 := Function.ne_iff.1 hv₁_ne
  have : NormalSpace P := inferInstance
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := θ₂)) (isClosed_singleton (x := θ₁))
    (Set.disjoint_singleton.2 hne.symm)
  let f : C(P, n → 𝕜) :=
    ⟨fun θ ↦ ((χ θ : ℝ) : 𝕜) • Pi.single (M := fun _ : n ↦ 𝕜) i₀ 1,
      Continuous.smul (f := fun θ ↦ ((χ θ : ℝ) : 𝕜))
        (g := fun _ ↦ Pi.single (M := fun _ : n ↦ 𝕜) i₀ 1)
        (RCLike.continuous_ofReal.comp χ.continuous) continuous_const⟩
  let M : ℝ := ‖c₂‖ * ∑ i : n, ‖v₁ i‖ + ‖c₁‖ * ∑ i : n, ‖v₂ i‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨p, r, hr, hbound⟩ := hreach f (div_pos (norm_pos_iff.2 (mul_ne_zero hc₂ hi₀)) hM_pos)
  let y₁ : n → ℂ := fun i ↦ ι (polyForcedResponse (A θ₁) (B θ₁) p i)
  let y₂ : n → ℂ := fun i ↦ ι (polyForcedResponse (A θ₂) (B θ₂) p i)
  have hrel : c₂ * (v₁ ⬝ᵥ y₁) - c₁ * (v₂ ⬝ᵥ y₂) = 0 := by
    have hy₁ := dotProduct_polyForcedResponse_of_eigenvector (A θ₁) (B θ₁) hv₁_eig p
    have hy₂ := dotProduct_polyForcedResponse_of_eigenvector (A θ₂) (B θ₂) hv₂_eig p
    change v₁ ⬝ᵥ y₁ = ((p 0).map ι).eval lam * c₁ at hy₁
    change v₂ ⬝ᵥ y₂ = ((p 0).map ι).eval lam * c₂ at hy₂
    rw [hy₁, hy₂]; ring
  let f₁ : n → ℂ := Pi.single i₀ 1
  have hmain : c₂ * v₁ i₀ = c₂ * (v₁ ⬝ᵥ (f₁ - y₁)) - c₁ * (v₂ ⬝ᵥ (0 - y₂)) := by
    have hdot₁ : v₁ ⬝ᵥ f₁ = v₁ i₀ := by simp [f₁, dotProduct, Pi.single_apply]
    rw [dotProduct_sub, hdot₁, zero_sub, dotProduct_neg]; linear_combination hrel
  have hb : ∀ (v : n → ℂ) (θ : P) (w : n → ℂ), (∀ i, ι (f θ i) = w i) →
      ‖v ⬝ᵥ (w - fun i ↦ ι (polyForcedResponse (A θ) (B θ) p i))‖ ≤ (∑ i : n, ‖v i‖) * r :=
    fun v θ w hw ↦ by
      have heq : (∑ i : n, v i * (w i - ι (polyForcedResponse (A θ) (B θ) p i))) =
          ∑ i : n, v i * ι ((f θ - polyForcedResponse (A θ) (B θ) p) i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hw i, Pi.sub_apply, map_sub]
      change ‖∑ i : n, v i * (w i - ι (polyForcedResponse (A θ) (B θ) p i))‖ ≤ _
      rw [heq, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_algebraMap' ℂ]
      exact mul_le_mul_of_nonneg_left
        (((norm_le_pi_norm (f θ - polyForcedResponse (A θ) (B θ) p) i).trans
          (norm_sub_rev (f θ) (polyForcedResponse (A θ) (B θ) p)).le).trans (hbound θ))
        (norm_nonneg _)
  have hb₁ : ‖v₁ ⬝ᵥ (f₁ - y₁)‖ ≤ (∑ i : n, ‖v₁ i‖) * r :=
    hb v₁ θ₁ f₁ fun i ↦ by simp [f, f₁, hχ1 (Set.mem_singleton θ₁), Pi.single_apply, ι]
  have hb₂ : ‖v₂ ⬝ᵥ (0 - y₂)‖ ≤ (∑ i : n, ‖v₂ i‖) * r :=
    hb v₂ θ₂ 0 fun i ↦ by simp [f, hχ0 (Set.mem_singleton θ₂), ι]
  have hcontra : ‖c₂ * v₁ i₀‖ ≤ M * r := by
    rw [hmain]
    calc
      ‖c₂ * (v₁ ⬝ᵥ (f₁ - y₁)) - c₁ * (v₂ ⬝ᵥ (0 - y₂))‖
          ≤ ‖c₂‖ * ‖v₁ ⬝ᵥ (f₁ - y₁)‖ + ‖c₁‖ * ‖v₂ ⬝ᵥ (0 - y₂)‖ := by
            simpa only [norm_mul] using norm_sub_le (c₂ * (v₁ ⬝ᵥ (f₁ - y₁))) (c₁ * (v₂ ⬝ᵥ (0 - y₂)))
      _ ≤ ‖c₂‖ * ((∑ i : n, ‖v₁ i‖) * r) + ‖c₁‖ * ((∑ i : n, ‖v₂ i‖) * r) :=
          add_le_add (mul_le_mul_of_nonneg_left hb₁ (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hb₂ (norm_nonneg _))
      _ = (‖c₂‖ * ∑ i : n, ‖v₁ i‖ + ‖c₁‖ * ∑ i : n, ‖v₂ i‖) * r := by ring
      _ ≤ M * r := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
          ((norm_nonneg _).trans (hbound θ₁))
  exact (hcontra.trans_lt ((mul_lt_mul_of_pos_left hr hM_pos).trans_eq
    (mul_div_cancel₀ _ hM_pos.ne'))).false

/-- Necessary condition `(N2)` for single-input discrete-time uniform ensemble reachability on
compact Hausdorff `P`. -/
theorem IsDiscreteUniformEnsembleReachable.disjoint_spectrum_complex_of_fin_one
    [CompactSpace P] [T2Space P] {A : P → Matrix n n 𝕜} {B : P → Matrix n (Fin 1) 𝕜}
    (hreach : IsDiscreteUniformEnsembleReachable A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ ((A θ₁).map (algebraMap 𝕜 ℂ)))
      (spectrum ℂ ((A θ₂).map (algebraMap 𝕜 ℂ))) :=
  (isPolynomialEnsembleReachable_of_discrete hreach).disjoint_spectrum_complex_of_fin_one hne

/-- Necessary condition `(N2)` for single-input continuous-time uniform ensemble reachability of
continuous `(A, B)` on compact Hausdorff `P`. -/
theorem IsContinuousUniformEnsembleReachable.disjoint_spectrum_complex_of_fin_one
    [CompactSpace P] [T2Space P] {A : P → Matrix n n 𝕜} {B : P → Matrix n (Fin 1) 𝕜}
    (hA : Continuous A) (hB : Continuous B)
    (hreach : IsContinuousUniformEnsembleReachable A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ ((A θ₁).map (algebraMap 𝕜 ℂ)))
      (spectrum ℂ ((A θ₂).map (algebraMap 𝕜 ℂ))) :=
  (isPolynomialEnsembleReachable_of_continuous hA hB hreach).disjoint_spectrum_complex_of_fin_one
    hne

/-- Necessary condition `(N2)` for single-input fixed-horizon continuous uniform ensemble
reachability of continuous `(A, B)` on compact Hausdorff `P`. -/
theorem IsContinuousUniformEnsembleReachableAt.disjoint_spectrum_complex_of_fin_one
    [CompactSpace P] [T2Space P] {T : ℝ} {A : P → Matrix n n 𝕜} {B : P → Matrix n (Fin 1) 𝕜}
    (hA : Continuous A) (hB : Continuous B)
    (hreach : IsContinuousUniformEnsembleReachableAt T A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ ((A θ₁).map (algebraMap 𝕜 ℂ)))
      (spectrum ℂ ((A θ₂).map (algebraMap 𝕜 ℂ))) :=
  (isPolynomialEnsembleReachable_of_continuous_at hA hB hreach).disjoint_spectrum_complex_of_fin_one
    hne

/-- Complex specialization of `(N2)` for single-input polynomial ensemble reachability. -/
theorem IsPolynomialEnsembleReachable.disjoint_spectrum_of_fin_one
    [CompactSpace P] [T2Space P] {A : P → Matrix n n ℂ} {B : P → Matrix n (Fin 1) ℂ}
    (hreach : IsPolynomialEnsembleReachable A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)) := by
  simpa using hreach.disjoint_spectrum_complex_of_fin_one hne

/-- Complex specialization of `(N2)` for single-input discrete uniform ensemble reachability. -/
theorem IsDiscreteUniformEnsembleReachable.disjoint_spectrum_of_fin_one
    [CompactSpace P] [T2Space P] {A : P → Matrix n n ℂ} {B : P → Matrix n (Fin 1) ℂ}
    (hreach : IsDiscreteUniformEnsembleReachable A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)) := by
  simpa using hreach.disjoint_spectrum_complex_of_fin_one hne

/-- Complex specialization of `(N2)` for single-input continuous uniform ensemble reachability. -/
theorem IsContinuousUniformEnsembleReachable.disjoint_spectrum_of_fin_one
    [CompactSpace P] [T2Space P] {A : P → Matrix n n ℂ} {B : P → Matrix n (Fin 1) ℂ}
    (hA : Continuous A) (hB : Continuous B)
    (hreach : IsContinuousUniformEnsembleReachable A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)) := by
  simpa using hreach.disjoint_spectrum_complex_of_fin_one hA hB hne

/-- Complex specialization of `(N2)` for single-input fixed-horizon continuous uniform ensemble
reachability. -/
theorem IsContinuousUniformEnsembleReachableAt.disjoint_spectrum_of_fin_one
    [CompactSpace P] [T2Space P] {T : ℝ} {A : P → Matrix n n ℂ} {B : P → Matrix n (Fin 1) ℂ}
    (hA : Continuous A) (hB : Continuous B)
    (hreach : IsContinuousUniformEnsembleReachableAt T A B) {θ₁ θ₂ : P} (hne : θ₁ ≠ θ₂) :
    Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)) := by
  simpa using hreach.disjoint_spectrum_complex_of_fin_one hA hB hne

end SISOSpectralDisjointness

/-! ### 8. Exact reachability impossibility and witnesses -/

section ExactImpossibility

variable {P m 𝕜 : Type*} [Fintype m] [RCLike 𝕜] [TopologicalSpace P] [CompactSpace P] [T2Space P]

private lemma not_finiteDimensional_continuousMap [Infinite P] (n : ℕ) (hn : 0 < n) :
    ¬ FiniteDimensional 𝕜 C(P, Fin n → 𝕜) := by
  classical
  intro hfin
  let d : ℕ := Module.finrank 𝕜 C(P, Fin n → 𝕜)
  let θ : Fin (d + 1) ↪ P := Fin.valEmbedding.trans (Infinite.natEmbedding P)
  let i₀ : Fin n := ⟨0, hn⟩
  have : NormalSpace P := inferInstance
  have hχ : ∀ j : Fin (d + 1),
      ∃ χ : C(P, ℝ), χ (θ j) = 1 ∧ ∀ k : Fin (d + 1), k ≠ j → χ (θ k) = 0 := fun j ↦ by
    let s : Set P := ↑((Finset.univ.erase j : Finset (Fin (d + 1))).image θ)
    have hdisj : Disjoint s {θ j} := by
      rw [Set.disjoint_singleton_right]
      simp only [s, Finset.mem_coe, Finset.mem_image, Finset.mem_erase, not_exists, not_and]
      rintro k ⟨hkj, -⟩ hEq; exact hkj (θ.injective hEq)
    obtain ⟨χ, hχ0, hχ1, _⟩ := exists_continuous_zero_one_of_isClosed
      ((Finset.univ.erase j).image θ).finite_toSet.isClosed (isClosed_singleton (x := θ j)) hdisj
    refine ⟨χ, hχ1 (Set.mem_singleton _), fun k hkj ↦ hχ0 ?_⟩
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase]
    exact ⟨k, ⟨hkj, Finset.mem_univ k⟩, rfl⟩
  choose χ hχ1 hχ0 using hχ
  let e : Fin (d + 1) → C(P, Fin n → 𝕜) := fun j ↦
    ⟨fun p ↦ ((χ j p : ℝ) : 𝕜) • Pi.single (M := fun _ : Fin n ↦ 𝕜) i₀ 1,
      Continuous.smul (f := fun p ↦ ((χ j p : ℝ) : 𝕜))
        (g := fun _ ↦ Pi.single (M := fun _ : Fin n ↦ 𝕜) i₀ 1)
        (RCLike.continuous_ofReal.comp (χ j).continuous) continuous_const⟩
  have hlin : LinearIndependent 𝕜 e := Fintype.linearIndependent_iff.2 fun c hc k ↦ by
    have hk := congrFun (DFunLike.congr_fun hc (θ k)) i₀
    simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_zero, Pi.zero_apply, e, ContinuousMap.coe_mk, smul_eq_mul] at hk
    have hsum : (∑ j : Fin (d + 1),
        c j * (((χ j (θ k) : ℝ) : 𝕜) * Pi.single (M := fun _ : Fin n ↦ 𝕜) i₀ 1 i₀)) = c k := by
      rw [Finset.sum_eq_single k]
      · simp [hχ1 k]
      · intro j _ hjk; simp [hχ0 j k hjk.symm]
      · intro hmem; exact (hmem (Finset.mem_univ k)).elim
    rwa [hsum] at hk
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

private noncomputable def polyResponseLM {n : ℕ} {A : P → Matrix (Fin n) (Fin n) 𝕜}
    {B : P → Matrix (Fin n) m 𝕜} (hA : Continuous A) (hB : Continuous B) (N : ℕ) :
    (m → Fin N → 𝕜) →ₗ[𝕜] C(P, Fin n → 𝕜) where
  toFun c := ⟨fun θ ↦ polyForcedResponse (A θ) (B θ)
      (fun j ↦ ∑ k : Fin N, Polynomial.C (c j k) * Polynomial.X ^ (k : ℕ)),
    continuous_polyForcedResponse hA hB
      (fun j ↦ ∑ k : Fin N, Polynomial.C (c j k) * Polynomial.X ^ (k : ℕ))⟩
  map_add' c₁ c₂ := by
    ext θ i
    let p₁ : m → 𝕜[X] := fun j ↦ ∑ k : Fin N, Polynomial.C (c₁ j k) * Polynomial.X ^ (k : ℕ)
    let p₂ : m → 𝕜[X] := fun j ↦ ∑ k : Fin N, Polynomial.C (c₂ j k) * Polynomial.X ^ (k : ℕ)
    have hp : (fun j ↦ ∑ k : Fin N, Polynomial.C ((c₁ + c₂) j k) * Polynomial.X ^ (k : ℕ)) =
        p₁ + p₂ := by funext j; simp [p₁, p₂, ← Finset.sum_add_distrib, map_add, add_mul]
    change polyForcedResponse (A θ) (B θ) _ i =
      (polyForcedResponse (A θ) (B θ) p₁ + polyForcedResponse (A θ) (B θ) p₂) i
    rw [hp, polyForcedResponse_add]
  map_smul' r c := by
    ext θ i
    let p : m → 𝕜[X] := fun j ↦ ∑ k : Fin N, Polynomial.C (c j k) * Polynomial.X ^ (k : ℕ)
    have hp : (fun j ↦ ∑ k : Fin N, Polynomial.C ((r • c) j k) * Polynomial.X ^ (k : ℕ)) =
        r • p := by funext j; simp [p, Finset.smul_sum, Polynomial.smul_eq_C_mul, mul_assoc]
    change polyForcedResponse (A θ) (B θ) _ i = (r • polyForcedResponse (A θ) (B θ) p) i
    rw [hp, polyForcedResponse_smul]

/-- On an infinite compact Hausdorff parameter space `P`, exact polynomial ensemble reachability
is impossible in any positive state dimension `n > 0`. -/
theorem not_exact_polyForcedResponse_of_infinite [Infinite P] {n : ℕ} (hn : 0 < n)
    {A : P → Matrix (Fin n) (Fin n) 𝕜} {B : P → Matrix (Fin n) m 𝕜}
    (hA : Continuous A) (hB : Continuous B) :
    ¬ ∀ f : C(P, Fin n → 𝕜), ∃ p : m → 𝕜[X],
      ∀ θ : P, polyForcedResponse (A θ) (B θ) p = f θ := by
  classical
  intro hexact
  let V : ℕ → Submodule 𝕜 C(P, Fin n → 𝕜) := fun N ↦ LinearMap.range (polyResponseLM hA hB N)
  have hcov : ⋃ N : ℕ, (V N : Set C(P, Fin n → 𝕜)) = Set.univ := by
    refine Set.eq_univ_of_forall fun f ↦ Set.mem_iUnion.2 ?_
    obtain ⟨p, hp⟩ := hexact f
    let N : ℕ := 1 + ∑ j : m, (p j).natDegree
    refine ⟨N, fun j k ↦ (p j).coeff (k : ℕ), ?_⟩
    ext θ i
    have hdeg : ∀ j : m, (p j).natDegree < N := fun j ↦ (Finset.single_le_sum
      (f := fun j' : m ↦ (p j').natDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans_lt (by omega)
    have hpeq :
        (fun j ↦ ∑ k : Fin N, Polynomial.C ((p j).coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ)) =
          p := by
      funext j
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Polynomial.C ((p j).coeff k) * Polynomial.X ^ k)]
      exact ((p j).as_sum_range_C_mul_X_pow' (hdeg j)).symm
    change polyForcedResponse (A θ) (B θ) _ i = f θ i; rw [hpeq, hp θ]
  obtain ⟨N, hN⟩ := nonempty_interior_of_iUnion_of_closed
    (fun N ↦ Submodule.isClosed_of_finiteDimensional (V N)) hcov
  have htop : V N = ⊤ := (V N).eq_top_of_nonempty_interior' hN
  have hfin_top : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 C(P, Fin n → 𝕜)) :=
    htop ▸ (inferInstance : FiniteDimensional 𝕜 (V N))
  exact not_finiteDimensional_continuousMap (P := P) (𝕜 := 𝕜) n hn
    Submodule.topEquiv.finiteDimensional

/-- On an infinite compact Hausdorff parameter space `P`, exact discrete-time ensemble reachability
is impossible in any positive state dimension `n > 0`. -/
theorem not_exact_controlTrajectory_of_infinite [Infinite P] {n : ℕ} (hn : 0 < n)
    {A : P → Matrix (Fin n) (Fin n) 𝕜} {B : P → Matrix (Fin n) m 𝕜}
    (hA : Continuous A) (hB : Continuous B) :
    ¬ ∀ f : C(P, Fin n → 𝕜), ∃ (T : ℕ) (u : ℕ → m → 𝕜),
      ∀ θ : P, controlTrajectory (A θ) (B θ) 0 u T = f θ := fun hexact ↦
  not_exact_polyForcedResponse_of_infinite hn hA hB fun f ↦
    let ⟨T, u, hu⟩ := hexact f
    ⟨fun j ↦ ∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k,
      fun θ ↦ by rw [polyForcedResponse_eq_controlTrajectory, hu θ]⟩

omit [T2Space P] in
private lemma isCompact_closure_continuousForcedResponse_ball {n : ℕ}
    {A : P → Matrix (Fin n) (Fin n) 𝕜} {B : P → Matrix (Fin n) m 𝕜}
    (hA : Continuous A) (hB : Continuous B) (T N : ℕ) :
    IsCompact (closure {f : C(P, Fin n → 𝕜) |
      ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 (T : ℝ) ∧
        (∫ s in (0 : ℝ)..(T : ℝ), ‖u s‖) ≤ (N : ℝ) ∧
        ∀ θ : P, continuousForcedResponse (A θ) (B θ) (T : ℝ) u = f θ}) := by
  let S : Set C(P, Fin n → 𝕜) := {f | ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 (T : ℝ) ∧
    (∫ s in (0 : ℝ)..(T : ℝ), ‖u s‖) ≤ (N : ℝ) ∧
    ∀ θ : P, continuousForcedResponse (A θ) (B θ) (T : ℝ) u = f θ}
  let e := ContinuousMap.isometryEquivBoundedOfCompact P (Fin n → 𝕜)
  let A' : Set (BoundedContinuousFunction P (Fin n → 𝕜)) := e '' S
  let M : P → ℝ → Matrix (Fin n) m 𝕜 := fun θ s ↦
    NormedSpace.exp (((T : ℝ) - s : ℝ) • A θ) * B θ
  have hM_cont : Continuous (Function.uncurry M) := by
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_snd).smul (hA.comp continuous_fst))).matrix_mul
      (hB.comp continuous_fst)
  have : CompactSpace (P × Set.Icc (0 : ℝ) (T : ℝ)) := inferInstance
  obtain ⟨K, hK_nonneg, hK⟩ := exists_entry_sum_bound_of_continuous (P × Set.Icc (0 : ℝ) (T : ℝ))
    (hM_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have hM_int : ∀ (θ : P) {u : ℝ → m → 𝕜}, IntervalIntegrable u volume 0 (T : ℝ) →
      IntervalIntegrable (fun s ↦ M θ s *ᵥ u s) volume 0 (T : ℝ) := fun θ {_} hu ↦
    intervalIntegrable_continuous_matrix_mulVec
      (hM_cont.comp (continuous_const.prodMk continuous_id)) hu
  have hM_eq : ∀ (θ : P) (u : ℝ → m → 𝕜),
      (fun s ↦ NormedSpace.exp (((T : ℝ) - s : ℝ) • A θ) *ᵥ (B θ *ᵥ u s)) =
        fun s ↦ M θ s *ᵥ u s := fun θ u ↦ funext fun s ↦ by simp [M, mulVec_mulVec]
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hin_ball : ∀ (g : BoundedContinuousFunction P (Fin n → 𝕜)) (θ : P),
      g ∈ A' → g θ ∈ Metric.closedBall (0 : Fin n → 𝕜) (K * (N : ℝ)) := by
    rintro g θ ⟨f, ⟨u, hu, hu_norm, hf⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖f θ‖ ≤ K * (N : ℝ)
    rw [← hf θ, continuousForcedResponse_def, hM_eq θ u]
    refine ((intervalIntegral.norm_integral_le_integral_norm (μ := volume) hT0
      (f := fun s ↦ M θ s *ᵥ u s)).trans (intervalIntegral.integral_mono_on hT0
        (hM_int θ hu).norm (hu.norm.const_mul K) fun s hs ↦
          (norm_matrix_mulVec_le (M θ s) (u s)).trans
            (mul_le_mul_of_nonneg_right (hK (θ, ⟨s, hs⟩)) (norm_nonneg _)))).trans ?_
    exact (intervalIntegral.integral_const_mul K _).symm ▸
      mul_le_mul_of_nonneg_left hu_norm hK_nonneg
  have hequi : Equicontinuous
      (fun (g : A') (θ : P) ↦ (g : BoundedContinuousFunction P (Fin n → 𝕜)) θ) := by
    intro θ₀; rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    let C : ℝ := (Fintype.card (Fin n) : ℝ) * (Fintype.card m : ℝ) * (N : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := ε / C
    let Mpi : P → ℝ → (Fin n → m → 𝕜) := fun θ s ↦ M θ s
    have hMpi_cont : Continuous (Function.uncurry Mpi) := continuous_pi fun i ↦
      continuous_pi fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
    obtain ⟨v, hv_mem, hv_bound⟩ := isCompact_uIcc.mem_uniformity_of_prod hMpi_cont.continuousOn
      (Set.mem_univ θ₀) (Metric.dist_mem_uniformity (div_pos hε hC_pos))
    rw [nhdsWithin_univ] at hv_mem
    refine Filter.eventually_of_mem hv_mem fun θ hθ ↦ ?_
    rintro ⟨g, f, ⟨u, hu, hu_norm, hf⟩, rfl⟩
    change dist (f θ₀) (f θ) < ε
    rw [dist_comm, dist_eq_norm, ← hf θ, ← hf θ₀, continuousForcedResponse_def,
      continuousForcedResponse_def, hM_eq θ u, hM_eq θ₀ u,
      ← intervalIntegral.integral_sub (hM_int θ hu) (hM_int θ₀ hu)]
    have hsub_eq' : (fun s ↦ M θ s *ᵥ u s - M θ₀ s *ᵥ u s) = fun s ↦ (M θ s - M θ₀ s) *ᵥ u s :=
      funext fun s ↦ (sub_mulVec _ _ _).symm
    rw [hsub_eq']
    have hsub_int : IntervalIntegrable (fun s ↦ (M θ s - M θ₀ s) *ᵥ u s) volume 0 (T : ℝ) :=
      intervalIntegrable_continuous_matrix_mulVec ((hM_cont.comp (continuous_const.prodMk
        continuous_id)).sub (hM_cont.comp (continuous_const.prodMk continuous_id))) hu
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hT0
      (f := fun s ↦ (M θ s - M θ₀ s) *ᵥ u s)
    have h2 : (∫ s in (0 : ℝ)..(T : ℝ), ‖(M θ s - M θ₀ s) *ᵥ u s‖) ≤
        ∫ s in (0 : ℝ)..(T : ℝ), (Fintype.card (Fin n) : ℝ) * (Fintype.card m : ℝ) * δ * ‖u s‖ := by
      refine intervalIntegral.integral_mono_on hT0 hsub_int.norm (hu.norm.const_mul _) fun s hs ↦ ?_
      have hdist : ‖Mpi θ s - Mpi θ₀ s‖ < δ := by
        simpa only [Set.mem_ofPred_eq, dist_eq_norm, Function.uncurry] using
          hv_bound θ hθ s (Set.Icc_subset_uIcc hs)
      refine ((norm_matrix_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          ((norm_le_pi_norm ((Mpi θ s - Mpi θ₀ s) i) j).trans
            (norm_le_pi_norm (Mpi θ s - Mpi θ₀ s) i)).trans hdist.le)
        (norm_nonneg _))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hlt : (Fintype.card (Fin n) : ℝ) * (Fintype.card m : ℝ) * (N : ℝ) < C := by
      dsimp [C]; linarith
    refine ((h1.trans h2).trans_eq (intervalIntegral.integral_const_mul _ _)).trans_lt ?_
    exact ((mul_le_mul_of_nonneg_left hu_norm (by positivity)).trans_eq (by ring)).trans_lt
      ((mul_lt_mul_of_pos_right hlt (div_pos hε hC_pos)).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
  have hcomp_A' : IsCompact (closure A') := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : Fin n → 𝕜) (K * (N : ℝ))) (isCompact_closedBall _ _) A' hin_ball hequi
  have h_img : closure S = e.symm.toHomeomorph '' closure A' := by
    rw [e.symm.toHomeomorph.image_closure A']; congr 1; ext x; simp [A']
  change IsCompact (closure S); rw [h_img]; exact hcomp_A'.image e.symm.continuous

omit [CompactSpace P] [T2Space P] in
private lemma integral_zero_to_T_indicator_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d T : ℝ} (hd0 : 0 ≤ d) (hdT : d ≤ T) {F : ℝ → E} (G : ℝ → E)
    (hF : IntervalIntegrable F volume d T)
    (hG0 : ∀ s ∈ Set.Ioc 0 d, G s = 0) (hGF : ∀ s ∈ Set.Ioc d T, G s = F s) :
    IntervalIntegrable G volume 0 T ∧ (∫ s in (0 : ℝ)..T, G s) = ∫ s in d..T, F s := by
  have hG_left : IntegrableOn G (Set.Ioc 0 d) volume := (integrableOn_zero (μ := volume)).congr_fun
    (fun s hs ↦ (hG0 s hs).symm) measurableSet_Ioc
  have hG_right : IntegrableOn G (Set.Ioc d T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hdT).1 hF).congr_fun
      (fun s hs ↦ (hGF s hs).symm) measurableSet_Ioc
  have hG_int : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hd0.trans hdT)).2
      (Set.Ioc_union_Ioc_eq_Ioc hd0 hdT ▸ hG_left.union hG_right)
  refine ⟨hG_int, ?_⟩
  have hd_mem : d ∈ Set.uIcc 0 T := Set.uIcc_of_le (hd0.trans hdT) ▸ ⟨hd0, hdT⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hG_int.mono_set (Set.uIcc_subset_uIcc_left hd_mem))
    (hG_int.mono_set (Set.uIcc_subset_uIcc_right hd_mem))
  have h0 : (∫ s in (0 : ℝ)..d, G s) = 0 :=
    (intervalIntegral.integral_of_le hd0).trans (setIntegral_eq_zero_of_forall_eq_zero hG0)
  have hr : (∫ s in d..T, G s) = ∫ s in d..T, F s := by
    rw [intervalIntegral.integral_of_le hdT, intervalIntegral.integral_of_le hdT]
    exact setIntegral_congr_fun measurableSet_Ioc hGF
  rw [← hsplit, h0, zero_add, hr]

omit [TopologicalSpace P] [CompactSpace P] [T2Space P] in
private lemma continuousForcedResponse_shift_nat {n : ℕ} (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (B : P → Matrix (Fin n) m 𝕜) {T' : ℝ} (hT' : 0 < T') {u : ℝ → m → 𝕜}
    (hu : IntervalIntegrable u volume 0 T') :
    let T : ℕ := Nat.ceil T'
    ∃ v : ℝ → m → 𝕜, IntervalIntegrable v volume 0 (T : ℝ) ∧
      (∫ s in (0 : ℝ)..(T : ℝ), ‖v s‖) = (∫ r in (0 : ℝ)..T', ‖u r‖) ∧
      ∀ θ : P, continuousForcedResponse (A θ) (B θ) (T : ℝ) v =
        continuousForcedResponse (A θ) (B θ) T' u := by
  intro T
  let d : ℝ := (T : ℝ) - T'
  have hd0 : 0 ≤ d := sub_nonneg.2 (Nat.le_ceil T')
  have hdT : d ≤ (T : ℝ) := by dsimp [d]; linarith
  let v : ℝ → m → 𝕜 := Set.indicator (Set.Ioc d (T : ℝ)) (fun s ↦ u (s - d))
  have hu_comp : IntervalIntegrable (fun s ↦ u (s - d)) volume d (T : ℝ) := by
    simpa [d] using hu.comp_sub_right d
  have hv0 : ∀ s ∈ Set.Ioc 0 d, v s = 0 := fun s hs ↦ by simp [v, hs.2]
  have hvF : ∀ s ∈ Set.Ioc d (T : ℝ), v s = u (s - d) := fun s hs ↦ Set.indicator_of_mem hs _
  refine ⟨v, (integral_zero_to_T_indicator_Ioc hd0 hdT v hu_comp hv0 hvF).1, ?_, fun θ ↦ ?_⟩
  · have hn := (integral_zero_to_T_indicator_Ioc hd0 hdT (fun s ↦ ‖v s‖) hu_comp.norm
      (fun s hs ↦ by rw [hv0 s hs, norm_zero]) (fun s hs ↦ by rw [hvF s hs])).2
    rw [hn, intervalIntegral.integral_comp_sub_right (fun r ↦ ‖u r‖) d]; simp [d]
  · let F : ℝ → Fin n → 𝕜 :=
      fun s ↦ (NormedSpace.exp ((T' - (s - d) : ℝ) • A θ) * B θ) *ᵥ u (s - d)
    let G : ℝ → Fin n → 𝕜 := fun s ↦ NormedSpace.exp (((T : ℝ) - s : ℝ) • A θ) *ᵥ (B θ *ᵥ v s)
    have hcont0 : Continuous fun r : ℝ ↦ NormedSpace.exp ((T' - r : ℝ) • A θ) * B θ := by
      open scoped Matrix.Norms.Operator in
      exact (NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)).matrix_mul continuous_const
    have hF_int : IntervalIntegrable F volume d (T : ℝ) := by
      simpa [F, d] using (intervalIntegrable_continuous_matrix_mulVec hcont0 hu).comp_sub_right d
    have hG_eq := (integral_zero_to_T_indicator_Ioc hd0 hdT G hF_int
      (fun s hs ↦ by dsimp [G]; rw [hv0 s hs, mulVec_zero, mulVec_zero])
      (fun s hs ↦ by
        dsimp [G, F]
        rw [hvF s hs, ← mulVec_mulVec, show (T : ℝ) - s = T' - (s - d) by dsimp [d]; ring])).2
    rw [continuousForcedResponse_def, continuousForcedResponse_def, hG_eq]
    have hsub := intervalIntegral.integral_comp_sub_right (a := d) (b := (T : ℝ))
      (fun r ↦ (NormedSpace.exp ((T' - r : ℝ) • A θ) * B θ) *ᵥ u r) d
    simp only [d, sub_self, sub_sub_cancel] at hsub; simpa only [F, mulVec_mulVec] using hsub

/-- On an infinite compact Hausdorff parameter space `P`, exact continuous-time $L^1$ ensemble
reachability is impossible in any positive state dimension `n > 0`. -/
theorem not_exact_continuousForcedResponse_of_infinite [Infinite P] {n : ℕ} (hn : 0 < n)
    {A : P → Matrix (Fin n) (Fin n) 𝕜} {B : P → Matrix (Fin n) m 𝕜}
    (hA : Continuous A) (hB : Continuous B) :
    ¬ ∀ f : C(P, Fin n → 𝕜), ∃ (T : ℝ), 0 < T ∧ ∃ u : ℝ → m → 𝕜,
      IntervalIntegrable u volume 0 T ∧
      ∀ θ : P, continuousForcedResponse (A θ) (B θ) T u = f θ := by
  intro hexact
  let S : ℕ → ℕ → Set C(P, Fin n → 𝕜) := fun T N ↦
    {f | ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 (T : ℝ) ∧
      (∫ s in (0 : ℝ)..(T : ℝ), ‖u s‖) ≤ (N : ℝ) ∧
      ∀ θ : P, continuousForcedResponse (A θ) (B θ) (T : ℝ) u = f θ}
  have hint_empty : ∀ (T N : ℕ), interior (closure (S T N)) = ∅ := fun T N ↦ by
    rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hf)
    have hcompact_ball : IsCompact (Metric.closedBall f (r / 2)) :=
      (isCompact_closure_continuousForcedResponse_ball hA hB T N).of_isClosed_subset
        Metric.isClosed_closedBall ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans
          hr_sub)
    exact not_finiteDimensional_continuousMap (P := P) (𝕜 := 𝕜) n hn
      (FiniteDimensional.of_isCompact_closedBall 𝕜 (half_pos hr_pos) hcompact_ball)
  have hcov : ⋃ p : ℕ × ℕ, closure (S p.1 p.2) = Set.univ := by
    refine Set.eq_univ_of_forall fun f ↦ Set.mem_iUnion.2 ?_
    obtain ⟨T', hT'_pos, u, hu, hf⟩ := hexact f
    obtain ⟨v, hv_int, hv_norm, hv_eq⟩ := continuousForcedResponse_shift_nat A B hT'_pos hu
    refine ⟨(Nat.ceil T', Nat.ceil (∫ r in (0 : ℝ)..T', ‖u r‖)),
      subset_closure ⟨v, hv_int, hv_norm ▸ Nat.le_ceil _, fun θ ↦ (hv_eq θ).trans (hf θ)⟩⟩
  obtain ⟨p, hp⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcov
  rw [hint_empty p.1 p.2] at hp; exact hp.ne_empty rfl

end ExactImpossibility

section Witnesses

/-- Positive parallel-connection witness on `Bool` with `Fin 2` state dimension: the two-mode
oscillator/amplifier family with distinct eigenvalues `±1` (`false`) and `±2` (`true`) is
controllable as a parallel block and hence polynomially, discretely, and continuously uniformly
ensemble reachable. -/
theorem isUniformEnsembleReachable_bool_fin_two_witness :
    let A : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then (if b then 4 else 1) else 0
    let B : Bool → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ singleInputFinTwo
    IsControllable (parallelBlockA A) (parallelBlockB B) ∧
      IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      (∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B) := by
  intro A B
  have hctrl : IsControllable (parallelBlockA A) (parallelBlockB B) := by
    rw [← isControllable_map_iff (algebraMap ℝ ℂ), isControllable_iff_pbh]
    intro lam v hv_ne heig hBv
    have h0f : v (1, false) = lam * v (0, false) := by
      simpa [A, Matrix.mulVec, dotProduct, parallelBlockA_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fintype.sum_bool] using congrFun heig (0, false)
    have h1f : v (0, false) = lam * v (1, false) := by
      simpa [A, Matrix.mulVec, dotProduct, parallelBlockA_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fintype.sum_bool] using congrFun heig (1, false)
    have h0t : (4 : ℂ) * v (1, true) = lam * v (0, true) := by
      simpa [A, Matrix.mulVec, dotProduct, parallelBlockA_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fintype.sum_bool] using congrFun heig (0, true)
    have h1t : v (0, true) = lam * v (1, true) := by
      simpa [A, Matrix.mulVec, dotProduct, parallelBlockA_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fintype.sum_bool] using congrFun heig (1, true)
    have hsum : v (1, false) + v (1, true) = 0 := by
      simpa [B, Matrix.mulVec, dotProduct, parallelBlockB_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fintype.sum_bool, add_comm] using congrFun hBv 0
    have hv1f : v (1, false) = 0 := by
      by_contra hf
      have ht : v (1, true) ≠ 0 := fun h0 ↦ hf (by linear_combination hsum - h0)
      have h1 : 1 - lam ^ 2 = 0 :=
        (mul_eq_zero.1 (by linear_combination h0f + lam * h1f :
          (1 - lam ^ 2) * v (1, false) = 0)).resolve_right hf
      have h4 : 4 - lam ^ 2 = 0 :=
        (mul_eq_zero.1 (by linear_combination h0t + lam * h1t :
          (4 - lam ^ 2) * v (1, true) = 0)).resolve_right ht
      norm_num [show lam ^ 2 = 1 by linear_combination -h1] at h4
    have hv1t : v (1, true) = 0 := by linear_combination hsum - hv1f
    apply hv_ne; ext ⟨i, b⟩; fin_cases i <;> cases b <;> simp [h1f, h1t, hv1f, hv1t]
  exact ⟨hctrl, (isControllable_parallelBlock_iff_isPolynomialEnsembleReachable A B).mp hctrl,
    (isControllable_parallelBlock_iff_isDiscreteUniformEnsembleReachable A B).mp hctrl,
    (isControllable_parallelBlock_iff_isContinuousUniformEnsembleReachable A B).mp hctrl,
    fun T hT ↦ (isControllable_parallelBlock_iff_isContinuousUniformEnsembleReachableAt A B hT).mp
      hctrl⟩

/-- Negative `(N2)` witness: the $k = 0$ controlled harmonic oscillator on `[-1, 1]` with
$A(\theta) = \begin{pmatrix} 0 & 1 \\ -\theta^2 & 0 \end{pmatrix}$ and $b(\theta) = \binom{0}{1}$
is continuous and pointwise controllable at every $\theta \in [-1, 1]$, yet fails polynomial,
discrete, continuous, and fixed-horizon uniform ensemble reachability because $A(-1)$ and $A(1)$
share the eigenvalue $i$. -/
theorem harmonicOscillator_isControllable_not_ensembleReachable :
    let P := Set.Icc (-1 : ℝ) 1
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -(θ.val ^ 2) else 0
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ singleInputFinTwo
    Continuous A ∧ Continuous B ∧ (∀ θ : P, IsControllable (A θ) (B θ)) ∧
      ¬ IsPolynomialEnsembleReachable A B ∧ ¬ IsDiscreteUniformEnsembleReachable A B ∧
      ¬ IsContinuousUniformEnsembleReachable A B ∧
      ¬ ∃ T : ℝ, IsContinuousUniformEnsembleReachableAt T A B := by
  intro P A B
  have hA : Continuous A := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [A]
    · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
    · exact (continuous_const (y := (1 : ℝ))).congr fun _ ↦ by simp
    · exact (continuous_subtypeVal.pow 2).neg.congr fun _ ↦ by simp
    · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
  have hB : Continuous B := continuous_const
  have hctrl : ∀ θ : P, IsControllable (A θ) (B θ) := fun θ ↦ by
    rw [isControllable_real_iff_pbh]
    intro lam v hv_ne heig hBv
    have hv1 : v 1 = 0 := by
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hBv 0
    have hv0 : v 0 = 0 := by
      simpa [A, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap] using
        congrFun heig 1
    apply hv_ne; ext i; fin_cases i <;> assumption
  let θ₁ : P := ⟨-1, by norm_num [P]⟩
  let θ₂ : P := ⟨1, by norm_num [P]⟩
  have hne : θ₁ ≠ θ₂ := fun h ↦ by have h1 := congrArg Subtype.val h; norm_num [θ₁, θ₂] at h1
  have hI_mem : ∀ θ : P, θ.val ^ 2 = 1 →
      Complex.I ∈ spectrum ℂ ((A θ).map (algebraMap ℝ ℂ)) := fun θ hθ ↦ by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
    let w : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else Complex.I
    refine ⟨w, fun hw0 ↦ by have h0 := congrFun hw0 0; simp [w] at h0, ?_⟩
    ext i; fin_cases i
    · simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hθℂ : (θ.val : ℂ) ^ 2 = 1 := by exact_mod_cast hθ
      simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hθℂ]
  have hnot_disj : ¬ Disjoint (spectrum ℂ ((A θ₁).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((A θ₂).map (algebraMap ℝ ℂ))) :=
    Set.not_disjoint_iff.2 ⟨Complex.I, hI_mem θ₁ (by norm_num [θ₁]), hI_mem θ₂ (by norm_num [θ₂])⟩
  refine ⟨hA, hB, hctrl,
    fun h ↦ hnot_disj (h.disjoint_spectrum_complex_of_fin_one hne),
    fun h ↦ hnot_disj (h.disjoint_spectrum_complex_of_fin_one hne),
    fun h ↦ hnot_disj (h.disjoint_spectrum_complex_of_fin_one hA hB hne),
    fun ⟨_, h⟩ ↦ hnot_disj (h.disjoint_spectrum_complex_of_fin_one hA hB hne)⟩

end Witnesses

end Matrix
