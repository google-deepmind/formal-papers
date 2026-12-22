module

public import PaperLib.Analysis.Calculus.HyperbolicTransition
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Steering

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Ensemble Reachability Foundations, Smooth Bump Mollification, and Necessity

Foundational infrastructure for uniform ensemble reachability of parameter-dependent linear control
systems $(A(\theta), B(\theta))$ over $\mathbb{R}$ or $\mathbb{C}$ (`RCLike 𝕜`):

1. **Ensemble forced responses and parameter continuity**: `Matrix.continuousForcedResponse`,
   `Matrix.polyForcedResponse`, linearity/congruence APIs, identification with
   `Matrix.linearVariationOfConstants` over $\mathbb{R}$, and continuity in $\theta \in P$.
2. **Uniform ensemble reachability predicates**: `Matrix.IsContinuousUniformEnsembleReachableAt`,
   `Matrix.IsContinuousUniformEnsembleReachable`, `Matrix.IsDiscreteUniformEnsembleReachable`, and
   `Matrix.IsPolynomialEnsembleReachable` on general topological spaces `P`, plus `[CompactSpace P]`
   and `sSup` characterizations on nonempty compact parameter spaces.
3. **Polynomial-to-discrete and polynomial-to-continuous transfer**:
   `Matrix.isDiscreteUniformEnsembleReachable_of_poly`, normalized $C^\infty$ bump
   `Matrix.smoothTimeBump`, iterated integration by parts
   `Matrix.continuousForcedResponse_smoothTimeBump_iteratedDeriv`, `Matrix.mollifiedExp`,
   `Matrix.polyBumpControl`, `Matrix.l2_opNorm_mollifiedExp_sub_one_le`, and
   `Matrix.isContinuousUniformEnsembleReachableAt_of_poly`.
4. **Pointwise controllability necessity `(N1)` and `Fin 2` witnesses**: containment in
   `Matrix.reachableSubmodule`, closedness-based `(N1)` necessity for continuous, discrete, and
   polynomial ensemble reachability, and concrete `Fin 2` witnesses and counterexamples.

## Main declarations

- `Matrix.continuousForcedResponse`, `Matrix.polyForcedResponse`,
  `Matrix.continuousForcedResponse_eq_linearVariationOfConstants`,
  `Matrix.continuous_polyForcedResponse`, `Matrix.continuous_controlTrajectory`,
  `Matrix.continuous_continuousForcedResponse`.
- `Matrix.IsContinuousUniformEnsembleReachableAt`, `Matrix.IsContinuousUniformEnsembleReachable`,
  `Matrix.IsDiscreteUniformEnsembleReachable`, `Matrix.IsPolynomialEnsembleReachable`.
- `Matrix.controlTrajectory_eq_polyForcedResponse`,
  `Matrix.isDiscreteUniformEnsembleReachable_of_poly`.
- `Matrix.smoothTimeBump`, `Matrix.mollifiedExp`, `Matrix.polyBumpControl`,
  `Matrix.continuousForcedResponse_smoothTimeBump_iteratedDeriv`,
  `Matrix.continuousForcedResponse_polyBumpControl`, `Matrix.l2_opNorm_mollifiedExp_sub_one_le`,
  `Matrix.isContinuousUniformEnsembleReachableAt_of_poly`,
  `Matrix.isContinuousUniformEnsembleReachable_of_poly`.
- `Matrix.polyForcedResponse_mem_reachableSubmodule`,
  `Matrix.continuousForcedResponse_mem_reachableSubmodule`,
  `Matrix.IsContinuousUniformEnsembleReachableAt.isControllable`,
  `Matrix.IsContinuousUniformEnsembleReachable.isControllable`,
  `Matrix.IsDiscreteUniformEnsembleReachable.isControllable`,
  `Matrix.IsPolynomialEnsembleReachable.isControllable`.
- `Matrix.isPolynomialEnsembleReachable_const_shiftMatrixFinTwo`,
  `Matrix.isDiscreteUniformEnsembleReachable_const_shiftMatrixFinTwo`,
  `Matrix.isContinuousUniformEnsembleReachableAt_const_shiftMatrixFinTwo`,
  `Matrix.not_ensembleReachable_const_one_singleInputFinTwo`,
  `Matrix.const_shiftMatrixFinTwo_isControllable_not_ensembleReachable`.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

namespace Matrix

/-! ### 1. Ensemble forced responses and parameter continuity -/

section Responses

variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

/-- Continuous-time zero-state forced response of $(A, B)$ at horizon $T$ under input
$u : \mathbb{R} \to \mathbb{k}^m$:
$\Phi_T(A, B, u) = \int_0^T e^{(T - s) A} B u(s)\,ds$. -/
noncomputable def continuousForcedResponse (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (T : ℝ)
    (u : ℝ → m → 𝕜) : n → 𝕜 :=
  ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s)

/-- Defining integral formula for `Matrix.continuousForcedResponse`. -/
theorem continuousForcedResponse_def (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (T : ℝ)
    (u : ℝ → m → 𝕜) :
    continuousForcedResponse A B T u =
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s) := rfl

/-- At horizon $T = 0$, `Matrix.continuousForcedResponse` vanishes. -/
@[simp, grind =]
lemma continuousForcedResponse_zero_horizon (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (u : ℝ → m → 𝕜) : continuousForcedResponse A B 0 u = 0 := by simp [continuousForcedResponse]

/-- Under identically zero control $u = 0$, `Matrix.continuousForcedResponse` vanishes. -/
@[simp]
lemma continuousForcedResponse_zero_control (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (T : ℝ) :
    continuousForcedResponse A B T 0 = 0 := by simp [continuousForcedResponse]

private lemma continuous_matrix_exp :
    Continuous (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous

private lemma continuous_exp_sub_mul_const (A : Matrix n n 𝕜) (T : ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((T - s : ℝ) • A) :=
  continuous_matrix_exp.comp ((continuous_const.sub continuous_id).smul continuous_const)

private lemma intervalIntegrable_exp_mulVec_mulVec (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    {T : ℝ} {u : ℝ → m → 𝕜} (hu : IntervalIntegrable u volume 0 T) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s))
      volume 0 T := by
  have hcont_entry : ∀ i : n, ∀ j : m,
      Continuous fun s : ℝ ↦ (NormedSpace.exp ((T - s : ℝ) • A) * B) i j := fun i j ↦ by
    have hmul : Continuous fun s : ℝ ↦ NormedSpace.exp ((T - s : ℝ) • A) * B :=
      (continuous_exp_sub_mul_const A T).matrix_mul continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp hmul)
  have heq : (fun s ↦ NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s)) =
      ∑ i : n, ∑ j : m, fun s ↦
        ((NormedSpace.exp ((T - s : ℝ) • A) * B) i j) •
          Pi.single (M := fun _ : n ↦ 𝕜) i (u s j) := by
    ext s i
    rw [mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let proj : (m → 𝕜) →L[ℝ] (n → 𝕜) :=
    (LinearMap.single ℝ (fun _ : n ↦ 𝕜) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ 𝕜) j)
  have huj : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ 𝕜) i (u s j)) volume 0 T :=
    ⟨proj.integrable_comp hu.1, proj.integrable_comp hu.2⟩
  exact huj.continuousOn_smul (hcont_entry i j).continuousOn

/-- Additivity of `Matrix.continuousForcedResponse` in the control input for interval-integrable
controls. -/
theorem continuousForcedResponse_add (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (T : ℝ)
    {u v : ℝ → m → 𝕜} (hu : IntervalIntegrable u volume 0 T)
    (hv : IntervalIntegrable v volume 0 T) :
    continuousForcedResponse A B T (u + v) =
      continuousForcedResponse A B T u + continuousForcedResponse A B T v := by
  simp only [continuousForcedResponse, Pi.add_apply, mulVec_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_exp_mulVec_mulVec A B hu)
    (intervalIntegrable_exp_mulVec_mulVec A B hv)

/-- Scalar homogeneity of `Matrix.continuousForcedResponse` in the control input over `𝕜`. -/
theorem continuousForcedResponse_smul (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (T : ℝ)
    (c : 𝕜) (u : ℝ → m → 𝕜) :
    continuousForcedResponse A B T (c • u) = c • continuousForcedResponse A B T u := by
  simp only [continuousForcedResponse, Pi.smul_apply, mulVec_smul]
  exact intervalIntegral.integral_smul c _

/-- Locality of `Matrix.continuousForcedResponse` on `Set.uIcc 0 T`. -/
theorem continuousForcedResponse_congr {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {T : ℝ}
    {u v : ℝ → m → 𝕜} (huv : ∀ s ∈ Set.uIcc (0 : ℝ) T, u s = v s) :
    continuousForcedResponse A B T u = continuousForcedResponse A B T v := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [huv s hs]

/-- Over $\mathbb{R}$, `Matrix.continuousForcedResponse A B T u` coincides with the
zero-initial-state `Matrix.linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T`. -/
theorem continuousForcedResponse_eq_linearVariationOfConstants (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) (u : ℝ → m → ℝ) :
    continuousForcedResponse A B T u =
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T := by
  rw [continuousForcedResponse_def, linearVariationOfConstants_def, mulVec_zero, zero_add]

/-- Polynomial forcing response of $(A, B)$ associated with $p : m \to \mathbb{k}[X]$:
$\sum_{j \in m} p_j(A) b_j$, where $b_j = B_{\cdot, j}$ is the $j$-th column of $B$. -/
noncomputable def polyForcedResponse (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (p : m → 𝕜[X]) : n → 𝕜 :=
  ∑ j : m, Polynomial.aeval A (p j) *ᵥ B.col j

/-- Defining sum formula for `Matrix.polyForcedResponse`. -/
theorem polyForcedResponse_def (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (p : m → 𝕜[X]) :
    polyForcedResponse A B p = ∑ j : m, Polynomial.aeval A (p j) *ᵥ B.col j := rfl

/-- Under the zero polynomial tuple $p = 0$, `Matrix.polyForcedResponse` vanishes. -/
@[simp, grind =]
lemma polyForcedResponse_zero (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) :
    polyForcedResponse A B 0 = 0 := by
  simp [polyForcedResponse]

/-- Additivity of `Matrix.polyForcedResponse` in the polynomial tuple $p$. -/
theorem polyForcedResponse_add (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (p q : m → 𝕜[X]) :
    polyForcedResponse A B (p + q) =
      polyForcedResponse A B p + polyForcedResponse A B q := by
  simp only [polyForcedResponse, Pi.add_apply, map_add, add_mulVec, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.polyForcedResponse` in the polynomial tuple $p$ over `𝕜`. -/
theorem polyForcedResponse_smul (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (c : 𝕜)
    (p : m → 𝕜[X]) :
    polyForcedResponse A B (c • p) = c • polyForcedResponse A B p := by
  simp only [polyForcedResponse, Pi.smul_apply, map_smul, smul_mulVec, Finset.smul_sum]

/-- Single-input specialization of `Matrix.polyForcedResponse` for $m = \mathrm{Fin}\,1$. -/
theorem polyForcedResponse_fin_one (A : Matrix n n 𝕜) (B : Matrix n (Fin 1) 𝕜)
    (p : Fin 1 → 𝕜[X]) :
    polyForcedResponse A B p = Polynomial.aeval A (p 0) *ᵥ B.col 0 := by
  simp [polyForcedResponse]

end Responses

section ParameterContinuity

variable {P n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜] [TopologicalSpace P]

/-- Continuity in $\theta \in P$ of `Matrix.controlTrajectory (A θ) (B θ) 0 u T` when `A` and `B`
are continuous. -/
theorem continuous_controlTrajectory {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) (u : ℕ → m → 𝕜) (T : ℕ) :
    Continuous fun θ : P ↦ controlTrajectory (A θ) (B θ) 0 u T := by
  induction T with
  | zero => simp only [controlTrajectory_zero]; exact continuous_const
  | succ k ih =>
    simp only [controlTrajectory_succ]
    exact (hA.matrix_mulVec ih).add (hB.matrix_mulVec continuous_const)

variable [DecidableEq n]

/-- Continuity in $\theta \in P$ of `Matrix.polyForcedResponse (A θ) (B θ) p` when `A` and `B` are
continuous. -/
theorem continuous_polyForcedResponse {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) (p : m → 𝕜[X]) :
    Continuous fun θ : P ↦ polyForcedResponse (A θ) (B θ) p := by
  simp_rw [polyForcedResponse_def]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have haeval : Continuous fun θ : P ↦ Polynomial.aeval (A θ) (p j) := by
    have heq : (fun θ : P ↦ Polynomial.aeval (A θ) (p j)) =
        fun θ : P ↦ ∑ k ∈ Finset.range ((p j).natDegree + 1), (p j).coeff k • A θ ^ k := by
      funext θ
      exact Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _) (A θ)
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_const (y := (p j).coeff k)).smul (hA.pow k)
  exact haeval.matrix_mulVec
    (continuous_pi fun i ↦ (continuous_apply j).comp ((continuous_apply i).comp hB))

private lemma norm_matrix_mulVec_le {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b 𝕜)
    (v : b → 𝕜) :
    ‖M *ᵥ v‖ ≤ ∑ i : a, ∑ j : b, ‖M i j‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hrow : ‖(M *ᵥ v) i‖ ≤ ∑ j : b, ‖M i j‖ * ‖v‖ := by
    change ‖∑ j : b, M i j * v j‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
  exact hrow.trans (Finset.single_le_sum (f := fun r ↦ ∑ j : b, ‖M r j‖ * ‖v‖)
    (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.mem_univ i))

/-- Continuity in $\theta \in P$ of `Matrix.continuousForcedResponse (A θ) (B θ) T u` when `A` and
`B` are continuous and `u` is interval integrable on $0..T$. -/
theorem continuous_continuousForcedResponse {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) {T : ℝ} {u : ℝ → m → 𝕜}
    (hu : IntervalIntegrable u volume 0 T) :
    Continuous fun θ : P ↦ continuousForcedResponse (A θ) (B θ) T u := by
  classical
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let M : P → ℝ → Matrix n m 𝕜 := fun θ s ↦ NormedSpace.exp ((T - s : ℝ) • A θ) * B θ
  have hM_cont : Continuous (Function.uncurry M) :=
    (continuous_matrix_exp.comp
      ((continuous_const.sub continuous_snd).smul (hA.comp continuous_fst))).matrix_mul
      (hB.comp continuous_fst)
  let I : ℝ := ∫ s in Ι (0 : ℝ) T, ‖u s‖
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let C : ℝ := (Fintype.card n : ℝ) * (Fintype.card m : ℝ) * I + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / C
  have hδ_pos : 0 < δ := div_pos hε hC_pos
  have hentry : ∀ (i : n) (j : m), ∃ v ∈ nhds θ₀,
      ∀ θ ∈ v, ∀ s ∈ Set.uIcc (0 : ℝ) T, ‖M θ s i j - M θ₀ s i j‖ < δ := fun i j ↦ by
    let Mij : P → ℝ → 𝕜 := fun θ s ↦ M θ s i j
    have hcomp : Continuous (Function.uncurry Mij) :=
      (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
    obtain ⟨v, hv, hbound⟩ := isCompact_uIcc.mem_uniformity_of_prod hcomp.continuousOn
      (Set.mem_univ θ₀) (Metric.dist_mem_uniformity hδ_pos)
    rw [nhdsWithin_univ] at hv
    refine ⟨v, hv, fun θ hθ s hs ↦ ?_⟩
    simpa only [Set.mem_ofPred_eq, dist_eq_norm, Mij] using hbound θ hθ s hs
  choose v hv_mem hv_bound using hentry
  refine Filter.eventually_of_mem
    (Filter.iInter_mem.2 fun i ↦ Filter.iInter_mem.2 fun j ↦ hv_mem i j) fun θ hθ ↦ ?_
  have hθ_ij : ∀ (i : n) (j : m), θ ∈ v i j := fun i j ↦
    (Set.mem_iInter.1 ((Set.mem_iInter.1 hθ) i)) j
  have hsub_eq : (fun s ↦ (M θ s - M θ₀ s) *ᵥ u s) = fun s ↦
      NormedSpace.exp ((T - s : ℝ) • A θ) *ᵥ (B θ *ᵥ u s) -
        NormedSpace.exp ((T - s : ℝ) • A θ₀) *ᵥ (B θ₀ *ᵥ u s) :=
    funext fun s ↦ by simp [M, sub_mulVec, mulVec_mulVec]
  have hsub_int : IntervalIntegrable (fun s ↦ (M θ s - M θ₀ s) *ᵥ u s) volume 0 T := by
    rw [hsub_eq]
    exact (intervalIntegrable_exp_mulVec_mulVec (A θ) (B θ) hu).sub
      (intervalIntegrable_exp_mulVec_mulVec (A θ₀) (B θ₀) hu)
  have hdiff : continuousForcedResponse (A θ) (B θ) T u -
      continuousForcedResponse (A θ₀) (B θ₀) T u =
      ∫ s in (0 : ℝ)..T, (M θ s - M θ₀ s) *ᵥ u s := by
    rw [continuousForcedResponse_def, continuousForcedResponse_def,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_exp_mulVec_mulVec (A θ) (B θ) hu)
        (intervalIntegrable_exp_mulVec_mulVec (A θ₀) (B θ₀) hu),
      ← hsub_eq]
  rw [dist_eq_norm, hdiff]
  have h1 : ‖∫ s in (0 : ℝ)..T, (M θ s - M θ₀ s) *ᵥ u s‖ ≤
      ∫ s in Ι (0 : ℝ) T, ‖(M θ s - M θ₀ s) *ᵥ u s‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h2 : (∫ s in Ι (0 : ℝ) T, ‖(M θ s - M θ₀ s) *ᵥ u s‖) ≤
      ∫ s in Ι (0 : ℝ) T, (Fintype.card n : ℝ) * (Fintype.card m : ℝ) * δ * ‖u s‖ := by
    refine setIntegral_mono_on hsub_int.norm.def' (hu.norm.def'.const_mul _) measurableSet_uIoc
      fun s hs ↦ ?_
    have hs' : s ∈ Set.uIcc (0 : ℝ) T := Set.uIoc_subset_uIcc hs
    calc ‖(M θ s - M θ₀ s) *ᵥ u s‖
        ≤ ∑ i : n, ∑ j : m, ‖(M θ s - M θ₀ s) i j‖ * ‖u s‖ := norm_matrix_mulVec_le _ _
      _ ≤ ∑ i : n, ∑ j : m, δ * ‖u s‖ := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hv_bound i j θ (hθ_ij i j) s hs').le (norm_nonneg _)
      _ = (Fintype.card n : ℝ) * (Fintype.card m : ℝ) * δ * ‖u s‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : (∫ s in Ι (0 : ℝ) T, (Fintype.card n : ℝ) * (Fintype.card m : ℝ) * δ * ‖u s‖) =
      (Fintype.card n : ℝ) * (Fintype.card m : ℝ) * δ * I := by
    rw [integral_const_mul, mul_assoc]
  calc ‖∫ s in (0 : ℝ)..T, (M θ s - M θ₀ s) *ᵥ u s‖
      ≤ (Fintype.card n : ℝ) * (Fintype.card m : ℝ) * δ * I := (h1.trans h2).trans_eq h3
    _ = ((Fintype.card n : ℝ) * (Fintype.card m : ℝ) * I) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end ParameterContinuity

/-! ### 2. Uniform ensemble reachability predicates -/

section DiscretePredicate

variable {P n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜] [TopologicalSpace P]

/-- A parameter-dependent linear system $(A(\theta), B(\theta))_{\theta \in P}$ is
*discretely uniformly ensemble reachable* if for every $f \in C(P, \mathbb{k}^n)$ and
$\varepsilon > 0$ there exist $T > 0$ and a parameter-independent sequence $u : \mathbb{N} \to
\mathbb{k}^m$ achieving uniform approximation error strictly below $\varepsilon$. -/
def IsDiscreteUniformEnsembleReachable (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) : Prop :=
  ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
    ∃ T : ℕ, 0 < T ∧ ∃ u : ℕ → m → 𝕜,
      ∃ r < ε, ∀ θ : P, ‖controlTrajectory (A θ) (B θ) 0 u T - f θ‖ ≤ r

/-- Defining proposition for `Matrix.IsDiscreteUniformEnsembleReachable`. -/
theorem isDiscreteUniformEnsembleReachable_def (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) :
    IsDiscreteUniformEnsembleReachable A B =
      (∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ T : ℕ, 0 < T ∧ ∃ u : ℕ → m → 𝕜,
          ∃ r < ε, ∀ θ : P, ‖controlTrajectory (A θ) (B θ) 0 u T - f θ‖ ≤ r) := rfl

end DiscretePredicate

section Predicates

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
  [TopologicalSpace P]

/-- A parameter-dependent linear system $(A(\theta), B(\theta))_{\theta \in P}$ is
*continuously uniformly ensemble reachable at horizon $T$* if every $f \in C(P, \mathbb{k}^n)$ can
be uniformly approximated within any $\varepsilon > 0$ using a parameter-independent
interval-integrable input $u$ on $[0, T]$. -/
def IsContinuousUniformEnsembleReachableAt (T : ℝ) (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) : Prop :=
  ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
    ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
      ∃ r < ε, ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤ r

/-- Defining proposition for `Matrix.IsContinuousUniformEnsembleReachableAt`. -/
theorem isContinuousUniformEnsembleReachableAt_def (T : ℝ) (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) :
    IsContinuousUniformEnsembleReachableAt T A B =
      (∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          ∃ r < ε, ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤ r) := rfl

/-- A parameter-dependent linear system $(A(\theta), B(\theta))_{\theta \in P}$ is
*continuously uniformly ensemble reachable* if for every $f \in C(P, \mathbb{k}^n)$ and
$\varepsilon > 0$ there exist $T > 0$ and a parameter-independent interval-integrable input $u$ on
$[0, T]$ achieving uniform approximation error strictly below $\varepsilon$. -/
def IsContinuousUniformEnsembleReachable (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) : Prop :=
  ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
      ∃ r < ε, ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤ r

/-- Defining proposition for `Matrix.IsContinuousUniformEnsembleReachable`. -/
theorem isContinuousUniformEnsembleReachable_def (A : P → Matrix n n 𝕜)
    (B : P → Matrix n m 𝕜) :
    IsContinuousUniformEnsembleReachable A B =
      (∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          ∃ r < ε, ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ ≤ r) := rfl

/-- A parameter-dependent linear system $(A(\theta), B(\theta))_{\theta \in P}$ is
*polynomially ensemble reachable* if every $f \in C(P, \mathbb{k}^n)$ can be uniformly approximated
within any $\varepsilon > 0$ by polynomial forcing $\theta \mapsto \sum_j p_j(A(\theta))
B(\theta)_{\cdot, j}$ for some $p : m \to \mathbb{k}[X]$. -/
def IsPolynomialEnsembleReachable (A : P → Matrix n n 𝕜) (B : P → Matrix n m 𝕜) : Prop :=
  ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
    ∃ p : m → 𝕜[X],
      ∃ r < ε, ∀ θ : P, ‖polyForcedResponse (A θ) (B θ) p - f θ‖ ≤ r

/-- Defining proposition for `Matrix.IsPolynomialEnsembleReachable`. -/
theorem isPolynomialEnsembleReachable_def (A : P → Matrix n n 𝕜) (B : P → Matrix n m 𝕜) :
    IsPolynomialEnsembleReachable A B =
      (∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ p : m → 𝕜[X],
          ∃ r < ε, ∀ θ : P, ‖polyForcedResponse (A θ) (B θ) p - f θ‖ ≤ r) := rfl

/-- Uniform continuous-time ensemble reachability at a positive fixed horizon $T > 0$ implies
uniform continuous-time ensemble reachability. -/
theorem IsContinuousUniformEnsembleReachableAt.isContinuousUniformEnsembleReachable {T : ℝ}
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hT : 0 < T)
    (h : IsContinuousUniformEnsembleReachableAt T A B) :
    IsContinuousUniformEnsembleReachable A B := by
  intro f ε hε
  obtain ⟨u, hu, r, hr, hbound⟩ := h f hε
  exact ⟨T, hT, u, hu, r, hr, hbound⟩

private lemma exists_le_lt_iff_forall_lt_of_continuous [CompactSpace P] {g : P → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    (∃ r < ε, ∀ θ : P, g θ ≤ r) ↔ ∀ θ : P, g θ < ε := by
  refine ⟨fun ⟨r, hr, hle⟩ θ ↦ (hle θ).trans_lt hr, fun hlt ↦ ?_⟩
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨0, hε, fun θ ↦ (hP.false θ).elim⟩
  · obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
    exact ⟨g θ₀, hlt θ₀, fun θ ↦ hmax (Set.mem_univ θ)⟩

private lemma exists_le_lt_iff_sSup_lt_of_continuous [Nonempty P] [CompactSpace P] {g : P → ℝ}
    (hg : Continuous g) {ε : ℝ} :
    (∃ r < ε, ∀ θ : P, g θ ≤ r) ↔ sSup (Set.range g) < ε :=
  ⟨fun ⟨_, hr, hle⟩ ↦ (csSup_le (Set.range_nonempty g) (Set.forall_mem_range.2 hle)).trans_lt hr,
    fun hsup ↦ ⟨sSup (Set.range g), hsup,
      fun θ ↦ le_csSup (isCompact_range hg).bddAbove (Set.mem_range_self θ)⟩⟩

/-- On a compact parameter space `P` with continuous `(A, B)`, uniform continuous-time ensemble
reachability at horizon `T` is equivalent to pointwise error strictly below `ε`. -/
theorem isContinuousUniformEnsembleReachableAt_iff_forall_lt [CompactSpace P] {T : ℝ}
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsContinuousUniformEnsembleReachableAt T A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ < ε :=
  ⟨fun h f {_} hε ↦ let ⟨u, hu, _, hr, hle⟩ := h f hε; ⟨u, hu, fun θ ↦ (hle θ).trans_lt hr⟩,
    fun h f {_} hε ↦ let ⟨u, hu, hlt⟩ := h f hε; ⟨u, hu, (exists_le_lt_iff_forall_lt_of_continuous
      ((continuous_continuousForcedResponse hA hB hu).sub f.continuous).norm hε).2 hlt⟩⟩

/-- On a nonempty compact parameter space `P` with continuous `(A, B)`, uniform continuous-time
ensemble reachability at horizon `T` is equivalent to `sSup` norm error strictly below `ε`. -/
theorem isContinuousUniformEnsembleReachableAt_iff_sSup_lt [Nonempty P] [CompactSpace P]
    {T : ℝ} {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) :
    IsContinuousUniformEnsembleReachableAt T A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          sSup (Set.range fun θ : P ↦ ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖) < ε :=
  ⟨fun h f {_} hε ↦ let ⟨u, hu, _, hr, hle⟩ := h f hε
      ⟨u, hu, (exists_le_lt_iff_sSup_lt_of_continuous
        ((continuous_continuousForcedResponse hA hB hu).sub f.continuous).norm).1 ⟨_, hr, hle⟩⟩,
    fun h f {_} hε ↦ let ⟨u, hu, hsup⟩ := h f hε
      ⟨u, hu, (exists_le_lt_iff_sSup_lt_of_continuous
        ((continuous_continuousForcedResponse hA hB hu).sub f.continuous).norm).2 hsup⟩⟩

/-- On a compact parameter space `P` with continuous `(A, B)`, uniform continuous-time ensemble
reachability is equivalent to pointwise error strictly below `ε`. -/
theorem isContinuousUniformEnsembleReachable_iff_forall_lt [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsContinuousUniformEnsembleReachable A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          ∀ θ : P, ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖ < ε :=
  ⟨fun h f {_} hε ↦ let ⟨T, hT, u, hu, _, hr, hle⟩ := h f hε
      ⟨T, hT, u, hu, fun θ ↦ (hle θ).trans_lt hr⟩,
    fun h f {_} hε ↦ let ⟨T, hT, u, hu, hlt⟩ := h f hε
      ⟨T, hT, u, hu, (exists_le_lt_iff_forall_lt_of_continuous
        ((continuous_continuousForcedResponse hA hB hu).sub f.continuous).norm hε).2 hlt⟩⟩

/-- On a nonempty compact parameter space `P` with continuous `(A, B)`, uniform continuous-time
ensemble reachability is equivalent to `sSup` norm error strictly below `ε`. -/
theorem isContinuousUniformEnsembleReachable_iff_sSup_lt [Nonempty P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsContinuousUniformEnsembleReachable A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → m → 𝕜, IntervalIntegrable u volume 0 T ∧
          sSup (Set.range fun θ : P ↦ ‖continuousForcedResponse (A θ) (B θ) T u - f θ‖) < ε :=
  ⟨fun h f {_} hε ↦ let ⟨T, hT, u, hu, _, hr, hle⟩ := h f hε
      ⟨T, hT, u, hu, (exists_le_lt_iff_sSup_lt_of_continuous
        ((continuous_continuousForcedResponse hA hB hu).sub f.continuous).norm).1 ⟨_, hr, hle⟩⟩,
    fun h f {_} hε ↦ let ⟨T, hT, u, hu, hsup⟩ := h f hε
      ⟨T, hT, u, hu, (exists_le_lt_iff_sSup_lt_of_continuous
        ((continuous_continuousForcedResponse hA hB hu).sub f.continuous).norm).2 hsup⟩⟩

omit [DecidableEq n] in
/-- On a compact parameter space `P` with continuous `(A, B)`, uniform discrete-time ensemble
reachability is equivalent to pointwise error strictly below `ε`. -/
theorem isDiscreteUniformEnsembleReachable_iff_forall_lt [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsDiscreteUniformEnsembleReachable A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ T : ℕ, 0 < T ∧ ∃ u : ℕ → m → 𝕜,
          ∀ θ : P, ‖controlTrajectory (A θ) (B θ) 0 u T - f θ‖ < ε :=
  ⟨fun h f {_} hε ↦ let ⟨T, hT, u, _, hr, hle⟩ := h f hε
      ⟨T, hT, u, fun θ ↦ (hle θ).trans_lt hr⟩,
    fun h f {_} hε ↦ let ⟨T, hT, u, hlt⟩ := h f hε
      ⟨T, hT, u, (exists_le_lt_iff_forall_lt_of_continuous
        ((continuous_controlTrajectory hA hB u T).sub f.continuous).norm hε).2 hlt⟩⟩

omit [DecidableEq n] in
/-- On a nonempty compact parameter space `P` with continuous `(A, B)`, uniform discrete-time
ensemble reachability is equivalent to `sSup` norm error strictly below `ε`. -/
theorem isDiscreteUniformEnsembleReachable_iff_sSup_lt [Nonempty P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsDiscreteUniformEnsembleReachable A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ T : ℕ, 0 < T ∧ ∃ u : ℕ → m → 𝕜,
          sSup (Set.range fun θ : P ↦ ‖controlTrajectory (A θ) (B θ) 0 u T - f θ‖) < ε :=
  ⟨fun h f {_} hε ↦ let ⟨T, hT, u, _, hr, hle⟩ := h f hε
      ⟨T, hT, u, (exists_le_lt_iff_sSup_lt_of_continuous
        ((continuous_controlTrajectory hA hB u T).sub f.continuous).norm).1 ⟨_, hr, hle⟩⟩,
    fun h f {_} hε ↦ let ⟨T, hT, u, hsup⟩ := h f hε
      ⟨T, hT, u, (exists_le_lt_iff_sSup_lt_of_continuous
        ((continuous_controlTrajectory hA hB u T).sub f.continuous).norm).2 hsup⟩⟩

/-- On a compact parameter space `P` with continuous `(A, B)`, polynomial ensemble reachability is
equivalent to pointwise error strictly below `ε`. -/
theorem isPolynomialEnsembleReachable_iff_forall_lt [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsPolynomialEnsembleReachable A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ p : m → 𝕜[X], ∀ θ : P, ‖polyForcedResponse (A θ) (B θ) p - f θ‖ < ε :=
  ⟨fun h f {_} hε ↦ let ⟨p, _, hr, hle⟩ := h f hε; ⟨p, fun θ ↦ (hle θ).trans_lt hr⟩,
    fun h f {_} hε ↦ let ⟨p, hlt⟩ := h f hε; ⟨p, (exists_le_lt_iff_forall_lt_of_continuous
      ((continuous_polyForcedResponse hA hB p).sub f.continuous).norm hε).2 hlt⟩⟩

/-- On a nonempty compact parameter space `P` with continuous `(A, B)`, polynomial ensemble
reachability is equivalent to `sSup` norm error strictly below `ε`. -/
theorem isPolynomialEnsembleReachable_iff_sSup_lt [Nonempty P] [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜} (hA : Continuous A) (hB : Continuous B) :
    IsPolynomialEnsembleReachable A B ↔
      ∀ (f : C(P, n → 𝕜)) {ε : ℝ}, 0 < ε →
        ∃ p : m → 𝕜[X],
          sSup (Set.range fun θ : P ↦ ‖polyForcedResponse (A θ) (B θ) p - f θ‖) < ε :=
  ⟨fun h f {_} hε ↦ let ⟨p, _, hr, hle⟩ := h f hε; ⟨p, (exists_le_lt_iff_sSup_lt_of_continuous
      ((continuous_polyForcedResponse hA hB p).sub f.continuous).norm).1 ⟨_, hr, hle⟩⟩,
    fun h f {_} hε ↦ let ⟨p, hsup⟩ := h f hε; ⟨p, (exists_le_lt_iff_sSup_lt_of_continuous
      ((continuous_polyForcedResponse hA hB p).sub f.continuous).norm).2 hsup⟩⟩

end Predicates

/-! ### 3. Polynomial-to-discrete and polynomial-to-continuous transfer -/

section PolyToDiscrete

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

private lemma mulVec_eq_sum_col_smul {R a b : Type*} [Fintype b] [CommSemiring R]
    (M : Matrix a b R) (x : b → R) :
    M *ᵥ x = ∑ j : b, x j • M.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Exact discrete-time realization of polynomial forcing: whenever every channel polynomial `p j`
has degree strictly below `T`, steering with time-reversed coefficients produces
`Matrix.polyForcedResponse A B p` at step `T`. -/
theorem controlTrajectory_eq_polyForcedResponse (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (p : m → 𝕜[X]) {T : ℕ} (hT : ∀ j : m, (p j).natDegree < T) :
    controlTrajectory A B 0 (fun k j ↦ if k < T then (p j).coeff (T - 1 - k) else 0) T =
      polyForcedResponse A B p := by
  rw [controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add]
  calc
    ∑ k ∈ Finset.range T, (A ^ (T - 1 - k) * B) *ᵥ
        (fun j ↦ if k < T then (p j).coeff (T - 1 - k) else 0)
      = ∑ k ∈ Finset.range T, ∑ j : m,
          (p j).coeff (T - 1 - k) • (A ^ (T - 1 - k) *ᵥ B.col j) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkT : k < T := Finset.mem_range.1 hk
          rw [← mulVec_mulVec, mulVec_eq_sum_col_smul B, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hkT, mulVec_smul]
    _ = ∑ j : m, ∑ k ∈ Finset.range T,
          (p j).coeff (T - 1 - k) • (A ^ (T - 1 - k) *ᵥ B.col j) := Finset.sum_comm
    _ = ∑ j : m, ∑ r ∈ Finset.range T, (p j).coeff r • (A ^ r *ᵥ B.col j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact Finset.sum_range_reflect (fun r ↦ (p j).coeff r • (A ^ r *ᵥ B.col j)) T
    _ = polyForcedResponse A B p := by
          rw [polyForcedResponse_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.aeval_eq_sum_range' (hT j), Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_mulVec]

/-- Polynomial ensemble reachability implies discrete-time uniform ensemble reachability. -/
theorem isDiscreteUniformEnsembleReachable_of_poly [TopologicalSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hpoly : IsPolynomialEnsembleReachable A B) :
    IsDiscreteUniformEnsembleReachable A B := by
  intro f ε hε
  obtain ⟨p, r, hr, hbound⟩ := hpoly f hε
  let T : ℕ := 1 + ∑ j : m, (p j).natDegree
  have hT_pos : 0 < T := Nat.add_pos_left zero_lt_one _
  have hdeg : ∀ j : m, (p j).natDegree < T := fun j ↦ by
    have hle : (p j).natDegree ≤ ∑ j' : m, (p j').natDegree :=
      Finset.single_le_sum (f := fun j' : m ↦ (p j').natDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  refine ⟨T, hT_pos, fun k j ↦ if k < T then (p j).coeff (T - 1 - k) else 0, r, hr, fun θ ↦ ?_⟩
  rw [controlTrajectory_eq_polyForcedResponse (A θ) (B θ) p hdeg]
  exact hbound θ

end PolyToDiscrete

section SmoothTimeBump

/-- Normalized $C^\infty$ compactly supported time bump on $(T - \eta, T - \eta / 3)$, built by
scaling `Real.smoothPlateauCutoff 0 (η / 3) (s - (T - 2 * η / 3))` by the reciprocal of its
integral over $0..T$. -/
noncomputable def smoothTimeBump (T η s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, Real.smoothPlateauCutoff 0 (η / 3) (t - (T - 2 * η / 3)))⁻¹ *
    Real.smoothPlateauCutoff 0 (η / 3) (s - (T - 2 * η / 3))

/-- Defining formula for `Matrix.smoothTimeBump`. -/
theorem smoothTimeBump_def (T η s : ℝ) :
    smoothTimeBump T η s =
      (∫ t in (0 : ℝ)..T, Real.smoothPlateauCutoff 0 (η / 3) (t - (T - 2 * η / 3)))⁻¹ *
        Real.smoothPlateauCutoff 0 (η / 3) (s - (T - 2 * η / 3)) := rfl

private lemma continuous_rawBump (T η : ℝ) :
    Continuous fun s : ℝ ↦ Real.smoothPlateauCutoff 0 (η / 3) (s - (T - 2 * η / 3)) :=
  (Real.continuous_smoothPlateauCutoff 0 (η / 3)).comp (continuous_id.sub continuous_const)

private lemma rawBump_integral_pos {T η : ℝ} (hη : 0 < η) (hηT : η < T) :
    0 < ∫ t in (0 : ℝ)..T, Real.smoothPlateauCutoff 0 (η / 3) (t - (T - 2 * η / 3)) := by
  refine intervalIntegral.integral_pos (hη.trans hηT) (continuous_rawBump T η).continuousOn
    (fun _ _ ↦ Real.smoothPlateauCutoff_nonneg _ _ _) ⟨T - 2 * η / 3, ⟨by linarith, by linarith⟩,
      by rw [sub_self, Real.smoothPlateauCutoff_zero le_rfl (by positivity)]; exact zero_lt_one⟩

/-- `Matrix.smoothTimeBump T η` is $C^k$ for every $k : \mathbb{N}^\infty$ (in particular
$C^\infty$). -/
@[fun_prop]
theorem contDiff_smoothTimeBump (T η : ℝ) {k : ℕ∞} : ContDiff ℝ k (smoothTimeBump T η) :=
  (contDiff_const (c := (∫ t in (0 : ℝ)..T,
    Real.smoothPlateauCutoff 0 (η / 3) (t - (T - 2 * η / 3)))⁻¹)).mul
    ((Real.contDiff_smoothPlateauCutoff 0 (η / 3)).comp (contDiff_id.sub contDiff_const))

/-- `Matrix.smoothTimeBump T η` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_smoothTimeBump (T η : ℝ) : Continuous (smoothTimeBump T η) :=
  (contDiff_smoothTimeBump T η (k := (0 : ℕ∞))).continuous

/-- Whenever $0 \le T$, `Matrix.smoothTimeBump T η` is globally nonnegative. -/
theorem smoothTimeBump_nonneg {T η : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    0 ≤ smoothTimeBump T η s := by
  rw [smoothTimeBump_def]
  exact mul_nonneg (inv_nonneg.2 (intervalIntegral.integral_nonneg hT
    fun _ _ ↦ Real.smoothPlateauCutoff_nonneg _ _ _)) (Real.smoothPlateauCutoff_nonneg _ _ _)

private lemma support_rawBump_subset {T η : ℝ} (hη : 0 < η) :
    Function.support (fun s : ℝ ↦ Real.smoothPlateauCutoff 0 (η / 3) (s - (T - 2 * η / 3))) ⊆
      Set.Ioo (T - η) (T - η / 3) := by
  intro s hs
  have hmem : s - (T - 2 * η / 3) ∈ Function.support (Real.smoothPlateauCutoff 0 (η / 3)) := hs
  rw [Real.support_smoothPlateauCutoff (by positivity : 0 < η / 3), Set.mem_Ioo] at hmem
  exact ⟨by linarith, by linarith⟩

/-- For $0 < \eta$, the topological support of `Matrix.smoothTimeBump T η` is contained in
$[T - \eta, T - \eta / 3]$. -/
theorem tsupport_smoothTimeBump_subset {T η : ℝ} (hη : 0 < η) :
    tsupport (smoothTimeBump T η) ⊆ Set.Icc (T - η) (T - η / 3) :=
  (closure_mono fun _ hs ↦ support_rawBump_subset hη (right_ne_zero_of_mul hs)).trans
    (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc)

/-- For $0 < \eta$, `Matrix.smoothTimeBump T η` vanishes outside $(T - \eta, T - \eta / 3)$. -/
theorem smoothTimeBump_eq_zero_of_notMem_Ioo {T η : ℝ} (hη : 0 < η) {s : ℝ}
    (hs : s ∉ Set.Ioo (T - η) (T - η / 3)) :
    smoothTimeBump T η s = 0 := by
  by_contra hne
  exact hs (support_rawBump_subset hη (right_ne_zero_of_mul hne))

/-- For $0 < \eta$ and every $k \in \mathbb{N}$, the topological support of
`iteratedDeriv k (Matrix.smoothTimeBump T η)` is contained in $[T - \eta, T - \eta / 3]$. -/
theorem tsupport_iteratedDeriv_smoothTimeBump_subset {T η : ℝ} (hη : 0 < η) (k : ℕ) :
    tsupport (iteratedDeriv k (smoothTimeBump T η)) ⊆ Set.Icc (T - η) (T - η / 3) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using tsupport_smoothTimeBump_subset (T := T) hη
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- For $0 < \eta < T$ and every $k \in \mathbb{N}$, every derivative of
`Matrix.smoothTimeBump T η` vanishes at $s = 0$. -/
theorem iteratedDeriv_smoothTimeBump_zero {T η : ℝ} (hη : 0 < η) (hηT : η < T) (k : ℕ) :
    iteratedDeriv k (smoothTimeBump T η) 0 = 0 := by
  by_contra hne
  linarith [(tsupport_iteratedDeriv_smoothTimeBump_subset (T := T) hη k
    (subset_tsupport _ hne)).1]

/-- For $0 < \eta$ and every $k \in \mathbb{N}$, every derivative of `Matrix.smoothTimeBump T η`
vanishes at $s = T$. -/
theorem iteratedDeriv_smoothTimeBump_self {T η : ℝ} (hη : 0 < η) (k : ℕ) :
    iteratedDeriv k (smoothTimeBump T η) T = 0 := by
  by_contra hne
  linarith [(tsupport_iteratedDeriv_smoothTimeBump_subset (T := T) hη k
    (subset_tsupport _ hne)).2]

/-- For $0 < \eta < T$, `Matrix.smoothTimeBump T η` has unit integral over $[0, T]$. -/
theorem integral_smoothTimeBump {T η : ℝ} (hη : 0 < η) (hηT : η < T) :
    ∫ s in (0 : ℝ)..T, smoothTimeBump T η s = 1 := by
  simp_rw [smoothTimeBump_def, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (rawBump_integral_pos hη hηT).ne'

end SmoothTimeBump

section MollifiedExp

variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

/-- Mollified exponential matrix
$M_\eta(A, T) = \int_0^T \psi_{T, \eta}(s)\, e^{(T - s) A}\,ds$,
defined entrywise so its type avoids scoped matrix norm instances. -/
noncomputable def mollifiedExp (A : Matrix n n 𝕜) (T η : ℝ) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦
    ∫ s in (0 : ℝ)..T, smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i j

/-- Defining entrywise integral formula for `Matrix.mollifiedExp`. -/
theorem mollifiedExp_def (A : Matrix n n 𝕜) (T η : ℝ) :
    mollifiedExp A T η = Matrix.of fun i j ↦
      ∫ s in (0 : ℝ)..T, smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i j := rfl

private lemma intervalIntegrable_bump_exp_apply (A : Matrix n n 𝕜) (T η : ℝ) (i j : n) :
    IntervalIntegrable
      (fun s : ℝ ↦ smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i j) volume 0 T :=
  ((continuous_smoothTimeBump T η).smul
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_exp_sub_mul_const A T)))).intervalIntegrable 0 T

/-- Action of `Matrix.mollifiedExp A T η` on a vector `v : n → 𝕜` as a vector-valued interval
integral. -/
theorem mollifiedExp_mulVec (A : Matrix n n 𝕜) (T η : ℝ) (v : n → 𝕜) :
    mollifiedExp A T η *ᵥ v =
      ∫ s in (0 : ℝ)..T, smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ v) := by
  have hint_vec : IntervalIntegrable
      (fun s : ℝ ↦ smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ v))
      volume 0 T :=
    ((continuous_smoothTimeBump T η).smul
      ((continuous_exp_sub_mul_const A T).matrix_mulVec continuous_const)).intervalIntegrable 0 T
  ext i
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ 𝕜) i).intervalIntegral_comp_comm hint_vec
  change (mollifiedExp A T η *ᵥ v) i =
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ 𝕜) i)
      (∫ s in (0 : ℝ)..T, smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ v))
  rw [← hproj]
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  have hint_term : ∀ j : n, IntervalIntegrable
      (fun s : ℝ ↦
        (smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i j) * v j) volume 0 T :=
    fun j ↦ (intervalIntegrable_bump_exp_apply A T η i j).mul_const (v j)
  have hcongr :
      (∫ s in (0 : ℝ)..T, smoothTimeBump T η s •
        ∑ j : n, NormedSpace.exp ((T - s : ℝ) • A) i j * v j) =
      ∫ s in (0 : ℝ)..T,
        ∑ j : n, (smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i j) * v j :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc]
  rw [hcongr, intervalIntegral.integral_finsetSum (fun j _ ↦ hint_term j)]
  simp only [mollifiedExp_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]

private lemma commute_matrix_exp_smul (A : Matrix n n 𝕜) (r : ℝ) :
    Commute A (NormedSpace.exp (r • A)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r • A)
  have hL : Continuous fun M : Matrix n n 𝕜 ↦ A * M := continuous_const.mul continuous_id
  have hR : Continuous fun M : Matrix n n 𝕜 ↦ M * A := continuous_id.mul continuous_const
  have h1 := hsum.map (AddMonoidHom.mulLeft A) hL
  have h2 := hsum.map (AddMonoidHom.mulRight A) hR
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  simp only [Function.comp_def, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight, smul_mul_assoc,
    mul_smul_comm]
  congr 1
  rw [smul_pow, mul_smul_comm, smul_mul_assoc, (Commute.pow_self A k).eq]

/-- `A` commutes with `Matrix.mollifiedExp A T η`. -/
theorem commute_mollifiedExp (A : Matrix n n 𝕜) (T η : ℝ) :
    Commute A (mollifiedExp A T η) := by
  ext i j
  change (A * mollifiedExp A T η) i j = (mollifiedExp A T η * A) i j
  simp only [Matrix.mul_apply, mollifiedExp_def, Matrix.of_apply]
  have hint1 : ∀ k : n, IntervalIntegrable
      (fun s : ℝ ↦ A i k * (smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) k j))
      volume 0 T :=
    fun k ↦ (intervalIntegrable_bump_exp_apply A T η k j).const_mul (A i k)
  have hint2 : ∀ k : n, IntervalIntegrable
      (fun s : ℝ ↦ (smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i k) * A k j)
      volume 0 T :=
    fun k ↦ (intervalIntegrable_bump_exp_apply A T η i k).mul_const (A k j)
  simp_rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum (fun k _ ↦ hint1 k),
    ← intervalIntegral.integral_finsetSum (fun k _ ↦ hint2 k)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcomm := congrArg (fun M : Matrix n n 𝕜 ↦ M i j) (commute_matrix_exp_smul A (T - s)).eq
  simp only [Matrix.mul_apply] at hcomm
  have hlhs : ∑ k : n, A i k * (smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) k j) =
      smoothTimeBump T η s • ∑ k : n, A i k * NormedSpace.exp ((T - s : ℝ) • A) k j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.real_smul_eq_coe_mul]
    ring
  have hrhs : ∑ k : n, (smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) i k) * A k j =
      smoothTimeBump T η s • ∑ k : n, NormedSpace.exp ((T - s : ℝ) • A) i k * A k j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.real_smul_eq_coe_mul]
    ring
  rw [hlhs, hrhs, hcomm]

private lemma hasDerivAt_exp_sub_mulVec (A : Matrix n n 𝕜) (w : n → 𝕜) (T s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((T - r : ℝ) • A) *ᵥ w)
      (-(NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (A *ᵥ w))) s := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((T - r : ℝ) • A))
      ((-1 : ℝ) • (NormedSpace.exp ((T - s : ℝ) • A) * A)) s := by
    have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (T - s)).scomp s
      ((hasDerivAt_id s).const_sub T)
    simpa [Function.comp_def] using hd
  let L : Matrix n n 𝕜 →ₗ[ℝ] (n → 𝕜) :=
    { toFun := fun M ↦ M *ᵥ w
      map_add' := fun _ _ ↦ add_mulVec _ _ _
      map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }
  have hL : Continuous L := continuous_id.matrix_mulVec continuous_const
  refine (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hexp).congr_deriv ?_
  change ((-1 : ℝ) • (NormedSpace.exp ((T - s : ℝ) • A) * A)) *ᵥ w = _
  rw [neg_one_smul, neg_mulVec, mulVec_mulVec]

/-- Iterated integration by parts for `Matrix.continuousForcedResponse` driven by the $j$-th
derivative of `Matrix.smoothTimeBump`: the two boundary/chain-rule minus signs cancel, yielding
`(A ^ j * mollifiedExp A T η) *ᵥ (B *ᵥ v)`. -/
theorem continuousForcedResponse_smoothTimeBump_iteratedDeriv (A : Matrix n n 𝕜)
    (B : Matrix n m 𝕜) {T η : ℝ} (hη : 0 < η) (hηT : η < T) (j : ℕ) (v : m → 𝕜) :
    continuousForcedResponse A B T
        (fun s ↦ (↑(iteratedDeriv j (smoothTimeBump T η) s) : 𝕜) • v) =
      (A ^ j * mollifiedExp A T η) *ᵥ (B *ᵥ v) := by
  have heq : ∀ j : ℕ, ∀ w : n → 𝕜,
      (∫ s in (0 : ℝ)..T, iteratedDeriv j (smoothTimeBump T η) s •
        (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ w)) =
        mollifiedExp A T η *ᵥ ((A ^ j) *ᵥ w) := by
    intro k
    induction k with
    | zero =>
      intro w
      simpa [iteratedDeriv_zero] using (mollifiedExp_mulVec A T η w).symm
    | succ k ih =>
      intro w
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt
            (fun r : ℝ ↦ iteratedDeriv k (smoothTimeBump T η) r •
              (NormedSpace.exp ((T - r : ℝ) • A) *ᵥ w))
            (iteratedDeriv (k + 1) (smoothTimeBump T η) s •
              (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ w) -
             iteratedDeriv k (smoothTimeBump T η) s •
              (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (A *ᵥ w))) s := fun s _ ↦ by
        have hψ : HasDerivAt (iteratedDeriv k (smoothTimeBump T η))
            (iteratedDeriv (k + 1) (smoothTimeBump T η) s) s := by
          rw [iteratedDeriv_succ]
          have hd := (contDiff_smoothTimeBump T η
            (k := ((k + 1 : ℕ) : ℕ∞))).differentiable_iteratedDeriv' k
          exact hd.differentiableAt.hasDerivAt
        exact (hψ.smul (hasDerivAt_exp_sub_mulVec A w T s)).congr_deriv
          (by rw [smul_neg]; abel)
      have hint_term : ∀ r : ℕ, ∀ z : n → 𝕜, IntervalIntegrable
          (fun s : ℝ ↦ iteratedDeriv r (smoothTimeBump T η) s •
            (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ z)) volume 0 T := fun r z ↦
        (((contDiff_smoothTimeBump T η (k := (⊤ : ℕ∞))).continuous_iteratedDeriv r
          (by simp)).smul ((continuous_exp_sub_mul_const A T).matrix_mulVec
            continuous_const)).intervalIntegrable 0 T
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hint_term (k + 1) w).sub (hint_term k (A *ᵥ w)))
      rw [iteratedDeriv_smoothTimeBump_self hη k,
        iteratedDeriv_smoothTimeBump_zero hη hηT k, zero_smul, zero_smul, sub_self,
        intervalIntegral.integral_sub (hint_term (k + 1) w) (hint_term k (A *ᵥ w)),
        sub_eq_zero] at hftc
      rw [hftc, ih (A *ᵥ w), mulVec_mulVec w (A ^ k) A, ← pow_succ]
  rw [((commute_mollifiedExp A T η).pow_left j).eq,
    ← mulVec_mulVec (B *ᵥ v) (mollifiedExp A T η) (A ^ j),
    ← heq j (B *ᵥ v), continuousForcedResponse_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mulVec_smul, mulVec_smul, ← RCLike.real_smul_eq_coe_smul]

end MollifiedExp

section PolyBumpControl

variable {m 𝕜 : Type*} [RCLike 𝕜]

/-- Smooth compactly supported control implementing a polynomial tuple $p : m \to \mathbb{k}[X]$
via derivatives of `Matrix.smoothTimeBump`:
$u_{T, \eta, p}(s)_j = \sum_{k=0}^{\deg(p_j)} p_{j,k}\, \psi_{T,\eta}^{(k)}(s)$. -/
noncomputable def polyBumpControl (T η : ℝ) (p : m → 𝕜[X]) (s : ℝ) (j : m) : 𝕜 :=
  ∑ k ∈ Finset.range ((p j).natDegree + 1),
    (p j).coeff k * (↑(iteratedDeriv k (smoothTimeBump T η) s) : 𝕜)

/-- Defining formula for `Matrix.polyBumpControl`. -/
theorem polyBumpControl_def (T η : ℝ) (p : m → 𝕜[X]) (s : ℝ) (j : m) :
    polyBumpControl T η p s j =
      ∑ k ∈ Finset.range ((p j).natDegree + 1),
        (p j).coeff k * (↑(iteratedDeriv k (smoothTimeBump T η) s) : 𝕜) := rfl

/-- Continuity of `Matrix.polyBumpControl T η p` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_polyBumpControl (T η : ℝ) (p : m → 𝕜[X]) :
    Continuous (polyBumpControl T η p) := by
  refine continuous_pi fun j ↦ ?_
  simp_rw [polyBumpControl_def]
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul (RCLike.continuous_ofReal.comp
    ((contDiff_smoothTimeBump T η (k := (⊤ : ℕ∞))).continuous_iteratedDeriv k (by simp)))

/-- Interval integrability of `Matrix.polyBumpControl T η p` on $0..T$. -/
theorem intervalIntegrable_polyBumpControl [Fintype m] (T η : ℝ) (p : m → 𝕜[X]) :
    IntervalIntegrable (polyBumpControl T η p) volume 0 T :=
  (continuous_polyBumpControl T η p).intervalIntegrable 0 T

end PolyBumpControl

section MollifiedExpTransfer

variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

private lemma continuousForcedResponse_finsetSum {ι : Type*} (A : Matrix n n 𝕜)
    (B : Matrix n m 𝕜) (T : ℝ) (s : Finset ι) (F : ι → ℝ → m → 𝕜)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 T) :
    continuousForcedResponse A B T (∑ i ∈ s, F i) =
      ∑ i ∈ s, continuousForcedResponse A B T (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, continuousForcedResponse_add]
    · rw [ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]
    · exact hF a (Finset.mem_insert_self a s)
    · exact IntervalIntegrable.sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)

/-- Exact mollification identity: driving `(A, B)` on `[0, T]` with `Matrix.polyBumpControl T η p`
yields `Matrix.mollifiedExp A T η *ᵥ Matrix.polyForcedResponse A B p`. -/
theorem continuousForcedResponse_polyBumpControl (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    {T η : ℝ} (hη : 0 < η) (hηT : η < T) (p : m → 𝕜[X]) :
    continuousForcedResponse A B T (polyBumpControl T η p) =
      mollifiedExp A T η *ᵥ polyForcedResponse A B p := by
  classical
  let uTerm : m → ℕ → ℝ → m → 𝕜 := fun j k s ↦
    (p j).coeff k •
      ((↑(iteratedDeriv k (smoothTimeBump T η) s) : 𝕜) • Pi.single (M := fun _ : m ↦ 𝕜) j 1)
  have hu_eq : polyBumpControl T η p =
      ∑ j : m, ∑ k ∈ Finset.range ((p j).natDegree + 1), uTerm j k := by
    ext s j
    simp only [polyBumpControl_def, Finset.sum_apply, uTerm, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj'.symm]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  have hu_int : ∀ j k, IntervalIntegrable (uTerm j k) volume 0 T := fun j k ↦ by
    have hcoeff : Continuous fun _ : ℝ ↦ (p j).coeff k := continuous_const
    have hvec : Continuous fun _ : ℝ ↦ Pi.single (M := fun _ : m ↦ 𝕜) j (1 : 𝕜) :=
      continuous_const
    have hψ : Continuous fun s : ℝ ↦ (↑(iteratedDeriv k (smoothTimeBump T η) s) : 𝕜) :=
      RCLike.continuous_ofReal.comp
        ((contDiff_smoothTimeBump T η (k := (⊤ : ℕ∞))).continuous_iteratedDeriv k (by simp))
    exact (hcoeff.smul (hψ.smul hvec)).intervalIntegrable 0 T
  have houter := continuousForcedResponse_finsetSum A B T Finset.univ
    (fun j ↦ ∑ k ∈ Finset.range ((p j).natDegree + 1), uTerm j k)
    fun j _ ↦ IntervalIntegrable.sum (Finset.range ((p j).natDegree + 1)) fun k _ ↦ hu_int j k
  rw [hu_eq, houter, polyForcedResponse_def, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner := continuousForcedResponse_finsetSum A B T (Finset.range ((p j).natDegree + 1))
    (uTerm j) fun k _ ↦ hu_int j k
  rw [hinner, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : B *ᵥ Pi.single (M := fun _ : m ↦ 𝕜) j (1 : 𝕜) = B.col j := by
    ext i; simp [Matrix.mulVec_single]
  calc continuousForcedResponse A B T (uTerm j k)
      = (p j).coeff k • continuousForcedResponse A B T
          (fun s ↦ (↑(iteratedDeriv k (smoothTimeBump T η) s) : 𝕜) •
            Pi.single (M := fun _ : m ↦ 𝕜) j 1) :=
        continuousForcedResponse_smul A B T ((p j).coeff k) _
    _ = (p j).coeff k • ((A ^ k * mollifiedExp A T η) *ᵥ
          (B *ᵥ Pi.single (M := fun _ : m ↦ 𝕜) j 1)) := by
        rw [continuousForcedResponse_smoothTimeBump_iteratedDeriv A B hη hηT k]
    _ = (p j).coeff k • ((mollifiedExp A T η * A ^ k) *ᵥ B.col j) := by
        rw [((commute_mollifiedExp A T η).pow_left k).eq, hcol]
    _ = mollifiedExp A T η *ᵥ (((p j).coeff k • A ^ k) *ᵥ B.col j) := by
        rw [← mulVec_mulVec (B.col j) (mollifiedExp A T η) (A ^ k), ← mulVec_smul, smul_mulVec]

private lemma integral_smoothTimeBump_left_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T η : ℝ} (hη : 0 < η) (hηT : η < T) (f : ℝ → E) :
    ∫ s in (0 : ℝ)..(T - η), smoothTimeBump T η s • f s = 0 := by
  rw [intervalIntegral.integral_congr_ae (f := fun s ↦ smoothTimeBump T η s • f s)
    (g := fun _ : ℝ ↦ (0 : E)) ?_, intervalIntegral.integral_zero]
  filter_upwards with s hs
  rw [Set.uIoc_of_le (by linarith)] at hs
  rw [smoothTimeBump_eq_zero_of_notMem_Ioo hη fun hm ↦ by linarith [hm.1, hs.2], zero_smul]

open scoped Matrix.Norms.L2Operator in
/-- Quantitative `L2Operator` norm bound measuring the deviation of `Matrix.mollifiedExp A T η`
from the identity matrix as $\eta \to 0^+$:
$\|M_\eta(A, T) - I\|_2 \le \eta \|A\|_2 e^{\eta \|A\|_2}$. -/
theorem l2_opNorm_mollifiedExp_sub_one_le (A : Matrix n n 𝕜) {T η : ℝ} (hη : 0 < η)
    (hηT : η < T) :
    ‖mollifiedExp A T η - 1‖ ≤ η * ‖A‖ * Real.exp (η * ‖A‖) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  have hint_mat : IntervalIntegrable
      (fun s : ℝ ↦ smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A)) volume 0 T :=
    ((continuous_smoothTimeBump T η).smul
      (NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const))).intervalIntegrable 0 T
  have hmoll_int : mollifiedExp A T η =
      ∫ s in (0 : ℝ)..T, smoothTimeBump T η s • NormedSpace.exp ((T - s : ℝ) • A) := by
    ext i j
    let evL : Matrix n n 𝕜 →ₗ[ℝ] 𝕜 :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ev : Matrix n n 𝕜 →L[ℝ] 𝕜 := evL.mkContinuous 1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j
    have hev : ∀ M : Matrix n n 𝕜, ev M = M i j := fun _ ↦ rfl
    rw [mollifiedExp_def, Matrix.of_apply]
    simpa only [hev, Matrix.smul_apply] using ev.intervalIntegral_comp_comm hint_mat
  have hone_int : (1 : Matrix n n 𝕜) =
      ∫ s in (0 : ℝ)..T, smoothTimeBump T η s • (1 : Matrix n n 𝕜) := by
    rw [intervalIntegral.integral_smul_const, integral_smoothTimeBump hη hηT, one_smul]
  have hint_one : IntervalIntegrable
      (fun s : ℝ ↦ smoothTimeBump T η s • (1 : Matrix n n 𝕜)) volume 0 T :=
    ((continuous_smoothTimeBump T η).smul continuous_const).intervalIntegrable 0 T
  have hdiff : mollifiedExp A T η - 1 =
      ∫ s in (0 : ℝ)..T, smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1) := by
    conv_lhs => rw [hmoll_int, hone_int]
    rw [← intervalIntegral.integral_sub hint_mat hint_one]
    exact intervalIntegral.integral_congr fun s _ ↦ (smul_sub _ _ _).symm
  have hint_diff : IntervalIntegrable
      (fun s : ℝ ↦ smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1))
      volume 0 T :=
    ((continuous_smoothTimeBump T η).smul ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).sub
      continuous_const)).intervalIntegrable 0 T
  have hI_mem : T - η ∈ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le (hη.trans hηT).le]; exact ⟨by linarith, by linarith⟩
  have hI_left : Set.uIcc (0 : ℝ) (T - η) ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc hI_mem
  have hI_right : Set.uIcc (T - η) T ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc hI_mem Set.right_mem_uIcc
  have hsplit : (∫ s in (0 : ℝ)..T,
        smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1)) =
      ∫ s in (T - η)..T, smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_diff.mono_set hI_left) (hint_diff.mono_set hI_right)
    rw [integral_smoothTimeBump_left_eq_zero hη hηT, zero_add] at hadd
    exact hadd.symm
  have hbump_int : ∫ s in (T - η)..T, smoothTimeBump T η s = 1 := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_smoothTimeBump T η).intervalIntegrable (μ := volume) 0 (T - η))
      ((continuous_smoothTimeBump T η).intervalIntegrable (μ := volume) (T - η) T)
    have hz : ∫ s in (0 : ℝ)..(T - η), smoothTimeBump T η s = 0 := by
      simpa only [smul_eq_mul, mul_one] using
        integral_smoothTimeBump_left_eq_zero hη hηT (fun _ : ℝ ↦ (1 : ℝ))
    rw [hz, zero_add] at hadd
    rw [hadd, integral_smoothTimeBump hη hηT]
  have hexp_bound : ∀ t : ℝ, 0 ≤ t → t ≤ η →
      ‖NormedSpace.exp (t • A) - 1‖ ≤ η * ‖A‖ * Real.exp (η * ‖A‖) := fun t ht0 htη ↦ by
    have hint_r : IntervalIntegrable (fun r : ℝ ↦ NormedSpace.exp (r • A) * A) volume 0 t :=
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
        continuous_const).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_exp_smul_const (𝕂 := ℝ) A r) hint_r
    simp only [zero_smul, NormedSpace.exp_zero] at hftc
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖A‖ * Real.exp (η * ‖A‖))
      fun r hr ↦ by
        rw [Set.uIoc_of_le ht0] at hr
        have h2 : ‖NormedSpace.exp (r • A)‖ ≤ Real.exp (η * ‖A‖) := by
          refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le A r).trans
            (Real.exp_le_exp.2 ?_)
          rw [Real.norm_of_nonneg hr.1.le]
          nlinarith [hr.2, norm_nonneg A]
        exact (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_right h2 (norm_nonneg A)).trans_eq (mul_comm _ _))
    rw [sub_zero, abs_of_nonneg ht0] at hle
    calc ‖∫ r in (0 : ℝ)..t, NormedSpace.exp (r • A) * A‖
        ≤ (‖A‖ * Real.exp (η * ‖A‖)) * t := hle
      _ ≤ (‖A‖ * Real.exp (η * ‖A‖)) * η := mul_le_mul_of_nonneg_left htη (by positivity)
      _ = η * ‖A‖ * Real.exp (η * ‖A‖) := by ring
  rw [hdiff, hsplit]
  have hTη : T - η ≤ T := by linarith
  have h1 : ‖∫ s in (T - η)..T,
        smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1)‖ ≤
      ∫ s in (T - η)..T, ‖smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hTη
  have h2 : (∫ s in (T - η)..T,
        ‖smoothTimeBump T η s • (NormedSpace.exp ((T - s : ℝ) • A) - 1)‖) ≤
      ∫ s in (T - η)..T, smoothTimeBump T η s * (η * ‖A‖ * Real.exp (η * ‖A‖)) := by
    refine intervalIntegral.integral_mono_on hTη (hint_diff.mono_set hI_right).norm
      (((continuous_smoothTimeBump T η).mul continuous_const).intervalIntegrable (T - η) T)
      fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (smoothTimeBump_nonneg (hη.trans hηT).le s)]
    exact mul_le_mul_of_nonneg_left (hexp_bound (T - s) (by linarith [hs.2]) (by linarith [hs.1]))
      (smoothTimeBump_nonneg (hη.trans hηT).le s)
  have h3 : (∫ s in (T - η)..T, smoothTimeBump T η s * (η * ‖A‖ * Real.exp (η * ‖A‖))) =
      η * ‖A‖ * Real.exp (η * ‖A‖) := by
    rw [intervalIntegral.integral_mul_const, hbump_int, one_mul]
  exact (h1.trans h2).trans_eq h3

end MollifiedExpTransfer

section PolyToContinuous

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
  [TopologicalSpace P]

open scoped Matrix.Norms.L2Operator in
private lemma norm_mulVec_le_card_mul_l2_opNorm (M : Matrix n n 𝕜) (v : n → 𝕜) :
    ‖M *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  change ‖∑ j : n, M i j * v j‖ ≤ _
  calc ‖∑ j : n, M i j * v j‖
      ≤ ∑ j : n, ‖M i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖M i j‖ * ‖v j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ _ : n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

open scoped Matrix.Norms.L2Operator in
private lemma exists_l2_opNorm_bound_of_continuous [CompactSpace P] {A : P → Matrix n n 𝕜}
    (hA : Continuous A) :
    ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ θ : P, ‖A θ‖ ≤ Ma := by
  have hcont : Continuous fun θ : P ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A θ) := by
    have heq : (fun θ : P ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A θ)) =
        fun θ : P ↦ ∑ i : n, ∑ j : n,
          A θ i j • Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (Matrix.single i j 1) := by
      funext θ
      have hA_eq : A θ = ∑ i : n, ∑ j : n, A θ i j • Matrix.single i j (1 : 𝕜) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp only [Matrix.single_apply_same, mul_one]
          · intro j _ hj; simp [Matrix.single, hj]
          · intro hmem; exact (hmem (Finset.mem_univ c)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Matrix.single, hi]
        · intro hmem; exact (hmem (Finset.mem_univ r)).elim
      conv_lhs => rw [hA_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hA)).smul continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun θ ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  exact (hC θ (Set.mem_univ θ)).trans (le_max_left _ _)

/-- **Polynomial-to-continuous ensemble transfer**: on a compact parameter space `P`, every
continuous polynomially ensemble reachable system `(A, B)` is continuously uniformly ensemble
reachable at every positive horizon $T > 0$. -/
theorem isContinuousUniformEnsembleReachableAt_of_poly [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) (hpoly : IsPolynomialEnsembleReachable A B)
    (T : ℝ) (hT : 0 < T) :
    IsContinuousUniformEnsembleReachableAt T A B := by
  intro f ε hε
  obtain ⟨p, r₁, hr₁, hp_bound⟩ := hpoly f (half_pos hε)
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_polyForcedResponse hA hB p).continuousOn
  let Mp : ℝ := max C₁ 0
  have hMp : ∀ θ : P, ‖polyForcedResponse (A θ) (B θ) p‖ ≤ Mp := fun θ ↦
    (hC₁ θ (Set.mem_univ θ)).trans (le_max_left _ _)
  obtain ⟨Ma, hMa_nonneg, hMa⟩ := exists_l2_opNorm_bound_of_continuous hA
  let K : ℝ := (Fintype.card n : ℝ) * Mp * Ma * Real.exp (T * Ma) + 1
  have hK_pos : 0 < K := by positivity
  let η : ℝ := min (T / 2) (ε / (4 * K))
  have hη_pos : 0 < η := lt_min (half_pos hT) (div_pos hε (by positivity))
  have hη_lt : η < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  refine ⟨polyBumpControl T η p, intervalIntegrable_polyBumpControl T η p,
    r₁ + ε / 4, by linarith, fun θ ↦ ?_⟩
  rw [continuousForcedResponse_polyBumpControl (A θ) (B θ) hη_pos hη_lt p]
  have hsplit : mollifiedExp (A θ) T η *ᵥ polyForcedResponse (A θ) (B θ) p - f θ =
      (mollifiedExp (A θ) T η - 1) *ᵥ polyForcedResponse (A θ) (B θ) p +
        (polyForcedResponse (A θ) (B θ) p - f θ) := by
    rw [sub_mulVec, one_mulVec]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have herr1 :
      ‖(mollifiedExp (A θ) T η - 1) *ᵥ polyForcedResponse (A θ) (B θ) p‖ ≤ ε / 4 := by
    open scoped Matrix.Norms.L2Operator in
    have hm_bound : ‖mollifiedExp (A θ) T η - 1‖ ≤ η * Ma * Real.exp (T * Ma) := by
      refine (l2_opNorm_mollifiedExp_sub_one_le (A θ) hη_pos hη_lt).trans ?_
      have hexp : Real.exp (η * ‖A θ‖) ≤ Real.exp (T * Ma) :=
        Real.exp_le_exp.2 (mul_le_mul hη_lt.le (hMa θ) (norm_nonneg _) hT.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMa θ) hη_pos.le) hexp
        (Real.exp_pos _).le (mul_nonneg hη_pos.le hMa_nonneg)
    calc ‖(mollifiedExp (A θ) T η - 1) *ᵥ polyForcedResponse (A θ) (B θ) p‖
        ≤ (Fintype.card n : ℝ) * ‖mollifiedExp (A θ) T η - 1‖ *
            ‖polyForcedResponse (A θ) (B θ) p‖ := norm_mulVec_le_card_mul_l2_opNorm _ _
      _ ≤ (Fintype.card n : ℝ) * (η * Ma * Real.exp (T * Ma)) * Mp := by
        refine mul_le_mul ?_ (hMp θ) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hm_bound (Nat.cast_nonneg _)
      _ = η * ((Fintype.card n : ℝ) * Mp * Ma * Real.exp (T * Ma)) := by ring
      _ ≤ (ε / (4 * K)) * K := by
        refine mul_le_mul (min_le_right _ _) ?_ (by positivity) (div_pos hε (by positivity)).le
        dsimp [K]; linarith
      _ = ε / 4 := by field_simp [hK_pos.ne']
  linarith [hp_bound θ]

/-- On a compact parameter space `P`, every continuous polynomially ensemble reachable system
`(A, B)` is continuously uniformly ensemble reachable. -/
theorem isContinuousUniformEnsembleReachable_of_poly [CompactSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hA : Continuous A) (hB : Continuous B) (hpoly : IsPolynomialEnsembleReachable A B) :
    IsContinuousUniformEnsembleReachable A B := by
  have h := isContinuousUniformEnsembleReachableAt_of_poly hA hB hpoly 1 zero_lt_one
  exact h.isContinuousUniformEnsembleReachable zero_lt_one

end PolyToContinuous

/-! ### 4. Pointwise controllability necessity `(N1)` and `Fin 2` witnesses -/

section Necessity

variable {P n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]

/-- Every polynomial forced response `Matrix.polyForcedResponse A B p` belongs to the Kalman
reachable submodule `Matrix.reachableSubmodule A B`. -/
theorem polyForcedResponse_mem_reachableSubmodule (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (p : m → 𝕜[X]) :
    polyForcedResponse A B p ∈ reachableSubmodule A B := by
  classical
  rw [polyForcedResponse_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [smul_mulVec]
  refine Submodule.smul_mem _ ((p j).coeff k) ?_
  have hcol : B.col j = B *ᵥ Pi.single j (1 : 𝕜) := by
    ext i
    simp
  rw [hcol, mulVec_mulVec]
  exact pow_mul_mulVec_mem_reachableSubmodule A B k (Pi.single j 1)

/-- Every continuous-time forced response `Matrix.continuousForcedResponse A B T u` belongs to the
Kalman reachable submodule `Matrix.reachableSubmodule A B`. -/
theorem continuousForcedResponse_mem_reachableSubmodule (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (T : ℝ) (u : ℝ → m → 𝕜) :
    continuousForcedResponse A B T u ∈ reachableSubmodule A B := by
  let S : Submodule 𝕜 (n → 𝕜) := reachableSubmodule A B
  obtain ⟨S', hSS'⟩ := Submodule.exists_isCompl S
  let p : (n → 𝕜) →ₗ[𝕜] (n → 𝕜) := LinearMap.id - S.projection S' hSS'
  have hker : ∀ y : n → 𝕜, p y = 0 ↔ y ∈ S := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have heq : y = S.projection S' hSS' y := sub_eq_zero.1 hy
      rw [heq]
      exact Submodule.projection_apply_mem hSS' y
    · simp [p, Submodule.projection_apply_of_mem_left hSS' hy]
  have hexp_mem : ∀ s : ℝ, NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s) ∈ S := fun s ↦ by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    let L : Matrix n n 𝕜 →ₗ[ℝ] (n → 𝕜) :=
      { toFun := fun M ↦ p (M *ᵥ (B *ᵥ u s))
        map_add' := fun _ _ ↦ by simp only [add_mulVec, map_add]
        map_smul' := fun c M ↦ by rw [smul_mulVec, p.map_smul_of_tower]; rfl }
    have hL_cont : Continuous L :=
      (p.restrictScalars ℝ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)
    have hsum : HasSum
        (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((T - s : ℝ) • A) ^ k)
        (NormedSpace.exp ((T - s : ℝ) • A)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((T - s : ℝ) • A)
    have hmap : HasSum (fun _ : ℕ ↦ (0 : n → 𝕜)) (L (NormedSpace.exp ((T - s : ℝ) • A))) := by
      refine (hsum.map L.toAddMonoidHom hL_cont).congr_fun fun k ↦ Eq.symm ?_
      change L ((k.factorial⁻¹ : ℝ) • ((T - s : ℝ) • A) ^ k) = 0
      refine (hker _).2 ?_
      rw [smul_mulVec, smul_pow, smul_mulVec, mulVec_mulVec]
      exact Submodule.smul_mem (S.restrictScalars ℝ) _
        (Submodule.smul_mem (S.restrictScalars ℝ) _
          (pow_mul_mulVec_mem_reachableSubmodule A B k (u s)))
    exact (hker _).1 (hasSum_zero.unique hmap).symm
  rw [← hker]
  by_cases hint : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s)) volume 0 T
  · let pCLM : (n → 𝕜) →L[ℝ] (n → 𝕜) := (p.restrictScalars ℝ).toContinuousLinearMap
    have hcomm := pCLM.intervalIntegral_comp_comm hint
    change pCLM (continuousForcedResponse A B T u) = 0
    rw [continuousForcedResponse_def, ← hcomm]
    have h0 : ∀ s : ℝ, pCLM (NormedSpace.exp ((T - s : ℝ) • A) *ᵥ (B *ᵥ u s)) = 0 :=
      fun s ↦ (hker _).2 (hexp_mem s)
    simp_rw [h0, intervalIntegral.integral_zero]
  · rw [continuousForcedResponse_def, intervalIntegral.integral_undef hint, map_zero]

private lemma isControllable_of_dense_approximation {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (happrox : ∀ x : n → 𝕜, ∀ ε > 0, ∃ y ∈ reachableSubmodule A B, ‖y - x‖ < ε) :
    IsControllable A B := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hclosed : IsClosed (reachableSubmodule A B : Set (n → 𝕜)) :=
    Submodule.isClosed_of_finiteDimensional (reachableSubmodule A B)
  rw [← SetLike.mem_coe, ← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hnorm⟩ := happrox x ε hε
  exact ⟨y, hy, by rwa [dist_eq_norm, norm_sub_rev]⟩

/-- Necessary condition `(N1)`: continuous-time uniform ensemble reachability at horizon `T`
implies pointwise Kalman controllability at every $\theta \in P$. -/
theorem IsContinuousUniformEnsembleReachableAt.isControllable [TopologicalSpace P]
    {T : ℝ} {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hreach : IsContinuousUniformEnsembleReachableAt T A B) (θ : P) :
    IsControllable (A θ) (B θ) :=
  isControllable_of_dense_approximation fun x _ hε ↦
    let ⟨u, _, _, hr, hbound⟩ := hreach (ContinuousMap.const P x) hε
    ⟨continuousForcedResponse (A θ) (B θ) T u,
      continuousForcedResponse_mem_reachableSubmodule (A θ) (B θ) T u, (hbound θ).trans_lt hr⟩

/-- Necessary condition `(N1)`: continuous-time uniform ensemble reachability implies pointwise
Kalman controllability at every $\theta \in P$. -/
theorem IsContinuousUniformEnsembleReachable.isControllable [TopologicalSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hreach : IsContinuousUniformEnsembleReachable A B) (θ : P) :
    IsControllable (A θ) (B θ) :=
  isControllable_of_dense_approximation fun x _ hε ↦
    let ⟨T, _, u, _, _, hr, hbound⟩ := hreach (ContinuousMap.const P x) hε
    ⟨continuousForcedResponse (A θ) (B θ) T u,
      continuousForcedResponse_mem_reachableSubmodule (A θ) (B θ) T u, (hbound θ).trans_lt hr⟩

/-- Necessary condition `(N1)`: discrete-time uniform ensemble reachability implies pointwise
Kalman controllability at every $\theta \in P$. -/
theorem IsDiscreteUniformEnsembleReachable.isControllable [TopologicalSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hreach : IsDiscreteUniformEnsembleReachable A B) (θ : P) :
    IsControllable (A θ) (B θ) :=
  isControllable_of_dense_approximation fun x _ hε ↦
    let ⟨T, _, u, _, hr, hbound⟩ := hreach (ContinuousMap.const P x) hε
    ⟨controlTrajectory (A θ) (B θ) 0 u T,
      mem_reachableSubmodule_iff_exists_control.2 ⟨T, u, rfl⟩, (hbound θ).trans_lt hr⟩

/-- Necessary condition `(N1)`: polynomial ensemble reachability implies pointwise Kalman
controllability at every $\theta \in P$. -/
theorem IsPolynomialEnsembleReachable.isControllable [TopologicalSpace P]
    {A : P → Matrix n n 𝕜} {B : P → Matrix n m 𝕜}
    (hreach : IsPolynomialEnsembleReachable A B) (θ : P) :
    IsControllable (A θ) (B θ) :=
  isControllable_of_dense_approximation fun x _ hε ↦
    let ⟨p, _, hr, hbound⟩ := hreach (ContinuousMap.const P x) hε
    ⟨polyForcedResponse (A θ) (B θ) p,
      polyForcedResponse_mem_reachableSubmodule (A θ) (B θ) p, (hbound θ).trans_lt hr⟩

end Necessity

section Witnesses

/-- Positive `Fin 2` witness on the singleton parameter space `Fin 1`: the constant shift
integrator `(shiftMatrixFinTwo, singleInputFinTwo)` is polynomially ensemble reachable. -/
theorem isPolynomialEnsembleReachable_const_shiftMatrixFinTwo :
    IsPolynomialEnsembleReachable (fun _ : Fin 1 ↦ shiftMatrixFinTwo)
      (fun _ : Fin 1 ↦ singleInputFinTwo) := by
  intro f ε hε
  let x : Fin 2 → ℝ := f 0
  let p : Fin 1 → ℝ[X] := fun _ ↦ Polynomial.C (x 1) + Polynomial.C (x 0) * Polynomial.X
  refine ⟨p, 0, hε, fun θ ↦ ?_⟩
  have hθ : θ = 0 := Subsingleton.elim θ 0
  have heq : polyForcedResponse shiftMatrixFinTwo singleInputFinTwo p = f θ := by
    rw [hθ, polyForcedResponse_fin_one]
    ext i
    fin_cases i <;>
      simp [p, x, Algebra.algebraMap_eq_smul_one, shiftMatrixFinTwo_apply,
        singleInputFinTwo_apply, Matrix.mulVec, dotProduct]
  rw [heq, sub_self, norm_zero]

/-- Positive `Fin 2` witness on `Fin 1`: the constant shift integrator is discretely uniformly
ensemble reachable. -/
theorem isDiscreteUniformEnsembleReachable_const_shiftMatrixFinTwo :
    IsDiscreteUniformEnsembleReachable (fun _ : Fin 1 ↦ shiftMatrixFinTwo)
      (fun _ : Fin 1 ↦ singleInputFinTwo) :=
  isDiscreteUniformEnsembleReachable_of_poly isPolynomialEnsembleReachable_const_shiftMatrixFinTwo

/-- Positive `Fin 2` witness on `Fin 1`: the constant shift integrator is continuously uniformly
ensemble reachable at every positive horizon $T > 0$. -/
theorem isContinuousUniformEnsembleReachableAt_const_shiftMatrixFinTwo {T : ℝ} (hT : 0 < T) :
    IsContinuousUniformEnsembleReachableAt T (fun _ : Fin 1 ↦ shiftMatrixFinTwo)
      (fun _ : Fin 1 ↦ singleInputFinTwo) :=
  isContinuousUniformEnsembleReachableAt_of_poly continuous_const continuous_const
    isPolynomialEnsembleReachable_const_shiftMatrixFinTwo T hT

/-- Sharpness witness for `(N1)`: on any nonempty topological parameter space `P`, the constant
uncontrollable `Fin 2` pair `(1, singleInputFinTwo)` fails discrete, continuous, fixed-horizon
continuous, and polynomial ensemble reachability. -/
theorem not_ensembleReachable_const_one_singleInputFinTwo {P : Type*} [TopologicalSpace P]
    [Nonempty P] :
    ¬ IsDiscreteUniformEnsembleReachable
        (fun _ : P ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ : P ↦ singleInputFinTwo) ∧
      ¬ IsContinuousUniformEnsembleReachable
        (fun _ : P ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ : P ↦ singleInputFinTwo) ∧
      ¬ (∃ T : ℝ, IsContinuousUniformEnsembleReachableAt T
        (fun _ : P ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ : P ↦ singleInputFinTwo)) ∧
      ¬ IsPolynomialEnsembleReachable
        (fun _ : P ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ : P ↦ singleInputFinTwo) := by
  obtain ⟨θ₀⟩ := ‹Nonempty P›
  refine ⟨fun h ↦ not_isControllable_one_singleInputFinTwo (h.isControllable θ₀),
    fun h ↦ not_isControllable_one_singleInputFinTwo (h.isControllable θ₀),
    fun ⟨T, h⟩ ↦ not_isControllable_one_singleInputFinTwo (h.isControllable θ₀),
    fun h ↦ not_isControllable_one_singleInputFinTwo (h.isControllable θ₀)⟩

/-- Sharpness witness showing `(N1)` is not sufficient on non-singleton intervals: on `[0, 1]`,
the constant shift integrator `(shiftMatrixFinTwo, singleInputFinTwo)` is pointwise controllable
at every parameter, yet fails discrete, continuous, and polynomial ensemble reachability. -/
theorem const_shiftMatrixFinTwo_isControllable_not_ensembleReachable :
    (∀ θ : Set.Icc (0 : ℝ) 1,
        IsControllable ((fun _ : Set.Icc (0 : ℝ) 1 ↦ shiftMatrixFinTwo) θ)
          ((fun _ : Set.Icc (0 : ℝ) 1 ↦ singleInputFinTwo) θ)) ∧
      ¬ IsDiscreteUniformEnsembleReachable
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ shiftMatrixFinTwo)
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ singleInputFinTwo) ∧
      ¬ IsContinuousUniformEnsembleReachable
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ shiftMatrixFinTwo)
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ singleInputFinTwo) ∧
      ¬ IsPolynomialEnsembleReachable
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ shiftMatrixFinTwo)
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ singleInputFinTwo) := by
  let f : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) :=
    ⟨fun θ _ ↦ θ.val, continuous_pi fun _ ↦ continuous_subtypeVal⟩
  let θ₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let θ₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hconst_fail : ∀ (y : Fin 2 → ℝ) {r : ℝ}, r < (1 / 4 : ℝ) →
      ¬ (∀ θ : Set.Icc (0 : ℝ) 1, ‖y - f θ‖ ≤ r) := by
    intro y r hr hbound
    have hdiff : ‖f θ₁ - f θ₀‖ ≤ 2 * r := by
      calc ‖f θ₁ - f θ₀‖ = ‖(y - f θ₀) - (y - f θ₁)‖ := by congr 1; abel
        _ ≤ ‖y - f θ₀‖ + ‖y - f θ₁‖ := norm_sub_le _ _
        _ ≤ r + r := add_le_add (hbound θ₀) (hbound θ₁)
        _ = 2 * r := by ring
    have hval : ‖f θ₁ - f θ₀‖ = 1 := by
      have hge : 1 ≤ ‖f θ₁ - f θ₀‖ := by
        simpa [f, θ₀, θ₁] using norm_le_pi_norm (f θ₁ - f θ₀) 0
      have hle : ‖f θ₁ - f θ₀‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by simp [f, θ₀, θ₁]
      exact le_antisymm hle hge
    linarith
  refine ⟨fun _ ↦ isControllable_shiftMatrixFinTwo, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨T, _, u, r, hr, hbound⟩ := h f (by norm_num : (0 : ℝ) < 1 / 4)
    exact hconst_fail (controlTrajectory shiftMatrixFinTwo singleInputFinTwo 0 u T) hr hbound
  · intro h
    obtain ⟨T, _, u, _, r, hr, hbound⟩ := h f (by norm_num : (0 : ℝ) < 1 / 4)
    exact hconst_fail (continuousForcedResponse shiftMatrixFinTwo singleInputFinTwo T u) hr hbound
  · intro h
    obtain ⟨p, r, hr, hbound⟩ := h f (by norm_num : (0 : ℝ) < 1 / 4)
    exact hconst_fail (polyForcedResponse shiftMatrixFinTwo singleInputFinTwo p) hr hbound

end Witnesses

end Matrix
