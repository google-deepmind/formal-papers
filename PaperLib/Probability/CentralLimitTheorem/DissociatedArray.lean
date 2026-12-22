module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.Exchangeability.Arrays.Basic
public import TauCeti.Probability.Exchangeability.Arrays.Dissociated
public import TauCeti.Probability.Process.Array.AldousHoover.Basic

import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Dissociated
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Joint.Representation
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Map

/-!
# Moments, Variance Decomposition, and Aldous–Hoover Hájek Projection for Dissociated Arrays

This module establishes the second-order moment identities, exact finite-$n$ variance formula,
non-negativity and degeneracy dichotomy of the asymptotic variance functional $\tau^2$, and the
ergodic Aldous–Hoover Hájek $L^2$ projection for jointly exchangeable, jointly dissociated arrays
of real random variables.

## Main declarations

* `ProbabilityTheory.jointArrayAsympVar`,
  `ProbabilityTheory.jointArrayAsympVar_def`,
  `ProbabilityTheory.jointArrayAsympVar_eq_covariance_add`: asymptotic variance functional $\tau^2$
  for jointly exchangeable dissociated arrays.
* `ProbabilityTheory.jointlyExchangeable_map_comp_injective`,
  `ProbabilityTheory.jointlyExchangeable_identDistrib_diag`,
  `ProbabilityTheory.jointlyExchangeable_identDistrib_offDiag`,
  `ProbabilityTheory.jointlyExchangeable_identDistrib_offDiag_pair`,
  `ProbabilityTheory.jointlyExchangeable_memLp_all`,
  `ProbabilityTheory.jointlyExchangeable_integral_diag`,
  `ProbabilityTheory.jointlyExchangeable_integral_offDiag`,
  `ProbabilityTheory.jointlyExchangeable_variance_diag`,
  `ProbabilityTheory.jointlyExchangeable_variance_offDiag`,
  `ProbabilityTheory.jointlyExchangeable_variance_offDiag_add_swap`,
  `ProbabilityTheory.jointlyExchangeable_covariance_offDiag_pair`,
  `ProbabilityTheory.jointlyExchangeable_covariance_diag_offDiag_left`,
  `ProbabilityTheory.jointlyExchangeable_covariance_diag_offDiag_right`,
  `ProbabilityTheory.jointlyExchangeable_covariance_offDiag_fst_fst`,
  `ProbabilityTheory.jointlyExchangeable_covariance_offDiag_fst_snd`,
  `ProbabilityTheory.jointlyExchangeable_covariance_offDiag_snd_fst`,
  `ProbabilityTheory.jointlyExchangeable_covariance_offDiag_snd_snd`,
  `ProbabilityTheory.jointlyDissociated_covariance_eq_zero_of_disjoint`,
  `ProbabilityTheory.jointlyExchangeable_variance_sum_sq_eq`: moment invariance, zero-covariance
  off-block dissociation, and exact finite-$n$ variance formula.
* `ProbabilityTheory.jointArrayAsympVar_nonneg`,
  `ProbabilityTheory.covariance_diag_offDiag_add_eq_zero_of_jointArrayAsympVar_eq_zero`,
  `ProbabilityTheory.variance_sum_sq_of_jointArrayAsympVar_eq_zero`,
  `ProbabilityTheory.exists_ergodic_symm_kernel_dissociated`,
  `ProbabilityTheory.exists_hajek_l2_approx_dissociated`: non-negativity of $\tau^2$, the
  $\tau^2 = 0$ degeneracy dichotomy, ergodic symmetric-kernel coding, and the $O(n^2)$ $L^2$
  Aldous–Hoover Hájek approximation bound.

## References

* Daniel Gaigall, Stefan Weber, *Jointly Exchangeable Collective Risk Models: Interaction,
  Structure, and Limit Theorems*, arXiv:2504.06287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

open TauCeti.Probability
open TauCeti.Probability.AldousHoover

/-! ### 1. Asymptotic Variance Functional -/

section AsympVar

/-- Asymptotic variance functional `τ²` of a jointly exchangeable dissociated array:
`cov[X(0,1), X(0,2)] + cov[X(0,1), X(2,0)] + cov[X(1,0), X(0,2)] + cov[X(1,0), X(2,0)]`. -/
noncomputable def jointArrayAsympVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ × ℕ → Ω → ℝ) : ℝ :=
  cov[X (0, 1), X (0, 2); P] + cov[X (0, 1), X (2, 0); P] +
    cov[X (1, 0), X (0, 2); P] + cov[X (1, 0), X (2, 0); P]

/-- Definitional unfolding of `ProbabilityTheory.jointArrayAsympVar`. -/
theorem jointArrayAsympVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ × ℕ → Ω → ℝ) :
    jointArrayAsympVar P X =
      cov[X (0, 1), X (0, 2); P] + cov[X (0, 1), X (2, 0); P] +
        cov[X (1, 0), X (0, 2); P] + cov[X (1, 0), X (2, 0); P] := by
  rfl

/-- When entries are square-integrable on a finite measure space, `jointArrayAsympVar P X` equals
the covariance of the symmetrized pairs `X(0,1) + X(1,0)` and `X(0,2) + X(2,0)`. -/
theorem jointArrayAsympVar_eq_covariance_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hX : ∀ p, MemLp (X p) 2 P) :
    jointArrayAsympVar P X =
      cov[fun ω ↦ X (0, 1) ω + X (1, 0) ω, fun ω ↦ X (0, 2) ω + X (2, 0) ω; P] := by
  rw [jointArrayAsympVar_def]
  change _ = cov[X (0, 1) + X (1, 0), X (0, 2) + X (2, 0); P]
  rw [covariance_add_left (hX _) (hX _) ((hX _).add (hX _)),
    covariance_add_right (hX _) (hX _) (hX _),
    covariance_add_right (hX _) (hX _) (hX _)]
  ring

end AsympVar

/-! ### 2. Exchangeable and Dissociated Moment and Index-Pattern API -/

section ExchangeableMoments

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}

/-- Finite sub-arrays extracted along two injective maps `Fin m → ℕ` have the same joint
distribution when `X` is jointly exchangeable. -/
theorem jointlyExchangeable_map_comp_injective {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {m : ℕ}
    {e f : Fin m → ℕ} (he : Function.Injective e) (hf : Function.Injective f) :
    P.map (fun ω (p : Fin m × Fin m) ↦ X (e p.1, e p.2) ω) =
      P.map (fun ω (p : Fin m × Fin m) ↦ X (f p.1, f p.2) ω) := by
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_extending_pair f e hf he
  let read : (ℕ × ℕ → α) → (Fin m × Fin m → α) := fun x p ↦ x (f p.1, f p.2)
  have hread : Measurable read := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp := h.map_comp hX perm hread
  simpa only [read, hperm] using hcomp

private lemma identDistrib_of_injective_fin {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {m : ℕ}
    {e f : Fin m → ℕ} (he : Function.Injective e) (hf : Function.Injective f)
    {β : Type*} [MeasurableSpace β] {F : (Fin m × Fin m → α) → β} (hF : Measurable F) :
    IdentDistrib (fun ω ↦ F fun p ↦ X (e p.1, e p.2) ω)
      (fun ω ↦ F fun p ↦ X (f p.1, f p.2) ω) P P := by
  have he_meas : AEMeasurable (fun ω (p : Fin m × Fin m) ↦ X (e p.1, e p.2) ω) P :=
    aemeasurable_pi_iff.mpr fun p ↦ hX (e p.1, e p.2)
  have hf_meas : AEMeasurable (fun ω (p : Fin m × Fin m) ↦ X (f p.1, f p.2) ω) P :=
    aemeasurable_pi_iff.mpr fun p ↦ hX (f p.1, f p.2)
  refine ⟨hF.aemeasurable.comp_aemeasurable he_meas,
    hF.aemeasurable.comp_aemeasurable hf_meas, ?_⟩
  change P.map (F ∘ fun ω (p : Fin m × Fin m) ↦ X (e p.1, e p.2) ω) =
    P.map (F ∘ fun ω (p : Fin m × Fin m) ↦ X (f p.1, f p.2) ω)
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable he_meas,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hf_meas,
    jointlyExchangeable_map_comp_injective h hX he hf]

/-- Every diagonal entry `X (i, i)` of a jointly exchangeable array is identically distributed with
`X (0, 0)`. -/
theorem jointlyExchangeable_identDistrib_diag {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) (i : ℕ) :
    IdentDistrib (X (i, i)) (X (0, 0)) P P := by
  let e : Fin 1 → ℕ := fun _ ↦ i
  let f : Fin 1 → ℕ := fun _ ↦ 0
  have he : Function.Injective e := fun a b _ ↦ Subsingleton.elim a b
  have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
  simpa [e, f] using identDistrib_of_injective_fin h hX he hf (measurable_pi_apply (0, 0))

private lemma inj_fin2 {a b : ℕ} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro x y h; fin_cases x <;> fin_cases y <;> simp_all

private lemma inj_fin3 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro x y h; fin_cases x <;> fin_cases y <;> simp_all

/-- Every off-diagonal entry `X (i, j)` (`i ≠ j`) of a jointly exchangeable array is identically
distributed with `X (0, 1)`. -/
theorem jointlyExchangeable_identDistrib_offDiag {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    IdentDistrib (X (i, j)) (X (0, 1)) P P := by
  simpa using identDistrib_of_injective_fin h hX (inj_fin2 hij) (inj_fin2 zero_ne_one)
    (measurable_pi_apply (0, 1))

/-- Every off-diagonal transposed pair `(X (i, j), X (j, i))` (`i ≠ j`) of a jointly exchangeable
array is identically distributed with `(X (0, 1), X (1, 0))`. -/
theorem jointlyExchangeable_identDistrib_offDiag_pair {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    IdentDistrib (fun ω ↦ (X (i, j) ω, X (j, i) ω))
      (fun ω ↦ (X (0, 1) ω, X (1, 0) ω)) P P := by
  simpa using identDistrib_of_injective_fin h hX (inj_fin2 hij) (inj_fin2 zero_ne_one)
    ((measurable_pi_apply (0, 1)).prodMk (measurable_pi_apply (1, 0)))

private lemma identDistrib_pair_of_injective_fin {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {m : ℕ}
    {e f : Fin m → ℕ} (he : Function.Injective e) (hf : Function.Injective f)
    (a b : Fin m × Fin m) :
    IdentDistrib (fun ω ↦ (X (e a.1, e a.2) ω, X (e b.1, e b.2) ω))
      (fun ω ↦ (X (f a.1, f a.2) ω, X (f b.1, f b.2) ω)) P P :=
  identDistrib_of_injective_fin h hX he hf
    ((measurable_pi_apply a).prodMk (measurable_pi_apply b))

private lemma covariance_eq_of_identDistrib_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {A B : Ω₁ → ℝ} {C D : Ω₂ → ℝ}
    (hAB : IdentDistrib (fun ω ↦ (A ω, B ω)) (fun ω ↦ (C ω, D ω)) P₁ P₂) :
    cov[A, B; P₁] = cov[C, D; P₂] := by
  have hAC : IdentDistrib A C P₁ P₂ := by simpa [Function.comp_def] using hAB.comp measurable_fst
  have hBD : IdentDistrib B D P₁ P₂ := by simpa [Function.comp_def] using hAB.comp measurable_snd
  have h1 : P₁[A] = P₂[C] := hAC.integral_eq
  have h2 : P₁[B] = P₂[D] := hBD.integral_eq
  have hmul : IdentDistrib (fun ω ↦ (A ω - P₁[A]) * (B ω - P₁[B]))
      (fun ω ↦ (C ω - P₂[C]) * (D ω - P₂[D])) P₁ P₂ := by
    rw [← h1, ← h2]
    exact hAB.comp ((measurable_fst.sub_const _).mul (measurable_snd.sub_const _))
  exact hmul.integral_eq

/-- If `X (0, 0)` and `X (0, 1)` lie in `L^p(P)` for a jointly exchangeable array, then every
entry `X q` lies in `L^p(P)`. -/
theorem jointlyExchangeable_memLp_all {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {p : ℝ≥0∞}
    (h00 : MemLp (X (0, 0)) p P) (h01 : MemLp (X (0, 1)) p P) (q : ℕ × ℕ) :
    MemLp (X q) p P := by
  rcases q with ⟨i, j⟩
  by_cases hij : i = j
  · subst hij; exact (jointlyExchangeable_identDistrib_diag h hX i).symm.memLp_snd h00
  · exact (jointlyExchangeable_identDistrib_offDiag h hX hij).symm.memLp_snd h01

/-- All diagonal entries of a jointly exchangeable real array share the expectation of
`X (0, 0)`. -/
theorem jointlyExchangeable_integral_diag {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) (i : ℕ) :
    ∫ ω, X (i, i) ω ∂P = ∫ ω, X (0, 0) ω ∂P :=
  (jointlyExchangeable_identDistrib_diag h hX i).integral_eq

/-- All off-diagonal entries of a jointly exchangeable real array share the expectation of
`X (0, 1)`. -/
theorem jointlyExchangeable_integral_offDiag {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, X (i, j) ω ∂P = ∫ ω, X (0, 1) ω ∂P :=
  (jointlyExchangeable_identDistrib_offDiag h hX hij).integral_eq

/-- All diagonal entries of a jointly exchangeable real array share the variance of `X (0, 0)`. -/
theorem jointlyExchangeable_variance_diag {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) (i : ℕ) :
    Var[X (i, i); P] = Var[X (0, 0); P] :=
  (jointlyExchangeable_identDistrib_diag h hX i).variance_eq

/-- All off-diagonal entries of a jointly exchangeable real array share the variance of
`X (0, 1)`. -/
theorem jointlyExchangeable_variance_offDiag {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    Var[X (i, j); P] = Var[X (0, 1); P] :=
  (jointlyExchangeable_identDistrib_offDiag h hX hij).variance_eq

/-- All symmetrized off-diagonal pairs `X (i, j) + X (j, i)` (`i ≠ j`) of a jointly exchangeable
real array share the variance of `X (0, 1) + X (1, 0)`. -/
theorem jointlyExchangeable_variance_offDiag_add_swap {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    Var[fun ω ↦ X (i, j) ω + X (j, i) ω; P] = Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] :=
  ((jointlyExchangeable_identDistrib_offDiag_pair h hX hij).comp
    (measurable_fst.add measurable_snd)).variance_eq

/-- All transposed off-diagonal pairs `(X (i, j), X (j, i))` (`i ≠ j`) of a jointly exchangeable
real array share the covariance `cov[X (0, 1), X (1, 0); P]`. -/
theorem jointlyExchangeable_covariance_offDiag_pair {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    cov[X (i, j), X (j, i); P] = cov[X (0, 1), X (1, 0); P] :=
  covariance_eq_of_identDistrib_pair (jointlyExchangeable_identDistrib_offDiag_pair h hX hij)

private lemma cov_fin2 {X : ℕ × ℕ → Ω → ℝ} (h : JointlyExchangeable P X)
    (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) (a b : Fin 2 × Fin 2) :
    cov[fun ω ↦ X (![i, j] a.1, ![i, j] a.2) ω, fun ω ↦ X (![i, j] b.1, ![i, j] b.2) ω; P] =
      cov[fun ω ↦ X (![0, 1] a.1, ![0, 1] a.2) ω, fun ω ↦ X (![0, 1] b.1, ![0, 1] b.2) ω; P] :=
  covariance_eq_of_identDistrib_pair
    (identDistrib_pair_of_injective_fin h hX (inj_fin2 hij) (inj_fin2 zero_ne_one) a b)

private lemma cov_fin3 {X : ℕ × ℕ → Ω → ℝ} (h : JointlyExchangeable P X)
    (hX : ∀ p, AEMeasurable (X p) P) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : Fin 3 × Fin 3) :
    cov[fun ω ↦ X (![i, j, k] a.1, ![i, j, k] a.2) ω,
        fun ω ↦ X (![i, j, k] b.1, ![i, j, k] b.2) ω; P] =
      cov[fun ω ↦ X (![0, 1, 2] a.1, ![0, 1, 2] a.2) ω,
        fun ω ↦ X (![0, 1, 2] b.1, ![0, 1, 2] b.2) ω; P] :=
  covariance_eq_of_identDistrib_pair (identDistrib_pair_of_injective_fin h hX
    (inj_fin3 hij hik hjk) (inj_fin3 (by decide) (by decide) (by decide)) a b)

/-- All pairs `(X (i, i), X (i, j))` (`i ≠ j`) share the covariance `cov[X (0, 0), X (0, 1); P]`. -/
theorem jointlyExchangeable_covariance_diag_offDiag_left {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    cov[X (i, i), X (i, j); P] = cov[X (0, 0), X (0, 1); P] := by
  simpa using cov_fin2 h hX hij (0, 0) (0, 1)

/-- All pairs `(X (i, i), X (j, i))` (`i ≠ j`) share the covariance `cov[X (0, 0), X (1, 0); P]`. -/
theorem jointlyExchangeable_covariance_diag_offDiag_right {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j : ℕ} (hij : i ≠ j) :
    cov[X (i, i), X (j, i); P] = cov[X (0, 0), X (1, 0); P] := by
  simpa using cov_fin2 h hX hij (0, 0) (1, 0)

/-- For pairwise distinct `i, j, k`, `cov[X (i, j), X (i, k); P] = cov[X (0, 1), X (0, 2); P]`. -/
theorem jointlyExchangeable_covariance_offDiag_fst_fst {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cov[X (i, j), X (i, k); P] = cov[X (0, 1), X (0, 2); P] := by
  simpa using cov_fin3 h hX hij hik hjk (0, 1) (0, 2)

/-- For pairwise distinct `i, j, k`, `cov[X (i, j), X (k, i); P] = cov[X (0, 1), X (2, 0); P]`. -/
theorem jointlyExchangeable_covariance_offDiag_fst_snd {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cov[X (i, j), X (k, i); P] = cov[X (0, 1), X (2, 0); P] := by
  simpa using cov_fin3 h hX hij hik hjk (0, 1) (2, 0)

/-- For pairwise distinct `i, j, k`, `cov[X (j, i), X (i, k); P] = cov[X (1, 0), X (0, 2); P]`. -/
theorem jointlyExchangeable_covariance_offDiag_snd_fst {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cov[X (j, i), X (i, k); P] = cov[X (1, 0), X (0, 2); P] := by
  simpa using cov_fin3 h hX hij hik hjk (1, 0) (0, 2)

/-- For pairwise distinct `i, j, k`, `cov[X (j, i), X (k, i); P] = cov[X (1, 0), X (2, 0); P]`. -/
theorem jointlyExchangeable_covariance_offDiag_snd_snd {X : ℕ × ℕ → Ω → ℝ}
    (h : JointlyExchangeable P X) (hX : ∀ p, AEMeasurable (X p) P) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cov[X (j, i), X (k, i); P] = cov[X (1, 0), X (2, 0); P] := by
  simpa using cov_fin3 h hX hij hik hjk (1, 0) (2, 0)

private lemma integral_mul_eq_mul_integral_of_indepFun [IsFiniteMeasure P]
    {f g : Ω → ℝ} (hfg : f ⟂ᵢ[P] g) (hf : Measurable f) (hg : Measurable g) :
    ∫ ω, f ω * g ω ∂P = (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by
  calc ∫ ω, f ω * g ω ∂P
      = ∫ p : ℝ × ℝ, p.1 * p.2 ∂(P.map fun ω ↦ (f ω, g ω)) := by
        rw [integral_map (hf.prodMk hg).aemeasurable (by fun_prop)]
    _ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂((P.map f).prod (P.map g)) := by
        rw [hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    _ = (∫ x, x ∂(P.map f)) * (∫ y, y ∂(P.map g)) := integral_prod_mul id id
    _ = (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by
        rw [integral_map (f := fun x : ℝ ↦ x) hf.aemeasurable (by fun_prop),
          integral_map (f := fun x : ℝ ↦ x) hg.aemeasurable (by fun_prop)]

private lemma integral_sub_integral_eq_zero [IsProbabilityMeasure P] {A : Ω → ℝ} :
    ∫ ω, (A ω - P[A]) ∂P = 0 := by
  by_cases hint : Integrable A P
  · rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  · simp [integral_undef hint]

/-- Entries of a jointly dissociated array indexed by disjoint pairs `{i, j}` and `{i', j'}` are
uncorrelated (`cov[X (i, j), X (i', j'); P] = 0`). -/
theorem jointlyDissociated_covariance_eq_zero_of_disjoint [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℝ} (hd : JointlyDissociated P X) (hX : ∀ p, Measurable (X p))
    {i j i' j' : ℕ} (h1 : i ≠ i') (h2 : i ≠ j') (h3 : j ≠ i') (h4 : j ≠ j') :
    cov[X (i, j), X (i', j'); P] = 0 := by
  have hdisj : Disjoint ({i, j} : Set ℕ) ({i', j'} : Set ℕ) := by
    rw [Set.disjoint_left]; intro x hx hx'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> contradiction
  have hind : X (i, j) ⟂ᵢ[P] X (i', j') :=
    indep_of_indep_of_le (hd.indep_blockSigma_prod_self hdisj)
    (measurable_blockSigma_of_mem (Z := X) (S := {i, j} ×ˢ {i, j})
      (Set.mk_mem_prod (by simp) (by simp))).comap_le
    (measurable_blockSigma_of_mem (Z := X) (S := {i', j'} ×ˢ {i', j'})
      (Set.mk_mem_prod (by simp) (by simp))).comap_le
  have hind_sub : (fun ω ↦ X (i, j) ω - P[X (i, j)]) ⟂ᵢ[P]
      (fun ω ↦ X (i', j') ω - P[X (i', j')]) :=
    hind.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  rw [covariance, integral_mul_eq_mul_integral_of_indepFun hind_sub
      ((hX _).sub_const _) ((hX _).sub_const _), integral_sub_integral_eq_zero, zero_mul]

private def offDiagPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 < p.2)

private lemma mem_offDiagPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ offDiagPairs n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  simp [offDiagPairs, and_assoc]

private lemma offDiagPairs_succ (n : ℕ) :
    offDiagPairs (n + 1) = offDiagPairs n ∪ (Finset.range n).image (fun i ↦ (i, n)) := by
  ext ⟨a, b⟩
  simp only [mem_offDiagPairs, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hb, hab⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hb) with rfl | hb'
    · exact Or.inr ⟨a, hab, rfl, rfl⟩
    · exact Or.inl ⟨hab.trans hb', hb', hab⟩
  · rintro (⟨ha, hb, hab⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega

private lemma disjoint_offDiagPairs_image (n : ℕ) :
    Disjoint (offDiagPairs n) ((Finset.range n).image (fun i ↦ (i, n))) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  rw [mem_offDiagPairs] at h1
  rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
  have hb := (Prod.mk.inj hi).2; omega

private lemma card_offDiagPairs_mul_two (n : ℕ) :
    2 * ((offDiagPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hnat : 2 * (offDiagPairs n).card = n * (n - 1) := by
    induction n with
    | zero => simp [offDiagPairs]
    | succ n ih =>
      have hinj : Function.Injective (fun i : ℕ ↦ (i, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
      rw [offDiagPairs_succ, Finset.card_union_of_disjoint (disjoint_offDiagPairs_image n),
        Finset.card_image_of_injective _ hinj, Finset.card_range, mul_add, ih, Nat.add_sub_cancel]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]; ring
  rcases n with _ | n
  · have h0 : (offDiagPairs 0).card = 0 := by simp [offDiagPairs]
    simp [h0]
  · have hcast : ((2 * (offDiagPairs (n + 1)).card : ℕ) : ℝ) = (((n + 1) * n : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Nat.add_sub_cancel] using hnat)
    push_cast at hcast ⊢; linarith

private lemma sum_sq_eq_diag_add_offDiagPairs {β : Type*} [AddCommMonoid β]
    (f : ℕ × ℕ → β) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) =
      (∑ i ∈ Finset.range n, f (i, i)) + ∑ p ∈ offDiagPairs n, (f p + f p.swap) := by
  induction n with
  | zero => simp [offDiagPairs]
  | succ n ih =>
    have hinj : Function.Injective (fun i : ℕ ↦ (i, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [offDiagPairs_succ, Finset.sum_union (disjoint_offDiagPairs_image n),
      Finset.sum_image (fun a _ b _ h ↦ hinj h), Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    simp only [Prod.swap_prod_mk]
    rw [Finset.sum_add_distrib, ih, Finset.sum_add_distrib,
      Finset.sum_add_distrib (f := fun x ↦ f (x, n)) (g := fun x ↦ f (n, x))]
    abel

private lemma memLp_offDiag_pair {X : ℕ × ℕ → Ω → ℝ}
    (hX_Lp : ∀ p, MemLp (X p) 2 P) (p : ℕ × ℕ) :
    MemLp (fun ω ↦ X (p.1, p.2) ω + X (p.2, p.1) ω) 2 P :=
  (hX_Lp (p.1, p.2)).add (hX_Lp (p.2, p.1))

private lemma covariance_offDiag_pair_one_overlap [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hne : (a, b) ≠ (c, d))
    (hshare : a = c ∨ a = d ∨ b = c ∨ b = d) :
    cov[fun ω ↦ X (a, b) ω + X (b, a) ω, fun ω ↦ X (c, d) ω + X (d, c) ω; P] =
      jointArrayAsympVar P X := by
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  have expand (u v x : ℕ) (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) :
      cov[fun ω ↦ X (u, v) ω + X (v, u) ω, fun ω ↦ X (u, x) ω + X (x, u) ω; P] =
        jointArrayAsympVar P X := by
    change cov[X (u, v) + X (v, u), X (u, x) + X (x, u); P] = _
    rw [covariance_add_left (hX_Lp _) (hX_Lp _) ((hX_Lp _).add (hX_Lp _)),
      covariance_add_right (hX_Lp _) (hX_Lp _) (hX_Lp _),
      covariance_add_right (hX_Lp _) (hX_Lp _) (hX_Lp _),
      jointlyExchangeable_covariance_offDiag_fst_fst hexch hAEM huv hux hvx,
      jointlyExchangeable_covariance_offDiag_fst_snd hexch hAEM huv hux hvx,
      jointlyExchangeable_covariance_offDiag_snd_fst hexch hAEM huv hux hvx,
      jointlyExchangeable_covariance_offDiag_snd_snd hexch hAEM huv hux hvx,
      jointArrayAsympVar_def]
    ring
  have swap_fn (u v : ℕ) : (fun ω ↦ X (u, v) ω + X (v, u) ω) = fun ω ↦ X (v, u) ω + X (u, v) ω :=
    funext fun ω ↦ add_comm _ _
  rcases hshare with rfl | rfl | rfl | rfl
  · exact expand a b d hab.ne hcd.ne fun h ↦ hne (by simp [h])
  · rw [swap_fn c a]; exact expand a b c hab.ne hcd.ne' (by omega)
  · rw [swap_fn a b]; exact expand b a d hab.ne' hcd.ne (by omega)
  · rw [swap_fn a b, swap_fn c b]; exact expand b a c hab.ne' hcd.ne' fun h ↦ hne (by simp [h])

private lemma covariance_offDiag_pair_disjoint [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℝ} (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    {a b c d : ℕ} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cov[fun ω ↦ X (a, b) ω + X (b, a) ω, fun ω ↦ X (c, d) ω + X (d, c) ω; P] = 0 := by
  change cov[X (a, b) + X (b, a), X (c, d) + X (d, c); P] = 0
  rw [covariance_add_left (hX_Lp _) (hX_Lp _) ((hX_Lp _).add (hX_Lp _)),
    covariance_add_right (hX_Lp _) (hX_Lp _) (hX_Lp _),
    covariance_add_right (hX_Lp _) (hX_Lp _) (hX_Lp _),
    jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hac had hbc hbd,
    jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas had hac hbd hbc,
    jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hbc hbd hac had,
    jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hbd hbc had hac]
  ring

private lemma sum_offDiagPairs_covariance_fixed [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (n : ℕ) {p : ℕ × ℕ} (hp : p ∈ offDiagPairs n) :
    ∑ q ∈ offDiagPairs n,
        cov[fun ω ↦ X (p.1, p.2) ω + X (p.2, p.1) ω,
          fun ω ↦ X (q.1, q.2) ω + X (q.2, q.1) ω; P] =
      Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] +
        2 * ((n : ℝ) - 2) * jointArrayAsympVar P X := by
  classical
  have hAEM : ∀ q, AEMeasurable (X q) P := fun q ↦ (hX_meas q).aemeasurable
  rcases mem_offDiagPairs.mp hp with ⟨hp1, hp2, hp12⟩
  let R : Finset ℕ := ((Finset.range n).erase p.1).erase p.2
  have hR_card : (R.card : ℝ) = (n : ℝ) - 2 := by
    have hp1m : p.1 ∈ Finset.range n := Finset.mem_range.mpr hp1
    have hp2m : p.2 ∈ (Finset.range n).erase p.1 :=
      Finset.mem_erase.mpr ⟨hp12.ne', Finset.mem_range.mpr hp2⟩
    have hnat : R.card = n - 2 := by
      dsimp only [R]; rw [Finset.card_erase_of_mem hp2m, Finset.card_erase_of_mem hp1m,
        Finset.card_range]; omega
    rw [hnat, Nat.cast_sub (by omega)]; norm_num
  let mk (x k : ℕ) : ℕ × ℕ := if x < k then (x, k) else (k, x)
  have hmk_inj (x : ℕ) (hx_eq : x = p.1 ∨ x = p.2) : Set.InjOn (mk x) R := by
    intro a ha b hb hab
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_range, R] at ha hb
    dsimp only [mk] at hab; split_ifs at hab <;> simp only [Prod.mk.injEq] at hab <;> omega
  have hmk_sub (x : ℕ) (hx : x < n) (hx_eq : x = p.1 ∨ x = p.2) :
      R.image (mk x) ⊆ offDiagPairs n := by
    intro q hq; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_erase, Finset.mem_range, R] at hk
    dsimp only [mk]; split_ifs <;> rw [mem_offDiagPairs] <;> omega
  have hp_not (x : ℕ) : p ∉ R.image (mk x) := by
    intro hmem; obtain ⟨k, hk, hkq⟩ := Finset.mem_image.mp hmem
    simp only [Finset.mem_erase, Finset.mem_range, R] at hk
    dsimp only [mk] at hkq; split_ifs at hkq <;> simp only [Prod.ext_iff] at hkq <;> omega
  let S_A := R.image (mk p.1)
  let S_B := R.image (mk p.2)
  have hdisj_AB : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]; intro q hqA hqB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hqA
    obtain ⟨l, hl, hkl⟩ := Finset.mem_image.mp hqB
    simp only [Finset.mem_erase, Finset.mem_range, R] at hk hl
    dsimp only [mk] at hkl; split_ifs at hkl <;> simp only [Prod.mk.injEq] at hkl <;> omega
  let T : Finset (ℕ × ℕ) := insert p (S_A ∪ S_B)
  have hT_sub : T ⊆ offDiagPairs n := Finset.insert_subset_iff.mpr
    ⟨hp, Finset.union_subset (hmk_sub p.1 hp1 (Or.inl rfl)) (hmk_sub p.2 hp2 (Or.inr rfl))⟩
  rw [← Finset.sum_sdiff hT_sub]
  have hrest_zero : ∑ q ∈ offDiagPairs n \ T,
      cov[fun ω ↦ X (p.1, p.2) ω + X (p.2, p.1) ω,
        fun ω ↦ X (q.1, q.2) ω + X (q.2, q.1) ω; P] = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hq_mem, hq_not_T⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hq1, hq2, hq12⟩ := mem_offDiagPairs.mp hq_mem
    have hqp : q ≠ p := fun h ↦ hq_not_T (h ▸ Finset.mem_insert_self p _)
    have hnot (x k : ℕ) (hx : x = p.1 ∨ x = p.2) (hk : k < n) (hk1 : k ≠ p.1)
        (hk2 : k ≠ p.2) (heq : mk x k = q) : False := by
      have hkR : k ∈ R := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr
        ⟨hk1, Finset.mem_range.mpr hk⟩⟩
      apply hq_not_T; refine Finset.mem_insert_of_mem ?_
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hkR, heq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkR, heq⟩)
    have hne11 : p.1 ≠ q.1 := fun h ↦ if hq2p2 : q.2 = p.2 then hqp (Prod.ext h.symm hq2p2)
      else hnot p.1 q.2 (Or.inl rfl) hq2 (h ▸ hq12).ne' hq2p2 (by
        dsimp only [mk]; split_ifs <;> [exact Prod.ext h rfl; omega])
    have hne12 : p.1 ≠ q.2 := fun h ↦ if hq1p2 : q.1 = p.2 then (by omega)
      else hnot p.1 q.1 (Or.inl rfl) hq1 (h ▸ hq12).ne hq1p2 (by
        dsimp only [mk]; split_ifs <;> [omega; exact Prod.ext rfl h])
    have hne21 : p.2 ≠ q.1 := fun h ↦ if hq2p1 : q.2 = p.1 then (by omega)
      else hnot p.2 q.2 (Or.inr rfl) hq2 hq2p1 (h ▸ hq12).ne' (by
        dsimp only [mk]; split_ifs <;> [exact Prod.ext h rfl; omega])
    have hne22 : p.2 ≠ q.2 := fun h ↦ if hq1p1 : q.1 = p.1 then hqp (Prod.ext hq1p1 h.symm)
      else hnot p.2 q.1 (Or.inr rfl) hq1 hq1p1 (h ▸ hq12).ne (by
        dsimp only [mk]; split_ifs <;> [omega; exact Prod.ext rfl h])
    exact covariance_offDiag_pair_disjoint hd hX_meas hX_Lp hne11 hne12 hne21 hne22
  have hsum_share (x : ℕ) (hx : x < n) (hx_eq : x = p.1 ∨ x = p.2) :
      ∑ q ∈ R.image (mk x), cov[fun ω ↦ X (p.1, p.2) ω + X (p.2, p.1) ω,
        fun ω ↦ X (q.1, q.2) ω + X (q.2, q.1) ω; P] = ((n : ℝ) - 2) * jointArrayAsympVar P X := by
    rw [Finset.sum_congr rfl fun q hq ↦ ?_, Finset.sum_const, nsmul_eq_mul,
      Finset.card_image_of_injOn (hmk_inj x hx_eq), hR_card]
    have hq_mem := mem_offDiagPairs.mp (hmk_sub x hx hx_eq hq)
    have hqp : (p.1, p.2) ≠ (q.1, q.2) := fun heq ↦ hp_not x
      (by rw [show p = q from Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)]; exact hq)
    obtain ⟨k, _, hkq⟩ := Finset.mem_image.mp hq
    have hsh : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 := by
      dsimp only [mk] at hkq; split_ifs at hkq <;> rcases hx_eq with rfl | rfl <;>
        [exact Or.inl (by rw [← hkq]); exact Or.inr (Or.inr (Or.inl (by rw [← hkq])));
         exact Or.inr (Or.inl (by rw [← hkq])); exact Or.inr (Or.inr (Or.inr (by rw [← hkq])))]
    exact covariance_offDiag_pair_one_overlap hexch hX_meas hX_Lp hp12 hq_mem.2.2 hqp hsh
  rw [hrest_zero, zero_add, Finset.sum_insert (fun h ↦ by
      rcases Finset.mem_union.mp h with h | h <;> [exact hp_not p.1 h; exact hp_not p.2 h]),
    covariance_self (memLp_offDiag_pair hX_Lp p).aemeasurable,
    jointlyExchangeable_variance_offDiag_add_swap hexch hAEM hp12.ne,
    Finset.sum_union hdisj_AB, hsum_share p.1 hp1 (Or.inl rfl), hsum_share p.2 hp2 (Or.inr rfl)]
  ring

private lemma sum_range_eq_pair {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (f : ℕ → ℝ) (hf : ∀ k < n, k ≠ a → k ≠ b → f k = 0) :
    ∑ k ∈ Finset.range n, f k = f a + f b := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr ha), ← Finset.add_sum_erase _ f
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr hb⟩)]
  have h0 : ∑ k ∈ ((Finset.range n).erase a).erase b, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hk
    exact hf k hk.2.2 hk.2.1 hk.1
  rw [h0, add_zero]

/-- Exact finite-$n$ variance formula for the $n \times n$ partial sum of a jointly exchangeable,
jointly dissociated square-integrable array, valid for all `n : ℕ`. -/
theorem jointlyExchangeable_variance_sum_sq_eq [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P) (n : ℕ) :
    Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P] =
      (n : ℝ) * Var[X (0, 0); P] +
        (n : ℝ) * ((n : ℝ) - 1) *
          (2 * cov[X (0, 0), X (0, 1); P] + 2 * cov[X (0, 0), X (1, 0); P] +
            Var[X (0, 1); P] + cov[X (0, 1), X (1, 0); P]) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * jointArrayAsympVar P X := by
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  let D : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, X (i, i) ω
  let O : Ω → ℝ := fun ω ↦ ∑ p ∈ offDiagPairs n, (X (p.1, p.2) ω + X (p.2, p.1) ω)
  have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) =
      fun ω ↦ D ω + O ω := funext fun ω ↦ sum_sq_eq_diag_add_offDiagPairs (fun p ↦ X p ω) n
  have hD_Lp : MemLp D 2 P := by
    convert memLp_finsetSum' (Finset.range n) fun i _ ↦ hX_Lp (i, i); ext ω; simp [D]
  have hO_Lp : MemLp O 2 P := by
    convert memLp_finsetSum' (offDiagPairs n) fun p _ ↦ memLp_offDiag_pair hX_Lp p; ext ω; simp [O]
  rw [hsum_eq, variance_fun_add hD_Lp hO_Lp]
  have hvarD : Var[D; P] = (n : ℝ) * Var[X (0, 0); P] := by
    rw [variance_fun_sum' fun i _ ↦ hX_Lp (i, i)]
    have hdiag_i (i : ℕ) (hi : i ∈ Finset.range n) :
        ∑ j ∈ Finset.range n, cov[X (i, i), X (j, j); P] = Var[X (0, 0); P] := by
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hX_meas _).aemeasurable,
          jointlyExchangeable_variance_diag hexch hAEM i]
      · intro j _ hji
        exact jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hji.symm hji.symm
          hji.symm hji.symm
      · exact fun hi_not ↦ absurd hi hi_not
    rw [Finset.sum_congr rfl hdiag_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcovDO : cov[D, O; P] = (offDiagPairs n).card *
      (2 * cov[X (0, 0), X (0, 1); P] + 2 * cov[X (0, 0), X (1, 0); P]) := by
    rw [covariance_fun_sum_fun_sum' (fun i _ ↦ hX_Lp (i, i))
      (fun p _ ↦ memLp_offDiag_pair hX_Lp p), Finset.sum_comm]
    have hp_term (p : ℕ × ℕ) (hp : p ∈ offDiagPairs n) :
        ∑ i ∈ Finset.range n, cov[X (i, i), fun ω ↦ X (p.1, p.2) ω + X (p.2, p.1) ω; P] =
          2 * cov[X (0, 0), X (0, 1); P] + 2 * cov[X (0, 0), X (1, 0); P] := by
      rcases mem_offDiagPairs.mp hp with ⟨hp1, hp2, hp12⟩
      have hterm (i : ℕ) : cov[X (i, i), fun ω ↦ X (p.1, p.2) ω + X (p.2, p.1) ω; P] =
          cov[X (i, i), X (p.1, p.2); P] + cov[X (i, i), X (p.2, p.1); P] := by
        change cov[X (i, i), X (p.1, p.2) + X (p.2, p.1); P] = _
        exact covariance_add_right (hX_Lp _) (hX_Lp _) (hX_Lp _)
      simp_rw [hterm]
      rw [sum_range_eq_pair hp1 hp2 hp12.ne]
      · rw [jointlyExchangeable_covariance_diag_offDiag_left hexch hAEM hp12.ne,
          jointlyExchangeable_covariance_diag_offDiag_right hexch hAEM hp12.ne,
          jointlyExchangeable_covariance_diag_offDiag_right hexch hAEM hp12.ne',
          jointlyExchangeable_covariance_diag_offDiag_left hexch hAEM hp12.ne']
        ring
      · intro k _ hk1 hk2
        rw [jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hk1 hk2 hk1 hk2,
          jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hk2 hk1 hk2 hk1, add_zero]
    rw [Finset.sum_congr rfl hp_term, Finset.sum_const, nsmul_eq_mul]
  have hvarO : Var[O; P] = (offDiagPairs n).card * Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] +
      2 * (offDiagPairs n).card * ((n : ℝ) - 2) * jointArrayAsympVar P X := by
    rw [variance_fun_sum' fun p _ ↦ memLp_offDiag_pair hX_Lp p,
      Finset.sum_congr rfl fun p hp ↦ sum_offDiagPairs_covariance_fixed hexch hd hX_meas hX_Lp n hp,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hpair_var : Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] =
      2 * Var[X (0, 1); P] + 2 * cov[X (0, 1), X (1, 0); P] := by
    change Var[X (0, 1) + X (1, 0); P] = _
    rw [variance_add (hX_Lp (0, 1)) (hX_Lp (1, 0)),
      jointlyExchangeable_variance_offDiag hexch hAEM (by decide : (1 : ℕ) ≠ 0)]
    ring
  rw [hvarD, hcovDO, hvarO, hpair_var]
  linear_combination (2 * cov[X (0, 0), X (0, 1); P] + 2 * cov[X (0, 0), X (1, 0); P] +
    Var[X (0, 1); P] + cov[X (0, 1), X (1, 0); P] +
    ((n : ℝ) - 2) * jointArrayAsympVar P X) * (card_offDiagPairs_mul_two n)

end ExchangeableMoments

/-! ### 3. Aldous–Hoover Hájek Decomposition and Degeneracy Dichotomy -/

section AldousHooverHajek

private lemma map_eval_prod_of_notMem {κ α : Type*} [MeasurableSpace α]
    {q : NoiseIndex Unit (Sym2 ℕ)} {e : κ → NoiseIndex Unit (Sym2 ℕ)}
    (hq : ∀ a, e a ≠ q) {φ : (κ → I) → α} (hφ : Measurable φ) :
    (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u q, φ (fun a ↦ u (e a)))) =
      (volume : Measure I).prod
        ((noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ φ (fun a ↦ u (e a)))) := by
  have hind_rest : IndepFun (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ ({q} : Set _).domRestrict u)
      (fun u ↦ ({q}ᶜ : Set _).domRestrict u) (noiseMeasure Unit (Sym2 ℕ)) := by
    rw [noiseMeasure_def]
    exact indepFun_domRestrict_infinitePi _ disjoint_compl_right
  have h1_meas : Measurable fun x : ↥({q} : Set (NoiseIndex Unit (Sym2 ℕ))) → I ↦
      x ⟨q, rfl⟩ := measurable_pi_apply _
  have h2_meas : Measurable fun x : ↥({q}ᶜ : Set (NoiseIndex Unit (Sym2 ℕ))) → I ↦
      φ (fun a ↦ x ⟨e a, hq a⟩) :=
    hφ.comp (Measurable.of_eval fun a ↦ measurable_pi_apply _)
  have hind : (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u q) ⟂ᵢ[noiseMeasure Unit (Sym2 ℕ)]
      (fun u ↦ φ (fun a ↦ u (e a))) := hind_rest.comp h1_meas h2_meas
  have h2_u_meas : Measurable fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦
      φ (fun a ↦ u (e a)) :=
    hφ.comp (Measurable.of_eval fun a ↦ measurable_pi_apply _)
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply q).aemeasurable h2_u_meas.aemeasurable,
    map_eval_noiseMeasure]

private lemma map_noise_3 {q₀ q₁ q₂ : NoiseIndex Unit (Sym2 ℕ)}
    (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h12 : q₁ ≠ q₂) :
    (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u q₀, u q₁, u q₂)) =
      (volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I)) := by
  let e : Fin 2 → NoiseIndex Unit (Sym2 ℕ) := fun | 0 => q₁ | 1 => q₂
  have hq : ∀ a : Fin 2, e a ≠ q₀ := fun a ↦ by fin_cases a <;> [exact h01.symm; exact h02.symm]
  let φ : (Fin 2 → I) → I × I := fun y ↦ (y 0, y 1)
  have hφ : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h1 := map_eval_prod_of_notMem hq hφ
  have h2 : (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u q₁, u q₂)) =
      (volume : Measure I).prod (volume : Measure I) := by
    rw [noiseMeasure_def]; exact Measure.infinitePi_map_eval_prod h12
  change (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u q₀, φ (fun a ↦ u (e a)))) = _ at h1
  dsimp only [φ, e] at h1; rw [h1, h2]

private lemma map_noise_5_pairs {q₀ q₁ q₂ q₃ q₄ : NoiseIndex Unit (Sym2 ℕ)}
    (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃) (h04 : q₀ ≠ q₄)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h14 : q₁ ≠ q₄)
    (h23 : q₂ ≠ q₃) (h24 : q₂ ≠ q₄) (h34 : q₃ ≠ q₄) :
    (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u q₀, ((u q₁, u q₂), (u q₃, u q₄)))) =
      (volume : Measure I).prod
        (((volume : Measure I).prod (volume : Measure I)).prod
          ((volume : Measure I).prod (volume : Measure I))) := by
  let e : Fin 4 → NoiseIndex Unit (Sym2 ℕ) := fun | 0 => q₁ | 1 => q₂ | 2 => q₃ | 3 => q₄
  have hq : ∀ a : Fin 4, e a ≠ q₀ := fun a ↦ by
    fin_cases a <;> [exact h01.symm; exact h02.symm; exact h03.symm; exact h04.symm]
  let φ : (Fin 4 → I) → (I × I) × (I × I) := fun y ↦ ((y 0, y 1), (y 2, y 3))
  have hφ : Measurable φ :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
  have h1 := map_eval_prod_of_notMem hq hφ
  have hdisj : Disjoint ({q₁, q₂} : Set (NoiseIndex Unit (Sym2 ℕ))) ({q₃, q₄} : Set _) := by
    rw [Set.disjoint_left]; intro x hx hx'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> contradiction
  have hind_pairs : (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ (u q₁, u q₂))
      ⟂ᵢ[noiseMeasure Unit (Sym2 ℕ)] (fun u ↦ (u q₃, u q₄)) := by
    have hrest : IndepFun (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ ({q₁, q₂} : Set _).domRestrict u)
        (fun u ↦ ({q₃, q₄} : Set _).domRestrict u) (noiseMeasure Unit (Sym2 ℕ)) := by
      rw [noiseMeasure_def]; exact indepFun_domRestrict_infinitePi _ hdisj
    have h1_m : Measurable fun x : ↥({q₁, q₂} : Set (NoiseIndex Unit (Sym2 ℕ))) → I ↦
        (x ⟨q₁, by simp⟩, x ⟨q₂, by simp⟩) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have h2_m : Measurable fun x : ↥({q₃, q₄} : Set (NoiseIndex Unit (Sym2 ℕ))) → I ↦
        (x ⟨q₃, by simp⟩, x ⟨q₄, by simp⟩) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact hrest.comp h1_m h2_m
  have hp (a b : NoiseIndex Unit (Sym2 ℕ)) (hab : a ≠ b) :
      (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u a, u b)) =
        (volume : Measure I).prod (volume : Measure I) := by
    rw [noiseMeasure_def]; exact Measure.infinitePi_map_eval_prod hab
  have hpairs : (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ ((u q₁, u q₂), (u q₃, u q₄))) =
      ((volume : Measure I).prod (volume : Measure I)).prod
        ((volume : Measure I).prod (volume : Measure I)) := by
    rw [hind_pairs.map_prod_eq_prod_map_map
      ((measurable_pi_apply q₁).prodMk (measurable_pi_apply q₂)).aemeasurable
      ((measurable_pi_apply q₃).prodMk (measurable_pi_apply q₄)).aemeasurable,
      hp q₁ q₂ h12, hp q₃ q₄ h34]
  change (noiseMeasure Unit (Sym2 ℕ)).map (fun u ↦ (u q₀, φ (fun a ↦ u (e a)))) = _ at h1
  dsimp only [φ, e] at h1; rw [h1, hpairs]

private lemma integral_five_noise_eq {q₀ q₁ q₂ q₃ q₄ : NoiseIndex Unit (Sym2 ℕ)}
    (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃) (h04 : q₀ ≠ q₄)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h14 : q₁ ≠ q₄)
    (h23 : q₂ ≠ q₃) (h24 : q₂ ≠ q₄) (h34 : q₃ ≠ q₄)
    {F₁ F₂ : I × I × I → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hint : Integrable (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦
      F₁ (u q₀, u q₁, u q₂) * F₂ (u q₀, u q₃, u q₄)) (noiseMeasure Unit (Sym2 ℕ))) :
    Integrable (fun a : I ↦
      (∫ bc : I × I, F₁ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) *
        (∫ bc : I × I, F₂ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume))) volume ∧
    ∫ u, F₁ (u q₀, u q₁, u q₂) * F₂ (u q₀, u q₃, u q₄) ∂(noiseMeasure Unit (Sym2 ℕ)) =
      ∫ a : I,
        (∫ bc : I × I, F₁ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) *
          (∫ bc : I × I, F₂ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) ∂volume := by
  let Φ : (NoiseIndex Unit (Sym2 ℕ) → I) → I × (I × I) × (I × I) :=
    fun u ↦ (u q₀, ((u q₁, u q₂), (u q₃, u q₄)))
  have hΦ : Measurable Φ := (measurable_pi_apply q₀).prodMk
    (((measurable_pi_apply q₁).prodMk (measurable_pi_apply q₂)).prodMk
      ((measurable_pi_apply q₃).prodMk (measurable_pi_apply q₄)))
  let G : I × (I × I) × (I × I) → ℝ :=
    fun p ↦ F₁ (p.1, p.2.1.1, p.2.1.2) * F₂ (p.1, p.2.2.1, p.2.2.2)
  have hG : Measurable G :=
    (hF₁.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hF₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmap := map_noise_5_pairs h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have hG_int : Integrable G ((volume : Measure I).prod
      (((volume : Measure I).prod volume).prod ((volume : Measure I).prod volume))) := by
    rw [← hmap, integrable_map_measure hG.aestronglyMeasurable hΦ.aemeasurable]; exact hint
  have hmul_eq (a : I) :
      (∫ y : (I × I) × (I × I), G (a, y) ∂
          (((volume : Measure I).prod volume).prod ((volume : Measure I).prod volume))) =
        (∫ bc : I × I, F₁ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) *
          (∫ bc : I × I, F₂ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) :=
    integral_prod_mul (fun bc : I × I ↦ F₁ (a, bc.1, bc.2))
      (fun bc : I × I ↦ F₂ (a, bc.1, bc.2))
  refine ⟨by simpa only [hmul_eq] using hG_int.integral_prod_left, ?_⟩
  change ∫ u, G (Φ u) ∂(noiseMeasure Unit (Sym2 ℕ)) = _
  rw [← integral_map hΦ.aemeasurable hG.aestronglyMeasurable, hmap, integral_prod G hG_int]
  simp_rw [hmul_eq]

private lemma exists_ergodic_coding_of_dissociated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) :
    ∃ g : I × I × I → ℝ, Measurable g ∧
      (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
        P.map (fun ω p ↦ X p ω) := by
  let ρ : Measure (ℕ × ℕ → ℝ) := P.map (fun ω p ↦ X p ω)
  have hm : Measurable (fun ω p ↦ X p ω) := Measurable.of_eval hX_meas
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hρ_exch : JointlyExchangeable ρ (fun p x ↦ x p) :=
    (jointlyExchangeable_map_iff fun p ↦ (hX_meas p).aemeasurable).mpr hexch
  have hρ_diss : JointlyDissociated ρ (fun p x ↦ x p) := by
    rw [jointlyDissociated_iff]; intro e e' hee'
    have hr1 : Measurable (fun (x : ℕ × ℕ → ℝ) (p : ℕ × ℕ) ↦ x (e p.1, e p.2)) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hr2 : Measurable (fun (x : ℕ × ℕ → ℝ) (p : ℕ × ℕ) ↦ x (e' p.1, e' p.2)) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [ProbabilityTheory.indepFun_map_iff_comp hm.aemeasurable hr1.aemeasurable hr2.aemeasurable]
    exact jointlyDissociated_iff.mp hd e e' hee'
  obtain ⟨f, hf_meas, hf_code⟩ := JointlyExchangeable.exists_map_jointArray_eq hρ_exch
  exact exists_map_jointArray_snd_eq_of_jointlyDissociated hρ_diss hf_meas hf_code

private lemma identDistrib_eval_of_map_eq {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace α] {X : ℕ × ℕ → Ω → ℝ}
    {g : I × I × I → ℝ} (hg : Measurable g) (hX : ∀ p, Measurable (X p))
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω))
    {F : (ℕ × ℕ → ℝ) → α} (hF : Measurable F) :
    IdentDistrib (fun u ↦ F (fun p ↦ jointArray (fun q ↦ g q.2) p u))
      (fun ω ↦ F (fun p ↦ X p ω)) (noiseMeasure Unit (Sym2 ℕ)) P := by
  have hmY : Measurable (fun u p ↦ jointArray (fun q ↦ g q.2) p u) :=
    measurable_jointArray _ (hg.comp measurable_snd)
  have hmX : Measurable (fun ω p ↦ X p ω) := Measurable.of_eval hX
  refine ⟨(hF.comp hmY).aemeasurable, (hF.comp hmX).aemeasurable, ?_⟩
  change (noiseMeasure Unit (Sym2 ℕ)).map (F ∘ fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
    P.map (F ∘ fun ω p ↦ X p ω)
  rw [← Measure.map_map hF hmY, ← Measure.map_map hF hmX, hcode]

private noncomputable def ahSymmKern (g : I × I × I → ℝ) (m01 : ℝ) (p : I × I × I) : ℝ :=
  g p + g (p.2.1, p.1, p.2.2) - 2 * m01

private noncomputable def ahHajekPsi (g : I × I × I → ℝ) (m01 : ℝ) (a : I) : ℝ :=
  ∫ bc : I × I, ahSymmKern g m01 (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)

private noncomputable def ahRemKern (g : I × I × I → ℝ) (m01 : ℝ) (p : I × I × I) : ℝ :=
  ahSymmKern g m01 p - ahHajekPsi g m01 p.1 - ahHajekPsi g m01 p.2.1

private lemma measurable_ahSymmKern {g : I × I × I → ℝ} (hg : Measurable g) (m01 : ℝ) :
    Measurable (ahSymmKern g m01) :=
  (hg.add (hg.comp (measurable_fst.comp measurable_snd |>.prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).sub_const _

private lemma measurable_ahHajekPsi {g : I × I × I → ℝ} (hg : Measurable g) (m01 : ℝ) :
    Measurable (ahHajekPsi g m01) :=
  ((measurable_ahSymmKern hg m01).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
    |>.stronglyMeasurable.integral_prod_right').measurable

private lemma measurable_ahRemKern {g : I × I × I → ℝ} (hg : Measurable g) (m01 : ℝ) :
    Measurable (ahRemKern g m01) :=
  ((measurable_ahSymmKern hg m01).sub
    ((measurable_ahHajekPsi hg m01).comp measurable_fst)).sub
    ((measurable_ahHajekPsi hg m01).comp (measurable_fst.comp measurable_snd))

private lemma ahRemKern_symm (g : I × I × I → ℝ) (m01 : ℝ) (a b c : I) :
    ahRemKern g m01 (a, b, c) = ahRemKern g m01 (b, a, c) := by
  simp only [ahRemKern, ahSymmKern]; ring

private lemma memLp_jointArray_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ × ℕ → Ω → ℝ} {g : I × I × I → ℝ} (hg : Measurable g) (hX : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) (p : ℕ × ℕ) :
    MemLp (fun u ↦ jointArray (fun q ↦ g q.2) p u) 2 (noiseMeasure Unit (Sym2 ℕ)) :=
  (identDistrib_eval_of_map_eq hg hX hcode (measurable_pi_apply p)).symm.memLp_snd (hX_Lp p)

private lemma ahSymmKern_eq_jointArray_sub (g : I × I × I → ℝ) (m01 : ℝ) (i j : ℕ)
    (u : NoiseIndex Unit (Sym2 ℕ) → I) :
    ahSymmKern g m01 (u (.vertex () i), u (.vertex () j), u (.cell s(i, j))) =
      jointArray (fun q ↦ g q.2) (i, j) u + jointArray (fun q ↦ g q.2) (j, i) u - 2 * m01 := by
  simp only [ahSymmKern, jointArray_apply, Sym2.eq_swap]

private lemma memLp_ahSymmKern_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ × ℕ → Ω → ℝ} {g : I × I × I → ℝ}
    (hg : Measurable g) (hX : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) (m01 : ℝ) :
    MemLp (ahSymmKern g m01) 2
      ((volume : Measure I).prod ((volume : Measure I).prod volume)) := by
  let Φ : (NoiseIndex Unit (Sym2 ℕ) → I) → I × I × I :=
    fun u ↦ (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1)))
  have hΦ : Measurable Φ := (measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  rw [← map_noise_3 (q₀ := .vertex () 0) (q₁ := .vertex () 1) (q₂ := .cell s(0, 1))
    (by simp) (by simp) (by simp),
    memLp_map_measure_iff (measurable_ahSymmKern hg m01).aestronglyMeasurable hΦ.aemeasurable]
  have heq : (ahSymmKern g m01 ∘ Φ) = fun u ↦
      jointArray (fun q ↦ g q.2) (0, 1) u + jointArray (fun q ↦ g q.2) (1, 0) u - 2 * m01 :=
    funext fun u ↦ ahSymmKern_eq_jointArray_sub g m01 0 1 u
  rw [heq]
  exact ((memLp_jointArray_of_map_eq hg hX hX_Lp hcode (0, 1)).add
    (memLp_jointArray_of_map_eq hg hX hX_Lp hcode (1, 0))).sub (memLp_const _)

private lemma integral_jointArray_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ × ℕ → Ω → ℝ} {g : I × I × I → ℝ} (hg : Measurable g) (hX : ∀ p, Measurable (X p))
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) (p : ℕ × ℕ) :
    ∫ u, jointArray (fun q ↦ g q.2) p u ∂(noiseMeasure Unit (Sym2 ℕ)) = ∫ ω, X p ω ∂P :=
  (identDistrib_eval_of_map_eq hg hX hcode (measurable_pi_apply p)).integral_eq

private lemma jointArrayAsympVar_eq_integral_sq_ahHajekPsi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) {g : I × I × I → ℝ}
    (hg : Measurable g) (hX : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) :
    Integrable (fun a : I ↦ ahHajekPsi g (∫ ω, X (0, 1) ω ∂P) a ^ 2) volume ∧
    jointArrayAsympVar P X = ∫ a : I, ahHajekPsi g (∫ ω, X (0, 1) ω ∂P) a ^ 2 ∂volume := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  let Y : ℕ × ℕ → (NoiseIndex Unit (Sym2 ℕ) → I) → ℝ := fun p u ↦ jointArray (fun q ↦ g q.2) p u
  have hY_Lp := memLp_jointArray_of_map_eq hg hX hX_Lp hcode
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX p).aemeasurable
  have hY_mean {i j : ℕ} (hij : i ≠ j) : ∫ u, Y (i, j) u ∂(noiseMeasure Unit (Sym2 ℕ)) = m01 :=
    (integral_jointArray_eq hg hX hcode (i, j)).trans
      (jointlyExchangeable_integral_offDiag hexch hAEM hij)
  have hpair_eq : cov[fun ω ↦ X (0, 1) ω + X (1, 0) ω, fun ω ↦ X (0, 2) ω + X (2, 0) ω; P] =
      cov[fun u ↦ Y (0, 1) u + Y (1, 0) u, fun u ↦ Y (0, 2) u + Y (2, 0) u;
        noiseMeasure Unit (Sym2 ℕ)] := by
    let F : (ℕ × ℕ → ℝ) → ℝ × ℝ := fun x ↦ (x (0, 1) + x (1, 0), x (0, 2) + x (2, 0))
    have hF : Measurable F := ((measurable_pi_apply (0, 1)).add (measurable_pi_apply (1, 0))).prodMk
      ((measurable_pi_apply (0, 2)).add (measurable_pi_apply (2, 0)))
    exact (covariance_eq_of_identDistrib_pair (identDistrib_eval_of_map_eq hg hX hcode hF)).symm
  have hcov_int : cov[fun u ↦ Y (0, 1) u + Y (1, 0) u, fun u ↦ Y (0, 2) u + Y (2, 0) u;
        noiseMeasure Unit (Sym2 ℕ)] =
      ∫ u, ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))) *
        ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 2), u (.cell s(0, 2)))
        ∂(noiseMeasure Unit (Sym2 ℕ)) := by
    rw [covariance]
    have hm (i j : ℕ) (hij : i ≠ j) :
        ∫ u, (Y (i, j) u + Y (j, i) u) ∂(noiseMeasure Unit (Sym2 ℕ)) = 2 * m01 := by
      rw [integral_add ((hY_Lp _).integrable one_le_two) ((hY_Lp _).integrable one_le_two),
        hY_mean hij, hY_mean hij.symm]; ring
    simp only [hm 0 1 zero_ne_one, hm 0 2 (by decide)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [Y]; rw [ahSymmKern_eq_jointArray_sub, ahSymmKern_eq_jointArray_sub]
  have hint_prod : Integrable (fun u ↦
      ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))) *
      ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 2), u (.cell s(0, 2))))
      (noiseMeasure Unit (Sym2 ℕ)) := by
    have hL (k : ℕ) : MemLp (fun u ↦
        ahSymmKern g m01 (u (.vertex () 0), u (.vertex () k), u (.cell s(0, k))))
        2 (noiseMeasure Unit (Sym2 ℕ)) := by
      simp_rw [ahSymmKern_eq_jointArray_sub]
      exact ((hY_Lp (0, k)).add (hY_Lp (k, 0))).sub (memLp_const _)
    exact (hL 1).integrable_mul (hL 2)
  have hfive_sq : Integrable (fun a : I ↦ ahHajekPsi g m01 a ^ 2) volume ∧
      ∫ u, ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))) *
        ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 2), u (.cell s(0, 2)))
        ∂(noiseMeasure Unit (Sym2 ℕ)) = ∫ a : I, ahHajekPsi g m01 a ^ 2 ∂volume := by
    simpa only [← sq, ahHajekPsi] using integral_five_noise_eq
      (q₀ := .vertex () 0) (q₁ := .vertex () 1) (q₂ := .cell s(0, 1))
      (q₃ := .vertex () 2) (q₄ := .cell s(0, 2))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (measurable_ahSymmKern hg m01)
      (measurable_ahSymmKern hg m01) hint_prod
  refine ⟨hfive_sq.1, ?_⟩
  rw [jointArrayAsympVar_eq_covariance_add (jointlyExchangeable_memLp_all hexch hAEM
    (hX_Lp (0, 0)) (hX_Lp (0, 1))), hpair_eq, hcov_int, hfive_sq.2]

private lemma memLp_ahHajekPsi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) :
    MemLp (ahHajekPsi g (∫ ω, X (0, 1) ω ∂P)) 2 (volume : Measure I) :=
  (memLp_two_iff_integrable_sq (measurable_ahHajekPsi hg _).aestronglyMeasurable).mpr
    (jointArrayAsympVar_eq_integral_sq_ahHajekPsi hexch hg hX hX_Lp hcode).1

private lemma integral_ahHajekPsi_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) :
    ∫ a : I, ahHajekPsi g (∫ ω, X (0, 1) ω ∂P) a ∂volume = 0 := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  have hint := (memLp_ahSymmKern_prod hg hX hX_Lp hcode m01).integrable one_le_two
  change ∫ a : I, ∫ bc : I × I, ahSymmKern g m01 (a, bc.1, bc.2)
    ∂((volume : Measure I).prod volume) ∂volume = 0
  rw [← integral_prod _ hint]
  let Φ : (NoiseIndex Unit (Sym2 ℕ) → I) → I × I × I :=
    fun u ↦ (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1)))
  have hΦ : Measurable Φ := (measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  rw [← map_noise_3 (q₀ := .vertex () 0) (q₁ := .vertex () 1) (q₂ := .cell s(0, 1))
      (by simp) (by simp) (by simp),
    integral_map hΦ.aemeasurable (measurable_ahSymmKern hg m01).aestronglyMeasurable]
  have heq : (ahSymmKern g m01 ∘ Φ) = fun u ↦
      jointArray (fun q ↦ g q.2) (0, 1) u + jointArray (fun q ↦ g q.2) (1, 0) u - 2 * m01 :=
    funext fun u ↦ ahSymmKern_eq_jointArray_sub g m01 0 1 u
  change ∫ u, (ahSymmKern g m01 ∘ Φ) u ∂(noiseMeasure Unit (Sym2 ℕ)) = 0
  rw [heq]
  have hY01 := (memLp_jointArray_of_map_eq hg hX hX_Lp hcode (0, 1)).integrable one_le_two
  have hY10 := (memLp_jointArray_of_map_eq hg hX hX_Lp hcode (1, 0)).integrable one_le_two
  rw [integral_sub (f := fun u ↦ jointArray (fun q ↦ g q.2) (0, 1) u +
      jointArray (fun q ↦ g q.2) (1, 0) u) (hY01.add hY10) (integrable_const _),
    integral_add hY01 hY10, integral_jointArray_eq hg hX hcode (0, 1),
    integral_jointArray_eq hg hX hcode (1, 0),
    jointlyExchangeable_integral_offDiag hexch (fun p ↦ (hX p).aemeasurable)
      (by decide : (1 : ℕ) ≠ 0),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (m01 + m01) - 2 * m01 = 0; ring

private lemma integral_prod_ahRemKern_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) :
    ∀ᵐ a : I ∂volume,
      ∫ bc : I × I, ahRemKern g (∫ ω, X (0, 1) ω ∂P) (a, bc.1, bc.2)
        ∂((volume : Measure I).prod volume) = 0 := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  have hK_int := (memLp_ahSymmKern_prod hg hX hX_Lp hcode m01).integrable one_le_two
  have hpsi_int := (memLp_ahHajekPsi hexch hg hX hX_Lp hcode).integrable one_le_two
  have hfst_map : ((volume : Measure I).prod (volume : Measure I)).map Prod.fst = volume := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hpsi_prod_int : Integrable (fun bc : I × I ↦ ahHajekPsi g m01 bc.1)
      ((volume : Measure I).prod volume) := by
    change Integrable (ahHajekPsi g m01 ∘ Prod.fst) ((volume : Measure I).prod volume)
    rwa [← integrable_map_measure (measurable_ahHajekPsi hg m01).aestronglyMeasurable
      measurable_fst.aemeasurable, hfst_map]
  have hpsi_prod_zero : ∫ bc : I × I, ahHajekPsi g m01 bc.1
      ∂((volume : Measure I).prod volume) = 0 := by
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_ahHajekPsi hg m01).aestronglyMeasurable, hfst_map]
    exact integral_ahHajekPsi_eq_zero hexch hg hX hX_Lp hcode
  filter_upwards [hK_int.prod_right_ae] with a ha
  have ha' : Integrable (fun bc : I × I ↦ ahSymmKern g m01 (a, bc.1, bc.2))
      ((volume : Measure I).prod volume) := ha
  change ∫ bc : I × I,
      (ahSymmKern g m01 (a, bc.1, bc.2) - ahHajekPsi g m01 a) - ahHajekPsi g m01 bc.1
      ∂((volume : Measure I).prod volume) = 0
  rw [integral_sub (f := fun bc : I × I ↦ ahSymmKern g m01 (a, bc.1, bc.2) - ahHajekPsi g m01 a)
      (ha'.sub (integrable_const _)) hpsi_prod_int,
    integral_sub ha' (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    hpsi_prod_zero]
  change (ahHajekPsi g m01 a - ahHajekPsi g m01 a) - 0 = 0; ring

/-- The asymptotic variance `jointArrayAsympVar P X` of a square-integrable jointly exchangeable,
jointly dissociated array is non-negative. -/
theorem jointArrayAsympVar_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    (hd : JointlyDissociated P X) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P) :
    0 ≤ jointArrayAsympVar P X := by
  obtain ⟨g, hg, hcode⟩ := exists_ergodic_coding_of_dissociated hexch hd hX_meas
  rw [(jointArrayAsympVar_eq_integral_sq_ahHajekPsi hexch hg hX_meas hX_Lp hcode).2]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- When `jointArrayAsympVar P X = 0`, the diagonal entry `X (0, 0)` is uncorrelated with the
symmetrized off-diagonal pair `X (0, 1) + X (1, 0)`. -/
theorem covariance_diag_offDiag_add_eq_zero_of_jointArrayAsympVar_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : jointArrayAsympVar P X = 0) :
    cov[X (0, 0), fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] = 0 := by
  obtain ⟨g, hg, hcode⟩ := exists_ergodic_coding_of_dissociated hexch hd hX_meas
  let m00 : ℝ := ∫ ω, X (0, 0) ω ∂P
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  have hsq := jointArrayAsympVar_eq_integral_sq_ahHajekPsi hexch hg hX_meas hX_Lp hcode
  have hae_psi : ahHajekPsi g m01 =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hsq.1).mp (hsq.2.symm.trans hτ)
    filter_upwards [hae_sq] with a ha; exact sq_eq_zero_iff.mp ha
  let Y : ℕ × ℕ → (NoiseIndex Unit (Sym2 ℕ) → I) → ℝ := fun p u ↦ jointArray (fun q ↦ g q.2) p u
  have hY_Lp := memLp_jointArray_of_map_eq hg hX_meas hX_Lp hcode
  have hcov_eq : cov[X (0, 0), fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] =
      cov[Y (0, 0), fun u ↦ Y (0, 1) u + Y (1, 0) u; noiseMeasure Unit (Sym2 ℕ)] := by
    let F : (ℕ × ℕ → ℝ) → ℝ × ℝ := fun x ↦ (x (0, 0), x (0, 1) + x (1, 0))
    have hF : Measurable F := (measurable_pi_apply (0, 0)).prodMk
      ((measurable_pi_apply (0, 1)).add (measurable_pi_apply (1, 0)))
    exact (covariance_eq_of_identDistrib_pair
      (identDistrib_eval_of_map_eq hg hX_meas hcode hF)).symm
  let F₁ : I × I × I → ℝ := fun p ↦ g (p.1, p.1, p.2.1) - m00
  have hF1_meas : Measurable F₁ :=
    (hg.comp (measurable_fst.prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).sub_const _
  have hmA : ∫ u, Y (0, 0) u ∂(noiseMeasure Unit (Sym2 ℕ)) = m00 :=
    integral_jointArray_eq hg hX_meas hcode (0, 0)
  have hmB : ∫ u, (Y (0, 1) u + Y (1, 0) u) ∂(noiseMeasure Unit (Sym2 ℕ)) = 2 * m01 := by
    rw [integral_add ((hY_Lp (0, 1)).integrable one_le_two) ((hY_Lp (1, 0)).integrable one_le_two),
      integral_jointArray_eq hg hX_meas hcode (0, 1),
      integral_jointArray_eq hg hX_meas hcode (1, 0),
      jointlyExchangeable_integral_offDiag hexch (fun p ↦ (hX_meas p).aemeasurable)
        (by decide : (1 : ℕ) ≠ 0)]
    ring
  have hint_prod : Integrable (fun u ↦ F₁ (u (.vertex () 0), u (.cell s(0, 0)), u .global) *
      ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))))
      (noiseMeasure Unit (Sym2 ℕ)) := by
    have h2 : MemLp (fun u ↦
        ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))))
        2 (noiseMeasure Unit (Sym2 ℕ)) := by
      simp_rw [ahSymmKern_eq_jointArray_sub]; exact ((hY_Lp (0, 1)).add (hY_Lp (1, 0))).sub
        (memLp_const _)
    have heq : (fun u ↦ F₁ (u (.vertex () 0), u (.cell s(0, 0)), u .global) *
        ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1)))) =
        (fun u ↦ Y (0, 0) u - m00) *
        (fun u ↦ ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1)))) := by
      ext u; simp [F₁, Y, jointArray_apply]
    rw [heq]; exact ((hY_Lp (0, 0)).sub (memLp_const _)).integrable_mul h2
  have hfive := (integral_five_noise_eq (q₀ := .vertex () 0) (q₁ := .cell s(0, 0)) (q₂ := .global)
    (q₃ := .vertex () 1) (q₄ := .cell s(0, 1))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) hF1_meas (measurable_ahSymmKern hg m01) hint_prod).2
  rw [hcov_eq, covariance]
  simp only [hmA, hmB]
  have hprod_eq : (fun u ↦ (Y (0, 0) u - m00) * (Y (0, 1) u + Y (1, 0) u - 2 * m01)) =
      fun u ↦ F₁ (u (.vertex () 0), u (.cell s(0, 0)), u .global) *
        ahSymmKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))) := by
    ext u; dsimp only [F₁, Y]; rw [jointArray_apply, ahSymmKern_eq_jointArray_sub g m01 0 1 u]
  rw [hprod_eq, hfive]
  have hae_zero : (fun a : I ↦
      (∫ bc : I × I, F₁ (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) *
      ∫ bc : I × I, ahSymmKern g m01 (a, bc.1, bc.2) ∂((volume : Measure I).prod volume)) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_psi] with a ha; change _ * ahHajekPsi g m01 a = 0; rw [ha, mul_zero]
  rw [integral_congr_ae hae_zero, integral_zero]

/-- In the degenerate regime `jointArrayAsympVar P X = 0`, the variance of the $n \times n$ partial
sum grows only quadratically (`O(n²)`) with exact formula
`n * Var[X (0, 0)] + n * (n - 1) / 2 * Var[X (0, 1) + X (1, 0)]`. -/
theorem variance_sum_sq_of_jointArrayAsympVar_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : jointArrayAsympVar P X = 0) (n : ℕ) :
    Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P] =
      (n : ℝ) * Var[X (0, 0); P] +
        (n : ℝ) * ((n : ℝ) - 1) / 2 * Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] := by
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  have hcov_add : 2 * cov[X (0, 0), X (0, 1); P] + 2 * cov[X (0, 0), X (1, 0); P] = 0 := by
    have hadd : cov[X (0, 0), fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] =
        cov[X (0, 0), X (0, 1); P] + cov[X (0, 0), X (1, 0); P] := by
      change cov[X (0, 0), X (0, 1) + X (1, 0); P] = _
      exact covariance_add_right (hX_Lp _) (hX_Lp _) (hX_Lp _)
    have h0 := covariance_diag_offDiag_add_eq_zero_of_jointArrayAsympVar_eq_zero
      hexch hd hX_meas hX_Lp hτ
    linarith
  have hpair_var : Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] =
      2 * Var[X (0, 1); P] + 2 * cov[X (0, 1), X (1, 0); P] := by
    change Var[X (0, 1) + X (1, 0); P] = _
    rw [variance_add (hX_Lp (0, 1)) (hX_Lp (1, 0)),
      jointlyExchangeable_variance_offDiag hexch hAEM (by decide : (1 : ℕ) ≠ 0)]
    ring
  rw [jointlyExchangeable_variance_sum_sq_eq hexch hd hX_meas hX_Lp n, hτ, hcov_add, hpair_var]
  ring

/-- Ergodic Aldous–Hoover symmetric-kernel coding for a square-integrable jointly exchangeable,
jointly dissociated array, with $L^2$ membership of the symmetrized pair kernel and zero Hájek
projection almost everywhere when `jointArrayAsympVar P X = 0`. -/
theorem exists_ergodic_symm_kernel_dissociated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    (hd : JointlyDissociated P X) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P) :
    ∃ g : I × I × I → ℝ, Measurable g ∧
      (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
        P.map (fun ω p ↦ X p ω) ∧
      MemLp (fun p : I × I × I ↦ g p + g (p.2.1, p.1, p.2.2) - 2 * ∫ ω, X (0, 1) ω ∂P) 2
        ((volume : Measure I).prod ((volume : Measure I).prod volume)) ∧
      (jointArrayAsympVar P X = 0 → ∀ᵐ a : I ∂volume,
        ∫ bc : I × I, (g (a, bc.1, bc.2) + g (bc.1, a, bc.2) - 2 * ∫ ω, X (0, 1) ω ∂P)
          ∂((volume : Measure I).prod volume) = 0) := by
  obtain ⟨g, hg, hcode⟩ := exists_ergodic_coding_of_dissociated hexch hd hX_meas
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  refine ⟨g, hg, hcode, memLp_ahSymmKern_prod hg hX_meas hX_Lp hcode m01, fun hτ ↦ ?_⟩
  have hsq := jointArrayAsympVar_eq_integral_sq_ahHajekPsi hexch hg hX_meas hX_Lp hcode
  have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hsq.1).mp (hsq.2.symm.trans hτ)
  filter_upwards [hae_sq] with a ha
  exact sq_eq_zero_iff.mp ha

private lemma sum_offDiagPairs_add_symm (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ offDiagPairs n, (f p.1 + f p.2) = ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [offDiagPairs]
  | succ n ih =>
    have hinj : Function.Injective (fun i : ℕ ↦ (i, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [offDiagPairs_succ, Finset.sum_union (disjoint_offDiagPairs_image n),
      Finset.sum_image (fun a _ b _ h ↦ hinj h), ih, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_succ]
    push_cast; ring

private lemma ahRem_noise_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) (i j : ℕ) :
    MemLp (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦
      ahRemKern g (∫ ω, X (0, 1) ω ∂P) (u (.vertex () i), u (.vertex () j), u (.cell s(i, j))))
      2 (noiseMeasure Unit (Sym2 ℕ)) := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  have hY_Lp := memLp_jointArray_of_map_eq hg hX_meas hX_Lp hcode
  have hpsi_Lp := memLp_ahHajekPsi hexch hg hX_meas hX_Lp hcode
  have hS : MemLp (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦
      ahSymmKern g m01 (u (.vertex () i), u (.vertex () j), u (.cell s(i, j))))
      2 (noiseMeasure Unit (Sym2 ℕ)) := by
    simp_rw [ahSymmKern_eq_jointArray_sub]
    exact ((hY_Lp (i, j)).add (hY_Lp (j, i))).sub (memLp_const _)
  have hv (k : ℕ) : MemLp (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦
      ahHajekPsi g m01 (u (.vertex () k))) 2 (noiseMeasure Unit (Sym2 ℕ)) := by
    have hm : AEMeasurable (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u (.vertex () k))
        (noiseMeasure Unit (Sym2 ℕ)) := (measurable_pi_apply _).aemeasurable
    change MemLp (ahHajekPsi g m01 ∘ fun u ↦ u (.vertex () k)) 2 (noiseMeasure Unit (Sym2 ℕ))
    rw [← memLp_map_measure_iff (measurable_ahHajekPsi hg m01).aestronglyMeasurable hm,
      map_eval_noiseMeasure]
    exact hpsi_Lp
  have h_eq : (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦
      ahRemKern g m01 (u (.vertex () i), u (.vertex () j), u (.cell s(i, j)))) =
      fun u ↦ ahSymmKern g m01 (u (.vertex () i), u (.vertex () j), u (.cell s(i, j))) -
        ahHajekPsi g m01 (u (.vertex () i)) - ahHajekPsi g m01 (u (.vertex () j)) := rfl
  rw [h_eq]; exact (hS.sub (hv i)).sub (hv j)

private lemma ahRem_noise_integral_sq_eq {g : I × I × I → ℝ} (hg : Measurable g) (m01 : ℝ)
    {i j : ℕ} (hij : i ≠ j) :
    ∫ u, ahRemKern g m01 (u (.vertex () i), u (.vertex () j), u (.cell s(i, j))) ^ 2
        ∂(noiseMeasure Unit (Sym2 ℕ)) =
      ∫ u, ahRemKern g m01 (u (.vertex () 0), u (.vertex () 1), u (.cell s(0, 1))) ^ 2
        ∂(noiseMeasure Unit (Sym2 ℕ)) := by
  let Φ (a b : ℕ) : (NoiseIndex Unit (Sym2 ℕ) → I) → I × I × I :=
    fun u ↦ (u (.vertex () a), u (.vertex () b), u (.cell s(a, b)))
  have hΦ (a b : ℕ) : Measurable (Φ a b) :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hm_sq : Measurable (fun p : I × I × I ↦ ahRemKern g m01 p ^ 2) :=
    (measurable_ahRemKern hg m01).pow_const 2
  have hmap (a b : ℕ) (hab : a ≠ b) :
      (noiseMeasure Unit (Sym2 ℕ)).map (Φ a b) =
        (volume : Measure I).prod ((volume : Measure I).prod volume) :=
    map_noise_3 (by simp [hab]) (by simp) (by simp)
  change ∫ u, (fun p ↦ ahRemKern g m01 p ^ 2) (Φ i j u) ∂(noiseMeasure Unit (Sym2 ℕ)) =
    ∫ u, (fun p ↦ ahRemKern g m01 p ^ 2) (Φ 0 1 u) ∂(noiseMeasure Unit (Sym2 ℕ))
  rw [← integral_map (hΦ i j).aemeasurable hm_sq.aestronglyMeasurable,
    ← integral_map (hΦ 0 1).aemeasurable hm_sq.aestronglyMeasurable,
    hmap i j hij, hmap 0 1 zero_ne_one]

private lemma ahRem_noise_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) {i j : ℕ} (hij : i ≠ j) :
    ∫ u, ahRemKern g (∫ ω, X (0, 1) ω ∂P) (u (.vertex () i), u (.vertex () j), u (.cell s(i, j)))
      ∂(noiseMeasure Unit (Sym2 ℕ)) = 0 := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  let Φ : (NoiseIndex Unit (Sym2 ℕ) → I) → I × I × I :=
    fun u ↦ (u (.vertex () i), u (.vertex () j), u (.cell s(i, j)))
  have hΦ : Measurable Φ :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hm := measurable_ahRemKern hg m01
  change ∫ u, ahRemKern g m01 (Φ u) ∂(noiseMeasure Unit (Sym2 ℕ)) = 0
  rw [← integral_map hΦ.aemeasurable hm.aestronglyMeasurable,
    map_noise_3 (q₀ := .vertex () i) (q₁ := .vertex () j) (q₂ := .cell s(i, j))
      (by simp [hij]) (by simp) (by simp)]
  have hint : Integrable (ahRemKern g m01)
      ((volume : Measure I).prod ((volume : Measure I).prod volume)) := by
    rw [← map_noise_3 (q₀ := .vertex () i) (q₁ := .vertex () j) (q₂ := .cell s(i, j))
      (by simp [hij]) (by simp) (by simp),
      integrable_map_measure hm.aestronglyMeasurable hΦ.aemeasurable]
    exact (ahRem_noise_memLp hexch hg hX_meas hX_Lp hcode i j).integrable one_le_two
  rw [integral_prod _ hint]
  exact integral_eq_zero_of_ae (integral_prod_ahRemKern_ae_eq_zero hexch hg hX_meas hX_Lp hcode)

private lemma ahRem_noise_integral_mul_shared_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) {v₀ v₁ v₂ : ℕ} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂)
    (h12 : v₁ ≠ v₂) :
    ∫ u, ahRemKern g (∫ ω, X (0, 1) ω ∂P)
        (u (.vertex () v₀), u (.vertex () v₁), u (.cell s(v₀, v₁))) *
      ahRemKern g (∫ ω, X (0, 1) ω ∂P)
        (u (.vertex () v₀), u (.vertex () v₂), u (.cell s(v₀, v₂)))
      ∂(noiseMeasure Unit (Sym2 ℕ)) = 0 := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  have hcell0 : s(v₀, v₁) ≠ s(v₀, v₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h12 h
    · exact h02 h
  have hLp1 := ahRem_noise_memLp hexch hg hX_meas hX_Lp hcode v₀ v₁
  have hLp2 := ahRem_noise_memLp hexch hg hX_meas hX_Lp hcode v₀ v₂
  have hfive := (integral_five_noise_eq
    (q₀ := .vertex () v₀) (q₁ := .vertex () v₁) (q₂ := .cell s(v₀, v₁))
    (q₃ := .vertex () v₂) (q₄ := .cell s(v₀, v₂))
    (by simp [h01]) (by simp) (by simp [h02]) (by simp) (by simp)
    (by simp [h12]) (by simp) (by simp) (by simp [hcell0]) (by simp)
    (measurable_ahRemKern hg m01) (measurable_ahRemKern hg m01)
    (hLp1.integrable_mul hLp2)).2
  rw [hfive]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [integral_prod_ahRemKern_ae_eq_zero hexch hg hX_meas hX_Lp hcode] with x hx
  change (∫ bc : I × I, ahRemKern g m01 (x, bc.1, bc.2) ∂((volume : Measure I).prod volume)) *
    _ = 0
  rw [hx, zero_mul]

private lemma ahRem_noise_integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    {g : I × I × I → ℝ} (hg : Measurable g) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hne : (a, b) ≠ (c, d)) :
    ∫ u, ahRemKern g (∫ ω, X (0, 1) ω ∂P)
        (u (.vertex () a), u (.vertex () b), u (.cell s(a, b))) *
      ahRemKern g (∫ ω, X (0, 1) ω ∂P)
        (u (.vertex () c), u (.vertex () d), u (.cell s(c, d)))
      ∂(noiseMeasure Unit (Sym2 ℕ)) = 0 := by
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  let μ := noiseMeasure Unit (Sym2 ℕ)
  let R (p : ℕ × ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) : ℝ :=
    ahRemKern g m01 (u (.vertex () p.1), u (.vertex () p.2), u (.cell s(p.1, p.2)))
  have hR_meas (p : ℕ × ℕ) : Measurable (R p) :=
    (measurable_ahRemKern hg m01).comp ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
  · have hswap (x y : ℕ) : R (x, y) = R (y, x) := funext fun u ↦ by
      dsimp only [R]; rw [ahRemKern_symm, Sym2.eq_swap]
    change ∫ u, R (a, b) u * R (c, d) u ∂μ = 0
    rcases hshare with rfl | rfl | rfl | rfl
    · exact ahRem_noise_integral_mul_shared_zero hexch hg hX_meas hX_Lp hcode
        hab.ne hcd.ne fun h ↦ hne (Prod.ext rfl h)
    · rw [hswap c a]
      exact ahRem_noise_integral_mul_shared_zero hexch hg hX_meas hX_Lp hcode
        hab.ne hcd.ne' (by omega)
    · rw [hswap a b]
      exact ahRem_noise_integral_mul_shared_zero hexch hg hX_meas hX_Lp hcode
        hab.ne' hcd.ne (by omega)
    · rw [hswap a b, hswap c b]
      exact ahRem_noise_integral_mul_shared_zero hexch hg hX_meas hX_Lp hcode
        hab.ne' hcd.ne' fun h ↦ hne (Prod.ext h rfl)
  · push Not at hshare; rcases hshare with ⟨hac, had, hbc, hbd⟩
    let S₁ : Set (NoiseIndex Unit (Sym2 ℕ)) := {.vertex () a, .vertex () b, .cell s(a, b)}
    let S₂ : Set (NoiseIndex Unit (Sym2 ℕ)) := {.vertex () c, .vertex () d, .cell s(c, d)}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]; intro q hq1 hq2
      simp only [S₁, S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
      rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with h | h | h <;>
        simp_all [NoiseIndex.vertex.injEq, NoiseIndex.cell.injEq]
    have hind_rest : IndepFun (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ S₁.domRestrict u)
        (fun u ↦ S₂.domRestrict u) μ := by
      dsimp only [μ]; rw [noiseMeasure_def]; exact indepFun_domRestrict_infinitePi _ hdisj
    let φ₁ : (↥S₁ → I) → ℝ := fun x ↦ ahRemKern g m01
      (x ⟨.vertex () a, by simp [S₁]⟩, x ⟨.vertex () b, by simp [S₁]⟩,
        x ⟨.cell s(a, b), by simp [S₁]⟩)
    let φ₂ : (↥S₂ → I) → ℝ := fun x ↦ ahRemKern g m01
      (x ⟨.vertex () c, by simp [S₂]⟩, x ⟨.vertex () d, by simp [S₂]⟩,
        x ⟨.cell s(c, d), by simp [S₂]⟩)
    have hφ₁ : Measurable φ₁ := (measurable_ahRemKern hg m01).comp ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    have hφ₂ : Measurable φ₂ := (measurable_ahRemKern hg m01).comp ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    have hind : R (a, b) ⟂ᵢ[μ] R (c, d) := hind_rest.comp hφ₁ hφ₂
    rw [integral_mul_eq_mul_integral_of_indepFun hind (hR_meas (a, b)) (hR_meas (c, d)),
      ahRem_noise_integral_eq_zero hexch hg hX_meas hX_Lp hcode hab.ne, zero_mul]

/-- Ergodic Aldous–Hoover Hájek $L^2$ approximation theorem: every square-integrable jointly
exchangeable, jointly dissociated array admits an ergodic symmetric coding `g` and a mean-zero,
$L^2$-integrable vertex score `ψ : I → ℝ` with `∫ ψ^2 = jointArrayAsympVar P X` such that the
centered symmetrized off-diagonal sum differs from `((n : ℝ) - 1) * ∑ i < n, ψ (u (.vertex () i))`
by at most `C * n^2` in $L^2$ under `noiseMeasure Unit (Sym2 ℕ)`. -/
theorem exists_hajek_l2_approx_dissociated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    (hd : JointlyDissociated P X) (hX_meas : ∀ p, Measurable (X p))
    (hX_Lp : ∀ p, MemLp (X p) 2 P) :
    ∃ (g : I × I × I → ℝ) (ψ : I → ℝ), Measurable g ∧ Measurable ψ ∧
      (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
        P.map (fun ω p ↦ X p ω) ∧
      MemLp ψ 2 (volume : Measure I) ∧
      (∫ a : I, ψ a ∂volume = 0) ∧
      (∫ a : I, ψ a ^ 2 ∂volume = jointArrayAsympVar P X) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        ∫ u, ((∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 < p.2),
            (jointArray (fun q ↦ g q.2) p u + jointArray (fun q ↦ g q.2) p.swap u -
              2 * ∫ ω, X (0, 1) ω ∂P)) -
          ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))) ^ 2
          ∂(noiseMeasure Unit (Sym2 ℕ)) ≤ C * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨g, hg, hcode⟩ := exists_ergodic_coding_of_dissociated hexch hd hX_meas
  let m01 : ℝ := ∫ ω, X (0, 1) ω ∂P
  let ψ : I → ℝ := ahHajekPsi g m01
  let μ := noiseMeasure Unit (Sym2 ℕ)
  let R (p : ℕ × ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) : ℝ :=
    ahRemKern g m01 (u (.vertex () p.1), u (.vertex () p.2), u (.cell s(p.1, p.2)))
  let C : ℝ := ∫ u, R (0, 1) u ^ 2 ∂μ
  refine ⟨g, ψ, hg, measurable_ahHajekPsi hg m01, hcode,
    memLp_ahHajekPsi hexch hg hX_meas hX_Lp hcode,
    integral_ahHajekPsi_eq_zero hexch hg hX_meas hX_Lp hcode,
    (jointArrayAsympVar_eq_integral_sq_ahHajekPsi hexch hg hX_meas hX_Lp hcode).2.symm,
    C, integral_nonneg fun _ ↦ sq_nonneg _, fun n ↦ ?_⟩
  have hR_Lp (p : ℕ × ℕ) : MemLp (R p) 2 μ :=
    ahRem_noise_memLp hexch hg hX_meas hX_Lp hcode p.1 p.2
  have hdiff_eq (u : NoiseIndex Unit (Sym2 ℕ) → I) :
      (∑ p ∈ offDiagPairs n, (jointArray (fun q ↦ g q.2) p u +
          jointArray (fun q ↦ g q.2) p.swap u - 2 * m01)) -
        ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i)) =
        ∑ p ∈ offDiagPairs n, R p u := by
    rw [← sum_offDiagPairs_add_symm n (fun i ↦ ψ (u (.vertex () i))), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    dsimp only [R, ahRemKern]
    have hS : ahSymmKern g m01 (u (.vertex () i), u (.vertex () j), u (.cell s(i, j))) =
        jointArray (fun q ↦ g q.2) (i, j) u + jointArray (fun q ↦ g q.2) (j, i) u - 2 * m01 :=
      ahSymmKern_eq_jointArray_sub g m01 i j u
    rw [Prod.swap_prod_mk, hS]; ring
  change ∫ u, ((∑ p ∈ offDiagPairs n, (jointArray (fun q ↦ g q.2) p u +
      jointArray (fun q ↦ g q.2) p.swap u - 2 * m01)) -
    ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))) ^ 2 ∂μ ≤ C * (n : ℝ) ^ 2
  simp_rw [hdiff_eq]
  have hint_prod (p q : ℕ × ℕ) : Integrable (fun u ↦ R p u * R q u) μ :=
    (hR_Lp p).integrable_mul (hR_Lp q)
  have hsq_expand : (fun u ↦ (∑ p ∈ offDiagPairs n, R p u) ^ 2) =
      fun u ↦ ∑ p ∈ offDiagPairs n, ∑ q ∈ offDiagPairs n, R p u * R q u := by
    ext u; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hsq_expand, integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ hint_prod p q]
  have hrow (p : ℕ × ℕ) (hp : p ∈ offDiagPairs n) :
      ∑ q ∈ offDiagPairs n, ∫ u, R p u * R q u ∂μ = C := by
    rw [Finset.sum_eq_single p]
    · simp_rw [← sq]; exact ahRem_noise_integral_sq_eq hg m01 (mem_offDiagPairs.mp hp).2.2.ne
    · intro q hq hqp
      exact ahRem_noise_integral_mul_eq_zero hexch hg hX_meas hX_Lp hcode
        (mem_offDiagPairs.mp hp).2.2 (mem_offDiagPairs.mp hq).2.2 hqp.symm
    · exact fun hp_not ↦ absurd hp hp_not
  calc ∑ p ∈ offDiagPairs n, ∫ u, ∑ q ∈ offDiagPairs n, R p u * R q u ∂μ
      = ∑ p ∈ offDiagPairs n, ∑ q ∈ offDiagPairs n, ∫ u, R p u * R q u ∂μ :=
        Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hint_prod p q
    _ = ∑ _p ∈ offDiagPairs n, C := Finset.sum_congr rfl hrow
    _ = ((offDiagPairs n).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * ((offDiagPairs n).card : ℝ) := mul_comm _ _
    _ ≤ C * (n : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
        have hcard_le : (offDiagPairs n).card ≤ n ^ 2 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
            (by rw [Finset.card_product, Finset.card_range, sq])
        exact_mod_cast hcard_le

end AldousHooverHajek

end ProbabilityTheory
