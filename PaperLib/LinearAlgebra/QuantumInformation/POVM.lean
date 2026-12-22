module

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

/-!
# Positive Operator-Valued Measures and Operator-Order Inequalities

This module develops finite-dimensional positive operator-valued measures (POVMs), sharp
observables (projection-valued measures on finite outcome types), the maximally mixed density
operator, and the fundamental Loewner-order and operator-norm inequalities for positive operators:
1. Loewner-order and trace inequalities (`LinearMap.IsPositive.sq_le_self`,
   `LinearMap.IsPositive.eq_zero_iff_trace_eq_zero`,
   `LinearMap.IsPositive.sq_eq_self_iff_trace_eq`,
   `LinearMap.IsPositive.le_opNorm_smul_one`,
   `LinearMap.IsPositive.sq_le_opNorm_smul_self`,
   `LinearMap.IsPositive.re_trace_mul_le_opNorm_mul_re_trace`,
   `LinearMap.IsPositive.opNorm_le_of_le`, `LinearMap.IsPositive.opNorm_le_one_of_le_one`).
2. Spectral extremal characterizations (`LinearMap.IsPositive.opNorm_eq_eigenvalue_zero`,
   `LinearMap.IsPositive.exists_unit_eigenvector_opNorm`, `LinearMap.IsSymmetric.minEigenvalue`,
   `LinearMap.IsPositive.opNorm_one_sub_eq_one_sub_minEigenvalue`,
   `LinearMap.IsPositive.opNorm_smul_add_smul_one_eq`,
   `LinearMap.IsPositive.opNorm_one_sub_smul_add_smul_eq`).
3. Finite-dimensional POVMs (`QuantumInformation.IsOperatorPOVM`), sharp PVMs
   (`QuantumInformation.IsSharpPOVM`), equivalence with
   `QuantumInformation.IsProjectiveMeasurement`, unitary conjugation
   (`QuantumInformation.IsOperatorPOVM.unitaryConj`), the maximally mixed state
   (`QuantumInformation.maximallyMixedState`), the uniform white-noise POVM
   (`QuantumInformation.uniformPOVM`), and concrete non-vacuity and unsharpness witnesses.

## Main declarations

- `LinearMap.IsPositive.sq_le_self`, `LinearMap.IsPositive.eq_zero_iff_trace_eq_zero`,
  `LinearMap.IsPositive.le_opNorm_smul_one`,
  `LinearMap.IsPositive.re_trace_mul_le_opNorm_mul_re_trace`: Loewner-order, square, and
  operator-norm trace bounds for positive endomorphisms.
- `LinearMap.IsPositive.exists_unit_eigenvector_opNorm`, `LinearMap.IsSymmetric.minEigenvalue`,
  `LinearMap.IsPositive.opNorm_one_sub_eq_one_sub_minEigenvalue`,
  `LinearMap.IsPositive.opNorm_smul_add_smul_one_eq`: eigenvector attainment and affine-shift
  operator-norm formulas on nontrivial finite-dimensional inner product spaces.
- `QuantumInformation.IsOperatorPOVM`, `QuantumInformation.IsSharpPOVM`,
  `QuantumInformation.isSharpPOVM_iff_isProjectiveMeasurement`,
  `QuantumInformation.maximallyMixedState`, `QuantumInformation.uniformPOVM`: finite-dimensional
  POVMs, sharp PVMs, maximally mixed density states, and uniform observables.

## References

* Arindam Mitra, *Quantifying unsharpness of observables in an outcome-independent way*,
  arXiv:2201.02578 (2022) (source licensed under CC BY 4.0).
-/

public section

section OperatorOrderAndNorm

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]

namespace IsPositive

/-- The square $T^2$ of a positive endomorphism $T$ is positive. -/
theorem sq_isPositive {T : H →ₗ[𝕜] H} (hT : T.IsPositive) : (T * T).IsPositive := by
  have hcomp : T * T = T ∘ₗ (1 : H →ₗ[𝕜] H) ∘ₗ T.adjoint := by
    rw [hT.adjoint_eq]
    ext x
    simp
  rw [hcomp]
  exact isPositive_one.conj_adjoint T

private lemma apply_sqrt_comm {T : H →ₗ[𝕜] H} (hT : T.IsPositive) (x : H) :
    hT.sqrt (T x) = T (hT.sqrt x) := by
  have h1 : hT.sqrt (hT.sqrt (hT.sqrt x)) = T (hT.sqrt x) := by
    rw [← LinearMap.comp_apply, hT.sqrt_sq]
  have h2 : hT.sqrt (hT.sqrt x) = T x := by
    rw [← LinearMap.comp_apply, hT.sqrt_sq]
  rw [← h1, h2]

/-- If $T$ is a positive contraction ($0 \le T \le 1$), then $T^2 \le T$ in the Loewner order. -/
theorem sq_le_self {T : H →ₗ[𝕜] H} (hT : T.IsPositive) (hT1 : T ≤ 1) : T * T ≤ T := by
  rw [le_def]
  have h1 : (1 - T).IsPositive := hT1
  have hdecomp : T - T * T = hT.sqrt ∘ₗ (1 - T) ∘ₗ hT.sqrt.adjoint := by
    rw [hT.sqrt_isPositive.adjoint_eq]
    ext x
    have hsq1 : hT.sqrt (hT.sqrt x) = T x := by
      rw [← LinearMap.comp_apply, hT.sqrt_sq]
    simp [apply_sqrt_comm, hsq1]
  rw [hdecomp]
  exact h1.conj_adjoint hT.sqrt

/-- A positive endomorphism on a finite-dimensional inner product space vanishes if and only if
its algebraic trace vanishes. -/
theorem eq_zero_iff_trace_eq_zero {T : H →ₗ[𝕜] H} (hT : T.IsPositive) :
    T = 0 ↔ LinearMap.trace 𝕜 H T = 0 := by
  refine ⟨fun h ↦ h ▸ map_zero _, fun htr ↦ ?_⟩
  let n := Module.finrank 𝕜 H
  let b := hT.isSymmetric.eigenvectorBasis (rfl : Module.finrank 𝕜 H = n)
  let μ := hT.isSymmetric.eigenvalues (rfl : Module.finrank 𝕜 H = n)
  have hsum : (∑ i : Fin n, μ i) = 0 := by
    have htr' := LinearMap.trace_eq_sum_inner T b
    rw [htr] at htr'
    have hdiag : ∀ i : Fin n, ⟪b i, T (b i)⟫_𝕜 = (μ i : 𝕜) := fun i ↦ by
      dsimp [b, μ]
      rw [hT.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_right,
        inner_self_eq_norm_sq_to_K, (hT.isSymmetric.eigenvectorBasis rfl).orthonormal.1 i,
        RCLike.ofReal_one, one_pow, mul_one]
    simp_rw [hdiag, ← RCLike.ofReal_sum] at htr'
    exact RCLike.ofReal_eq_zero.mp htr'.symm
  have hzero : ∀ i ∈ Finset.univ, μ i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hT.nonneg_eigenvalues rfl i).mp hsum
  refine b.toBasis.ext fun i ↦ ?_
  have hi : μ i = 0 := hzero i (Finset.mem_univ i)
  have happ : T (b i) = (μ i : 𝕜) • b i := hT.isSymmetric.apply_eigenvectorBasis rfl i
  change T (b i) = 0
  rw [happ, hi, RCLike.ofReal_zero, zero_smul]

/-- For a positive contraction $0 \le T \le 1$, idempotence $T^2 = T$ holds if and only if
$\mathrm{Tr}(T^2) = \mathrm{Tr}(T)$. -/
theorem sq_eq_self_iff_trace_eq {T : H →ₗ[𝕜] H} (hT : T.IsPositive) (hT1 : T ≤ 1) :
    T * T = T ↔ LinearMap.trace 𝕜 H (T * T) = LinearMap.trace 𝕜 H T := by
  rw [eq_comm, ← sub_eq_zero, (hT.sq_le_self hT1).eq_zero_iff_trace_eq_zero, map_sub, sub_eq_zero,
    eq_comm]

/-- Any positive endomorphism $T$ satisfies $T \le \|T\| \cdot 1$ in the Loewner order. -/
theorem le_opNorm_smul_one {T : H →ₗ[𝕜] H} (hT : T.IsPositive) :
    T ≤ (‖T.toContinuousLinearMap‖ : 𝕜) • 1 := by
  refine ⟨(IsSymmetric.one.smul (RCLike.conj_ofReal _)).sub hT.isSymmetric, fun x ↦ ?_⟩
  have hid : (1 : H →ₗ[𝕜] H) x = x := rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, hid, inner_sub_left, inner_smul_left,
    RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, map_sub, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, sub_nonneg, inner_re_symm]
  have h1 : RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖⟪x, T x⟫_𝕜‖ := RCLike.re_le_norm _
  have h2 : ‖⟪x, T x⟫_𝕜‖ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
  have h3 : ‖x‖ * ‖T x‖ ≤ ‖x‖ * (‖T.toContinuousLinearMap‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left (T.toContinuousLinearMap.le_opNorm x) (norm_nonneg x)
  linarith [show ‖x‖ * (‖T.toContinuousLinearMap‖ * ‖x‖) =
    ‖T.toContinuousLinearMap‖ * ‖x‖ ^ 2 by ring]

/-- Any positive endomorphism $T$ satisfies $T^2 \le \|T\| \cdot T$ in the Loewner order. -/
theorem sq_le_opNorm_smul_self {T : H →ₗ[𝕜] H} (hT : T.IsPositive) :
    T * T ≤ (‖T.toContinuousLinearMap‖ : 𝕜) • T := by
  rw [le_def]
  have hdecomp : (‖T.toContinuousLinearMap‖ : 𝕜) • T - T * T =
      hT.sqrt ∘ₗ ((‖T.toContinuousLinearMap‖ : 𝕜) • 1 - T) ∘ₗ hT.sqrt.adjoint := by
    rw [hT.sqrt_isPositive.adjoint_eq]
    ext x
    have hsq1 : hT.sqrt (hT.sqrt x) = T x := by
      rw [← LinearMap.comp_apply, hT.sqrt_sq]
    simp [apply_sqrt_comm, hsq1]
  rw [hdecomp]
  exact hT.le_opNorm_smul_one.conj_adjoint hT.sqrt

/-- For positive endomorphisms $\rho$ and $T$, $\mathrm{Re}\,\mathrm{Tr}(\rho T) \le
\|T\|\,\mathrm{Re}\,\mathrm{Tr}(\rho)$. -/
theorem re_trace_mul_le_opNorm_mul_re_trace {ρ T : H →ₗ[𝕜] H} (hρ : ρ.IsPositive)
    (hT : T.IsPositive) :
    RCLike.re (LinearMap.trace 𝕜 H (ρ * T)) ≤
      ‖T.toContinuousLinearMap‖ * RCLike.re (LinearMap.trace 𝕜 H ρ) := by
  have hpos :
      (hρ.sqrt ∘ₗ ((‖T.toContinuousLinearMap‖ : 𝕜) • 1 - T) ∘ₗ hρ.sqrt.adjoint).IsPositive :=
    hT.le_opNorm_smul_one.conj_adjoint hρ.sqrt
  have htr : 0 ≤ RCLike.re (LinearMap.trace 𝕜 H
      (hρ.sqrt ∘ₗ ((‖T.toContinuousLinearMap‖ : 𝕜) • 1 - T) ∘ₗ hρ.sqrt.adjoint)) :=
    RCLike.nonneg_iff.mp hpos.trace_nonneg |>.1
  have hlin :
      hρ.sqrt ∘ₗ ((‖T.toContinuousLinearMap‖ : 𝕜) • 1 - T) ∘ₗ hρ.sqrt.adjoint =
        (‖T.toContinuousLinearMap‖ : 𝕜) • (hρ.sqrt * hρ.sqrt) - hρ.sqrt * T * hρ.sqrt := by
    rw [hρ.sqrt_isPositive.adjoint_eq]
    ext x
    simp
  have heq : LinearMap.trace 𝕜 H
      (hρ.sqrt ∘ₗ ((‖T.toContinuousLinearMap‖ : 𝕜) • 1 - T) ∘ₗ hρ.sqrt.adjoint) =
      (‖T.toContinuousLinearMap‖ : 𝕜) * LinearMap.trace 𝕜 H ρ - LinearMap.trace 𝕜 H (ρ * T) := by
    have hsq : hρ.sqrt * hρ.sqrt = ρ := hρ.sqrt_sq
    rw [hlin, map_sub, map_smul, hsq, smul_eq_mul,
      LinearMap.trace_mul_comm 𝕜 (hρ.sqrt * T) hρ.sqrt, ← mul_assoc, hsq]
  rw [heq, map_sub, RCLike.re_ofReal_mul, sub_nonneg] at htr
  exact htr

/-- On a nontrivial finite-dimensional space of dimension $n > 0$, the operator norm of a positive
endomorphism equals its largest eigenvalue $\lambda_0(T)$. -/
theorem opNorm_eq_eigenvalue_zero [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsPositive) {n : ℕ}
    (hn : Module.finrank 𝕜 H = n) :
    ‖T.toContinuousLinearMap‖ = hT.isSymmetric.eigenvalues hn ⟨0, hn ▸ Module.finrank_pos⟩ := by
  let i₀ : Fin n := ⟨0, hn ▸ Module.finrank_pos⟩
  let b := hT.isSymmetric.eigenvectorBasis hn
  let μ := hT.isSymmetric.eigenvalues hn
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (hT.nonneg_eigenvalues hn i₀) fun x ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (hT.nonneg_eigenvalues hn i₀) (norm_nonneg x)) ?_
    rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ‖⟪b i, T.toContinuousLinearMap x⟫_𝕜‖ = μ i * ‖⟪b i, x⟫_𝕜‖ := by
      change ‖⟪b i, T x⟫_𝕜‖ = μ i * ‖⟪b i, x⟫_𝕜‖
      rw [← hT.isSymmetric, hT.isSymmetric.apply_eigenvectorBasis hn i, inner_smul_left,
        norm_mul, RCLike.norm_conj, RCLike.norm_ofReal,
        abs_of_nonneg (hT.nonneg_eigenvalues hn i)]
    rw [hcoord, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hT.nonneg_eigenvalues hn i)
        (hT.isSymmetric.eigenvalues_antitone hn (Fin.mk_le_mk.mpr (Nat.zero_le i.val))) 2)
      (sq_nonneg _)
  · have hnorm : ‖b i₀‖ = 1 := b.norm_eq_one i₀
    have happly : ‖T.toContinuousLinearMap (b i₀)‖ = μ i₀ := by
      change ‖T (b i₀)‖ = μ i₀
      rw [hT.isSymmetric.apply_eigenvectorBasis hn i₀, norm_smul, RCLike.norm_ofReal, hnorm,
        mul_one, abs_of_nonneg (hT.nonneg_eigenvalues hn i₀)]
    have hle := T.toContinuousLinearMap.le_opNorm (b i₀)
    rwa [happly, hnorm, mul_one] at hle

/-- Every positive endomorphism $T$ on a nontrivial finite-dimensional inner product space admits
a unit eigenvector achieving $\|T\|$. -/
theorem exists_unit_eigenvector_opNorm [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsPositive) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = (‖T.toContinuousLinearMap‖ : 𝕜) • v ∧
      ⟪v, T v⟫_𝕜 = (‖T.toContinuousLinearMap‖ : 𝕜) := by
  let i₀ : Fin (Module.finrank 𝕜 H) := ⟨0, Module.finrank_pos⟩
  let v := hT.isSymmetric.eigenvectorBasis rfl i₀
  have hnorm : ‖v‖ = 1 := (hT.isSymmetric.eigenvectorBasis rfl).norm_eq_one i₀
  have heig : T v = (‖T.toContinuousLinearMap‖ : 𝕜) • v := by
    rw [hT.opNorm_eq_eigenvalue_zero rfl]
    exact hT.isSymmetric.apply_eigenvectorBasis rfl i₀
  refine ⟨v, hnorm, heig, ?_⟩
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm,
    RCLike.ofReal_one, one_pow, mul_one]

/-- If $0 \le S \le T$ in the Loewner order on a finite-dimensional inner product space, then
$\|S\| \le \|T\|$. -/
theorem opNorm_le_of_le {S T : H →ₗ[𝕜] H} (hS : S.IsPositive) (hST : S ≤ T) :
    ‖S.toContinuousLinearMap‖ ≤ ‖T.toContinuousLinearMap‖ := by
  have hT : T.IsPositive := by
    have hsub : (T - S).IsPositive := hST
    simpa using hS.add hsub
  by_cases hH : Nontrivial H
  · obtain ⟨v, hv_norm, _, hv_inner⟩ := hS.exists_unit_eigenvector_opNorm
    have h1 : ‖S.toContinuousLinearMap‖ = RCLike.re ⟪v, S v⟫_𝕜 := by
      rw [hv_inner, RCLike.ofReal_re]
    have h2 : RCLike.re ⟪v, S v⟫_𝕜 ≤ RCLike.re ⟪v, T v⟫_𝕜 := by
      have h2' := hST.re_inner_nonneg_right v
      rw [LinearMap.sub_apply, inner_sub_right, map_sub, sub_nonneg] at h2'
      exact h2'
    have h3 : RCLike.re ⟪v, T v⟫_𝕜 ≤ ‖T.toContinuousLinearMap‖ := by
      have h3' := hT.le_opNorm_smul_one.re_inner_nonneg_right v
      have hid : (1 : H →ₗ[𝕜] H) v = v := rfl
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hid, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow, mul_one, map_sub,
        RCLike.ofReal_re, sub_nonneg] at h3'
      exact h3'
    exact h1 ▸ h2.trans h3
  · rw [not_nontrivial_iff_subsingleton] at hH
    rw [Subsingleton.elim S T]

/-- A positive contraction $0 \le T \le 1$ has operator norm $\|T\| \le 1$. -/
theorem opNorm_le_one_of_le_one {T : H →ₗ[𝕜] H} (hT : T.IsPositive) (hT1 : T ≤ 1) :
    ‖T.toContinuousLinearMap‖ ≤ 1 :=
  (hT.opNorm_le_of_le hT1).trans ContinuousLinearMap.norm_id_le

end IsPositive

namespace IsSymmetric

/-- Minimum eigenvalue $\lambda_{\min}(T)$ of a symmetric endomorphism on a nontrivial
finite-dimensional inner product space. -/
@[expose]
noncomputable def minEigenvalue [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsSymmetric) : ℝ :=
  hT.eigenvalues rfl ⟨Module.finrank 𝕜 H - 1, Nat.sub_lt Module.finrank_pos Nat.one_pos⟩

/-- Definitional unfolding of `LinearMap.IsSymmetric.minEigenvalue`. -/
lemma minEigenvalue_def [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsSymmetric) :
    hT.minEigenvalue =
      hT.eigenvalues rfl ⟨Module.finrank 𝕜 H - 1, Nat.sub_lt Module.finrank_pos Nat.one_pos⟩ :=
  rfl

/-- For any unit vector $x \in H$, the Rayleigh quotient $\mathrm{Re}\,\langle x, T x \rangle$ of
a symmetric endomorphism is bounded below by $\lambda_{\min}(T)$. -/
theorem minEigenvalue_le_re_inner [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsSymmetric)
    {x : H} (hx : ‖x‖ = 1) :
    hT.minEigenvalue ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  let ilast : Fin (Module.finrank 𝕜 H) :=
    ⟨Module.finrank 𝕜 H - 1, Nat.sub_lt Module.finrank_pos Nat.one_pos⟩
  have hdecomp : RCLike.re ⟪x, T x⟫_𝕜 = ∑ i, μ i * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, hT.apply_eigenvectorBasis rfl i, smul_smul, sum_inner, map_sum,
      Finset.sum_eq_single i]
    · dsimp [μ]
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i,
        RCLike.ofReal_one, one_pow, mul_one, RCLike.mul_re, RCLike.mul_re, RCLike.mul_im,
        RCLike.conj_re, RCLike.conj_im, RCLike.ofReal_re, RCLike.ofReal_im,
        RCLike.norm_sq_eq_def]
      ring
    · intro j _ hji
      erw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdecomp, minEigenvalue_def]
  calc
    μ ilast = μ ilast * ‖x‖ ^ 2 := by rw [hx, one_pow, mul_one]
    _ = μ ilast * ∑ i, ‖⟪b i, x⟫_𝕜‖ ^ 2 := by rw [b.sum_sq_norm_inner_right]
    _ = ∑ i, μ ilast * ‖⟪b i, x⟫_𝕜‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i, μ i * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact hT.eigenvalues_antitone rfl (Nat.le_sub_one_of_lt i.isLt)

/-- Every symmetric endomorphism $T$ on a nontrivial finite-dimensional inner product space admits
a unit eigenvector achieving $\lambda_{\min}(T)$. -/
theorem exists_unit_eigenvector_minEigenvalue [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsSymmetric) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = (hT.minEigenvalue : 𝕜) • v ∧
      RCLike.re ⟪v, T v⟫_𝕜 = hT.minEigenvalue := by
  let ilast : Fin (Module.finrank 𝕜 H) :=
    ⟨Module.finrank 𝕜 H - 1, Nat.sub_lt Module.finrank_pos Nat.one_pos⟩
  let v := hT.eigenvectorBasis rfl ilast
  have hnorm : ‖v‖ = 1 := (hT.eigenvectorBasis rfl).norm_eq_one ilast
  have heig : T v = (hT.minEigenvalue : 𝕜) • v := by
    rw [minEigenvalue_def]
    exact hT.apply_eigenvectorBasis rfl ilast
  refine ⟨v, hnorm, heig, ?_⟩
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow,
    mul_one, RCLike.ofReal_re]

end IsSymmetric

namespace IsPositive

/-- For a positive contraction $0 \le T \le 1$ on a nontrivial finite-dimensional inner product
space, $\|1 - T\| = 1 - \lambda_{\min}(T)$. -/
theorem opNorm_one_sub_eq_one_sub_minEigenvalue [Nontrivial H] {T : H →ₗ[𝕜] H}
    (hT : T.IsPositive) (hT1 : T ≤ 1) :
    ‖(1 - T).toContinuousLinearMap‖ = 1 - hT.isSymmetric.minEigenvalue := by
  have h1T : (1 - T).IsPositive := hT1
  obtain ⟨v₀, hv₀_norm, _, hv₀_inner⟩ := h1T.exists_unit_eigenvector_opNorm
  obtain ⟨vmin, hvmin_norm, hvmin_eig, hvmin_inner⟩ :=
    hT.isSymmetric.exists_unit_eigenvector_minEigenvalue
  have hid₀ : (1 : H →ₗ[𝕜] H) v₀ = v₀ := rfl
  have hidmin : (1 : H →ₗ[𝕜] H) vmin = vmin := rfl
  have hle : ‖(1 - T).toContinuousLinearMap‖ ≤ 1 - hT.isSymmetric.minEigenvalue := by
    have hre : RCLike.re ⟪v₀, (1 - T) v₀⟫_𝕜 = ‖(1 - T).toContinuousLinearMap‖ := by
      rw [hv₀_inner, RCLike.ofReal_re]
    rw [LinearMap.sub_apply, hid₀, inner_sub_right, inner_self_eq_norm_sq_to_K, hv₀_norm,
      RCLike.ofReal_one, one_pow, map_sub, RCLike.one_re] at hre
    linarith [hT.isSymmetric.minEigenvalue_le_re_inner hv₀_norm]
  have hge : 1 - hT.isSymmetric.minEigenvalue ≤ ‖(1 - T).toContinuousLinearMap‖ := by
    have hnonneg : 0 ≤ 1 - hT.isSymmetric.minEigenvalue := by
      have hre := h1T.re_inner_nonneg_right vmin
      rw [LinearMap.sub_apply, hidmin, inner_sub_right, inner_self_eq_norm_sq_to_K, hvmin_norm,
        RCLike.ofReal_one, one_pow, map_sub, RCLike.one_re, hvmin_inner] at hre
      exact hre
    have happly : ‖(1 - T).toContinuousLinearMap vmin‖ = 1 - hT.isSymmetric.minEigenvalue := by
      change ‖(1 - T) vmin‖ = _
      have hv1 : vmin = ((1 : ℝ) : 𝕜) • vmin := by simp
      rw [LinearMap.sub_apply, hidmin, hvmin_eig]
      conv_lhs => arg 1; arg 1; rw [hv1]
      rw [← sub_smul, ← RCLike.ofReal_sub, norm_smul, RCLike.norm_ofReal, hvmin_norm, mul_one,
        abs_of_nonneg hnonneg]
    have hle' := (1 - T).toContinuousLinearMap.le_opNorm vmin
    rwa [happly, hvmin_norm, mul_one] at hle'
  exact le_antisymm hle hge

/-- For a positive contraction $0 \le T \le 1$ on a nontrivial finite-dimensional inner product
space, there is a unit eigenvector $v$ of $T$ with eigenvalue $\lambda_{\min}(T)$ such that
$\|1 - T\| = 1 - \mathrm{Re}\,\langle v, T v \rangle$. -/
theorem exists_unit_eigenvector_one_sub_opNorm [Nontrivial H] {T : H →ₗ[𝕜] H}
    (hT : T.IsPositive) (hT1 : T ≤ 1) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = (hT.isSymmetric.minEigenvalue : 𝕜) • v ∧
      ‖(1 - T).toContinuousLinearMap‖ = 1 - RCLike.re ⟪v, T v⟫_𝕜 := by
  obtain ⟨v, hv_norm, hv_eig, hv_re⟩ := hT.isSymmetric.exists_unit_eigenvector_minEigenvalue
  exact ⟨v, hv_norm, hv_eig, by rw [hT.opNorm_one_sub_eq_one_sub_minEigenvalue hT1, hv_re]⟩

/-- For a positive endomorphism $T$ and nonnegative scalars $a, b \ge 0$ on a nontrivial
finite-dimensional inner product space, $\|a T + b \cdot 1\| = a \|T\| + b$. -/
theorem opNorm_smul_add_smul_one_eq [Nontrivial H] {T : H →ₗ[𝕜] H} (hT : T.IsPositive)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖((a : 𝕜) • T + (b : 𝕜) • (1 : H →ₗ[𝕜] H)).toContinuousLinearMap‖ =
      a * ‖T.toContinuousLinearMap‖ + b := by
  refine le_antisymm ?_ ?_
  · have hclm : ((a : 𝕜) • T + (b : 𝕜) • (1 : H →ₗ[𝕜] H)).toContinuousLinearMap =
        (a : 𝕜) • T.toContinuousLinearMap + (b : 𝕜) • (1 : H →L[𝕜] H) := by
      ext x
      simp
    rw [hclm]
    calc
      ‖(a : 𝕜) • T.toContinuousLinearMap + (b : 𝕜) • (1 : H →L[𝕜] H)‖
          ≤ ‖(a : 𝕜) • T.toContinuousLinearMap‖ + ‖(b : 𝕜) • (1 : H →L[𝕜] H)‖ :=
        norm_add_le _ _
      _ = a * ‖T.toContinuousLinearMap‖ + b * ‖(1 : H →L[𝕜] H)‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ‖T.toContinuousLinearMap‖ + b := by
        gcongr
        exact mul_le_of_le_one_right hb ContinuousLinearMap.norm_id_le
  · obtain ⟨v, hv_norm, hv_eig, _⟩ := hT.exists_unit_eigenvector_opNorm
    have hnonneg : 0 ≤ a * ‖T.toContinuousLinearMap‖ + b := by positivity
    have hid : (1 : H →ₗ[𝕜] H) v = v := rfl
    have happly :
        ‖((a : 𝕜) • T + (b : 𝕜) • (1 : H →ₗ[𝕜] H)).toContinuousLinearMap v‖ =
          a * ‖T.toContinuousLinearMap‖ + b := by
      change ‖((a : 𝕜) • T + (b : 𝕜) • (1 : H →ₗ[𝕜] H)) v‖ = _
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hid, hv_eig,
        smul_smul, ← RCLike.ofReal_mul, ← add_smul, ← RCLike.ofReal_add, norm_smul,
        RCLike.norm_ofReal, hv_norm, mul_one, abs_of_nonneg hnonneg]
    have hle := ((a : 𝕜) • T + (b : 𝕜) • (1 : H →ₗ[𝕜] H)).toContinuousLinearMap.le_opNorm v
    rwa [happly, hv_norm, mul_one] at hle

/-- For an endomorphism $T \le 1$ in the Loewner order and nonnegative scalars $a, b \ge 0$ on a
nontrivial finite-dimensional inner product space, $\|a(1 - T) + b \cdot 1\| = a\|1 - T\| + b$. -/
theorem opNorm_one_sub_smul_add_smul_eq [Nontrivial H] {T : H →ₗ[𝕜] H}
    (hT1 : T ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖((a : 𝕜) • (1 - T) + (b : 𝕜) • (1 : H →ₗ[𝕜] H)).toContinuousLinearMap‖ =
      a * ‖(1 - T).toContinuousLinearMap‖ + b :=
  IsPositive.opNorm_smul_add_smul_one_eq hT1 ha hb

end IsPositive

end LinearMap

end OperatorOrderAndNorm

section POVMDefs

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A positive operator-valued measure (POVM) indexed by a finite outcome type $\iota$ is a
family $A : \iota \to (H \to_{\mathbb{C}} H)$ of positive operators summing to the identity
operator $1$. -/
@[expose]
def IsOperatorPOVM {ι : Type*} [Fintype ι] (A : ι → (H →ₗ[ℂ] H)) : Prop :=
  (∀ i, (A i).IsPositive) ∧ ∑ i, A i = 1

/-- Unfolding characterization of `IsOperatorPOVM`. -/
@[grind =]
lemma isOperatorPOVM_iff {ι : Type*} [Fintype ι] (A : ι → (H →ₗ[ℂ] H)) :
    IsOperatorPOVM A ↔ (∀ i, (A i).IsPositive) ∧ ∑ i, A i = 1 :=
  Iff.rfl

/-- Every effect operator $A_i$ of a POVM is positive. -/
lemma IsOperatorPOVM.isPositive {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (i : ι) : (A i).IsPositive :=
  hA.1 i

/-- Every effect operator $A_i$ of a POVM is symmetric. -/
lemma IsOperatorPOVM.isSymmetric {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (i : ι) : (A i).IsSymmetric :=
  (hA.1 i).isSymmetric

/-- The effect operators of a POVM sum to the identity operator $1$. -/
lemma IsOperatorPOVM.sum_eq_one {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : ∑ i, A i = 1 :=
  hA.2

/-- Every effect operator $A_i$ of a POVM satisfies $A_i \le 1$ in the Loewner order. -/
theorem IsOperatorPOVM.le_one {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (i : ι) : A i ≤ 1 := by
  classical
  rw [LinearMap.le_def, ← hA.sum_eq_one,
    ← Finset.add_sum_erase Finset.univ A (Finset.mem_univ i), add_sub_cancel_left]
  exact LinearMap.isPositive_sum _ fun j _ ↦ hA.isPositive j

/-- On a nontrivial space $H$, the outcome type $\iota$ of any POVM is nonempty. -/
theorem IsOperatorPOVM.nonempty_of_nontrivial [Nontrivial H] {ι : Type*} [Fintype ι]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : (0 : H →ₗ[ℂ] H) = 1 := by
    simpa [Fintype.sum_empty] using hA.sum_eq_one
  exact zero_ne_one h0

/-- On a nontrivial space $H$, the number of outcomes of any POVM is positive. -/
theorem IsOperatorPOVM.card_pos_of_nontrivial [Nontrivial H] {ι : Type*} [Fintype ι]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : 0 < Fintype.card ι :=
  have := hA.nonempty_of_nontrivial
  Fintype.card_pos

/-- A sharp observable (projection-valued measure, PVM) indexed by a finite type $\iota$ is a
POVM whose effects are projections ($A_i^2 = A_i$ for all $i$). -/
@[expose]
def IsSharpPOVM {ι : Type*} [Fintype ι] (A : ι → (H →ₗ[ℂ] H)) : Prop :=
  IsOperatorPOVM A ∧ ∀ i, A i * A i = A i

/-- Unfolding characterization of `IsSharpPOVM`. -/
@[grind =]
lemma isSharpPOVM_iff {ι : Type*} [Fintype ι] (A : ι → (H →ₗ[ℂ] H)) :
    IsSharpPOVM A ↔ IsOperatorPOVM A ∧ ∀ i, A i * A i = A i :=
  Iff.rfl

/-- Every sharp observable is a POVM. -/
lemma IsSharpPOVM.isPOVM {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) : IsOperatorPOVM A :=
  hA.1

/-- Every effect of a sharp observable is idempotent: $A_i^2 = A_i$. -/
lemma IsSharpPOVM.sq_eq_self {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) (i : ι) : A i * A i = A i :=
  hA.2 i

/-- The trivial one-outcome sharp observable $\{\mathrm{id}_H\}$ is a `IsSharpPOVM`. -/
theorem isSharpPOVM_singleton_one :
    IsSharpPOVM (fun _ : Fin 1 ↦ (1 : H →ₗ[ℂ] H)) :=
  ⟨⟨fun _ ↦ LinearMap.isPositive_one, by simp⟩, fun _ ↦ mul_one 1⟩

variable (H) in
/-- The maximally mixed state $\frac{1}{d}\mathrm{id}_H$ on a complex inner product space $H$ of
dimension $d = \dim_{\mathbb{C}} H$. -/
@[expose]
noncomputable def maximallyMixedState : H →ₗ[ℂ] H :=
  ((Module.finrank ℂ H : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H)

/-- Definitional expansion of `maximallyMixedState`. -/
lemma maximallyMixedState_def :
    maximallyMixedState H = ((Module.finrank ℂ H : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) :=
  rfl

/-- Evaluation of `maximallyMixedState` on a vector $x \in H$. -/
@[simp, grind =]
lemma maximallyMixedState_apply (x : H) :
    maximallyMixedState H x = ((Module.finrank ℂ H : ℂ)⁻¹) • x :=
  rfl

/-- For any endomorphism $T$ on a $d$-dimensional space $H$, the trace pairing with
the maximally mixed state satisfies $\mathrm{Re}\,\mathrm{Tr}(\frac{1}{d}\mathrm{id}_H \cdot T) =
\frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(T)$ (with $1/0 = 0$ when $d = 0$). -/
theorem re_trace_maximallyMixedState_mul (T : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H (maximallyMixedState H * T)).re =
      (LinearMap.trace ℂ H T).re / Module.finrank ℂ H := by
  rw [maximallyMixedState_def, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

variable (H) in
/-- The uniform $n$-outcome white-noise observable
$\mathcal{T}^n = \{\frac{1}{n}\mathrm{id}_H\}_{i=1}^n$. -/
@[expose]
noncomputable def uniformPOVM (n : ℕ) : Fin n → (H →ₗ[ℂ] H) :=
  fun _ ↦ ((n : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H)

/-- Definitional expansion of `uniformPOVM`. -/
lemma uniformPOVM_def (n : ℕ) :
    uniformPOVM H n = fun _ ↦ ((n : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) :=
  rfl

/-- Pointwise evaluation of `uniformPOVM`. -/
@[simp, grind =]
lemma uniformPOVM_apply (n : ℕ) (i : Fin n) :
    uniformPOVM H n i = ((n : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) :=
  rfl

/-- For every $n > 0$, the uniform observable $\mathcal{T}^n = \{\frac{1}{n}\mathrm{id}_H\}_{i=1}^n$
is a valid POVM. -/
theorem isPOVM_uniformPOVM {n : ℕ} (hn : 0 < n) : IsOperatorPOVM (uniformPOVM H n) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnonneg : (0 : ℂ) ≤ (n : ℂ)⁻¹ := Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
  refine ⟨fun _ ↦ LinearMap.isPositive_one.smul_of_nonneg hnonneg, ?_⟩
  ext x
  simp only [LinearMap.sum_apply, uniformPOVM_apply, LinearMap.smul_apply]
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul,
    mul_inv_cancel₀ hn_ne, one_smul]

end QuantumInformation

end POVMDefs

section POVMFiniteDimensional

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every effect operator $A_i$ of a POVM satisfies $\|A_i\| \le 1$. -/
theorem IsOperatorPOVM.opNorm_le_one {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (i : ι) : ‖(A i).toContinuousLinearMap‖ ≤ 1 :=
  (hA.isPositive i).opNorm_le_one_of_le_one (hA.le_one i)

/-- Every effect operator $A_i$ of a POVM satisfies $A_i^2 \le A_i$. -/
theorem IsOperatorPOVM.sq_le_self {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (i : ι) : A i * A i ≤ A i :=
  (hA.isPositive i).sq_le_self (hA.le_one i)

/-- Distinct outcomes of a sharp observable are mutually orthogonal: $A_i A_j = 0$ for $i \ne j$. -/
theorem IsSharpPOVM.mul_eq_zero_of_ne {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) {i j : ι} (hij : i ≠ j) : A i * A j = 0 := by
  classical
  have hji_zero : ∀ y : H, (A j * A i) y = 0 := fun y ↦ by
    let x := A i y
    have hsum : (∑ k : ι, (⟪x, A k x⟫_ℂ).re) = ‖x‖ ^ 2 := by
      have hid : (1 : H →ₗ[ℂ] H) x = x := rfl
      have h1 : (∑ k : ι, ⟪x, A k x⟫_ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_sum, ← LinearMap.sum_apply, hA.isPOVM.sum_eq_one, hid,
          inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        rfl
      have h1re := congr_arg Complex.re h1
      rwa [Complex.re_sum, Complex.ofReal_re] at h1re
    have htwo : (⟪x, A i x⟫_ℂ).re + (⟪x, A j x⟫_ℂ).re ≤ ∑ k : ι, (⟪x, A k x⟫_ℂ).re := by
      have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        (hA.isPOVM.isPositive k).re_inner_nonneg_right x
      rwa [Finset.sum_pair hij] at hle
    have hix : (⟪x, A i x⟫_ℂ).re = ‖x‖ ^ 2 := by
      have hAi2 : A i x = x := by
        change (A i * A i) y = A i y
        rw [hA.sq_eq_self i]
      rw [hAi2]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) x
    have hjx_zero : (⟪x, A j x⟫_ℂ).re = 0 :=
      le_antisymm (by linarith) ((hA.isPOVM.isPositive j).re_inner_nonneg_right x)
    have hS : ‖(hA.isPOVM.isPositive j).sqrt x‖ ^ 2 = 0 := by
      rw [(hA.isPOVM.isPositive j).norm_sqrt_apply_sq, RCLike.re_to_complex,
        hA.isPOVM.isSymmetric j x x, hjx_zero]
    have hSx0 : (hA.isPOVM.isPositive j).sqrt x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hS)
    change A j x = 0
    rw [← (hA.isPOVM.isPositive j).sqrt_sq, LinearMap.comp_apply, hSx0, map_zero]
  have hji : A j * A i = 0 := LinearMap.ext hji_zero
  have hadj : (A j * A i).adjoint = A i * A j := by
    change (A j ∘ₗ A i).adjoint = A i ∘ₗ A j
    rw [LinearMap.adjoint_comp, (hA.isPOVM.isPositive i).adjoint_eq,
      (hA.isPOVM.isPositive j).adjoint_eq]
  rw [← hadj, hji, map_zero]

/-- On a finite outcome type $\iota$, `IsSharpPOVM A` is equivalent to `IsProjectiveMeasurement`
on the corresponding finitely supported operator family `Finsupp.equivFunOnFinite.symm A`. -/
theorem isSharpPOVM_iff_isProjectiveMeasurement {ι : Type*} [Fintype ι]
    (A : ι → (H →ₗ[ℂ] H)) :
    IsSharpPOVM A ↔ IsProjectiveMeasurement (Finsupp.equivFunOnFinite.symm A) := by
  refine ⟨fun hA ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun hP ↦ ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩⟩
  · have hi : Finsupp.equivFunOnFinite.symm A i = A i :=
      congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply A) i
    exact LinearMap.isStarProjection_iff_isSymmetricProjection.mpr
      ⟨by rw [IsIdempotentElem, hi]; exact hA.sq_eq_self i,
       by rw [hi]; exact hA.isPOVM.isSymmetric i⟩
  · exact hA.mul_eq_zero_of_ne hij
  · simp [Finsupp.sum_fintype, hA.isPOVM.sum_eq_one]
  · simpa using hP.isPositive i
  · simpa [Finsupp.sum_fintype] using hP.sum_eq_one
  · simpa using (hP.isStarProjection i).isIdempotentElem.eq

/-- A POVM $A$ is unsharp (`¬ IsSharpPOVM A`) if and only if there exists an outcome $i$ with
strict Loewner inequality $A_i^2 < A_i$. -/
theorem not_isSharpPOVM_iff_exists_sq_lt {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ¬ IsSharpPOVM A ↔ ∃ i, A i * A i < A i := by
  rw [isSharpPOVM_iff, not_and_or]
  simp only [hA, not_true_eq_false, false_or, not_forall]
  refine exists_congr fun i ↦ ?_
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨hA.sq_le_self i, h⟩, fun h ↦ h.2⟩

/-- Conjugating a POVM by a unitary equivalence $U : H \simeq_{\ell^2} H$ produces a POVM
$i \mapsto U^\dagger A_i U$. -/
theorem IsOperatorPOVM.unitaryConj {ι : Type*} [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (U : H ≃ₗᵢ[ℂ] H) :
    IsOperatorPOVM (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hadj : U.symm.toLinearMap = U.toLinearMap.adjoint := by
      ext x
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [LinearMap.adjoint_inner_right]
      exact (U.inner_map_eq_flip y x).symm
    rw [hadj]
    exact (hA.isPositive i).adjoint_conj U.toLinearMap
  · ext x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, ← map_sum]
    have hsum : (∑ i : ι, (A i) (U x)) = U x := by
      rw [← LinearMap.sum_apply, hA.sum_eq_one]
      rfl
    rw [hsum, U.symm_apply_apply]
    rfl

/-- Unitary conjugation preserves sharpness of POVMs. -/
theorem isSharpPOVM_unitaryConj_iff {ι : Type*} [Fintype ι] (A : ι → (H →ₗ[ℂ] H))
    (U : H ≃ₗᵢ[ℂ] H) :
    IsSharpPOVM (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) ↔ IsSharpPOVM A := by
  have hcomp : ∀ i,
      (U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) *
        (U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) =
        U.symm.toLinearMap ∘ₗ (A i * A i) ∘ₗ U.toLinearMap := fun i ↦ by
    ext x
    simp
  have hinj : ∀ S T : H →ₗ[ℂ] H,
      U.symm.toLinearMap ∘ₗ S ∘ₗ U.toLinearMap = U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap →
        S = T := fun S T h ↦ by
    ext x
    have hx : U.symm (S (U (U.symm x))) = U.symm (T (U (U.symm x))) :=
      LinearMap.congr_fun h (U.symm x)
    rw [U.apply_symm_apply] at hx
    exact U.symm.injective hx
  refine ⟨fun h ↦ ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩, fun h ↦
    ⟨h.isPOVM.unitaryConj U, fun i ↦ by rw [hcomp, h.sq_eq_self i]⟩⟩
  · have hpos :=
      (LinearMap.isPositive_linearIsometryEquiv_conj_iff U.symm).mp (h.isPOVM.isPositive i)
    simpa [LinearIsometryEquiv.symm_symm] using hpos
  · apply hinj
    ext x
    have hsum' := LinearMap.congr_fun h.isPOVM.sum_eq_one x
    simpa using hsum'
  · exact hinj _ _ (by rw [← hcomp, h.sq_eq_self i])

/-- On any nontrivial finite-dimensional complex inner product space $H$, the maximally mixed
state $\frac{1}{d}\mathrm{id}_H$ is a density operator (`IsDensityOperator`). -/
theorem isDensityOperator_maximallyMixedState [Nontrivial H] :
    IsDensityOperator (maximallyMixedState H) := by
  rw [isDensityOperator_iff, maximallyMixedState_def]
  have hd_ne : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hnonneg : (0 : ℂ) ≤ (Module.finrank ℂ H : ℂ)⁻¹ :=
    Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
  exact ⟨LinearMap.isPositive_one.smul_of_nonneg hnonneg,
    by rw [map_smul, LinearMap.trace_one, smul_eq_mul, inv_mul_cancel₀ hd_ne]⟩

/-- Non-vacuity witness: on $\mathbb{C}^2$, there exists a binary POVM. -/
theorem exists_isPOVM :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (A : Fin 2 → (H →ₗ[ℂ] H)), IsOperatorPOVM A :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    uniformPOVM (EuclideanSpace ℂ (Fin 2)) 2, isPOVM_uniformPOVM (by norm_num)⟩

/-- Non-tautology witness: on $\mathbb{C}^2$, the zero binary operator family is not a POVM. -/
theorem exists_not_isPOVM :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (A : Fin 2 → (H →ₗ[ℂ] H)), ¬ IsOperatorPOVM A := by
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    0, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
    simpa using h.sum_eq_one
  exact zero_ne_one h0

/-- Unsharpness separation witness: on $\mathbb{C}^2$, the uniform binary observable
$\mathcal{T}^2 = \{\frac{1}{2}\mathrm{id}, \frac{1}{2}\mathrm{id}\}$ is a POVM that is not
sharp. -/
theorem exists_unsharp_isPOVM :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (A : Fin 2 → (H →ₗ[ℂ] H)), IsOperatorPOVM A ∧ ¬ IsSharpPOVM A := by
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    uniformPOVM (EuclideanSpace ℂ (Fin 2)) 2, isPOVM_uniformPOVM (by norm_num), fun h ↦ ?_⟩
  have hsq := LinearMap.congr_fun (h.sq_eq_self 0) (EuclideanSpace.single 0 1)
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) hsq
  norm_num at hcoord

end QuantumInformation

end POVMFiniteDimensional
