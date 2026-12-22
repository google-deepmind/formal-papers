module

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import TauCeti.Analysis.Complex.Laurent.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Topology.MetricSpace.EBall

/-!
# Bernstein-Ellipse Chebyshev Series and Clenshaw-Curtis Spectral Convergence

This module connects complex differentiability on open Bernstein ellipses
`Complex.bernsteinEllipse ρ` ($\rho > 1$) to the exponential decay of Chebyshev expansion
coefficients and the spectral convergence of truncated Chebyshev projections, nodal Chebyshev
Lagrange interpolants (at both first-kind Chebyshev zeros and Chebyshev-Lobatto extrema), and
Clenshaw-Curtis quadrature on $[-1, 1]$.

## Main declarations

* `Polynomial.Chebyshev.chebyshevZeroNode`: the $(n + 1)$ first-kind Chebyshev zeros
  $\cos((2j + 1)\pi / (2(n + 1)))$ in $[-1, 1]$.
* `Polynomial.Chebyshev.chebyshevZeroProjector`: the nodal Lagrange interpolation operator
  $C([-1, 1], \mathbb{R}) \to_L C([-1, 1], \mathbb{R})$ at first-kind Chebyshev zeros.
* `Polynomial.Chebyshev.clenshawCurtisNode`: the $(n + 1)$ Chebyshev-Lobatto (Clenshaw-Curtis)
  nodes $\cos(j\pi / n)$ in $[-1, 1]$, bridging to `Polynomial.Chebyshev.node`.
* `Polynomial.Chebyshev.clenshawCurtisProjector`: the nodal Lagrange interpolation operator at
  Chebyshev-Lobatto nodes.
* `Polynomial.Chebyshev.clenshawCurtisQuadrature`: the $(n + 1)$-point Clenshaw-Curtis quadrature
  functional $Q_n^{\mathrm{CC}}(f) = \int_{-1}^1 (L_n^{\mathrm{CC}} f)(x)\,dx$.
* `Polynomial.Chebyshev.norm_chebyshevZeroProjector_T_le_one`,
  `Polynomial.Chebyshev.norm_clenshawCurtisProjector_T_le_one`: uniform aliasing bounds
  $\|L_n(T_k|_{[-1, 1]})\|_\infty \le 1$ for all $k \in \mathbb{N}$.
* `Polynomial.Chebyshev.bernsteinChebyshevCoeff`,
  `Polynomial.Chebyshev.bernsteinChebyshevPartialSum`: explicit Chebyshev series coefficients and
  degree-$n$ partial-sum polynomials extracted via circle Laurent coefficients of $F \circ J$.
* `Polynomial.Chebyshev.hasSum_bernsteinChebyshevCoeff`,
  `Polynomial.Chebyshev.exists_chebyshevSeries_of_differentiableOn_bernsteinEllipse`: Cauchy
  exponential coefficient bounds and uniform convergence on $[-1, 1]$ for functions admitting a
  bounded holomorphic extension to `Complex.bernsteinEllipse ρ`.
* `Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le`,
  `Polynomial.Chebyshev.bestUniformError_le_of_differentiableOn_bernsteinEllipse`,
  `Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le`,
  `Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le`: geometric $O(\rho^{-n} / (\rho - 1))$
  uniform error bounds for truncated Chebyshev series, best polynomial approximation, and nodal
  Chebyshev / Clenshaw-Curtis interpolation.
* `Polynomial.Chebyshev.clenshawCurtisQuadrature_toContinuousMapOn`,
  `Polynomial.Chebyshev.integral_eval_T_zero`, `Polynomial.Chebyshev.integral_eval_T_odd`,
  `Polynomial.Chebyshev.integral_eval_T_even`,
  `Polynomial.Chebyshev.abs_integral_sub_clenshawCurtisQuadrature_le`: polynomial exactness,
  exact Chebyshev moments on $[-1, 1]$, and geometric Clenshaw-Curtis quadrature convergence on
  Bernstein ellipses.
-/

public section

open scoped Polynomial ENNReal Topology

namespace Polynomial.Chebyshev

/-! ### Chebyshev zero nodes, Chebyshev-Lobatto nodes, and Clenshaw-Curtis quadrature -/

/-- The $(n + 1)$ first-kind Chebyshev zero nodes
$x_j^{\mathrm{Cheb}} = \cos((2j + 1)\pi / (2(n + 1)))$ in $[-1, 1]$ ($0 \le j \le n$), i.e., the
roots of $T_{n+1}$. -/
noncomputable def chebyshevZeroNode (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))

/-- Explicit trigonometric formula for `Polynomial.Chebyshev.chebyshevZeroNode`. -/
theorem chebyshevZeroNode_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevZeroNode n j = Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) := by
  rfl

/-- Every first-kind Chebyshev zero node lies in $[-1, 1]$. -/
theorem chebyshevZeroNode_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    chebyshevZeroNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- At each first-kind Chebyshev zero node `chebyshevZeroNode n j`, $T_{n+1}$ vanishes. -/
@[simp, grind =]
theorem eval_T_chebyshevZeroNode (n : ℕ) (j : Fin (n + 1)) :
    (T ℝ (n + 1)).eval (chebyshevZeroNode n j) = 0 := by
  have hden : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
  rw [chebyshevZeroNode_def, T_real_cos]
  have hang : (((n : ℤ) + 1 : ℤ) : ℝ) * (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) =
      ((j : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast
    field_simp
  rw [hang, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

/-- The first-kind Chebyshev zero nodes `chebyshevZeroNode n` are strictly decreasing in `j`. -/
theorem strictAnti_chebyshevZeroNode (n : ℕ) : StrictAnti (chebyshevZeroNode n) := by
  intro i j hij
  have hden : 0 < 2 * (n + 1 : ℝ) := by positivity
  have hi_lt : 2 * (i : ℝ) + 1 < 2 * (j : ℝ) + 1 := by
    have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hθ_lt : ((2 * (i : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)) <
      ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)) := by
    gcongr
  have hθ_le : ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)) ≤ Real.pi := by
    rw [div_le_iff₀ hden]
    have hj_le : (j : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos ⟨by positivity, hθ_lt.le.trans hθ_le⟩ ⟨by positivity, hθ_le⟩ hθ_lt

/-- The $(n + 1)$ first-kind Chebyshev zero nodes are pairwise distinct for all
$n \in \mathbb{N}$. -/
theorem injective_chebyshevZeroNode (n : ℕ) : Function.Injective (chebyshevZeroNode n) :=
  (strictAnti_chebyshevZeroNode n).injective

/-- The nodal Lagrange interpolation operator $L_n^{\mathrm{Cheb}}$ on $C([-1, 1], \mathbb{R})$
associated with the $(n + 1)$ first-kind Chebyshev zero nodes `chebyshevZeroNode n`. -/
noncomputable def chebyshevZeroProjector (n : ℕ) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  Lagrange.nodalProjector (-1) 1 (chebyshevZeroNode n) (chebyshevZeroNode_mem_Icc n)

/-- Definitional unfolding of `Polynomial.Chebyshev.chebyshevZeroProjector` in terms of
`Lagrange.nodalProjector`. -/
theorem chebyshevZeroProjector_def (n : ℕ) :
    chebyshevZeroProjector n =
      Lagrange.nodalProjector (-1) 1 (chebyshevZeroNode n) (chebyshevZeroNode_mem_Icc n) := by
  rfl

/-- At each first-kind Chebyshev zero node, `chebyshevZeroProjector n f` interpolates `f`. -/
@[simp, grind =]
theorem chebyshevZeroProjector_apply_node (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (j : Fin (n + 1)) :
    chebyshevZeroProjector n f ⟨chebyshevZeroNode n j, chebyshevZeroNode_mem_Icc n j⟩ =
      f ⟨chebyshevZeroNode n j, chebyshevZeroNode_mem_Icc n j⟩ :=
  Lagrange.nodalProjector_apply_node (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)
    f j

/-- Polynomial reproduction for `Polynomial.Chebyshev.chebyshevZeroProjector` on
`Polynomial.degreeLE ℝ n`. -/
theorem chebyshevZeroProjector_toContinuousMapOn (n : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    chebyshevZeroProjector n (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) :=
  Lagrange.nodalProjector_toContinuousMapOn (chebyshevZeroNode_mem_Icc n)
    (injective_chebyshevZeroNode n) hp

/-- The $(n + 1)$ Chebyshev-Lobatto (Clenshaw-Curtis) nodes
$x_j^{\mathrm{CC}} = \cos(j\pi / n)$ in $[-1, 1]$ ($0 \le j \le n$), realized via
`Polynomial.Chebyshev.node`. -/
noncomputable def clenshawCurtisNode (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  node n j

/-- Definitional identification of `Polynomial.Chebyshev.clenshawCurtisNode` with
`Polynomial.Chebyshev.node`. -/
theorem clenshawCurtisNode_def (n : ℕ) (j : Fin (n + 1)) :
    clenshawCurtisNode n j = node n j := by
  rfl

/-- Explicit cosine formula $\cos(j\pi / n)$ for `Polynomial.Chebyshev.clenshawCurtisNode`. -/
theorem clenshawCurtisNode_eq_cos (n : ℕ) (j : Fin (n + 1)) :
    clenshawCurtisNode n j = Real.cos ((j : ℝ) * Real.pi / n) := by
  rfl

/-- Every Chebyshev-Lobatto node lies in $[-1, 1]$. -/
theorem clenshawCurtisNode_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    clenshawCurtisNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  node_mem_Icc

/-- The zeroth Chebyshev-Lobatto node equals $1$. -/
@[simp, grind =]
theorem clenshawCurtisNode_zero (n : ℕ) : clenshawCurtisNode n 0 = 1 :=
  node_eq_one

/-- The Chebyshev-Lobatto nodes `clenshawCurtisNode n` are strictly decreasing on `Fin (n + 1)`
(for $n = 0$, `Fin 1` is a subsingleton; for $n \ge 1$, the $n + 1$ nodes strictly decrease from
$1$ to $-1$). -/
theorem strictAnti_clenshawCurtisNode (n : ℕ) : StrictAnti (clenshawCurtisNode n) := by
  intro i j hij
  exact node_lt (Nat.lt_succ_iff.mp j.isLt) hij

/-- The Chebyshev-Lobatto nodes `clenshawCurtisNode n` are pairwise distinct on `Fin (n + 1)`. -/
theorem injective_clenshawCurtisNode (n : ℕ) : Function.Injective (clenshawCurtisNode n) :=
  (strictAnti_clenshawCurtisNode n).injective

/-- The nodal Lagrange interpolation operator $L_n^{\mathrm{CC}}$ on $C([-1, 1], \mathbb{R})$
associated with the $(n + 1)$ Chebyshev-Lobatto nodes `clenshawCurtisNode n`. -/
noncomputable def clenshawCurtisProjector (n : ℕ) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  Lagrange.nodalProjector (-1) 1 (clenshawCurtisNode n) (clenshawCurtisNode_mem_Icc n)

/-- Definitional unfolding of `Polynomial.Chebyshev.clenshawCurtisProjector` in terms of
`Lagrange.nodalProjector`. -/
theorem clenshawCurtisProjector_def (n : ℕ) :
    clenshawCurtisProjector n =
      Lagrange.nodalProjector (-1) 1 (clenshawCurtisNode n) (clenshawCurtisNode_mem_Icc n) := by
  rfl

/-- At each Chebyshev-Lobatto node, `clenshawCurtisProjector n f` interpolates `f`. -/
@[simp, grind =]
theorem clenshawCurtisProjector_apply_node (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (j : Fin (n + 1)) :
    clenshawCurtisProjector n f ⟨clenshawCurtisNode n j, clenshawCurtisNode_mem_Icc n j⟩ =
      f ⟨clenshawCurtisNode n j, clenshawCurtisNode_mem_Icc n j⟩ :=
  Lagrange.nodalProjector_apply_node (clenshawCurtisNode_mem_Icc n)
    (injective_clenshawCurtisNode n) f j

/-- Polynomial reproduction for `Polynomial.Chebyshev.clenshawCurtisProjector` on
`Polynomial.degreeLE ℝ n`. -/
theorem clenshawCurtisProjector_toContinuousMapOn (n : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    clenshawCurtisProjector n (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) :=
  Lagrange.nodalProjector_toContinuousMapOn (clenshawCurtisNode_mem_Icc n)
    (injective_clenshawCurtisNode n) hp

/-- The $(n + 1)$-point Clenshaw-Curtis quadrature rule
$Q_n^{\mathrm{CC}}(f) = \int_{-1}^1 (L_n^{\mathrm{CC}} f)(x)\,dx$ on $C([-1, 1], \mathbb{R})$,
expressed via `Set.projIcc (-1) 1` so the integrand extends continuously to $\mathbb{R}$ while
agreeing pointwise with $L_n^{\mathrm{CC}} f$ on $[-1, 1]$. -/
noncomputable def clenshawCurtisQuadrature (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  ∫ x in (-1 : ℝ)..1, clenshawCurtisProjector n f (Set.projIcc (-1) 1 (by norm_num) x)

/-- Definitional integral formula for `Polynomial.Chebyshev.clenshawCurtisQuadrature`. -/
theorem clenshawCurtisQuadrature_def (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    clenshawCurtisQuadrature n f =
      ∫ x in (-1 : ℝ)..1, clenshawCurtisProjector n f (Set.projIcc (-1) 1 (by norm_num) x) := by
  rfl

/-- Clenshaw-Curtis quadrature assigns $0$ to the zero function. -/
@[simp, grind =]
theorem clenshawCurtisQuadrature_zero (n : ℕ) :
    clenshawCurtisQuadrature n 0 = 0 := by
  simp [clenshawCurtisQuadrature]

/-! ### Aliasing bounds for Chebyshev polynomials under nodal interpolation -/

private lemma exists_int_centered_mod (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ q r : ℤ, (k : ℤ) = 2 * q * N + r ∧ -(N : ℤ) < r ∧ r ≤ N := by
  let q : ℕ := (k + (N - 1)) / (2 * N)
  let r' : ℕ := (k + (N - 1)) % (2 * N)
  have hdiv : 2 * N * q + r' = k + (N - 1) := Nat.div_add_mod (k + (N - 1)) (2 * N)
  have hlt : r' < 2 * N := Nat.mod_lt (k + (N - 1)) (by omega)
  refine ⟨(q : ℤ), (r' : ℤ) - ((N : ℤ) - 1), ?_, ?_, ?_⟩
  · have hdivZ : ((2 * N * q + r' : ℕ) : ℤ) = ((k + (N - 1) : ℕ) : ℤ) :=
      congr_arg Nat.cast hdiv
    push_cast [Nat.sub_eq_iff_eq_add hN, hN] at hdivZ
    linarith
  · omega
  · omega

private lemma norm_T_toContinuousMapOn_le_one (k : ℤ) :
    ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  exact abs_eval_T_real_le_one k (abs_le.mpr x.property)

/-- **Chebyshev-zero aliasing bound**: for every $n, k \in \mathbb{N}$, the degree-$n$ Lagrange
interpolant of $T_k|_{[-1, 1]}$ at the first-kind Chebyshev zeros has uniform norm at most $1$
(in fact it equals either $0$ or $\pm T_m|_{[-1, 1]}$ for some $0 \le m \le n$). -/
theorem norm_chebyshevZeroProjector_T_le_one (n k : ℕ) :
    ‖chebyshevZeroProjector n ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖ ≤ 1 := by
  obtain ⟨q, r, hkr, hr_gt, hr_le⟩ := exists_int_centered_mod k (Nat.succ_le_succ (Nat.zero_le n))
  have hden_ne : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
  rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
  · have hzero : chebyshevZeroProjector n ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0 := by
      ext t
      rw [chebyshevZeroProjector_def, Lagrange.nodalProjector_apply, zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have heval : (T ℝ k).eval (chebyshevZeroNode n j) = 0 := by
        rw [chebyshevZeroNode_def, T_real_cos, Int.cast_natCast]
        have hang : (k : ℝ) * (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) =
            ((2 * q * (j : ℤ) + q + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
          have hkR : (k : ℝ) = (2 * q + 1) * (n + 1 : ℝ) := by
            have hkZ : (k : ℤ) = (2 * q + 1) * ((n + 1 : ℕ) : ℤ) := by
              rw [hkr, hr_eq]; ring
            exact_mod_cast hkZ
          rw [hkR]
          push_cast
          field_simp
          ring
        rw [hang, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
      simp [heval]
    rw [hzero, norm_zero]
    exact zero_le_one
  · let m : ℕ := r.natAbs
    have hm_le : m ≤ n := by omega
    let p : ℝ[X] := ((-1 : ℝ) ^ q) • T ℝ m
    have hp_deg : p ∈ Polynomial.degreeLE ℝ n := by
      refine Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
      exact Nat.cast_le.mpr hm_le
    have hagree : chebyshevZeroProjector n ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        chebyshevZeroProjector n (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
      ext t
      simp only [chebyshevZeroProjector_def, Lagrange.nodalProjector_apply,
        Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [chebyshevZeroNode_def, T_real_cos, Int.cast_natCast]
      simp only [p, Polynomial.eval_smul, smul_eq_mul, T_real_cos, Int.cast_natCast]
      have hang : (k : ℝ) * (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) =
          (r : ℝ) * (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) +
          ((q * (2 * (j : ℤ) + 1) : ℤ) : ℝ) * Real.pi := by
        have hkR : (k : ℝ) = 2 * (q : ℝ) * (n + 1 : ℝ) + (r : ℝ) := by exact_mod_cast hkr
        rw [hkR]
        push_cast
        field_simp
        ring
      have hpow : (-1 : ℝ) ^ (q * (2 * (j : ℤ) + 1)) = (-1 : ℝ) ^ q := by
        rw [mul_add, mul_one, zpow_add₀ (by norm_num), mul_left_comm, zpow_mul, zpow_two,
          neg_one_mul, neg_neg, one_zpow, one_mul]
      have hcos_abs :
          Real.cos ((r : ℝ) * (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))) =
          Real.cos ((m : ℝ) * (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))) := by
        rcases Int.natAbs_eq r with hr_abs | hr_abs
        · have hr_eq_m : (r : ℝ) = (m : ℝ) := by rw [hr_abs]; rfl
          rw [hr_eq_m]
        · have hr_eq_m : (r : ℝ) = -(m : ℝ) := by rw [hr_abs, Int.cast_neg]; rfl
          rw [hr_eq_m, neg_mul, Real.cos_neg]
      rw [hang, Real.cos_add_int_mul_pi, hpow, hcos_abs]
    rw [hagree, chebyshevZeroProjector_toContinuousMapOn n hp_deg]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    simp only [p, Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Polynomial.eval_smul, smul_eq_mul, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    exact abs_eval_T_real_le_one m (abs_le.mpr x.property)

/-- **Clenshaw-Curtis aliasing bound**: for every $n \ge 1$ and $k \in \mathbb{N}$, the degree-$n$
Lagrange interpolant of $T_k|_{[-1, 1]}$ at the Chebyshev-Lobatto nodes equals $T_m|_{[-1, 1]}$ for
some $0 \le m \le n$ and therefore has uniform norm at most $1$. -/
theorem norm_clenshawCurtisProjector_T_le_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ‖clenshawCurtisProjector n ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖ ≤ 1 := by
  obtain ⟨q, r, hkr, hr_gt, hr_le⟩ := exists_int_centered_mod k hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  let m : ℕ := r.natAbs
  have hm_le : m ≤ n := by omega
  have hp_deg : T ℝ m ∈ Polynomial.degreeLE ℝ n := by
    rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
    exact Nat.cast_le.mpr hm_le
  have hagree : clenshawCurtisProjector n ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      clenshawCurtisProjector n ((T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
    ext t
    simp only [clenshawCurtisProjector_def, Lagrange.nodalProjector_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [clenshawCurtisNode_eq_cos, T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast]
    have hang : (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        (r : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) + ((2 * q * (j : ℤ) : ℤ) : ℝ) * Real.pi := by
      have hkR : (k : ℝ) = 2 * (q : ℝ) * (n : ℝ) + (r : ℝ) := by exact_mod_cast hkr
      rw [hkR]
      push_cast
      field_simp
      ring
    have heven : (-1 : ℝ) ^ (2 * q * (j : ℤ)) = 1 := by
      rw [mul_assoc, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
    have hcos_abs : Real.cos ((r : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) =
        Real.cos ((m : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) := by
      rcases Int.natAbs_eq r with hr_abs | hr_abs
      · have hr_eq_m : (r : ℝ) = (m : ℝ) := by rw [hr_abs]; rfl
        rw [hr_eq_m]
      · have hr_eq_m : (r : ℝ) = -(m : ℝ) := by rw [hr_abs, Int.cast_neg]; rfl
        rw [hr_eq_m, neg_mul, Real.cos_neg]
    rw [hang, Real.cos_add_int_mul_pi, heven, one_mul, hcos_abs]
  rw [hagree, clenshawCurtisProjector_toContinuousMapOn n hp_deg]
  exact norm_T_toContinuousMapOn_le_one m

/-! ### Bernstein-ellipse Chebyshev series and spectral interpolation convergence -/

/-- The real Chebyshev series coefficients $a_k$ ($k \in \mathbb{N}$) extracted from the unit-circle
Laurent coefficients $c_k$ of $F \circ J$, given by $a_0 = \mathrm{Re}\,c_0$ and
$a_k = 2\,\mathrm{Re}\,c_k$ for $k \ge 1$. -/
noncomputable def bernsteinChebyshevCoeff (F : ℂ → ℂ) (k : ℕ) : ℝ :=
  if k = 0 then (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 0).re
  else 2 * (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (k : ℤ)).re

/-- Explicit formula for `Polynomial.Chebyshev.bernsteinChebyshevCoeff`. -/
theorem bernsteinChebyshevCoeff_def (F : ℂ → ℂ) (k : ℕ) :
    bernsteinChebyshevCoeff F k =
      if k = 0 then (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 0).re
      else 2 * (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (k : ℤ)).re := by
  rfl

/-- Zeroth Bernstein Chebyshev coefficient as the real part of the zeroth unit-circle Laurent
coefficient of $F \circ J$. -/
@[simp, grind =]
theorem bernsteinChebyshevCoeff_zero (F : ℂ → ℂ) :
    bernsteinChebyshevCoeff F 0 =
      (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 0).re := by
  rfl

/-- Positive-index Bernstein Chebyshev coefficient $a_{k+1} = 2\,\mathrm{Re}\,c_{k+1}$ from the
unit-circle Laurent coefficients of $F \circ J$. -/
@[simp, grind =]
theorem bernsteinChebyshevCoeff_succ (F : ℂ → ℂ) (k : ℕ) :
    bernsteinChebyshevCoeff F (k + 1) =
      2 * (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 ((k + 1 : ℕ) : ℤ)).re := by
  simp [bernsteinChebyshevCoeff]

/-- The degree-$n$ truncated Chebyshev series polynomial
$P_n(F) = \sum_{k=0}^n a_k T_k \in \mathcal{P}_n$ associated with a complex extension $F$. -/
noncomputable def bernsteinChebyshevPartialSum (F : ℂ → ℂ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), bernsteinChebyshevCoeff F k • T ℝ k

/-- Explicit finite-sum formula for `Polynomial.Chebyshev.bernsteinChebyshevPartialSum`. -/
theorem bernsteinChebyshevPartialSum_def (F : ℂ → ℂ) (n : ℕ) :
    bernsteinChebyshevPartialSum F n =
      ∑ k ∈ Finset.range (n + 1), bernsteinChebyshevCoeff F k • T ℝ k := by
  rfl

/-- The truncated Chebyshev projection `bernsteinChebyshevPartialSum F n` has degree at most $n$. -/
theorem bernsteinChebyshevPartialSum_mem_degreeLE (F : ℂ → ℂ) (n : ℕ) :
    bernsteinChebyshevPartialSum F n ∈ Polynomial.degreeLE ℝ n := by
  rw [bernsteinChebyshevPartialSum_def]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Continuous restriction of `bernsteinChebyshevPartialSum F n` to $[-1, 1]$ as a finite sum in
`C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
@[simp, grind =]
theorem toContinuousMapOn_bernsteinChebyshevPartialSum (F : ℂ → ℂ) (n : ℕ) :
    (bernsteinChebyshevPartialSum F n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      ∑ k ∈ Finset.range (n + 1),
        bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp [bernsteinChebyshevPartialSum_def, Polynomial.eval_finsetSum]

private lemma hasLaurentSeriesOnAnnulus_comp_joukowsky {ρ : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ)) :
    Set.MapsTo Complex.joukowsky
        (Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹)
        (Complex.bernsteinEllipse ρ) ∧
      TauCeti.HasLaurentSeriesOnAnnulus (F ∘ Complex.joukowsky)
        (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1) 0 ρ⁻¹ (ENNReal.ofReal ρ) ∧
      ∀ n : ℤ, TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (-n) =
        TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hncb : ¬ dist z 0 ≤ ρ⁻¹ := hz.2
      rw [dist_zero_right] at hncb
      exact lt_of_not_ge hncb
    · have hed : edist z 0 < ENNReal.ofReal ρ := hz.1
      rw [edist_zero_right, eNorm_eq_nnNorm] at hed
      exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1
    simp only [norm_zero] at this
    linarith [inv_pos.mpr hρ0]
  have hmaps : Set.MapsTo Complex.joukowsky A (Complex.bernsteinEllipse ρ) :=
    fun z hz ↦ Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hG_diff : DifferentiableOn ℂ (F ∘ Complex.joukowsky) A :=
    hF_diff.comp (Complex.differentiableOn_joukowsky h0_notMem) hmaps
  have hser := hG_diff.hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) hinv_lt hone_lt
  set c := TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
  have hG_inv : ∀ z : ℂ, (F ∘ Complex.joukowsky) z⁻¹ = (F ∘ Complex.joukowsky) z := fun z ↦ by
    simp only [Function.comp_apply, Complex.joukowsky_inv]
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus (F ∘ Complex.joukowsky) (fun n ↦ c (-n)) 0 ρ⁻¹
      (ENNReal.ofReal ρ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hρ0.le, hser.r_lt, fun w hw ↦ ?_⟩
    have hw_bounds := hA_sub w hw
    have hwinv_mem : w⁻¹ ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        refine ENNReal.coe_lt_ofReal.mpr ?_
        change ‖w⁻¹‖ < ρ
        rw [norm_inv]
        exact (inv_lt_comm₀ hρ0 ((inv_pos.mpr hρ0).trans hw_bounds.1)).mp hw_bounds.1
      · rw [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
        exact inv_strictAnti₀ ((inv_pos.mpr hρ0).trans hw_bounds.1) hw_bounds.2
    have hsum_inv := hser.hasSum hwinv_mem
    rw [← hG_inv w, ← (Equiv.neg ℤ).hasSum_iff]
    refine hsum_inv.congr_fun fun n ↦ ?_
    simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, smul_eq_mul, inv_zpow,
      ← zpow_neg]
  exact ⟨hmaps, hser, fun n ↦ congr_fun (hser_neg.coeff_unique hser) n⟩

private lemma circleLaurentCoeff_comp_joukowsky_real_and_bound {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    (∀ n : ℤ, (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 n).im = 0) ∧
      ∀ k : ℕ, |(TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 k).re| ≤
        M * ρ ^ (-(k : ℤ)) := by
  obtain ⟨hmaps, hser, hc_even⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky hρ hF_diff
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  set c := TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
  have hG_real : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ((F ∘ Complex.joukowsky) z).im = 0 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
    have hjz : Complex.joukowsky z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [Complex.joukowsky_def, Complex.inv_re, Complex.inv_im, hnsq]
    have hx_mem : z.re ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hz1 ▸ Complex.abs_re_le_norm z)
    simp only [Function.comp_apply, hjz, hF_ext ⟨z.re, hx_mem⟩, Complex.ofReal_im]
  have hc_im : ∀ n : ℤ, (c n).im = 0 := fun n ↦ by
    have h1 := hser.circleLaurentCoeff_eq hinv_lt hone_lt n
    have h2 : TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 n =
        (fun k ↦ starRingEnd ℂ (c k)) n := by
      refine TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere (a := fun k ↦ starRingEnd ℂ (c k))
        zero_lt_one (fun z hz ↦ ?_) ?_ n
      · have hz_ann := TauCeti.sphere_subset_eball_sdiff_closedBall hinv_lt hone_lt hz
        have hsum_z := (hser.hasSum hz_ann).map Complex.conjCLE.toContinuousLinearMap
          Complex.conjCLE.continuous
        have hGz : Complex.conjCLE ((F ∘ Complex.joukowsky) z) = (F ∘ Complex.joukowsky) z :=
          Complex.conj_eq_iff_im.mpr (hG_real z hz)
        have hzinveq : starRingEnd ℂ z = z⁻¹ := by
          rw [mem_sphere_zero_iff_norm] at hz
          have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
          rw [Complex.inv_def, hnsq, inv_one, Complex.ofReal_one, mul_one]
        have hsum_conj : HasSum (fun k : ℤ ↦ (z - 0) ^ (-k) • starRingEnd ℂ (c k))
            ((F ∘ Complex.joukowsky) z) := by
          refine (hGz ▸ hsum_z).congr_fun fun k ↦ ?_
          simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
            sub_zero, smul_eq_mul, map_mul, map_zpow₀, hzinveq, inv_zpow, ← zpow_neg]
        rw [← (Equiv.neg ℤ).hasSum_iff] at hsum_conj
        refine hsum_conj.congr_fun fun k ↦ ?_
        simp only [Function.comp_def, Equiv.neg_apply, neg_neg, hc_even k]
      · refine (hser.summable_norm_mul_zpow hinv_lt hone_lt).congr fun k ↦ ?_
        simp only [Complex.norm_conj]
    exact Complex.conj_eq_iff_im.mp (h2.symm.trans h1)
  have hc_eq_re : ∀ n : ℤ, c n = ((c n).re : ℂ) := fun n ↦
    Complex.ext rfl ((hc_im n).trans (Complex.ofReal_im _).symm)
  have hc_bound : ∀ k : ℕ, |(c k).re| ≤ M * ρ ^ (-(k : ℤ)) := fun k ↦ by
    have hnorm_re : |(c k).re| = ‖c k‖ := by
      nth_rw 2 [hc_eq_re k]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_re]
    have hlim : Filter.Tendsto (fun r : ℝ ↦ M * r ^ (-(k : ℤ))) (𝓝[<] ρ)
        (𝓝 (M * ρ ^ (-(k : ℤ)))) := by
      refine Filter.Tendsto.const_mul M ?_
      exact ((continuousAt_zpow₀ ρ (-(k : ℤ)) (Or.inl hρ0.ne')).tendsto).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
    have hinv_r : ρ⁻¹ < r := hinv_lt.trans hr1
    have hr_lt : ENNReal.ofReal r < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ
    rw [← hser.circleLaurentCoeff_eq hinv_r hr_lt (k : ℤ)]
    exact TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hr1).le
      (fun z hz ↦ hF_bound (Complex.joukowsky z)
        (hmaps (TauCeti.sphere_subset_eball_sdiff_closedBall hinv_r hr_lt hz))) (k : ℤ)
  exact ⟨hc_im, hc_bound⟩

private lemma hasSum_bernsteinChebyshevCoeff_of_summable {ρ : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hser : TauCeti.HasLaurentSeriesOnAnnulus (F ∘ Complex.joukowsky)
      (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1) 0 ρ⁻¹ (ENNReal.ofReal ρ))
    (hc_even : ∀ n : ℤ, TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (-n) =
      TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 n)
    (hc_im : ∀ n : ℤ, (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 n).im = 0)
    (hser_summable : Summable (fun k : ℕ ↦
      bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦
      bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  set c := TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
  have hc_eq_re : ∀ n : ℤ, c n = ((c n).re : ℂ) := fun n ↦
    Complex.ext rfl ((hc_im n).trans (Complex.ofReal_im _).symm)
  have htsum_eq :
      (∑' k : ℕ, bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        f := by
    ext x
    have heval := hser_summable.hasSum.map (ContinuousMap.evalCLM ℝ x)
      (ContinuousMap.evalCLM ℝ x).continuous
    rw [ContinuousMap.evalCLM_apply] at heval
    rw [← heval.tsum_eq]
    have hx_mem : (x.val : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨x.val, x.property, rfl⟩
    rw [← Complex.image_joukowsky_sphere_one] at hx_mem
    obtain ⟨z, hz_sph, hzx⟩ := hx_mem
    have hz_ann := TauCeti.sphere_subset_eball_sdiff_closedBall hinv_lt hone_lt hz_sph
    have hz0 : z ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz_sph).symm ▸ one_ne_zero)
    have hpos := hser.hasSum_laurentPosPart hz_ann.1
    have hneg := hser.hasSum_laurentNegPart hz_ann.2
    have hsplit := hser.eq_laurentPosPart_add_laurentNegPart hz_ann
    have hGz : (F ∘ Complex.joukowsky) z = (f x : ℂ) := by
      simp only [Function.comp_apply, hzx, hF_ext x]
    have hneg' : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else z ^ (-(k : ℤ)) * c k)
        (TauCeti.laurentNegPart c 0 z) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]
      refine hneg.congr_fun fun n ↦ ?_
      have hcast : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := Nat.cast_succ n
      rw [sub_zero, smul_eq_mul, hcast, hc_even ((n : ℤ) + 1)]
    have hcomb := hpos.add hneg'
    rw [← hsplit, hGz] at hcomb
    have hre := hcomb.map Complex.reCLM Complex.reCLM.continuous
    rw [Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine Eq.trans ?_ hre.tsum_eq
    congr 1 with k
    simp only [Function.comp_def, ContinuousMap.evalCLM_apply, smul_apply,
      smul_eq_mul, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Complex.reCLM_apply]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [bernsteinChebyshevCoeff_def, c]
    · simp only [bernsteinChebyshevCoeff_def, hk0, ↓reduceIte, sub_zero, c]
      have hTk : (((T ℝ k).eval x.val : ℝ) : ℂ) = (z ^ (k : ℤ) + z ^ (-(k : ℤ))) / 2 := by
        rw [complex_ofReal_eval_T, ← hzx, Complex.eval_chebyshevT_joukowsky hz0]
      have hterm : z ^ k * c k + z ^ (-(k : ℤ)) * c k =
          ((2 * (c k).re * (T ℝ k).eval x.val : ℝ) : ℂ) := by
        let ckR : ℝ := (c k).re
        have hck : c k = (ckR : ℂ) := hc_eq_re k
        calc z ^ k * c k + z ^ (-(k : ℤ)) * c k
            = (z ^ (k : ℤ) + z ^ (-(k : ℤ))) * (ckR : ℂ) := by
                rw [hck, ← zpow_natCast z k]; ring
          _ = 2 * (ckR : ℂ) * (((T ℝ k).eval x.val : ℝ) : ℂ) := by
                rw [hTk]; ring
          _ = ((2 * ckR * (T ℝ k).eval x.val : ℝ) : ℂ) := by push_cast; ring
      rw [hterm, Complex.ofReal_re]
  exact htsum_eq ▸ hser_summable.hasSum

private lemma bernsteinChebyshevCoeff_core {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |bernsteinChebyshevCoeff F 0| ≤ M ∧
      (∀ k : ℕ, 1 ≤ k → |bernsteinChebyshevCoeff F k| ≤ 2 * M * ρ ^ (-(k : ℤ))) ∧
      HasSum (fun k : ℕ ↦
        bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f := by
  obtain ⟨-, hser, hc_even⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky hρ hF_diff
  obtain ⟨hc_im, hc_bound⟩ :=
    circleLaurentCoeff_comp_joukowsky_real_and_bound hρ f hF_diff hF_ext hF_bound
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  set c := TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
  have ha0 : |bernsteinChebyshevCoeff F 0| ≤ M := by
    simpa [bernsteinChebyshevCoeff_def, c] using hc_bound 0
  have hak : ∀ k : ℕ, 1 ≤ k → |bernsteinChebyshevCoeff F k| ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
    intro k hk
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    calc |bernsteinChebyshevCoeff F k|
        = 2 * |(c k).re| := by simp [bernsteinChebyshevCoeff_def, hk0, abs_mul, c]
      _ ≤ 2 * (M * ρ ^ (-(k : ℤ))) := by gcongr; exact hc_bound k
      _ = 2 * M * ρ ^ (-(k : ℤ)) := by ring
  have hmaj_summable : Summable (fun k : ℕ ↦ 2 * M * (ρ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left (2 * M)
  have hser_summable : Summable (fun k : ℕ ↦
      bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
    refine Summable.of_norm_bounded hmaj_summable fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |bernsteinChebyshevCoeff F k| * ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
        ≤ |bernsteinChebyshevCoeff F k| * 1 := by
            gcongr; exact norm_T_toContinuousMapOn_le_one k
      _ = |bernsteinChebyshevCoeff F k| := mul_one _
      _ ≤ 2 * M * (ρ⁻¹) ^ k := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp only [pow_zero, mul_one]
            linarith
          · simpa [zpow_neg, zpow_natCast, inv_pow] using hak k (Nat.one_le_iff_ne_zero.mpr hk0)
  exact ⟨ha0, hak,
    hasSum_bernsteinChebyshevCoeff_of_summable hρ f hF_ext hser hc_even hc_im hser_summable⟩

/-- Cauchy bound $|a_0| \le M$ on the zeroth Chebyshev coefficient for a function $F$ holomorphic
and bounded by $M$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem abs_bernsteinChebyshevCoeff_zero_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |bernsteinChebyshevCoeff F 0| ≤ M :=
  (bernsteinChebyshevCoeff_core hρ f hF_diff hF_ext hF_bound).1

/-- Cauchy exponential decay $|a_k| \le 2M\rho^{-k}$ ($k \ge 1$) on Chebyshev coefficients for a
function $F$ holomorphic and bounded by $M$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem abs_bernsteinChebyshevCoeff_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    |bernsteinChebyshevCoeff F k| ≤ 2 * M * ρ ^ (-(k : ℤ)) :=
  (bernsteinChebyshevCoeff_core hρ f hF_diff hF_ext hF_bound).2.1 k hk

/-- Uniform convergence on $[-1, 1]$ (in the Banach space `C(Set.Icc (-1 : ℝ) 1, ℝ)`) of the
Chebyshev series $\sum_{k=0}^\infty a_k T_k|_{[-1, 1]}$ to $f$ when $f$ extends holomorphically to
`Complex.bernsteinEllipse ρ` ($\rho > 1$) with $|F| \le M$. -/
theorem hasSum_bernsteinChebyshevCoeff {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    HasSum (fun k : ℕ ↦
      bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f :=
  (bernsteinChebyshevCoeff_core hρ f hF_diff hF_ext hF_bound).2.2

/-- **Bernstein-ellipse Chebyshev series expansion**: every $f \in C([-1, 1], \mathbb{R})$ admitting
a holomorphic extension $F : \mathcal{E}_\rho \to \mathbb{C}$ ($\rho > 1$) bounded in modulus by $M$
expands in a uniformly convergent Chebyshev series $\sum_{k=0}^\infty a_k T_k$ on $[-1, 1]$ with
$|a_0| \le M$ and $|a_k| \le 2M\rho^{-k}$ for all $k \ge 1$. -/
theorem exists_chebyshevSeries_of_differentiableOn_bernsteinEllipse {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    ∃ a : ℕ → ℝ, |a 0| ≤ M ∧ (∀ k : ℕ, 1 ≤ k → |a k| ≤ 2 * M * ρ ^ (-(k : ℤ))) ∧
      HasSum (fun k : ℕ ↦ a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f :=
  ⟨bernsteinChebyshevCoeff F, bernsteinChebyshevCoeff_core hρ f hF_diff hF_ext hF_bound⟩

private lemma hasSum_geometric_tail_bernstein {ρ : ℝ} (hρ : 1 < ρ) (C : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ ↦ C * ρ ^ (-((m + (n + 1) : ℕ) : ℤ)))
      (C * ρ ^ (-(n : ℤ)) / (ρ - 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left
    (C * (ρ⁻¹) ^ (n + 1))
  have hrhs : C * (ρ⁻¹) ^ (n + 1) * (1 - ρ⁻¹)⁻¹ = C * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
    have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ.ne'
    have h1inv : 1 - ρ⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
    rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]
    field_simp
  rw [hrhs] at hgeom
  refine hgeom.congr_fun fun m ↦ ?_
  rw [zpow_neg, zpow_natCast, inv_pow, pow_add]
  ring

/-- **Truncated Chebyshev projection rate on Bernstein ellipses**: if $f \in C([-1, 1], \mathbb{R})$
extends holomorphically to `Complex.bernsteinEllipse ρ` ($\rho > 1$) with $|F| \le M$, then for
every $n \in \mathbb{N}$ the degree-$n$ Chebyshev partial sum $P_n f$ satisfies
$\|f - (P_n f)|_{[-1, 1]}\|_\infty \le 2M\rho^{-n} / (\rho - 1)$. -/
theorem norm_sub_bernsteinChebyshevPartialSum_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (n : ℕ) :
    ‖f - (bernsteinChebyshevPartialSum F n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
      2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  obtain ⟨-, hak, hsum⟩ := bernsteinChebyshevCoeff_core hρ f hF_diff hF_ext hF_bound
  rw [toContinuousMapOn_bernsteinChebyshevPartialSum]
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr hsum
  refine htail.norm_le_of_bounded (hasSum_geometric_tail_bernstein hρ (2 * M) n) fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |bernsteinChebyshevCoeff F (m + (n + 1))| *
        ‖(T ℝ (m + (n + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
      ≤ |bernsteinChebyshevCoeff F (m + (n + 1))| * 1 := by
          gcongr; exact norm_T_toContinuousMapOn_le_one _
    _ = |bernsteinChebyshevCoeff F (m + (n + 1))| := mul_one _
    _ ≤ 2 * M * ρ ^ (-((m + (n + 1) : ℕ) : ℤ)) := hak (m + (n + 1)) (by omega)

/-- **Best uniform polynomial approximation rate on Bernstein ellipses**: under the hypotheses of
`norm_sub_bernsteinChebyshevPartialSum_le`, the degree-$n$ best uniform error $E_n(f)$ on $[-1, 1]$
is bounded by $\|f - (P_n f)|_{[-1, 1]}\|_\infty \le 2M\rho^{-n} / (\rho - 1)$. -/
theorem bestUniformError_le_of_differentiableOn_bernsteinEllipse {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (n : ℕ) :
    Polynomial.bestUniformError (-1) 1 n f ≤ 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) :=
  (Polynomial.bestUniformError_le_of_mem_degreeLE f
    (bernsteinChebyshevPartialSum_mem_degreeLE F n)).trans
    (norm_sub_bernsteinChebyshevPartialSum_le hρ f hF_diff hF_ext hF_bound n)

private lemma norm_sub_nodal_of_aliasing_bound {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M)
    {n : ℕ} (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hL_repro : ∀ {p : ℝ[X]}, p ∈ Polynomial.degreeLE ℝ n →
      L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    (hL_alias : ∀ k : ℕ, ‖L ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖ ≤ 1) :
    ‖f - L f‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  obtain ⟨-, hak, hsum⟩ := bernsteinChebyshevCoeff_core hρ f hF_diff hF_ext hF_bound
  let Op : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ContinuousLinearMap.id ℝ _ - L
  have hsum_op := hsum.map Op Op.continuous
  have hvanish : ∑ k ∈ Finset.range (n + 1),
      Op (bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0 := by
    rw [← map_sum, ← toContinuousMapOn_bernsteinChebyshevPartialSum]
    simp only [Op, sub_apply, ContinuousLinearMap.id_apply,
      hL_repro (bernsteinChebyshevPartialSum_mem_degreeLE F n), sub_self]
  have htail : HasSum (fun m : ℕ ↦
      Op (bernsteinChebyshevCoeff F (m + (n + 1)) •
        (T ℝ (m + (n + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) (f - L f) := by
    have ht := (hasSum_nat_add_iff' (n + 1)).mpr hsum_op
    simp only [Function.comp_def] at ht
    rw [hvanish, sub_zero] at ht
    simpa only [Op, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
      using ht
  refine htail.norm_le_of_bounded (hasSum_geometric_tail_bernstein hρ (4 * M) n) fun m ↦ ?_
  set k := m + (n + 1)
  have hop_k : Op (bernsteinChebyshevCoeff F k • (T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      bernsteinChebyshevCoeff F k •
        ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          L ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) := by
    simp only [Op, map_smul, sub_apply, ContinuousLinearMap.id_apply]
  rw [hop_k, norm_smul, Real.norm_eq_abs]
  have hnorm_diff : ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
      L ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖ ≤ 2 := by
    calc ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
            L ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖
        ≤ ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ +
            ‖L ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_T_toContinuousMapOn_le_one k) (hL_alias k)
      _ = 2 := by norm_num
  calc |bernsteinChebyshevCoeff F k| *
        ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          L ((T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖
      ≤ (2 * M * ρ ^ (-(k : ℤ))) * 2 :=
          mul_le_mul (hak k (by omega)) hnorm_diff (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two hM_nonneg) (zpow_nonneg hρ0.le _))
    _ = 4 * M * ρ ^ (-(k : ℤ)) := by ring

/-- **First-kind Chebyshev interpolation rate on Bernstein ellipses**: if
$f \in C([-1, 1], \mathbb{R})$ extends holomorphically to `Complex.bernsteinEllipse ρ` ($\rho > 1$)
with $|F| \le M$, then for every $n \in \mathbb{N}$,
$\|f - L_n^{\mathrm{Cheb}} f\|_\infty \le 4M\rho^{-n} / (\rho - 1)$. -/
theorem norm_sub_chebyshevZeroProjector_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (n : ℕ) :
    ‖f - chebyshevZeroProjector n f‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) :=
  norm_sub_nodal_of_aliasing_bound hρ f hF_diff hF_ext hF_bound (chebyshevZeroProjector n)
    (chebyshevZeroProjector_toContinuousMapOn n) (norm_chebyshevZeroProjector_T_le_one n)

/-- **Clenshaw-Curtis (Chebyshev-Lobatto) interpolation rate on Bernstein ellipses**: if
$f \in C([-1, 1], \mathbb{R})$ extends holomorphically to `Complex.bernsteinEllipse ρ` ($\rho > 1$)
with $|F| \le M$, then for every $n \ge 1$,
$\|f - L_n^{\mathrm{CC}} f\|_\infty \le 4M\rho^{-n} / (\rho - 1)$. -/
theorem norm_sub_clenshawCurtisProjector_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖f - clenshawCurtisProjector n f‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) :=
  norm_sub_nodal_of_aliasing_bound hρ f hF_diff hF_ext hF_bound (clenshawCurtisProjector n)
    (clenshawCurtisProjector_toContinuousMapOn n) (norm_clenshawCurtisProjector_T_le_one hn)

/-! ### Clenshaw-Curtis exactness, Chebyshev moments, and quadrature convergence rate -/

/-- **Polynomial exactness of Clenshaw-Curtis quadrature**: for every $n \in \mathbb{N}$ and every
polynomial $p \in \mathcal{P}_n$, `clenshawCurtisQuadrature n` integrates $p$ exactly over
$[-1, 1]$. -/
theorem clenshawCurtisQuadrature_toContinuousMapOn (n : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    clenshawCurtisQuadrature n (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      ∫ x in (-1 : ℝ)..1, p.eval x := by
  rw [clenshawCurtisQuadrature_def, clenshawCurtisProjector_toContinuousMapOn n hp]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx]
  rfl

/-- Exact zeroth Chebyshev moment $\int_{-1}^1 T_0(x)\,dx = 2$. -/
theorem integral_eval_T_zero :
    ∫ x in (-1 : ℝ)..1, (T ℝ 0).eval x = 2 := by
  simp
  norm_num

/-- Odd Chebyshev moments vanish on $[-1, 1]$: $\int_{-1}^1 T_{2m+1}(x)\,dx = 0$ for all
$m \in \mathbb{N}$. -/
theorem integral_eval_T_odd (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (2 * (m : ℤ) + 1)).eval x = 0 := by
  have hodd : ∀ x : ℝ, (T ℝ (2 * (m : ℤ) + 1)).eval (-x) = -(T ℝ (2 * (m : ℤ) + 1)).eval x := by
    intro x
    rw [T_eval_neg, Int.negOnePow_odd _ ⟨m, rfl⟩]
    simp
  have hsym := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ ↦ (T ℝ (2 * (m : ℤ) + 1)).eval x) (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hsym
  linarith

/-- Exact positive even Chebyshev moments on $[-1, 1]$: for every integer $m \ge 1$,
$\int_{-1}^1 T_{2m}(x)\,dx = -2 / (4m^2 - 1)$. -/
theorem integral_eval_T_even {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (2 * (m : ℤ))).eval x = (-2 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
  let k : ℤ := 2 * m
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hk1 : (k + 1 : ℝ) ≠ 0 := by dsimp [k]; push_cast; linarith
  have hk_1 : (k - 1 : ℝ) ≠ 0 := by dsimp [k]; push_cast; linarith
  let P : ℝ[X] := Polynomial.C (2 * (k + 1 : ℝ))⁻¹ * T ℝ (k + 1) -
      Polynomial.C (2 * (k - 1 : ℝ))⁻¹ * T ℝ (k - 1)
  have hP_deriv : P.derivative = T ℝ k := by
    dsimp [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      T_derivative_eq_U, T_derivative_eq_U]
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k - 1 - 1 = k - 2 := by omega
    rw [hsub1, hsub2]
    have h2T := two_mul_T_eq_U_sub_U ℝ (k - 2)
    have hsub3 : k - 2 + 2 = k := by omega
    rw [hsub3] at h2T
    ext j
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_intCast_mul]
    have h2T_j := congr_arg (fun q : ℝ[X] ↦ q.coeff j) h2T
    simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul] at h2T_j
    push_cast
    rw [inv_mul_eq_div, inv_mul_eq_div, div_sub_div _ _ (mul_ne_zero two_ne_zero hk1)
      (mul_ne_zero two_ne_zero hk_1), div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hk1)
      (mul_ne_zero two_ne_zero hk_1))]
    linear_combination 2 * (k + 1 : ℝ) * (k - 1 : ℝ) * h2T_j.symm
  have hftc : ∫ x in (-1 : ℝ)..1, (T ℝ k).eval x = P.eval 1 - P.eval (-1) := by
    rw [← hP_deriv]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ P.hasDerivAt x) (P.derivative.continuous.intervalIntegrable _ _)
  rw [hftc]
  have hodd1 : Odd (k + 1) := ⟨m, by omega⟩
  have hodd2 : Odd (k - 1) := ⟨m - 1, by omega⟩
  simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, T_eval_one,
    T_eval_neg_one, Int.negOnePow_odd _ hodd1, Int.negOnePow_odd _ hodd2, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one]
  dsimp [k]
  push_cast
  have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
  have h2 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  calc
    (2 * (2 * (m : ℝ) + 1))⁻¹ * 1 - (2 * (2 * (m : ℝ) - 1))⁻¹ * 1 -
        ((2 * (2 * (m : ℝ) + 1))⁻¹ * -1 - (2 * (2 * (m : ℝ) - 1))⁻¹ * -1)
      = (2 * (m : ℝ) + 1)⁻¹ - (2 * (m : ℝ) - 1)⁻¹ := by field_simp; ring
    _ = ((2 * (m : ℝ) - 1) - (2 * (m : ℝ) + 1)) / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1)) := by
        rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h1 h2]; ring
    _ = (-2 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by congr 1 <;> ring

/-- **Clenshaw-Curtis quadrature convergence rate on Bernstein ellipses**: if
$f \in C([-1, 1], \mathbb{R})$ extends holomorphically to `Complex.bernsteinEllipse ρ` ($\rho > 1$)
with $|F| \le M$, then for every $n \ge 1$,
$\left|\int_{-1}^1 f(x)\,dx - Q_n^{\mathrm{CC}}(f)\right| \le 8M\rho^{-n} / (\rho - 1)$. -/
theorem abs_integral_sub_clenshawCurtisQuadrature_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.val : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ x in (-1 : ℝ)..1, f (Set.projIcc (-1) 1 (by norm_num) x)) -
        clenshawCurtisQuadrature n f| ≤
      8 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hcont_f : Continuous (fun x : ℝ ↦ f (Set.projIcc (-1) 1 (by norm_num) x)) :=
    f.continuous.comp continuous_projIcc
  have hcont_L : Continuous (fun x : ℝ ↦
      clenshawCurtisProjector n f (Set.projIcc (-1) 1 (by norm_num) x)) :=
    (clenshawCurtisProjector n f).continuous.comp continuous_projIcc
  rw [clenshawCurtisQuadrature_def,
    ← intervalIntegral.integral_sub (hcont_f.intervalIntegrable _ _)
      (hcont_L.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have hpt : ∀ x ∈ Set.uIoc (-1 : ℝ) 1,
      ‖f (Set.projIcc (-1) 1 (by norm_num) x) -
          clenshawCurtisProjector n f (Set.projIcc (-1) 1 (by norm_num) x)‖ ≤
        ‖f - clenshawCurtisProjector n f‖ := fun x _ ↦
    ContinuousMap.norm_coe_le_norm (f - clenshawCurtisProjector n f)
      (Set.projIcc (-1) 1 (by norm_num) x)
  calc ‖∫ x in (-1 : ℝ)..1, (f (Set.projIcc (-1) 1 (by norm_num) x) -
          clenshawCurtisProjector n f (Set.projIcc (-1) 1 (by norm_num) x))‖
      ≤ ‖f - clenshawCurtisProjector n f‖ * |(1 : ℝ) - (-1)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = 2 * ‖f - clenshawCurtisProjector n f‖ := by norm_num; ring
    _ ≤ 2 * (4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)) := by
          gcongr
          exact norm_sub_clenshawCurtisProjector_le hρ f hF_diff hF_ext hF_bound hn
    _ = 8 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by ring

end Polynomial.Chebyshev

end
