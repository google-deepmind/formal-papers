module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# First-Kind Chebyshev-Zero Lagrange Basis, Rivlin's Lebesgue Constant Bound, and Nodal Stability

This module establishes the closed trigonometric and Dirichlet-cotangent representations of the
Lagrange cardinal basis at the $(n + 1)$ first-kind Chebyshev zeros on $[-1, 1]$, proves endpoint
attainment of the Lebesgue function at $x = 1$ together with Rivlin's sharp two-sided bounds
$\frac{2}{\pi} \log(n + 1) \le \Lambda_n^{\mathrm{Cheb}} \le \frac{2}{\pi} \log(n + 1) + 1$ for
all $n \in \mathbb{N}$, deduces unbounded operator-norm growth and a Banach-Steinhaus continuous
divergence witness, and proves the sharp discrete Gauss-Chebyshev uniform-to-nodal-$\ell^2$
inequality for degree-$n$ polynomials.

## Main declarations

* `Polynomial.Chebyshev.mul_eval_basis_chebyshevZeroNode_cos`: closed trigonometric formula for
  $(\cos \theta - x_j) \ell_j(\cos \theta)$ at the first-kind Chebyshev zeros.
* `Polynomial.Chebyshev.chebyshevZeroDirichletKernel`,
  `Polynomial.Chebyshev.eval_basis_chebyshevZeroNode_cos`: continuous $2\pi$-periodic
  Dirichlet-cotangent kernel and the cotangent-pair decomposition of $\ell_j(\cos \theta)$.
* `Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_zero`,
  `Polynomial.Chebyshev.lebesgueFunction_chebyshevZeroNode_one`,
  `Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one`: degree-$0$
  sharpness $\Lambda_0^{\mathrm{Cheb}} = 1$, explicit cotangent sum at $x = 1$, and global maximum
  attainment $\Lambda_n^{\mathrm{Cheb}} = \Lambda_n^{\mathrm{Cheb}}(1)$.
* `Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_le`,
  `Polynomial.Chebyshev.norm_chebyshevZeroProjector_le`: Rivlin's sharp upper bound
  $\Lambda_n^{\mathrm{Cheb}} = \|L_n^{\mathrm{Cheb}}\| \le \frac{2}{\pi} \log(n + 1) + 1$.
* `Polynomial.Chebyshev.log_le_lebesgueConstant_chebyshevZeroNode`,
  `Polynomial.Chebyshev.log_le_norm_chebyshevZeroProjector`,
  `Polynomial.Chebyshev.tendsto_norm_chebyshevZeroProjector_atTop`,
  `Polynomial.Chebyshev.exists_not_tendsto_chebyshevZeroProjector`: matching logarithmic lower
  bound $\frac{2}{\pi} \log(n + 1) \le \Lambda_n^{\mathrm{Cheb}}$, unbounded operator norm, and
  Banach-Steinhaus continuous non-convergence witness.
* `Polynomial.Chebyshev.sum_eval_T_mul_eval_T_chebyshevZeroNode`,
  `Polynomial.Chebyshev.sq_eval_le_sum_sq_chebyshevZeroNode`,
  `Polynomial.Chebyshev.abs_eval_le_of_natDegree_le_chebyshevZeroNode`,
  `Polynomial.Chebyshev.norm_chebyshevZeroProjector_le_sqrt_sum_sq`: discrete Chebyshev
  orthogonality and the sharp uniform-to-nodal-$\ell^2$ inequality on $[-1, 1]$.

## References

* Zewen Shen, Kirill Serkh, *Rapid evaluation of Newtonian potentials on planar domains*,
  arXiv:2208.10443 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Trigonometric and Dirichlet-cotangent formulas for the Chebyshev-zero Lagrange basis -/

/-- Closed trigonometric identity for the first-kind Chebyshev-zero Lagrange cardinal basis:
for every $n \in \mathbb{N}$, $j \in \{0, \dots, n\}$, and $\theta \in \mathbb{R}$, setting
$\varphi_j = \frac{(2j + 1)\pi}{2(n + 1)}$, one has
$(\cos \theta - x_j)\,\ell_j(\cos \theta) =
  \frac{(-1)^j \cos((n + 1)\theta) \sin \varphi_j}{n + 1}$. -/
theorem mul_eval_basis_chebyshevZeroNode_cos (n : ℕ) (j : Fin (n + 1)) (θ : ℝ) :
    (Real.cos θ - chebyshevZeroNode n j) *
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ) =
      (-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) *
        Real.sin ((2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))) / (n + 1 : ℝ) := by
  have hm_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  set φj : ℝ := (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))
  have hφj_lt : φj < Real.pi := by
    dsimp only [φj]; rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
    have hj_le : (j.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hsin_pos : 0 < Real.sin φj := Real.sin_pos_of_pos_of_lt_pi (by positivity) hφj_lt
  set P : ℝ[X] := T ℝ (n + 1)
  have hP_cos : ∀ φ : ℝ, P.eval (Real.cos φ) = Real.cos ((n + 1 : ℝ) * φ) := fun φ ↦ by
    dsimp only [P]; rw [T_real_cos]; congr 1; push_cast; ring
  have hP_node : ∀ i : Fin (n + 1), P.eval (chebyshevZeroNode n i) = 0 :=
    eval_T_chebyshevZeroNode n
  set Q : ℝ[X] := P /ₘ (Polynomial.X - Polynomial.C (chebyshevZeroNode n j))
  have hPQ : (Polynomial.X - Polynomial.C (chebyshevZeroNode n j)) * Q = P :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hP_node j)
  have hP_deg : P.natDegree = n + 1 := by
    dsimp only [P]
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, natDegree_T,
      Int.natAbs_natCast]
  have hQ_deg : Q.natDegree ≤ n := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (chebyshevZeroNode n j)) hQ0
      rw [hPQ, Polynomial.natDegree_X_sub_C, hP_deg] at hm; omega
  have hP_deriv_cos : ∀ φ : ℝ,
      P.derivative.eval (Real.cos φ) * Real.sin φ =
        (n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * φ) := fun φ ↦ by
    have hd1 := (P.hasDerivAt (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos ((n + 1 : ℝ) * s))
        (-Real.sin ((n + 1 : ℝ) * φ) * ((n + 1 : ℝ) * 1)) φ :=
      ((hasDerivAt_id' φ).const_mul (n + 1 : ℝ)).cos
    linarith [(hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hP_cos s).symm)).unique hd2]
  have hQ_val : Q.eval (chebyshevZeroNode n j) =
      (-1 : ℝ) ^ j.val * (n + 1 : ℝ) / Real.sin φj := by
    have hQP : Q.eval (chebyshevZeroNode n j) = P.derivative.eval (chebyshevZeroNode n j) := by
      rw [show P.derivative = Q + (Polynomial.X - Polynomial.C (chebyshevZeroNode n j)) *
        Q.derivative by rw [← hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]]; simp
    rw [hQP, chebyshevZeroNode_def]
    change P.derivative.eval (Real.cos φj) = _
    have hid := hP_deriv_cos φj
    rw [show (n + 1 : ℝ) * φj = Real.pi / 2 + ((j.val : ℤ) : ℝ) * Real.pi by
          dsimp only [φj]; push_cast; field_simp [hm_ne]; ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, zpow_natCast] at hid
    rw [eq_div_iff hsin_pos.ne']; linarith
  set s : ℝ := (-1 : ℝ) ^ j.val * Real.sin φj / (n + 1 : ℝ)
  have hQ_basis : s • Q = Lagrange.basis Finset.univ (chebyshevZeroNode n) j := by
    have hinj := (injective_chebyshevZeroNode n).injOn (s := (Finset.univ : Finset (Fin (n + 1))))
    have hd1 : (s • Q).degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_smul_le s Q).trans_lt
        (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
    have hd2 : (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).degree <
        ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hd1 hd2 fun i _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ i), hQ_val]
      dsimp only [s]; field_simp [hm_ne, hsin_pos.ne']
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
      have hev := congr_arg (Polynomial.eval (chebyshevZeroNode n i)) hPQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hP_node i] at hev
      rw [(mul_eq_zero.mp hev).resolve_left
        (sub_ne_zero.mpr ((injective_chebyshevZeroNode n).ne hij)), mul_zero]
  have hevPQ := congr_arg (Polynomial.eval (Real.cos θ)) hPQ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hP_cos] at hevPQ
  rw [← hQ_basis, Polynomial.eval_smul, smul_eq_mul,
    show (Real.cos θ - chebyshevZeroNode n j) * (s * Q.eval (Real.cos θ)) =
      s * ((Real.cos θ - chebyshevZeroNode n j) * Q.eval (Real.cos θ)) by ring, hevPQ]
  dsimp only [s]; ring

/-- The continuous $2\pi$-periodic Dirichlet-cotangent kernel associated with first-kind Chebyshev
interpolation of order $m$: for $m \ge 1$, it equals
$\frac{\sin(m u) \cot(u / 2)}{2 m}$ whenever $\sin(u / 2) \ne 0$ and $1$ when $\sin(u / 2) = 0$
(and identically $0$ when $m = 0$). -/
@[expose]
noncomputable def chebyshevZeroDirichletKernel (m : ℕ) (u : ℝ) : ℝ :=
  if m = 0 then 0
  else if Real.sin (u / 2) = 0 then 1
  else Real.sin ((m : ℝ) * u) * (Real.cos (u / 2) / Real.sin (u / 2)) / (2 * (m : ℝ))

/-- Explicit piecewise definition of `Polynomial.Chebyshev.chebyshevZeroDirichletKernel`. -/
theorem chebyshevZeroDirichletKernel_def (m : ℕ) (u : ℝ) :
    chebyshevZeroDirichletKernel m u =
      if m = 0 then 0
      else if Real.sin (u / 2) = 0 then 1
      else Real.sin ((m : ℝ) * u) * (Real.cos (u / 2) / Real.sin (u / 2)) / (2 * (m : ℝ)) :=
  rfl

@[simp, grind =]
theorem chebyshevZeroDirichletKernel_zero_left (u : ℝ) :
    chebyshevZeroDirichletKernel 0 u = 0 := by
  simp [chebyshevZeroDirichletKernel_def]

/-- For $m \ge 1$ and $\sin(u / 2) = 0$, `chebyshevZeroDirichletKernel m u = 1`. -/
theorem chebyshevZeroDirichletKernel_of_sin_half_eq_zero {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : Real.sin (u / 2) = 0) :
    chebyshevZeroDirichletKernel m u = 1 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  simp [chebyshevZeroDirichletKernel_def, hm0, hu]

/-- Whenever $\sin(u / 2) \ne 0$, `chebyshevZeroDirichletKernel m u` is given by the cotangent
formula $\sin(m u) (\cos(u / 2) / \sin(u / 2)) / (2 m)$. -/
theorem chebyshevZeroDirichletKernel_of_sin_half_ne_zero (m : ℕ) {u : ℝ}
    (hu : Real.sin (u / 2) ≠ 0) :
    chebyshevZeroDirichletKernel m u =
      Real.sin ((m : ℝ) * u) * (Real.cos (u / 2) / Real.sin (u / 2)) / (2 * (m : ℝ)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [chebyshevZeroDirichletKernel_def]
  · simp [chebyshevZeroDirichletKernel_def, hm0, hu]

/-- Positive witness: at $u = 0$, `chebyshevZeroDirichletKernel m 0 = 1` for every $m \ge 1$. -/
@[simp, grind =]
theorem chebyshevZeroDirichletKernel_zero_right {m : ℕ} (hm : 1 ≤ m) :
    chebyshevZeroDirichletKernel m 0 = 1 :=
  chebyshevZeroDirichletKernel_of_sin_half_eq_zero hm (by simp)

/-- Vanishing witness: at $u = \pi$, `chebyshevZeroDirichletKernel m Real.pi = 0` for all $m$. -/
@[simp, grind =]
theorem chebyshevZeroDirichletKernel_pi (m : ℕ) :
    chebyshevZeroDirichletKernel m Real.pi = 0 := by
  rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero m (by simp)]; simp

private lemma chebyshevZeroDirichletKernel_eq_sum_cos (m : ℕ) (u : ℝ) :
    chebyshevZeroDirichletKernel m u =
      (∑ r ∈ Finset.range m,
        (Real.cos ((r : ℝ) * u) + Real.cos (((r + 1 : ℕ) : ℝ) * u))) / (2 * (m : ℝ)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  by_cases hsin : Real.sin (u / 2) = 0
  · rw [chebyshevZeroDirichletKernel_of_sin_half_eq_zero (Nat.one_le_iff_ne_zero.mpr hm0) hsin]
    have hcos_u : Real.cos u = 1 := by
      rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul', Real.cos_sq', hsin]; ring
    have hsin_u : Real.sin u = 0 := by
      rw [show u = 2 * (u / 2) by ring, Real.sin_two_mul, hsin]; ring
    have hcos_mul : ∀ r : ℕ, Real.cos ((r : ℝ) * u) = 1 ∧ Real.sin ((r : ℝ) * u) = 0 := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [show ((r + 1 : ℕ) : ℝ) * u = (r : ℝ) * u + u by push_cast; ring,
          Real.cos_add, Real.sin_add, ih.1, ih.2, hcos_u, hsin_u]
        constructor <;> ring
    have hsum : ∑ r ∈ Finset.range m,
        (Real.cos ((r : ℝ) * u) + Real.cos (((r + 1 : ℕ) : ℝ) * u)) = 2 * (m : ℝ) := by
      trans ∑ _r ∈ Finset.range m, (2 : ℝ)
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [(hcos_mul r).1, (hcos_mul (r + 1)).1]; norm_num
      · simp [mul_comm]
    rw [hsum, div_self (by positivity)]
  · rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero m hsin]
    have htel : (∑ r ∈ Finset.range m,
          (Real.cos ((r : ℝ) * u) + Real.cos (((r + 1 : ℕ) : ℝ) * u))) * Real.sin (u / 2) =
        Real.sin ((m : ℝ) * u) * Real.cos (u / 2) := by
      rw [Finset.sum_mul]
      have hterm : ∀ r : ℕ,
          (Real.cos ((r : ℝ) * u) + Real.cos (((r + 1 : ℕ) : ℝ) * u)) * Real.sin (u / 2) =
            (Real.sin (((r + 1 : ℕ) : ℝ) * u) - Real.sin ((r : ℝ) * u)) * Real.cos (u / 2) := by
        intro r
        set x : ℝ := (r : ℝ) * u
        set y : ℝ := u / 2
        rw [show ((r + 1 : ℕ) : ℝ) * u = x + 2 * y by dsimp only [x, y]; push_cast; ring,
          Real.cos_add, Real.sin_add, Real.cos_two_mul', Real.sin_two_mul]
        ring_nf
        rw [show Real.cos y ^ 3 = Real.cos y ^ 2 * Real.cos y by ring, Real.cos_sq' y]
        ring
      simp_rw [hterm, ← Finset.sum_mul,
        Finset.sum_range_sub (fun r : ℕ ↦ Real.sin ((r : ℝ) * u))]
      simp
    rw [div_eq_div_iff (by positivity) (by positivity)]
    apply mul_right_cancel₀ hsin
    calc Real.sin ((m : ℝ) * u) * (Real.cos (u / 2) / Real.sin (u / 2)) * (2 * (m : ℝ)) *
          Real.sin (u / 2)
        = Real.sin ((m : ℝ) * u) * Real.cos (u / 2) * (2 * (m : ℝ)) := by
            field_simp [hsin]
      _ = (∑ r ∈ Finset.range m,
            (Real.cos ((r : ℝ) * u) + Real.cos (((r + 1 : ℕ) : ℝ) * u))) *
            (2 * (m : ℝ)) * Real.sin (u / 2) := by linear_combination -(2 * (m : ℝ)) * htel

/-- For every $m \in \mathbb{N}$, `chebyshevZeroDirichletKernel m` is continuous on $\mathbb{R}$. -/
theorem continuous_chebyshevZeroDirichletKernel (m : ℕ) :
    Continuous (chebyshevZeroDirichletKernel m) := by
  have h : chebyshevZeroDirichletKernel m = fun u ↦
      (∑ r ∈ Finset.range m,
        (Real.cos ((r : ℝ) * u) + Real.cos (((r + 1 : ℕ) : ℝ) * u))) / (2 * (m : ℝ)) := by
    ext u; exact chebyshevZeroDirichletKernel_eq_sum_cos m u
  rw [h]; fun_prop

/-- For every $m \in \mathbb{N}$, `chebyshevZeroDirichletKernel m` is $2\pi$-periodic. -/
theorem periodic_chebyshevZeroDirichletKernel (m : ℕ) :
    Function.Periodic (chebyshevZeroDirichletKernel m) (2 * Real.pi) := by
  intro u
  rw [chebyshevZeroDirichletKernel_eq_sum_cos, chebyshevZeroDirichletKernel_eq_sum_cos]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc : ∀ k : ℕ, Real.cos ((k : ℝ) * (u + 2 * Real.pi)) = Real.cos ((k : ℝ) * u) := fun k ↦ by
    rw [show (k : ℝ) * (u + 2 * Real.pi) = (k : ℝ) * u + k * (2 * Real.pi) by ring]
    exact Real.cos_periodic.nat_mul k ((k : ℝ) * u)
  rw [hc r, hc (r + 1)]

/-- `chebyshevZeroDirichletKernel m` is an even function of $u \in \mathbb{R}$. -/
@[simp, grind =]
theorem chebyshevZeroDirichletKernel_neg (m : ℕ) (u : ℝ) :
    chebyshevZeroDirichletKernel m (-u) = chebyshevZeroDirichletKernel m u := by
  rw [chebyshevZeroDirichletKernel_eq_sum_cos, chebyshevZeroDirichletKernel_eq_sum_cos]
  simp_rw [mul_neg, Real.cos_neg]

/-- **Cotangent-pair representation of the first-kind Chebyshev-zero Lagrange basis**:
for every $n \in \mathbb{N}$, $j \in \{0, \dots, n\}$, and $\theta \in \mathbb{R}$, setting
$\varphi_j = \frac{(2j + 1)\pi}{2(n + 1)}$,
$\ell_j(\cos \theta) = K_{n+1}(\theta + \varphi_j) + K_{n+1}(\theta - \varphi_j)$. -/
theorem eval_basis_chebyshevZeroNode_cos (n : ℕ) (j : Fin (n + 1)) (θ : ℝ) :
    (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ) =
      chebyshevZeroDirichletKernel (n + 1)
          (θ + (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))) +
        chebyshevZeroDirichletKernel (n + 1)
          (θ - (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))) := by
  have hm_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  set φj : ℝ := (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))
  have hφj_lt : φj < Real.pi := by
    dsimp only [φj]; rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
    have hj_le : (j.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hsin_φj : 0 < Real.sin φj := Real.sin_pos_of_pos_of_lt_pi (by positivity) hφj_lt
  have hcos_sub : Real.cos θ - chebyshevZeroNode n j =
      -2 * Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2) := by
    rw [chebyshevZeroNode_def]
    change Real.cos θ - Real.cos φj = _
    exact Real.cos_sub_cos θ φj
  by_cases hne : Real.cos θ - chebyshevZeroNode n j = 0
  · rw [sub_eq_zero.mp hne,
      Lagrange.eval_basis_self (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j)]
    have hprod_zero : Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2) = 0 := by
      linarith [hcos_sub]
    rcases mul_eq_zero.mp hprod_zero with hs_plus | hs_minus
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs_plus
      have hθ : θ = 2 * (k : ℝ) * Real.pi - φj := by linarith
      have hs_minus_ne : Real.sin ((θ - φj) / 2) ≠ 0 := by
        rw [show (θ - φj) / 2 = -φj + (k : ℝ) * Real.pi by linarith,
          Real.sin_add_int_mul_pi, Real.sin_neg]
        exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (neg_ne_zero.mpr hsin_φj.ne')
      have hsin_m : Real.sin (((n + 1 : ℕ) : ℝ) * (θ - φj)) = 0 := by
        rw [show ((n + 1 : ℕ) : ℝ) * (θ - φj) =
          ((2 * (n + 1 : ℤ) * k - (2 * (j.val : ℤ) + 1) : ℤ) : ℝ) * Real.pi by
            rw [hθ]; dsimp only [φj]; push_cast; field_simp [hm_ne]; ring,
          Real.sin_int_mul_pi]
      rw [chebyshevZeroDirichletKernel_of_sin_half_eq_zero (Nat.succ_pos n) hs_plus,
        chebyshevZeroDirichletKernel_of_sin_half_ne_zero (n + 1) hs_minus_ne, hsin_m]
      ring
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs_minus
      have hθ : θ = 2 * (k : ℝ) * Real.pi + φj := by linarith
      have hs_plus_ne : Real.sin ((θ + φj) / 2) ≠ 0 := by
        rw [show (θ + φj) / 2 = φj + (k : ℝ) * Real.pi by linarith, Real.sin_add_int_mul_pi]
        exact mul_ne_zero (zpow_ne_zero k (by norm_num)) hsin_φj.ne'
      have hsin_m : Real.sin (((n + 1 : ℕ) : ℝ) * (θ + φj)) = 0 := by
        rw [show ((n + 1 : ℕ) : ℝ) * (θ + φj) =
          ((2 * (n + 1 : ℤ) * k + (2 * (j.val : ℤ) + 1) : ℤ) : ℝ) * Real.pi by
            rw [hθ]; dsimp only [φj]; push_cast; field_simp [hm_ne]; ring,
          Real.sin_int_mul_pi]
      rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero (n + 1) hs_plus_ne,
        chebyshevZeroDirichletKernel_of_sin_half_eq_zero (Nat.succ_pos n) hs_minus, hsin_m]
      ring
  · have hs_plus : Real.sin ((θ + φj) / 2) ≠ 0 := fun h ↦ hne (by rw [hcos_sub, h]; ring)
    have hs_minus : Real.sin ((θ - φj) / 2) ≠ 0 := fun h ↦ hne (by rw [hcos_sub, h]; ring)
    rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero (n + 1) hs_plus,
      chebyshevZeroDirichletKernel_of_sin_half_ne_zero (n + 1) hs_minus]
    have hsin_plus : Real.sin (((n + 1 : ℕ) : ℝ) * (θ + φj)) =
        (-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) := by
      rw [show ((n + 1 : ℕ) : ℝ) * (θ + φj) =
          ((n + 1 : ℝ) * θ + Real.pi / 2) + ((j.val : ℤ) : ℝ) * Real.pi by
            dsimp only [φj]; push_cast; field_simp [hm_ne]; ring,
        Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two, zpow_natCast, mul_comm]
    have hsin_minus : Real.sin (((n + 1 : ℕ) : ℝ) * (θ - φj)) =
        -((-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ)) := by
      rw [show ((n + 1 : ℕ) : ℝ) * (θ - φj) =
          ((n + 1 : ℝ) * θ - Real.pi / 2) - ((j.val : ℤ) : ℝ) * Real.pi by
            dsimp only [φj]; push_cast; field_simp [hm_ne]; ring,
        Real.sin_sub_int_mul_pi, Real.sin_sub_pi_div_two, zpow_natCast]
      ring
    have hnum : Real.sin ((θ - φj) / 2) * Real.cos ((θ + φj) / 2) -
        Real.cos ((θ - φj) / 2) * Real.sin ((θ + φj) / 2) = -Real.sin φj := by
      rw [← Real.sin_sub, show (θ - φj) / 2 - (θ + φj) / 2 = -φj by ring, Real.sin_neg]
    have hid : (Real.cos θ - chebyshevZeroNode n j) *
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ) =
        (-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) * Real.sin φj / (n + 1 : ℝ) :=
      mul_eval_basis_chebyshevZeroNode_cos n j θ
    apply mul_left_cancel₀ hne
    rw [hid, hsin_plus, hsin_minus, hcos_sub]
    push_cast
    apply mul_right_cancel₀ (show 2 * (n + 1 : ℝ) * Real.sin ((θ + φj) / 2) *
        Real.sin ((θ - φj) / 2) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm_ne) hs_plus) hs_minus)
    calc (-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) * Real.sin φj / (n + 1 : ℝ) *
          (2 * (n + 1 : ℝ) * Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2))
        = (-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) *
            (2 * Real.sin φj * Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2)) := by
            field_simp [hm_ne]
      _ = (-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) *
            (-2 * Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2) *
              (Real.sin ((θ - φj) / 2) * Real.cos ((θ + φj) / 2) -
                Real.cos ((θ - φj) / 2) * Real.sin ((θ + φj) / 2))) := by
            rw [hnum]; ring
      _ = (-2 * Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2)) *
            ((-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ) *
              (Real.cos ((θ + φj) / 2) / Real.sin ((θ + φj) / 2)) / (2 * (n + 1 : ℝ)) +
            -((-1 : ℝ) ^ j.val * Real.cos ((n + 1 : ℝ) * θ)) *
              (Real.cos ((θ - φj) / 2) / Real.sin ((θ - φj) / 2)) / (2 * (n + 1 : ℝ))) *
            (2 * (n + 1 : ℝ) * Real.sin ((θ + φj) / 2) * Real.sin ((θ - φj) / 2)) := by
            field_simp [hm_ne, hs_plus, hs_minus]; ring

/-! ### Endpoint attainment and Rivlin's sharp Lebesgue constant upper bound -/

/-- Sharpness at degree $0$: the $1$-node first-kind Chebyshev-zero grid $\{0\}$ on $[-1, 1]$ has
Lebesgue constant exactly $1$. -/
@[simp, grind =]
theorem lebesgueConstant_chebyshevZeroNode_zero :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode 0) = 1 := by
  refine le_antisymm ?_
    (Lagrange.one_le_lebesgueConstant (chebyshevZeroNode_mem_Icc 0) (injective_chebyshevZeroNode 0))
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [Fin.sum_univ_one, huniv, Lagrange.basis_singleton, Polynomial.eval_one, abs_one, abs_one]

/-- Operator-norm sharpness at degree $0$: `‖chebyshevZeroProjector 0‖ = 1`. -/
@[simp, grind =]
theorem norm_chebyshevZeroProjector_zero :
    ‖chebyshevZeroProjector 0‖ = 1 := by
  rw [chebyshevZeroProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (chebyshevZeroNode_mem_Icc 0) (injective_chebyshevZeroNode 0),
    lebesgueConstant_chebyshevZeroNode_zero]

/-- Exact cotangent-sum formula for the Chebyshev-zero Lebesgue function at the right endpoint
$x = 1$: for every $n \in \mathbb{N}$,
$\Lambda_n^{\mathrm{Cheb}}(1) = \frac{1}{n + 1} \sum_{j=0}^n \cot\frac{(2j + 1)\pi}{4(n + 1)}$. -/
theorem lebesgueFunction_chebyshevZeroNode_one (n : ℕ) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n) ⟨1, by norm_num⟩ =
      (1 / (n + 1 : ℝ)) * ∑ j : Fin (n + 1),
        Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / (4 * (n + 1 : ℝ))) /
          Real.sin ((2 * (j.val : ℝ) + 1) * Real.pi / (4 * (n + 1 : ℝ))) := by
  have hm_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [Lagrange.lebesgueFunction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  set α : ℝ := (2 * (j.val : ℝ) + 1) * Real.pi / (4 * (n + 1 : ℝ))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hj_le : (j.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    have hlt := mul_lt_mul_of_pos_right (show 2 * (j.val : ℝ) + 1 < 2 * (n + 1 : ℝ) by linarith)
      Real.pi_pos
    linarith
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hid := congr_arg abs (mul_eval_basis_chebyshevZeroNode_cos n j 0)
  rw [Real.cos_zero, mul_zero, Real.cos_zero, mul_one] at hid
  have hφ : (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ)) = 2 * α := by
    dsimp only [α]; field_simp [hm_pos.ne']; ring
  have h1_sub : 1 - chebyshevZeroNode n j = 2 * Real.sin α ^ 2 := by
    rw [chebyshevZeroNode_def, hφ, Real.cos_two_mul', Real.cos_sq']; ring
  have hsin2 : Real.sin ((2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))) =
      2 * Real.sin α * Real.cos α := by
    rw [hφ, Real.sin_two_mul]
  rw [abs_mul, h1_sub, hsin2, abs_div, abs_mul ((-1 : ℝ) ^ j.val), abs_neg_one_pow, one_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.sin α ^ 2),
    abs_of_pos (by positivity : 0 < 2 * Real.sin α * Real.cos α), abs_of_pos hm_pos] at hid
  apply mul_left_cancel₀ (show 2 * Real.sin α ^ 2 * (n + 1 : ℝ) ≠ 0 by positivity)
  calc 2 * Real.sin α ^ 2 * (n + 1 : ℝ) *
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1|
      = 2 * Real.sin α ^ 2 *
          |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1| * (n + 1 : ℝ) := by ring
    _ = 2 * Real.sin α * Real.cos α := by rw [hid]; field_simp [hm_pos.ne']
    _ = 2 * Real.sin α ^ 2 * (n + 1 : ℝ) * (1 / (n + 1 : ℝ) * (Real.cos α / Real.sin α)) := by
          field_simp [hm_pos.ne', hsinα.ne']

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg (a b : ℝ) (f f' : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (by rwa [interior_Icc] at hx))

private lemma mul_cos_le_sin {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    t * Real.cos t ≤ Real.sin t := by
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg 0 t
    (fun x : ℝ ↦ Real.sin x - x * Real.cos x) (fun x : ℝ ↦ x * Real.sin x) (by fun_prop)
    (fun x _ ↦ ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv (by ring))
    (fun x hx ↦ mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le
      (by linarith [hx.2, Real.pi_pos])))
  have h := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [Real.sin_zero, zero_mul, sub_self] at h
  linarith

private lemma sin_mul_le_sin_mul {lam x y : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.sin (lam * x) * Real.sin y ≤ Real.sin (lam * y) * Real.sin x := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp
  have hderiv_num : ∀ t ∈ Set.Ioo x y,
      0 ≤ lam * Real.cos (lam * t) * Real.sin t - Real.sin (lam * t) * Real.cos t := by
    intro t ht
    have ht_pos : 0 < t := hx.trans ht.1
    have ht_lt : t < Real.pi / 2 := ht.2.trans_le hy
    have hlt_pos : 0 < lam * t := mul_pos hlam_pos ht_pos
    have hlt_le : lam * t ≤ t := mul_le_of_le_one_left ht_pos.le hlam1
    have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩
    have hcos_lt : 0 < Real.cos (lam * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_le.trans_lt ht_lt⟩
    have hpsi := monotoneOn_Icc_of_hasDerivAt_nonneg (lam * t) t
      (fun s : ℝ ↦ Real.sin s / (s * Real.cos s))
      (fun s : ℝ ↦ (s - Real.sin s * Real.cos s) / (s * Real.cos s) ^ 2)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ by
        have hs_pos : 0 < s := hlt_pos.trans_le hs.1
        have hs_cos : 0 < Real.cos s :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs.2.trans_lt ht_lt⟩
        positivity)
      (fun s hs ↦ by
        have hs_pos : 0 < s := hlt_pos.trans hs.1
        have hs_cos : 0 < Real.cos s :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs.2.trans ht_lt⟩
        have hden : HasDerivAt (fun u : ℝ ↦ u * Real.cos u)
            (1 * Real.cos s + s * (-Real.sin s)) s :=
          (hasDerivAt_id' s).mul (Real.hasDerivAt_cos s)
        refine ((Real.hasDerivAt_sin s).div hden (by positivity)).congr_deriv ?_
        congr 1; rw [show Real.cos s * (s * Real.cos s) = s * Real.cos s ^ 2 by ring, Real.cos_sq']
        ring)
      (fun s hs ↦ by
        have hs_pos : 0 < s := hlt_pos.trans hs.1
        refine div_nonneg ?_ (sq_nonneg _)
        have h2s := Real.sin_le (show 0 ≤ 2 * s by positivity)
        rw [Real.sin_two_mul] at h2s; linarith)
    have hineq := hpsi ⟨le_rfl, hlt_le⟩ ⟨hlt_le, le_rfl⟩ hlt_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hineq
    have hmul : (Real.sin (lam * t) * Real.cos t) * t ≤
        (lam * Real.cos (lam * t) * Real.sin t) * t := by linarith
    linarith [le_of_mul_le_mul_right hmul ht_pos]
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg x y
    (fun t : ℝ ↦ Real.sin (lam * t) / Real.sin t)
    (fun t : ℝ ↦ (lam * Real.cos (lam * t) * Real.sin t - Real.sin (lam * t) * Real.cos t) /
      Real.sin t ^ 2)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      (Real.sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (by linarith [ht.2, hy, Real.pi_pos])).ne')
    (fun t ht ↦ by
      have hsin_t : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi (hx.trans ht.1) (by linarith [ht.2, hy, Real.pi_pos])
      have hnum : HasDerivAt (fun s : ℝ ↦ Real.sin (lam * s))
          (Real.cos (lam * t) * (lam * 1)) t := ((hasDerivAt_id' t).const_mul lam).sin
      exact (hnum.div (Real.hasDerivAt_sin t) hsin_t.ne').congr_deriv (by ring))
    (fun t ht ↦ div_nonneg (hderiv_num t ht) (sq_nonneg _))
  have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hsin_y : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (hx.trans_le hxy) (by linarith [Real.pi_pos])
  exact (div_le_div_iff₀ hsin_x hsin_y).mp (hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)

private lemma rivlin_cot_pair_le {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < Real.pi) :
    Real.sin τ *
        (Real.cos (((k : ℝ) * Real.pi + τ) / (2 * (m : ℝ))) /
            Real.sin (((k : ℝ) * Real.pi + τ) / (2 * (m : ℝ))) +
          Real.cos ((((k : ℝ) + 1) * Real.pi - τ) / (2 * (m : ℝ))) /
            Real.sin ((((k : ℝ) + 1) * Real.pi - τ) / (2 * (m : ℝ)))) ≤
      2 * (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
  set α : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))
  set δ : ℝ := (Real.pi / 2 - τ) / (2 * (m : ℝ))
  have hx_pos : 0 < Real.pi / (4 * (m : ℝ)) := by positivity
  have hα_lo : Real.pi / (4 * (m : ℝ)) ≤ α := by
    dsimp only [α]; rw [div_le_div_iff_of_pos_right (by positivity)]
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 * (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) Real.pi_pos.le
    linarith
  have hα_hi : α + Real.pi / (4 * (m : ℝ)) ≤ Real.pi / 2 := by
    dsimp only [α]; rw [← add_div, div_le_div_iff₀ (by positivity) two_pos]
    have := mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) + 2 ≤ 2 * (m : ℝ) by linarith)
      Real.pi_pos.le
    linarith
  have hα_lt : α < Real.pi / 2 := by linarith
  have hδ_lt : |δ| < Real.pi / (4 * (m : ℝ)) := by
    dsimp only [δ]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
    have habs : |Real.pi / 2 - τ| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ((div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * (m : ℝ))).mpr habs).trans_eq
      (by field_simp [hm_pos.ne']; ring)
  rw [show ((k : ℝ) * Real.pi + τ) / (2 * (m : ℝ)) = α - δ by
        dsimp only [α, δ]; field_simp [hm_pos.ne']; ring,
      show (((k : ℝ) + 1) * Real.pi - τ) / (2 * (m : ℝ)) = α + δ by
        dsimp only [α, δ]; field_simp [hm_pos.ne']; ring]
  have hs_sub : 0 < Real.sin (α - δ) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [(abs_lt.mp (hδ_lt.trans_le hα_lo)).2])
    (by linarith [(neg_le_abs δ).trans_lt hδ_lt, Real.pi_pos])
  have hs_add : 0 < Real.sin (α + δ) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [(abs_lt.mp (hδ_lt.trans_le hα_lo)).1])
    (by linarith [(le_abs_self δ).trans_lt hδ_lt, Real.pi_pos])
  have hs_α : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (hx_pos.trans_le hα_lo) (by linarith [Real.pi_pos])
  have hc_α : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hsin_prod : Real.sin (α - δ) * Real.sin (α + δ) = Real.sin α ^ 2 - Real.sin δ ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]; ring_nf; rw [Real.cos_sq' α, Real.cos_sq' δ]; ring
  have hcot_sum : Real.cos (α - δ) / Real.sin (α - δ) + Real.cos (α + δ) / Real.sin (α + δ) =
      2 * Real.sin α * Real.cos α / (Real.sin α ^ 2 - Real.sin δ ^ 2) := by
    rw [div_add_div _ _ hs_sub.ne' hs_add.ne', hsin_prod]; congr 1
    rw [← Real.sin_two_mul, show 2 * α = (α - δ) + (α + δ) by ring, Real.sin_add (α - δ) (α + δ)]
    ring
  have hsin_τ : Real.sin τ = 1 - 2 * Real.sin ((m : ℝ) * δ) ^ 2 := by
    rw [show τ = Real.pi / 2 - 2 * ((m : ℝ) * δ) by
          dsimp only [δ]; field_simp [hm_pos.ne']; ring,
      Real.sin_pi_div_two_sub, Real.cos_two_mul', Real.cos_sq']
    ring
  set lam : ℝ := 4 * (m : ℝ) * |δ| / Real.pi
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]; rw [div_le_one Real.pi_pos]
    have := (lt_div_iff₀ (by positivity : 0 < 4 * (m : ℝ))).mp hδ_lt; linarith
  have hx_le_y : Real.pi / (4 * (m : ℝ)) ≤ Real.pi / 4 := by
    gcongr; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (show 1 ≤ m by omega)]
  have hmono := sin_mul_le_sin_mul (by positivity) hlam1 hx_pos hx_le_y
    (by linarith [Real.pi_pos])
  have hlam_y : lam * (Real.pi / 4) = (m : ℝ) * |δ| := by
    dsimp only [lam]; field_simp [Real.pi_ne_zero]
  rw [show lam * (Real.pi / (4 * (m : ℝ))) = |δ| by
        dsimp only [lam]; field_simp [Real.pi_ne_zero, hm_pos.ne'],
      hlam_y, Real.sin_pi_div_four] at hmono
  have hsin_x_le_α : Real.sin (Real.pi / (4 * (m : ℝ))) ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hα_lt.le hα_lo
  have hmd_le : (m : ℝ) * |δ| ≤ Real.pi / 4 := by
    rw [← hlam_y]; exact mul_le_of_le_one_left (by positivity) hlam1
  have hsin_md_nn : 0 ≤ Real.sin ((m : ℝ) * |δ|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq_abs : ∀ u : ℝ, Real.sin |u| ^ 2 = Real.sin u ^ 2 := fun u ↦ by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
  have hsq_ineq : Real.sin δ ^ 2 ≤ 2 * Real.sin ((m : ℝ) * δ) ^ 2 * Real.sin α ^ 2 := by
    have h1 := hmono.trans (mul_le_mul_of_nonneg_left hsin_x_le_α hsin_md_nn)
    have hsq := mul_self_le_mul_self (mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg δ)
        (by linarith [hδ_lt, hα_lo, hα_lt, Real.pi_pos]))
      (by positivity)) h1
    have hsqrt2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have h2 : (Real.sin |δ|) ^ 2 * (1 / 2 : ℝ) ≤
        (Real.sin |(m : ℝ) * δ|) ^ 2 * Real.sin α ^ 2 := by
      rw [← abs_of_pos hm_pos, ← abs_mul] at hsq
      calc (Real.sin |δ|) ^ 2 * (1 / 2 : ℝ)
          = (Real.sin |δ| * (Real.sqrt 2 / 2)) * (Real.sin |δ| * (Real.sqrt 2 / 2)) := by
              rw [← hsqrt2]; ring
        _ ≤ _ := hsq
        _ = (Real.sin |(m : ℝ) * δ|) ^ 2 * Real.sin α ^ 2 := by ring
    rw [hsq_abs δ, hsq_abs ((m : ℝ) * δ)] at h2; linarith
  have hden_pos : 0 < Real.sin α ^ 2 - Real.sin δ ^ 2 := by rw [← hsin_prod]; positivity
  rw [hcot_sum, hsin_τ, mul_div_assoc', div_le_iff₀ hden_pos,
    show 2 * (Real.cos α / Real.sin α) * (Real.sin α ^ 2 - Real.sin δ ^ 2) =
      (2 * Real.cos α * (Real.sin α ^ 2 - Real.sin δ ^ 2)) / Real.sin α by ring,
    le_div_iff₀ hs_α]
  calc (1 - 2 * Real.sin ((m : ℝ) * δ) ^ 2) * (2 * Real.sin α * Real.cos α) * Real.sin α
      = (2 * Real.cos α) * (Real.sin α ^ 2 - 2 * Real.sin ((m : ℝ) * δ) ^ 2 * Real.sin α ^ 2) := by
          ring
    _ ≤ (2 * Real.cos α) * (Real.sin α ^ 2 - Real.sin δ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hsq_ineq]) (by positivity)

private lemma sum_periodic_shift {N : ℕ} {F : ℕ → ℝ} (hper : ∀ s : ℕ, F (s + N) = F s)
    (q : ℕ) :
    ∑ r ∈ Finset.range N, F (r + q) = ∑ r ∈ Finset.range N, F r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := Finset.sum_range_succ' (fun i ↦ F (i + q)) N
    have h2 := Finset.sum_range_succ (fun i ↦ F (i + q)) N
    have hN : F (N + q) = F (0 + q) := by rw [zero_add, add_comm N q, hper q]
    have hstep : ∑ r ∈ Finset.range N, F (r + 1 + q) = ∑ r ∈ Finset.range N, F (r + q) := by
      linarith
    simpa only [show ∀ r : ℕ, r + (q + 1) = r + 1 + q by intro r; omega] using hstep.trans ih

private lemma sum_abs_dirichletKernel_tau_le {m : ℕ} (hm2 : 2 ≤ m) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < Real.pi) :
    ∑ k ∈ Finset.range (2 * m),
        |chebyshevZeroDirichletKernel m (((k : ℝ) * Real.pi + τ) / (m : ℝ))| ≤
      max 1 ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set g : ℝ → ℝ := fun u ↦ |chebyshevZeroDirichletKernel m u|
  rcases eq_or_lt_of_le hτ0 with hτ_zero | hτ_pos
  · refine (Eq.le ?_).trans (le_max_left _ _)
    rw [← hτ_zero, show 2 * m = 1 + (2 * m - 1) by omega, Finset.sum_range_add,
      Finset.sum_range_one]
    have hg_zero : g ((((0 : ℕ) : ℝ) * Real.pi + 0) / (m : ℝ)) = 1 := by
      rw [show (((0 : ℕ) : ℝ) * Real.pi + 0) / (m : ℝ) = 0 by simp]
      simp [g, chebyshevZeroDirichletKernel_zero_right (show 1 ≤ m by omega)]
    have hrest : ∑ x ∈ Finset.range (2 * m - 1),
        g ((((1 + x : ℕ) : ℝ) * Real.pi + 0) / (m : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_lt : 1 + x < 2 * m := by have := Finset.mem_range.mp hx; omega
      set u : ℝ := ((1 + x : ℕ) : ℝ) * Real.pi / (m : ℝ)
      rw [show (((1 + x : ℕ) : ℝ) * Real.pi + 0) / (m : ℝ) = u by dsimp only [u]; ring]
      have hu_lt : u / 2 < Real.pi := by
        dsimp only [u]; rw [div_div, div_lt_iff₀ (by positivity)]
        have hxR : ((1 + x : ℕ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hx_lt
        linarith [mul_lt_mul_of_pos_right hxR Real.pi_pos]
      have hsin_ne : Real.sin (u / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [u]; positivity) hu_lt).ne'
      dsimp only [g]
      rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero m hsin_ne,
        show (m : ℝ) * u = (((1 + x : ℕ) : ℤ) : ℝ) * Real.pi by
          dsimp only [u]; push_cast; field_simp [hm_pos.ne'],
        Real.sin_int_mul_pi, zero_mul, zero_div, abs_zero]
    change g ((((0 : ℕ) : ℝ) * Real.pi + 0) / (m : ℝ)) + _ = 1
    rw [hg_zero, hrest, add_zero]
  · refine (?_ : _ ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ)))).trans (le_max_right _ _)
    have hsinτ : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ_pos hτ1
    have hpair : ∑ k ∈ Finset.range (2 * m), g (((k : ℝ) * Real.pi + τ) / (m : ℝ)) =
        (1 / (2 * (m : ℝ))) * ∑ k ∈ Finset.range m,
          Real.sin τ *
            (Real.cos (((k : ℝ) * Real.pi + τ) / (2 * (m : ℝ))) /
                Real.sin (((k : ℝ) * Real.pi + τ) / (2 * (m : ℝ))) +
              Real.cos ((((k : ℝ) + 1) * Real.pi - τ) / (2 * (m : ℝ))) /
                Real.sin ((((k : ℝ) + 1) * Real.pi - τ) / (2 * (m : ℝ)))) := by
      rw [show 2 * m = m + m by ring, Finset.sum_range_add,
        ← Finset.sum_range_reflect
          (fun k ↦ g ((((m + k : ℕ) : ℝ) * Real.pi + τ) / (m : ℝ))) m,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_lt
      set u1 : ℝ := ((k : ℝ) * Real.pi + τ) / (m : ℝ)
      set r : ℕ := m + (m - 1 - k)
      have hr_eq : (r : ℝ) = 2 * (m : ℝ) - 1 - (k : ℝ) := by
        have hnat : ((r + 1 + k : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) :=
          congr_arg Nat.cast (show r + 1 + k = 2 * m by dsimp only [r]; omega)
        push_cast at hnat; linarith
      set u2 : ℝ := ((r : ℝ) * Real.pi + τ) / (m : ℝ)
      have hu1_pos : 0 < u1 / 2 := by dsimp only [u1]; positivity
      have hu1_lt : u1 / 2 < Real.pi / 2 := by
        dsimp only [u1]; rw [div_div, div_lt_div_iff₀ (by positivity) two_pos]
        have := mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
        linarith
      have hs1 : 0 < Real.sin (u1 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hu1_pos (by linarith [Real.pi_pos])
      have hc1 : 0 < Real.cos (u1 / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1_lt⟩
      have hg1 : g u1 = Real.sin τ * (Real.cos (u1 / 2) / Real.sin (u1 / 2)) / (2 * (m : ℝ)) := by
        dsimp only [g]
        rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero m hs1.ne',
          show (m : ℝ) * u1 = τ + ((k : ℤ) : ℝ) * Real.pi by
            dsimp only [u1]; push_cast; field_simp [hm_pos.ne']; ring,
          Real.sin_add_int_mul_pi, abs_div, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one,
          one_zpow, one_mul, abs_of_pos hsinτ, abs_of_pos (div_pos hc1 hs1),
          abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      set v2 : ℝ := (((k : ℝ) + 1) * Real.pi - τ) / (2 * (m : ℝ))
      have hv2_pos : 0 < v2 := by
        dsimp only [v2]
        have := mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) Real.pi_pos.le
        exact div_pos (by linarith) (by positivity)
      have hv2_lt : v2 < Real.pi / 2 := by
        dsimp only [v2]; rw [div_lt_div_iff₀ (by positivity) two_pos]
        have := mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
        linarith
      have hu2_half : u2 / 2 = Real.pi - v2 := by
        dsimp only [u2, v2]; rw [hr_eq]; field_simp [hm_pos.ne']; ring
      have hs2 : 0 < Real.sin v2 :=
        Real.sin_pos_of_pos_of_lt_pi hv2_pos (by linarith [Real.pi_pos])
      have hc2 : 0 < Real.cos v2 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv2_lt⟩
      have hs2_u : Real.sin (u2 / 2) = Real.sin v2 := by rw [hu2_half, Real.sin_pi_sub]
      have hc2_u : Real.cos (u2 / 2) = -Real.cos v2 := by rw [hu2_half, Real.cos_pi_sub]
      have hg2 : g u2 = Real.sin τ * (Real.cos v2 / Real.sin v2) / (2 * (m : ℝ)) := by
        dsimp only [g]
        rw [chebyshevZeroDirichletKernel_of_sin_half_ne_zero m (hs2_u ▸ hs2.ne'),
          show (m : ℝ) * u2 = τ + ((r : ℤ) : ℝ) * Real.pi by
            dsimp only [u2]; push_cast; field_simp [hm_pos.ne']; ring,
          Real.sin_add_int_mul_pi, hs2_u, hc2_u, neg_div, abs_div, abs_mul, abs_mul,
          abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_neg, abs_of_pos hsinτ,
          abs_of_pos (div_pos hc2 hs2), abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      change g u1 + g u2 = _
      rw [hg1, hg2, show u1 / 2 = ((k : ℝ) * Real.pi + τ) / (2 * (m : ℝ)) by dsimp only [u1]; ring]
      dsimp only [v2]; ring
    rw [hpair]
    have hle_sum := Finset.sum_le_sum fun k hk ↦
      rivlin_cot_pair_le hm2 (Finset.mem_range.mp hk) hτ_pos hτ1
    refine (mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc]; congr 1; field_simp [hm_pos.ne']

/-- **Endpoint attainment of the Chebyshev-zero Lebesgue constant**: for every $n \in \mathbb{N}$,
the Lebesgue function of `chebyshevZeroNode n` on $[-1, 1]$ attains its global maximum at $x = 1$,
so $\Lambda_n^{\mathrm{Cheb}} = \Lambda_n^{\mathrm{Cheb}}(1)$. -/
theorem lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one (n : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) =
      Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n) ⟨1, by norm_num⟩ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [lebesgueConstant_chebyshevZeroNode_zero, lebesgueFunction_chebyshevZeroNode_one]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
  set m : ℕ := n + 1
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : (n + 1 : ℝ) = (m : ℝ) := by dsimp only [m]; push_cast; rfl
  have h1_ge :
      (1 : ℝ) ≤ Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n) ⟨1, by norm_num⟩ := by
    rw [Lagrange.lebesgueFunction_apply]
    have hsum : (1 : ℝ) = ∑ j : Fin (n + 1),
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1 := by
      rw [← Polynomial.eval_finsetSum,
        Lagrange.sum_basis (injective_chebyshevZeroNode n).injOn Finset.univ_nonempty,
        Polynomial.eval_one]
    calc (1 : ℝ) = |∑ j : Fin (n + 1),
            (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1| := by simp [← hsum]
      _ ≤ ∑ j : Fin (n + 1),
            |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1| :=
          Finset.abs_sum_le_sum_abs _ _
  refine le_antisymm ?_ ((le_abs_self _).trans ?_)
  · rw [Lagrange.lebesgueConstant_def]
    refine (ContinuousMap.norm_le _ (by linarith)).mpr fun t ↦ ?_
    rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    set θ : ℝ := Real.arccos t.val
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hcosθ : Real.cos θ = t.val := Real.cos_arccos t.property.1 t.property.2
    simp_rw [← hcosθ, eval_basis_chebyshevZeroNode_cos]
    set g : ℝ → ℝ := fun u ↦ |chebyshevZeroDirichletKernel m u|
    have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
      dsimp only [g]; rw [periodic_chebyshevZeroDirichletKernel m u]
    have htri : ∑ j : Fin m,
        |chebyshevZeroDirichletKernel m (θ + (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))) +
          chebyshevZeroDirichletKernel m (θ - (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (n +
              1 : ℝ)))| ≤
        ∑ j : Fin m,
          (g (θ + (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) +
            g (θ - (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) :=
      Finset.sum_le_sum fun j _ ↦ by rw [hm_eq]; exact abs_add_le _ _
    have hgrid : ∑ j : Fin m,
        (g (θ + (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) +
          g (θ - (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        ∑ r ∈ Finset.range (2 * m), g (θ + (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
      rw [Finset.sum_add_distrib,
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ g (θ + (2 * (j : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))),
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ g (θ - (2 * (j : ℝ) + 1) * Real.pi / (2 * (m : ℝ))))]
      conv_rhs => rw [show 2 * m = m + m by ring, Finset.sum_range_add]
      congr 1
      rw [← Finset.sum_range_reflect
        (fun k ↦ g (θ + (2 * ((m + k : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) m]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hnat : ((m + (m - 1 - j) : ℕ) : ℝ) = 2 * (m : ℝ) - 1 - (j : ℝ) := by
        have h1 : ((m + (m - 1 - j) + 1 + j : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) :=
          congr_arg Nat.cast (by omega : m + (m - 1 - j) + 1 + j = 2 * m)
        push_cast at h1 ⊢; linarith
      rw [show θ + (2 * ((m + (m - 1 - j) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) =
        (θ - (2 * (j : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) + 2 * Real.pi by
          rw [hnat]; field_simp [hm_pos.ne']; ring, hg_per]
    set w : ℝ := (m : ℝ) * θ + Real.pi / 2
    have hw_nn : 0 ≤ w / Real.pi :=
      div_nonneg (add_nonneg (mul_nonneg hm_pos.le hθ0) (by positivity)) Real.pi_pos.le
    set q : ℕ := Nat.floor (w / Real.pi)
    set τ : ℝ := w - (q : ℝ) * Real.pi
    have hτ0 : 0 ≤ τ := by
      have hfl := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hw_nn); dsimp only [τ, q]; linarith
    have hτ1 : τ < Real.pi := by
      have hlt := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (w / Real.pi))
      dsimp only [τ, q]; linarith
    have hshift : ∑ r ∈ Finset.range (2 * m),
        g (θ + (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
        ∑ k ∈ Finset.range (2 * m), g (((k : ℝ) * Real.pi + τ) / (m : ℝ)) := by
      let F : ℕ → ℝ := fun s ↦ g (((s : ℝ) * Real.pi + τ) / (m : ℝ))
      have hF_per : ∀ s : ℕ, F (s + 2 * m) = F s := fun s ↦ by
        dsimp only [F]
        rw [show (((s + 2 * m : ℕ) : ℝ) * Real.pi + τ) / (m : ℝ) =
          ((s : ℝ) * Real.pi + τ) / (m : ℝ) + 2 * Real.pi by
            push_cast; field_simp [hm_pos.ne']; ring]
        exact hg_per _
      rw [show ∑ r ∈ Finset.range (2 * m), g (θ + (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
          ∑ r ∈ Finset.range (2 * m), F (r + q) from Finset.sum_congr rfl fun r _ ↦ by
            dsimp only [F, τ, w]; congr 1; push_cast; field_simp [hm_pos.ne']; ring,
        sum_periodic_shift hF_per q]
    have hcot_eq : Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n) ⟨1, by norm_num⟩ =
        (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
          Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
            Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) := by
      rw [lebesgueFunction_chebyshevZeroNode_one, hm_eq,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
            Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))))]
    have htau_bd := sum_abs_dirichletKernel_tau_le hm2 hτ0 hτ1
    rw [← hcot_eq, max_eq_right h1_ge] at htau_bd
    exact htri.trans (hgrid.trans_le (hshift.trans_le htau_bd))
  · simpa [Real.norm_eq_abs, Lagrange.lebesgueConstant_def] using
      ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n))
        ⟨1, by norm_num⟩

private lemma two_mul_le_log_one_add_div_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    2 * z ≤ Real.log ((1 + z) / (1 - z)) := by
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg 0 z
    (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t)
    (fun t : ℝ ↦ 1 / (1 + t) - (-1) / (1 - t) - 2)
    (((ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]).sub
      (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2])).sub (by fun_prop))
    (fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
        ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t :=
        hd.log (by linarith [ht.2])
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
        ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact (h1.sub h2).sub h3)
    (fun t ht ↦ by
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have ht_lt : 0 < 1 - t := by linarith [ht.2]
      rw [show 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) by
        field_simp [ht_pos.ne', ht_lt.ne']; ring]
      positivity)
  have h := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at h
  rw [Real.log_div (by linarith) (by linarith)]; linarith

private lemma two_mul_cot_le_log_sin_sub {μ h : ℝ} (hh : 0 < h) (hlo : 0 < μ - h)
    (hhi : μ + h ≤ Real.pi / 2) :
    2 * h * (Real.cos μ / Real.sin μ) ≤
      Real.log (Real.sin (μ + h)) - Real.log (Real.sin (μ - h)) := by
  have hs_sub : 0 < Real.sin (μ - h) :=
    Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos])
  have hs_add : 0 < Real.sin (μ + h) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs_μ : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc_μ : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh (by linarith [Real.pi_pos])
  have hc_h : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set z : ℝ := (Real.cos μ * Real.sin h) / (Real.sin μ * Real.cos h)
  have hz0 : 0 ≤ z := by dsimp only [z]; positivity
  have hz1 : z < 1 := by
    dsimp only [z]; rw [div_lt_one (by positivity)]; linarith [Real.sin_sub μ h]
  have hratio : (1 + z) / (1 - z) = Real.sin (μ + h) / Real.sin (μ - h) := by
    dsimp only [z]; rw [Real.sin_add, Real.sin_sub]; field_simp [hs_μ.ne', hc_h.ne', hs_sub.ne']
  have htan : h ≤ Real.sin h / Real.cos h :=
    (le_div_iff₀ hc_h).mpr (mul_cos_le_sin hh.le (by linarith))
  have hz_ge : h * (Real.cos μ / Real.sin μ) ≤ z := by
    calc h * (Real.cos μ / Real.sin μ)
        ≤ (Real.sin h / Real.cos h) * (Real.cos μ / Real.sin μ) :=
          mul_le_mul_of_nonneg_right htan (by positivity)
      _ = z := by dsimp only [z]; ring
  have hlog := two_mul_le_log_one_add_div_one_sub hz0 hz1
  rw [hratio, Real.log_div hs_add.ne' hs_sub.ne'] at hlog
  linarith

private lemma mul_cot_le_one_sub_sq_div_three {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2) :
    t * (Real.cos t / Real.sin t) ≤ 1 - t ^ 2 / 3 := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  rw [mul_div_assoc', div_le_iff₀ hsin_pos]
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg 0 t
    (fun x : ℝ ↦ Real.sin x - x * Real.cos x - x ^ 2 / 3 * Real.sin x)
    (fun x : ℝ ↦ x / 3 * (Real.sin x - x * Real.cos x))
    (by fun_prop)
    (fun x _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (x * Real.sin x) x :=
        ((Real.hasDerivAt_sin x).sub
          ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv (by ring)
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 3) (2 * x / 3) x :=
        ((hasDerivAt_pow 2 x).div_const (3 : ℝ)).congr_deriv (by ring)
      exact (hd1.sub (hpow.mul (Real.hasDerivAt_sin x))).congr_deriv (by ring))
    (fun x hx ↦ mul_nonneg (by linarith [hx.1])
      (by linarith [mul_cos_le_sin hx.1.le (hx.2.trans ht1).le]))
  have h := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
  simp only [Real.sin_zero, zero_mul, sub_zero, mul_zero] at h
  linarith

/-- **Rivlin's sharp Lebesgue constant upper bound**: for every $n \in \mathbb{N}$ (including
$n = 0$), the Lebesgue constant of the $(n + 1)$ first-kind Chebyshev zeros on $[-1, 1]$ satisfies
$\Lambda_n^{\mathrm{Cheb}} \le \frac{2}{\pi} \log(n + 1) + 1$. -/
theorem lebesgueConstant_chebyshevZeroNode_le (n : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤
      (2 / Real.pi) * Real.log (n + 1 : ℝ) + 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [lebesgueConstant_chebyshevZeroNode_zero]
  rw [lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one,
    lebesgueFunction_chebyshevZeroNode_one]
  set m : ℕ := n + 1
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : (n + 1 : ℝ) = (m : ℝ) := by dsimp only [m]; push_cast; rfl
  rw [hm_eq, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))))]
  have hsplit : ∑ k ∈ Finset.range m,
      Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) =
      Real.cos (Real.pi / (4 * (m : ℝ))) / Real.sin (Real.pi / (4 * (m : ℝ))) +
        ∑ j ∈ Finset.range (m - 1),
          Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
            Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) := by
    have h1 := Finset.sum_range_succ'
      (fun k : ℕ ↦ Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ)))) (m - 1)
    rw [show m - 1 + 1 = m by omega] at h1
    rw [h1, add_comm]; simp
  set h : ℝ := Real.pi / (4 * (m : ℝ))
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le : h ≤ Real.pi / 8 := by
    dsimp only [h]
    have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have htail : (2 * h) * ∑ j ∈ Finset.range (m - 1),
      Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
        Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) ≤
      -Real.log (Real.sin (2 * h)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (m - 1),
        2 * h * (Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ)))) ≤
        Real.log (Real.sin (((j + 1 + 1 : ℕ) : ℝ) * (2 * h))) -
          Real.log (Real.sin (((j + 1 : ℕ) : ℝ) * (2 * h))) := by
      intro j hj
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      set μ : ℝ := (2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))
      have hlo : μ - h = ((j + 1 : ℕ) : ℝ) * (2 * h) := by
        dsimp only [μ, h]; push_cast; field_simp [hm_pos.ne']; ring
      have hhi : μ + h = ((j + 1 + 1 : ℕ) : ℝ) * (2 * h) := by
        dsimp only [μ, h]; push_cast; field_simp [hm_pos.ne']; ring
      have hhi_le : μ + h ≤ Real.pi / 2 := by
        rw [hhi]; dsimp only [h]
        have hj_le : ((j + 1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j + 2 ≤ m by omega)
        calc ((j + 1 + 1 : ℕ) : ℝ) * (2 * (Real.pi / (4 * (m : ℝ))))
            ≤ (m : ℝ) * (2 * (Real.pi / (4 * (m : ℝ)))) := by gcongr
          _ = Real.pi / 2 := by field_simp [hm_pos.ne']; ring
      rw [← hlo, ← hhi]
      exact two_mul_cot_le_log_sin_sub hh_pos (by rw [hlo]; positivity) hhi_le
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_range_sub (fun j : ℕ ↦ Real.log (Real.sin (((j + 1 : ℕ) : ℝ) * (2 * h)))),
      show ((m - 1 + 1 : ℕ) : ℝ) * (2 * h) = Real.pi / 2 by
        rw [show m - 1 + 1 = m by omega]; dsimp only [h]; field_simp [hm_pos.ne']; ring,
      Real.sin_pi_div_two, Real.log_one, zero_sub, Nat.zero_add, Nat.cast_one, one_mul]
  have hsum_bound : (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) ≤
      (2 / Real.pi) * (2 * (h * (Real.cos h / Real.sin h)) - Real.log (Real.sin (2 * h))) := by
    rw [hsplit, mul_add]
    have h1 : (1 / (m : ℝ)) * (Real.cos h / Real.sin h) =
        (2 / Real.pi) * (2 * (h * (Real.cos h / Real.sin h))) := by
      dsimp only [h]; field_simp [Real.pi_ne_zero, hm_pos.ne']; ring
    have h2 : (1 / (m : ℝ)) * ∑ j ∈ Finset.range (m - 1),
        Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) ≤
        (2 / Real.pi) * (-Real.log (Real.sin (2 * h))) := by
      rw [show (1 / (m : ℝ)) = (2 / Real.pi) * (2 * h) by
        dsimp only [h]; field_simp [Real.pi_ne_zero, hm_pos.ne']; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    change (1 / (m : ℝ)) * (Real.cos h / Real.sin h) + _ ≤ _
    linarith
  have hcot_h : h * (Real.cos h / Real.sin h) ≤ 1 - h ^ 2 / 3 :=
    mul_cot_le_one_sub_sq_div_three hh_pos (by linarith [Real.pi_pos])
  set u : ℝ := 2 * h ^ 2 / 3
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_hi : u ≤ 2 * (3.1416 / 8) ^ 2 / 3 := by
    dsimp only [u]
    have hsq := pow_le_pow_left₀ hh_pos.le (hh_le.trans (by linarith : Real.pi / 8 ≤ 3.1416 / 8)) 2
    linarith
  have hu_lt : u < 1 / 9 := by linarith
  have hlog_sin : -Real.log (Real.sin (2 * h)) ≤
      Real.log (m : ℝ) - Real.log (Real.pi / 2) + u / (1 - u) := by
    have hsin_2h_gt : (2 * h) * (1 - u) < Real.sin (2 * h) := by
      calc (2 * h) * (1 - u) = 2 * h - (2 * h) ^ 3 / 6 := by dsimp only [u]; ring
        _ < Real.sin (2 * h) := Real.sin_gt_sub_cube (by positivity)
    have hmono_log := Real.log_le_log (mul_pos (by positivity) (by linarith)) hsin_2h_gt.le
    have hlog_2h : Real.log (2 * h) = Real.log (Real.pi / 2) - Real.log (m : ℝ) := by
      rw [show 2 * h = (Real.pi / 2) / (m : ℝ) by dsimp only [h]; ring,
        Real.log_div (by positivity) hm_pos.ne']
    rw [Real.log_mul (by positivity) (by linarith), hlog_2h] at hmono_log
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - u by linarith))
    rw [Real.log_inv, show (1 - u)⁻¹ - 1 = u / (1 - u) by
      field_simp [show (1 - u : ℝ) ≠ 0 by linarith]; ring] at hinv
    linarith
  have hlog_pi2 : 2 * (Real.pi - 2) / (Real.pi + 2) ≤ Real.log (Real.pi / 2) := by
    set z : ℝ := (Real.pi - 2) / (Real.pi + 2)
    have hz0 : 0 ≤ z := div_nonneg (by linarith) (by positivity)
    have hz1 : z < 1 := by dsimp only [z]; rw [div_lt_one (by positivity)]; linarith
    have hz_log := two_mul_le_log_one_add_div_one_sub hz0 hz1
    rw [show (1 + z) / (1 - z) = Real.pi / 2 by
      dsimp only [z]; field_simp [show Real.pi + 2 ≠ 0 by positivity]; ring] at hz_log
    dsimp only [z] at hz_log
    rwa [show 2 * (Real.pi - 2) / (Real.pi + 2) = 2 * ((Real.pi - 2) / (Real.pi + 2)) by ring]
  have hconst_le : 2 * (1 - h ^ 2 / 3) - Real.log (Real.pi / 2) + u / (1 - u) ≤ Real.pi / 2 := by
    have h2u : 2 * (1 - h ^ 2 / 3) + u / (1 - u) = 2 + u ^ 2 / (1 - u) := by
      have h1u : 1 - u ≠ 0 := by linarith
      apply mul_right_cancel₀ h1u
      calc (2 * (1 - h ^ 2 / 3) + u / (1 - u)) * (1 - u)
          = (2 - u) * (1 - u) + u / (1 - u) * (1 - u) := by dsimp only [u]; ring
        _ = (2 - u) * (1 - u) + u := by rw [div_mul_cancel₀ _ h1u]
        _ = 2 * (1 - u) + u ^ 2 := by ring
        _ = (2 + u ^ 2 / (1 - u)) * (1 - u) := by rw [add_mul, div_mul_cancel₀ _ h1u]
    have hu2_le : u ^ 2 / (1 - u) ≤ 0.012 := by
      rw [div_le_iff₀ (by linarith)]
      have husq := pow_le_pow_left₀ hu_pos.le hu_hi 2
      linarith
    have hpi_rat : 0.444 ≤ 2 * (Real.pi - 2) / (Real.pi + 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  calc (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ)))
      ≤ (2 / Real.pi) * (2 * (h * (Real.cos h / Real.sin h)) - Real.log (Real.sin (2 * h))) :=
        hsum_bound
    _ ≤ (2 / Real.pi) * (Real.log (m : ℝ) + Real.pi / 2) := by gcongr; linarith
    _ = (2 / Real.pi) * Real.log (m : ℝ) + 1 := by field_simp [Real.pi_ne_zero]

/-- **Rivlin's operator-norm bound for Chebyshev-zero Lagrange interpolation**: for every
$n \in \mathbb{N}$,
$\|L_n^{\mathrm{Cheb}}\| \le \frac{2}{\pi} \log(n + 1) + 1$. -/
theorem norm_chebyshevZeroProjector_le (n : ℕ) :
    ‖chebyshevZeroProjector n‖ ≤ (2 / Real.pi) * Real.log (n + 1 : ℝ) + 1 := by
  rw [chebyshevZeroProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)]
  exact lebesgueConstant_chebyshevZeroNode_le n

/-! ### Sharp logarithmic lower bound, unbounded operator norm, and Banach-Steinhaus witness -/

/-- **Matching logarithmic lower bound on the Chebyshev-zero Lebesgue constant**: for every
$n \in \mathbb{N}$,
$\frac{2}{\pi} \log(n + 1) \le \Lambda_n^{\mathrm{Cheb}}$. -/
theorem log_le_lebesgueConstant_chebyshevZeroNode (n : ℕ) :
    (2 / Real.pi) * Real.log (n + 1 : ℝ) ≤
      Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) := by
  rw [lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one,
    lebesgueFunction_chebyshevZeroNode_one]
  set m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
  have hm_eq : (n + 1 : ℝ) = (m : ℝ) := by dsimp only [m]; push_cast; rfl
  rw [hm_eq, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))))]
  have hcot_ge : ∀ k ∈ Finset.range m,
      (2 / Real.pi) * (2 * (m : ℝ) / (2 * (k : ℝ) + 1) - 1) ≤
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) /
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))) := by
    intro k hk
    have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    set u : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (4 * (m : ℝ))
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hu_lt : u < Real.pi / 2 := by
      dsimp only [u]; rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hlt := mul_lt_mul_of_pos_right (show 2 * (k : ℝ) + 1 < 2 * (m : ℝ) by linarith)
        Real.pi_pos
      linarith
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
    have hcos_ge : 1 - (2 / Real.pi) * u ≤ Real.cos u := by
      have hj := Real.mul_le_sin (x := Real.pi / 2 - u) (by linarith) (by linarith)
      rw [Real.sin_pi_div_two_sub] at hj
      linarith [show 2 / Real.pi * (Real.pi / 2 - u) = 1 - (2 / Real.pi) * u by
        field_simp [Real.pi_ne_zero]]
    have h1_sub_nn : 0 ≤ 1 - (2 / Real.pi) * u := by
      rw [sub_nonneg, mul_comm, ← le_div_iff₀ (by positivity)]
      linarith [show 1 / (2 / Real.pi) = Real.pi / 2 by field_simp [Real.pi_ne_zero]]
    have hdiv : (1 - (2 / Real.pi) * u) / u ≤ Real.cos u / Real.sin u :=
      (div_le_div_of_nonneg_left h1_sub_nn hsin_pos (Real.sin_le hu_pos.le)).trans
        (div_le_div_of_nonneg_right hcos_ge hsin_pos.le)
    refine (Eq.le ?_).trans hdiv
    dsimp only [u]
    field_simp [Real.pi_ne_zero, hm_pos.ne', (show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity).ne']
    ring
  have hsum_ge := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcot_ge)
    (show 0 ≤ 1 / (m : ℝ) by positivity)
  have hsimp_lhs : (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      (2 / Real.pi) * (2 * (m : ℝ) / (2 * (k : ℝ) + 1) - 1) =
      (2 / Real.pi) * ((∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) - 1) := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (m : ℝ)), mul_assoc, Finset.mul_sum]
    congr 1
    rw [show ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * (2 * (m : ℝ) / (2 * (k : ℝ) + 1) - 1) =
        (∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) - ∑ _k ∈ Finset.range m, (1 / (m : ℝ)) by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hm_pos.ne', (show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity).ne']]
    simp [hm_pos.ne']
  rw [hsimp_lhs] at hsum_ge
  have hharm_ge : Real.log (m : ℝ) ≤ (∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) - 1 := by
    have hsplit : ∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1) =
        2 + ∑ j ∈ Finset.range n, 2 / (2 * ((j + 1 : ℕ) : ℝ) + 1) := by
      rw [Finset.sum_range_succ' (fun k : ℕ ↦ 2 / (2 * (k : ℝ) + 1)) n, add_comm]
      simp
    have hIcc_eq : ∀ q : ℕ, ∑ r ∈ Finset.Icc 1 q, (r : ℝ)⁻¹ =
        ∑ k ∈ Finset.range q, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos q), Finset.sum_range_succ, ih]
    have hbij : ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ =
        1 + ∑ j ∈ Finset.range n, ((j + 2 : ℕ) : ℝ)⁻¹ := by
      rw [hIcc_eq m, Finset.sum_range_succ' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) n, add_comm]
      simp [Nat.add_assoc]
    have hcmp : ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ ≤
        1 + ∑ j ∈ Finset.range n, 2 / (2 * ((j + 1 : ℕ) : ℝ) + 1) := by
      rw [hbij]; gcongr with j
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
    have hharm := log_add_one_le_harmonic m
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
    simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
    push_cast at hharm
    linarith [Real.log_le_log hm_pos (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)]
  exact (mul_le_mul_of_nonneg_left hharm_ge (by positivity)).trans hsum_ge

/-- **Matching logarithmic lower bound on the Chebyshev-zero operator norm**: for every
$n \in \mathbb{N}$,
$\frac{2}{\pi} \log(n + 1) \le \|L_n^{\mathrm{Cheb}}\|$. -/
theorem log_le_norm_chebyshevZeroProjector (n : ℕ) :
    (2 / Real.pi) * Real.log (n + 1 : ℝ) ≤ ‖chebyshevZeroProjector n‖ := by
  rw [chebyshevZeroProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)]
  exact log_le_lebesgueConstant_chebyshevZeroNode n

/-- **Unbounded growth of the Chebyshev-zero interpolation operator norm**:
$\|L_n^{\mathrm{Cheb}}\| \to +\infty$ as $n \to \infty$. -/
theorem tendsto_norm_chebyshevZeroProjector_atTop :
    Tendsto (fun n ↦ ‖chebyshevZeroProjector n‖) atTop atTop := by
  have hadd : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono log_le_norm_chebyshevZeroProjector
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 / Real.pi)
      (Real.tendsto_log_atTop.comp hadd))

/-- **Divergence witness via Banach-Steinhaus**: there exists a continuous function
$v \in C([-1, 1], \mathbb{R})$ whose first-kind Chebyshev-zero Lagrange interpolants
$L_n^{\mathrm{Cheb}} v$ do not converge uniformly to $v$. -/
theorem exists_not_tendsto_chebyshevZeroProjector :
    ∃ v : C(Set.Icc (-1 : ℝ) 1, ℝ),
      ¬ Tendsto (fun n ↦ chebyshevZeroProjector n v) atTop (𝓝 v) := by
  by_contra h; push Not at h
  have hbdd : ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ∃ C, ∀ n, ‖chebyshevZeroProjector n v‖ ≤ C := by
    intro v
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h v).norm 1 zero_lt_one
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n < N, ‖chebyshevZeroProjector n v‖ ≤ M := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · exact ⟨0, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
      · exact ⟨(Finset.range N).sup' ⟨0, Finset.mem_range.mpr hNpos⟩
            (fun n ↦ ‖chebyshevZeroProjector n v‖), fun n hn ↦
          Finset.le_sup' (fun k ↦ ‖chebyshevZeroProjector k v‖) (Finset.mem_range.mpr hn)⟩
    refine ⟨max M (‖v‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (hM n hn).trans (le_max_left _ _)
    · have hdist := hN n (Nat.le_of_not_lt hn); rw [Real.dist_eq] at hdist
      exact (show ‖chebyshevZeroProjector n v‖ ≤ ‖v‖ + 1 by
        linarith [(abs_lt.mp hdist).2]).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp tendsto_norm_chebyshevZeroProjector_atTop) (C + 1))
  linarith [hC N, hN N le_rfl]

/-! ### Discrete Gauss-Chebyshev orthogonality and uniform-to-nodal-$\ell^2$ inequality -/

/-- **Discrete orthogonality of Chebyshev polynomials at the first-kind Chebyshev zeros**:
for every $n \in \mathbb{N}$ and $0 \le k, l \le n$,
$\sum_{j=0}^n T_k(x_j) T_l(x_j)$ equals $n + 1$ when $k = l = 0$, $(n + 1) / 2$ when $k = l \ge 1$,
and $0$ when $k \ne l$. -/
theorem sum_eval_T_mul_eval_T_chebyshevZeroNode (n : ℕ) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ∑ j : Fin (n + 1),
        (T ℝ k).eval (chebyshevZeroNode n j) * (T ℝ l).eval (chebyshevZeroNode n j) =
      if k = l then (if k = 0 then (n + 1 : ℝ) else (n + 1 : ℝ) / 2) else 0 := by
  set d : ℕ := ((k : ℤ) - (l : ℤ)).natAbs
  have hd_le : d ≤ 2 * n + 1 := by dsimp only [d]; omega
  have hkl_le : k + l ≤ 2 * n + 1 := by omega
  have hT_diff : T ℝ ((k : ℤ) - (l : ℤ)) = T ℝ d := by
    rcases Int.natAbs_eq ((k : ℤ) - (l : ℤ)) with h | h
    · rw [h]
    · rw [h, T_neg]
  have h2sum : 2 * ∑ j : Fin (n + 1),
      (T ℝ k).eval (chebyshevZeroNode n j) * (T ℝ l).eval (chebyshevZeroNode n j) =
      (∑ j : Fin (n + 1), (T ℝ ((k + l : ℕ) : ℤ)).eval (chebyshevZeroNode n j)) +
        ∑ j : Fin (n + 1), (T ℝ d).eval (chebyshevZeroNode n j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod := congr_arg (Polynomial.eval (chebyshevZeroNode n j)) (T_mul_T ℝ k l)
    rw [hT_diff, show ((k : ℤ) + (l : ℤ)) = ((k + l : ℕ) : ℤ) by push_cast; ring] at hprod
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at hprod
    linarith
  rw [sum_eval_T_chebyshevZeroNode n hkl_le, sum_eval_T_chebyshevZeroNode n hd_le] at h2sum
  by_cases hkl : k = l
  · subst hkl
    have hd0 : d = 0 := by dsimp only [d]; simp
    by_cases hk0 : k = 0
    · subst hk0; simp only [hd0, add_zero, ↓reduceIte] at h2sum ⊢; linarith
    · have h2k : k + k ≠ 0 := by omega
      simp only [hd0, h2k, hk0, ↓reduceIte, zero_add] at h2sum ⊢; linarith
  · have hd0 : d ≠ 0 := by dsimp only [d]; omega
    have h2k : k + l ≠ 0 := by omega
    simp only [hkl, hd0, h2k, ↓reduceIte, add_zero] at h2sum ⊢; linarith

/-- **Sharp squared uniform-to-nodal-$\ell^2$ inequality at first-kind Chebyshev zeros**:
for every $n \in \mathbb{N}$, every polynomial $p \in \mathbb{R}[X]$ with $\deg p \le n$, and
every $x \in [-1, 1]$,
$p(x)^2 \le \frac{2n + 1}{n + 1} \sum_{j=0}^n p(x_j)^2$. -/
theorem sq_eval_le_sum_sq_chebyshevZeroNode (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (p.eval x) ^ 2 ≤
      ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) *
        ∑ j : Fin (n + 1), (p.eval (chebyshevZeroNode n j)) ^ 2 := by
  have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : p ∈ Polynomial.degreeLE ℝ ((n : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
  have hunit : ∀ i ≤ n, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := fun i _ ↦ by
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit,
    show Set.Iic n = ↑(Finset.range (n + 1)) by ext i; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have heval : ∀ y : ℝ,
      (∑ k ∈ Finset.range (n + 1), c k • chebyshevTSequence ℝ k).eval y =
        ∑ k ∈ Finset.range (n + 1), c k * (T ℝ k).eval y := fun y ↦ by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (c k • T ℝ k).eval y = _; simp
  have hparseval : ∑ j : Fin (n + 1),
      ((∑ k ∈ Finset.range (n + 1), c k • chebyshevTSequence ℝ k).eval
        (chebyshevZeroNode n j)) ^ 2 =
      ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : ℝ) else 1 / 2) * (c k) ^ 2 := by
    have hsq_j : ∀ j : Fin (n + 1),
        ((∑ k ∈ Finset.range (n + 1), c k • chebyshevTSequence ℝ k).eval
          (chebyshevZeroNode n j)) ^ 2 =
          ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
            c k * (T ℝ k).eval (chebyshevZeroNode n j) *
              (c l * (T ℝ l).eval (chebyshevZeroNode n j)) := fun j ↦ by
      rw [heval, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hsq_j]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm]
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm : ∀ l ∈ Finset.range (n + 1),
        ∑ i : Fin (n + 1),
          c k * (T ℝ k).eval (chebyshevZeroNode n i) *
            (c l * (T ℝ l).eval (chebyshevZeroNode n i)) =
        if k = l then ((n : ℝ) + 1) * ((if k = 0 then (1 : ℝ) else 1 / 2) * (c k) ^ 2)
        else 0 := by
      intro l hl
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show ∑ i : Fin (n + 1),
          c k * (T ℝ k).eval (chebyshevZeroNode n i) *
            (c l * (T ℝ l).eval (chebyshevZeroNode n i)) =
          (c k * c l) * ∑ i : Fin (n + 1),
            (T ℝ k).eval (chebyshevZeroNode n i) * (T ℝ l).eval (chebyshevZeroNode n i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_eval_T_mul_eval_T_chebyshevZeroNode n hk_le hl_le]
      by_cases hkl : k = l
      · subst hkl; split_ifs <;> ring
      · simp [hkl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [hk]
  rw [heval x, hparseval]
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else Real.sqrt 2
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then c 0 * (T ℝ (0 : ℕ)).eval x else c k * (T ℝ k).eval x / Real.sqrt 2
  have hfg : ∑ k ∈ Finset.range (n + 1), c k * (T ℝ k).eval x =
      ∑ k ∈ Finset.range (n + 1), f k * g k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f, g]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  have hf_sq : ∑ k ∈ Finset.range (n + 1), (f k) ^ 2 = 2 * (n : ℝ) + 1 := by
    rw [Finset.sum_range_succ' (fun k ↦ (f k) ^ 2) n]
    have h0 : (f 0) ^ 2 = 1 := by simp [f]
    have hsucc : ∑ k ∈ Finset.range n, (f (k + 1)) ^ 2 = 2 * (n : ℝ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ (by simp [f, Real.sq_sqrt zero_le_two] :
        (f (k + 1)) ^ 2 = 2)]
      simp [mul_comm]
    linarith
  have hg_sq : ∑ k ∈ Finset.range (n + 1), (g k) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : ℝ) else 1 / 2) * (c k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hT_sq : ((T ℝ k).eval x) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_eval_T_real_le_one k (abs_le.mpr hx))
    dsimp only [g]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, mul_pow, one_mul]
      exact mul_le_of_le_one_right (sq_nonneg (c 0)) hT_sq
    · simp only [hk0, ↓reduceIte, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      linarith [mul_le_of_le_one_right (sq_nonneg (c k)) hT_sq]
  rw [hfg]
  calc (∑ k ∈ Finset.range (n + 1), f k * g k) ^ 2
      ≤ (∑ k ∈ Finset.range (n + 1), (f k) ^ 2) * ∑ k ∈ Finset.range (n + 1), (g k) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (2 * (n : ℝ) + 1) *
          ∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : ℝ) else 1 / 2) * (c k) ^ 2 := by
        rw [hf_sq]; gcongr
    _ = ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) *
          (((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1),
            (if k = 0 then (1 : ℝ) else 1 / 2) * (c k) ^ 2) := by
        field_simp [hm_pos.ne']

/-- **Discrete Gauss-Chebyshev uniform-to-nodal-$\ell^2$ inequality**: for every $n \in \mathbb{N}$,
every polynomial $p \in \mathbb{R}[X]$ with $\deg p \le n$, and every $x \in [-1, 1]$,
$|p(x)| \le \sqrt{\frac{2n + 1}{n + 1}} \left(\sum_{j=0}^n p(x_j)^2\right)^{1/2}$. -/
theorem abs_eval_le_of_natDegree_le_chebyshevZeroNode (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤
      Real.sqrt ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) *
        Real.sqrt (∑ j : Fin (n + 1), (p.eval (chebyshevZeroNode n j)) ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (sq_eval_le_sum_sq_chebyshevZeroNode n hp hx)

/-- **Uniform-to-nodal-$\ell^2$ stability of Chebyshev-zero Lagrange interpolation**: for every
$n \in \mathbb{N}$ and $f \in C([-1, 1], \mathbb{R})$,
$\|L_n^{\mathrm{Cheb}} f\|_{C([-1, 1])} \le
  \sqrt{\frac{2n + 1}{n + 1}} \left(\sum_{j=0}^n f(x_j)^2\right)^{1/2}$. -/
theorem norm_chebyshevZeroProjector_le_sqrt_sum_sq (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖chebyshevZeroProjector n f‖ ≤
      Real.sqrt ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) *
        Real.sqrt (∑ j : Fin (n + 1),
          (f ⟨chebyshevZeroNode n j, chebyshevZeroNode_mem_Icc n j⟩) ^ 2) := by
  let v : Fin (n + 1) → ℝ := fun j ↦ f ⟨chebyshevZeroNode n j, chebyshevZeroNode_mem_Icc n j⟩
  let q : ℝ[X] := Lagrange.interpolate Finset.univ (chebyshevZeroNode n) v
  have hq_deg : q.natDegree ≤ n := by
    have hdeg_le := Lagrange.degree_interpolate_le (s := Finset.univ) v
      (injective_chebyshevZeroNode n).injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg_le
    exact Polynomial.natDegree_le_of_degree_le hdeg_le
  have hnode : ∀ j : Fin (n + 1), q.eval (chebyshevZeroNode n j) = v j := fun j ↦
    Lagrange.eval_interpolate_at_node v (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, chebyshevZeroProjector_def, Lagrange.nodalProjector_def,
    Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  simpa only [q, v, hnode] using abs_eval_le_of_natDegree_le_chebyshevZeroNode n hq_deg t.property

end Polynomial.Chebyshev

end
