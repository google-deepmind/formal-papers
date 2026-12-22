module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gauss--Chebyshev Quadrature and $L^2$ Interpolation Stability

This module establishes exactness of the $(n + 1)$-point equal-weight first-kind Gauss--Chebyshev
quadrature rule for `Polynomial.Chebyshev.measureT`, proves unweighted $L^2([-1, 1])$ stability
estimates for degree-$n$ polynomials and `Polynomial.Chebyshev.chebyshevZeroProjector`,
transplants the $L^2$ stability estimate to arbitrary compact intervals $[a, b]$ ($a < b$), and
records constant-function sharpness witnesses.

## Main declarations

* `Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode`: discrete orthogonality sum
  $\sum_{j=0}^n T_k(x_j) = (n + 1)\,\delta_{k,0}$ for $k \le 2n + 1$.
* `Polynomial.Chebyshev.integral_eval_eq_sum_chebyshevZeroNode`: degree-$(2n + 1)$ exactness of
  equal-weight Gauss--Chebyshev quadrature for `Polynomial.Chebyshev.measureT`.
* `Polynomial.Chebyshev.integral_eval_sq_le_measureT`: unweighted-to-Chebyshev-weighted $L^2$
  domination $\int_{-1}^1 q(x)^2\,\mathrm{d}x \le \int q(x)^2\,\mathrm{d}\mu_T(x)$.
* `Polynomial.Chebyshev.integral_eval_sq_le_of_natDegree_le`,
  `Polynomial.Chebyshev.integral_chebyshevZeroProjector_sq_le`: sharp $L^2([-1, 1])$ stability
  inequalities for degree-$n$ polynomials and `Polynomial.Chebyshev.chebyshevZeroProjector`.
* `Polynomial.Chebyshev.affineChebyshevZeroNode`,
  `Polynomial.Chebyshev.existsUnique_affineChebyshevInterpolant`,
  `Polynomial.Chebyshev.affineChebyshevInterpolant`,
  `Polynomial.Chebyshev.eq_affineChebyshevInterpolant_iff`,
  `Polynomial.Chebyshev.integral_eval_affineChebyshevInterpolant_sq_le`: affine-transplanted
  first-kind Chebyshev zero nodes, unique degree-$n$ Lagrange interpolant on $[a, b]$ ($a < b$),
  and the interval $L^2([a, b])$ stability inequality.
* `Polynomial.Chebyshev.affineChebyshevInterpolant_one`,
  `Polynomial.Chebyshev.integral_eval_sq_measureT_one_witness`,
  `Polynomial.Chebyshev.integral_eval_affineChebyshevInterpolant_sq_lt_const`: constant-$1$
  sharpness witness for `measureT` and strict Lebesgue gap $b - a < \frac{\pi}{2}(b - a)$.

## References

* Sivaram Ambikasaran, Ritesh Khan, Johannes Tausch, Sihao Wang, *A hybrid interpolation ACA
  accelerated method for parabolic boundary integral operators*, arXiv:2408.04080 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial.Chebyshev

/-! ### Discrete orthogonality and Gauss--Chebyshev quadrature exactness -/

/-- Discrete orthogonality of Chebyshev polynomials at the $(n + 1)$ first-kind Chebyshev zero
nodes: for every $k \le 2n + 1$,
$\sum_{j=0}^n T_k(x_j) = n + 1$ when $k = 0$ and $0$ otherwise. -/
theorem sum_eval_T_chebyshevZeroNode (n : ℕ) {k : ℕ} (hk : k ≤ 2 * n + 1) :
    ∑ j : Fin (n + 1), (T ℝ k).eval (chebyshevZeroNode n j) =
      if k = 0 then (n + 1 : ℝ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte]
    have hden_pos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    let α : ℝ := (k : ℝ) * Real.pi / (2 * (n + 1 : ℝ))
    have hα_pos : 0 < α := by
      dsimp [α]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      positivity
    have hα_lt_pi : α < Real.pi := by
      dsimp [α]
      rw [div_lt_iff₀ hden_pos]
      have hk_lt : (k : ℝ) < 2 * (n + 1 : ℝ) := by
        have hk_nat : k < 2 * (n + 1) := by omega
        exact_mod_cast hk_nat
      nlinarith [Real.pi_pos]
    have h2sin_ne : 2 * Real.sin α ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi).ne'
    apply mul_left_cancel₀ h2sin_ne
    have hterm : ∀ j : ℕ,
        2 * Real.sin α *
            Real.cos ((k : ℝ) * (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (n + 1 : ℝ)))) =
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ)) * α) - Real.sin ((2 * (j : ℝ)) * α) := fun j ↦ by
      rw [Real.sin_sub_sin]
      have h1 : (2 * ((j + 1 : ℕ) : ℝ) * α - 2 * (j : ℝ) * α) / 2 = α := by
        push_cast
        ring
      have h2 : (2 * ((j + 1 : ℕ) : ℝ) * α + 2 * (j : ℝ) * α) / 2 =
          (k : ℝ) * (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (n + 1 : ℝ))) := by
        dsimp [α]
        push_cast
        field_simp [hden_pos.ne']
        ring
      rw [h1, h2]
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
            2 * Real.sin α *
              (T ℝ k).eval (Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (n + 1 : ℝ)))) =
          ∑ j ∈ Finset.range (n + 1),
            (Real.sin ((2 * ((j + 1 : ℕ) : ℝ)) * α) - Real.sin ((2 * (j : ℝ)) * α)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [T_real_cos, Int.cast_natCast, hterm j]
    simp_rw [chebyshevZeroNode_def]
    rw [mul_zero, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        2 * Real.sin α *
          (T ℝ k).eval (Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (n + 1 : ℝ))))),
      hcongr, Finset.sum_range_sub (fun j : ℕ ↦ Real.sin ((2 * (j : ℝ)) * α))]
    have hend : 2 * ((n + 1 : ℕ) : ℝ) * α = ((k : ℤ) : ℝ) * Real.pi := by
      dsimp [α]
      push_cast
      field_simp [hden_pos.ne']
    rw [hend, Real.sin_int_mul_pi]
    simp

/-- **Gauss--Chebyshev quadrature exactness**: for any polynomial $p \in \mathbb{R}[X]$ with
degree at most $2n + 1$, the Chebyshev-weighted integral $\int p(x)\,\mathrm{d}\mu_T(x)$ equals the
equal-weight $(n + 1)$-point sum $\frac{\pi}{n + 1} \sum_{j=0}^n p(x_j)$ at the first-kind
Chebyshev zero nodes. -/
theorem integral_eval_eq_sum_chebyshevZeroNode (n : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n + 1) :
    ∫ x, p.eval x ∂Polynomial.Chebyshev.measureT =
      (Real.pi / (n + 1 : ℝ)) * ∑ j : Fin (n + 1), p.eval (chebyshevZeroNode n j) := by
  have hmem : p ∈ Polynomial.degreeLE ℝ ((2 * n + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
  have hunit : ∀ i ≤ 2 * n + 1, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit,
    show Set.Iic (2 * n + 1) = ↑(Finset.range (2 * n + 2)) by ext i; simp [Nat.lt_succ_iff],
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have heval : ∀ x : ℝ,
      (∑ k ∈ Finset.range (2 * n + 2), c k • chebyshevTSequence ℝ k).eval x =
        ∑ k ∈ Finset.range (2 * n + 2), c k * (T ℝ k).eval x := fun x ↦ by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (c k • T ℝ k).eval x = _
    simp
  simp_rw [heval]
  rw [MeasureTheory.integral_finsetSum _
      (fun k _ ↦ (integrable_measureT (by fun_prop)).const_mul _),
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
  have hk_le : k ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  rw [MeasureTheory.integral_const_mul, ← Finset.mul_sum, sum_eval_T_chebyshevZeroNode n hk_le]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, integral_eval_T_real_measureT_zero, ↓reduceIte]
    have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  · have hkZ : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk0
    rw [integral_eval_T_real_measureT_of_ne_zero hkZ, ite_eq_right hk0]
    ring

/-! ### Unweighted-to-weighted domination and $L^2([-1, 1])$ stability -/

/-- Unweighted $L^2([-1, 1])$ domination by the Chebyshev-weighted integral: for every polynomial
$q \in \mathbb{R}[X]$,
$\int_{-1}^1 q(x)^2\,\mathrm{d}x \le \int q(x)^2\,\mathrm{d}\mu_T(x)$. -/
theorem integral_eval_sq_le_measureT (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 ≤
      ∫ x, q.eval x ^ 2 ∂Polynomial.Chebyshev.measureT := by
  rw [integral_measureT,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint_left : MeasureTheory.IntegrableOn (fun x : ℝ ↦ q.eval x ^ 2)
      (Set.Ioc (-1 : ℝ) 1) MeasureTheory.volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ q.eval x ^ 2).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_right : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ q.eval x ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹)
      (Set.Ioc (-1 : ℝ) 1) MeasureTheory.volume := by
    have hi : IntervalIntegrable (fun x : ℝ ↦ q.eval x ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹)
        MeasureTheory.volume (-1) 1 := by
      simpa only [mul_comm] using intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
        (show ContinuousOn (fun x : ℝ ↦ q.eval x ^ 2) (Set.uIcc (-1) 1) by fun_prop)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hi
  refine MeasureTheory.integral_mono_ae hint_left hint_right ?_
  rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1x_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hsqrt_ge : 1 ≤ Real.sqrt (1 - x ^ 2)⁻¹ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 - x ^ 2)⁻¹ := Real.sqrt_le_sqrt ((one_le_inv₀ h1x_pos).mpr h1x_le)
  calc q.eval x ^ 2 = q.eval x ^ 2 * 1 := (mul_one _).symm
    _ ≤ q.eval x ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hsqrt_ge (sq_nonneg _)

/-- **Sharp $L^2([-1, 1])$ stability for degree-$n$ polynomials**: if $\deg(q) \le n$, then
$\int_{-1}^1 q(x)^2\,\mathrm{d}x \le \frac{\pi}{n + 1} \sum_{j=0}^n q(x_j)^2$, where $x_j$ are
the $(n + 1)$ first-kind Chebyshev zero nodes. -/
theorem integral_eval_sq_le_of_natDegree_le (n : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 ≤
      (Real.pi / (n + 1 : ℝ)) * ∑ j : Fin (n + 1), q.eval (chebyshevZeroNode n j) ^ 2 := by
  have hdeg : (q ^ 2).natDegree ≤ 2 * n + 1 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  refine (integral_eval_sq_le_measureT q).trans_eq ?_
  simpa only [Polynomial.eval_pow] using
    integral_eval_eq_sum_chebyshevZeroNode n (p := q ^ 2) hdeg

/-- **Sharp $L^2([-1, 1])$ stability for Chebyshev-zero Lagrange interpolation**: for every
$f \in C([-1, 1], \mathbb{R})$,
$\int_{-1}^1 (L_n^{\mathrm{Cheb}} f)(x)^2\,\mathrm{d}x \le
\frac{\pi}{n + 1}\sum_{j=0}^n f(x_j)^2$. -/
theorem integral_chebyshevZeroProjector_sq_le (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ∫ x in (-1 : ℝ)..1, (chebyshevZeroProjector n f (Set.projIcc (-1) 1 (by norm_num) x)) ^ 2 ≤
      (Real.pi / (n + 1 : ℝ)) *
        ∑ j : Fin (n + 1), f ⟨chebyshevZeroNode n j, chebyshevZeroNode_mem_Icc n j⟩ ^ 2 := by
  let v : Fin (n + 1) → ℝ := fun j ↦ f ⟨chebyshevZeroNode n j, chebyshevZeroNode_mem_Icc n j⟩
  let q : ℝ[X] := Lagrange.interpolate Finset.univ (chebyshevZeroNode n) v
  have hq_deg : q.natDegree ≤ n := by
    have hdeg_le := Lagrange.degree_interpolate_le (s := Finset.univ) v
      (injective_chebyshevZeroNode n).injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg_le
    exact Polynomial.natDegree_le_of_degree_le hdeg_le
  have hint_eq :
      ∫ x in (-1 : ℝ)..1, (chebyshevZeroProjector n f (Set.projIcc (-1) 1 (by norm_num) x)) ^ 2 =
        ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx,
      chebyshevZeroProjector_def, Lagrange.nodalProjector_def]
    simp [q, v]
  have hnode_eq : ∀ j : Fin (n + 1), q.eval (chebyshevZeroNode n j) = v j := fun j ↦
    Lagrange.eval_interpolate_at_node v (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j)
  rw [hint_eq]
  simpa only [hnode_eq] using integral_eval_sq_le_of_natDegree_le n hq_deg

/-! ### Affine-transplanted Chebyshev nodes and interpolants on $[a, b]$ -/

/-- The $(n + 1)$ affine-transplanted first-kind Chebyshev zero nodes on $[a, b]$, given by
$t_j = \frac{(a + b) + (b - a) x_j}{2}$ ($0 \le j \le n$). -/
noncomputable def affineChebyshevZeroNode (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ((a + b) + (b - a) * chebyshevZeroNode n j) / 2

/-- Explicit affine formula for `Polynomial.Chebyshev.affineChebyshevZeroNode`. -/
theorem affineChebyshevZeroNode_def (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    affineChebyshevZeroNode a b n j = ((a + b) + (b - a) * chebyshevZeroNode n j) / 2 :=
  rfl

/-- Every affine-transplanted Chebyshev zero node lies in $[a, b]$ whenever $a \le b$. -/
theorem affineChebyshevZeroNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (j : Fin (n + 1)) :
    affineChebyshevZeroNode a b n j ∈ Set.Icc a b := by
  have hx := chebyshevZeroNode_mem_Icc n j
  rw [affineChebyshevZeroNode_def]
  constructor <;> nlinarith [hx.1, hx.2]

/-- For $a < b$, the affine-transplanted Chebyshev zero nodes are strictly decreasing in `j`. -/
theorem strictAnti_affineChebyshevZeroNode {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictAnti (affineChebyshevZeroNode a b n) := by
  intro i j hij
  have hlt := strictAnti_chebyshevZeroNode n hij
  rw [affineChebyshevZeroNode_def, affineChebyshevZeroNode_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  nlinarith

/-- Whenever $a < b$, the $(n + 1)$ affine-transplanted Chebyshev zero nodes are pairwise
distinct. -/
theorem injective_affineChebyshevZeroNode {a b : ℝ} (hab : a < b) (n : ℕ) :
    Function.Injective (affineChebyshevZeroNode a b n) :=
  (strictAnti_affineChebyshevZeroNode hab n).injective

/-- **Existence and uniqueness of the affine Chebyshev interpolant**: for $a < b$ and nodal values
`v : Fin (n + 1) → ℝ`, there is a unique polynomial $p \in \mathbb{R}[X]$ of degree at most $n$
satisfying $p(t_j) = v_j$ at all affine-transplanted first-kind Chebyshev zero nodes $t_j$. -/
theorem existsUnique_affineChebyshevInterpolant (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    ∃! p : ℝ[X], p.natDegree ≤ n ∧
      ∀ j : Fin (n + 1), p.eval (affineChebyshevZeroNode a b n j) = v j := by
  let p₀ := Lagrange.interpolate Finset.univ (affineChebyshevZeroNode a b n) v
  have hdeg_le := Lagrange.degree_interpolate_le (s := Finset.univ) v
    (injective_affineChebyshevZeroNode hab n).injOn
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg_le
  refine ⟨p₀, ⟨Polynomial.natDegree_le_of_degree_le hdeg_le, fun j ↦
      Lagrange.eval_interpolate_at_node v (injective_affineChebyshevZeroNode hab n).injOn
        (Finset.mem_univ j)⟩, ?_⟩
  rintro p ⟨hp_deg, hp_eval⟩
  refine Lagrange.eq_interpolate_of_eval_eq v
    (injective_affineChebyshevZeroNode hab n).injOn ?_ (fun j _ ↦ hp_eval j)
  rw [Finset.card_univ, Fintype.card_fin]
  exact Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp_deg))

/-- The unique polynomial of degree at most $n$ on $[a, b]$ ($a < b$) interpolating nodal values
`v : Fin (n + 1) → ℝ` at the $(n + 1)$ affine-transplanted first-kind Chebyshev zero nodes
`affineChebyshevZeroNode a b n`. -/
noncomputable def affineChebyshevInterpolant (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) : ℝ[X] :=
  (existsUnique_affineChebyshevInterpolant a b hab n v).choose

/-- The affine Chebyshev interpolant has degree at most $n$. -/
theorem natDegree_affineChebyshevInterpolant_le (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    (affineChebyshevInterpolant a b hab n v).natDegree ≤ n :=
  (existsUnique_affineChebyshevInterpolant a b hab n v).choose_spec.1.1

/-- At each affine-transplanted Chebyshev zero node, `affineChebyshevInterpolant` takes the
prescribed value `v j`. -/
@[simp, grind =]
theorem eval_affineChebyshevZeroNode (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (affineChebyshevInterpolant a b hab n v).eval (affineChebyshevZeroNode a b n j) = v j :=
  (existsUnique_affineChebyshevInterpolant a b hab n v).choose_spec.1.2 j

/-- Explicit Lagrange interpolation formula for
`Polynomial.Chebyshev.affineChebyshevInterpolant`. -/
theorem affineChebyshevInterpolant_def (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    affineChebyshevInterpolant a b hab n v =
      Lagrange.interpolate Finset.univ (affineChebyshevZeroNode a b n) v := by
  refine ((existsUnique_affineChebyshevInterpolant a b hab n v).choose_spec.2 _ ⟨?_, ?_⟩).symm
  · have hdeg_le := Lagrange.degree_interpolate_le (s := Finset.univ) v
      (injective_affineChebyshevZeroNode hab n).injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg_le
    exact Polynomial.natDegree_le_of_degree_le hdeg_le
  · intro j
    exact Lagrange.eval_interpolate_at_node v
      (injective_affineChebyshevZeroNode hab n).injOn (Finset.mem_univ j)

/-- Uniqueness characterization of `Polynomial.Chebyshev.affineChebyshevInterpolant`: a polynomial
$p \in \mathbb{R}[X]$ equals `affineChebyshevInterpolant a b hab n v` if and only if
$\deg(p) \le n$ and $p(t_j) = v_j$ for all $j$. -/
theorem eq_affineChebyshevInterpolant_iff (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) {p : ℝ[X]} :
    p = affineChebyshevInterpolant a b hab n v ↔
      p.natDegree ≤ n ∧ ∀ j : Fin (n + 1), p.eval (affineChebyshevZeroNode a b n j) = v j :=
  ⟨by rintro rfl; exact (existsUnique_affineChebyshevInterpolant a b hab n v).choose_spec.1,
    (existsUnique_affineChebyshevInterpolant a b hab n v).choose_spec.2 p⟩

/-- **Interval $L^2([a, b])$ stability of affine Chebyshev interpolation**: for $a < b$ and any
nodal vector `v : Fin (n + 1) → ℝ`,
$\int_a^b p(t)^2\,\mathrm{d}t \le \frac{\pi(b - a)}{2(n + 1)} \sum_{j=0}^n v_j^2$, where
$p$ is `affineChebyshevInterpolant a b hab n v`. -/
theorem integral_eval_affineChebyshevInterpolant_sq_le (a b : ℝ) (hab : a < b) (n : ℕ)
    (v : Fin (n + 1) → ℝ) :
    ∫ t in a..b, ((affineChebyshevInterpolant a b hab n v).eval t) ^ 2 ≤
      (Real.pi * (b - a) / (2 * (n + 1 : ℝ))) * ∑ j : Fin (n + 1), (v j) ^ 2 := by
  let p : ℝ[X] := affineChebyshevInterpolant a b hab n v
  let c : ℝ := (b - a) / 2
  let d : ℝ := (a + b) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let φ : ℝ[X] := Polynomial.C d + Polynomial.C c * Polynomial.X
  let q : ℝ[X] := p.comp φ
  have hφ_deg : φ.natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact Polynomial.natDegree_C d ▸ Nat.zero_le 1
    · exact Polynomial.natDegree_C_mul_X c hc_pos.ne' ▸ le_rfl
  have hq_deg : q.natDegree ≤ n :=
    (Polynomial.natDegree_comp_le).trans
      (Nat.mul_le_mul (natDegree_affineChebyshevInterpolant_le a b hab n v) hφ_deg |>.trans_eq
        (mul_one n))
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval (((a + b) + (b - a) * x) / 2) := fun x ↦ by
    simp only [q, φ, c, d, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring_nf
  have hq_node : ∀ j : Fin (n + 1), q.eval (chebyshevZeroNode n j) = v j := fun j ↦ by
    rw [hq_eval, ← affineChebyshevZeroNode_def]
    exact eval_affineChebyshevZeroNode a b hab n v j
  have hcov : ∫ t in a..b, (p.eval t) ^ 2 = c * ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ (p.eval t) ^ 2) hc_pos.ne' d
    have ha_eq : c * (-1 : ℝ) + d = a := by dsimp [c, d]; ring
    have hb_eq : c * 1 + d = b := by dsimp [c, d]; ring
    rw [ha_eq, hb_eq, smul_eq_mul] at hcomp
    have hint_eq : ∫ x in (-1 : ℝ)..1, (p.eval (c * x + d)) ^ 2 =
        ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hq_eval]
      dsimp [c, d]
      ring_nf
    rw [← hint_eq, hcomp]
    field_simp [hc_pos.ne']
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [hcov]
  calc c * ∫ x in (-1 : ℝ)..1, q.eval x ^ 2
      ≤ c * ((Real.pi / (n + 1 : ℝ)) * ∑ j : Fin (n + 1), q.eval (chebyshevZeroNode n j) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_eval_sq_le_of_natDegree_le n hq_deg) hc_pos.le
    _ = (Real.pi * (b - a) / (2 * (n + 1 : ℝ))) * ∑ j : Fin (n + 1), (v j) ^ 2 := by
        simp_rw [hq_node, c]
        field_simp [hn_ne]

/-! ### Sharpness and non-vacuity witnesses -/

/-- Constant-$1$ interpolant identity: for every $a < b$ and $n \in \mathbb{N}$,
`affineChebyshevInterpolant a b hab n (fun _ ↦ 1) = 1`. -/
@[simp, grind =]
theorem affineChebyshevInterpolant_one (a b : ℝ) (hab : a < b) (n : ℕ) :
    affineChebyshevInterpolant a b hab n (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [affineChebyshevInterpolant_def]
  exact Lagrange.interpolate_one (injective_affineChebyshevZeroNode hab n).injOn
    Finset.univ_nonempty

/-- **Sharpness witness for `measureT`**: on $[-1, 1]$ with constant nodal data $v_j = 1$,
the `measureT` quadrature equality in `integral_eval_eq_sum_chebyshevZeroNode` holds with exact
value $\pi$. -/
theorem integral_eval_sq_measureT_one_witness (n : ℕ) :
    let v : Fin (n + 1) → ℝ := fun _ ↦ 1
    let p := affineChebyshevInterpolant (-1) 1 (by norm_num) n v
    ∫ x, (p.eval x) ^ 2 ∂Polynomial.Chebyshev.measureT =
      (Real.pi / (n + 1 : ℝ)) * ∑ j : Fin (n + 1), (v j) ^ 2 := by
  intro v p
  have hp1 : p = 1 := affineChebyshevInterpolant_one (-1) 1 (by norm_num) n
  have hL : ∫ x, (p.eval x) ^ 2 ∂Polynomial.Chebyshev.measureT = Real.pi := by
    simpa [hp1] using integral_eval_T_real_measureT_zero
  have hR : (Real.pi / (n + 1 : ℝ)) * ∑ j : Fin (n + 1), (v j) ^ 2 = Real.pi := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [v, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one]
    field_simp [hn]
  exact hL.trans hR.symm

/-- **Non-vacuity and strict Lebesgue gap witness**: on any interval $[a, b]$ ($a < b$) with
constant nodal data $v_j = 1$, the unweighted $L^2([a, b])$ integral equals $b - a$, which is
strictly smaller than the right-hand side $\frac{\pi}{2}(b - a)$ of
`integral_eval_affineChebyshevInterpolant_sq_le`. -/
theorem integral_eval_affineChebyshevInterpolant_sq_lt_const (a b : ℝ) (hab : a < b) (n : ℕ) :
    let v : Fin (n + 1) → ℝ := fun _ ↦ 1
    let p := affineChebyshevInterpolant a b hab n v
    ∫ t in a..b, (p.eval t) ^ 2 <
      (Real.pi * (b - a) / (2 * (n + 1 : ℝ))) * ∑ j : Fin (n + 1), (v j) ^ 2 := by
  intro v p
  have hp1 : p = 1 := affineChebyshevInterpolant_one a b hab n
  have hL : ∫ t in a..b, (p.eval t) ^ 2 = b - a := by
    simp [hp1]
  have hR : (Real.pi * (b - a) / (2 * (n + 1 : ℝ))) * ∑ j : Fin (n + 1), (v j) ^ 2 =
      (Real.pi / 2) * (b - a) := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [v, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one]
    field_simp [hn]
  rw [hL, hR]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpi : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  nlinarith

end Polynomial.Chebyshev

end
