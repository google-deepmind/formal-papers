module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Data.Nat.Factorial.SuperFactorial

/-!
# Line-Wise Polynomiality and Removable Algebraic Singularities on $\mathbb{C}^n$

This module establishes multivariate polynomial characterization and removable-singularity
theorems on $\mathbb{C}^n$:

* `Complex.exists_mvPolynomial_eval_of_forall_line_poly`: a holomorphic function on $\mathbb{C}^n$
  whose restriction to every affine complex line $t \mapsto z_0 + t v$ is a polynomial of degree
  at most $d$ is the evaluation of a multivariate polynomial
  $P \in \mathbb{C}[X_0, \dots, X_{n-1}]$.
* `Complex.exists_mvPolynomial_eval_of_homog`: a homogeneous entire function of degree $m$ on
  $\mathbb{C}^n$ is the evaluation of a multivariate polynomial.
* `Complex.exists_mvPolynomial_eval_of_poly_bound`: Liouville's polynomial-growth theorem on
  $\mathbb{C}^n$ — an entire function satisfying $|f(z)| \le C (1 + \|z\|)^d$ is a multivariate
  polynomial.
* `Complex.dense_ne_mvPolynomial_eval`: the complement of the zero locus of any nonzero
  multivariate polynomial $P \in \mathbb{C}[X_0, \dots, X_{n-1}]$ is dense in $\mathbb{C}^n$.
* `Complex.exists_differentiable_eqOn_of_ne_poly_zero`: a locally bounded function on $\mathbb{C}^n$
  that is complex differentiable off the zero locus $\{P = 0\}$ of a nonzero polynomial extends to
  an entire function on $\mathbb{C}^n$ agreeing with $f$ on $\{P \ne 0\}$.

## References

* Molla Basir Ahamed, Sanju Mandal, *Characterization of solutions of refined Fermat-type
  functional equations in $ \mathbb{C}^n $*, arXiv:2307.05549 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Asymptotics Bornology Topology Metric Set

namespace Complex

private lemma eval_finSuccEquiv_map {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (w : Fin n → ℂ) (s : ℂ) :
    ((MvPolynomial.finSuccEquiv ℂ n P).map (MvPolynomial.eval w)).eval s =
      MvPolynomial.eval (Fin.cons s w) P := by
  let φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] ℂ :=
    (Polynomial.aeval s).comp ((Polynomial.mapAlgHom (MvPolynomial.aeval w)).comp
      (MvPolynomial.finSuccEquiv ℂ n).toAlgHom)
  have hφ : φ = MvPolynomial.aeval (Fin.cons s w) := by
    ext i; cases i using Fin.cases <;>
      simp [φ, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  simpa [φ] using congrArg (· P) hφ

/-- **Line-wise polynomial characterization on `Fin n → ℂ`**: if `f : (Fin n → ℂ) → ℂ` is entire
and along every affine complex line `t ↦ z₀ + t • v` restricts to a polynomial of degree at most
`d`, then `f` is the evaluation of some `P : MvPolynomial (Fin n) ℂ`. -/
theorem exists_mvPolynomial_eval_of_forall_line_poly {d : ℕ} :
    ∀ {n : ℕ} {f : (Fin n → ℂ) → ℂ}, Differentiable ℂ f →
      (∀ z₀ v : Fin n → ℂ,
        ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ t : ℂ, f (z₀ + t • v) = p.eval t) →
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P
  | 0, f, _, _ => ⟨MvPolynomial.C (f 0), fun z ↦ by rw [Subsingleton.elim z 0]; simp⟩
  | n + 1, f, hf, hline => by
    let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      Matrix.vandermonde fun i : Fin (d + 1) ↦ (i : ℂ)
    have hVdet : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde_id_eq_superFactorial]
      exact Nat.cast_ne_zero.mpr (Nat.superFactorial_pos d).ne'
    let Vinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := V⁻¹
    let c : Fin (d + 1) → (Fin n → ℂ) → ℂ := fun k w ↦
      ∑ j : Fin (d + 1), Vinv k j * f (Fin.cons (j : ℂ) w)
    have hc_poly : ∀ k : Fin (d + 1), ∃ P_k : MvPolynomial (Fin n) ℂ,
        ∀ w, c k w = MvPolynomial.eval w P_k := by
      intro k
      have hc_diff : Differentiable ℂ (c k) := by
        refine Differentiable.fun_sum fun j _ ↦ ?_
        have hslice : Differentiable ℂ
            (fun w : Fin n → ℂ ↦ (Fin.cons (j : ℂ) w : Fin (n + 1) → ℂ)) := by
          rw [differentiable_pi]
          intro i; cases i using Fin.cases with
          | zero => exact differentiable_const _
          | succ m => exact differentiable_apply m
        exact (hf.comp hslice).const_mul _
      refine exists_mvPolynomial_eval_of_forall_line_poly (d := d) hc_diff fun w₀ v ↦ ?_
      choose p hpdeg hp using fun j : Fin (d + 1) ↦
        hline (Fin.cons (j : ℂ) w₀) (Fin.cons 0 v)
      refine ⟨∑ j : Fin (d + 1), Polynomial.C (Vinv k j) * p j, ?_, fun t ↦ ?_⟩
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le d, fun j _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (hpdeg j)⟩
      · dsimp only [c]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        congr 1
        have hcons : Fin.cons (j : ℂ) (w₀ + t • v) =
            Fin.cons (j : ℂ) w₀ + t • Fin.cons 0 v := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [hcons, hp j t]
    choose P_k hP_k using hc_poly
    refine ⟨∑ k : Fin (d + 1), MvPolynomial.rename Fin.succ (P_k k) * MvPolynomial.X 0 ^ (k : ℕ),
      fun z ↦ ?_⟩
    obtain ⟨p, hpdeg, hp⟩ := hline (Fin.cons 0 (Fin.tail z)) (Pi.single 0 1)
    have hval : ∀ j : Fin (d + 1),
        f (Fin.cons (j : ℂ) (Fin.tail z)) = ∑ k : Fin (d + 1), V j k * p.coeff (k : ℕ) := by
      intro j
      have hcons : Fin.cons (j : ℂ) (Fin.tail z) =
          Fin.cons 0 (Fin.tail z) + (j : ℂ) • Pi.single 0 1 := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons, hp (j : ℂ), Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpdeg),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [V, Matrix.vandermonde_apply, mul_comm]
    have hcoeff : ∀ k : Fin (d + 1), c k (Fin.tail z) = p.coeff (k : ℕ) := by
      intro k
      calc c k (Fin.tail z)
          = ∑ j : Fin (d + 1), Vinv k j * ∑ l : Fin (d + 1), V j l * p.coeff (l : ℕ) := by
            simp_rw [c, hval]
        _ = ∑ l : Fin (d + 1), (∑ j : Fin (d + 1), Vinv k j * V j l) * p.coeff (l : ℕ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ l : Fin (d + 1),
              (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) k l * p.coeff (l : ℕ) := by
            congr 1; ext l
            rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hVdet)]
        _ = p.coeff (k : ℕ) := by simp [Matrix.one_apply]
    have hcons : z = Fin.cons 0 (Fin.tail z) + (z 0) • Pi.single 0 1 := by
      ext i; cases i using Fin.cases <;> simp [Fin.tail]
    have hz_line : f z = p.eval (z 0) := by
      conv_lhs => rw [hcons]
      exact hp (z 0)
    rw [hz_line, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpdeg),
      ← Fin.sum_univ_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htail : (z ∘ Fin.succ) = Fin.tail z := rfl
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename, htail,
      ← hP_k k (Fin.tail z), hcoeff k]

/-- **Homogeneous entire functions are multivariate polynomials**: if `f : (Fin n → ℂ) → ℂ` is
entire and `f (s • z) = s ^ m * f z` for all `s : ℂ` and `z : Fin n → ℂ`, then `f` is the
evaluation of a multivariate polynomial. -/
theorem exists_mvPolynomial_eval_of_homog {n m : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hhom : ∀ (s : ℂ) (z : Fin n → ℂ), f (s • z) = s ^ m * f z) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P := by
  refine exists_mvPolynomial_eval_of_forall_line_poly (d := m) hf fun z₀ v ↦ ?_
  have hline : Differentiable ℂ (fun t : ℂ ↦ f (z₀ + t • v)) :=
    hf.comp (differentiable_const z₀ |>.add (differentiable_id.smul_const v))
  have hbdd : BddAbove (norm ∘ f '' closedBall (0 : Fin n → ℂ) (‖z₀‖ + ‖v‖)) :=
    (isCompact_closedBall (0 : Fin n → ℂ) (‖z₀‖ + ‖v‖)).bddAbove_image
      hf.continuous.norm.continuousOn
  obtain ⟨C, hC⟩ := hbdd
  have hO : (fun t : ℂ ↦ f (z₀ + t • v)) =O[cobounded ℂ] (fun t : ℂ ↦ t ^ m) := by
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with t ht1
    have ht0 : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ht1)
    have hmem : t⁻¹ • z₀ + v ∈ closedBall (0 : Fin n → ℂ) (‖z₀‖ + ‖v‖) := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖t⁻¹ • z₀ + v‖ ≤ ‖t⁻¹‖ * ‖z₀‖ + ‖v‖ := by
            rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ 1 * ‖z₀‖ + ‖v‖ := by
            gcongr; rw [norm_inv]; exact inv_le_one_of_one_le₀ ht1
        _ = ‖z₀‖ + ‖v‖ := by ring
    have heq : z₀ + t • v = t • (t⁻¹ • z₀ + v) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
    rw [heq, hhom t _, norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) m)
    exact (hC ⟨t⁻¹ • z₀ + v, hmem, rfl⟩).trans (le_max_left _ _)
  obtain ⟨p, hpdeg, hp⟩ := hline.exists_eq_polynomial_eval_of_isLittleO_pow
    (hO.trans_isLittleO (isLittleO_pow_pow_cobounded_of_lt (Nat.lt_succ_self m)))
  exact ⟨p, hpdeg, congrFun hp⟩

/-- **Multivariate Liouville polynomial-growth theorem**: if `f : (Fin n → ℂ) → ℂ` is entire and
satisfies `‖f z‖ ≤ C * (1 + ‖z‖) ^ d` for all `z : Fin n → ℂ`, then `f` is the evaluation of a
multivariate polynomial. -/
theorem exists_mvPolynomial_eval_of_poly_bound {n d : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) {C : ℝ} (hC : ∀ z : Fin n → ℂ, ‖f z‖ ≤ C * (1 + ‖z‖) ^ d) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P := by
  refine exists_mvPolynomial_eval_of_forall_line_poly (d := d) hf fun z₀ v ↦ ?_
  have hline : Differentiable ℂ (fun t : ℂ ↦ f (z₀ + t • v)) :=
    hf.comp (differentiable_const z₀ |>.add (differentiable_id.smul_const v))
  have hO : (fun t : ℂ ↦ f (z₀ + t • v)) =O[cobounded ℂ] (fun t : ℂ ↦ t ^ d) := by
    refine IsBigO.of_bound (max C 0 * (1 + ‖z₀‖ + ‖v‖) ^ d) ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with t ht1
    rw [norm_pow]
    calc ‖f (z₀ + t • v)‖ ≤ C * (1 + ‖z₀ + t • v‖) ^ d := hC _
      _ ≤ max C 0 * ((1 + ‖z₀‖ + ‖v‖) * ‖t‖) ^ d := by
        refine mul_le_mul (le_max_left C 0) ?_ (by positivity) (le_max_right C 0)
        refine pow_le_pow_left₀ (by positivity) ?_ d
        calc 1 + ‖z₀ + t • v‖ ≤ 1 * ‖t‖ + ‖z₀‖ * ‖t‖ + ‖v‖ * ‖t‖ := by
              have h1 : ‖z₀ + t • v‖ ≤ ‖z₀‖ + ‖t‖ * ‖v‖ := by
                rw [← norm_smul]; exact norm_add_le _ _
              nlinarith [norm_nonneg z₀, norm_nonneg v]
          _ = (1 + ‖z₀‖ + ‖v‖) * ‖t‖ := by ring
      _ = max C 0 * (1 + ‖z₀‖ + ‖v‖) ^ d * ‖t‖ ^ d := by rw [mul_pow]; ring
  obtain ⟨p, hpdeg, hp⟩ := hline.exists_eq_polynomial_eval_of_isLittleO_pow
    (hO.trans_isLittleO (isLittleO_pow_pow_cobounded_of_lt (Nat.lt_succ_self d)))
  exact ⟨p, hpdeg, congrFun hp⟩

/-- **Density of the nonvanishing locus of a nonzero multivariate polynomial** on `Fin n → ℂ`. -/
theorem dense_ne_mvPolynomial_eval :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℂ}, P ≠ 0 →
      Dense {z : Fin n → ℂ | MvPolynomial.eval z P ≠ 0}
  | 0, P, hP => by
    have hP0 : MvPolynomial.eval (0 : Fin 0 → ℂ) P ≠ 0 := fun h0 ↦
      hP (MvPolynomial.funext fun z ↦ by rw [Subsingleton.elim z 0]; exact h0)
    have huniv : {z : Fin 0 → ℂ | MvPolynomial.eval z P ≠ 0} = univ :=
      eq_univ_of_forall fun z ↦ by rw [Subsingleton.elim z 0]; exact hP0
    rw [huniv]; exact dense_univ
  | n + 1, P, hP => by
    let Qpoly : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQne : Qpoly ≠ 0 := fun h0 ↦
      hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by dsimp [Qpoly] at h0; rw [h0, map_zero]))
    have hlead_dense := dense_ne_mvPolynomial_eval (Polynomial.leadingCoeff_ne_zero.mpr hQne)
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨z₀, hz₀⟩ := hUne
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    obtain ⟨w, hw_lead, hw_r⟩ := hlead_dense.inter_nhds_nonempty
      (isOpen_ball.mem_nhds (mem_ball_self hr))
    let q_w : Polynomial ℂ := Qpoly.map (MvPolynomial.eval w)
    have hqw_ne : q_w ≠ 0 := fun h0 ↦ by
      have hlc := congrArg (fun p : Polynomial ℂ ↦ p.coeff Qpoly.natDegree) h0
      simp only [q_w, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero]
        at hlc
      exact hw_lead hlc
    have hqw_dense : Dense {s : ℂ | q_w.eval s ≠ 0} := by
      have heq : {s : ℂ | q_w.eval s ≠ 0} = (q_w.roots.toFinset : Set ℂ)ᶜ := by
        ext s; simp [Multiset.mem_toFinset, Polynomial.mem_roots hqw_ne]
      rw [heq]; exact (Finset.countable_toSet _).dense_compl ℂ
    obtain ⟨s, hs_qw, hs_r⟩ := hqw_dense.inter_nhds_nonempty
      (isOpen_ball.mem_nhds (mem_ball_self hr))
    refine ⟨Fin.cons s w, hball_sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro i; cases i using Fin.cases with
      | zero => simpa [Metric.mem_ball, dist_eq_norm] using hs_r
      | succ m =>
        rw [Metric.mem_ball, dist_eq_norm] at hw_r
        simpa [Fin.tail] using norm_le_pi_norm (w - Fin.tail z₀) m |>.trans_lt hw_r
    · rw [mem_ofPred_eq, ← eval_finSuccEquiv_map P w s]
      exact hs_qw

private lemma slice_removable_extension {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    {f : (Fin (n + 1) → ℂ) → ℂ}
    (hloc : ∀ z : Fin (n + 1) → ℂ, ∃ r > 0, BddAbove (norm ∘ f '' ball z r))
    (hd : ∀ z : Fin (n + 1) → ℂ, MvPolynomial.eval z P ≠ 0 → DifferentiableAt ℂ f z)
    (w : Fin n → ℂ)
    (hw : MvPolynomial.eval w (MvPolynomial.finSuccEquiv ℂ n P).leadingCoeff ≠ 0) :
    ∃ g_w : ℂ → ℂ, Differentiable ℂ g_w ∧
      ∀ s : ℂ, MvPolynomial.eval (Fin.cons s w) P ≠ 0 → g_w s = f (Fin.cons s w) := by
  let Qpoly : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
  let q_w : Polynomial ℂ := Qpoly.map (MvPolynomial.eval w)
  have hqw_ne : q_w ≠ 0 := fun h0 ↦ by
    have hlc := congrArg (fun p : Polynomial ℂ ↦ p.coeff Qpoly.natDegree) h0
    simp only [q_w, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hlc
    exact hw hlc
  have hP_open : IsOpen {z : Fin (n + 1) → ℂ | MvPolynomial.eval z P ≠ 0} :=
    isOpen_ne.preimage (MvPolynomial.differentiable_eval P).continuous
  have hcons_diff : Differentiable ℂ (fun t : ℂ ↦ (Fin.cons t w : Fin (n + 1) → ℂ)) := by
    rw [differentiable_pi]
    intro i; cases i using Fin.cases with
    | zero => exact differentiable_id
    | succ m => exact differentiable_const _
  let g_w : ℂ → ℂ := fun s ↦ limUnder (𝓝[≠] s) (fun t : ℂ ↦ f (Fin.cons t w))
  have hgw_diff : ∀ s : ℂ, DifferentiableAt ℂ g_w s ∧
      (MvPolynomial.eval (Fin.cons s w) P ≠ 0 → g_w s = f (Fin.cons s w)) := by
    intro s
    by_cases hs : q_w.eval s ≠ 0
    · have hPs : MvPolynomial.eval (Fin.cons s w) P ≠ 0 := by
        rw [← eval_finSuccEquiv_map P w s]; exact hs
      have hf_at : DifferentiableAt ℂ (fun t : ℂ ↦ f (Fin.cons t w)) s :=
        (hd (Fin.cons s w) hPs).comp s (hcons_diff s)
      have hlim : g_w s = f (Fin.cons s w) :=
        hf_at.continuousAt.continuousWithinAt.limUnder_eq
      have hev : g_w =ᶠ[𝓝 s] fun t : ℂ ↦ f (Fin.cons t w) := by
        filter_upwards [(hP_open.preimage hcons_diff.continuous).mem_nhds hPs] with t ht
        exact ((hd (Fin.cons t w) ht).comp t
          (hcons_diff t)).continuousAt.continuousWithinAt.limUnder_eq
      exact ⟨hf_at.congr_of_eventuallyEq hev, fun _ ↦ hlim⟩
    · push Not at hs
      obtain ⟨R, hR, hRbdd⟩ := hloc (Fin.cons s w)
      let S_bad : Finset ℂ := q_w.roots.toFinset.erase s
      have hopen_compl : IsOpen ((S_bad : Set ℂ)ᶜ) :=
        (Finset.finite_toSet S_bad).isClosed.isOpen_compl
      have hs_mem : s ∈ (S_bad : Set ℂ)ᶜ ∩ ball (0 : ℂ) (‖s‖ + R) := by
        simp [S_bad, hR]
      obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.isOpen_iff.mp (hopen_compl.inter isOpen_ball) s hs_mem
      let r : ℝ := min (r₀ / 2) (R / 2)
      have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hR)
      have hrR : r ≤ R := (min_le_right _ _).trans (half_le_self hR.le)
      have hr_ne : ∀ t ∈ ball s r \ {s}, MvPolynomial.eval (Fin.cons t w) P ≠ 0 := by
        intro t ⟨htb, hts⟩
        rw [← eval_finSuccEquiv_map P w t]
        intro h0
        have hmem_roots : t ∈ q_w.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hqw_ne, Polynomial.IsRoot]
          exact h0
        have hmem_bad : t ∈ S_bad := Finset.mem_erase.mpr ⟨hts, hmem_roots⟩
        have ht_in := hr₀sub (ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le)) htb)
        exact ht_in.1 hmem_bad
      have hdiff_punct : DifferentiableOn ℂ (fun t : ℂ ↦ f (Fin.cons t w)) (ball s r \ {s}) :=
        fun t ht ↦ ((hd (Fin.cons t w) (hr_ne t ht)).comp t (hcons_diff t)).differentiableWithinAt
      have hbdd_punct : BddAbove (norm ∘ (fun t : ℂ ↦ f (Fin.cons t w)) '' (ball s r \ {s})) := by
        obtain ⟨M, hM⟩ := hRbdd
        refine ⟨M, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        refine hM ⟨Fin.cons t w, ?_, rfl⟩
        rw [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm] at ht
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff_vec : (Fin.cons t w : Fin (n + 1) → ℂ) - Fin.cons s w =
            (Fin.cons (t - s) (0 : Fin n → ℂ) : Fin (n + 1) → ℂ) := by
          ext i; cases i using Fin.cases <;> simp
        rw [hdiff_vec, pi_norm_lt_iff hR]
        intro i; cases i using Fin.cases with
        | zero => simpa using (ht.1.trans_le hrR)
        | succ j => simp [hR]
      have hupd_diff : DifferentiableOn ℂ
          (Function.update (fun t : ℂ ↦ f (Fin.cons t w)) s (g_w s)) (ball s r) :=
        Complex.differentiableOn_update_limUnder_of_bddAbove
          (isOpen_ball.mem_nhds (mem_ball_self hr)) hdiff_punct hbdd_punct
      have heq_ball : EqOn g_w
          (Function.update (fun t : ℂ ↦ f (Fin.cons t w)) s (g_w s)) (ball s r) := by
        intro t ht
        by_cases hts : t = s
        · subst hts; simp
        · rw [Function.update_of_ne hts]
          exact ((hd (Fin.cons t w) (hr_ne t ⟨ht, hts⟩)).comp t
            (hcons_diff t)).continuousAt.continuousWithinAt.limUnder_eq
      refine ⟨(hupd_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) heq_ball), ?_⟩
      intro hPs
      have hqs : q_w.eval s ≠ 0 := by rwa [eval_finSuccEquiv_map]
      rw [← eval_finSuccEquiv_map P w s] at hPs
      dsimp only [q_w, Qpoly] at hqs
      exact absurd hs hqs
  exact ⟨g_w, fun s ↦ (hgw_diff s).1, fun s hs ↦ (hgw_diff s).2 hs⟩

private lemma slice_joint_differentiableAt {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (lead : MvPolynomial (Fin n) ℂ)
    (hlead_eq : lead = (MvPolynomial.finSuccEquiv ℂ n P).leadingCoeff)
    {f : (Fin (n + 1) → ℂ) → ℂ}
    (hd : ∀ z : Fin (n + 1) → ℂ, MvPolynomial.eval z P ≠ 0 → DifferentiableAt ℂ f z)
    (g_fn : (Fin n → ℂ) → ℂ → ℂ)
    (hg_diff : ∀ w, MvPolynomial.eval w lead ≠ 0 → Differentiable ℂ (g_fn w))
    (hg_eq : ∀ w, MvPolynomial.eval w lead ≠ 0 →
      ∀ s, MvPolynomial.eval (Fin.cons s w) P ≠ 0 → g_fn w s = f (Fin.cons s w))
    (s₀ : ℂ) (w₀ : Fin n → ℂ) (hw₀ : MvPolynomial.eval w₀ lead ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × (Fin n → ℂ) ↦ g_fn p.2 p.1) (s₀, w₀) := by
  classical
  let Qpoly : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
  let q_w₀ : Polynomial ℂ := Qpoly.map (MvPolynomial.eval w₀)
  have hqw₀_ne : q_w₀ ≠ 0 := fun h0 ↦ by
    have hlc := congrArg (fun p : Polynomial ℂ ↦ p.coeff Qpoly.natDegree) h0
    simp only [q_w₀, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hlc
    rw [← hlead_eq] at hlc
    exact hw₀ hlc
  let r : ℝ := ‖s₀‖ + 1 + ∑ α ∈ q_w₀.roots.toFinset, ‖α‖
  have hr : 0 < r := by
    dsimp [r]; linarith [norm_nonneg s₀,
      Finset.sum_nonneg fun α (_ : α ∈ q_w₀.roots.toFinset) ↦ norm_nonneg α]
  have hqw₀_sphere : ∀ ζ ∈ sphere s₀ r, q_w₀.eval ζ ≠ 0 := by
    intro ζ hζ h0
    rw [Metric.mem_sphere, dist_eq_norm] at hζ
    have hmem : ζ ∈ q_w₀.roots.toFinset := by
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hqw₀_ne, h0]
    have hle := Finset.single_le_sum (fun α (_ : α ∈ q_w₀.roots.toFinset) ↦ norm_nonneg α) hmem
    have htri : ‖ζ - s₀‖ ≤ ‖ζ‖ + ‖s₀‖ := by simpa using norm_sub_le ζ s₀
    dsimp [r] at hζ; linarith
  have hP_open : IsOpen {z : Fin (n + 1) → ℂ | MvPolynomial.eval z P ≠ 0} :=
    isOpen_ne.preimage (MvPolynomial.differentiable_eval P).continuous
  have hcover_ex : ∀ ζ ∈ sphere s₀ r, ∃ δ > 0,
      ∀ (w : Fin n → ℂ) (η : ℂ), w ∈ ball w₀ δ → η ∈ ball ζ δ →
        MvPolynomial.eval (Fin.cons η w) P ≠ 0 := by
    intro ζ hζ
    have hP_ζ : MvPolynomial.eval (Fin.cons ζ w₀) P ≠ 0 := by
      rw [← eval_finSuccEquiv_map P w₀ ζ]; exact hqw₀_sphere ζ hζ
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hP_open (Fin.cons ζ w₀) hP_ζ
    refine ⟨ε, hε, fun w η hw hη ↦ hε_sub ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i; cases i using Fin.cases with
    | zero => simpa [Metric.mem_ball, dist_eq_norm] using hη
    | succ j =>
      rw [Metric.mem_ball, dist_eq_norm] at hw
      simpa using (norm_le_pi_norm (w - w₀) j).trans_lt hw
  choose δ_fn hδ_pos hδ_prop using hcover_ex
  let U : ℂ → Set ℂ := fun ζ ↦ if hζ : ζ ∈ sphere s₀ r then ball ζ (δ_fn ζ hζ) else Set.univ
  obtain ⟨T, hTs, hT⟩ := (isCompact_sphere s₀ r).elim_nhds_subcover U (fun ζ hζ ↦ by
    dsimp [U]
    rw [dite_eq_left_of_eq_true (eq_true hζ)]
    exact isOpen_ball.mem_nhds (mem_ball_self (hδ_pos ζ hζ)))
  let δ : ℝ := 1 ⊓ T.inf' (by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have h0 : s₀ + (r : ℂ) ∈ sphere s₀ r := by
        simp [abs_of_pos hr]
      have := hT h0
      simp at this
    · exact hne) (fun ζ ↦ if hζ : ζ ∈ sphere s₀ r then δ_fn ζ hζ else 1)
  have hδ : 0 < δ := by
    dsimp [δ]; rw [lt_inf_iff]
    refine ⟨zero_lt_one, (Finset.lt_inf'_iff _).mpr fun ζ _ ↦ ?_⟩
    split_ifs with hζ
    · exact hδ_pos ζ hζ
    · exact zero_lt_one
  have hδ_sphere : ∀ (w : Fin n → ℂ) (ζ : ℂ), w ∈ ball w₀ δ → ζ ∈ sphere s₀ r →
      MvPolynomial.eval (Fin.cons ζ w) P ≠ 0 := by
    intro w ζ hw hζ
    have hmem := hT hζ
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨ζ₁, hζ₁T, hζ_ball⟩ := hmem
    have hζ₁s : ζ₁ ∈ sphere s₀ r := hTs ζ₁ hζ₁T
    dsimp [U] at hζ_ball
    rw [dite_eq_left_of_eq_true (eq_true hζ₁s)] at hζ_ball
    have hδ_le : δ ≤ δ_fn ζ₁ hζ₁s := by
      calc δ ≤ _ := inf_le_right
        _ ≤ (if h : ζ₁ ∈ sphere s₀ r then δ_fn ζ₁ h else 1) := Finset.inf'_le _ hζ₁T
        _ = δ_fn ζ₁ hζ₁s := dite_eq_left_of_eq_true (eq_true hζ₁s)
    exact hδ_prop ζ₁ hζ₁s w ζ (ball_subset_ball hδ_le hw) hζ_ball
  have hlead_open : IsOpen {w : Fin n → ℂ | MvPolynomial.eval w lead ≠ 0} :=
    isOpen_ne.preimage (MvPolynomial.differentiable_eval lead).continuous
  let diffCLM : ((ℂ × (Fin n → ℂ)) × ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ q.2 - q.1.1
        map_add' := fun a b ↦ by dsimp; ring
        map_smul' := fun c a ↦ by dsimp; ring }
  let argCLM : ((ℂ × (Fin n → ℂ)) × ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ (Fin.cons q.2 q.1.2 : Fin (n + 1) → ℂ)
        map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
        map_smul' := fun c a ↦ by ext i; cases i using Fin.cases <;> simp }
  have hint_an : AnalyticAt ℂ
      (fun p : ℂ × (Fin n → ℂ) ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(s₀, r), (ζ - p.1)⁻¹ * f (Fin.cons ζ p.2)) (s₀, w₀) := by
    refine analyticAt_const.mul
      (TauCeti.analyticAt_circleIntegral (R := r) (c := s₀) (p₀ := (s₀, w₀))
        (f := fun q : (ℂ × (Fin n → ℂ)) × ℂ ↦ (q.2 - q.1.1)⁻¹ * f (Fin.cons q.2 q.1.2))
        fun ζ hζ ↦ ?_)
    rw [abs_of_pos hr] at hζ
    have hζs₀ : ζ - s₀ ≠ 0 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      exact sub_ne_zero.mpr fun h ↦ by simp [h] at hζ; linarith
    have hP_ζ : MvPolynomial.eval (Fin.cons ζ w₀) P ≠ 0 := by
      rw [← eval_finSuccEquiv_map P w₀ ζ]; exact hqw₀_sphere ζ hζ
    have hf_an : AnalyticAt ℂ f (Fin.cons ζ w₀) :=
      DifferentiableOn.analyticAt_of_finiteDimensional
        (fun z hz ↦ (hd z hz).differentiableWithinAt) (hP_open.mem_nhds hP_ζ)
    exact ((diffCLM.analyticAt ((s₀, w₀), ζ)).inv hζs₀).mul
      (hf_an.comp_of_eq (argCLM.analyticAt ((s₀, w₀), ζ)) rfl)
  refine hint_an.differentiableAt.congr_of_eventuallyEq ?_
  have hnhds_p : ball s₀ r ×ˢ (ball w₀ δ ∩ {w : Fin n → ℂ | MvPolynomial.eval w lead ≠ 0}) ∈
      𝓝 (s₀, w₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (isOpen_ball.mem_nhds (mem_ball_self hr))
      (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) (hlead_open.mem_nhds hw₀))
  filter_upwards [hnhds_p] with p ⟨hps, hpw_ball, hpw⟩
  have hcauchy :=
    (((hg_diff p.2 hpw).differentiableOn.diffContOnCl_ball
      (subset_univ _)).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hps).symm
  simp only [smul_eq_mul] at hcauchy
  rw [hcauchy]
  congr 1
  refine circleIntegral.integral_congr hr.le fun ζ hζ ↦ ?_
  rw [hg_eq p.2 hpw ζ (hδ_sphere p.2 ζ hpw_ball hζ)]

private lemma lead_totalDegree_add_natDegree_le {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hpos : 0 < (MvPolynomial.finSuccEquiv ℂ n P).natDegree) :
    (MvPolynomial.finSuccEquiv ℂ n P).leadingCoeff.totalDegree < P.totalDegree := by
  let Qpoly := MvPolynomial.finSuccEquiv ℂ n P
  let d := Qpoly.natDegree
  have hne : Qpoly.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [Qpoly, h0] at hpos
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.mem_support_iff] at hm₀
  change (Qpoly.coeff d).coeff m₀ ≠ 0 at hm₀
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm₀
  have hle0 := Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e)
    (MvPolynomial.mem_support_iff.mpr hm₀)
  rw [Finsupp.sum_cons] at hle0
  dsimp [d, Qpoly] at hle0
  unfold MvPolynomial.totalDegree
  rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  change (Qpoly.coeff d).coeff m ≠ 0 at hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have hle := Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e)
    (MvPolynomial.mem_support_iff.mpr hm)
  rw [Finsupp.sum_cons] at hle
  dsimp [d, Qpoly] at hle
  omega

/-- **Removable algebraic singularities on `Fin n → ℂ`**: if `P : MvPolynomial (Fin n) ℂ` is
nonzero and `f : (Fin n → ℂ) → ℂ` is locally bounded everywhere on `Fin n → ℂ` and complex
differentiable on `{z | MvPolynomial.eval z P ≠ 0}`, then `f` extends to an entire function
`g : (Fin n → ℂ) → ℂ` agreeing with `f` whenever `MvPolynomial.eval z P ≠ 0`. -/
theorem exists_differentiable_eqOn_of_ne_poly_zero :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℂ}, P ≠ 0 →
      ∀ {f : (Fin n → ℂ) → ℂ},
        (∀ z : Fin n → ℂ, ∃ r > 0, BddAbove (norm ∘ f '' ball z r)) →
        (∀ z : Fin n → ℂ, MvPolynomial.eval z P ≠ 0 → DifferentiableAt ℂ f z) →
        ∃ g : (Fin n → ℂ) → ℂ, Differentiable ℂ g ∧
          ∀ z : Fin n → ℂ, MvPolynomial.eval z P ≠ 0 → g z = f z
  | 0, P, hP, f, _, hd => by
    have hP0 : MvPolynomial.eval (0 : Fin 0 → ℂ) P ≠ 0 := fun h0 ↦
      hP (MvPolynomial.funext fun z ↦ by rw [Subsingleton.elim z 0]; exact h0)
    refine ⟨f, fun z ↦ ?_, fun _ _ ↦ rfl⟩
    rw [Subsingleton.elim z 0]
    exact hd 0 hP0
  | n + 1, P, hP, f, hloc, hd => by
    let Qpoly : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQne : Qpoly ≠ 0 := fun h0 ↦
      hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by dsimp [Qpoly] at h0; rw [h0, map_zero]))
    let lead : MvPolynomial (Fin n) ℂ := Qpoly.leadingCoeff
    have hlead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hP_open : IsOpen {z : Fin (n + 1) → ℂ | MvPolynomial.eval z P ≠ 0} :=
      isOpen_ne.preimage (MvPolynomial.differentiable_eval P).continuous
    by_cases hdeg0 : Qpoly.natDegree = 0
    · have hQ_eq_C : Qpoly = Polynomial.C lead := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        dsimp [lead]; rw [Polynomial.leadingCoeff, hdeg0]
      have heval_indep : ∀ (s : ℂ) (w : Fin n → ℂ),
          MvPolynomial.eval (Fin.cons s w) P = MvPolynomial.eval w lead := fun s w ↦ by
        rw [← eval_finSuccEquiv_map P w s]
        change (Qpoly.map (MvPolynomial.eval w)).eval s = MvPolynomial.eval w lead
        rw [hQ_eq_C, Polynomial.map_C, Polynomial.eval_C]
      have hslice_n : ∀ s : ℂ, ∃ G_s : (Fin n → ℂ) → ℂ, Differentiable ℂ G_s ∧
          ∀ w : Fin n → ℂ, MvPolynomial.eval w lead ≠ 0 → G_s w = f (Fin.cons s w) := by
        intro s
        refine exists_differentiable_eqOn_of_ne_poly_zero (n := n) hlead
          (fun w₀ ↦ ?_)
          (fun w₀ hw₀ ↦ ?_)
        · obtain ⟨R, hR, M, hM⟩ := hloc (Fin.cons s w₀)
          refine ⟨R, hR, M, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          refine hM ⟨Fin.cons s w, ?_, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have hdiff_v : (Fin.cons s w : Fin (n + 1) → ℂ) - Fin.cons s w₀ =
              (Fin.cons 0 (w - w₀) : Fin (n + 1) → ℂ) := by
            ext i; cases i using Fin.cases <;> simp
          rw [hdiff_v, pi_norm_lt_iff hR]
          intro i; cases i using Fin.cases with
          | zero => simpa using hR
          | succ m => simpa using (norm_le_pi_norm (w - w₀) m).trans_lt hw
        · have hPs : MvPolynomial.eval (Fin.cons s w₀) P ≠ 0 := by
            rw [heval_indep]; exact hw₀
          let consCLM : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun w ↦ (Fin.cons 0 w : Fin (n + 1) → ℂ)
                map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
                map_smul' := fun c a ↦ by ext i; cases i using Fin.cases <;> simp }
          have heq_f : (fun w : Fin n → ℂ ↦ f (Fin.cons s w)) =
              fun w ↦ f ((Fin.cons s 0 : Fin (n + 1) → ℂ) + consCLM w) := by
            ext w; congr 1; ext i; cases i using Fin.cases <;> simp [consCLM]
          rw [heq_f]
          have hshift : (Fin.cons s 0 : Fin (n + 1) → ℂ) + consCLM w₀ = Fin.cons s w₀ := by
            ext i; cases i using Fin.cases <;> simp [consCLM]
          have hd_at : DifferentiableAt ℂ f ((Fin.cons s 0 : Fin (n + 1) → ℂ) + consCLM w₀) := by
            rw [hshift]; exact hd (Fin.cons s w₀) hPs
          exact hd_at.comp w₀ ((differentiableAt_const _).add consCLM.differentiableAt)
      choose G_fn hG_diff hG_eq using hslice_n
      let g_ext : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ G_fn (z 0) (Fin.tail z)
      have hg_cont : Continuous g_ext := by
        rw [continuous_iff_continuousAt]
        intro z₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨R, hR, M, hM⟩ := hloc z₀
        let B : ℝ := max M 0
        have hB : 0 ≤ B := le_max_right M 0
        have hR2 : 0 < R / 2 := half_pos hR
        obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ :=
          Metric.continuousAt_iff.mp (hG_diff (z₀ 0)).continuous.continuousAt (ε / 2)
            (half_pos hε)
        let slope : ℝ := B / (R / 2) + 1
        have hsl : 0 < slope := by dsimp [slope]; positivity
        let δ : ℝ := min (min δ₁ (R / 2)) ((ε / 2) / slope)
        have hδ : 0 < δ := lt_min (lt_min hδ₁_pos hR2) (div_pos (half_pos hε) hsl)
        refine ⟨δ, hδ, fun z hz ↦ ?_⟩
        rw [dist_eq_norm] at hz ⊢
        have hz_tail_δ₁ : dist (Fin.tail z) (Fin.tail z₀) < δ₁ := by
          rw [dist_eq_norm, pi_norm_lt_iff hδ₁_pos]
          intro j
          have hj : ‖z j.succ - z₀ j.succ‖ < δ := (norm_le_pi_norm (z - z₀) j.succ).trans_lt hz
          exact hj.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hz_tail_R2 : ‖Fin.tail z - Fin.tail z₀‖ < R / 2 := by
          rw [pi_norm_lt_iff hR2]
          intro j
          have hj : ‖z j.succ - z₀ j.succ‖ < δ := (norm_le_pi_norm (z - z₀) j.succ).trans_lt hz
          exact hj.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hz0_R2 : ‖z 0 - z₀ 0‖ < R / 2 :=
          ((norm_le_pi_norm (z - z₀) 0).trans_lt hz).trans_le
            ((min_le_left _ _).trans (min_le_right _ _))
        have hz0_sl : ‖z 0 - z₀ 0‖ < (ε / 2) / slope :=
          ((norm_le_pi_norm (z - z₀) 0).trans_lt hz).trans_le (min_le_right _ _)
        have hstep1 : ‖G_fn (z 0) (Fin.tail z) - G_fn (z₀ 0) (Fin.tail z)‖ ≤
            (B / (R / 2)) * ‖z 0 - z₀ 0‖ := by
          have hfreq : ∃ᶠ w in 𝓝 (Fin.tail z),
              ‖G_fn (z 0) w - G_fn (z₀ 0) w‖ ≤ (B / (R / 2)) * ‖z 0 - z₀ 0‖ := by
            rw [Filter.frequently_iff]
            intro W hW
            have hball_w : ball (Fin.tail z₀) (R / 2) ∈ 𝓝 (Fin.tail z) :=
              isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hz_tail_R2)
            obtain ⟨w, hwl, hwW, hwR2⟩ := (dense_ne_mvPolynomial_eval hlead).inter_nhds_nonempty
              (Filter.inter_mem hW hball_w)
            refine ⟨w, hwW, ?_⟩
            have hw_holo : DifferentiableOn ℂ (fun s : ℂ ↦ G_fn s w) (ball (z₀ 0) R) := by
              intro s hs
              have hsw_ball : (Fin.cons s w : Fin (n + 1) → ℂ) ∈ ball z₀ R := by
                rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hR]
                intro i; cases i using Fin.cases with
                | zero => simpa [Metric.mem_ball, dist_eq_norm] using hs
                | succ m =>
                  rw [Metric.mem_ball, dist_eq_norm] at hwR2
                  simpa [Fin.tail] using
                    (norm_le_pi_norm (w - Fin.tail z₀) m).trans_lt (hwR2.trans (half_lt_self hR))
              have hPsw : MvPolynomial.eval (Fin.cons s w) P ≠ 0 := by
                rw [heval_indep]; exact hwl
              let insCLM : ℂ →L[ℂ] (Fin (n + 1) → ℂ) :=
                LinearMap.toContinuousLinearMap
                  { toFun := fun t ↦ (Fin.cons t 0 : Fin (n + 1) → ℂ)
                    map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
                    map_smul' := fun c a ↦ by ext i; cases i using Fin.cases <;> simp }
              have hd_s : DifferentiableAt ℂ (fun t : ℂ ↦ f (Fin.cons t w)) s := by
                have heq_t : (fun t : ℂ ↦ f (Fin.cons t w)) =
                    fun t ↦ f ((Fin.cons 0 w : Fin (n + 1) → ℂ) + insCLM t) := by
                  ext t; congr 1; ext i; cases i using Fin.cases <;> simp [insCLM]
                rw [heq_t]
                have hsh : (Fin.cons 0 w : Fin (n + 1) → ℂ) + insCLM s = Fin.cons s w := by
                  ext i; cases i using Fin.cases <;> simp [insCLM]
                have hd_at :
                    DifferentiableAt ℂ f ((Fin.cons 0 w : Fin (n + 1) → ℂ) + insCLM s) := by
                  rw [hsh]; exact hd (Fin.cons s w) hPsw
                exact hd_at.comp s ((differentiableAt_const _).add insCLM.differentiableAt)
              exact (hd_s.congr_of_eventuallyEq
                (Filter.EventuallyEq.of_eq (funext fun t ↦ hG_eq t w hwl))).differentiableWithinAt
            have hderiv_bnd : ∀ s' ∈ ball (z₀ 0) (R / 2),
                ‖deriv (fun s : ℂ ↦ G_fn s w) s'‖ ≤ B / (R / 2) := by
              intro s' hs'
              have hsub : closedBall s' (R / 2) ⊆ ball (z₀ 0) R := by
                intro t ht
                rw [Metric.mem_closedBall, dist_eq_norm] at ht
                rw [Metric.mem_ball, dist_eq_norm] at hs' ⊢
                calc ‖t - z₀ 0‖ = ‖(t - s') + (s' - z₀ 0)‖ := by ring_nf
                  _ ≤ ‖t - s'‖ + ‖s' - z₀ 0‖ := norm_add_le _ _
                  _ < R / 2 + R / 2 := add_lt_add_of_le_of_lt ht hs'
                  _ = R := add_halves R
              refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR2
                (hw_holo.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
                fun t ht ↦ ?_
              rw [hG_eq t w hwl]
              have htw_ball : (Fin.cons t w : Fin (n + 1) → ℂ) ∈ ball z₀ R := by
                rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hR]
                intro i; cases i using Fin.cases with
                | zero =>
                  have ht_ball : t ∈ ball (z₀ 0) R := hsub (sphere_subset_closedBall ht)
                  simpa [Metric.mem_ball, dist_eq_norm] using ht_ball
                | succ m =>
                  rw [Metric.mem_ball, dist_eq_norm] at hwR2
                  simpa [Fin.tail] using
                    (norm_le_pi_norm (w - Fin.tail z₀) m).trans_lt (hwR2.trans (half_lt_self hR))
              exact (hM ⟨Fin.cons t w, htw_ball, rfl⟩).trans (le_max_left M 0)
            have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
              (fun s' hs' ↦ hw_holo.differentiableAt (isOpen_ball.mem_nhds
                (ball_subset_ball (half_le_self hR.le) hs')))
              hderiv_bnd (convex_ball (z₀ 0) (R / 2))
              (mem_ball_self hR2) (by simpa [Metric.mem_ball, dist_eq_norm] using hz0_R2)
            simpa [dist_eq_norm] using hmvt
          exact isClosed_le ((hG_diff (z 0)).continuous.sub (hG_diff (z₀ 0)).continuous).norm
            continuous_const |>.mem_of_frequently_of_tendsto hfreq tendsto_id
        have hstep2 : ‖G_fn (z₀ 0) (Fin.tail z) - G_fn (z₀ 0) (Fin.tail z₀)‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ₁_prop hz_tail_δ₁
        have hstep1' : (B / (R / 2)) * ‖z 0 - z₀ 0‖ < ε / 2 := by
          have hmul : slope * ‖z 0 - z₀ 0‖ < ε / 2 := (lt_div_iff₀' hsl).mp hz0_sl
          have hle : (B / (R / 2)) * ‖z 0 - z₀ 0‖ ≤ slope * ‖z 0 - z₀ 0‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [slope]; linarith) (norm_nonneg _)
          linarith
        calc ‖g_ext z - g_ext z₀‖
            = ‖(G_fn (z 0) (Fin.tail z) - G_fn (z₀ 0) (Fin.tail z)) +
                (G_fn (z₀ 0) (Fin.tail z) - G_fn (z₀ 0) (Fin.tail z₀))‖ := by
              dsimp [g_ext]; ring_nf
          _ ≤ ‖G_fn (z 0) (Fin.tail z) - G_fn (z₀ 0) (Fin.tail z)‖ +
                ‖G_fn (z₀ 0) (Fin.tail z) - G_fn (z₀ 0) (Fin.tail z₀)‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hstep1.trans hstep1'.le) hstep2
          _ = ε := add_halves ε
      have hg_an : AnalyticOnNhd ℂ g_ext univ := by
        refine hg_cont.continuousOn.analyticOnNhd_of_differentiableAt_update isOpen_univ ?_
        intro y _ i
        cases i using Fin.cases with
        | succ j =>
          have heq_upd : (fun x : ℂ ↦ g_ext (Function.update y j.succ x)) =
              fun x ↦ G_fn (y 0) (Function.update (Fin.tail y) j x) := by
            ext x
            dsimp [g_ext]
            have h0 : Function.update y j.succ x 0 = y 0 :=
              Function.update_of_ne (Fin.succ_ne_zero j).symm x y
            have ht : Fin.tail (Function.update y j.succ x) = Function.update (Fin.tail y) j x := by
              ext m; simp [Fin.tail, Function.update_apply]
            rw [h0, ht]
          rw [heq_upd]
          have hcomp_eq : (fun x : ℂ ↦ G_fn (y 0) (Function.update (Fin.tail y) j x)) =
              fun x ↦ G_fn (y 0) (Fin.tail y + (x - y j.succ) • Pi.single j 1) := by
            ext x; congr 1; ext m
            by_cases hjm : j = m <;> simp [eq_comm, Fin.tail, hjm]
          rw [hcomp_eq]
          have hd_at : DifferentiableAt ℂ (G_fn (y 0))
              (Fin.tail y + (y j.succ - y j.succ) • Pi.single j 1) := by
            simpa using hG_diff (y 0) (Fin.tail y)
          exact hd_at.comp (y j.succ)
            ((differentiableAt_const _).add ((differentiableAt_id.sub_const _).smul_const _))
        | zero =>
          have heq_upd : (fun x : ℂ ↦ g_ext (Function.update y 0 x)) =
              fun x ↦ G_fn x (Fin.tail y) := by
            ext x
            dsimp [g_ext]
            have h0 : Function.update y 0 x 0 = x := Function.update_self 0 x y
            have ht : Fin.tail (Function.update y 0 x) = Fin.tail y := by
              ext m; simp [Fin.tail]
            rw [h0, ht]
          rw [heq_upd]
          have hmem_cl : Fin.tail y ∈ closure {w : Fin n → ℂ | MvPolynomial.eval w lead ≠ 0} := by
            rw [(dense_ne_mvPolynomial_eval hlead).closure_eq]; exact mem_univ _
          obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
          have hunif : TendstoUniformlyOn (fun k (s : ℂ) ↦ G_fn s (u k))
              (fun s ↦ G_fn s (Fin.tail y)) atTop (closedBall (y 0) 1) := by
            have hjoint_cont : Continuous (fun p : ℂ × (Fin n → ℂ) ↦ G_fn p.1 p.2) := by
              let consHomeo : ℂ × (Fin n → ℂ) → Fin (n + 1) → ℂ := fun p ↦ Fin.cons p.1 p.2
              have hcons_cont : Continuous consHomeo :=
                continuous_pi fun m ↦ by cases m using Fin.cases with
                  | zero => exact continuous_fst
                  | succ r => exact (continuous_apply r).comp continuous_snd
              exact hg_cont.comp hcons_cont
            rw [Metric.tendstoUniformlyOn_iff]
            intro ε hε
            let K := closedBall (y 0) 1 ×ˢ (insert (Fin.tail y) (range u))
            have hK_comp : IsCompact K :=
              (isCompact_closedBall (y 0) 1).prod hu_lim.isCompact_insert_range
            have huc := hK_comp.uniformContinuousOn_of_continuous hjoint_cont.continuousOn
            rw [Metric.uniformContinuousOn_iff] at huc
            obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
            filter_upwards [hu_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))]
              with k hk s hs
            have hdist' : dist (s, Fin.tail y) (s, u k) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
              simpa [Metric.mem_ball] using hk
            exact hδ_prop (s, Fin.tail y) ⟨hs, Or.inl rfl⟩ (s, u k)
              ⟨hs, Or.inr ⟨k, rfl⟩⟩ hdist'
          have hdiff_on : DifferentiableOn ℂ (fun s : ℂ ↦ G_fn s (Fin.tail y)) (ball (y 0) 1) := by
            refine (hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
              (Filter.Eventually.of_forall fun k s _ ↦ ?_) isOpen_ball
            have hPsu : MvPolynomial.eval (Fin.cons s (u k)) P ≠ 0 := by
              rw [heval_indep]; exact hu_mem k
            let insCLM : ℂ →L[ℂ] (Fin (n + 1) → ℂ) :=
              LinearMap.toContinuousLinearMap
                { toFun := fun t ↦ (Fin.cons t 0 : Fin (n + 1) → ℂ)
                  map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
                  map_smul' := fun c a ↦ by ext i; cases i using Fin.cases <;> simp }
            have hd_s : DifferentiableAt ℂ (fun t : ℂ ↦ f (Fin.cons t (u k))) s := by
              have heq_t : (fun t : ℂ ↦ f (Fin.cons t (u k))) =
                  fun t ↦ f ((Fin.cons 0 (u k) : Fin (n + 1) → ℂ) + insCLM t) := by
                ext t; congr 1; ext i; cases i using Fin.cases <;> simp [insCLM]
              rw [heq_t]
              have hsh : (Fin.cons 0 (u k) : Fin (n + 1) → ℂ) + insCLM s = Fin.cons s (u k) := by
                ext i; cases i using Fin.cases <;> simp [insCLM]
              have hd_at :
                  DifferentiableAt ℂ f ((Fin.cons 0 (u k) : Fin (n + 1) → ℂ) + insCLM s) := by
                rw [hsh]; exact hd (Fin.cons s (u k)) hPsu
              exact hd_at.comp s ((differentiableAt_const _).add insCLM.differentiableAt)
            exact (hd_s.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq
              (funext fun t ↦ hG_eq t (u k) (hu_mem k)))).differentiableWithinAt
          exact (hdiff_on.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
      refine ⟨g_ext, fun z ↦ (hg_an z (mem_univ z)).differentiableAt, fun z hPz ↦ ?_⟩
      have hzl : MvPolynomial.eval (Fin.tail z) lead ≠ 0 := by
        have hPz' : MvPolynomial.eval (Fin.cons (z 0) (Fin.tail z)) P ≠ 0 := by
          simpa [Fin.cons_self_tail] using hPz
        rwa [heval_indep] at hPz'
      dsimp [g_ext]
      rw [hG_eq (z 0) (Fin.tail z) hzl]
      simp [Fin.cons_self_tail]
    · have hdeg_pos : 0 < Qpoly.natDegree := Nat.pos_of_ne_zero hdeg0
      have hslice_ext := slice_removable_extension P hloc hd
      let g_fn : (Fin n → ℂ) → ℂ → ℂ := fun w ↦
        if hw : MvPolynomial.eval w lead ≠ 0 then (hslice_ext w hw).choose else fun _ ↦ 0
      have hg_diff : ∀ w, MvPolynomial.eval w lead ≠ 0 → Differentiable ℂ (g_fn w) := fun w hw ↦ by
        dsimp only [g_fn]; rw [dite_eq_left_of_eq_true (eq_true hw)]
        exact (hslice_ext w hw).choose_spec.1
      have hg_eq : ∀ w, MvPolynomial.eval w lead ≠ 0 →
          ∀ s, MvPolynomial.eval (Fin.cons s w) P ≠ 0 → g_fn w s = f (Fin.cons s w) := fun w hw ↦ by
        dsimp only [g_fn]; rw [dite_eq_left_of_eq_true (eq_true hw)]
        exact (hslice_ext w hw).choose_spec.2
      have hg_joint := slice_joint_differentiableAt P lead rfl hd g_fn hg_diff hg_eq
      have hslice_holo : ∀ ζ : ℂ, ∃ G_ζ : (Fin n → ℂ) → ℂ, Differentiable ℂ G_ζ ∧
          ∀ w : Fin n → ℂ, MvPolynomial.eval w lead ≠ 0 → G_ζ w = g_fn w ζ := by
        intro ζ
        refine exists_differentiable_eqOn_of_ne_poly_zero (n := n) hlead
          (fun w₀ ↦ ?_)
          (fun w₀ hw₀ ↦ (hg_joint ζ w₀ hw₀).comp w₀
            ((differentiableAt_const ζ).prodMk differentiableAt_id))
        obtain ⟨R, hR, M, hM⟩ := hloc (Fin.cons ζ w₀)
        refine ⟨R, hR, max M 0, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        by_cases hwl : MvPolynomial.eval w lead ≠ 0
        · have hdense_slice : Dense {s : ℂ | MvPolynomial.eval (Fin.cons s w) P ≠ 0} := by
            have hne_s : (Qpoly.map (MvPolynomial.eval w)) ≠ 0 := fun h0 ↦ by
              have hlc := congrArg (fun p : Polynomial ℂ ↦ p.coeff Qpoly.natDegree) h0
              simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero]
                at hlc
              exact hwl hlc
            dsimp only [Qpoly] at hne_s
            have heq_set : {s : ℂ | MvPolynomial.eval (Fin.cons s w) P ≠ 0} =
                ((Qpoly.map (MvPolynomial.eval w)).roots.toFinset : Set ℂ)ᶜ := by
              ext s
              dsimp only [Qpoly]
              simp only [mem_ofPred_eq, mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
                Polynomial.mem_roots hne_s, Polynomial.IsRoot.def, ← eval_finSuccEquiv_map P w s]
            rw [heq_set]
            exact (Finset.countable_toSet _).dense_compl ℂ
          have hfreq : ∃ᶠ s in 𝓝 ζ, ‖g_fn w s‖ ≤ max M 0 := by
            rw [Filter.frequently_iff]
            intro W hW
            have hball_s : {s : ℂ | (Fin.cons s w : Fin (n + 1) → ℂ) ∈ ball (Fin.cons ζ w₀) R} ∈
                𝓝 ζ := by
              have hcont_s : Continuous (fun s : ℂ ↦ (Fin.cons s w : Fin (n + 1) → ℂ)) :=
                continuous_pi fun i ↦ by cases i using Fin.cases with
                  | zero => exact continuous_id
                  | succ m => exact continuous_const
              refine (isOpen_ball.preimage hcont_s).mem_nhds ?_
              rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
              have hdiff_v : (Fin.cons ζ w : Fin (n + 1) → ℂ) - Fin.cons ζ w₀ =
                  (Fin.cons 0 (w - w₀) : Fin (n + 1) → ℂ) := by
                ext i; cases i using Fin.cases <;> simp
              rw [hdiff_v, pi_norm_lt_iff hR]
              intro i; cases i using Fin.cases with
              | zero => simpa using hR
              | succ m =>
                rw [Metric.mem_ball, dist_eq_norm] at hw
                simpa using (norm_le_pi_norm (w - w₀) m).trans_lt hw
            obtain ⟨s, hsP, hsW, hsb⟩ :=
              hdense_slice.inter_nhds_nonempty (Filter.inter_mem hW hball_s)
            refine ⟨s, hsW, ?_⟩
            rw [hg_eq w hwl s hsP]
            exact (hM ⟨Fin.cons s w, hsb, rfl⟩).trans (le_max_left M 0)
          exact isClosed_le (hg_diff w hwl).continuous.norm
            continuous_const |>.mem_of_frequently_of_tendsto hfreq tendsto_id
        · change ‖(if hw : MvPolynomial.eval w lead ≠ 0 then
            (hslice_ext w hw).choose else fun _ ↦ 0) ζ‖ ≤ max M 0
          rw [dite_eq_right_of_eq_false (eq_false hwl)]
          simp
      choose G_fn hG_diff hG_eq using hslice_holo
      let lead_lift : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.rename Fin.succ lead
      have hlead_lift : lead_lift ≠ 0 := fun h0 ↦
        hlead ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective n))
          (by dsimp [lead_lift] at h0; rw [h0, map_zero]))
      have hdeg_drop : lead_lift.totalDegree < P.totalDegree := by
        have hren : lead_lift.totalDegree ≤ lead.totalDegree :=
          MvPolynomial.totalDegree_rename_le Fin.succ lead
        have hlt := lead_totalDegree_add_natDegree_le P
        dsimp [lead, Qpoly] at hren hlt hdeg_pos
        omega
      have heval_lift : ∀ z : Fin (n + 1) → ℂ,
          MvPolynomial.eval z lead_lift = MvPolynomial.eval (Fin.tail z) lead := fun z ↦ by
        simp [lead_lift, MvPolynomial.eval_rename]
        rfl
      let F_raw : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ G_fn (z 0) (Fin.tail z)
      have hlead_lift_open : IsOpen {z : Fin (n + 1) → ℂ | MvPolynomial.eval z lead_lift ≠ 0} :=
        isOpen_ne.preimage (MvPolynomial.differentiable_eval lead_lift).continuous
      have hF_diff : ∀ z : Fin (n + 1) → ℂ,
          MvPolynomial.eval z lead_lift ≠ 0 → DifferentiableAt ℂ F_raw z := by
        intro z hzl
        have hzl' : MvPolynomial.eval (Fin.tail z) lead ≠ 0 := by rwa [heval_lift] at hzl
        have hjoin_z :
            DifferentiableAt ℂ (fun y : Fin (n + 1) → ℂ ↦ g_fn (Fin.tail y) (y 0)) z := by
          let pairCLM : (Fin (n + 1) → ℂ) →L[ℂ] ℂ × (Fin n → ℂ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun y ↦ (y 0, Fin.tail y)
                map_add' := fun a b ↦ by ext <;> simp [Fin.tail]
                map_smul' := fun c a ↦ by ext <;> simp [Fin.tail] }
          exact (hg_joint (z 0) (Fin.tail z) hzl').comp z pairCLM.differentiableAt
        refine hjoin_z.congr_of_eventuallyEq ?_
        filter_upwards [hlead_lift_open.mem_nhds hzl] with y hyl
        have hyl' : MvPolynomial.eval (Fin.tail y) lead ≠ 0 := by rwa [heval_lift] at hyl
        exact hG_eq (y 0) (Fin.tail y) hyl'
      have hF_loc : ∀ z₀ : Fin (n + 1) → ℂ, ∃ r > 0, BddAbove (norm ∘ F_raw '' ball z₀ r) := by
        intro z₀
        obtain ⟨R, hR, M, hM⟩ := hloc z₀
        refine ⟨R, hR, max M 0, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hcont_w : Continuous (fun w : Fin n → ℂ ↦ (Fin.cons (z 0) w : Fin (n + 1) → ℂ)) :=
          continuous_pi fun i ↦ by cases i using Fin.cases with
            | zero => exact continuous_const
            | succ m => exact continuous_apply m
        have hfreq_w : ∃ᶠ w in 𝓝 (Fin.tail z), ‖G_fn (z 0) w‖ ≤ max M 0 := by
          rw [Filter.frequently_iff]
          intro W hW
          have hball_w : {w : Fin n → ℂ | (Fin.cons (z 0) w : Fin (n + 1) → ℂ) ∈ ball z₀ R} ∈
              𝓝 (Fin.tail z) := by
            refine (isOpen_ball.preimage hcont_w).mem_nhds ?_
            simpa [Fin.cons_self_tail] using hz
          obtain ⟨w, hwl, hwW, hwb⟩ := (dense_ne_mvPolynomial_eval hlead).inter_nhds_nonempty
            (Filter.inter_mem hW hball_w)
          refine ⟨w, hwW, ?_⟩
          rw [hG_eq (z 0) w hwl]
          have hdense_slice : Dense {s : ℂ | MvPolynomial.eval (Fin.cons s w) P ≠ 0} := by
            have hne_s : (Qpoly.map (MvPolynomial.eval w)) ≠ 0 := fun h0 ↦ by
              have hlc := congrArg (fun p : Polynomial ℂ ↦ p.coeff Qpoly.natDegree) h0
              simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero]
                at hlc
              exact hwl hlc
            dsimp only [Qpoly] at hne_s
            have heq_set : {s : ℂ | MvPolynomial.eval (Fin.cons s w) P ≠ 0} =
                ((Qpoly.map (MvPolynomial.eval w)).roots.toFinset : Set ℂ)ᶜ := by
              ext s
              dsimp only [Qpoly]
              simp only [mem_ofPred_eq, mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
                Polynomial.mem_roots hne_s, Polynomial.IsRoot.def, ← eval_finSuccEquiv_map P w s]
            rw [heq_set]
            exact (Finset.countable_toSet _).dense_compl ℂ
          have hfreq_s : ∃ᶠ s in 𝓝 (z 0), ‖g_fn w s‖ ≤ max M 0 := by
            rw [Filter.frequently_iff]
            intro V hV
            have hcont_s : Continuous (fun s : ℂ ↦ (Fin.cons s w : Fin (n + 1) → ℂ)) :=
              continuous_pi fun i ↦ by cases i using Fin.cases with
                | zero => exact continuous_id
                | succ m => exact continuous_const
            have hball_s : {s : ℂ | (Fin.cons s w : Fin (n + 1) → ℂ) ∈ ball z₀ R} ∈ 𝓝 (z 0) :=
              (isOpen_ball.preimage hcont_s).mem_nhds hwb
            obtain ⟨s, hsP, hsV, hsb⟩ := hdense_slice.inter_nhds_nonempty
              (Filter.inter_mem hV hball_s)
            refine ⟨s, hsV, ?_⟩
            rw [hg_eq w hwl s hsP]
            exact (hM ⟨Fin.cons s w, hsb, rfl⟩).trans (le_max_left M 0)
          exact isClosed_le (hg_diff w hwl).continuous.norm
            continuous_const |>.mem_of_frequently_of_tendsto hfreq_s tendsto_id
        exact isClosed_le (hG_diff (z 0)).continuous.norm
          continuous_const |>.mem_of_frequently_of_tendsto hfreq_w tendsto_id
      obtain ⟨g_ext, hg_ext_diff, hg_ext_eq⟩ :=
        exists_differentiable_eqOn_of_ne_poly_zero (n := n + 1) hlead_lift hF_loc hF_diff
      refine ⟨g_ext, hg_ext_diff, fun z hPz ↦ ?_⟩
      have hcont_w : Continuous (fun w : Fin n → ℂ ↦ (Fin.cons (z 0) w : Fin (n + 1) → ℂ)) :=
        continuous_pi fun i ↦ by cases i using Fin.cases with
          | zero => exact continuous_const
          | succ m => exact continuous_apply m
      have hfreq : ∃ᶠ w in 𝓝 (Fin.tail z), g_ext (Fin.cons (z 0) w) = f (Fin.cons (z 0) w) := by
        rw [Filter.frequently_iff]
        intro W hW
        have hball_w : {w : Fin n → ℂ | Fin.cons (z 0) w ∈ {y | MvPolynomial.eval y P ≠ 0}} ∈
            𝓝 (Fin.tail z) := by
          refine (hP_open.preimage hcont_w).mem_nhds ?_
          simpa [Fin.cons_self_tail] using hPz
        obtain ⟨w, hwl, hwW, hwP⟩ := (dense_ne_mvPolynomial_eval hlead).inter_nhds_nonempty
          (Filter.inter_mem hW hball_w)
        refine ⟨w, hwW, ?_⟩
        have hwl_lift : MvPolynomial.eval (Fin.cons (z 0) w) lead_lift ≠ 0 := by
          rw [heval_lift]; simpa using hwl
        rw [hg_ext_eq _ hwl_lift]
        dsimp only [F_raw]
        simp only [Fin.cons_zero, Fin.tail_cons]
        rw [hG_eq (z 0) w hwl, hg_eq w hwl (z 0) hwP]
      have hcont_lhs : ContinuousAt (fun w : Fin n → ℂ ↦ g_ext (Fin.cons (z 0) w)) (Fin.tail z) :=
        (hg_ext_diff.continuous.comp hcont_w).continuousAt
      have hcont_rhs : ContinuousAt (fun w : Fin n → ℂ ↦ f (Fin.cons (z 0) w)) (Fin.tail z) := by
        have hd_z : DifferentiableAt ℂ f (Fin.cons (z 0) (Fin.tail z)) := by
          simpa [Fin.cons_self_tail] using hd z hPz
        exact hd_z.continuousAt.comp hcont_w.continuousAt
      have heq_z : g_ext (Fin.cons (z 0) (Fin.tail z)) = f (Fin.cons (z 0) (Fin.tail z)) :=
        tendsto_nhds_unique_of_frequently_eq hcont_lhs hcont_rhs hfreq
      simpa [Fin.cons_self_tail] using heq_z
termination_by n P _ _ _ => (n, P.totalDegree)

end Complex
