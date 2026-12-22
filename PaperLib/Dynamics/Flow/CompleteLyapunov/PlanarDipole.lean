module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Explicit Complete Lyapunov Base Cases and Planar Dipole Completeness Sharpness

This module establishes explicit benchmark base cases and completeness-sharpness counterexamples for
open-domain continuous-gauge Conley chain recurrence and complete $C^l$-Lyapunov functions on
Euclidean spaces under standard Lean axioms:

1. **Constant drift on $\mathbb{R}^n$ (`ODE.isCompleteOn_const_drift`,
   `ODE.localFlow_const_drift`, `ODE.chainRecurrentSetOn_const_drift_eq_empty`,
   `ODE.isCompleteLyapunovOn_const_drift`)**:
   for any $v \in \mathbb{R}^n$, the constant vector field $X(x) = v$ is smooth and complete on
   $\mathbb{R}^n$ with global flow $\Phi_t(x) = x + t v$; when $v \neq 0$, its chain-recurrent set
   is $\mathcal{R}_X = \emptyset$ and $\tau(x) = -\langle x, v \rangle / \|v\|^2$ is a complete
   $C^\infty$-Lyapunov function with $\nabla \tau(x) = -\|v\|^{-2} v$ and $\dot{\tau}_X(x) = -1$.
2. **Linear contraction and expansion on $\mathbb{R}^n$
   (`ODE.isCompleteOn_linear_contraction`, `ODE.localFlow_linear_contraction`,
   `ODE.chainRecurrentSetOn_linear_contraction`, `ODE.isCompleteLyapunovOn_linear_contraction`,
   `ODE.isCompleteOn_linear_expansion`, `ODE.localFlow_linear_expansion`,
   `ODE.chainRecurrentSetOn_linear_expansion`, `ODE.isCompleteLyapunovOn_linear_expansion`)**:
   for all $n \in \mathbb{N}$, the linear contraction $X(x) = -x$ and expansion $X_+(x) = x$ are
   complete on $\mathbb{R}^n$ with global flows $\Phi_t(x) = e^{-t} x$ and $\Phi^+_t(x) = e^t x$,
   both have chain-recurrent set $\{0\}$, and $\tau(x) = \frac{1}{2}\|x\|^2$ (respectively
   $\tau_-(x) = -\frac{1}{2}\|x\|^2$) is a complete $C^\infty$-Lyapunov function with orbital
   derivative $-\|x\|^2$.
3. **Completeness sharpness via the planar dipole flow on $\mathbb{R}^2$
   (`ODE.planarDipoleField`, `ODE.planarDipoleOrbit`,
   `ODE.not_isCompleteOn_planarDipoleField`,
   `ODE.eq_const_of_orbitalDeriv_planarDipoleField_nonpos`,
   `ODE.not_exists_isCompleteLyapunovOn_planarDipoleField`,
   `ODE.mem_chainRecurrentSetOn_smul_planarDipoleField_of_ne_zero`,
   `ODE.chainRecurrentSetOn_smul_planarDipoleField_eq_univ_of_isCompleteOn`)**:
   for the smooth polynomial vector field $X(x, y) = (y^2 - x^2, -2 x y)$ on $\mathbb{R}^2$:
   (a) the trajectory through $(-1, 0)$ is $\gamma(t) = (-(1 - t)^{-1}, 0)$ on maximal interval
       $(-\infty, 1)$, blowing up at $t = 1$, so $X$ is not complete on $\mathbb{R}^2$ and
       $(-1, 0) \notin \mathcal{R}_X$;
   (b) every $(x_0, y_0)$ with $y_0 \neq 0$ lies on an explicit global homoclinic trajectory
       $\gamma_{(x_0, y_0)} : \mathbb{R} \to \mathbb{R}^2$ tending to $(0, 0)$ as
       $t \to \pm\infty$;
   (c) every $C^1$ function $\tau : \mathbb{R}^2 \to \mathbb{R}$ with $\dot{\tau}_X \le 0$ is
       constant on $\mathbb{R}^2$;
   (d) consequently, $X$ admits no complete $C^1$-Lyapunov function (hence no complete
       $C^l$-Lyapunov function for any $l \ge 1$) on $\mathbb{R}^2$; and
   (e) for every positive $C^1$ scalar rescaling $f : \mathbb{R}^2 \to (0, \infty)$, every
       off-axis point $(x_0, y_0)$ ($y_0 \neq 0$) lies in $\mathcal{R}_{f X}$ because $f$ is
       bounded above and below along the homoclinic loop, so whenever $f X$ is complete on
       $\mathbb{R}^2$, its closed chain-recurrent set explodes to $\mathcal{R}_{f X} = \mathbb{R}^2
       \neq \mathcal{R}_X$.

## Main declarations

* `ODE.isCompleteOn_const_drift`, `ODE.localFlow_const_drift`,
  `ODE.chainRecurrentSetOn_const_drift_eq_empty`, `ODE.isCompleteLyapunovOn_const_drift`
* `ODE.isCompleteOn_linear_contraction`, `ODE.localFlow_linear_contraction`,
  `ODE.chainRecurrentSetOn_linear_contraction`, `ODE.isCompleteLyapunovOn_linear_contraction`
* `ODE.isCompleteOn_linear_expansion`, `ODE.localFlow_linear_expansion`,
  `ODE.chainRecurrentSetOn_linear_expansion`, `ODE.isCompleteLyapunovOn_linear_expansion`
* `ODE.planarDipoleField`, `ODE.contDiff_planarDipoleField`,
  `ODE.mem_localFlowDomain_planarDipoleField_neg_axis`,
  `ODE.localFlow_planarDipoleField_neg_axis`,
  `ODE.notMem_localFlowDomain_planarDipoleField_one`,
  `ODE.localFlowDomain_planarDipoleField_neg_axis_eq_Iio`,
  `ODE.not_isCompleteOn_planarDipoleField`,
  `ODE.notMem_chainRecurrentSetOn_planarDipoleField`
* `ODE.planarDipoleOrbit`, `ODE.hasDerivAt_planarDipoleOrbit`,
  `ODE.localFlow_planarDipoleField_of_ne_zero`,
  `ODE.tendsto_planarDipoleOrbit_atTop`, `ODE.tendsto_planarDipoleOrbit_atBot`
* `ODE.eq_const_of_orbitalDeriv_planarDipoleField_nonpos`,
  `ODE.gradient_eq_zero_of_orbitalDeriv_planarDipoleField_nonpos`,
  `ODE.orbitalDeriv_eq_zero_of_orbitalDeriv_planarDipoleField_nonpos`,
  `ODE.not_exists_isCompleteLyapunovOn_planarDipoleField_of_one_le`,
  `ODE.not_exists_isCompleteLyapunovOn_planarDipoleField`
* `ODE.mem_chainRecurrentSetOn_smul_planarDipoleField_of_ne_zero`,
  `ODE.chainRecurrentSetOn_smul_planarDipoleField_eq_univ_of_isCompleteOn`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace ODE

/-! ### Part 1: Constant drift on $\mathbb{R}^n$ -/

section ConstDrift

private lemma hasDerivAt_add_smul_const {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t :=
  (((hasDerivAt_id' t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)

/-- The constant vector field $X(x) = v$ on $\mathbb{R}^n$ is complete on $\mathbb{R}^n$. -/
theorem isCompleteOn_const_drift {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    IsCompleteOn Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) := by
  refine isCompleteOn_of_forall_exists_solution isOpen_univ contDiffOn_const fun p _ ↦ ?_
  exact ⟨fun t ↦ p + t • v, by simp, fun t ↦ ⟨mem_univ _, hasDerivAt_add_smul_const p v t⟩⟩

/-- Global flow of the constant vector field $X(x) = v$ on $\mathbb{R}^n$:
`localFlow Set.univ (fun _ ↦ v) t x = x + t • v`. -/
@[simp]
theorem localFlow_const_drift {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    localFlow Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) t x = x + t • v := by
  have hsol := subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (X := fun _ : EuclideanSpace ℝ (Fin n) ↦ v) contDiffOn_const isOpen_univ ordConnected_univ
    (mem_univ 0) (by simp : x + (0 : ℝ) • v = x)
    (fun s _ ↦ ⟨mem_univ _, hasDerivAt_add_smul_const x v s⟩)
  exact (hsol.2 (mem_univ t)).symm

/-- For any nonzero drift vector $v \in \mathbb{R}^n \setminus \{0\}$, the continuous-gauge
chain-recurrent set of $X(x) = v$ on $\mathbb{R}^n$ is empty. -/
theorem chainRecurrentSetOn_const_drift_eq_empty {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) :
    chainRecurrentSetOn Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_chainRecurrentSetOn_iff, isChainRecurrentOn_iff] at hp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  obtain ⟨m, pts, times, hch, h0, hm⟩ :=
    hp.2 1 one_pos (fun _ ↦ ‖v‖ / 2) continuousOn_const (fun _ _ ↦ half_pos hv_pos)
  have hstep : ∀ i < m, ⟪pts i, v⟫_ℝ + ‖v‖ ^ 2 / 2 ≤ ⟪pts (i + 1), v⟫_ℝ := by
    intro i hi
    have hti : 1 ≤ times i := hch.le_time hi
    have hdist : ‖pts i + times i • v - pts (i + 1)‖ ≤ ‖v‖ / 2 := by
      have hd := hch.dist_le hi
      rwa [localFlow_const_drift, dist_eq_norm] at hd
    have hcs : ⟪pts i + times i • v - pts (i + 1), v⟫_ℝ ≤ ‖v‖ ^ 2 / 2 := by
      calc ⟪pts i + times i • v - pts (i + 1), v⟫_ℝ
          ≤ ‖pts i + times i • v - pts (i + 1)‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖v‖ / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hdist hv_pos.le
        _ = ‖v‖ ^ 2 / 2 := by ring
    have hexp : ⟪pts i + times i • v - pts (i + 1), v⟫_ℝ =
        ⟪pts i, v⟫_ℝ + times i * ‖v‖ ^ 2 - ⟪pts (i + 1), v⟫_ℝ := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have htv : ‖v‖ ^ 2 ≤ times i * ‖v‖ ^ 2 := by nlinarith
    linarith
  have hind : ∀ k ≤ m, ⟪pts 0, v⟫_ℝ + (k : ℝ) * (‖v‖ ^ 2 / 2) ≤ ⟪pts k, v⟫_ℝ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m := hk
      have h1 := ih hk_lt.le
      have h2 := hstep k hk_lt
      push_cast
      linarith
  have hfinal := hind m le_rfl
  rw [h0, hm] at hfinal
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hch.one_le
  have hpos : 0 < (m : ℝ) * (‖v‖ ^ 2 / 2) := mul_pos (by linarith) (half_pos hv_sq_pos)
  linarith

private lemma const_drift_lyapunov_eq_toDual {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ -⟪x, v⟫_ℝ / ‖v‖ ^ 2) =
      ⇑(toDual ℝ (EuclideanSpace ℝ (Fin n)) (-(‖v‖ ^ 2)⁻¹ • v)) := by
  funext x
  rw [toDual_apply_apply, real_inner_smul_left, real_inner_comm]
  ring

/-- For $v \in \mathbb{R}^n \setminus \{0\}$, the linear function
$\tau(x) = -\langle x, v \rangle / \|v\|^2$ is a complete $C^\infty$-Lyapunov function for the
constant drift $X(x) = v$ on $\mathbb{R}^n$, with $\nabla \tau(x) = -(\|v\|^2)^{-1} v$ and
$\dot{\tau}_X(x) = -1$ for all $x \in \mathbb{R}^n$. -/
theorem isCompleteLyapunovOn_const_drift {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    IsCompleteLyapunovOn ⊤ Set.univ (fun _ ↦ v)
        (fun x : EuclideanSpace ℝ (Fin n) ↦ -⟪x, v⟫_ℝ / ‖v‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        gradient (fun y ↦ -⟪y, v⟫_ℝ / ‖v‖ ^ 2) x = -(‖v‖ ^ 2)⁻¹ • v) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Dynamics.orbitalDeriv (fun _ ↦ v) (fun y ↦ -⟪y, v⟫_ℝ / ‖v‖ ^ 2) x = -1) := by
  let w : EuclideanSpace ℝ (Fin n) := -(‖v‖ ^ 2)⁻¹ • v
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ -⟪y, v⟫_ℝ / ‖v‖ ^ 2) =
      ⇑(toDual ℝ (EuclideanSpace ℝ (Fin n)) w) := const_drift_lyapunov_eq_toDual v
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient (fun y ↦ -⟪y, v⟫_ℝ / ‖v‖ ^ 2) x = w := by
    intro x
    rw [hfn]
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) w).hasFDerivAt).gradient
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have horb : ∀ x : EuclideanSpace ℝ (Fin n),
      Dynamics.orbitalDeriv (fun _ ↦ v) (fun y ↦ -⟪y, v⟫_ℝ / ‖v‖ ^ 2) x = -1 := by
    intro x
    rw [Dynamics.orbitalDeriv_eq_inner_gradient, hgrad x]
    dsimp only [w]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul, inv_mul_cancel₀ hv_sq_ne]
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -⟪y, v⟫_ℝ / ‖v‖ ^ 2) Set.univ := by
    rw [hfn]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n)) w).contDiff.contDiffOn
  have hR : chainRecurrentSetOn Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) = ∅ :=
    chainRecurrentSetOn_const_drift_eq_empty hv
  have hcomp := (isCompleteLyapunovOn_of_orbitalDeriv_neg (l := ⊤) le_top isOpen_univ
    contDiffOn_const (isCompleteOn_const_drift v) hcd
    (by simp [hR])
    (fun p _ ↦ by rw [horb p]; norm_num)
    (by simp [hR])
    (by simp [hR])).1
  exact ⟨hcomp, hgrad, horb⟩

end ConstDrift

/-! ### Part 2: Linear contraction and expansion on $\mathbb{R}^n$ -/

section LinearFlows

private lemma isNowhereDense_singleton_real (r : ℝ) : IsNowhereDense ({r} : Set ℝ) := by
  rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : x + ε / 2 ∈ interior ({r} : Set ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : x + ε / 2 - x = ε / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hx1 : x = r := interior_subset hx
  have hx2 : x + ε / 2 = r := interior_subset hmem
  linarith

private lemma hasDerivAt_exp_neg_smul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • x) (-(Real.exp (-t) • x)) t :=
  (((hasDerivAt_neg' t).exp).smul_const x).congr_deriv (by rw [mul_neg_one, neg_smul])

/-- The linear contraction $X(x) = -x$ on $\mathbb{R}^n$ is complete on $\mathbb{R}^n$. -/
theorem isCompleteOn_linear_contraction {n : ℕ} :
    IsCompleteOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) := by
  refine isCompleteOn_of_forall_exists_solution isOpen_univ contDiff_id.neg.contDiffOn fun p _ ↦ ?_
  exact ⟨fun t ↦ Real.exp (-t) • p, by simp,
    fun t ↦ ⟨mem_univ _, hasDerivAt_exp_neg_smul p t⟩⟩

/-- Global flow of the linear contraction $X(x) = -x$ on $\mathbb{R}^n$:
`localFlow Set.univ (fun y ↦ -y) t x = Real.exp (-t) • x`. -/
@[simp, grind =]
theorem localFlow_linear_contraction {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    localFlow Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ -y) t x = Real.exp (-t) • x := by
  have hsol := subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (X := fun y : EuclideanSpace ℝ (Fin n) ↦ -y) contDiff_id.neg.contDiffOn isOpen_univ
    ordConnected_univ (mem_univ 0) (by simp : Real.exp (-(0 : ℝ)) • x = x)
    (fun s _ ↦ ⟨mem_univ _, hasDerivAt_exp_neg_smul x s⟩)
  exact (hsol.2 (mem_univ t)).symm

/-- For every $n \in \mathbb{N}$, the continuous-gauge chain-recurrent set of the linear
contraction $X(x) = -x$ on $\mathbb{R}^n$ is $\{0\}$. -/
theorem chainRecurrentSetOn_linear_contraction {n : ℕ} :
    chainRecurrentSetOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) = {0} := by
  ext p
  simp only [mem_chainRecurrentSetOn_iff, mem_singleton_iff]
  constructor
  · intro hp
    rw [isChainRecurrentOn_iff] at hp
    by_contra hp0
    have hr₀ : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    let ε₀ : ℝ := (1 - Real.exp (-1)) * ‖p‖ / 2
    have hε₀ : 0 < ε₀ := by
      dsimp only [ε₀]
      nlinarith
    let R : ℝ := (1 + Real.exp (-1)) * ‖p‖ / 2
    have hR_lt : R < ‖p‖ := by
      dsimp only [R]
      nlinarith
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp.2 1 one_pos (fun _ ↦ ε₀) continuousOn_const (fun _ _ ↦ hε₀)
    have hstep : ∀ i < m, ‖pts (i + 1)‖ ≤ Real.exp (-1) * ‖pts i‖ + ε₀ := by
      intro i hi
      have hti : 1 ≤ times i := hch.le_time hi
      have hexp_le : Real.exp (-times i) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hd := hch.dist_le hi
      rw [localFlow_linear_contraction] at hd
      have htri : ‖pts (i + 1)‖ ≤ ‖Real.exp (-times i) • pts i‖ +
          dist (Real.exp (-times i) • pts i) (pts (i + 1)) := by
        rw [dist_comm, dist_eq_norm]
        have h := norm_add_le (Real.exp (-times i) • pts i)
          (pts (i + 1) - Real.exp (-times i) • pts i)
        rwa [add_sub_cancel] at h
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at htri
      have hmul_le : Real.exp (-times i) * ‖pts i‖ ≤ Real.exp (-1) * ‖pts i‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      linarith
    have hind : ∀ k, 1 ≤ k → k ≤ m → ‖pts k‖ ≤ R := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ k ih =>
        have hk_lt : k < m := hkm
        have hstep_k := hstep k hk_lt
        by_cases hk0 : k = 0
        · subst hk0
          rw [h0] at hstep_k
          dsimp only [ε₀, R] at hstep_k ⊢
          linarith
        · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hprev : ‖pts k‖ ≤ R := ih hk_ge1 hk_lt.le
          have hmul : Real.exp (-1) * ‖pts k‖ ≤ Real.exp (-1) * ‖p‖ :=
            mul_le_mul_of_nonneg_left (hprev.trans hR_lt.le) hexp_pos.le
          dsimp only [ε₀, R] at hstep_k ⊢
          linarith
    have hfinal : ‖pts m‖ ≤ R := hind m hch.one_le le_rfl
    rw [hm] at hfinal
    linarith
  · rintro rfl
    exact isChainRecurrentOn_of_eq_zero isOpen_univ contDiff_id.neg.contDiffOn
      (mem_univ 0) neg_zero

/-- For every $n \in \mathbb{N}$, $\tau(x) = \frac{1}{2}\|x\|^2$ is a complete $C^\infty$-Lyapunov
function for the linear contraction $X(x) = -x$ on $\mathbb{R}^n$, with $\nabla \tau(x) = x$ and
$\dot{\tau}_X(x) = -\|x\|^2$ for all $x \in \mathbb{R}^n$. -/
theorem isCompleteLyapunovOn_linear_contraction {n : ℕ} :
    IsCompleteLyapunovOn ⊤ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ -x)
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        gradient (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Dynamics.orbitalDeriv (fun y ↦ -y) (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = -‖x‖ ^ 2) := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
    intro x
    have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
        fun y ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      funext y
      ring
    rw [hfn, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have horb : ∀ x : EuclideanSpace ℝ (Fin n),
      Dynamics.orbitalDeriv (fun y ↦ -y) (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = -‖x‖ ^ 2 := by
    intro x
    rw [Dynamics.orbitalDeriv_eq_inner_gradient, hgrad x, inner_neg_right,
      real_inner_self_eq_norm_sq]
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) Set.univ :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have hX : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) Set.univ :=
    contDiff_id.neg.contDiffOn
  have hR : chainRecurrentSetOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) = {0} :=
    chainRecurrentSetOn_linear_contraction
  have h0R : IsChainRecurrentOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) 0 := by
    rw [← mem_chainRecurrentSetOn_iff, hR]
    exact mem_singleton 0
  have hcomp := (isCompleteLyapunovOn_of_orbitalDeriv_neg (l := ⊤) le_top isOpen_univ
    hX isCompleteOn_linear_contraction hcd
    (fun p hp ↦ by
      rw [hR, mem_singleton_iff] at hp
      rw [hp, hgrad 0])
    (fun p hp ↦ by
      rw [hR, Set.mem_sdiff, mem_singleton_iff] at hp
      rw [horb p]
      exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hp.2)))
    (by
      rw [hR, image_singleton]
      exact isNowhereDense_singleton_real _)
    (fun p hp q hq ↦ by
      rw [hR, mem_singleton_iff] at hp hq
      subst hp hq
      exact ⟨fun _ ↦ h0R.chainTransitiveRelOn_self, fun _ ↦ rfl⟩)).1
  exact ⟨hcomp, hgrad, horb⟩

private lemma hasDerivAt_exp_smul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp s • x) (Real.exp t • x) t :=
  (((hasDerivAt_id' t).exp).smul_const x).congr_deriv (by rw [mul_one])

/-- The linear expansion $X_+(x) = x$ on $\mathbb{R}^n$ is complete on $\mathbb{R}^n$. -/
theorem isCompleteOn_linear_expansion {n : ℕ} :
    IsCompleteOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x) := by
  refine isCompleteOn_of_forall_exists_solution isOpen_univ contDiff_id.contDiffOn fun p _ ↦ ?_
  exact ⟨fun t ↦ Real.exp t • p, by simp, fun t ↦ ⟨mem_univ _, hasDerivAt_exp_smul p t⟩⟩

/-- Global flow of the linear expansion $X_+(x) = x$ on $\mathbb{R}^n$:
`localFlow Set.univ (fun y ↦ y) t x = Real.exp t • x`. -/
@[simp, grind =]
theorem localFlow_linear_expansion {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    localFlow Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ y) t x = Real.exp t • x := by
  have hsol := subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (X := fun y : EuclideanSpace ℝ (Fin n) ↦ y) contDiff_id.contDiffOn isOpen_univ
    ordConnected_univ (mem_univ 0) (by simp : Real.exp (0 : ℝ) • x = x)
    (fun s _ ↦ ⟨mem_univ _, hasDerivAt_exp_smul x s⟩)
  exact (hsol.2 (mem_univ t)).symm

/-- For every $n \in \mathbb{N}$, the continuous-gauge chain-recurrent set of the linear expansion
$X_+(x) = x$ on $\mathbb{R}^n$ is $\{0\}$. -/
theorem chainRecurrentSetOn_linear_expansion {n : ℕ} :
    chainRecurrentSetOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x) = {0} := by
  ext p
  simp only [mem_chainRecurrentSetOn_iff, mem_singleton_iff]
  constructor
  · intro hp
    rw [isChainRecurrentOn_iff] at hp
    by_contra hp0
    have hr₀ : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    let ε₀ : ℝ := (Real.exp 1 - 1) * ‖p‖ / 2
    have hε₀ : 0 < ε₀ := by
      dsimp only [ε₀]
      nlinarith
    let R : ℝ := (Real.exp 1 + 1) * ‖p‖ / 2
    have hR_gt : ‖p‖ < R := by
      dsimp only [R]
      nlinarith
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp.2 1 one_pos (fun _ ↦ ε₀) continuousOn_const (fun _ _ ↦ hε₀)
    have hstep : ∀ i < m, Real.exp 1 * ‖pts i‖ - ε₀ ≤ ‖pts (i + 1)‖ := by
      intro i hi
      have hti : 1 ≤ times i := hch.le_time hi
      have hexp_le : Real.exp 1 ≤ Real.exp (times i) := Real.exp_le_exp.mpr hti
      have hd := hch.dist_le hi
      rw [localFlow_linear_expansion] at hd
      have htri : ‖Real.exp (times i) • pts i‖ ≤
          dist (Real.exp (times i) • pts i) (pts (i + 1)) + ‖pts (i + 1)‖ := by
        rw [dist_eq_norm]
        simpa only [sub_add_cancel] using
          norm_add_le (Real.exp (times i) • pts i - pts (i + 1)) (pts (i + 1))
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at htri
      have hmul_le : Real.exp 1 * ‖pts i‖ ≤ Real.exp (times i) * ‖pts i‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      linarith
    have hind : ∀ k, 1 ≤ k → k ≤ m → R ≤ ‖pts k‖ := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ k ih =>
        have hk_lt : k < m := hkm
        have hstep_k := hstep k hk_lt
        by_cases hk0 : k = 0
        · subst hk0
          rw [h0] at hstep_k
          dsimp only [ε₀, R] at hstep_k ⊢
          linarith
        · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hprev : R ≤ ‖pts k‖ := ih hk_ge1 hk_lt.le
          have hmul : Real.exp 1 * ‖p‖ ≤ Real.exp 1 * ‖pts k‖ :=
            mul_le_mul_of_nonneg_left (hR_gt.le.trans hprev) hexp_pos.le
          dsimp only [ε₀, R] at hstep_k ⊢
          linarith
    have hfinal : R ≤ ‖pts m‖ := hind m hch.one_le le_rfl
    rw [hm] at hfinal
    linarith
  · rintro rfl
    exact isChainRecurrentOn_of_eq_zero isOpen_univ contDiff_id.contDiffOn (mem_univ 0) rfl

/-- For every $n \in \mathbb{N}$, $\tau_-(x) = -\frac{1}{2}\|x\|^2$ is a complete
$C^\infty$-Lyapunov function for the linear expansion $X_+(x) = x$ on $\mathbb{R}^n$, with
$\nabla \tau_-(x) = -x$ and $\dot{\tau}_{X_+}(x) = -\|x\|^2$ for all $x \in \mathbb{R}^n$. -/
theorem isCompleteLyapunovOn_linear_expansion {n : ℕ} :
    IsCompleteLyapunovOn ⊤ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
        (fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        gradient (fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x = -x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Dynamics.orbitalDeriv (fun y ↦ y) (fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x = -‖x‖ ^ 2) := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient (fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x = -x := by
    intro x
    have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) =
        fun y ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      funext y
      ring
    rw [hfn, TauCeti.gradient_mul_norm_sq_add, neg_one_smul]
  have horb : ∀ x : EuclideanSpace ℝ (Fin n),
      Dynamics.orbitalDeriv (fun y ↦ y) (fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) x = -‖x‖ ^ 2 := by
    intro x
    rw [Dynamics.orbitalDeriv_eq_inner_gradient, hgrad x, inner_neg_left,
      real_inner_self_eq_norm_sq]
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) Set.univ :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have hX : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x) Set.univ :=
    contDiff_id.contDiffOn
  have hR : chainRecurrentSetOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x) = {0} :=
    chainRecurrentSetOn_linear_expansion
  have h0R : IsChainRecurrentOn Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x) 0 := by
    rw [← mem_chainRecurrentSetOn_iff, hR]
    exact mem_singleton 0
  have hcomp := (isCompleteLyapunovOn_of_orbitalDeriv_neg (l := ⊤) le_top isOpen_univ
    hX isCompleteOn_linear_expansion hcd
    (fun p hp ↦ by
      rw [hR, mem_singleton_iff] at hp
      rw [hp, hgrad 0, neg_zero])
    (fun p hp ↦ by
      rw [hR, Set.mem_sdiff, mem_singleton_iff] at hp
      rw [horb p]
      exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hp.2)))
    (by
      rw [hR, image_singleton]
      exact isNowhereDense_singleton_real _)
    (fun p hp q hq ↦ by
      rw [hR, mem_singleton_iff] at hp hq
      subst hp hq
      exact ⟨fun _ ↦ h0R.chainTransitiveRelOn_self, fun _ ↦ rfl⟩)).1
  exact ⟨hcomp, hgrad, horb⟩

end LinearFlows

/-! ### Part 3: Completeness sharpness — the planar dipole flow on $\mathbb{R}^2$ -/

section PlanarDipole

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s : ℝ ↦ (![f s, g s] : Fin 2 → ℝ)) ![f', g'] t :=
    hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

private lemma tendsto_toLp_fin2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)))
      l (𝓝 (WithLp.toLp 2 ![a, b])) := by
  have hpi : Tendsto (fun x ↦ (![f x, g x] : Fin 2 → ℝ)) l (𝓝 ![a, b]) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _).comp hpi

private lemma toLp_zero_zero :
    (WithLp.toLp 2 ![(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  fin_cases i <;> rfl

private lemma eq_toLp_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    p = WithLp.toLp 2 ![p 0, p 1] := by
  ext i
  fin_cases i <;> rfl

/-- The planar dipole polynomial vector field
$X(x, y) = (y^2 - x^2,\; -2 x y)$ on $\mathbb{R}^2$. -/
def planarDipoleField (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 1 ^ 2 - p 0 ^ 2, -2 * p 0 * p 1]

/-- Definitional expansion of `ODE.planarDipoleField`. -/
lemma planarDipoleField_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarDipoleField p = WithLp.toLp 2 ![p 1 ^ 2 - p 0 ^ 2, -2 * p 0 * p 1] := by rfl

/-- First coordinate of `ODE.planarDipoleField`. -/
@[simp, grind =]
lemma planarDipoleField_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarDipoleField p 0 = p 1 ^ 2 - p 0 ^ 2 := by rfl

/-- Second coordinate of `ODE.planarDipoleField`. -/
@[simp, grind =]
lemma planarDipoleField_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarDipoleField p 1 = -2 * p 0 * p 1 := by rfl

/-- The origin is an equilibrium of `ODE.planarDipoleField`. -/
@[simp, grind =]
lemma planarDipoleField_zero : planarDipoleField 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Smoothness ($C^\infty$) of `ODE.planarDipoleField` on $\mathbb{R}^2$. -/
theorem contDiff_planarDipoleField : ContDiff ℝ ⊤ planarDipoleField := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have h0 : ContDiff ℝ ⊤ (fun v : Fin 2 → ℝ ↦ v 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : ContDiff ℝ ⊤ (fun v : Fin 2 → ℝ ↦ v 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hpoly : ContDiff ℝ ⊤
      (fun v : Fin 2 → ℝ ↦ (![v 1 ^ 2 - v 0 ^ 2, -2 * v 0 * v 1] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr (Fin.forall_fin_two.mpr
      ⟨(h1.pow 2).sub (h0.pow 2), (contDiff_const.mul h0).mul h1⟩)
  exact e.symm.contDiff.comp (hpoly.comp e.contDiff)

/-- `ODE.planarDipoleField` is $C^l$ on every subset $U \subseteq \mathbb{R}^2$. -/
theorem contDiffOn_planarDipoleField {l : ℕ∞} (U : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ l planarDipoleField U :=
  (contDiff_planarDipoleField.of_le le_top).contDiffOn

/-! #### (a) Finite-time blowup along the negative horizontal axis -/

private lemma hasDerivAt_dipole_neg_axis {t : ℝ} (ht : t ∈ Iio (1 : ℝ)) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![-(1 - s)⁻¹, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)))
      (planarDipoleField (WithLp.toLp 2 ![-(1 - t)⁻¹, (0 : ℝ)])) t := by
  have hsub_ne : 1 - t ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp ht).ne'
  have hd0 : HasDerivAt (fun s : ℝ ↦ -(1 - s)⁻¹)
      ((0 : ℝ) ^ 2 - (-(1 - t)⁻¹) ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    refine (h1.fun_inv hsub_ne).fun_neg.congr_deriv ?_
    field_simp
    ring
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-2 * (-(1 - t)⁻¹) * 0) t :=
    (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  exact hasDerivAt_toLp_fin2 hd0 hd1

/-- Every $t < 1$ belongs to the maximal flow domain of `ODE.planarDipoleField` starting at
$(-1, 0) \in \mathbb{R}^2$. -/
theorem mem_localFlowDomain_planarDipoleField_neg_axis {t : ℝ} (ht : t ∈ Iio (1 : ℝ)) :
    (t, (WithLp.toLp 2 ![-1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) ∈
      localFlowDomain Set.univ planarDipoleField := by
  have h0 : (WithLp.toLp 2 ![-(1 - (0 : ℝ))⁻¹, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![-1, (0 : ℝ)] := by
    ext i
    fin_cases i <;> norm_num
  exact (subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (contDiffOn_planarDipoleField Set.univ) isOpen_Iio ordConnected_Iio zero_lt_one h0
    (fun s hs ↦ ⟨mem_univ _, hasDerivAt_dipole_neg_axis hs⟩)).1 t ht

/-- Explicit trajectory of `ODE.planarDipoleField` through $(-1, 0)$ for $t < 1$:
`localFlow Set.univ planarDipoleField t (-1, 0) = (-(1 - t)⁻¹, 0)`. -/
theorem localFlow_planarDipoleField_neg_axis {t : ℝ} (ht : t ∈ Iio (1 : ℝ)) :
    localFlow Set.univ planarDipoleField t (WithLp.toLp 2 ![-1, (0 : ℝ)]) =
      WithLp.toLp 2 ![-(1 - t)⁻¹, 0] := by
  have h0 : (WithLp.toLp 2 ![-(1 - (0 : ℝ))⁻¹, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![-1, (0 : ℝ)] := by
    ext i
    fin_cases i <;> norm_num
  exact ((subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (contDiffOn_planarDipoleField Set.univ) isOpen_Iio ordConnected_Iio zero_lt_one h0
    (fun s hs ↦ ⟨mem_univ _, hasDerivAt_dipole_neg_axis hs⟩)).2 ht).symm

/-- Finite-time blowup at $t = 1$: the pair $(1, (-1, 0))$ does not belong to
`ODE.localFlowDomain Set.univ ODE.planarDipoleField`. -/
theorem notMem_localFlowDomain_planarDipoleField_one :
    ¬ ((1 : ℝ), (WithLp.toLp 2 ![-1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) ∈
      localFlowDomain Set.univ planarDipoleField := by
  let p_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
  intro h1
  have hcont : ContinuousAt (fun s ↦ localFlow Set.univ planarDipoleField s p_neg) 1 :=
    (hasDerivAt_localFlow isOpen_univ (contDiffOn_planarDipoleField Set.univ) h1).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  let M : ℝ := ‖localFlow Set.univ planarDipoleField 1 p_neg‖ + 1
  have hM_pos : 0 < M := by
    dsimp only [M]
    positivity
  let η : ℝ := min (δ / 2) ((M + 1)⁻¹)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (inv_pos.mpr (by linarith))
  let t : ℝ := 1 - η
  have ht_lt1 : t ∈ Iio (1 : ℝ) := by
    rw [mem_Iio]
    dsimp only [t]
    linarith
  have ht_dist : dist t 1 < δ := by
    rw [Real.dist_eq]
    have hsub : t - 1 = -η := by
      dsimp only [t]
      ring
    rw [hsub, abs_neg, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hfl_dist : dist (localFlow Set.univ planarDipoleField t p_neg)
      (localFlow Set.univ planarDipoleField 1 p_neg) < 1 := hball ht_dist
  have hnorm_lt : ‖localFlow Set.univ planarDipoleField t p_neg‖ < M := by
    have htri : ‖localFlow Set.univ planarDipoleField t p_neg‖ ≤
        dist (localFlow Set.univ planarDipoleField t p_neg)
          (localFlow Set.univ planarDipoleField 1 p_neg) +
          ‖localFlow Set.univ planarDipoleField 1 p_neg‖ := by
      rw [dist_eq_norm]
      simpa only [sub_add_cancel] using
        norm_add_le (localFlow Set.univ planarDipoleField t p_neg -
          localFlow Set.univ planarDipoleField 1 p_neg)
          (localFlow Set.univ planarDipoleField 1 p_neg)
    dsimp only [M]
    linarith
  have hnorm_eq : ‖localFlow Set.univ planarDipoleField t p_neg‖ = η⁻¹ := by
    dsimp only [p_neg]
    rw [localFlow_planarDipoleField_neg_axis ht_lt1]
    have h1t : 1 - t = η := by
      dsimp only [t]
      ring
    rw [h1t]
    have hsingle : (WithLp.toLp 2 ![-η⁻¹, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
        PiLp.single 2 (0 : Fin 2) (-η⁻¹) := by
      ext i
      fin_cases i <;> simp
    rw [hsingle, PiLp.norm_single, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
  have hη_le : η ≤ (M + 1)⁻¹ := min_le_right _ _
  have hM1_le : M + 1 ≤ η⁻¹ := (le_inv_comm₀ (by linarith : 0 < M + 1) hη_pos).mpr hη_le
  linarith

/-- The maximal existence interval of `ODE.planarDipoleField` at $(-1, 0)$ is $(-\infty, 1)$. -/
theorem localFlowDomain_planarDipoleField_neg_axis_eq_Iio :
    {t : ℝ | (t, (WithLp.toLp 2 ![-1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) ∈
      localFlowDomain Set.univ planarDipoleField} = Iio 1 := by
  refine Subset.antisymm (fun t ht ↦ ?_) (fun t ht ↦
    mem_localFlowDomain_planarDipoleField_neg_axis ht)
  change t < 1
  by_contra hge
  push Not at hge
  have h0 : (0 : ℝ) ∈ {s : ℝ | (s, (WithLp.toLp 2 ![-1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) ∈
      localFlowDomain Set.univ planarDipoleField} :=
    mem_localFlowDomain_planarDipoleField_neg_axis zero_lt_one
  have h1_mem := (ordConnected_localFlowDomain_slice Set.univ planarDipoleField
    (WithLp.toLp 2 ![-1, (0 : ℝ)])).out h0 ht ⟨zero_le_one, hge⟩
  exact notMem_localFlowDomain_planarDipoleField_one h1_mem

/-- The planar dipole vector field `ODE.planarDipoleField` is not complete on $\mathbb{R}^2$. -/
theorem not_isCompleteOn_planarDipoleField :
    ¬ IsCompleteOn Set.univ planarDipoleField := fun hc ↦
  notMem_localFlowDomain_planarDipoleField_one
    ((isCompleteOn_iff.mp hc) (WithLp.toLp 2 ![-1, (0 : ℝ)]) (mem_univ _) 1)

/-- Because the forward trajectory from $(-1, 0)$ blows up at $t = 1$, $(-1, 0)$ is not chain
recurrent for `ODE.planarDipoleField` on $\mathbb{R}^2$. -/
theorem notMem_chainRecurrentSetOn_planarDipoleField :
    (WithLp.toLp 2 ![-1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∉
      chainRecurrentSetOn Set.univ planarDipoleField := fun hp ↦
  notMem_localFlowDomain_planarDipoleField_one
    ((mem_chainRecurrentSetOn_iff.mp hp).mem_localFlowDomain_nonneg zero_le_one)

/-! #### (b) Explicit global homoclinic trajectories for $y_0 \neq 0$ -/

/-- Explicit trajectory curve of `ODE.planarDipoleField` through $(x_0, y_0) \in \mathbb{R}^2$:
$$\gamma_{(x_0, y_0)}(t) = \left(\frac{x_0 + t(x_0^2 + y_0^2)}{(1 + t x_0)^2 + t^2 y_0^2},\;
\frac{y_0}{(1 + t x_0)^2 + t^2 y_0^2}\right).$$ -/
def planarDipoleOrbit (x₀ y₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(x₀ + t * (x₀ ^ 2 + y₀ ^ 2)) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2),
      y₀ / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2)]

/-- Definitional expansion of `ODE.planarDipoleOrbit`. -/
lemma planarDipoleOrbit_def (x₀ y₀ t : ℝ) :
    planarDipoleOrbit x₀ y₀ t =
      WithLp.toLp 2
        ![(x₀ + t * (x₀ ^ 2 + y₀ ^ 2)) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2),
          y₀ / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2)] := by rfl

/-- First coordinate of `ODE.planarDipoleOrbit`. -/
@[simp, grind =]
lemma planarDipoleOrbit_apply_zero (x₀ y₀ t : ℝ) :
    planarDipoleOrbit x₀ y₀ t 0 =
      (x₀ + t * (x₀ ^ 2 + y₀ ^ 2)) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2) := by rfl

/-- Second coordinate of `ODE.planarDipoleOrbit`. -/
@[simp, grind =]
lemma planarDipoleOrbit_apply_one (x₀ y₀ t : ℝ) :
    planarDipoleOrbit x₀ y₀ t 1 =
      y₀ / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2) := by rfl

/-- Initial condition $\gamma_{(x_0, y_0)}(0) = (x_0, y_0)$ for `ODE.planarDipoleOrbit`. -/
@[simp, grind =]
theorem planarDipoleOrbit_zero (x₀ y₀ : ℝ) :
    planarDipoleOrbit x₀ y₀ 0 = WithLp.toLp 2 ![x₀, y₀] := by
  ext i
  fin_cases i <;> simp [planarDipoleOrbit]

private lemma dipole_denom_pos {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) (t : ℝ) :
    0 < (1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2 := by
  by_cases ht : t = 0
  · subst ht
    norm_num
  · have hpos : 0 < t ^ 2 * y₀ ^ 2 := mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_ne_zero hy₀)
    linarith [sq_nonneg (1 + t * x₀)]

private lemma hasDerivAt_dipole_denom (x₀ y₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s * x₀) ^ 2 + s ^ 2 * y₀ ^ 2)
      (2 * (x₀ + t * (x₀ ^ 2 + y₀ ^ 2))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * x₀) x₀ t :=
    (((hasDerivAt_id' t).mul_const x₀).const_add 1).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s * x₀) ^ 2) (2 * (1 + t * x₀) * x₀) t :=
    (hlin.fun_pow 2).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * y₀ ^ 2) (2 * t * y₀ ^ 2) t :=
    hsq.mul_const (y₀ ^ 2)
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- For $y_0 \neq 0$, `ODE.planarDipoleOrbit x₀ y₀` solves the autonomous ODE
$\gamma'(t) = X(\gamma(t))$ of `ODE.planarDipoleField` for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_planarDipoleOrbit {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) (t : ℝ) :
    HasDerivAt (planarDipoleOrbit x₀ y₀)
      (planarDipoleField (planarDipoleOrbit x₀ y₀ t)) t := by
  have hD_ne : (1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2 ≠ 0 := (dipole_denom_pos hy₀ t).ne'
  have hdD := hasDerivAt_dipole_denom x₀ y₀ t
  have hnum0 : HasDerivAt (fun s : ℝ ↦ x₀ + s * (x₀ ^ 2 + y₀ ^ 2)) (x₀ ^ 2 + y₀ ^ 2) t :=
    (((hasDerivAt_id' t).mul_const (x₀ ^ 2 + y₀ ^ 2)).const_add x₀).congr_deriv (by ring)
  have hd0 : HasDerivAt
      (fun s : ℝ ↦ (x₀ + s * (x₀ ^ 2 + y₀ ^ 2)) / ((1 + s * x₀) ^ 2 + s ^ 2 * y₀ ^ 2))
      (planarDipoleField (planarDipoleOrbit x₀ y₀ t) 0) t := by
    refine (hnum0.fun_div hdD hD_ne).congr_deriv ?_
    simp only [planarDipoleField_apply_zero, planarDipoleOrbit_apply_zero,
      planarDipoleOrbit_apply_one]
    field_simp
    ring
  have hd1 : HasDerivAt
      (fun s : ℝ ↦ y₀ / ((1 + s * x₀) ^ 2 + s ^ 2 * y₀ ^ 2))
      (planarDipoleField (planarDipoleOrbit x₀ y₀ t) 1) t := by
    refine ((hasDerivAt_const t y₀).fun_div hdD hD_ne).congr_deriv ?_
    simp only [planarDipoleField_apply_one, planarDipoleOrbit_apply_zero,
      planarDipoleOrbit_apply_one]
    field_simp
    ring
  have htot := hasDerivAt_toLp_fin2 hd0 hd1
  rwa [← eq_toLp_fin2 (planarDipoleField (planarDipoleOrbit x₀ y₀ t))] at htot

/-- Every point $(x_0, y_0) \in \mathbb{R}^2$ with $y_0 \neq 0$ has global existence interval
$\mathbb{R}$ under `ODE.planarDipoleField`. -/
theorem mem_localFlowDomain_planarDipoleField_of_ne_zero {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) (t : ℝ) :
    (t, (WithLp.toLp 2 ![x₀, y₀] : EuclideanSpace ℝ (Fin 2))) ∈
      localFlowDomain Set.univ planarDipoleField :=
  (subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (contDiffOn_planarDipoleField Set.univ) isOpen_univ ordConnected_univ (mem_univ 0)
    (planarDipoleOrbit_zero x₀ y₀)
    (fun s _ ↦ ⟨mem_univ _, hasDerivAt_planarDipoleOrbit hy₀ s⟩)).1 t (mem_univ t)

/-- For $y_0 \neq 0$ and all $t \in \mathbb{R}$, `ODE.localFlow` of `ODE.planarDipoleField` at
$(x_0, y_0)$ equals `ODE.planarDipoleOrbit x₀ y₀ t`. -/
theorem localFlow_planarDipoleField_of_ne_zero {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) (t : ℝ) :
    localFlow Set.univ planarDipoleField t (WithLp.toLp 2 ![x₀, y₀]) =
      planarDipoleOrbit x₀ y₀ t :=
  ((subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (contDiffOn_planarDipoleField Set.univ) isOpen_univ ordConnected_univ (mem_univ 0)
    (planarDipoleOrbit_zero x₀ y₀)
    (fun s _ ↦ ⟨mem_univ _, hasDerivAt_planarDipoleOrbit hy₀ s⟩)).2 (mem_univ t)).symm

/-- Forward homoclinic limit: for $y_0 \neq 0$,
$\lim_{t \to +\infty} \gamma_{(x_0, y_0)}(t) = (0, 0)$. -/
theorem tendsto_planarDipoleOrbit_atTop {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    Tendsto (planarDipoleOrbit x₀ y₀) atTop (𝓝 0) := by
  have hy_sq : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy₀
  have h0 : Tendsto
      (fun t : ℝ ↦ (x₀ + t * (x₀ ^ 2 + y₀ ^ 2)) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2))
      atTop (𝓝 0) := by
    let C₀ : ℝ := (|x₀| + (x₀ ^ 2 + y₀ ^ 2)) / y₀ ^ 2
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖(x₀ + t * (x₀ ^ 2 + y₀ ^ 2)) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2)‖ ≤ C₀ * t⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hD_pos : 0 < (1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2 := dipole_denom_pos hy₀ t
      have hD_ge : t ^ 2 * y₀ ^ 2 ≤ (1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2 := by
        linarith [sq_nonneg (1 + t * x₀)]
      have hr_nonneg : 0 ≤ x₀ ^ 2 + y₀ ^ 2 := by positivity
      have hnum_le : |x₀ + t * (x₀ ^ 2 + y₀ ^ 2)| ≤ t * (|x₀| + (x₀ ^ 2 + y₀ ^ 2)) := by
        calc |x₀ + t * (x₀ ^ 2 + y₀ ^ 2)|
            ≤ |x₀| + |t * (x₀ ^ 2 + y₀ ^ 2)| := abs_add_le _ _
          _ = |x₀| + t * (x₀ ^ 2 + y₀ ^ 2) := by
              rw [abs_of_nonneg (mul_nonneg ht_pos.le hr_nonneg)]
          _ ≤ t * |x₀| + t * (x₀ ^ 2 + y₀ ^ 2) := by
              nlinarith [abs_nonneg x₀]
          _ = t * (|x₀| + (x₀ ^ 2 + y₀ ^ 2)) := by ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
      calc |x₀ + t * (x₀ ^ 2 + y₀ ^ 2)| / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2)
          ≤ (t * (|x₀| + (x₀ ^ 2 + y₀ ^ 2))) / (t ^ 2 * y₀ ^ 2) := by
            have h1 : |x₀ + t * (x₀ ^ 2 + y₀ ^ 2)| / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2) ≤
                (t * (|x₀| + (x₀ ^ 2 + y₀ ^ 2))) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2) :=
              div_le_div_of_nonneg_right hnum_le hD_pos.le
            have h2 : (t * (|x₀| + (x₀ ^ 2 + y₀ ^ 2))) / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2) ≤
                (t * (|x₀| + (x₀ ^ 2 + y₀ ^ 2))) / (t ^ 2 * y₀ ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
            exact h1.trans h2
        _ = C₀ * t⁻¹ := by
            dsimp only [C₀]
            field_simp [ht_pos.ne', hy_sq.ne']
    have htend : Tendsto (fun t : ℝ ↦ C₀ * t⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero C₀]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    exact squeeze_zero_norm' hbound htend
  have h1 : Tendsto
      (fun t : ℝ ↦ y₀ / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2))
      atTop (𝓝 0) := by
    let C₁ : ℝ := |y₀| / y₀ ^ 2
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖y₀ / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2)‖ ≤ C₁ * t⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hD_pos : 0 < (1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2 := dipole_denom_pos hy₀ t
      have ht_le_sq : t ≤ t ^ 2 := by nlinarith
      have hD_ge : t * y₀ ^ 2 ≤ (1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2 := by
        have hmul : t * y₀ ^ 2 ≤ t ^ 2 * y₀ ^ 2 := mul_le_mul_of_nonneg_right ht_le_sq hy_sq.le
        linarith [sq_nonneg (1 + t * x₀)]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
      calc |y₀| / ((1 + t * x₀) ^ 2 + t ^ 2 * y₀ ^ 2)
          ≤ |y₀| / (t * y₀ ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg y₀) (by positivity) hD_ge
        _ = C₁ * t⁻¹ := by
            dsimp only [C₁]
            field_simp [ht_pos.ne', hy_sq.ne']
    have htend : Tendsto (fun t : ℝ ↦ C₁ * t⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero C₁]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    exact squeeze_zero_norm' hbound htend
  rw [← toLp_zero_zero]
  exact tendsto_toLp_fin2 h0 h1

/-- Backward homoclinic limit: for $y_0 \neq 0$,
$\lim_{t \to -\infty} \gamma_{(x_0, y_0)}(t) = (0, 0)$. -/
theorem tendsto_planarDipoleOrbit_atBot {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    Tendsto (planarDipoleOrbit x₀ y₀) atBot (𝓝 0) := by
  have htop := tendsto_planarDipoleOrbit_atTop (x₀ := -x₀) hy₀
  let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![-p 0, p 1]
  have hS_cont : Continuous S := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    have hpi : Continuous (fun v : Fin 2 → ℝ ↦ (![-v 0, v 1] : Fin 2 → ℝ)) :=
      continuous_pi (Fin.forall_fin_two.mpr
        ⟨(continuous_apply 0).neg, continuous_apply 1⟩)
    exact e.symm.continuous.comp (hpi.comp e.continuous)
  have hS0 : S 0 = 0 := by
    ext i
    fin_cases i <;> simp [S]
  have hsymm : planarDipoleOrbit x₀ y₀ = fun t ↦ S (planarDipoleOrbit (-x₀) y₀ (-t)) := by
    funext t
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change planarDipoleOrbit x₀ y₀ t 0 = -(planarDipoleOrbit (-x₀) y₀ (-t) 0)
      rw [planarDipoleOrbit_apply_zero, planarDipoleOrbit_apply_zero]
      ring
    · change planarDipoleOrbit x₀ y₀ t 1 = planarDipoleOrbit (-x₀) y₀ (-t) 1
      rw [planarDipoleOrbit_apply_one, planarDipoleOrbit_apply_one]
      ring
  rw [hsymm, ← hS0]
  exact (hS_cont.tendsto 0).comp (htop.comp tendsto_neg_atBot_atTop)

/-! #### (c) Constancy of $C^1$ sub-Lyapunov functions on $\mathbb{R}^2$ -/

/-- Every $C^1$ function $\tau : \mathbb{R}^2 \to \mathbb{R}$ satisfying
`Dynamics.orbitalDeriv planarDipoleField τ p ≤ 0` for all $p \in \mathbb{R}^2$ is constant on
$\mathbb{R}^2$. -/
theorem eq_const_of_orbitalDeriv_planarDipoleField_nonpos {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ContDiffOn ℝ 1 τ Set.univ)
    (horb : ∀ p, Dynamics.orbitalDeriv planarDipoleField τ p ≤ 0) :
    ∀ p, τ p = τ 0 := by
  have hdiff : Differentiable ℝ τ := (contDiffOn_univ.mp hτ).differentiable one_ne_zero
  have hcont : Continuous τ := hdiff.continuous
  have hoff_axis : ∀ x₀ y₀ : ℝ, y₀ ≠ 0 → τ (WithLp.toLp 2 ![x₀, y₀]) = τ 0 := by
    intro x₀ y₀ hy₀
    let g : ℝ → ℝ := fun t ↦ τ (planarDipoleOrbit x₀ y₀ t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (Dynamics.orbitalDeriv planarDipoleField τ (planarDipoleOrbit x₀ y₀ t)) t := by
      intro t
      have hd := (hdiff (planarDipoleOrbit x₀ y₀ t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_planarDipoleOrbit hy₀ t)
      rwa [← Dynamics.orbitalDeriv_def] at hd
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hg_anti : Antitone g := antitone_of_deriv_nonpos hg_diff fun t ↦ by
      rw [(hg_deriv t).deriv]
      exact horb (planarDipoleOrbit x₀ y₀ t)
    have hg_top : Tendsto g atTop (𝓝 (τ 0)) :=
      (hcont.tendsto 0).comp (tendsto_planarDipoleOrbit_atTop hy₀)
    have hg_bot : Tendsto g atBot (𝓝 (τ 0)) :=
      (hcont.tendsto 0).comp (tendsto_planarDipoleOrbit_atBot hy₀)
    have hle1 : τ 0 ≤ g 0 :=
      le_of_tendsto hg_top ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hg_anti ht)
    have hle2 : g 0 ≤ τ 0 :=
      ge_of_tendsto hg_bot ((eventually_le_atBot (0 : ℝ)).mono fun _ ht ↦ hg_anti ht)
    have hg0 : g 0 = τ 0 := le_antisymm hle2 hle1
    dsimp only [g] at hg0
    rwa [planarDipoleOrbit_zero] at hg0
  intro p
  by_cases hp1 : p 1 ≠ 0
  · rw [eq_toLp_fin2 p]
    exact hoff_axis (p 0) (p 1) hp1
  · push Not at hp1
    let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![p 0, ((k : ℝ) + 1)⁻¹]
    have hu_const : ∀ k : ℕ, τ (u k) = τ 0 := fun k ↦
      hoff_axis (p 0) (((k : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity))
    have hu_lim : Tendsto u atTop (𝓝 p) := by
      have hp_eq : p = WithLp.toLp 2 ![p 0, 0] := by
        rw [← hp1]
        exact eq_toLp_fin2 p
      rw [hp_eq]
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_toLp_fin2 tendsto_const_nhds hinv
    have hτ_lim : Tendsto (fun k ↦ τ (u k)) atTop (𝓝 (τ p)) :=
      (hcont.tendsto p).comp hu_lim
    have hτ_const : Tendsto (fun k ↦ τ (u k)) atTop (𝓝 (τ 0)) := by
      simpa only [hu_const] using (tendsto_const_nhds (x := τ 0) (f := atTop))
    exact tendsto_nhds_unique hτ_lim hτ_const

/-- Vanishing gradient of every $C^1$ function $\tau : \mathbb{R}^2 \to \mathbb{R}$ satisfying
`Dynamics.orbitalDeriv planarDipoleField τ p ≤ 0` everywhere. -/
theorem gradient_eq_zero_of_orbitalDeriv_planarDipoleField_nonpos
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ContDiffOn ℝ 1 τ Set.univ)
    (horb : ∀ p, Dynamics.orbitalDeriv planarDipoleField τ p ≤ 0) :
    ∀ p, gradient τ p = 0 := by
  have hconst : τ = fun _ ↦ τ 0 :=
    funext (eq_const_of_orbitalDeriv_planarDipoleField_nonpos hτ horb)
  intro p
  rw [hconst, gradient_fun_const]

/-- Vanishing orbital derivative of every $C^1$ function $\tau : \mathbb{R}^2 \to \mathbb{R}$
satisfying `Dynamics.orbitalDeriv planarDipoleField τ p ≤ 0` everywhere. -/
theorem orbitalDeriv_eq_zero_of_orbitalDeriv_planarDipoleField_nonpos
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ContDiffOn ℝ 1 τ Set.univ)
    (horb : ∀ p, Dynamics.orbitalDeriv planarDipoleField τ p ≤ 0) :
    ∀ p, Dynamics.orbitalDeriv planarDipoleField τ p = 0 := by
  intro p
  rw [Dynamics.orbitalDeriv_eq_inner_gradient,
    gradient_eq_zero_of_orbitalDeriv_planarDipoleField_nonpos hτ horb p,
    inner_zero_left]

/-! #### (d) Nonexistence of complete $C^l$-Lyapunov functions ($l \ge 1$) -/

/-- Completeness sharpness: for any regularity index $l \ge 1$, the incomplete smooth vector field
`ODE.planarDipoleField` admits no complete $C^l$-Lyapunov function on $\mathbb{R}^2$. -/
theorem not_exists_isCompleteLyapunovOn_planarDipoleField_of_one_le {l : ℕ∞} (hl : 1 ≤ l) :
    ¬ ∃ τ, IsCompleteLyapunovOn l Set.univ planarDipoleField τ := by
  rintro ⟨τ, hτ⟩
  have hτ₁ : IsCompleteLyapunovOn 1 Set.univ planarDipoleField τ := hτ.of_le hl
  have hconst := eq_const_of_orbitalDeriv_planarDipoleField_nonpos hτ₁.contDiffOn
    (fun p ↦ hτ₁.isLyapunovOn.orbitalDeriv_nonpos (mem_univ p))
  let p_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
  have hp_mem : p_neg ∈ Set.univ \ chainRecurrentSetOn Set.univ planarDipoleField :=
    ⟨mem_univ _, notMem_chainRecurrentSetOn_planarDipoleField⟩
  have hdom : ((1 / 2 : ℝ), p_neg) ∈ localFlowDomain Set.univ planarDipoleField :=
    mem_localFlowDomain_planarDipoleField_neg_axis (by norm_num : (1 / 2 : ℝ) < 1)
  have hlt := hτ₁.strict_decrease hp_mem (by norm_num : (0 : ℝ) < 1 / 2) hdom
  rw [hconst (localFlow Set.univ planarDipoleField (1 / 2) p_neg), hconst p_neg] at hlt
  exact lt_irrefl _ hlt

/-- Completeness sharpness: `ODE.planarDipoleField` admits no complete $C^1$-Lyapunov function on
$\mathbb{R}^2$. -/
theorem not_exists_isCompleteLyapunovOn_planarDipoleField :
    ¬ ∃ τ, IsCompleteLyapunovOn 1 Set.univ planarDipoleField τ :=
  not_exists_isCompleteLyapunovOn_planarDipoleField_of_one_le le_rfl

/-! #### (e) Explosion of chain recurrence under complete unbounded dipole rescalings -/

/-- For every strictly positive $C^1$ scalar function $f : \mathbb{R}^2 \to (0, \infty)$ and every
off-axis point $p = (x_0, y_0)$ with $y_0 \neq 0$, $p$ belongs to the continuous-gauge
chain-recurrent set of `fun x ↦ f x • ODE.planarDipoleField x` on $\mathbb{R}^2$ (without requiring
global completeness of $f X$). -/
theorem mem_chainRecurrentSetOn_smul_planarDipoleField_of_ne_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 1 f Set.univ)
    (hf_pos : ∀ x, 0 < f x) {p : EuclideanSpace ℝ (Fin 2)} (hp1 : p 1 ≠ 0) :
    p ∈ chainRecurrentSetOn Set.univ (fun x ↦ f x • planarDipoleField x) := by
  let Xf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ f x • planarDipoleField x
  have hXf : ContDiffOn ℝ 1 Xf Set.univ := hf.smul (contDiffOn_planarDipoleField Set.univ)
  have hf_cont : Continuous f := continuousOn_univ.mp hf.continuousOn
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := planarDipoleOrbit (p 0) (p 1)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (planarDipoleField (γ u)) u :=
    hasDerivAt_planarDipoleOrbit hp1
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hγ_deriv u).continuousAt
  have hγ0 : γ 0 = p := (planarDipoleOrbit_zero (p 0) (p 1)).trans (eq_toLp_fin2 p).symm
  have hγ_top : Tendsto γ atTop (𝓝 0) := tendsto_planarDipoleOrbit_atTop hp1
  have hγ_bot : Tendsto γ atBot (𝓝 0) := tendsto_planarDipoleOrbit_atBot hp1
  have hf0_pos : 0 < f 0 := hf_pos 0
  have hmem_Icc_nhds : Icc (f 0 / 2) (3 * f 0 / 2) ∈ 𝓝 (f 0) :=
    Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (((hf_cont.tendsto 0).comp hγ_top) hmem_Icc_nhds)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (((hf_cont.tendsto 0).comp hγ_bot) hmem_Icc_nhds)
  let R : ℝ := max 0 (max R₁ (-R₂))
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hR_ge_R₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hnegR_le_R₂ : -R ≤ R₂ := by
    have h1 : -R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hIcc_ne : (Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, hR_nonneg⟩⟩
  have hfγ_cont : Continuous (fun u ↦ f (γ u)) := hf_cont.comp hγ_cont
  obtain ⟨u_min, _, hu_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hfγ_cont.continuousOn
  obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hfγ_cont.continuousOn
  let c₁ : ℝ := min (f 0 / 2) (f (γ u_min))
  let c₂ : ℝ := max (3 * f 0 / 2) (f (γ u_max))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hf0_pos) (hf_pos _)
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have h1 : c₁ ≤ f 0 / 2 := min_le_left _ _
    have h2 : 3 * f 0 / 2 ≤ c₂ := le_max_left _ _
    linarith
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  have hf_bounds : ∀ u : ℝ, c₁ ≤ f (γ u) ∧ f (γ u) ≤ c₂ := by
    intro u
    by_cases hu : u ∈ Icc (-R) R
    · exact ⟨(min_le_right _ _).trans (isMinOn_iff.mp hu_min u hu),
        (isMaxOn_iff.mp hu_max u hu).trans (le_max_right _ _)⟩
    · rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu_lo | hu_hi
      · have hle : u ≤ R₂ := le_trans hu_lo.le hnegR_le_R₂
        exact ⟨(min_le_left _ _).trans (hR₂ u hle).1, (hR₂ u hle).2.trans (le_max_left _ _)⟩
      · have hge : R₁ ≤ u := hR_ge_R₁.trans hu_hi.le
        exact ⟨(min_le_left _ _).trans (hR₁ u hge).1, (hR₁ u hge).2.trans (le_max_left _ _)⟩
  let g : ℝ → ℝ := fun u ↦ (f (γ u))⁻¹
  have hg_cont : Continuous g := hfγ_cont.inv₀ fun u ↦ (hf_pos (γ u)).ne'
  have hg_bounds : ∀ u : ℝ, c₂⁻¹ ≤ g u ∧ g u ≤ c₁⁻¹ := fun u ↦
    ⟨inv_anti₀ (hc₁_pos.trans_le (hf_bounds u).1) (hf_bounds u).2,
      inv_anti₀ hc₁_pos (hf_bounds u).1⟩
  have hg_pos : ∀ u : ℝ, 0 < g u := fun u ↦ (inv_pos.mpr hc₂_pos).trans_le (hg_bounds u).1
  let h : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, g u
  have hh_deriv : ∀ r : ℝ, HasDerivAt h (g r) r := fun r ↦
    (hg_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hh0 : h 0 = 0 := intervalIntegral.integral_same
  have hh_strictMono : StrictMono h :=
    strictMono_of_deriv_pos fun r ↦ by rw [(hh_deriv r).deriv]; exact hg_pos r
  have hh_surj : Function.Surjective h := by
    intro y
    have hh_cont : Continuous h :=
      continuous_iff_continuousAt.mpr fun r ↦ (hh_deriv r).continuousAt
    let b_hi : ℝ := max 0 (c₂ * (y + 1))
    let b_lo : ℝ := min 0 (c₂ * (y - 1))
    have h_at_hi : y ≤ h b_hi := by
      have hint_ge : ∫ _ in (0 : ℝ)..b_hi, c₂⁻¹ ≤ ∫ u in (0 : ℝ)..b_hi, g u :=
        intervalIntegral.integral_mono_on (le_max_left 0 _) intervalIntegrable_const
          (hg_cont.intervalIntegrable 0 b_hi) (fun u _ ↦ (hg_bounds u).1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      have h1 : y * c₂ ≤ b_hi := by
        have h_le : c₂ * (y + 1) ≤ b_hi := le_max_right _ _
        linarith
      rw [← div_eq_mul_inv] at hint_ge
      exact ((le_div_iff₀ hc₂_pos).mpr h1).trans hint_ge
    have h_at_lo : h b_lo ≤ y := by
      have hint_ge : ∫ _ in b_lo..(0 : ℝ), c₂⁻¹ ≤ ∫ u in b_lo..(0 : ℝ), g u :=
        intervalIntegral.integral_mono_on (min_le_left 0 _) intervalIntegrable_const
          (hg_cont.intervalIntegrable b_lo 0) (fun u _ ↦ (hg_bounds u).1)
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul,
        intervalIntegral.integral_symm 0 b_lo] at hint_ge
      have h1 : b_lo ≤ y * c₂ := by
        have h_le : b_lo ≤ c₂ * (y - 1) := min_le_right _ _
        linarith
      have h2 : b_lo * c₂⁻¹ ≤ y := by
        rw [← div_eq_mul_inv, div_le_iff₀ hc₂_pos]
        exact h1
      change ∫ u in (0 : ℝ)..b_lo, g u ≤ y
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
      hh_cont.continuousOn ⟨h_at_lo, h_at_hi⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hh_strictMono hh_surj
  let θ : ℝ → ℝ := e.symm
  have hθ_cont : Continuous θ := e.symm.continuous
  have hθ_left : ∀ r : ℝ, θ (h r) = r := e.symm_apply_apply
  have hθ_right : ∀ s : ℝ, h (θ s) = s := e.apply_symm_apply
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (f (γ (θ s))) s := fun s ↦ by
    have hd := HasDerivAt.of_local_left_inverse hθ_cont.continuousAt (hh_deriv (θ s))
      (hg_pos (θ s)).ne' (Eventually.of_forall hθ_right)
    simpa only [g, inv_inv] using hd
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ γ (θ s)
  have hη0 : η 0 = p := by
    have hθ0 : θ 0 = 0 := by
      calc θ 0 = θ (h 0) := congrArg θ hh0.symm
        _ = 0 := hθ_left 0
    dsimp only [η]
    rw [hθ0, hγ0]
  have hη_deriv : ∀ s : ℝ, HasDerivAt η (Xf (η s)) s := fun s ↦
    (hγ_deriv (θ s)).scomp s (hθ_deriv s)
  obtain ⟨hdom_p, heq_p⟩ := subset_localFlowDomain_and_eqOn_of_solution isOpen_univ hXf
    isOpen_univ ordConnected_univ (mem_univ 0) hη0 fun s _ ↦ ⟨mem_univ _, hη_deriv s⟩
  have hflow_p : ∀ r : ℝ, localFlow Set.univ Xf (h r) p = γ r := fun r ↦ by
    calc localFlow Set.univ Xf (h r) p = η (h r) := (heq_p (mem_univ (h r))).symm
      _ = γ r := by dsimp only [η]; rw [hθ_left r]
  have hflow_back : ∀ r : ℝ, (∀ s : ℝ, (s, γ r) ∈ localFlowDomain Set.univ Xf) ∧
      localFlow Set.univ Xf (-h r) (γ r) = p := by
    intro r
    let ηr : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ η (s + h r)
    have hηr0 : ηr 0 = γ r := by
      dsimp only [ηr, η]
      rw [zero_add, hθ_left r]
    have hηr_deriv : ∀ s : ℝ, HasDerivAt ηr (Xf (ηr s)) s := fun s ↦
      (hη_deriv (s + h r)).comp_add_const s (h r)
    obtain ⟨hdom_r, heq_r⟩ := subset_localFlowDomain_and_eqOn_of_solution isOpen_univ hXf
      isOpen_univ ordConnected_univ (mem_univ 0) hηr0 fun s _ ↦ ⟨mem_univ _, hηr_deriv s⟩
    refine ⟨fun s ↦ hdom_r s (mem_univ s), ?_⟩
    calc localFlow Set.univ Xf (-h r) (γ r) = ηr (-h r) := (heq_r (mem_univ (-h r))).symm
      _ = p := by dsimp only [ηr]; rw [neg_add_cancel, hη0]
  rw [mem_chainRecurrentSetOn_iff, isChainRecurrentOn_iff]
  refine ⟨mem_univ p, fun T hT ε hε_cont hε_pos ↦ ?_⟩
  have hε0_pos : 0 < ε 0 := hε_pos 0 (mem_univ 0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hε_cont.continuousAt (x := 0) univ_mem) (ε 0 / 2)
      (half_pos hε0_pos)
  let ρ : ℝ := min δ (ε 0 / 4)
  have hρ_pos : 0 < ρ := lt_min hδ_pos (by positivity)
  have hev_top : ∀ᶠ t : ℝ in atTop, c₂ * T ≤ t ∧ dist (γ t) 0 < ρ :=
    (eventually_ge_atTop (c₂ * T)).and (hγ_top (Metric.ball_mem_nhds 0 hρ_pos))
  obtain ⟨t₁, ht₁_all⟩ := eventually_atTop.mp hev_top
  obtain ⟨ht₁_ge, ht₁_ball⟩ := ht₁_all t₁ le_rfl
  have hγ_neg_tendsto : Tendsto (fun t : ℝ ↦ γ (-t)) atTop (𝓝 0) :=
    hγ_bot.comp tendsto_neg_atTop_atBot
  have hev_bot : ∀ᶠ t : ℝ in atTop, c₂ * T ≤ t ∧ dist (γ (-t)) 0 < ε 0 / 4 :=
    (eventually_ge_atTop (c₂ * T)).and (hγ_neg_tendsto (Metric.ball_mem_nhds 0 (by positivity)))
  obtain ⟨t₂, ht₂_all⟩ := eventually_atTop.mp hev_bot
  obtain ⟨ht₂_ge, ht₂_ball⟩ := ht₂_all t₂ le_rfl
  have h_pos_bound : ∀ t : ℝ, 0 ≤ t → t / c₂ ≤ h t := fun t ht ↦ by
    have hint : ∫ _ in (0 : ℝ)..t, c₂⁻¹ ≤ ∫ u in (0 : ℝ)..t, g u :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hg_cont.intervalIntegrable 0 t) (fun u _ ↦ (hg_bounds u).1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← div_eq_mul_inv] at hint
    exact hint
  have h_neg_bound : ∀ t : ℝ, 0 ≤ t → t / c₂ ≤ -h (-t) := fun t ht ↦ by
    have hint : ∫ _ in (-t)..(0 : ℝ), c₂⁻¹ ≤ ∫ u in (-t)..(0 : ℝ), g u :=
      intervalIntegral.integral_mono_on (neg_nonpos.mpr ht) intervalIntegrable_const
        (hg_cont.intervalIntegrable (-t) 0) (fun u _ ↦ (hg_bounds u).1)
    rw [intervalIntegral.integral_const, zero_sub, neg_neg, smul_eq_mul,
      intervalIntegral.integral_symm 0 (-t), ← div_eq_mul_inv] at hint
    exact hint
  have ht₁_pos : 0 ≤ t₁ := (mul_pos hc₂_pos hT).le.trans ht₁_ge
  have ht₂_pos : 0 ≤ t₂ := (mul_pos hc₂_pos hT).le.trans ht₂_ge
  have hτ₁_ge : T ≤ h t₁ :=
    ((le_div_iff₀ hc₂_pos).mpr (by linarith [ht₁_ge])).trans (h_pos_bound t₁ ht₁_pos)
  have hτ₂_ge : T ≤ -h (-t₂) :=
    ((le_div_iff₀ hc₂_pos).mpr (by linarith [ht₂_ge])).trans (h_neg_bound t₂ ht₂_pos)
  let pts : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 1 then γ (-t₂) else p
  let times : ℕ → ℝ := fun i ↦ if i = 0 then h t₁ else -h (-t₂)
  refine ⟨2, pts, times,
    isLocalGaugeChain_iff.mpr ⟨by norm_num, fun i _ ↦ mem_univ _, ?_⟩, rfl, rfl⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨by simpa [times] using hτ₁_ge,
      fun s _ ↦ by simpa [pts] using hdom_p s (mem_univ s), ?_⟩
    change dist (localFlow Set.univ Xf (h t₁) p) (γ (-t₂)) ≤
      ε (localFlow Set.univ Xf (h t₁) p)
    rw [hflow_p t₁]
    have hdist_close : dist (γ t₁) 0 < δ := lt_of_lt_of_le ht₁_ball (min_le_left _ _)
    have hdist_eps : dist (γ t₁) 0 < ε 0 / 4 := lt_of_lt_of_le ht₁_ball (min_le_right _ _)
    have hε_lower : ε 0 / 2 < ε (γ t₁) := by
      have hlt := hδ_ball hdist_close
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).1]
    have htri : dist (γ t₁) (γ (-t₂)) ≤ dist (γ t₁) 0 + dist 0 (γ (-t₂)) :=
      dist_triangle _ 0 _
    rw [dist_comm 0 (γ (-t₂))] at htri
    linarith
  · refine ⟨by simpa [times] using hτ₂_ge,
      fun s _ ↦ by simpa [pts] using (hflow_back (-t₂)).1 s, ?_⟩
    simp only [pts, times, Nat.one_ne_zero, ↓reduceIte]
    change dist (localFlow Set.univ Xf (-h (-t₂)) (γ (-t₂))) p ≤
      ε (localFlow Set.univ Xf (-h (-t₂)) (γ (-t₂)))
    rw [(hflow_back (-t₂)).2, dist_self]
    exact (hε_pos p (mem_univ p)).le

/-- For every strictly positive $C^1$ scalar function $f : \mathbb{R}^2 \to (0, \infty)$ such that
`fun x ↦ f x • ODE.planarDipoleField x` is complete on $\mathbb{R}^2$, its continuous-gauge
chain-recurrent set is all of $\mathbb{R}^2$ (hence differs strictly from
`ODE.chainRecurrentSetOn Set.univ ODE.planarDipoleField`). -/
theorem chainRecurrentSetOn_smul_planarDipoleField_eq_univ_of_isCompleteOn
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 1 f Set.univ)
    (hf_pos : ∀ x, 0 < f x)
    (hc : IsCompleteOn Set.univ (fun x ↦ f x • planarDipoleField x)) :
    chainRecurrentSetOn Set.univ (fun x ↦ f x • planarDipoleField x) = Set.univ := by
  let Xf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ f x • planarDipoleField x
  have hXf : ContDiffOn ℝ 1 Xf Set.univ := hf.smul (contDiffOn_planarDipoleField Set.univ)
  have hcl : IsClosed (chainRecurrentSetOn Set.univ Xf) := by
    rw [← closure_eq_iff_isClosed]
    simpa only [inter_univ] using closure_chainRecurrentSetOn_inter_eq_of_isCompleteOn
      isOpen_univ hXf hc
  refine eq_univ_iff_forall.mpr fun p ↦ ?_
  by_cases hp1 : p 1 ≠ 0
  · exact mem_chainRecurrentSetOn_smul_planarDipoleField_of_ne_zero hf hf_pos hp1
  · push Not at hp1
    let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![p 0, ((k : ℝ) + 1)⁻¹]
    have hu_mem : ∀ k : ℕ, u k ∈ chainRecurrentSetOn Set.univ Xf := fun k ↦
      mem_chainRecurrentSetOn_smul_planarDipoleField_of_ne_zero hf hf_pos (by
        change (((k : ℝ) + 1)⁻¹ : ℝ) ≠ 0
        exact inv_ne_zero (by positivity))
    have hu_lim : Tendsto u atTop (𝓝 p) := by
      have hp_eq : p = WithLp.toLp 2 ![p 0, 0] := by
        rw [← hp1]
        exact eq_toLp_fin2 p
      rw [hp_eq]
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_toLp_fin2 tendsto_const_nhds hinv
    exact hcl.mem_of_tendsto hu_lim (Eventually.of_forall hu_mem)

end PlanarDipole

end ODE
