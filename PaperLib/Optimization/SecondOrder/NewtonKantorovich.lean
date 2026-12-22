module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Affine-Covariant Banach-Space Newton–Kantorovich Theorem

Kantorovich's quantitative convergence, uniqueness, and scalar majorant sharpness theory for
Newton's method $x_{k+1} = x_k - Df(x_k)^{\dagger} f(x_k)$ on real Banach spaces in Deuflhard's
affine-covariant form, built on `ContinuousLinearMap.inverse` and
`TauCeti.Analysis.Calculus.ContinuousLinearMapInverse`.

## Main declarations

- `PaperLib.Optimization.newtonStep`, `PaperLib.Optimization.newtonIter`,
  `PaperLib.Optimization.kantorovichMajorant`,
  `PaperLib.Optimization.kantorovichSmallerRoot`,
  `PaperLib.Optimization.kantorovichLargerRoot`,
  `PaperLib.Optimization.kantorovichSeq`,
  `PaperLib.Optimization.HasKantorovichConditionOn`,
  `PaperLib.Optimization.HasKantorovichConditionOn.comp_continuousLinearEquiv`,
  `PaperLib.Optimization.hasKantorovichConditionOn_continuousLinearEquiv_comp_iff`:
  Newton iterates, scalar majorant, and affine-covariant Kantorovich condition.
- `PaperLib.Optimization.kantorovichMajorant_eq_mul_sub_roots`,
  `PaperLib.Optimization.tendsto_kantorovichSeq`,
  `PaperLib.Optimization.kantorovichSeq_succ_sub_le`,
  `PaperLib.Optimization.kantorovichSmallerRoot_sub_kantorovichSeq_le`,
  `PaperLib.Optimization.kantorovichSmallerRoot_sub_kantorovichSeq_le_linear`:
  scalar majorant calculus.
- `PaperLib.Optimization.kantorovichLimit`,
  `PaperLib.Optimization.HasKantorovichConditionOn.tendsto_newtonIter`,
  `PaperLib.Optimization.HasKantorovichConditionOn.apply_kantorovichLimit`,
  `PaperLib.Optimization.HasKantorovichConditionOn.exists_root_and_tendsto_newtonIter`,
  `PaperLib.Optimization.HasKantorovichConditionOn.eq_kantorovichLimit_of_apply_eq_zero`,
  `HasKantorovichConditionOn.eq_kantorovichLimit_of_mem_closedBall_of_mul_eq_half`
  (in `PaperLib.Optimization`):
  Banach-space Newton–Kantorovich convergence, error bounds, and uniqueness.
- `PaperLib.Optimization.newtonIter_kantorovichMajorant`,
  `PaperLib.Optimization.kantorovichMajorant_pos_of_half_lt_mul`:
  scalar model sharpness and failure above $K \eta = 1/2$.

## References

* Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan Sapir, Amir Sapir, *Iterative process of order 2
  without inverting the derivative*, arXiv:2105.05740 (2021) (source licensed under CC BY 4.0).
-/

public section
open Filter Set Topology
namespace PaperLib.Optimization
section NewtonDefs
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The *Newton step map* $N_f(x) = x - Df(x)^{\dagger} f(x)$ via `ContinuousLinearMap.inverse`. -/
@[expose] noncomputable def newtonStep (f : E → F) (x : E) : E :=
  x - (fderiv ℝ f x).inverse (f x)

/-- Defining formula of `newtonStep`. -/
theorem newtonStep_def (f : E → F) (x : E) :
    newtonStep f x = x - (fderiv ℝ f x).inverse (f x) := rfl

@[simp, grind =] theorem newtonStep_zero (x : E) : newtonStep (0 : E → F) x = x := by
  simp [newtonStep_def]

@[simp, grind =] theorem newtonStep_continuousLinearEquiv (L : E ≃L[ℝ] F) (x : E) :
    newtonStep (fun z ↦ L z) x = 0 := by
  rw [newtonStep_def, show fderiv ℝ (fun z ↦ L z) x = (L : E →L[ℝ] F) from
    (L : E →L[ℝ] F).hasFDerivAt.fderiv, ContinuousLinearMap.inverse_equiv]; simp

/-- Every zero of `f` is a fixed point of `newtonStep f`. -/
theorem newtonStep_of_eq_zero {f : E → F} {x : E} (hx : f x = 0) : newtonStep f x = x := by
  simp [newtonStep_def, hx]

private lemma newtonStep_continuousLinearEquiv_comp (L : F ≃L[ℝ] G) (f : E → F) (x : E) :
    newtonStep (fun z ↦ L (f z)) x = newtonStep f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hcomp : fderiv ℝ (fun z ↦ L (f z)) x = (L : F →L[ℝ] G).comp (fderiv ℝ f x) :=
      ((L : F →L[ℝ] G).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    rw [newtonStep_def, newtonStep_def, hcomp, ContinuousLinearMap.inverse_equiv_comp]; simp
  · have hcomp : ¬ DifferentiableAt ℝ (fun z ↦ L (f z)) x := fun hc ↦ hf <| by
      have heq : f = fun z ↦ L.symm (L (f z)) := by ext z; simp
      rw [heq]; exact (L.symm : G →L[ℝ] F).differentiableAt.comp x hc
    rw [newtonStep_def, newtonStep_def, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hcomp]; simp

/-- The *Newton iterate sequence* $(x_k)_{k \ge 0}$ starting from $x_0 \in E$. -/
@[expose] noncomputable def newtonIter (f : E → F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => newtonStep f (newtonIter f x₀ k)

/-- Defining formula of `newtonIter` as iterated `newtonStep`. -/
theorem newtonIter_def (f : E → F) (x₀ : E) (k : ℕ) :
    newtonIter f x₀ k = (newtonStep f)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg (newtonStep f) ih

@[simp, grind =] theorem newtonIter_zero (f : E → F) (x₀ : E) : newtonIter f x₀ 0 = x₀ := rfl

@[simp, grind =] theorem newtonIter_succ (f : E → F) (x₀ : E) (k : ℕ) :
    newtonIter f x₀ (k + 1) = newtonStep f (newtonIter f x₀ k) := rfl

/-- Newton's iteration on the zero map remains fixed at `x₀`. -/
@[simp, grind =] theorem newtonIter_zero_fun (x₀ : E) (k : ℕ) :
    newtonIter (0 : E → F) x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Starting Newton's iteration at a zero `x₀` of `f` yields the constant sequence `x₀`. -/
theorem newtonIter_of_eq_zero {f : E → F} {x₀ : E} (hx₀ : f x₀ = 0) (k : ℕ) :
    newtonIter f x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [newtonIter_succ, ih, newtonStep_of_eq_zero hx₀]

private lemma newtonIter_continuousLinearEquiv_comp (L : F ≃L[ℝ] G) (f : E → F) (x₀ : E) (k : ℕ) :
    newtonIter (fun z ↦ L (f z)) x₀ k = newtonIter f x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [newtonIter_succ, newtonIter_succ, ih, newtonStep_continuousLinearEquiv_comp]
end NewtonDefs

/-- When `f` has Fréchet derivative `L : E ≃L[ℝ] F` at `x`, `newtonStep f x` equals
`x - L.symm (f x)`. -/
theorem HasFDerivAt.newtonStep_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E ≃L[ℝ] F} {x : E}
    (hf : HasFDerivAt f (L : E →L[ℝ] F) x) : newtonStep f x = x - L.symm (f x) := by
  rw [newtonStep_def, hf.fderiv, ContinuousLinearMap.inverse_equiv]; rfl

/-- For `f : ℝ → ℝ` with derivative `f'` at `x`, `newtonStep f x = x - f x / f'`. -/
theorem HasDerivAt.newtonStep_eq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    newtonStep f x = x - f x / f' := by
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ f' = f' • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [mul_comm]
  rw [newtonStep_def, hf.hasFDerivAt.fderiv, hclm, ContinuousLinearMap.inverse_smul,
    ContinuousLinearMap.inverse_id]; simp [div_eq_inv_mul]
section MajorantDefs
/-- The *Kantorovich scalar majorant* $\psi_{\eta, K}(t) = \frac{K}{2} t^2 - t + \eta$. -/
@[expose] noncomputable def kantorovichMajorant (η K t : ℝ) : ℝ := K / 2 * t ^ 2 - t + η

/-- Defining formula of `kantorovichMajorant`. -/
theorem kantorovichMajorant_def (η K t : ℝ) :
    kantorovichMajorant η K t = K / 2 * t ^ 2 - t + η := rfl

@[simp, grind =] theorem kantorovichMajorant_zero (η K : ℝ) : kantorovichMajorant η K 0 = η := by
  simp [kantorovichMajorant_def]

/-- The scalar derivative of `kantorovichMajorant η K` at `t` is `K * t - 1`. -/
theorem hasDerivAt_kantorovichMajorant (η K t : ℝ) :
    HasDerivAt (kantorovichMajorant η K) (K * t - 1) t := by
  have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hquad : HasDerivAt (fun s : ℝ ↦ K / 2 * s ^ 2) (K * t) t := by
    convert ht2.const_mul (K / 2) using 1; ring
  exact (hquad.sub (hasDerivAt_id t)).add_const η

/-- The *smaller Kantorovich root* $t_\star(\eta, K) = \frac{1 - \sqrt{1 - 2 K \eta}}{K}$. -/
@[expose] noncomputable def kantorovichSmallerRoot (η K : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 2 * K * η)) / K

/-- Defining formula of `kantorovichSmallerRoot`. -/
theorem kantorovichSmallerRoot_def (η K : ℝ) :
    kantorovichSmallerRoot η K = (1 - Real.sqrt (1 - 2 * K * η)) / K := rfl

@[simp, grind =] theorem kantorovichSmallerRoot_zero_left (K : ℝ) :
    kantorovichSmallerRoot 0 K = 0 := by simp [kantorovichSmallerRoot_def]

/-- The *larger Kantorovich root* $t_{\star\star}(\eta, K) = \frac{1 + \sqrt{1 - 2 K \eta}}{K}$. -/
@[expose] noncomputable def kantorovichLargerRoot (η K : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 2 * K * η)) / K

/-- Defining formula of `kantorovichLargerRoot`. -/
theorem kantorovichLargerRoot_def (η K : ℝ) :
    kantorovichLargerRoot η K = (1 + Real.sqrt (1 - 2 * K * η)) / K := rfl

@[simp, grind =] theorem kantorovichLargerRoot_zero_left (K : ℝ) :
    kantorovichLargerRoot 0 K = 2 / K := by rw [kantorovichLargerRoot_def]; norm_num

/-- The *scalar Kantorovich majorant sequence* $(t_k)_{k \ge 0}$ defined by $t_0 = 0$ and
$t_{k+1} = t_k + \frac{\psi_{\eta, K}(t_k)}{1 - K t_k}$. -/
@[expose] noncomputable def kantorovichSeq (η K : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => let t := kantorovichSeq η K k; t + kantorovichMajorant η K t / (1 - K * t)

/-- Defining formula of `kantorovichSeq` as an iterated scalar map from `0`. -/
theorem kantorovichSeq_def (η K : ℝ) (k : ℕ) :
    kantorovichSeq η K k = (fun t ↦ t + kantorovichMajorant η K t / (1 - K * t))^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (fun t ↦ t + kantorovichMajorant η K t / (1 - K * t)) ih

@[simp, grind =] theorem kantorovichSeq_zero (η K : ℝ) : kantorovichSeq η K 0 = 0 := rfl

/-- One-step recursion identity for `kantorovichSeq`. -/
theorem kantorovichSeq_succ (η K : ℝ) (k : ℕ) : kantorovichSeq η K (k + 1) = kantorovichSeq η K k +
    kantorovichMajorant η K (kantorovichSeq η K k) / (1 - K * kantorovichSeq η K k) := rfl

/-- The scalar majorant sequence vanishes identically when `η = 0`. -/
@[simp, grind =] theorem kantorovichSeq_zero_left (K : ℝ) (k : ℕ) :
    kantorovichSeq 0 K k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [kantorovichSeq_succ, ih]
end MajorantDefs

section KantorovichCondition
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- *Affine-covariant Kantorovich condition* on $D \subseteq E$ relative to $(x_0, L_0, \eta, K)$:
$D$ is convex, $x_0 \in D$, $\eta \ge 0$, $K > 0$, $K \eta \le \frac{1}{2}$,
$\overline{B}(x_0, t_\star(\eta, K)) \subseteq D$, $f$ is Fréchet differentiable on $D$ with
$Df(x_0) = L_0$, $\|L_0^{-1} f(x_0)\| \le \eta$, and
$\|L_0^{-1}(Df(y) - Df(x))\| \le K \|y - x\|$ for all $x, y \in D$. -/
@[expose] def HasKantorovichConditionOn (D : Set E) (x₀ : E) (L₀ : E ≃L[ℝ] F) (η K : ℝ)
    (f : E → F) : Prop :=
  Convex ℝ D ∧ x₀ ∈ D ∧ 0 ≤ η ∧ 0 < K ∧ K * η ≤ 1 / 2 ∧
    Metric.closedBall x₀ (kantorovichSmallerRoot η K) ⊆ D ∧
    (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ fderiv ℝ f x₀ = (L₀ : E →L[ℝ] F) ∧ ‖L₀.symm (f x₀)‖ ≤ η ∧
    ∀ x ∈ D, ∀ y ∈ D, ‖(L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f y - fderiv ℝ f x)‖ ≤ K * ‖y - x‖

/-- Defining equality for `HasKantorovichConditionOn`. -/
theorem hasKantorovichConditionOn_def (D : Set E) (x₀ : E) (L₀ : E ≃L[ℝ] F) (η K : ℝ)
    (f : E → F) : HasKantorovichConditionOn D x₀ L₀ η K f =
      (Convex ℝ D ∧ x₀ ∈ D ∧ 0 ≤ η ∧ 0 < K ∧ K * η ≤ 1 / 2 ∧
        Metric.closedBall x₀ (kantorovichSmallerRoot η K) ⊆ D ∧
        (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ fderiv ℝ f x₀ = (L₀ : E →L[ℝ] F) ∧
        ‖L₀.symm (f x₀)‖ ≤ η ∧ ∀ x ∈ D, ∀ y ∈ D,
          ‖(L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f y - fderiv ℝ f x)‖ ≤ K * ‖y - x‖) := rfl

@[grind =] theorem hasKantorovichConditionOn_iff {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F}
    {η K : ℝ} {f : E → F} : HasKantorovichConditionOn D x₀ L₀ η K f ↔
      Convex ℝ D ∧ x₀ ∈ D ∧ 0 ≤ η ∧ 0 < K ∧ K * η ≤ 1 / 2 ∧
        Metric.closedBall x₀ (kantorovichSmallerRoot η K) ⊆ D ∧
        (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ fderiv ℝ f x₀ = (L₀ : E →L[ℝ] F) ∧
        ‖L₀.symm (f x₀)‖ ≤ η ∧ ∀ x ∈ D, ∀ y ∈ D,
          ‖(L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f y - fderiv ℝ f x)‖ ≤ K * ‖y - x‖ := Iff.rfl

section Projections
variable {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ} {f : E → F}
/-- Convexity of `D` under `HasKantorovichConditionOn`. -/
theorem HasKantorovichConditionOn.convex (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    Convex ℝ D := hf.1

/-- Membership `x₀ ∈ D` under `HasKantorovichConditionOn`. -/
theorem HasKantorovichConditionOn.init_mem (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    x₀ ∈ D := hf.2.1

/-- Nonnegativity `0 ≤ η` under `HasKantorovichConditionOn`. -/
theorem HasKantorovichConditionOn.eta_nonneg (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    0 ≤ η := hf.2.2.1

/-- Positivity `0 < K` under `HasKantorovichConditionOn`. -/
theorem HasKantorovichConditionOn.lip_pos (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    0 < K := hf.2.2.2.1

/-- Kantorovich bound `K * η ≤ 1 / 2` under `HasKantorovichConditionOn`. -/
theorem HasKantorovichConditionOn.mul_le_half (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    K * η ≤ 1 / 2 := hf.2.2.2.2.1

/-- Closed-ball inclusion `Metric.closedBall x₀ (kantorovichSmallerRoot η K) ⊆ D`. -/
theorem HasKantorovichConditionOn.closedBall_subset (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    Metric.closedBall x₀ (kantorovichSmallerRoot η K) ⊆ D := hf.2.2.2.2.2.1

/-- Fréchet differentiability of `f` at every `x ∈ D`. -/
theorem HasKantorovichConditionOn.differentiableAt (hf : HasKantorovichConditionOn D x₀ L₀ η K f)
    {x : E} (hx : x ∈ D) : DifferentiableAt ℝ f x := hf.2.2.2.2.2.2.1 x hx

/-- Initial derivative identification `fderiv ℝ f x₀ = L₀`. -/
theorem HasKantorovichConditionOn.fderiv_init (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    fderiv ℝ f x₀ = (L₀ : E →L[ℝ] F) := hf.2.2.2.2.2.2.2.1

/-- Initial Newton step bound `‖L₀.symm (f x₀)‖ ≤ η`. -/
theorem HasKantorovichConditionOn.norm_symm_apply_init_le
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) : ‖L₀.symm (f x₀)‖ ≤ η := hf.2.2.2.2.2.2.2.2.1

/-- Affine-covariant Lipschitz bound on `fderiv ℝ f` over `D`. -/
theorem HasKantorovichConditionOn.norm_comp_fderiv_sub_le
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖(L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f y - fderiv ℝ f x)‖ ≤ K * ‖y - x‖ :=
  hf.2.2.2.2.2.2.2.2.2 x hx y hy

/-- **Affine covariance of `HasKantorovichConditionOn`**: post-composing `f` with a continuous
linear equivalence `L : F ≃L[ℝ] G` preserves the Kantorovich condition with identical constants
`η` and `K`, replacing `L₀` by `L₀.trans L`. -/
theorem HasKantorovichConditionOn.comp_continuousLinearEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (L : F ≃L[ℝ] G) :
    HasKantorovichConditionOn D x₀ (L₀.trans L) η K (fun x ↦ L (f x)) := by
  have hfderiv : ∀ x ∈ D, fderiv ℝ (fun z ↦ L (f z)) x =
      (L : F →L[ℝ] G).comp (fderiv ℝ f x) := fun x hx ↦
    ((L : F →L[ℝ] G).hasFDerivAt.comp x (hf.differentiableAt hx).hasFDerivAt).fderiv
  refine ⟨hf.convex, hf.init_mem, hf.eta_nonneg, hf.lip_pos, hf.mul_le_half,
    hf.closedBall_subset, fun x hx ↦ (L : F →L[ℝ] G).differentiableAt.comp x
      (hf.differentiableAt hx), ?_, by simpa using hf.norm_symm_apply_init_le, fun x hx y hy ↦ ?_⟩
  · rw [hfderiv x₀ hf.init_mem, hf.fderiv_init]; ext v; simp
  · rw [hfderiv x hx, hfderiv y hy]
    have hcomp : (((L₀.trans L).symm : G →L[ℝ] E).comp
        ((L : F →L[ℝ] G).comp (fderiv ℝ f y) - (L : F →L[ℝ] G).comp (fderiv ℝ f x))) =
        (L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f y - fderiv ℝ f x) := by
      ext v; simp
    rw [hcomp]
    exact hf.norm_comp_fderiv_sub_le hx hy

/-- Affine-covariance equivalence for `HasKantorovichConditionOn` under post-composition by a
continuous linear equivalence `L : F ≃L[ℝ] G`. -/
theorem hasKantorovichConditionOn_continuousLinearEquiv_comp_iff {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F ≃L[ℝ] G) :
    HasKantorovichConditionOn D x₀ (L₀.trans L) η K (fun x ↦ L (f x)) ↔
      HasKantorovichConditionOn D x₀ L₀ η K f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuousLinearEquiv L⟩
  have hback := h.comp_continuousLinearEquiv L.symm
  have hL : (L₀.trans L).trans L.symm = L₀ := by ext v; simp
  have hf : (fun x ↦ L.symm (L (f x))) = f := by ext x; simp
  rwa [hL, hf] at hback

private lemma HasKantorovichConditionOn.normalized (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    HasKantorovichConditionOn D x₀ (ContinuousLinearEquiv.refl ℝ E) η K
      (fun x ↦ L₀.symm (f x)) := by
  have hL : L₀.trans L₀.symm = ContinuousLinearEquiv.refl ℝ E := by ext v; simp
  simpa only [hL] using hf.comp_continuousLinearEquiv L₀.symm
end Projections
end KantorovichCondition

section MajorantCalculus
/-- Factorization $\psi_{\eta, K}(t) = \frac{K}{2}(t - t_\star)(t - t_{\star\star})$. -/
theorem kantorovichMajorant_eq_mul_sub_roots {η K : ℝ} (hK : 0 < K) (hh : K * η ≤ 1 / 2)
    (t : ℝ) : kantorovichMajorant η K t =
      K / 2 * (t - kantorovichSmallerRoot η K) * (t - kantorovichLargerRoot η K) := by
  set d := Real.sqrt (1 - 2 * K * η)
  have hd : d ^ 2 = 1 - 2 * K * η := Real.sq_sqrt (by linarith)
  rw [kantorovichMajorant_def, kantorovichSmallerRoot_def, kantorovichLargerRoot_def]
  change K / 2 * t ^ 2 - t + η = K / 2 * (t - (1 - d) / K) * (t - (1 + d) / K)
  field_simp [hK.ne']; linear_combination hd

/-- The smaller root $t_\star(\eta, K)$ is a zero of $\psi_{\eta, K}$. -/
theorem kantorovichMajorant_smallerRoot {η K : ℝ} (hK : 0 < K) (hh : K * η ≤ 1 / 2) :
    kantorovichMajorant η K (kantorovichSmallerRoot η K) = 0 := by
  rw [kantorovichMajorant_eq_mul_sub_roots hK hh]; simp

/-- The larger root $t_{\star\star}(\eta, K)$ is a zero of $\psi_{\eta, K}$. -/
theorem kantorovichMajorant_largerRoot {η K : ℝ} (hK : 0 < K) (hh : K * η ≤ 1 / 2) :
    kantorovichMajorant η K (kantorovichLargerRoot η K) = 0 := by
  rw [kantorovichMajorant_eq_mul_sub_roots hK hh]; simp

private lemma kantorovichSmallerRoot_eq_two_mul_eta_div {η K : ℝ} (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) :
    kantorovichSmallerRoot η K = 2 * η / (1 + Real.sqrt (1 - 2 * K * η)) := by
  set d := Real.sqrt (1 - 2 * K * η)
  have hd : d ^ 2 = 1 - 2 * K * η := Real.sq_sqrt (by linarith)
  have hpos : 0 < 1 + d := by dsimp [d]; positivity
  rw [kantorovichSmallerRoot_def]; change (1 - d) / K = 2 * η / (1 + d)
  rw [div_eq_div_iff hK.ne' hpos.ne']; linear_combination -hd

/-- Lower bound $\eta \le t_\star(\eta, K)$ when $\eta \ge 0$, $K > 0$, and $K \eta \le 1/2$. -/
theorem eta_le_kantorovichSmallerRoot {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) :
    η ≤ kantorovichSmallerRoot η K := by
  rw [kantorovichSmallerRoot_eq_two_mul_eta_div hK hh, le_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_le_one.mpr (show 1 - 2 * K * η ≤ 1 by nlinarith)]

/-- Upper bound $t_\star(\eta, K) \le 2 \eta$ when $\eta \ge 0$, $K > 0$, and $K \eta \le 1/2$. -/
theorem kantorovichSmallerRoot_le_two_mul_eta {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) : kantorovichSmallerRoot η K ≤ 2 * η := by
  rw [kantorovichSmallerRoot_eq_two_mul_eta_div hK hh, div_le_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg (1 - 2 * K * η)]

/-- Upper bound $t_\star(\eta, K) \le K^{-1}$ for $K > 0$. -/
theorem kantorovichSmallerRoot_le_inv {η K : ℝ} (hK : 0 < K) :
    kantorovichSmallerRoot η K ≤ K⁻¹ := by
  rw [kantorovichSmallerRoot_def, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - 2 * K * η)]) hK.le

/-- Lower bound $K^{-1} \le t_{\star\star}(\eta, K)$ for $K > 0$. -/
theorem inv_le_kantorovichLargerRoot {η K : ℝ} (hK : 0 < K) :
    K⁻¹ ≤ kantorovichLargerRoot η K := by
  rw [kantorovichLargerRoot_def, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - 2 * K * η)]) hK.le

private lemma root_sub_next_step {η K r t : ℝ} (hr : kantorovichMajorant η K r = 0)
    (ht : 1 - K * t ≠ 0) :
    r - (t + kantorovichMajorant η K t / (1 - K * t)) = K * (r - t) ^ 2 / (2 * (1 - K * t)) := by
  rw [kantorovichMajorant_def] at hr ⊢; rw [eq_div_iff (mul_ne_zero two_ne_zero ht)]
  have hmul := div_mul_cancel₀ (K / 2 * t ^ 2 - t + η) ht; linear_combination -2 * hmul - 2 * hr

section SeqProps
variable {η K : ℝ}
private lemma kantorovichSeq_invariant (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    0 ≤ kantorovichSeq η K k ∧ kantorovichSeq η K k ≤ kantorovichSmallerRoot η K ∧
      (2 : ℝ)⁻¹ ^ k ≤ 1 - K * kantorovichSeq η K k := by
  induction k with
  | zero => exact ⟨by simp, by simpa using hη.trans (eta_le_kantorovichSmallerRoot hη hK hh),
      by simp⟩
  | succ k ih =>
    rcases ih with ⟨ht0, htle, hden⟩; set tk := kantorovichSeq η K k
    have hden_pos : 0 < 1 - K * tk := lt_of_lt_of_le (by positivity) hden
    have hmaj_nonneg : 0 ≤ kantorovichMajorant η K tk := by
      rw [kantorovichMajorant_eq_mul_sub_roots hK hh]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htle) (sub_nonpos.mpr (htle.trans
        ((kantorovichSmallerRoot_le_inv hK).trans (inv_le_kantorovichLargerRoot (η := η) hK))))]
    have hstep_nonneg := div_nonneg hmaj_nonneg hden_pos.le
    have hsub := root_sub_next_step (kantorovichMajorant_smallerRoot hK hh) hden_pos.ne'
    rw [← kantorovichSeq_succ] at hsub
    have hnext_le : kantorovichSeq η K (k + 1) ≤ kantorovichSmallerRoot η K := by
      linarith [show 0 ≤ K * (kantorovichSmallerRoot η K - tk) ^ 2 / (2 * (1 - K * tk)) by
        positivity]
    have hid : (1 - K * tk) * (1 - K * kantorovichSeq η K (k + 1)) =
        (1 - K * tk) ^ 2 / 2 + (1 - 2 * K * η) / 2 := by
      rw [kantorovichSeq_succ, kantorovichMajorant_def]
      have hmul := div_mul_cancel₀ (K / 2 * tk ^ 2 - tk + η) hden_pos.ne'
      linear_combination -K * hmul
    have hmul : (1 - K * tk) * ((1 - K * tk) / 2) ≤
        (1 - K * tk) * (1 - K * kantorovichSeq η K (k + 1)) :=
      (by ring : (1 - K * tk) * ((1 - K * tk) / 2) = (1 - K * tk) ^ 2 / 2).trans_le (by linarith)
    refine ⟨by rw [kantorovichSeq_succ]; linarith, hnext_le, ?_⟩
    calc (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k / 2 := by rw [pow_succ]; ring
      _ ≤ 1 - K * kantorovichSeq η K (k + 1) :=
        (by linarith : _ ≤ (1 - K * tk) / 2).trans (le_of_mul_le_mul_left hmul hden_pos)

/-- Nonnegativity $0 \le t_k$ of the scalar majorant sequence. -/
theorem kantorovichSeq_nonneg (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    0 ≤ kantorovichSeq η K k := (kantorovichSeq_invariant hη hK hh k).1

/-- Upper bound $t_k \le t_\star(\eta, K)$ along the scalar majorant sequence. -/
theorem kantorovichSeq_le_smallerRoot (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    kantorovichSeq η K k ≤ kantorovichSmallerRoot η K := (kantorovichSeq_invariant hη hK hh k).2.1

/-- Dyadic denominator lower bound $1 - K t_k \ge 2^{-k}$, valid even at $K \eta = 1/2$. -/
theorem one_sub_mul_kantorovichSeq_ge (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ k ≤ 1 - K * kantorovichSeq η K k := (kantorovichSeq_invariant hη hK hh k).2.2

/-- Strict positivity $1 - K t_k > 0$ for all $k \in \mathbb{N}$. -/
theorem one_sub_mul_kantorovichSeq_pos (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    0 < 1 - K * kantorovichSeq η K k :=
  lt_of_lt_of_le (by positivity) (one_sub_mul_kantorovichSeq_ge hη hK hh k)

/-- Stepwise monotonicity $t_k \le t_{k+1}$ of the scalar majorant sequence. -/
theorem kantorovichSeq_le_succ (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    kantorovichSeq η K k ≤ kantorovichSeq η K (k + 1) := by
  have htle := kantorovichSeq_le_smallerRoot hη hK hh k
  have hmaj : 0 ≤ kantorovichMajorant η K (kantorovichSeq η K k) := by
    rw [kantorovichMajorant_eq_mul_sub_roots hK hh]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htle) (sub_nonpos.mpr (htle.trans
      ((kantorovichSmallerRoot_le_inv hK).trans (inv_le_kantorovichLargerRoot (η := η) hK))))]
  rw [kantorovichSeq_succ]
  linarith [div_nonneg hmaj (one_sub_mul_kantorovichSeq_pos hη hK hh k).le]

/-- Monotonicity of `kantorovichSeq η K` on `ℕ`. -/
theorem monotone_kantorovichSeq (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) :
    Monotone (kantorovichSeq η K) := monotone_nat_of_le_succ (kantorovichSeq_le_succ hη hK hh)

/-- Exact quadratic identity $\psi_{\eta, K}(t_{k+1}) = \frac{K}{2}(t_{k+1} - t_k)^2$. -/
theorem kantorovichMajorant_kantorovichSeq_succ (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2)
    (k : ℕ) : kantorovichMajorant η K (kantorovichSeq η K (k + 1)) =
      K / 2 * (kantorovichSeq η K (k + 1) - kantorovichSeq η K k) ^ 2 := by
  set tk := kantorovichSeq η K k; set u := kantorovichSeq η K (k + 1)
  have hu : (u - tk) * (1 - K * tk) = kantorovichMajorant η K tk := by
    dsimp [u]; rw [kantorovichSeq_succ, add_sub_cancel_left]
    exact div_mul_cancel₀ _ (one_sub_mul_kantorovichSeq_pos hη hK hh k).ne'
  rw [kantorovichMajorant_def]; rw [kantorovichMajorant_def] at hu; linear_combination -hu

/-- Unconditional linear error bound $t_\star - t_k \le 2^{-k} t_\star$ for $K \eta \le 1/2$. -/
theorem kantorovichSmallerRoot_sub_kantorovichSeq_le_linear (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) (k : ℕ) : kantorovichSmallerRoot η K - kantorovichSeq η K k ≤
      (2 : ℝ)⁻¹ ^ k * kantorovichSmallerRoot η K := by
  have hK_r : K * kantorovichSmallerRoot η K ≤ 1 :=
    (mul_le_mul_of_nonneg_left (kantorovichSmallerRoot_le_inv (η := η) hK) hK.le).trans_eq
      (mul_inv_cancel₀ hK.ne')
  induction k with
  | zero => simp
  | succ k ih =>
    set d := kantorovichSmallerRoot η K - kantorovichSeq η K k
    have hd0 : 0 ≤ d := sub_nonneg.mpr (kantorovichSeq_le_smallerRoot hη hK hh k)
    have hden_pos := one_sub_mul_kantorovichSeq_pos hη hK hh k
    have hsub := root_sub_next_step (kantorovichMajorant_smallerRoot hK hh) hden_pos.ne'
    rw [← kantorovichSeq_succ] at hsub
    have hhalf : kantorovichSmallerRoot η K - kantorovichSeq η K (k + 1) ≤ d / 2 := by
      rw [hsub, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left
        (show K * d ≤ 1 - K * kantorovichSeq η K k by dsimp [d]; linarith) hd0]
    exact (by linarith : _ ≤ ((2 : ℝ)⁻¹ ^ k * kantorovichSmallerRoot η K) / 2).trans_eq
      (by rw [pow_succ]; ring)

/-- Convergence $\lim_{k \to \infty} t_k = t_\star(\eta, K)$ of the scalar majorant sequence. -/
theorem tendsto_kantorovichSeq (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) :
    Tendsto (kantorovichSeq η K) atTop (𝓝 (kantorovichSmallerRoot η K)) := by
  have hzero := squeeze_zero (fun k ↦ sub_nonneg.mpr (kantorovichSeq_le_smallerRoot hη hK hh k))
    (kantorovichSmallerRoot_sub_kantorovichSeq_le_linear hη hK hh)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (kantorovichSmallerRoot η K))
  have hsub := (tendsto_const_nhds (x := kantorovichSmallerRoot η K)).sub hzero
  rw [sub_zero] at hsub; exact hsub.congr fun k ↦ by ring

/-- Quadratic step bound $t_{k+1} - t_k \le (2 K \eta)^{2^k - 1} \frac{\eta}{2^k}$. -/
theorem kantorovichSeq_succ_sub_le (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    kantorovichSeq η K (k + 1) - kantorovichSeq η K k ≤
      (2 * (K * η)) ^ (2 ^ k - 1) * (η / 2 ^ k) := by
  induction k with
  | zero => simp [kantorovichSeq_succ, kantorovichSeq_zero, kantorovichMajorant_def]
  | succ k ih =>
    have hinv_k1 := one_sub_mul_kantorovichSeq_ge hη hK hh (k + 1)
    have hmaj_k := kantorovichMajorant_kantorovichSeq_succ hη hK hh k
    have hstep_eq : kantorovichSeq η K (k + 2) - kantorovichSeq η K (k + 1) =
        K / 2 * (kantorovichSeq η K (k + 1) - kantorovichSeq η K k) ^ 2 /
          (1 - K * kantorovichSeq η K (k + 1)) := by
      rw [kantorovichSeq_succ, add_sub_cancel_left, hmaj_k]
    have h1 := (div_le_div_of_nonneg_left (a := K / 2 *
        (kantorovichSeq η K (k + 1) - kantorovichSeq η K k) ^ 2)
      (by positivity) (by positivity) hinv_k1).trans_eq
      (by rw [inv_pow, div_inv_eq_mul, pow_succ]; ring :
        _ = (2 : ℝ) ^ k * K * (kantorovichSeq η K (k + 1) - kantorovichSeq η K k) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (kantorovichSeq_le_succ hη hK hh k)) ih 2)
      (show 0 ≤ (2 : ℝ) ^ k * K by positivity)
    have hexp : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have h3 : (2 : ℝ) ^ k * K * ((2 * (K * η)) ^ (2 ^ k - 1) * (η / 2 ^ k)) ^ 2 =
        (2 * (K * η)) ^ (2 ^ (k + 1) - 1) * (η / 2 ^ (k + 1)) := by
      calc (2 : ℝ) ^ k * K * ((2 * (K * η)) ^ (2 ^ k - 1) * (η / 2 ^ k)) ^ 2
          = ((2 * (K * η)) ^ ((2 ^ k - 1) * 2) * (2 * (K * η))) *
              (η / (2 ^ k * 2)) := by rw [mul_pow, div_pow, ← pow_mul]; field_simp
        _ = (2 * (K * η)) ^ (2 ^ (k + 1) - 1) * (η / 2 ^ (k + 1)) := by
              rw [← pow_succ, hexp, ← pow_succ (2 : ℝ) k]
    exact hstep_eq.trans_le (h1.trans (h2.trans_eq h3))

/-- Quadratic tail bound $t_\star - t_k \le (2 K \eta)^{2^k - 1} \frac{2\eta}{2^k}$. -/
theorem kantorovichSmallerRoot_sub_kantorovichSeq_le (hη : 0 ≤ η) (hK : 0 < K) (hh : K * η ≤ 1 / 2)
    (k : ℕ) : kantorovichSmallerRoot η K - kantorovichSeq η K k ≤
      (2 * (K * η)) ^ (2 ^ k - 1) * (2 * η / 2 ^ k) := by
  have htel : ∀ m : ℕ, kantorovichSeq η K (k + m) - kantorovichSeq η K k ≤
      (2 * (K * η)) ^ (2 ^ k - 1) * (2 * η / 2 ^ k - 2 * η / 2 ^ (k + m)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpow_le : (2 * (K * η)) ^ (2 ^ (k + m) - 1) ≤ (2 * (K * η)) ^ (2 ^ k - 1) :=
        pow_le_pow_of_le_one (by positivity) (by linarith)
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k m)) 1)
      have hm_step := (kantorovichSeq_succ_sub_le hη hK hh (k + m)).trans
        (mul_le_mul_of_nonneg_right hpow_le (by positivity))
      refine ((by rw [← Nat.add_assoc]; ring : kantorovichSeq η K (k + (m + 1)) - _ =
        (kantorovichSeq η K (k + m) - kantorovichSeq η K k) +
          (kantorovichSeq η K (k + m + 1) - kantorovichSeq η K (k + m))).trans_le
        (add_le_add ih hm_step)).trans_eq ?_
      rw [← Nat.add_assoc, pow_succ (2 : ℝ) (k + m)]; field_simp; ring
  have hshift := (((tendsto_add_atTop_iff_nat k).mpr (tendsto_kantorovichSeq hη hK hh)).congr
    fun m ↦ congrArg (kantorovichSeq η K) (Nat.add_comm m k)).sub_const (kantorovichSeq η K k)
  exact le_of_tendsto hshift (Eventually.of_forall fun m ↦ (htel m).trans
    (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ 2 * η / 2 ^ (k + m) by positivity])
      (by positivity)))
end SeqProps
end MajorantCalculus

section BanachNewtonKantorovich
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_sub_fderiv_le_of_fderiv_sub_le {g : E → E} {D : Set E} (hD : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ g z) {K : ℝ}
    (hLip : ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ K * ‖y - x‖)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ K / 2 * ‖y - x‖ ^ 2 := by
  let v : E := y - x; let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦ by
    rw [show γ t = (1 - t) • x + t • y by simp only [γ, v, smul_sub, sub_smul, one_smul]; abel]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  let φ : ℝ → E := fun t ↦ g (γ t) - g x - t • fderiv ℝ g x v
  let φ' : ℝ → E := fun t ↦ (fderiv ℝ g (γ t) - fderiv ℝ g x) v
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    (((hDiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub_const (g x)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ g x v))
  have hBnd : ∀ t : ℝ, HasDerivAt (fun s ↦ K / 2 * ‖v‖ ^ 2 * s ^ 2) (K * ‖v‖ ^ 2 * t) t :=
    fun t ↦ by convert (hasDerivAt_pow 2 t).const_mul (K / 2 * ‖v‖ ^ 2) using 1; simp; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ K * ‖v‖ ^ 2 * t := fun t ht ↦ by
    have hop := hLip x hx (γ t) (hγ_mem t (Set.Ico_subset_Icc_self ht))
    have hval := ((fderiv ℝ g (γ t) - fderiv ℝ g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
    rw [show ‖γ t - x‖ = t * ‖v‖ by simp [γ, norm_smul, abs_of_nonneg ht.1]] at hval
    exact hval.trans_eq (by ring)
  simpa [φ, γ, v] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ]) hBnd hbound (Set.right_mem_Icc.mpr zero_le_one)

private lemma isInvertible_and_norm_inverse_le_of_norm_sub_id_lt [CompleteSpace E]
    {A : E →L[ℝ] E} {r : ℝ} (hr : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ r) (hr1 : r < 1) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ 1 / (1 - r) := by
  have hid_inv : (ContinuousLinearMap.id ℝ E).IsInvertible := by
    simp
  have hid_norm : ‖(ContinuousLinearMap.id ℝ E).inverse‖ ≤ (1 : ℝ) := by
    rw [ContinuousLinearMap.inverse_id]; exact ContinuousLinearMap.norm_id_le
  have hlt : (1 : ℝ) * ‖A - ContinuousLinearMap.id ℝ E‖ < 1 := by linarith
  exact ⟨hid_inv.of_mul_norm_sub_lt hid_norm hlt,
    (hid_inv.norm_inverse_le_of_mul_norm_sub_lt hid_norm hlt).trans
      (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))⟩

private lemma normalized_fderiv_inv_bound [CompleteSpace E] {D : Set E} {x₀ : E} {η K : ℝ}
    {g : E → E} (hg : HasKantorovichConditionOn D x₀ (ContinuousLinearEquiv.refl ℝ E) η K g)
    {x : E} {r : ℝ} (hx : x ∈ D) (hdist : ‖x - x₀‖ ≤ r) (hr1 : K * r < 1) :
    (fderiv ℝ g x).IsInvertible ∧ ‖(fderiv ℝ g x).inverse‖ ≤ 1 / (1 - K * r) := by
  have hinit : fderiv ℝ g x₀ = ContinuousLinearMap.id ℝ E := hg.fderiv_init
  have hlip : ‖fderiv ℝ g x - fderiv ℝ g x₀‖ ≤ K * ‖x - x₀‖ := by
    simpa using hg.norm_comp_fderiv_sub_le hg.init_mem hx
  exact isInvertible_and_norm_inverse_le_of_norm_sub_id_lt
    (by rw [← hinit]; exact hlip.trans (mul_le_mul_of_nonneg_left hdist hg.lip_pos.le)) hr1

private lemma normalized_newtonIter_majorant [CompleteSpace E] {D : Set E} {x₀ : E} {η K : ℝ}
    {g : E → E} (hg : HasKantorovichConditionOn D x₀ (ContinuousLinearEquiv.refl ℝ E) η K g)
    (k : ℕ) : ‖newtonIter g x₀ k - x₀‖ ≤ kantorovichSeq η K k ∧
      ‖g (newtonIter g x₀ k)‖ ≤ kantorovichMajorant η K (kantorovichSeq η K k) ∧
      ‖newtonIter g x₀ (k + 1) - newtonIter g x₀ k‖ ≤
        kantorovichSeq η K (k + 1) - kantorovichSeq η K k := by
  have hlip : ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ K * ‖y - x‖ := fun x hx y hy ↦ by
    simpa using hg.norm_comp_fderiv_sub_le hx hy
  have hstep : ∀ (j : ℕ), ‖newtonIter g x₀ j - x₀‖ ≤ kantorovichSeq η K j →
      ‖g (newtonIter g x₀ j)‖ ≤ kantorovichMajorant η K (kantorovichSeq η K j) →
      (fderiv ℝ g (newtonIter g x₀ j)).IsInvertible ∧
        ‖newtonIter g x₀ (j + 1) - newtonIter g x₀ j‖ ≤
          kantorovichSeq η K (j + 1) - kantorovichSeq η K j := fun j hdist_j hval_j ↦ by
    set xj := newtonIter g x₀ j
    have hxj_mem : xj ∈ D := hg.closedBall_subset (Metric.mem_closedBall.mpr
      ((dist_eq_norm xj x₀).trans_le (hdist_j.trans
        (kantorovichSeq_le_smallerRoot hg.eta_nonneg hg.lip_pos hg.mul_le_half j))))
    have hden_pos := one_sub_mul_kantorovichSeq_pos hg.eta_nonneg hg.lip_pos hg.mul_le_half j
    obtain ⟨hinv_j, hinv_norm⟩ := normalized_fderiv_inv_bound hg hxj_mem hdist_j (by linarith)
    refine ⟨hinv_j, ?_⟩
    rw [show newtonIter g x₀ (j + 1) - xj = -(fderiv ℝ g xj).inverse (g xj) by
      rw [newtonIter_succ, newtonStep_def]; abel, norm_neg, kantorovichSeq_succ,
      add_sub_cancel_left]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hinv_norm hval_j (norm_nonneg _) (by positivity))).trans_eq
      (one_div_mul_eq_div _ _)
  suffices hmain : ∀ j : ℕ, ‖newtonIter g x₀ j - x₀‖ ≤ kantorovichSeq η K j ∧
      ‖g (newtonIter g x₀ j)‖ ≤ kantorovichMajorant η K (kantorovichSeq η K j) by
    rcases hmain k with ⟨hdist_k, hval_k⟩; exact ⟨hdist_k, hval_k, (hstep k hdist_k hval_k).2⟩
  intro j; induction j with
  | zero => exact ⟨by simp, by simpa using hg.norm_symm_apply_init_le⟩
  | succ j ih =>
    rcases ih with ⟨hdist_j, hval_j⟩; obtain ⟨hinv_j, hstep_le⟩ := hstep j hdist_j hval_j
    set xj := newtonIter g x₀ j
    have hxj_mem : xj ∈ D := hg.closedBall_subset (Metric.mem_closedBall.mpr
      ((dist_eq_norm xj x₀).trans_le (hdist_j.trans
        (kantorovichSeq_le_smallerRoot hg.eta_nonneg hg.lip_pos hg.mul_le_half j))))
    have hdist_succ : ‖newtonIter g x₀ (j + 1) - x₀‖ ≤ kantorovichSeq η K (j + 1) :=
      ((by congr 1; abel : ‖newtonIter g x₀ (j + 1) - x₀‖ =
        ‖(newtonIter g x₀ (j + 1) - xj) + (xj - x₀)‖).trans_le (norm_add_le _ _)).trans
        (by linarith)
    have hxj1_mem : newtonIter g x₀ (j + 1) ∈ D := hg.closedBall_subset (Metric.mem_closedBall.mpr
      ((dist_eq_norm _ _).trans_le (hdist_succ.trans
        (kantorovichSeq_le_smallerRoot hg.eta_nonneg hg.lip_pos hg.mul_le_half (j + 1)))))
    have hlin_cancel : g xj + fderiv ℝ g xj (newtonIter g x₀ (j + 1) - xj) = 0 := by
      rw [show newtonIter g x₀ (j + 1) - xj = -(fderiv ℝ g xj).inverse (g xj) by
        rw [newtonIter_succ, newtonStep_def]; abel, map_neg, hinv_j.self_apply_inverse,
        add_neg_cancel]
    refine ⟨hdist_succ, ?_⟩
    rw [show g (newtonIter g x₀ (j + 1)) =
      g (newtonIter g x₀ (j + 1)) - g xj - fderiv ℝ g xj (newtonIter g x₀ (j + 1) - xj) by
        rw [← sub_add_eq_sub_sub, hlin_cancel, sub_zero]]
    exact ((norm_sub_fderiv_le_of_fderiv_sub_le hg.convex (fun z hz ↦ hg.differentiableAt hz)
      hlip hxj_mem hxj1_mem).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hstep_le 2) (by have hK := hg.lip_pos; positivity)))
      |>.trans_eq (kantorovichMajorant_kantorovichSeq_succ
        hg.eta_nonneg hg.lip_pos hg.mul_le_half j).symm

/-- Topological limit `limUnder atTop (newtonIter f x₀)` of Newton's iteration from `x₀`. -/
@[expose] noncomputable def kantorovichLimit (f : E → F) (x₀ : E) : E :=
  limUnder atTop (newtonIter f x₀)

/-- Defining formula of `kantorovichLimit`. -/
theorem kantorovichLimit_def (f : E → F) (x₀ : E) :
    kantorovichLimit f x₀ = limUnder atTop (newtonIter f x₀) := rfl

/-- At any zero `x₀` of `f`, `kantorovichLimit f x₀` equals `x₀`. -/
theorem kantorovichLimit_of_eq_zero {f : E → F} {x₀ : E} (hx₀ : f x₀ = 0) :
    kantorovichLimit f x₀ = x₀ := by
  rw [kantorovichLimit_def, funext (newtonIter_of_eq_zero hx₀)]
  exact tendsto_const_nhds.limUnder_eq

/-- The Newton limit of the zero map started from `x₀` equals `x₀`. -/
@[simp, grind =] theorem kantorovichLimit_zero (x₀ : E) :
    kantorovichLimit (0 : E → F) x₀ = x₀ :=
  kantorovichLimit_of_eq_zero rfl

section CompleteResults
variable [CompleteSpace E] {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ} {f : E → F}
/-- Perturbation invertibility of $Df(x)$ for $x \in D$ with $\|x - x_0\| < K^{-1}$. -/
theorem HasKantorovichConditionOn.isInvertible_fderiv_of_lt
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) {x : E} (hx : x ∈ D)
    (hdist : ‖x - x₀‖ < K⁻¹) : (fderiv ℝ f x).IsInvertible := by
  have hcomp_eq : (L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x) - ContinuousLinearMap.id ℝ E =
      (L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x - fderiv ℝ f x₀) := by
    rw [ContinuousLinearMap.comp_sub, hf.fderiv_init]; ext v; simp
  have hnorm : ‖(L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x) - ContinuousLinearMap.id ℝ E‖ ≤
      K * ‖x - x₀‖ := by rw [hcomp_eq]; exact hf.norm_comp_fderiv_sub_le hf.init_mem hx
  have hlt := (mul_lt_mul_of_pos_left hdist hf.lip_pos).trans_eq (mul_inv_cancel₀ hf.lip_pos.ne')
  have hinv := (isInvertible_and_norm_inverse_le_of_norm_sub_id_lt hnorm hlt).1
  rwa [ContinuousLinearMap.isInvertible_equiv_comp] at hinv

/-- Displacement bound $\|x_k - x_0\| \le t_k$ against the scalar majorant sequence. -/
theorem HasKantorovichConditionOn.norm_newtonIter_sub_init_le
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖newtonIter f x₀ k - x₀‖ ≤ kantorovichSeq η K k := by
  rw [← newtonIter_continuousLinearEquiv_comp L₀.symm f x₀ k]
  exact (normalized_newtonIter_majorant hf.normalized k).1

/-- Every Newton iterate $x_k$ lies in the step-$k$ majorant ball $\overline{B}(x_0, t_k)$. -/
theorem HasKantorovichConditionOn.newtonIter_mem_closedBall_kantorovichSeq
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    newtonIter f x₀ k ∈ Metric.closedBall x₀ (kantorovichSeq η K k) :=
  Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (hf.norm_newtonIter_sub_init_le k))

/-- Every Newton iterate $x_k$ lies in $\overline{B}(x_0, t_\star(\eta, K))$. -/
theorem HasKantorovichConditionOn.newtonIter_mem_closedBall
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    newtonIter f x₀ k ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K) :=
  Metric.closedBall_subset_closedBall
    (kantorovichSeq_le_smallerRoot hf.eta_nonneg hf.lip_pos hf.mul_le_half k)
    (hf.newtonIter_mem_closedBall_kantorovichSeq k)

/-- Invertibility of `fderiv ℝ f (newtonIter f x₀ k)` at every step $k \in \mathbb{N}$. -/
theorem HasKantorovichConditionOn.isInvertible_fderiv_newtonIter
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    (fderiv ℝ f (newtonIter f x₀ k)).IsInvertible := by
  have hpos := one_sub_mul_kantorovichSeq_pos hf.eta_nonneg hf.lip_pos hf.mul_le_half k
  have hlt : kantorovichSeq η K k < K⁻¹ := by rw [← one_div, lt_div_iff₀ hf.lip_pos]; linarith
  exact hf.isInvertible_fderiv_of_lt (hf.closedBall_subset (hf.newtonIter_mem_closedBall k))
    ((hf.norm_newtonIter_sub_init_le k).trans_lt hlt)

/-- Stepwise majorization $\|x_{k+1} - x_k\| \le t_{k+1} - t_k$. -/
theorem HasKantorovichConditionOn.norm_newtonIter_succ_sub_le
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖newtonIter f x₀ (k + 1) - newtonIter f x₀ k‖ ≤
      kantorovichSeq η K (k + 1) - kantorovichSeq η K k := by
  rw [← newtonIter_continuousLinearEquiv_comp L₀.symm f x₀ (k + 1),
    ← newtonIter_continuousLinearEquiv_comp L₀.symm f x₀ k]
  exact (normalized_newtonIter_majorant hf.normalized k).2.2

private lemma exists_tendsto_and_norm_sub_le (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    ∃ x_star : E, Tendsto (newtonIter f x₀) atTop (𝓝 x_star) ∧ ∀ k : ℕ,
      ‖x_star - newtonIter f x₀ k‖ ≤ kantorovichSmallerRoot η K - kantorovichSeq η K k := by
  have hdist : ∀ k m : ℕ, ‖newtonIter f x₀ (k + m) - newtonIter f x₀ k‖ ≤
      kantorovichSeq η K (k + m) - kantorovichSeq η K k := fun k m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hf.norm_newtonIter_succ_sub_le (k + m)
      exact ((by rw [← Nat.add_assoc]; congr 1; abel :
        ‖newtonIter f x₀ (k + (m + 1)) - newtonIter f x₀ k‖ =
          ‖(newtonIter f x₀ (k + m + 1) - newtonIter f x₀ (k + m)) +
            (newtonIter f x₀ (k + m) - newtonIter f x₀ k)‖).trans_le
        (norm_add_le _ _)).trans (by rw [← Nat.add_assoc]; linarith)
  have htend_t := tendsto_kantorovichSeq hf.eta_nonneg hf.lip_pos hf.mul_le_half
  have hcauchy_t : CauchySeq (kantorovichSeq η K) := htend_t.cauchySeq
  have hcauchy_x : CauchySeq (newtonIter f x₀) := by
    rw [Metric.cauchySeq_iff] at hcauchy_t ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hcauchy_t ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hle : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ((dist_eq_norm _ _).trans_le ((hdist n d).trans
      (by rw [Real.dist_eq]; exact le_abs_self _))).trans_lt (hN (n + d) hm n hn)
  obtain ⟨x_star, hx_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  refine ⟨x_star, hx_tend, fun k ↦ ?_⟩
  have hx_shift : Tendsto (fun m ↦ ‖newtonIter f x₀ (k + m) - newtonIter f x₀ k‖)
      atTop (𝓝 ‖x_star - newtonIter f x₀ k‖) := by
    have h1 := ((tendsto_add_atTop_iff_nat k).mpr hx_tend).congr fun m ↦
      congrArg (newtonIter f x₀) (Nat.add_comm m k)
    simpa only [dist_eq_norm] using h1.dist (tendsto_const_nhds (x := newtonIter f x₀ k))
  have ht_shift := (((tendsto_add_atTop_iff_nat k).mpr htend_t).congr fun m ↦
    congrArg (kantorovichSeq η K) (Nat.add_comm m k)).sub_const (kantorovichSeq η K k)
  exact le_of_tendsto_of_tendsto hx_shift ht_shift (Eventually.of_forall (hdist k))

/-- Convergence of `newtonIter f x₀` to `kantorovichLimit f x₀` in a Banach space `E`. -/
theorem HasKantorovichConditionOn.tendsto_newtonIter
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    Tendsto (newtonIter f x₀) atTop (𝓝 (kantorovichLimit f x₀)) := by
  obtain ⟨x_star, hx_tend, -⟩ := exists_tendsto_and_norm_sub_le hf
  rw [kantorovichLimit_def, hx_tend.limUnder_eq]; exact hx_tend

/-- Sharp majorant error bound $\|x_\star - x_k\| \le t_\star(\eta, K) - t_k$. -/
theorem HasKantorovichConditionOn.norm_kantorovichLimit_sub_newtonIter_le
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖kantorovichLimit f x₀ - newtonIter f x₀ k‖ ≤
      kantorovichSmallerRoot η K - kantorovichSeq η K k := by
  obtain ⟨x_star, hx_tend, hbound⟩ := exists_tendsto_and_norm_sub_le hf
  rw [kantorovichLimit_def, hx_tend.limUnder_eq]; exact hbound k

/-- The Newton limit `kantorovichLimit f x₀` lies in $\overline{B}(x_0, t_\star(\eta, K))$. -/
theorem HasKantorovichConditionOn.kantorovichLimit_mem_closedBall
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    kantorovichLimit f x₀ ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K) := by
  rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hf.norm_kantorovichLimit_sub_newtonIter_le 0

/-- The Newton limit `kantorovichLimit f x₀` is a root of `f`: $f(x_\star) = 0$. -/
theorem HasKantorovichConditionOn.apply_kantorovichLimit
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) : f (kantorovichLimit f x₀) = 0 := by
  have hmem := hf.closedBall_subset hf.kantorovichLimit_mem_closedBall
  have htend_symm := L₀.symm.continuous.tendsto _ |>.comp
    ((hf.differentiableAt hmem).continuousAt.tendsto.comp hf.tendsto_newtonIter)
  have htend_maj : Tendsto (fun k ↦ kantorovichMajorant η K (kantorovichSeq η K k))
      atTop (𝓝 0) := by
    have hcont_m := (hasDerivAt_kantorovichMajorant η K (kantorovichSmallerRoot η K)).continuousAt
    have ht := hcont_m.tendsto.comp
      (tendsto_kantorovichSeq hf.eta_nonneg hf.lip_pos hf.mul_le_half)
    rwa [kantorovichMajorant_smallerRoot hf.lip_pos hf.mul_le_half] at ht
  have hres : ∀ k : ℕ, ‖L₀.symm (f (newtonIter f x₀ k))‖ ≤
      kantorovichMajorant η K (kantorovichSeq η K k) := fun k ↦ by
    rw [← newtonIter_continuousLinearEquiv_comp L₀.symm f x₀ k]
    exact (normalized_newtonIter_majorant hf.normalized k).2.1
  have hnorm_zero := squeeze_zero (fun _ ↦ norm_nonneg _) hres htend_maj
  exact L₀.symm.map_eq_zero_iff.mp
    (norm_eq_zero.mp (tendsto_nhds_unique htend_symm.norm hnorm_zero))

/-- Quadratic error bound $\|x_\star - x_k\| \le (2 K \eta)^{2^k - 1} \frac{2\eta}{2^k}$. -/
theorem HasKantorovichConditionOn.norm_kantorovichLimit_sub_newtonIter_le_quadratic
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖kantorovichLimit f x₀ - newtonIter f x₀ k‖ ≤
      (2 * (K * η)) ^ (2 ^ k - 1) * (2 * η / 2 ^ k) :=
  (hf.norm_kantorovichLimit_sub_newtonIter_le k).trans
    (kantorovichSmallerRoot_sub_kantorovichSeq_le hf.eta_nonneg hf.lip_pos hf.mul_le_half k)

/-- Unconditional linear error bound $\|x_\star - x_k\| \le 2^{-k} t_\star(\eta, K)$. -/
theorem HasKantorovichConditionOn.norm_kantorovichLimit_sub_newtonIter_le_linear
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖kantorovichLimit f x₀ - newtonIter f x₀ k‖ ≤
      (2 : ℝ)⁻¹ ^ k * kantorovichSmallerRoot η K :=
  (hf.norm_kantorovichLimit_sub_newtonIter_le k).trans
    (kantorovichSmallerRoot_sub_kantorovichSeq_le_linear hf.eta_nonneg hf.lip_pos hf.mul_le_half k)

/-- **Affine-Covariant Banach-Space Newton–Kantorovich Theorem**: under
`HasKantorovichConditionOn D x₀ L₀ η K f` on a Banach space `E`, there exists a root
$x_\star \in \overline{B}(x_0, t_\star(\eta, K))$ of $f$ to which `newtonIter f x₀` converges with
the majorant, quadratic, and linear error bounds at every step $k \in \mathbb{N}$. -/
theorem HasKantorovichConditionOn.exists_root_and_tendsto_newtonIter
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    ∃ x_star ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K),
      f x_star = 0 ∧ Tendsto (newtonIter f x₀) atTop (𝓝 x_star) ∧
      (∀ k : ℕ, ‖x_star - newtonIter f x₀ k‖ ≤
        kantorovichSmallerRoot η K - kantorovichSeq η K k) ∧
      (∀ k : ℕ, ‖x_star - newtonIter f x₀ k‖ ≤
        (2 * (K * η)) ^ (2 ^ k - 1) * (2 * η / 2 ^ k)) ∧
      (∀ k : ℕ, ‖x_star - newtonIter f x₀ k‖ ≤
        (2 : ℝ)⁻¹ ^ k * kantorovichSmallerRoot η K) :=
  ⟨kantorovichLimit f x₀, hf.kantorovichLimit_mem_closedBall, hf.apply_kantorovichLimit,
    hf.tendsto_newtonIter, hf.norm_kantorovichLimit_sub_newtonIter_le,
    hf.norm_kantorovichLimit_sub_newtonIter_le_quadratic,
    hf.norm_kantorovichLimit_sub_newtonIter_le_linear⟩

private lemma norm_zero_sub_newtonIter_le_pow_mul_largerRoot_sub {g : E → E}
    (hg : HasKantorovichConditionOn D x₀ (ContinuousLinearEquiv.refl ℝ E) η K g)
    {z : E} (hz_mem : z ∈ D) (hgz : g z = 0) {θ : ℝ}
    (hz_init : ‖z - x₀‖ ≤ θ * kantorovichLargerRoot η K) (k : ℕ) :
    ‖z - newtonIter g x₀ k‖ ≤ θ ^ (2 ^ k) * (kantorovichLargerRoot η K - kantorovichSeq η K k) := by
  have hlip : ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ K * ‖y - x‖ := fun x hx y hy ↦ by
    simpa using hg.norm_comp_fderiv_sub_le hx hy
  induction k with
  | zero => simpa [newtonIter_zero, kantorovichSeq_zero] using hz_init
  | succ k ih =>
    let xk := newtonIter g x₀ k
    have hxk_mem : xk ∈ D := hg.closedBall_subset (hg.newtonIter_mem_closedBall k)
    have hden_pos := one_sub_mul_kantorovichSeq_pos hg.eta_nonneg hg.lip_pos hg.mul_le_half k
    obtain ⟨hinv_k, hinv_norm⟩ := normalized_fderiv_inv_bound hg hxk_mem
      (normalized_newtonIter_majorant hg k).1 (by linarith)
    have herr_eq : newtonIter g x₀ (k + 1) - z =
        (fderiv ℝ g xk).inverse (g z - g xk - fderiv ℝ g xk (z - xk)) := by
      rw [newtonIter_succ, newtonStep_def, hgz, zero_sub]
      calc xk - (fderiv ℝ g xk).inverse (g xk) - z
          = -(fderiv ℝ g xk).inverse (fderiv ℝ g xk (z - xk)) -
              (fderiv ℝ g xk).inverse (g xk) := by rw [hinv_k.inverse_apply_self]; abel
        _ = (fderiv ℝ g xk).inverse (-g xk - fderiv ℝ g xk (z - xk)) := by
              rw [← map_neg, ← map_sub]; congr 1; abel
    have htaylor := norm_sub_fderiv_le_of_fderiv_sub_le hg.convex
      (fun w hw ↦ hg.differentiableAt hw) hlip hxk_mem hz_mem
    have hstep_z : ‖z - newtonIter g x₀ (k + 1)‖ ≤
        K * ‖z - xk‖ ^ 2 / (2 * (1 - K * kantorovichSeq η K k)) := by
      rw [norm_sub_rev, herr_eq]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hinv_norm htaylor (norm_nonneg _) (by positivity))).trans_eq
        (by field_simp [hden_pos.ne'])
    have hroot_id := root_sub_next_step
      (kantorovichMajorant_largerRoot hg.lip_pos hg.mul_le_half) hden_pos.ne'
    rw [← kantorovichSeq_succ] at hroot_id
    calc ‖z - newtonIter g x₀ (k + 1)‖
        ≤ K * (θ ^ (2 ^ k) * (kantorovichLargerRoot η K - kantorovichSeq η K k)) ^ 2 /
            (2 * (1 - K * kantorovichSeq η K k)) :=
          hstep_z.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ih 2) hg.lip_pos.le)
            (by positivity))
      _ = θ ^ (2 ^ (k + 1)) * (kantorovichLargerRoot η K - kantorovichSeq η K (k + 1)) := by
          rw [hroot_id, mul_pow, ← pow_mul, pow_succ (2 : ℕ) k]; ring

private lemma eq_kantorovichLimit_of_norm_sub_newtonIter_tendsto_zero {z : E}
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, ‖z - newtonIter f x₀ k‖ ≤ b k) (hb0 : Tendsto b atTop (𝓝 0)) :
    z = kantorovichLimit f x₀ :=
  tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ by rw [dist_comm, dist_eq_norm]; exact hb k) hb0) hf.tendsto_newtonIter

/-- **Outer-ball root uniqueness**: under `HasKantorovichConditionOn D x₀ L₀ η K f`, every zero
$z \in D$ of $f$ in $\|z - x_0\| < t_{\star\star}(\eta, K)$ equals `kantorovichLimit f x₀`. -/
theorem HasKantorovichConditionOn.eq_kantorovichLimit_of_apply_eq_zero
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) {z : E} (hz_mem : z ∈ D) (hfz : f z = 0)
    (hz_lt : ‖z - x₀‖ < kantorovichLargerRoot η K) : z = kantorovichLimit f x₀ := by
  have hr_pos : 0 < kantorovichLargerRoot η K :=
    lt_of_lt_of_le (inv_pos.mpr hf.lip_pos) (inv_le_kantorovichLargerRoot hf.lip_pos)
  set θ := ‖z - x₀‖ / kantorovichLargerRoot η K
  have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg _) hr_pos.le
  have hθ1 : θ < 1 := (div_lt_one hr_pos).mpr hz_lt
  have hk_le : ∀ k : ℕ, k ≤ 2 ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
  refine eq_kantorovichLimit_of_norm_sub_newtonIter_tendsto_zero hf
    (b := fun k ↦ θ ^ k * kantorovichLargerRoot η K) (fun k ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const _)
  rw [← newtonIter_continuousLinearEquiv_comp L₀.symm f x₀ k]
  have hk := norm_zero_sub_newtonIter_le_pow_mul_largerRoot_sub hf.normalized hz_mem
    (by simp [hfz]) (by rw [div_mul_cancel₀ _ hr_pos.ne']) k
  have hsub_le := sub_le_self (kantorovichLargerRoot η K)
    (kantorovichSeq_nonneg hf.eta_nonneg hf.lip_pos hf.mul_le_half k)
  exact hk.trans ((mul_le_mul_of_nonneg_left hsub_le (pow_nonneg hθ0 _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ1.le (hk_le k)) hr_pos.le))

/-- Existence and uniqueness of the root of `f` inside $D \cap B(x_0, t_{\star\star}(\eta, K))$
when $K \eta < 1 / 2$. -/
theorem HasKantorovichConditionOn.existsUnique_root_in_openBall_largerRoot
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (hh_lt : K * η < 1 / 2) :
    ∃! z : E, z ∈ D ∧ ‖z - x₀‖ < kantorovichLargerRoot η K ∧ f z = 0 := by
  refine ⟨kantorovichLimit f x₀,
    ⟨hf.closedBall_subset hf.kantorovichLimit_mem_closedBall, ?_, hf.apply_kantorovichLimit⟩,
    fun z ⟨hzD, hz_lt, hfz⟩ ↦ hf.eq_kantorovichLimit_of_apply_eq_zero hzD hfz hz_lt⟩
  have hle : ‖kantorovichLimit f x₀ - x₀‖ ≤ kantorovichSmallerRoot η K := by
    simpa using hf.norm_kantorovichLimit_sub_newtonIter_le 0
  have hpos : 0 < Real.sqrt (1 - 2 * K * η) := Real.sqrt_pos.mpr (by linarith)
  exact hle.trans_lt (by
    rw [kantorovichSmallerRoot_def, kantorovichLargerRoot_def]
    exact div_lt_div_of_pos_right (by linarith) hf.lip_pos)

/-- **Critical closed-ball uniqueness**: at $K \eta = \frac{1}{2}$, every zero
$z \in \overline{B}(x_0, t_\star(\eta, K))$ of $f$ coincides with `kantorovichLimit f x₀`. -/
theorem HasKantorovichConditionOn.eq_kantorovichLimit_of_mem_closedBall_of_mul_eq_half
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (hh_eq : K * η = 1 / 2) {z : E}
    (hz_ball : z ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K)) (hfz : f z = 0) :
    z = kantorovichLimit f x₀ := by
  have hr_eq : kantorovichSmallerRoot η K = kantorovichLargerRoot η K := by
    simp [kantorovichSmallerRoot_def, kantorovichLargerRoot_def,
      show 1 - 2 * K * η = 0 by linarith]
  have hz_le : ‖z - x₀‖ ≤ 1 * kantorovichLargerRoot η K := by
    rw [one_mul, ← hr_eq, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hz_ball
  refine eq_kantorovichLimit_of_norm_sub_newtonIter_tendsto_zero hf
    (b := fun k ↦ kantorovichSmallerRoot η K - kantorovichSeq η K k) (fun k ↦ ?_) ?_
  · rw [← newtonIter_continuousLinearEquiv_comp L₀.symm f x₀ k, hr_eq]
    simpa using norm_zero_sub_newtonIter_le_pow_mul_largerRoot_sub hf.normalized
      (hf.closedBall_subset hz_ball) (by simp [hfz]) hz_le k
  · have hsub := (tendsto_const_nhds (x := kantorovichSmallerRoot η K)).sub
      (tendsto_kantorovichSeq hf.eta_nonneg hf.lip_pos hf.mul_le_half)
    rwa [sub_self] at hsub
end CompleteResults
end BanachNewtonKantorovich

section SharpnessAndWitnesses
/-- The scalar quadratic majorant `kantorovichMajorant η K` satisfies
`HasKantorovichConditionOn` on `Set.univ : Set ℝ` around `x₀ = 0` relative to
`ContinuousLinearEquiv.neg ℝ` whenever `0 ≤ η`, `0 < K`, and `K * η ≤ 1 / 2`. -/
theorem hasKantorovichConditionOn_kantorovichMajorant {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) : HasKantorovichConditionOn Set.univ (0 : ℝ)
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) η K (kantorovichMajorant η K) := by
  have hfderiv : ∀ t : ℝ, fderiv ℝ (kantorovichMajorant η K) t =
      ContinuousLinearMap.toSpanSingleton ℝ (K * t - 1) :=
    fun t ↦ (hasDerivAt_kantorovichMajorant η K t).hasFDerivAt.fderiv
  refine ⟨convex_univ, Set.mem_univ _, hη, hK, hh, Set.subset_univ _,
    fun t _ ↦ (hasDerivAt_kantorovichMajorant η K t).differentiableAt,
    by rw [hfderiv 0]; ext; simp, by simp [kantorovichMajorant_def, abs_of_nonneg hη],
    fun x _ y _ ↦ ?_⟩
  rw [hfderiv x, hfderiv y]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK.le (norm_nonneg _)) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_neg, ContinuousLinearEquiv.neg_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs]
  exact (calc |-(v * (K * y - 1) - v * (K * x - 1))| = |-(K * (y - x) * v)| := by congr 1; ring
    _ = K * |y - x| * |v| := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hK]).le

/-- **Exactness on the scalar quadratic model**: Newton's method on `kantorovichMajorant η K`
started from `0` produces `kantorovichSeq η K k` at every step. -/
theorem newtonIter_kantorovichMajorant (η K : ℝ) (k : ℕ) :
    newtonIter (kantorovichMajorant η K) 0 k = kantorovichSeq η K k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [newtonIter_succ, ih,
      HasDerivAt.newtonStep_eq (hasDerivAt_kantorovichMajorant η K (kantorovichSeq η K k)),
      kantorovichSeq_succ,
      show K * kantorovichSeq η K k - 1 = -(1 - K * kantorovichSeq η K k) by ring, div_neg,
      sub_neg_eq_add]

/-- On `kantorovichMajorant η K` started at `0`,
`kantorovichLimit (kantorovichMajorant η K) 0 = kantorovichSmallerRoot η K`. -/
theorem kantorovichLimit_kantorovichMajorant {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) :
    kantorovichLimit (kantorovichMajorant η K) 0 = kantorovichSmallerRoot η K := by
  have htend1 := (hasKantorovichConditionOn_kantorovichMajorant hη hK hh).tendsto_newtonIter
  rw [funext (newtonIter_kantorovichMajorant η K)] at htend1
  exact tendsto_nhds_unique htend1 (tendsto_kantorovichSeq hη hK hh)

/-- Sharp attainment $\|x_\star - x_k\| = t_\star(\eta, K) - t_k$ on the scalar quadratic model. -/
theorem norm_kantorovichLimit_sub_newtonIter_kantorovichMajorant {η K : ℝ} (hη : 0 ≤ η)
    (hK : 0 < K) (hh : K * η ≤ 1 / 2) (k : ℕ) :
    ‖kantorovichLimit (kantorovichMajorant η K) 0 -
        newtonIter (kantorovichMajorant η K) 0 k‖ =
      kantorovichSmallerRoot η K - kantorovichSeq η K k := by
  rw [kantorovichLimit_kantorovichMajorant hη hK hh, newtonIter_kantorovichMajorant η K,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (kantorovichSeq_le_smallerRoot hη hK hh k))]

/-- Vertex lower bound $\psi_{\eta, K}(t) \ge \eta - \frac{1}{2 K}$ for every $K > 0$ and
$t \in \mathbb{R}$. -/
theorem sub_one_div_two_mul_le_kantorovichMajorant (η : ℝ) {K : ℝ} (hK : 0 < K) (t : ℝ) :
    η - 1 / (2 * K) ≤ kantorovichMajorant η K t := by
  have hsq : kantorovichMajorant η K t - (η - 1 / (2 * K)) = K / 2 * (t - 1 / K) ^ 2 := by
    rw [kantorovichMajorant_def]; field_simp [hK.ne']; ring
  linarith [show 0 ≤ K / 2 * (t - 1 / K) ^ 2 by positivity]

/-- **Failure above $K \eta = 1/2$**: whenever $K > 0$ and $K \eta > \frac{1}{2}$,
$\psi_{\eta, K}(t) \ge \eta - \frac{1}{2K} > 0$ for every $t \in \mathbb{R}$. -/
theorem kantorovichMajorant_pos_of_half_lt_mul {η K : ℝ} (hK : 0 < K) (hh : 1 / 2 < K * η)
    (t : ℝ) : 0 < kantorovichMajorant η K t := by
  have hpos : 0 < η - 1 / (2 * K) := by rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  exact hpos.trans_le (sub_one_div_two_mul_le_kantorovichMajorant η hK t)

/-- Whenever $K > 0$ and $K \eta > \frac{1}{2}$, `kantorovichMajorant η K` has no real root. -/
theorem not_exists_root_kantorovichMajorant_of_half_lt_mul {η K : ℝ} (hK : 0 < K)
    (hh : 1 / 2 < K * η) : ¬ ∃ t : ℝ, kantorovichMajorant η K t = 0 := by
  rintro ⟨t, ht⟩; exact (kantorovichMajorant_pos_of_half_lt_mul hK hh t).ne' ht

/-- Positive `[Nontrivial E]` witness for `HasKantorovichConditionOn` on any nontrivial real normed
space `E` with nonzero root displacement `x_star ≠ 0` and strictly positive `η`. -/
private theorem exists_hasKantorovichConditionOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (x_star : E) (η K : ℝ) (f : E → E), x_star ≠ 0 ∧ 0 < η ∧
      HasKantorovichConditionOn Set.univ 0 (ContinuousLinearEquiv.refl ℝ E) η K f ∧
      f x_star = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x_star : E := (2 * ‖v‖)⁻¹ • v
  have hx_ne : x_star ≠ 0 := smul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hv_pos.ne')) hv
  have hx_norm : ‖x_star‖ = 1 / 2 := by
    simp only [x_star, norm_smul, norm_inv, norm_mul, Real.norm_ofNat, norm_norm]
    field_simp [hv_pos.ne']
  have hfderiv : ∀ z : E, fderiv ℝ (fun x ↦ x - x_star) z = ContinuousLinearMap.id ℝ E :=
    fun z ↦ ((hasFDerivAt_id z).sub_const x_star).fderiv
  refine ⟨x_star, 1 / 2, 1, fun x ↦ x - x_star, hx_ne, by norm_num, ?_, sub_self x_star⟩
  refine ⟨convex_univ, Set.mem_univ _, by norm_num, by norm_num, by norm_num,
    Set.subset_univ _, fun x _ ↦ differentiableAt_id.sub (differentiableAt_const x_star),
    hfderiv 0, by simp [hx_norm], fun x _ y _ ↦ ?_⟩
  rw [hfderiv x, hfderiv y, sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity

/-- Negative `[Nontrivial E]` witness for `HasKantorovichConditionOn` on any nontrivial real normed
space `E`. -/
private theorem exists_not_hasKantorovichConditionOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ∃ f : E → E, Differentiable ℝ f ∧
      ¬ HasKantorovichConditionOn Set.univ 0 (ContinuousLinearEquiv.refl ℝ E) (1 / 4) 1 f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hv_pos.ne'
  refine ⟨fun x ↦ x + w, differentiable_id.add (differentiable_const w), fun h ↦ ?_⟩
  have hnorm := h.norm_symm_apply_init_le
  simp only [zero_add, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
    hw_norm] at hnorm; linarith
end SharpnessAndWitnesses
end PaperLib.Optimization
