module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Optimization.Nonconvex.BlockSurrogate.KLDescent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tangent Majorants, Quadratic Majorization, and Subspace Majorize–Minimize

Paper-independent theory of Majorization–Minimization (MM) algorithms on sets, real Hilbert
spaces, and finite-dimensional Euclidean spaces:

1. **Tangent majorants and closure calculus**: `Optimization.IsTangentMajorant`, conic and
   additive closure (sums, scalar offsets, nonnegative scaling, finite sums), domination
   monotonicity, and abstract one-step and iterative MM descent.
2. **Isotropic descent-lemma majorant and constant-stepsize gradient descent**:
   `Optimization.isoMajorant` ($Q_\mu$), the Lipschitz-gradient descent lemma establishing
   `IsTangentMajorant` (`Optimization.isTangentMajorant_isoMajorant`), one-step sufficient
   decrease, asymptotic stationarity ($\sum \|\nabla \Phi(x_n)\|^2 < \infty$ and
   $\nabla \Phi(x_n) \to 0$) on general real Hilbert spaces, and finite-length KL convergence
   in finite dimensions (`Optimization.summable_sub_and_tendsto_of_gd_kl`).
3. **Anisotropic matrix quadratic majorants and subspace MM optimality**:
   `Optimization.quadMajorant` ($Q_A$) and `Optimization.subspaceMMUpdate` ($T_{\mathrm{MM}}$)
   via the Hermitian spectral Moore–Penrose pseudoinverse `Matrix.hermitianPseudoInverse`,
   Loewner monotonicity, column-rank-free normal equations, exact subspace minimization and
   quadratic decrease, and specializations to full-space ($D = 1$) and 1D steepest
   ($D = [-g_0]$) updates.
4. **Coercive boundedness and Chouzenoux–Jezierska–Pesquet–Talbot (2013) Subspace MM KL
   convergence**: cocompact-level-set boundedness
   (`Optimization.isBounded_of_tendsto_cocompact_antitone`) and global finite-length convergence of
   subspace MM (`Optimization.summable_sub_and_tendsto_of_subspaceMM_kl`).
5. **Non-vacuity and sharpness witnesses**: 2D anisotropic convergence and sharpness of the
   gradient-inclusion condition $-g(x_n) \in \mathrm{ran}\, D_n$.

## Main declarations

- `Optimization.IsTangentMajorant`, `Optimization.isTangentMajorant_def`,
  `Optimization.isTangentMajorant_iff`, `Optimization.IsTangentMajorant.add`,
  `Optimization.IsTangentMajorant.const_add`, `Optimization.IsTangentMajorant.smul`,
  `Optimization.IsTangentMajorant.sum`, `Optimization.IsTangentMajorant.mono`,
  `Optimization.IsTangentMajorant.descent`, `Optimization.IsTangentMajorant.antitone`.
- `Optimization.isoMajorant`, `Optimization.isoMajorant_def`, `Optimization.isoMajorant_self`,
  `Optimization.isTangentMajorant_isoMajorant`,
  `Optimization.descent_of_isTangentMajorant_isoMajorant`,
  `Optimization.tendsto_grad_zero_of_gd`, `Optimization.summable_sub_and_tendsto_of_gd_kl`.
- `Optimization.quadMajorant`, `Optimization.quadMajorant_def`, `Optimization.quadMajorant_self`,
  `Optimization.isTangentMajorant_quadMajorant_mono`, `Optimization.subspaceMMUpdate`,
  `Optimization.subspaceMMUpdate_def`, `Optimization.posSemidef_subspaceGram`,
  `Optimization.subspaceGram_mul_hermitianPseudoInverse_mul`,
  `Optimization.subspaceMMUpdate_normal_eq`, `Optimization.isMinOn_subspaceMMUpdate`,
  `Optimization.subspaceMMUpdate_quadMajorant_eq`, `Optimization.subspaceMMUpdate_full_eq`,
  `Optimization.isUniqueMin_quadMajorant_full`, `Optimization.subspaceMMUpdate_steepest_eq`.
- `Optimization.isBounded_of_tendsto_cocompact_antitone`,
  `Optimization.summable_sub_and_tendsto_of_subspaceMM_kl`.
- `Optimization.exists_subspaceMM_anisotropic_convergence_witness`,
  `Optimization.exists_subspaceMM_not_tendsto_without_grad_in_range`.

## References

* Alessandro Benfenati, Emilie Chouzenoux, Giorgia Franchini, Salla Latva-Aijo, Dominik
  Narnhofer, et al., *Majorization-Minimization for sparse SVMs*, arXiv:2308.16858 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace Optimization

/-! ### 1. Tangent Majorants and Closure Calculus -/

section TangentMajorant

variable {X : Type*}

/-- A function `h : X → X → ℝ` is a tangent majorant of `Φ : X → ℝ` at `x' : X` if `h`
globally dominates `Φ` in its first argument and equals `Φ x'` at `x = x'`. -/
def IsTangentMajorant (Φ : X → ℝ) (h : X → X → ℝ) (x' : X) : Prop :=
  (∀ x : X, Φ x ≤ h x x') ∧ h x' x' = Φ x'

/-- Definitional unfolding of `Optimization.IsTangentMajorant`. -/
theorem isTangentMajorant_def (Φ : X → ℝ) (h : X → X → ℝ) (x' : X) :
    IsTangentMajorant Φ h x' = ((∀ x : X, Φ x ≤ h x x') ∧ h x' x' = Φ x') := by rfl

/-- Characterization of `Optimization.IsTangentMajorant`. -/
@[simp, grind =]
theorem isTangentMajorant_iff {Φ : X → ℝ} {h : X → X → ℝ} {x' : X} :
    IsTangentMajorant Φ h x' ↔ (∀ x : X, Φ x ≤ h x x') ∧ h x' x' = Φ x' := Iff.rfl

/-- Dominance inequality extracted from `IsTangentMajorant`. -/
theorem IsTangentMajorant.le {Φ : X → ℝ} {h : X → X → ℝ} {x' : X}
    (ht : IsTangentMajorant Φ h x') (x : X) : Φ x ≤ h x x' := ht.1 x

/-- Tangency equality extracted from `IsTangentMajorant`. -/
theorem IsTangentMajorant.eq_self {Φ : X → ℝ} {h : X → X → ℝ} {x' : X}
    (ht : IsTangentMajorant Φ h x') : h x' x' = Φ x' := ht.2

/-- Tangent majorants are closed under pointwise addition. -/
theorem IsTangentMajorant.add {Φ₁ Φ₂ : X → ℝ} {h₁ h₂ : X → X → ℝ} {x' : X}
    (ht₁ : IsTangentMajorant Φ₁ h₁ x') (ht₂ : IsTangentMajorant Φ₂ h₂ x') :
    IsTangentMajorant (fun x ↦ Φ₁ x + Φ₂ x) (fun x y ↦ h₁ x y + h₂ x y) x' :=
  ⟨fun x ↦ add_le_add (ht₁.1 x) (ht₂.1 x), by simp [ht₁.2, ht₂.2]⟩

/-- Adding a constant preserves tangent majorization. -/
theorem IsTangentMajorant.const_add {Φ : X → ℝ} {h : X → X → ℝ} {x' : X} (c : ℝ)
    (ht : IsTangentMajorant Φ h x') :
    IsTangentMajorant (fun x ↦ c + Φ x) (fun x y ↦ c + h x y) x' :=
  ⟨fun x ↦ add_le_add_right (ht.1 x) c, by simp [ht.2]⟩

/-- Nonnegative scalar multiplication preserves tangent majorization. -/
theorem IsTangentMajorant.smul {Φ : X → ℝ} {h : X → X → ℝ} {x' : X} {α : ℝ} (hα : 0 ≤ α)
    (ht : IsTangentMajorant Φ h x') :
    IsTangentMajorant (fun x ↦ α * Φ x) (fun x y ↦ α * h x y) x' :=
  ⟨fun x ↦ mul_le_mul_of_nonneg_left (ht.1 x) hα, by simp [ht.2]⟩

/-- Finite `Finset`-indexed sums of tangent majorants are tangent majorants of the sum objective. -/
theorem IsTangentMajorant.sum {ι : Type*} (s : Finset ι) {Φ : ι → X → ℝ}
    {h : ι → X → X → ℝ} {x' : X} (ht : ∀ i ∈ s, IsTangentMajorant (Φ i) (h i) x') :
    IsTangentMajorant (fun x ↦ ∑ i ∈ s, Φ i x) (fun x y ↦ ∑ i ∈ s, h i x y) x' :=
  ⟨fun x ↦ Finset.sum_le_sum fun i hi ↦ (ht i hi).1 x,
    Finset.sum_congr rfl fun i hi ↦ (ht i hi).2⟩

/-- Domination monotonicity: any surrogate `h₂` lying above a tangent majorant `h₁` globally
while not exceeding `Φ x'` at `x'` is itself a tangent majorant of `Φ` at `x'`. -/
theorem IsTangentMajorant.mono {Φ : X → ℝ} {h₁ h₂ : X → X → ℝ} {x' : X}
    (ht₁ : IsTangentMajorant Φ h₁ x') (hle : ∀ x : X, h₁ x x' ≤ h₂ x x')
    (hs : h₂ x' x' ≤ Φ x') :
    IsTangentMajorant Φ h₂ x' :=
  ⟨fun x ↦ (ht₁.1 x).trans (hle x), le_antisymm hs ((ht₁.1 x').trans (hle x'))⟩

/-- Abstract one-step MM descent: reducing a tangent majorant below its value at `x'` decreases
the objective `Φ`. -/
theorem IsTangentMajorant.descent {Φ : X → ℝ} {h : X → X → ℝ} {x' xNext : X}
    (ht : IsTangentMajorant Φ h x') (hstep : h xNext x' ≤ h x' x') :
    Φ xNext ≤ Φ x' :=
  (ht.1 xNext).trans (hstep.trans_eq ht.2)

/-- Iterative MM monotonicity: any sequence with nonincreasing majorant step `h (x (n + 1)) (x n)`
generates an antitone objective sequence `n ↦ Φ (x n)`. -/
theorem IsTangentMajorant.antitone {Φ : X → ℝ} {h : X → X → ℝ} {x : ℕ → X}
    (ht : ∀ n : ℕ, IsTangentMajorant Φ h (x n))
    (hstep : ∀ n : ℕ, h (x (n + 1)) (x n) ≤ h (x n) (x n)) :
    Antitone (fun n ↦ Φ (x n)) :=
  antitone_nat_of_succ_le fun n ↦ (ht n).descent (hstep n)

end TangentMajorant

/-! ### 2. Isotropic Quadratic Descent-Lemma Majorant and Constant-Stepsize GD -/

section IsotropicMajorantAndGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Isotropic quadratic surrogate
`Q_μ(x, x') = Φ x' + ⟪g x', x - x'⟫_ℝ + (μ / 2) * ‖x - x'‖ ^ 2`. -/
noncomputable def isoMajorant (Φ : E → ℝ) (g : E → E) (μ : ℝ) (x x' : E) : ℝ :=
  Φ x' + ⟪g x', x - x'⟫_ℝ + (μ / 2) * ‖x - x'‖ ^ 2

/-- Definitional unfolding of `Optimization.isoMajorant`. -/
theorem isoMajorant_def (Φ : E → ℝ) (g : E → E) (μ : ℝ) (x x' : E) :
    isoMajorant Φ g μ x x' = Φ x' + ⟪g x', x - x'⟫_ℝ + (μ / 2) * ‖x - x'‖ ^ 2 := by rfl

/-- Evaluation of `isoMajorant` on the diagonal `x = x'`. -/
@[simp, grind =]
theorem isoMajorant_self (Φ : E → ℝ) (g : E → E) (μ : ℝ) (x' : E) :
    isoMajorant Φ g μ x' x' = Φ x' := by
  simp [isoMajorant_def]

/-- **Isotropic quadratic descent-lemma majorant**: if `Φ` has Fréchet gradient `g` everywhere on
a real Hilbert space `E` and `g` is `L`-Lipschitz with `L ≤ μ`, then `isoMajorant Φ g μ` is
a tangent majorant of `Φ` at every `x' : E`. -/
theorem isTangentMajorant_isoMajorant [CompleteSpace E] {Φ : E → ℝ} {g : E → E} {L μ : ℝ}
    (hgrad : ∀ x : E, HasGradientAt Φ (g x) x)
    (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hLμ : L ≤ μ) (x' : E) :
    IsTangentMajorant Φ (isoMajorant Φ g μ) x' := by
  refine ⟨fun x ↦ ?_, isoMajorant_self Φ g μ x'⟩
  set v : E := x - x'
  let H : ℝ → ℝ := fun t ↦ Φ (x' + t • v) - Φ x' - t * ⟪g x', v⟫_ℝ - (μ / 2) * ‖v‖ ^ 2 * t ^ 2
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      (⟪g (x' + t • v) - g x', v⟫_ℝ - μ * ‖v‖ ^ 2 * t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x' + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x'
    have hf : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E (g (x' + t • v))) (x' + t • v) :=
      hasGradientAt_iff_hasFDerivAt.mp (hgrad (x' + t • v))
    have hcomp : HasDerivAt (fun s : ℝ ↦ Φ (x' + s • v)) ⟪g (x' + t • v), v⟫_ℝ t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt t hline
    have h0 : HasDerivAt (fun s : ℝ ↦ Φ (x' + s • v) - Φ x') ⟪g (x' + t • v), v⟫_ℝ t :=
      (hcomp.fun_sub (hasDerivAt_const t (Φ x'))).congr_deriv (sub_zero _)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g x', v⟫_ℝ) ⟪g x', v⟫_ℝ t :=
      ((hasDerivAt_id t).mul_const ⟪g x', v⟫_ℝ).congr_deriv (one_mul _)
    have hquad : HasDerivAt (fun s : ℝ ↦ (μ / 2) * ‖v‖ ^ 2 * s ^ 2) (μ * ‖v‖ ^ 2 * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul ((μ / 2) * ‖v‖ ^ 2)).congr_deriv ?_
      ring
    have hdiff := (h0.fun_sub hlin).fun_sub hquad
    refine hdiff.congr_deriv ?_
    rw [inner_sub_left]
  have hH_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, ⟪g (x' + t • v) - g x', v⟫_ℝ - μ * ‖v‖ ^ 2 * t ≤ 0 := by
    intro t ht
    have hcs : ⟪g (x' + t • v) - g x', v⟫_ℝ ≤ ‖g (x' + t • v) - g x'‖ * ‖v‖ :=
      real_inner_le_norm _ _
    have hl : ‖g (x' + t • v) - g x'‖ ≤ L * ‖t • v‖ := by
      simpa only [add_sub_cancel_left] using hlip (x' + t • v) x'
    have hnorm : ‖t • v‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hmul : ‖g (x' + t • v) - g x'‖ * ‖v‖ ≤ L * ‖v‖ ^ 2 * t := by
      calc ‖g (x' + t • v) - g x'‖ * ‖v‖
          ≤ (L * ‖t • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
        _ = L * ‖v‖ ^ 2 * t := by rw [hnorm]; ring
    have hL : L * ‖v‖ ^ 2 * t ≤ μ * ‖v‖ ^ 2 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLμ (sq_nonneg _)) ht.1
    linarith
  have hH_anti : AntitoneOn H (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hH_deriv t).hasDerivWithinAt)
      (fun t ht ↦ hH_nonpos t (interior_subset ht))
  have hH10 : H 1 ≤ H 0 := hH_anti (by simp) (by simp) zero_le_one
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = Φ x - (Φ x' + ⟪g x', x - x'⟫_ℝ + (μ / 2) * ‖x - x'‖ ^ 2) := by
    simp only [H, one_smul, one_mul, one_pow]
    have hx' : x' + v = x := by simp [v]
    rw [hx']; ring
  rw [isoMajorant_def]
  linarith

/-- One-step sufficient decrease from an isotropic tangent majorant at `x`:
`Φ (x - α • g x) + α * (1 - α * μ / 2) * ‖g x‖ ^ 2 ≤ Φ x`. -/
theorem descent_of_isTangentMajorant_isoMajorant {Φ : E → ℝ} {g : E → E} {μ : ℝ} {x : E}
    (ht : IsTangentMajorant Φ (isoMajorant Φ g μ) x) (α : ℝ) :
    Φ (x - α • g x) + α * (1 - α * μ / 2) * ‖g x‖ ^ 2 ≤ Φ x := by
  have hle := ht.1 (x - α • g x)
  rw [isoMajorant_def] at hle
  have hsub : x - α • g x - x = (-α) • g x := by simp [neg_smul]
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hle
  linarith

/-- **Constant-stepsize gradient descent asymptotic stationarity** on a real Hilbert space:
under `L`-Lipschitz gradient with `L ≤ μ`, stepsize `0 < α < 2 / μ`, and lower bounded objective
along `x (n + 1) = x n - α • g (x n)`, the objective sequence is antitone,
`Summable (fun n ↦ ‖g (x n)‖ ^ 2)`, `g (x n) → 0`, and every cluster point `xStar` satisfies
`g xStar = 0`. -/
theorem tendsto_grad_zero_of_gd [CompleteSpace E] {Φ : E → ℝ} {g : E → E} {L μ α B : ℝ}
    (hgrad : ∀ x : E, HasGradientAt Φ (g x) x)
    (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hL0 : 0 ≤ L) (hLμ : L ≤ μ) (hμ : 0 < μ) (hα0 : 0 < α) (hαμ : α < 2 / μ)
    {x : ℕ → E} (hx : ∀ n : ℕ, x (n + 1) = x n - α • g (x n))
    (hB : ∀ n : ℕ, B ≤ Φ (x n)) :
    Antitone (fun n ↦ Φ (x n)) ∧
      Summable (fun n ↦ ‖g (x n)‖ ^ 2) ∧
      Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) ∧
      ∀ xStar : E, MapClusterPt xStar atTop x → g xStar = 0 := by
  have hc_pos : 0 < α * (1 - α * μ / 2) := by
    have hα_mul : α * μ < 2 := (lt_div_iff₀ hμ).mp hαμ
    exact mul_pos hα0 (by linarith)
  have hstep : ∀ n : ℕ, Φ (x (n + 1)) + α * (1 - α * μ / 2) * ‖g (x n)‖ ^ 2 ≤ Φ (x n) := by
    intro n
    rw [hx n]
    exact descent_of_isTangentMajorant_isoMajorant
      (isTangentMajorant_isoMajorant hgrad hlip hLμ (x n)) α
  have hanti : Antitone (fun n ↦ Φ (x n)) := antitone_nat_of_succ_le fun n ↦ by
    linarith [hstep n, mul_nonneg hc_pos.le (sq_nonneg ‖g (x n)‖)]
  have hbound_sum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (α * (1 - α * μ / 2)) * ‖g (x n)‖ ^ 2 ≤ Φ (x 0) - B := by
    intro N
    have htel : ∑ n ∈ Finset.range N, (Φ (x n) - Φ (x (n + 1))) = Φ (x 0) - Φ (x N) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ n ∈ Finset.range N, (α * (1 - α * μ / 2)) * ‖g (x n)‖ ^ 2
        ≤ ∑ n ∈ Finset.range N, (Φ (x n) - Φ (x (n + 1))) :=
          Finset.sum_le_sum fun n _ ↦ by linarith [hstep n]
      _ = Φ (x 0) - Φ (x N) := htel
      _ ≤ Φ (x 0) - B := by linarith [hB N]
  have hsumm_c : Summable (fun n ↦ (α * (1 - α * μ / 2)) * ‖g (x n)‖ ^ 2) :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hbound_sum
  have hsumm_sq : Summable (fun n ↦ ‖g (x n)‖ ^ 2) := by
    have heq : (fun n ↦ ‖g (x n)‖ ^ 2) =
        fun n ↦ (α * (1 - α * μ / 2))⁻¹ * ((α * (1 - α * μ / 2)) * ‖g (x n)‖ ^ 2) := by
      ext n
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [heq]
    exact hsumm_c.mul_left _
  have hg_zero : Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq0 : Tendsto (fun n ↦ ‖g (x n)‖ ^ 2) atTop (𝓝 0) := hsumm_sq.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hcluster : ∀ xStar : E, MapClusterPt xStar atTop x → g xStar = 0 := by
    intro xStar hxStar
    have hg_cont : Continuous g := by
      refine LipschitzWith.continuous (K := Real.toNNReal L) ?_
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL0] using hlip u v
    have h1 : MapClusterPt (g xStar) atTop (fun n ↦ g (x n)) :=
      hg_cont.continuousAt.mapClusterPt hxStar
    exact eq_of_nhds_neBot (ClusterPt.mono h1 hg_zero)
  exact ⟨hanti, hsumm_sq, hg_zero, hcluster⟩

/-- **Constant-stepsize gradient descent KL convergence** in finite dimensions: when `Φ` is `C¹`
with `L`-Lipschitz gradient (`L ≤ μ`, `0 < α < 2 / μ`), satisfies `IsSubdiffKLFun`, and generates a
bounded GD trajectory `x (n + 1) = x n - α • g (x n)`, the trajectory has finite length and
converges to a stationary point `xStar` (`g xStar = 0`). -/
theorem summable_sub_and_tendsto_of_gd_kl [FiniteDimensional ℝ E] [CompleteSpace E]
    {Φ : E → ℝ} {g : E → E} {L μ α : ℝ}
    (hgrad : ∀ x : E, HasGradientAt Φ (g x) x)
    (hc1 : ContDiff ℝ 1 Φ)
    (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hLμ : L ≤ μ) (hμ : 0 < μ) (hα0 : 0 < α) (hαμ : α < 2 / μ)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun x ↦ (Φ x : EReal)))
    {x : ℕ → E} (hx : ∀ n : ℕ, x (n + 1) = x n - α • g (x n))
    (hbdd : Bornology.IsBounded (range x)) :
    Antitone (fun n ↦ Φ (x n)) ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖) ∧
      ∃ xStar : E, Tendsto x atTop (𝓝 xStar) ∧ g xStar = 0 := by
  have ha_pos : 0 < (1 - α * μ / 2) / α := by
    have hα_mul : α * μ < 2 := (lt_div_iff₀ hμ).mp hαμ
    exact div_pos (by linarith) hα0
  have hb_pos : 0 < max L 0 + α⁻¹ := by
    have h1 : 0 ≤ max L 0 := le_max_right L 0
    have h2 : 0 < α⁻¹ := inv_pos.mpr hα0
    linarith
  let d : ℕ → ℝ := fun n ↦ ‖x (n + 1) - x n‖
  have hstep_norm : ∀ n : ℕ, ‖g (x n)‖ = α⁻¹ * d n := fun n ↦ by
    have hdiff : x (n + 1) - x n = (-α) • g (x n) := by rw [hx n]; simp [neg_smul]
    simp only [d, hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα0]
    rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
  have hH1 : ∀ n : ℕ, (Φ (x (n + 1)) : EReal) + (((1 - α * μ / 2) / α * (d n) ^ 2 : ℝ) : EReal) ≤
      (Φ (x n) : EReal) := fun n ↦ by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdesc := descent_of_isTangentMajorant_isoMajorant
      (isTangentMajorant_isoMajorant hgrad hlip hLμ (x n)) α
    rw [← hx n] at hdesc
    have hcoeff : α * (1 - α * μ / 2) * ‖g (x n)‖ ^ 2 = (1 - α * μ / 2) / α * (d n) ^ 2 := by
      rw [hstep_norm n]; field_simp [hα0.ne']
    linarith
  have hH2 : ∀ n : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (Φ y : EReal)) (x (n + 1)),
        ‖w‖ ≤ (max L 0 + α⁻¹) * d n := fun n ↦ by
    refine ⟨fderiv ℝ Φ (x (n + 1)), ?_, ?_⟩
    · rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (hc1.contDiffAt)]
      exact mem_singleton _
    · have hf_eq : fderiv ℝ Φ (x (n + 1)) =
          InnerProductSpace.toDual ℝ E (g (x (n + 1))) :=
        (hasGradientAt_iff_hasFDerivAt.mp (hgrad (x (n + 1)))).fderiv
      rw [hf_eq, LinearIsometryEquiv.norm_map]
      have htri : ‖g (x (n + 1))‖ ≤ ‖g (x (n + 1)) - g (x n)‖ + ‖g (x n)‖ := by
        calc ‖g (x (n + 1))‖ = ‖(g (x (n + 1)) - g (x n)) + g (x n)‖ := by abel_nf
          _ ≤ ‖g (x (n + 1)) - g (x n)‖ + ‖g (x n)‖ := norm_add_le _ _
      have hlip_n : ‖g (x (n + 1)) - g (x n)‖ ≤ max L 0 * d n :=
        (hlip (x (n + 1)) (x n)).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
      have hg_n : ‖g (x n)‖ = α⁻¹ * d n := hstep_norm n
      linarith
  have hH3 : ∀ (z : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (x ∘ σ) atTop (𝓝 z) →
      (Φ z : EReal) ≠ ⊤ ∧ Tendsto (fun j ↦ ((Φ (x (σ j)) : EReal)).toReal) atTop
        (𝓝 ((Φ z : EReal)).toReal) := fun z σ _ hlim ↦ by
    refine ⟨EReal.coe_ne_top (Φ z), ?_⟩
    simpa only [EReal.toReal_coe, Function.comp_def] using
      ((hc1.continuous.continuousAt.tendsto).comp hlim)
  obtain ⟨_, _, hsumm_d⟩ := PaperLib.Optimization.summable_step_and_tendsto_of_kl_descent
    ha_pos hb_pos (fun y ↦ EReal.coe_ne_bot (Φ y)) hkl hbdd
    (fun k ↦ EReal.coe_ne_top (Φ (x k))) (fun _ ↦ norm_nonneg _) hH1 hH2 hH3
  have hanti : Antitone (fun n ↦ Φ (x n)) := antitone_nat_of_succ_le fun n ↦ by
    have hk := hH1 n
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    linarith [mul_nonneg ha_pos.le (sq_nonneg (d n))]
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa [d, dist_eq_norm, norm_sub_rev] using hsumm_d)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_stat : g xStar = 0 := by
    have hg_zero : Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd0 : Tendsto d atTop (𝓝 0) := hsumm_d.tendsto_atTop_zero
      simpa only [hstep_norm, mul_zero] using hd0.const_mul α⁻¹
    have hg_cont : Continuous g := by
      refine LipschitzWith.continuous (K := Real.toNNReal (max L 0)) ?_
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      simpa only [dist_eq_norm, Real.coe_toNNReal (max L 0) (le_max_right L 0)] using
        (hlip u v).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    exact tendsto_nhds_unique (hg_cont.continuousAt.tendsto.comp hxStar) hg_zero
  exact ⟨hanti, hsumm_d, xStar, hxStar, hg_stat⟩

end IsotropicMajorantAndGD

/-! ### 3. Anisotropic Matrix Quadratic Majorants and Subspace MM Optimality -/

section SubspaceMM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Anisotropic matrix quadratic surrogate on `EuclideanSpace ℝ ι`:
`Q_A(x, x') = Φ x' + ⟪g x', x - x'⟫_ℝ + (1 / 2) * ⟪x - x', (A x').toEuclideanLin (x - x')⟫_ℝ`. -/
noncomputable def quadMajorant (Φ : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x x' : EuclideanSpace ℝ ι) : ℝ :=
  Φ x' + ⟪g x', x - x'⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x', (A x').toEuclideanLin (x - x')⟫_ℝ

/-- Definitional unfolding of `Optimization.quadMajorant`. -/
theorem quadMajorant_def (Φ : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x x' : EuclideanSpace ℝ ι) :
    quadMajorant Φ g A x x' =
      Φ x' + ⟪g x', x - x'⟫_ℝ + (1 / 2 : ℝ) * ⟪x - x', (A x').toEuclideanLin (x - x')⟫_ℝ := by
  rfl

/-- Evaluation of `quadMajorant` on the diagonal `x = x'`. -/
@[simp, grind =]
theorem quadMajorant_self (Φ : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x' : EuclideanSpace ℝ ι) :
    quadMajorant Φ g A x' x' = Φ x' := by
  simp [quadMajorant_def]

/-- **Loewner monotonicity of matrix quadratic majorants**: if `quadMajorant Φ g A₁` is a tangent
majorant of `Φ` at `x'` and `A₁ x' ≤ A₂ x'` in the Loewner order, then `quadMajorant Φ g A₂` is
also a tangent majorant of `Φ` at `x'`. -/
theorem isTangentMajorant_quadMajorant_mono {Φ : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A₁ A₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x' : EuclideanSpace ℝ ι}
    (ht : IsTangentMajorant Φ (quadMajorant Φ g A₁) x')
    (hle : A₁ x' ≤ A₂ x') :
    IsTangentMajorant Φ (quadMajorant Φ g A₂) x' := by
  refine ht.mono (fun x ↦ ?_) (by simp)
  rw [quadMajorant_def, quadMajorant_def]
  have hpsd : (A₂ x' - A₁ x').PosSemidef := Matrix.le_iff.mp hle
  have hnonneg : 0 ≤ (x - x').ofLp ⬝ᵥ ((A₂ x' - A₁ x') *ᵥ (x - x').ofLp) :=
    hpsd.dotProduct_mulVec_nonneg _
  have hquad : ⟪x - x', (A₁ x').toEuclideanLin (x - x')⟫_ℝ ≤
      ⟪x - x', (A₂ x').toEuclideanLin (x - x')⟫_ℝ := by
    have hdiff : ⟪x - x', (A₂ x').toEuclideanLin (x - x')⟫_ℝ -
        ⟪x - x', (A₁ x').toEuclideanLin (x - x')⟫_ℝ =
        (x - x').ofLp ⬝ᵥ ((A₂ x' - A₁ x') *ᵥ (x - x').ofLp) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, dotProduct, Matrix.sub_mulVec, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  linarith

/-- Subspace MM update operator
`x - D (Dᵀ A₀ D)⁺ Dᵀ g₀` using the Hermitian spectral Moore–Penrose pseudoinverse
`Matrix.hermitianPseudoInverse`. -/
noncomputable def subspaceMMUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x g₀ : EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) (D : Matrix ι κ ℝ) :
    EuclideanSpace ℝ ι :=
  x - D.toEuclideanLin
    ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀))

/-- Definitional unfolding of `Optimization.subspaceMMUpdate`. -/
theorem subspaceMMUpdate_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x g₀ : EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) (D : Matrix ι κ ℝ) :
    subspaceMMUpdate x g₀ A₀ D =
      x - D.toEuclideanLin
        ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀)) := by rfl

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma toEuclideanLin_one {m : Type*} [Fintype m] [DecidableEq m] :
    (1 : Matrix m m ℝ).toEuclideanLin = LinearMap.id := by
  ext v i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint M

private lemma toEuclideanLin_mul_eq_comp {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
/-- For symmetric positive definite `A₀ : Matrix ι ι ℝ` and any subspace basis `D : Matrix ι κ ℝ`,
the reduced Gram matrix `Dᵀ * A₀ * D` is symmetric positive semidefinite. -/
theorem posSemidef_subspaceGram {κ : Type*} [Finite κ]
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) (D : Matrix ι κ ℝ) :
    (Dᵀ * A₀ * D).PosSemidef := by
  let : Fintype κ := Fintype.ofFinite κ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA₀.posSemidef.conjTranspose_mul_mul_same D

/-- **Normal-equation pseudoinverse identity without column-rank assumptions**: when `A₀` is
positive definite, `(Dᵀ * A₀ * D) * (Dᵀ * A₀ * D)⁺` fixes every vector in `ran (Dᵀ)` on the
Euclidean space `EuclideanSpace ℝ κ`. -/
theorem subspaceGram_mul_hermitianPseudoInverse_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) (D : Matrix ι κ ℝ) (g₀ : EuclideanSpace ℝ ι) :
    (Dᵀ * A₀ * D).toEuclideanLin
      ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀)) =
      Dᵀ.toEuclideanLin g₀ := by
  let B : Matrix κ κ ℝ := Dᵀ * A₀ * D
  have hB : B.PosSemidef := posSemidef_subspaceGram hA₀ D
  have hB_herm : B.IsHermitian := hB.isHermitian
  have hrange : Dᵀ.toEuclideanLin g₀ ∈ LinearMap.range B.toEuclideanLin := by
    have horth : ∀ u ∈ (LinearMap.range B.toEuclideanLin)ᗮ, ⟪u, Dᵀ.toEuclideanLin g₀⟫_ℝ = 0 := by
      intro u hu
      have hin : ⟪u, B.toEuclideanLin u⟫_ℝ = 0 := by
        have hmem : B.toEuclideanLin u ∈ LinearMap.range B.toEuclideanLin := ⟨u, rfl⟩
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ u).mp hu _ hmem
      have hDu : D.toEuclideanLin u = 0 := by
        have hB_quad : ⟪u, B.toEuclideanLin u⟫_ℝ =
            ⟪D.toEuclideanLin u, A₀.toEuclideanLin (D.toEuclideanLin u)⟫_ℝ := by
          rw [show B = Dᴴ * A₀ * D from by simp [B, Matrix.conjTranspose_eq_transpose_of_trivial],
            toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [hB_quad, inner_toEuclideanLin_eq_dotProduct] at hin
        by_contra hne
        have hne' : (D.toEuclideanLin u).ofLp ≠ 0 := fun h0 ↦ hne (WithLp.ofLp_injective 2 h0)
        have hpos : 0 < star (D.toEuclideanLin u).ofLp ⬝ᵥ A₀ *ᵥ (D.toEuclideanLin u).ofLp :=
          hA₀.dotProduct_mulVec_pos hne'
        rw [star_trivial] at hpos
        linarith
      rw [toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right, hDu, inner_zero_left]
    have hmem_orth_orth : Dᵀ.toEuclideanLin g₀ ∈ ((LinearMap.range B.toEuclideanLin)ᗮ)ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr horth
    simpa only [Submodule.orthogonal_orthogonal] using hmem_orth_orth
  have hproj : B.hermitianRangeProj.toEuclideanLin (Dᵀ.toEuclideanLin g₀) =
      Dᵀ.toEuclideanLin g₀ :=
    (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hB_herm _).mpr hrange
  rwa [Matrix.hermitianRangeProj_def, toEuclideanLin_mul_eq_comp, LinearMap.comp_apply] at hproj

/-- **Normal equations for `subspaceMMUpdate`** without column-rank assumptions: for positive
definite `A₀`, `Dᵀ (g₀ + A₀ (subspaceMMUpdate x g₀ A₀ D - x)) = 0`. -/
theorem subspaceMMUpdate_normal_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x g₀ : EuclideanSpace ℝ ι) {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) (D : Matrix ι κ ℝ) :
    Dᵀ.toEuclideanLin
      (g₀ + A₀.toEuclideanLin (subspaceMMUpdate x g₀ A₀ D - x)) = 0 := by
  have hdiff : subspaceMMUpdate x g₀ A₀ D - x =
      -D.toEuclideanLin
        ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀)) := by
    rw [subspaceMMUpdate_def]; abel
  rw [hdiff, map_add, map_neg, map_neg]
  have hB : Dᵀ.toEuclideanLin (A₀.toEuclideanLin (D.toEuclideanLin
      ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀)))) =
      Dᵀ.toEuclideanLin g₀ := by
    calc Dᵀ.toEuclideanLin (A₀.toEuclideanLin (D.toEuclideanLin
            ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀))))
        = (Dᵀ * A₀ * D).toEuclideanLin
            ((Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀)) := by
          simp only [toEuclideanLin_mul_eq_comp, LinearMap.comp_apply]
      _ = Dᵀ.toEuclideanLin g₀ := subspaceGram_mul_hermitianPseudoInverse_mul hA₀ D g₀
  rw [hB, add_neg_cancel]

/-- **Exact subspace minimization**: when `A x` is positive definite,
`uStar = -(Dᵀ * A x * D)⁺ (Dᵀ (g x))` globally minimizes `u ↦ quadMajorant Φ g A (x + D u) x`
over `EuclideanSpace ℝ κ`. -/
theorem isMinOn_subspaceMMUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι}
    (hAx : (A x).PosDef) (D : Matrix ι κ ℝ) :
    IsMinOn (fun u : EuclideanSpace ℝ κ ↦ quadMajorant Φ g A (x + D.toEuclideanLin u) x)
      Set.univ
      (-((Dᵀ * A x * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin (g x)))) := by
  set uStar : EuclideanSpace ℝ κ :=
    -((Dᵀ * A x * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin (g x)))
  have hdStar : D.toEuclideanLin uStar = subspaceMMUpdate x (g x) (A x) D - x := by
    rw [subspaceMMUpdate_def, map_neg]; abel
  intro u _
  have hnorm := subspaceMMUpdate_normal_eq x (g x) hAx D
  set v : EuclideanSpace ℝ κ := u - uStar
  have horth : ⟪g x + (A x).toEuclideanLin (D.toEuclideanLin uStar), D.toEuclideanLin v⟫_ℝ = 0 := by
    rw [hdStar, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_transpose_eq_adjoint, hnorm,
      inner_zero_left]
  have hAx_adj : (A x).toEuclideanLin.adjoint = (A x).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hAx.isHermitian.eq]
  have hsymm : ⟪D.toEuclideanLin uStar, (A x).toEuclideanLin (D.toEuclideanLin v)⟫_ℝ =
      ⟪D.toEuclideanLin v, (A x).toEuclideanLin (D.toEuclideanLin uStar)⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_left, hAx_adj, real_inner_comm]
  have hpsd_v : 0 ≤ ⟪D.toEuclideanLin v, (A x).toEuclideanLin (D.toEuclideanLin v)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hAx.posSemidef.dotProduct_mulVec_nonneg _
  have hu_eq : u = uStar + v := by simp [v]
  change quadMajorant Φ g A (x + D.toEuclideanLin uStar) x ≤
    quadMajorant Φ g A (x + D.toEuclideanLin u) x
  rw [hu_eq, map_add]
  rw [quadMajorant_def, quadMajorant_def, add_sub_cancel_left, add_sub_cancel_left,
    inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right]
  have hlin : ⟪g x, D.toEuclideanLin v⟫_ℝ +
      ⟪D.toEuclideanLin v, (A x).toEuclideanLin (D.toEuclideanLin uStar)⟫_ℝ = 0 := by
    have hcomm : ⟪(A x).toEuclideanLin (D.toEuclideanLin uStar), D.toEuclideanLin v⟫_ℝ =
        ⟪D.toEuclideanLin v, (A x).toEuclideanLin (D.toEuclideanLin uStar)⟫_ℝ :=
      real_inner_comm _ _
    have h1 := horth
    rw [inner_add_left, hcomm] at h1
    exact h1
  linarith

/-- **Exact surrogate decrease identity** for `xNext = subspaceMMUpdate x (g x) (A x) D`:
`quadMajorant Φ g A xNext x = Φ x - (1 / 2) * ⟪xNext - x, (A x).toEuclideanLin (xNext - x)⟫_ℝ`. -/
theorem subspaceMMUpdate_quadMajorant_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι}
    (hAx : (A x).PosDef) (D : Matrix ι κ ℝ) :
    quadMajorant Φ g A (subspaceMMUpdate x (g x) (A x) D) x =
      Φ x - (1 / 2 : ℝ) * ⟪subspaceMMUpdate x (g x) (A x) D - x,
        (A x).toEuclideanLin (subspaceMMUpdate x (g x) (A x) D - x)⟫_ℝ := by
  set uStar : EuclideanSpace ℝ κ :=
    -((Dᵀ * A x * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin (g x)))
  set dStar : EuclideanSpace ℝ ι := subspaceMMUpdate x (g x) (A x) D - x
  have hdStar : dStar = D.toEuclideanLin uStar := by
    simp only [dStar, uStar, subspaceMMUpdate_def, map_neg]; abel
  have hnorm := subspaceMMUpdate_normal_eq x (g x) hAx D
  have h0 : ⟪g x + (A x).toEuclideanLin dStar, dStar⟫_ℝ = 0 := by
    conv_lhs => rhs; rw [hdStar]
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_transpose_eq_adjoint, hnorm,
      inner_zero_left]
  have hcomm : ⟪(A x).toEuclideanLin dStar, dStar⟫_ℝ =
      ⟪dStar, (A x).toEuclideanLin dStar⟫_ℝ := real_inner_comm _ _
  rw [inner_add_left, hcomm] at h0
  rw [quadMajorant_def]
  change Φ x + ⟪g x, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪dStar, (A x).toEuclideanLin dStar⟫_ℝ =
    Φ x - (1 / 2 : ℝ) * ⟪dStar, (A x).toEuclideanLin dStar⟫_ℝ
  linarith

/-- **Full-space specialization (`D = 1`)**: when `A₀` is positive definite,
`subspaceMMUpdate x g₀ A₀ 1 = x - A₀⁻¹.toEuclideanLin g₀`. -/
theorem subspaceMMUpdate_full_eq (x g₀ : EuclideanSpace ℝ ι)
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) :
    subspaceMMUpdate x g₀ A₀ (1 : Matrix ι ι ℝ) = x - A₀⁻¹.toEuclideanLin g₀ := by
  rw [subspaceMMUpdate_def]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, toEuclideanLin_one,
    LinearMap.id_apply]
  rw [Matrix.hermitianPseudoInverse_of_posDef hA₀]

/-- **Unique global minimizer** of the full-space quadratic majorant `y ↦ quadMajorant Φ g A y x`
when `(A x).PosDef`: `y` globally minimizes `y ↦ quadMajorant Φ g A y x` iff
`y = x - (A x)⁻¹.toEuclideanLin (g x)`. -/
theorem isUniqueMin_quadMajorant_full (Φ : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι}
    (hAx : (A x).PosDef) :
    ∀ y : EuclideanSpace ℝ ι,
      IsMinOn (fun z ↦ quadMajorant Φ g A z x) Set.univ y ↔
        y = x - (A x)⁻¹.toEuclideanLin (g x) := by
  set yStar : EuclideanSpace ℝ ι := x - (A x)⁻¹.toEuclideanLin (g x)
  have hyStar_eq : (A x).toEuclideanLin (yStar - x) = -(g x) := by
    have hdiff : yStar - x = -((A x)⁻¹.toEuclideanLin (g x)) := by simp only [yStar]; abel
    rw [hdiff, map_neg, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp,
      Matrix.mul_nonsing_inv (A x) ((Matrix.isUnit_iff_isUnit_det (A x)).mp hAx.isUnit),
      toEuclideanLin_one, LinearMap.id_apply]
  have hdiff_id : ∀ y : EuclideanSpace ℝ ι,
      quadMajorant Φ g A y x - quadMajorant Φ g A yStar x =
        (1 / 2 : ℝ) * ⟪y - yStar, (A x).toEuclideanLin (y - yStar)⟫_ℝ := by
    intro y
    set d : EuclideanSpace ℝ ι := y - yStar
    have hyx : y - x = (yStar - x) + d := by simp [d]
    have hAx_adj : (A x).toEuclideanLin.adjoint = (A x).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hAx.isHermitian.eq]
    have hsymm :
        ⟪yStar - x, (A x).toEuclideanLin d⟫_ℝ = ⟪d, (A x).toEuclideanLin (yStar - x)⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left, hAx_adj, real_inner_comm]
    rw [quadMajorant_def, quadMajorant_def, hyx, map_add, inner_add_right, inner_add_left,
      inner_add_right, inner_add_right, hsymm, hyStar_eq]
    have hcancel : ⟪g x, d⟫_ℝ + ⟪d, -g x⟫_ℝ = 0 := by
      rw [inner_neg_right, real_inner_comm d (g x)]; ring
    linarith
  intro y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hle : quadMajorant Φ g A y x ≤ quadMajorant Φ g A yStar x := hy (mem_univ yStar)
    have hid := hdiff_id y
    rw [inner_toEuclideanLin_eq_dotProduct] at hid
    by_contra hne
    have hne' : (y - yStar).ofLp ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < star (y - yStar).ofLp ⬝ᵥ (A x) *ᵥ (y - yStar).ofLp :=
      hAx.dotProduct_mulVec_pos hne'
    rw [star_trivial] at hpos
    linarith
  · subst hy
    intro z _
    have hid := hdiff_id z
    rw [inner_toEuclideanLin_eq_dotProduct] at hid
    have hnonneg : 0 ≤ (z - yStar).ofLp ⬝ᵥ (A x) *ᵥ (z - yStar).ofLp :=
      hAx.posSemidef.dotProduct_mulVec_nonneg _
    have hsub_nn : 0 ≤ quadMajorant Φ g A z x - quadMajorant Φ g A yStar x := by
      rw [hid]
      exact mul_nonneg (by norm_num) hnonneg
    exact sub_nonneg.mp hsub_nn

/-- **One-dimensional steepest-direction specialization (`κ = Fin 1`, column `-g₀`)**: for
positive definite `A₀`, `subspaceMMUpdate x g₀ A₀ (Matrix.of fun i _ ↦ -g₀ i)` equals
`x - (‖g₀‖ ^ 2 / ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ) • g₀` (with `0 / 0 = 0` when `g₀ = 0`). -/
theorem subspaceMMUpdate_steepest_eq (x g₀ : EuclideanSpace ℝ ι)
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) :
    subspaceMMUpdate x g₀ A₀ (Matrix.of fun i (_ : Fin 1) ↦ -g₀ i) =
      x - (‖g₀‖ ^ 2 / ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ) • g₀ := by
  let D : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ -g₀ i
  by_cases hg0 : g₀ = 0
  · subst hg0
    have hD : D = 0 := by ext i j; simp [D]
    change subspaceMMUpdate x 0 A₀ D = _
    rw [subspaceMMUpdate_def, hD, map_zero, LinearMap.zero_apply, sub_zero,
      norm_zero, zero_pow two_ne_zero, zero_div, zero_smul, sub_zero]
  · set uStar : EuclideanSpace ℝ (Fin 1) :=
      (Dᵀ * A₀ * D).hermitianPseudoInverse.toEuclideanLin (Dᵀ.toEuclideanLin g₀)
    have hgram := subspaceGram_mul_hermitianPseudoInverse_mul hA₀ D g₀
    have hB_entry : (Dᵀ * A₀ * D) 0 0 = ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ := by
      have hneg : ⟪-g₀, A₀.toEuclideanLin (-g₀)⟫_ℝ = ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ := by
        simp [map_neg, inner_neg_left, inner_neg_right]
      rw [← hneg, inner_toEuclideanLin_eq_dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.of_apply, Finset.sum_mul,
        dotProduct, Matrix.mulVec, PiLp.neg_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hB_pos : 0 < ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      have hg0' : g₀.ofLp ≠ 0 := fun h0 ↦ hg0 (WithLp.ofLp_injective 2 h0)
      simpa only [star_trivial] using hA₀.dotProduct_mulVec_pos hg0'
    have hDt_g : Dᵀ.toEuclideanLin g₀ 0 = -‖g₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, D, Matrix.of_apply, Real.norm_eq_abs, sq_abs,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hu0 : ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ * uStar 0 = -‖g₀‖ ^ 2 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hgram
      change ((Dᵀ * A₀ * D).toEuclideanLin uStar) 0 = Dᵀ.toEuclideanLin g₀ 0 at h0
      rw [hDt_g] at h0
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, hB_entry] using h0
    have hu_eq : uStar 0 = -(‖g₀‖ ^ 2 / ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ) := by
      field_simp [hB_pos.ne']; linarith
    have hDu : D.toEuclideanLin uStar = (‖g₀‖ ^ 2 / ⟪g₀, A₀.toEuclideanLin g₀⟫_ℝ) • g₀ := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, D, Matrix.of_apply, hu_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    change subspaceMMUpdate x g₀ A₀ D = _
    rw [subspaceMMUpdate_def]
    change x - D.toEuclideanLin uStar = _
    rw [hDu]

end SubspaceMM

/-! ### 4. Coercive Boundedness and Subspace MM Global KL Convergence -/

section SubspaceMMConvergence

/-- **Coercive level-set boundedness**: on any metric space `M`, if `Φ : M → ℝ` tends to `+∞`
along `Filter.cocompact M` and `n ↦ Φ (x n)` is antitone, then `Set.range x` is bounded. -/
theorem isBounded_of_tendsto_cocompact_antitone {M : Type*} [PseudoMetricSpace M]
    {Φ : M → ℝ} (hcoerc : Tendsto Φ (cocompact M) atTop)
    {x : ℕ → M} (hanti : Antitone (fun n ↦ Φ (x n))) :
    Bornology.IsBounded (range x) := by
  have hev : ∀ᶠ z in cocompact M, Φ (x 0) < Φ z :=
    hcoerc.eventually (eventually_gt_atTop (Φ (x 0)))
  obtain ⟨K, hKc, hK⟩ := Filter.mem_cocompact.mp hev
  refine hKc.isBounded.subset ?_
  rintro _ ⟨n, rfl⟩
  by_contra hxK
  exact absurd (hanti (Nat.zero_le n)) (not_le.mpr (hK hxK))

/-- **Chouzenoux–Jezierska–Pesquet–Talbot (2013) Subspace MM global KL convergence**: on
`EuclideanSpace ℝ ι`, assume `Φ` is `C¹` with `L`-Lipschitz gradient `g`
(`∀ x, HasGradientAt Φ (g x) x`) and satisfies `IsSubdiffKLFun (fun x ↦ (Φ x : EReal))`.
If `A`, `D n`, `νMin > 0`, `νMax`, and a bounded sequence `x : ℕ → EuclideanSpace ℝ ι` satisfy
at every `n`:
1. `IsTangentMajorant Φ (quadMajorant Φ g A) (x n)` and `(A (x n)).IsSymm`;
2. `νMin * ‖v‖ ^ 2 ≤ ⟪v, (A (x n)).toEuclideanLin v⟫_ℝ` and
   `‖(A (x n)).toEuclideanLin v‖ ≤ νMax * ‖v‖` for all `v`;
3. `x (n + 1) = subspaceMMUpdate (x n) (g (x n)) (A (x n)) (D n)` and
   `-(g (x n)) ∈ LinearMap.range (D n).toEuclideanLin`;

then `(Φ (x n))` is antitone, `Summable (fun n ↦ ‖x (n + 1) - x n‖)`, and there exists
`xStar` with `x n → xStar` and `g xStar = 0`. -/
theorem summable_sub_and_tendsto_of_subspaceMM_kl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : ℝ} (hgrad : ∀ x : EuclideanSpace ℝ ι, HasGradientAt Φ (g x) x)
    (hc1 : ContDiff ℝ 1 Φ)
    (hlip : ∀ x y : EuclideanSpace ℝ ι, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun x ↦ (Φ x : EReal)))
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix ι (κ n) ℝ)
    {νMin νMax : ℝ} (hνMin : 0 < νMin)
    {x : ℕ → EuclideanSpace ℝ ι}
    (hmaj : ∀ n, IsTangentMajorant Φ (quadMajorant Φ g A) (x n))
    (hsymm : ∀ n, (A (x n)).IsSymm)
    (hlb : ∀ n (v : EuclideanSpace ℝ ι), νMin * ‖v‖ ^ 2 ≤ ⟪v, (A (x n)).toEuclideanLin v⟫_ℝ)
    (hub : ∀ n (v : EuclideanSpace ℝ ι), ‖(A (x n)).toEuclideanLin v‖ ≤ νMax * ‖v‖)
    (hstep : ∀ n, x (n + 1) = subspaceMMUpdate (x n) (g (x n)) (A (x n)) (D n))
    (hrange : ∀ n, -(g (x n)) ∈ LinearMap.range (D n).toEuclideanLin)
    (hbdd : Bornology.IsBounded (range x)) :
    Antitone (fun n ↦ Φ (x n)) ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖) ∧
      ∃ xStar : EuclideanSpace ℝ ι, Tendsto x atTop (𝓝 xStar) ∧ g xStar = 0 := by
  have hPosDef : ∀ n, (A (x n)).PosDef := fun n ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hsymm n), fun v hv ↦ ?_⟩
    set ve : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hve_ne : ve ≠ 0 := fun h0 ↦ hv (congr_arg WithLp.ofLp h0)
    have hve_pos : 0 < ‖ve‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hve_ne)
    have hinner : star v ⬝ᵥ A (x n) *ᵥ v = ⟪ve, (A (x n)).toEuclideanLin ve⟫_ℝ := by
      simp only [star_trivial, ve, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hinner]
    exact lt_of_lt_of_le (mul_pos hνMin hve_pos) (hlb n ve)
  let d : ℕ → ℝ := fun n ↦ ‖x (n + 1) - x n‖
  have hH1 : ∀ n : ℕ, (Φ (x (n + 1)) : EReal) + ((νMin / 2 * (d n) ^ 2 : ℝ) : EReal) ≤
      (Φ (x n) : EReal) := fun n ↦ by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := (hmaj n).1 (x (n + 1))
    have h2 : quadMajorant Φ g A (x (n + 1)) (x n) =
        Φ (x n) - (1 / 2 : ℝ) * ⟪x (n + 1) - x n,
          (A (x n)).toEuclideanLin (x (n + 1) - x n)⟫_ℝ := by
      rw [hstep n]
      exact subspaceMMUpdate_quadMajorant_eq Φ g (hPosDef n) (D n)
    have h3 := hlb n (x (n + 1) - x n)
    dsimp only [d]
    linarith
  have hgn_bound : ∀ n : ℕ, ‖g (x n)‖ ≤ max νMax 0 * d n := fun n ↦ by
    obtain ⟨w, hw⟩ := hrange n
    have hnorm := subspaceMMUpdate_normal_eq (x n) (g (x n)) (hPosDef n) (D n)
    rw [← hstep n] at hnorm
    have h0 : ⟪(D n).toEuclideanLin w,
        g (x n) + (A (x n)).toEuclideanLin (x (n + 1) - x n)⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_transpose_eq_adjoint, hnorm,
        inner_zero_right]
    rw [hw, inner_add_right, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq] at h0
    have hsq : ‖g (x n)‖ ^ 2 ≤ ‖g (x n)‖ * ‖(A (x n)).toEuclideanLin (x (n + 1) - x n)‖ := by
      have hpos : ‖g (x n)‖ ^ 2 = -⟪g (x n), (A (x n)).toEuclideanLin (x (n + 1) - x n)⟫_ℝ := by
        linarith
      rw [hpos]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hub_n : ‖(A (x n)).toEuclideanLin (x (n + 1) - x n)‖ ≤ max νMax 0 * d n :=
      (hub n (x (n + 1) - x n)).trans
        (mul_le_mul_of_nonneg_right (le_max_left νMax 0) (norm_nonneg _))
    rcases eq_or_lt_of_le (norm_nonneg (g (x n))) with hg0 | hg_pos
    · rw [← hg0]
      exact mul_nonneg (le_max_right νMax 0) (norm_nonneg _)
    · have hmul : ‖g (x n)‖ * ‖g (x n)‖ ≤ ‖g (x n)‖ * (max νMax 0 * d n) := by
        have h1 : ‖g (x n)‖ * ‖(A (x n)).toEuclideanLin (x (n + 1) - x n)‖ ≤
            ‖g (x n)‖ * (max νMax 0 * d n) :=
          mul_le_mul_of_nonneg_left hub_n hg_pos.le
        linarith [show ‖g (x n)‖ * ‖g (x n)‖ = ‖g (x n)‖ ^ 2 by ring]
      exact le_of_mul_le_mul_left hmul hg_pos
  let b : ℝ := max L 0 + max νMax 0 + 1
  have hb_pos : 0 < b := by
    have h1 : 0 ≤ max L 0 := le_max_right L 0
    have h2 : 0 ≤ max νMax 0 := le_max_right νMax 0
    linarith
  have hH2 : ∀ n : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (Φ y : EReal)) (x (n + 1)),
        ‖w‖ ≤ b * d n := fun n ↦ by
    refine ⟨fderiv ℝ Φ (x (n + 1)), ?_, ?_⟩
    · rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (hc1.contDiffAt)]
      exact mem_singleton _
    · have hf_eq : fderiv ℝ Φ (x (n + 1)) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (g (x (n + 1))) :=
        (hasGradientAt_iff_hasFDerivAt.mp (hgrad (x (n + 1)))).fderiv
      rw [hf_eq, LinearIsometryEquiv.norm_map]
      have htri : ‖g (x (n + 1))‖ ≤ ‖g (x (n + 1)) - g (x n)‖ + ‖g (x n)‖ := by
        calc ‖g (x (n + 1))‖ = ‖(g (x (n + 1)) - g (x n)) + g (x n)‖ := by abel_nf
          _ ≤ ‖g (x (n + 1)) - g (x n)‖ + ‖g (x n)‖ := norm_add_le _ _
      have hlip_n : ‖g (x (n + 1)) - g (x n)‖ ≤ max L 0 * d n :=
        (hlip (x (n + 1)) (x n)).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
      have hd_nn : 0 ≤ d n := norm_nonneg _
      have := hgn_bound n
      dsimp only [b]
      linarith
  have hH3 : ∀ (z : EuclideanSpace ℝ ι) (σ : ℕ → ℕ), StrictMono σ → Tendsto (x ∘ σ) atTop (𝓝 z) →
      (Φ z : EReal) ≠ ⊤ ∧ Tendsto (fun j ↦ ((Φ (x (σ j)) : EReal)).toReal) atTop
        (𝓝 ((Φ z : EReal)).toReal) := fun z σ _ hlim ↦ by
    refine ⟨EReal.coe_ne_top (Φ z), ?_⟩
    simpa only [EReal.toReal_coe, Function.comp_def] using
      ((hc1.continuous.continuousAt.tendsto).comp hlim)
  obtain ⟨_, _, hsumm_d⟩ := PaperLib.Optimization.summable_step_and_tendsto_of_kl_descent
    (half_pos hνMin) hb_pos (fun y ↦ EReal.coe_ne_bot (Φ y)) hkl hbdd
    (fun k ↦ EReal.coe_ne_top (Φ (x k))) (fun _ ↦ norm_nonneg _) hH1 hH2 hH3
  have hanti : Antitone (fun n ↦ Φ (x n)) := antitone_nat_of_succ_le fun n ↦ by
    have hk := hH1 n
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    linarith [mul_nonneg (half_pos hνMin).le (sq_nonneg (d n))]
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa [d, dist_eq_norm, norm_sub_rev] using hsumm_d)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_stat : g xStar = 0 := by
    have hd0 : Tendsto d atTop (𝓝 0) := hsumm_d.tendsto_atTop_zero
    have hg0 : Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hgn_bound
        (by simpa only [mul_zero] using hd0.const_mul (max νMax 0))
    have hg_cont : Continuous g := by
      refine LipschitzWith.continuous (K := Real.toNNReal (max L 0)) ?_
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      simpa only [dist_eq_norm, Real.coe_toNNReal (max L 0) (le_max_right L 0)] using
        (hlip u v).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    exact tendsto_nhds_unique (hg_cont.continuousAt.tendsto.comp hxStar) hg0
  exact ⟨hanti, hsumm_d, xStar, hxStar, hg_stat⟩

end SubspaceMMConvergence

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def witnessQuadPhi (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖z‖ ^ 2

private lemma hasGradientAt_witnessQuadPhi (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessQuadPhi z z := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_smul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) _ z
  convert hd using 1
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
  norm_num

private lemma contDiff_witnessQuadPhi : ContDiff ℝ 1 witnessQuadPhi := by
  have heq : witnessQuadPhi = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by
    ext z
    rw [witnessQuadPhi, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [heq]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact contDiff_const.mul (((p0.contDiff.of_le le_top).pow 2).add
    ((p1.contDiff.of_le le_top).pow 2))

private lemma isSubdiffKLFun_witnessQuadPhi :
    VariationalAnalysis.IsSubdiffKLFun
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (witnessQuadPhi z : EReal)) := by
  intro z _
  by_cases hz : z = 0
  · subst hz
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem,
      1, TauCeti.lojasiewiczProfile 1 (1 / 2),
      TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
        ⟨by norm_num, by norm_num⟩, fun y _ _ _ hyval ξ hξ ↦ ?_⟩
    have hξeq : ξ = fderiv ℝ witnessQuadPhi y := by
      have heq := VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (g := witnessQuadPhi) (x := y) contDiff_witnessQuadPhi.contDiffAt
      rwa [heq, Set.mem_singleton_iff] at hξ
    have hnorm : ‖ξ‖ = ‖y‖ := by
      rw [hξeq, (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_witnessQuadPhi y)).fderiv,
        LinearIsometryEquiv.norm_map]
    dsimp only at hyval ⊢
    simp only [EReal.toReal_coe, witnessQuadPhi, norm_zero, zero_pow two_ne_zero, mul_zero]
      at hyval ⊢
    have hy_pos : (0 : ℝ) < (1 / 2 : ℝ) * ‖y‖ ^ 2 := by linarith [hyval.1]
    have hy_norm_pos : 0 < ‖y‖ := by
      rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hp
      · exfalso; rw [← h0] at hy_pos; norm_num at hy_pos
      · exact hp
    rw [sub_zero, TauCeti.deriv_lojasiewiczProfile (by norm_num) hy_pos, hnorm, one_mul,
      Real.rpow_neg hy_pos.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_sq (norm_nonneg y)]
    have hs_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hs_le : Real.sqrt (1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    have hcalc : (Real.sqrt (1 / 2 : ℝ) * ‖y‖)⁻¹ * ‖y‖ = (Real.sqrt (1 / 2 : ℝ))⁻¹ := by
      field_simp [hy_norm_pos.ne', hs_pos.ne']
    rw [hcalc]
    exact (one_le_inv₀ hs_pos).mpr hs_le
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ (witnessQuadPhi y : EReal)) z := by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        contDiff_witnessQuadPhi.contDiffAt, Set.mem_singleton_iff]
      intro h
      have hfd : fderiv ℝ witnessQuadPhi z =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z :=
        (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_witnessQuadPhi z)).fderiv
      rw [hfd] at h
      exact hz ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
        (by simpa using h.symm))
    exact VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) h0

private noncomputable def witnessAnisoMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(2 : ℝ), 4]

private lemma isSymm_witnessAnisoMat : witnessAnisoMat.IsSymm :=
  Matrix.diagonal_transpose _

private lemma lb_witnessAnisoMat (v : EuclideanSpace ℝ (Fin 2)) :
    (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, witnessAnisoMat.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, PiLp.norm_sq_eq_of_L2]
  simp only [witnessAnisoMat, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 1)]

private lemma ub_witnessAnisoMat (v : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessAnisoMat.toEuclideanLin v‖ ≤ (4 : ℝ) * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [witnessAnisoMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0)]

private lemma posDef_witnessAnisoMat : witnessAnisoMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr isSymm_witnessAnisoMat, fun v hv ↦ ?_⟩
  set ve : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hve_ne : ve ≠ 0 := fun h0 ↦ hv (congr_arg WithLp.ofLp h0)
  have hve_pos : 0 < ‖ve‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hve_ne)
  have hinner : star v ⬝ᵥ witnessAnisoMat *ᵥ v = ⟪ve, witnessAnisoMat.toEuclideanLin ve⟫_ℝ := by
    simpa [star_trivial, ve] using (inner_toEuclideanLin_eq_dotProduct witnessAnisoMat ve ve).symm
  rw [hinner]
  exact lt_of_lt_of_le (mul_pos zero_lt_two hve_pos) (lb_witnessAnisoMat ve)

private lemma isTangentMajorant_witnessQuadPhi_aniso (z : EuclideanSpace ℝ (Fin 2)) :
    IsTangentMajorant witnessQuadPhi
      (quadMajorant witnessQuadPhi id (fun _ ↦ witnessAnisoMat)) z := by
  have hiso : IsTangentMajorant witnessQuadPhi (isoMajorant witnessQuadPhi id 1) z :=
    isTangentMajorant_isoMajorant hasGradientAt_witnessQuadPhi
      (fun u v ↦ by simp only [one_mul, le_refl]) le_rfl z
  have h1 : IsTangentMajorant witnessQuadPhi (quadMajorant witnessQuadPhi id (fun _ ↦ 1)) z := by
    refine hiso.mono (fun y ↦ ?_) (by simp)
    rw [isoMajorant_def, quadMajorant_def, toEuclideanLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  refine isTangentMajorant_quadMajorant_mono h1 ?_
  rw [Matrix.le_iff]
  have hdiff : witnessAnisoMat - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(1 : ℝ), 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessAnisoMat] <;> norm_num
  rw [hdiff]
  refine Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- **2D anisotropic subspace MM convergence witness**: for `Φ z = (1 / 2) * ‖z‖ ^ 2`,
`g = id`, `A₀ = diag(2, 4)`, `x₀ = (1, 1)`, and steepest directions `D n = [-g (x n)]`, all
hypotheses of `summable_sub_and_tendsto_of_subspaceMM_kl` hold and `x n → 0` with finite
length. -/
theorem exists_subspaceMM_anisotropic_convergence_witness :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (D : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ z, HasGradientAt Φ (g z) z) ∧
      ContDiff ℝ 1 Φ ∧
      (∀ u v, ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      VariationalAnalysis.IsSubdiffKLFun (fun z ↦ (Φ z : EReal)) ∧
      (∀ n, IsTangentMajorant Φ (quadMajorant Φ g A) (x n)) ∧
      (∀ n, (A (x n)).IsSymm) ∧
      (∀ n v, 2 * ‖v‖ ^ 2 ≤ ⟪v, (A (x n)).toEuclideanLin v⟫_ℝ) ∧
      (∀ n v, ‖(A (x n)).toEuclideanLin v‖ ≤ 4 * ‖v‖) ∧
      (∀ n, x (n + 1) = subspaceMMUpdate (x n) (g (x n)) (A (x n)) (D n)) ∧
      (∀ n, -(g (x n)) ∈ LinearMap.range (D n).toEuclideanLin) ∧
      x 0 ≠ 0 ∧
      Antitone (fun n ↦ Φ (x n)) ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖) ∧
      Tendsto x atTop (𝓝 0) ∧
      g 0 = 0 := by
  let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessAnisoMat
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec (WithLp.toLp 2 ![(1 : ℝ), 1])
    fun _ cur ↦ subspaceMMUpdate cur cur witnessAnisoMat (Matrix.of fun i (_ : Fin 1) ↦ -cur i)
  let D : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun n ↦ Matrix.of fun i (_ : Fin 1) ↦ -(x n i)
  have hstep : ∀ n, x (n + 1) = subspaceMMUpdate (x n) (id (x n)) (A (x n)) (D n) := fun _ ↦ rfl
  have hrange : ∀ n, -(id (x n)) ∈ LinearMap.range (D n).toEuclideanLin := fun n ↦ by
    refine ⟨WithLp.toLp 2 ![(1 : ℝ)], ?_⟩
    ext i
    simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hmaj : ∀ n, IsTangentMajorant witnessQuadPhi (quadMajorant witnessQuadPhi id A) (x n) :=
    fun n ↦ isTangentMajorant_witnessQuadPhi_aniso (x n)
  have hquad_le : ∀ n, quadMajorant witnessQuadPhi id A (x (n + 1)) (x n) ≤
      quadMajorant witnessQuadPhi id A (x n) (x n) := fun n ↦ by
    rw [hstep n, subspaceMMUpdate_quadMajorant_eq witnessQuadPhi id posDef_witnessAnisoMat (D n),
      quadMajorant_self]
    have hnn := lb_witnessAnisoMat (subspaceMMUpdate (x n) (x n) witnessAnisoMat (D n) - x n)
    have hsq : 0 ≤ (2 : ℝ) * ‖subspaceMMUpdate (x n) (x n) witnessAnisoMat (D n) - x n‖ ^ 2 := by
      positivity
    dsimp only [A, id]
    linarith
  have hanti_pre : Antitone (fun n ↦ witnessQuadPhi (x n)) :=
    IsTangentMajorant.antitone hmaj hquad_le
  have hbdd : Bornology.IsBounded (range x) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * ‖x 0‖, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hm : ‖x m‖ ≤ ‖x 0‖ := by
      have hle := hanti_pre (Nat.zero_le m)
      dsimp only [witnessQuadPhi] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hn : ‖x n‖ ≤ ‖x 0‖ := by
      have hle := hanti_pre (Nat.zero_le n)
      dsimp only [witnessQuadPhi] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    calc dist (x m) (x n) = ‖x m - x n‖ := dist_eq_norm _ _
      _ ≤ ‖x m‖ + ‖x n‖ := norm_sub_le _ _
      _ ≤ 2 * ‖x 0‖ := by linarith
  have hlip : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖id u - id v‖ ≤ (1 : ℝ) * ‖u - v‖ :=
    fun u v ↦ by simp
  obtain ⟨hanti, hsumm, xStar, hxStar, hxStar0⟩ := summable_sub_and_tendsto_of_subspaceMM_kl
    hasGradientAt_witnessQuadPhi contDiff_witnessQuadPhi hlip isSubdiffKLFun_witnessQuadPhi D
    (by norm_num : (0 : ℝ) < 2) hmaj (fun _ ↦ isSymm_witnessAnisoMat)
    (fun _ v ↦ lb_witnessAnisoMat v) (fun _ v ↦ ub_witnessAnisoMat v) hstep hrange hbdd
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x] at hval
  have hxStar_eq : xStar = 0 := hxStar0
  rw [hxStar_eq] at hxStar
  exact ⟨witnessQuadPhi, id, A, D, x, hasGradientAt_witnessQuadPhi, contDiff_witnessQuadPhi,
    hlip, isSubdiffKLFun_witnessQuadPhi, hmaj, fun _ ↦ isSymm_witnessAnisoMat,
    fun _ v ↦ lb_witnessAnisoMat v, fun _ v ↦ ub_witnessAnisoMat v, hstep, hrange,
    hx0_ne, hanti, hsumm, hxStar, rfl⟩

/-- **Sharpness witness for gradient-inclusion `-g(x_n) ∈ ran D_n`**: with
`Φ z = (1 / 2) * ‖z‖ ^ 2`, `g = id`, `A₀ = diag(2, 4)`, `x₀ = (0, 1)`, and rank-`1` basis
`D₀ = [e₁]`, every hypothesis of `summable_sub_and_tendsto_of_subspaceMM_kl` holds except
`-(g (x n)) ∈ LinearMap.range (D n).toEuclideanLin`, while `x n = x₀` for all `n` with
`g (x 0) ≠ 0` and `(x n)` fails to converge to any stationary point. -/
theorem exists_subspaceMM_not_tendsto_without_grad_in_range :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (D : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ z, HasGradientAt Φ (g z) z) ∧
      ContDiff ℝ 1 Φ ∧
      (∀ u v, ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      VariationalAnalysis.IsSubdiffKLFun (fun z ↦ (Φ z : EReal)) ∧
      (∀ n, IsTangentMajorant Φ (quadMajorant Φ g A) (x n)) ∧
      (∀ n, (A (x n)).IsSymm) ∧
      (∀ n v, 2 * ‖v‖ ^ 2 ≤ ⟪v, (A (x n)).toEuclideanLin v⟫_ℝ) ∧
      (∀ n v, ‖(A (x n)).toEuclideanLin v‖ ≤ 4 * ‖v‖) ∧
      (∀ n, x (n + 1) = subspaceMMUpdate (x n) (g (x n)) (A (x n)) (D n)) ∧
      Bornology.IsBounded (range x) ∧
      (∀ n, -(g (x n)) ∉ LinearMap.range (D n).toEuclideanLin) ∧
      g (x 0) ≠ 0 ∧
      (¬ ∃ xStar, Tendsto x atTop (𝓝 xStar) ∧ g xStar = 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  let D₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessAnisoMat
  let D : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ D₀
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
  have hDt0 : D₀ᵀ.toEuclideanLin x₀ = 0 := by
    ext j
    fin_cases j
    simp [D₀, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hstep : ∀ n, x (n + 1) = subspaceMMUpdate (x n) (id (x n)) (A (x n)) (D n) := fun _ ↦ by
    dsimp only [x, A, D]
    rw [subspaceMMUpdate_def, id_eq, hDt0, map_zero, map_zero, sub_zero]
  have hnot_range : ∀ n, -(id (x n)) ∉ LinearMap.range (D n).toEuclideanLin := fun _ ⟨u, hu⟩ ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu
    simp [D, D₀, x, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h1
  have hgx0 : id (x 0) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [x, x₀] at h1
  have hno_stat : ¬ ∃ xStar, Tendsto x atTop (𝓝 xStar) ∧ id xStar = 0 := by
    rintro ⟨xStar, hxStar, hx0⟩
    have heq : x₀ = xStar := tendsto_nhds_unique (tendsto_const_nhds (x := x₀)) hxStar
    rw [← heq] at hx0
    exact hgx0 hx0
  refine ⟨witnessQuadPhi, id, A, D, x, hasGradientAt_witnessQuadPhi, contDiff_witnessQuadPhi,
    (fun u v ↦ by simp), isSubdiffKLFun_witnessQuadPhi,
    (fun _ ↦ isTangentMajorant_witnessQuadPhi_aniso x₀), (fun _ ↦ isSymm_witnessAnisoMat),
    (fun _ v ↦ lb_witnessAnisoMat v), (fun _ v ↦ ub_witnessAnisoMat v), hstep,
    (by simp [x, range_const]), hnot_range, hgx0, hno_stat⟩

end Witnesses

end Optimization
