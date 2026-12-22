module

public import PaperLib.Probability.StochasticApproximation.DampingSchedule

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Coupled Two-Timescale Stochastic Approximation Recursions and Tracking Bounds

Deterministic and samplewise recursion identities, boundedness of fast-timescale iterates,
Lipschitz continuity of parametric fixed points, deterministic tracking error bounds, and
slow-timescale contraction error bounds for coupled two-timescale stochastic approximation:

1. **Coupled two-timescale iteration (`ProbabilityTheory.saIter`) and deterministic comparison
   (`ProbabilityTheory.saDetIter`)**: exact recursion formulas for
   `x_{n+1} = x_n + a_n (F(x_n, Y_n, λ_n) - x_n + M_{n+1}(x_n))`,
   `λ_{n+1} = Γ(λ_n + a'_n f(x_n))`, and the averaged deterministic trajectory
   `z_{n+1} = z_n + a_n (∑_i π_{x_n}(i) F(z_n, i, λ_n) - z_n)`.
2. **Fast-timescale norm bound (`ProbabilityTheory.norm_saFastIter_le`)**: under
   `‖F(x_k, Y_k, λ_k) + M_{k+1}(x_k)‖ ≤ K + α ‖x_k‖` (`0 ≤ α < 1`) and `0 ≤ a_k ≤ 1`,
   `‖x_n‖ ≤ ‖x_N‖ + K / (1 - α)` for all `n ≥ N`.
3. **Parametric fixed-point Lipschitz stability and tracking**
   (`ProbabilityTheory.norm_fixedPoint_sub_le`,
   `ProbabilityTheory.norm_saDetIter_sub_fixedPoint_le`):
   Lipschitz continuity `‖x^*(λ₁) - x^*(λ₂)‖ ≤ (L_λ / (1 - α)) |λ₁ - λ₂|` and tracking bound
   `‖z_n - x^*(λ_n)‖ ≤ exp(-(1 - α) b_{n₀}(n)) ‖x_{n₀} - x^*(λ_{n₀})‖ + C a_{n₀} + C' ε̄_{n₀}`.
4. **Slow-timescale contraction bound (`ProbabilityTheory.abs_saSlowIter_sub_root_le`)**:
   telescoping slow-timescale error bound `|λ_n - β|` from fast-timescale tracking bounds.

## Main declarations

* `ProbabilityTheory.saIter`, `ProbabilityTheory.saFastIter`, `ProbabilityTheory.saSlowIter`,
  `ProbabilityTheory.saDetIter`.
* `ProbabilityTheory.norm_saFastIter_le`, `ProbabilityTheory.ae_norm_saFastIter_le`.
* `ProbabilityTheory.norm_fixedPoint_sub_le`,
  `ProbabilityTheory.norm_saDetIter_sub_fixedPoint_le`.
* `ProbabilityTheory.abs_saSlowIter_sub_root_le`.

## References

* Shaan Ul Haque, Vivek Borkar, *Concentration bounds for SSP Q-learning for average cost MDPs*,
  arXiv:2206.03328 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Coupled Two-Timescale Iteration and Deterministic Comparison Sequence -/

section IterationDefs

variable {Ω E S : Type*}

/-- Coupled two-timescale stochastic approximation recursion producing `(x_n, λ_n)` via
`x_{n+1} = x_n + a_n • (F(x_n, Y_n, λ_n) - x_n + M_{n+1}(x_n))` and
`λ_{n+1} = Γ(λ_n + a'_n * f(x_n))`. -/
def saIter [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ) :
    ℕ → Ω → E × ℝ
  | 0, ω => (x₀ ω, lam₀ ω)
  | n + 1, ω =>
      let p := saIter F M f Γ a a' Y x₀ lam₀ n ω
      (p.1 + a n • (F p.1 (Y n ω) p.2 - p.1 + M (n + 1) ω p.1),
       Γ (p.2 + a' n * f p.1))

/-- Fast-timescale iterate `x_n` of `ProbabilityTheory.saIter`. -/
def saFastIter [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ)
    (n : ℕ) (ω : Ω) : E :=
  (saIter F M f Γ a a' Y x₀ lam₀ n ω).1

/-- Slow-timescale iterate `λ_n` of `ProbabilityTheory.saIter`. -/
def saSlowIter [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (saIter F M f Γ a a' Y x₀ lam₀ n ω).2

@[simp, grind =]
lemma saFastIter_zero [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ) (ω : Ω) :
    saFastIter F M f Γ a a' Y x₀ lam₀ 0 ω = x₀ ω :=
  rfl

@[simp, grind =]
lemma saSlowIter_zero [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ) (ω : Ω) :
    saSlowIter F M f Γ a a' Y x₀ lam₀ 0 ω = lam₀ ω :=
  rfl

@[simp, grind =]
lemma saFastIter_succ [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    saFastIter F M f Γ a a' Y x₀ lam₀ (n + 1) ω =
      saFastIter F M f Γ a a' Y x₀ lam₀ n ω +
        a n • (F (saFastIter F M f Γ a a' Y x₀ lam₀ n ω) (Y n ω)
          (saSlowIter F M f Γ a a' Y x₀ lam₀ n ω) -
          saFastIter F M f Γ a a' Y x₀ lam₀ n ω +
          M (n + 1) ω (saFastIter F M f Γ a a' Y x₀ lam₀ n ω)) :=
  rfl

@[simp, grind =]
lemma saSlowIter_succ [AddCommGroup E] [SMul ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    saSlowIter F M f Γ a a' Y x₀ lam₀ (n + 1) ω =
      Γ (saSlowIter F M f Γ a a' Y x₀ lam₀ n ω +
        a' n * f (saFastIter F M f Γ a a' Y x₀ lam₀ n ω)) :=
  rfl

/-- Convex-combination rewrite of the fast-timescale step:
`x_{n+1} = (1 - a_n) • x_n + a_n • (F(x_n, Y_n, λ_n) + M_{n+1}(x_n))`. -/
lemma saFastIter_succ_eq_one_sub [AddCommGroup E] [Module ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    saFastIter F M f Γ a a' Y x₀ lam₀ (n + 1) ω =
      (1 - a n) • saFastIter F M f Γ a a' Y x₀ lam₀ n ω +
        a n • (F (saFastIter F M f Γ a a' Y x₀ lam₀ n ω) (Y n ω)
          (saSlowIter F M f Γ a a' Y x₀ lam₀ n ω) +
          M (n + 1) ω (saFastIter F M f Γ a a' Y x₀ lam₀ n ω)) := by
  rw [saFastIter_succ]
  module

/-- Averaged deterministic comparison trajectory `z_n` anchored at `z_{n₀} = x_{n₀}` and
evolving for `n ≥ n₀` via `z_{n+1} = z_n + a_n • (∑ i, π(x_n, i) • F(z_n, i, λ_n) - z_n)`. -/
def saDetIter [AddCommGroup E] [Module ℝ E] [Fintype S]
    (F : E → S → ℝ → E) (π : E → S → ℝ) (a : ℕ → ℝ)
    (x_seq : ℕ → E) (lam_seq : ℕ → ℝ) (n₀ : ℕ) : ℕ → E
  | 0 => x_seq n₀
  | n + 1 =>
      if n < n₀ then x_seq n₀
      else
        let z := saDetIter F π a x_seq lam_seq n₀ n
        z + a n • ((∑ i : S, π (x_seq n) i • F z i (lam_seq n)) - z)

/-- For all `n ≤ n₀`, the deterministic comparison sequence `saDetIter` equals `x_{n₀}`. -/
lemma saDetIter_of_le [AddCommGroup E] [Module ℝ E] [Fintype S]
    (F : E → S → ℝ → E) (π : E → S → ℝ) (a : ℕ → ℝ)
    (x_seq : ℕ → E) (lam_seq : ℕ → ℝ) {n₀ n : ℕ} (hn : n ≤ n₀) :
    saDetIter F π a x_seq lam_seq n₀ n = x_seq n₀ := by
  cases n with
  | zero => rfl
  | succ k => simp [saDetIter, Nat.lt_of_succ_le hn]

/-- At the anchor index `n₀`, `saDetIter` equals `x_{n₀}`. -/
@[simp, grind =]
lemma saDetIter_self [AddCommGroup E] [Module ℝ E] [Fintype S]
    (F : E → S → ℝ → E) (π : E → S → ℝ) (a : ℕ → ℝ)
    (x_seq : ℕ → E) (lam_seq : ℕ → ℝ) (n₀ : ℕ) :
    saDetIter F π a x_seq lam_seq n₀ n₀ = x_seq n₀ :=
  saDetIter_of_le F π a x_seq lam_seq le_rfl

/-- One-step recurrence of `saDetIter` for `n ≥ n₀`:
`z_{n+1} = z_n + a_n • (∑ i, π(x_n, i) • F(z_n, i, λ_n) - z_n)`. -/
lemma saDetIter_succ_of_le [AddCommGroup E] [Module ℝ E] [Fintype S]
    (F : E → S → ℝ → E) (π : E → S → ℝ) (a : ℕ → ℝ)
    (x_seq : ℕ → E) (lam_seq : ℕ → ℝ) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    saDetIter F π a x_seq lam_seq n₀ (n + 1) =
      saDetIter F π a x_seq lam_seq n₀ n +
        a n • ((∑ i : S, π (x_seq n) i •
          F (saDetIter F π a x_seq lam_seq n₀ n) i (lam_seq n)) -
          saDetIter F π a x_seq lam_seq n₀ n) := by
  simp [saDetIter, not_lt.mpr hn]

/-- Convex-combination rewrite of `saDetIter` for `n ≥ n₀`:
`z_{n+1} = (1 - a_n) • z_n + a_n • ∑ i, π(x_n, i) • F(z_n, i, λ_n)`. -/
lemma saDetIter_succ_eq_one_sub [AddCommGroup E] [Module ℝ E] [Fintype S]
    (F : E → S → ℝ → E) (π : E → S → ℝ) (a : ℕ → ℝ)
    (x_seq : ℕ → E) (lam_seq : ℕ → ℝ) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    saDetIter F π a x_seq lam_seq n₀ (n + 1) =
      (1 - a n) • saDetIter F π a x_seq lam_seq n₀ n +
        a n • (∑ i : S, π (x_seq n) i •
          F (saDetIter F π a x_seq lam_seq n₀ n) i (lam_seq n)) := by
  rw [saDetIter_succ_of_le F π a x_seq lam_seq hn]
  module

end IterationDefs

/-! ### 2. Fast-Timescale Iterate Norm Bound -/

section IterateNormBound

/-- Samplewise iterate norm bound: if `0 ≤ a_k ≤ 1` for `N ≤ k < n`, `0 ≤ α < 1`, `0 ≤ K`,
and `‖F(x_k, Y_k, λ_k) + M_{k+1}(x_k)‖ ≤ K + α ‖x_k‖` for `N ≤ k < n`, then
`‖x_n‖ ≤ (∏ k ∈ Finset.Ico N n, (1 - (1 - α) * a_k)) * ‖x_N‖ + K / (1 - α)` and
`‖x_n‖ ≤ ‖x_N‖ + K / (1 - α)`. -/
theorem norm_saFastIter_le {E S : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → S) (x₀ : E) (lam₀ : ℝ)
    {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 0 ≤ K) {N n : ℕ} (hNn : N ≤ n)
    (ha0 : ∀ k ∈ Finset.Ico N n, 0 ≤ a k) (ha1 : ∀ k ∈ Finset.Ico N n, a k ≤ 1)
    (hF : ∀ k ∈ Finset.Ico N n,
      let xk := saFastIter F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m) (fun _ ↦ x₀)
        (fun _ ↦ lam₀) k ()
      let lamk := saSlowIter F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m) (fun _ ↦ x₀)
        (fun _ ↦ lam₀) k ()
      ‖F xk (Y k) lamk + M (k + 1) xk‖ ≤ K + α * ‖xk‖) :
    saFastIter F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m) (fun _ ↦ x₀)
        (fun _ ↦ lam₀) n () |> fun xn ↦
      ‖xn‖ ≤ ‖x₀ |> fun _ ↦ saFastIter F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m)
        (fun _ ↦ x₀) (fun _ ↦ lam₀) N ()‖ + K / (1 - α) := by
  let x : ℕ → E := fun k ↦
    saFastIter F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m) (fun _ ↦ x₀) (fun _ ↦ lam₀) k ()
  let lam : ℕ → ℝ := fun k ↦
    saSlowIter F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m) (fun _ ↦ x₀) (fun _ ↦ lam₀) k ()
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdamp : ∀ m, N ≤ m → m ≤ n →
      ‖x m‖ ≤ (∏ k ∈ Finset.Ico N m, (1 - (1 - α) * a k)) * ‖x N‖ + K / (1 - α) := by
    intro m hNm hmn
    induction m, hNm using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.prod_empty, one_mul, le_add_iff_nonneg_right]
      exact div_nonneg hK h1α.le
    | succ k hk ih =>
      have hk_mem : k ∈ Finset.Ico N n := Finset.mem_Ico.mpr ⟨hk, hmn⟩
      have ihk := ih (Nat.le_of_succ_le hmn)
      have hak0 : 0 ≤ a k := ha0 k hk_mem
      have hak1 : a k ≤ 1 := ha1 k hk_mem
      have h1ak : 0 ≤ 1 - a k := sub_nonneg.mpr hak1
      have h1αak : 0 ≤ 1 - (1 - α) * a k := by nlinarith
      have hstep_norm : ‖x (k + 1)‖ ≤ (1 - (1 - α) * a k) * ‖x k‖ + a k * K := by
        have hx_eq : x (k + 1) =
            (1 - a k) • x k + a k • (F (x k) (Y k) (lam k) + M (k + 1) (x k)) :=
          saFastIter_succ_eq_one_sub F (fun m _ ↦ M m) f Γ a a' (fun m _ ↦ Y m) (fun _ ↦ x₀)
            (fun _ ↦ lam₀) k ()
        rw [hx_eq]
        calc ‖(1 - a k) • x k + a k • (F (x k) (Y k) (lam k) + M (k + 1) (x k))‖
            ≤ ‖(1 - a k) • x k‖ + ‖a k • (F (x k) (Y k) (lam k) + M (k + 1) (x k))‖ :=
              norm_add_le _ _
          _ = |1 - a k| * ‖x k‖ + |a k| * ‖F (x k) (Y k) (lam k) + M (k + 1) (x k)‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = (1 - a k) * ‖x k‖ + a k * ‖F (x k) (Y k) (lam k) + M (k + 1) (x k)‖ := by
              rw [abs_of_nonneg h1ak, abs_of_nonneg hak0]
          _ ≤ (1 - a k) * ‖x k‖ + a k * (K + α * ‖x k‖) := by
              gcongr
              exact hF k hk_mem
          _ = (1 - (1 - α) * a k) * ‖x k‖ + a k * K := by ring
      rw [Finset.prod_Ico_succ_top hk]
      calc ‖x (k + 1)‖
          ≤ (1 - (1 - α) * a k) * ‖x k‖ + a k * K := hstep_norm
        _ ≤ (1 - (1 - α) * a k) *
              ((∏ j ∈ Finset.Ico N k, (1 - (1 - α) * a j)) * ‖x N‖ + K / (1 - α)) +
              a k * K := by gcongr
        _ = (∏ j ∈ Finset.Ico N k, (1 - (1 - α) * a j)) * (1 - (1 - α) * a k) * ‖x N‖ +
              ((1 - (1 - α) * a k) * (K / (1 - α)) + a k * K) := by ring
        _ = (∏ j ∈ Finset.Ico N k, (1 - (1 - α) * a j)) * (1 - (1 - α) * a k) * ‖x N‖ +
              K / (1 - α) := by
            congr 1
            field_simp [h1α.ne']
            ring
  refine (hdamp n hNn le_rfl).trans ?_
  have hprod_le : (∏ k ∈ Finset.Ico N n, (1 - (1 - α) * a k)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · have := ha0 k hk; have := ha1 k hk; nlinarith
    · have := ha0 k hk; nlinarith
  have hmul : (∏ k ∈ Finset.Ico N n, (1 - (1 - α) * a k)) * ‖x N‖ ≤ ‖x N‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod_le (norm_nonneg (x N))
  linarith

/-- Almost-sure iterate norm bound across all `n ≥ N`: if `0 ≤ a_k ≤ 1` for all `k ≥ N`,
`0 ≤ α < 1`, `0 ≤ K`, and `∀ k ≥ N, ∀ᵐ ω ∂μ, ‖F(x_k, Y_k, λ_k) + M_{k+1}(x_k)‖ ≤ K + α ‖x_k‖`,
then `∀ᵐ ω ∂μ, ∀ n ≥ N, ‖x_n ω‖ ≤ ‖x_N ω‖ + K / (1 - α)`. -/
theorem ae_norm_saFastIter_le {Ω E S : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → S → ℝ → E) (M : ℕ → Ω → E → E) (f : E → ℝ) (Γ : ℝ → ℝ)
    (a a' : ℕ → ℝ) (Y : ℕ → Ω → S) (x₀ : Ω → E) (lam₀ : Ω → ℝ)
    {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 0 ≤ K) (N : ℕ)
    (ha0 : ∀ k ≥ N, 0 ≤ a k) (ha1 : ∀ k ≥ N, a k ≤ 1)
    (hF : ∀ k ≥ N, ∀ᵐ ω ∂μ,
      let xk := saFastIter F M f Γ a a' Y x₀ lam₀ k ω
      let lamk := saSlowIter F M f Γ a a' Y x₀ lam₀ k ω
      ‖F xk (Y k ω) lamk + M (k + 1) ω xk‖ ≤ K + α * ‖xk‖) :
    ∀ᵐ ω ∂μ, ∀ n ≥ N,
      ‖saFastIter F M f Γ a a' Y x₀ lam₀ n ω‖ ≤
        ‖saFastIter F M f Γ a a' Y x₀ lam₀ N ω‖ + K / (1 - α) := by
  have hF_all : ∀ᵐ ω ∂μ, ∀ k ≥ N,
      let xk := saFastIter F M f Γ a a' Y x₀ lam₀ k ω
      let lamk := saSlowIter F M f Γ a a' Y x₀ lam₀ k ω
      ‖F xk (Y k ω) lamk + M (k + 1) ω xk‖ ≤ K + α * ‖xk‖ := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ≥ N
    · exact (hF k hk).mono fun ω hω _ ↦ hω
    · exact ae_of_all μ fun _ hk' ↦ absurd hk' hk
  filter_upwards [hF_all] with ω hω n hn
  have heq : ∀ k,
      saFastIter F (fun m _ ↦ M m ω) f Γ a a' (fun m _ ↦ Y m ω) (fun _ ↦ x₀ ω)
        (fun _ ↦ lam₀ ω) k () = saFastIter F M f Γ a a' Y x₀ lam₀ k ω ∧
      saSlowIter F (fun m _ ↦ M m ω) f Γ a a' (fun m _ ↦ Y m ω) (fun _ ↦ x₀ ω)
        (fun _ ↦ lam₀ ω) k () = saSlowIter F M f Γ a a' Y x₀ lam₀ k ω := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      simp only [saFastIter_succ, saSlowIter_succ, ih.1, ih.2, and_self]
  have hdet := norm_saFastIter_le F (fun m ↦ M m ω) f Γ a a' (fun m ↦ Y m ω) (x₀ ω) (lam₀ ω)
    hα0 hα1 hK hn (fun k hk ↦ ha0 k (Finset.mem_Ico.mp hk).1)
    (fun k hk ↦ ha1 k (Finset.mem_Ico.mp hk).1) fun k hk ↦ by
      dsimp only
      rw [(heq k).1, (heq k).2]
      exact hω k (Finset.mem_Ico.mp hk).1
  dsimp only at hdet
  rwa [(heq n).1, (heq N).1] at hdet

end IterateNormBound

/-! ### 3. Parametric Fixed-Point Lipschitz Stability and Deterministic Tracking -/

section DeterministicTracking

/-- Lipschitz stability of the common fixed point `λ ↦ x^*(λ)` of a parametric family of
averaged contractive operators `x ↦ ∑ i, π(w, i) • F(x, i, λ)`. -/
theorem norm_fixedPoint_sub_le {E S : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype S] (F : E → S → ℝ → E) (π : E → S → ℝ) (x_star : ℝ → E)
    {α L_lam : ℝ} (hα : α < 1)
    (hπ_nn : ∀ w i, 0 ≤ π w i) (hπ_sum : ∀ w, ∑ i : S, π w i = 1)
    (hF_contr : ∀ x z w lam,
      ‖∑ i : S, π w i • (F x i lam - F z i lam)‖ ≤ α * ‖x - z‖)
    (hF_fp : ∀ w lam, ∑ i : S, π w i • F (x_star lam) i lam = x_star lam)
    (hF_lam : ∀ x i lam₁ lam₂, ‖F x i lam₁ - F x i lam₂‖ ≤ L_lam * |lam₁ - lam₂|)
    (lam₁ lam₂ : ℝ) :
    ‖x_star lam₁ - x_star lam₂‖ ≤ (L_lam / (1 - α)) * |lam₁ - lam₂| := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hsplit : x_star lam₁ - x_star lam₂ =
      (∑ i : S, π 0 i • (F (x_star lam₁) i lam₂ - F (x_star lam₂) i lam₂)) +
      (∑ i : S, π 0 i • (F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂)) := by
    nth_rw 1 [← hF_fp 0 lam₁, ← hF_fp 0 lam₂]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    module
  have hterm1 : ‖∑ i : S, π 0 i • (F (x_star lam₁) i lam₂ - F (x_star lam₂) i lam₂)‖ ≤
      α * ‖x_star lam₁ - x_star lam₂‖ :=
    hF_contr (x_star lam₁) (x_star lam₂) 0 lam₂
  have hterm2 : ‖∑ i : S, π 0 i • (F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂)‖ ≤
      L_lam * |lam₁ - lam₂| := by
    calc ‖∑ i : S, π 0 i • (F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂)‖
        ≤ ∑ i : S, ‖π 0 i • (F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂)‖ :=
          norm_sum_le _ _
      _ = ∑ i : S, π 0 i * ‖F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ_nn 0 i)]
      _ ≤ ∑ i : S, π 0 i * (L_lam * |lam₁ - lam₂|) := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hF_lam (x_star lam₁) i lam₁ lam₂) (hπ_nn 0 i)
      _ = (∑ i : S, π 0 i) * (L_lam * |lam₁ - lam₂|) := (Finset.sum_mul _ _ _).symm
      _ = L_lam * |lam₁ - lam₂| := by rw [hπ_sum 0, one_mul]
  have hnorm_le : ‖x_star lam₁ - x_star lam₂‖ ≤
      α * ‖x_star lam₁ - x_star lam₂‖ + L_lam * |lam₁ - lam₂| := by
    calc ‖x_star lam₁ - x_star lam₂‖
        = ‖(∑ i : S, π 0 i • (F (x_star lam₁) i lam₂ - F (x_star lam₂) i lam₂)) +
            (∑ i : S, π 0 i • (F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂))‖ := by
          rw [hsplit]
      _ ≤ ‖∑ i : S, π 0 i • (F (x_star lam₁) i lam₂ - F (x_star lam₂) i lam₂)‖ +
            ‖∑ i : S, π 0 i • (F (x_star lam₁) i lam₁ - F (x_star lam₁) i lam₂)‖ :=
          norm_add_le _ _
      _ ≤ α * ‖x_star lam₁ - x_star lam₂‖ + L_lam * |lam₁ - lam₂| := add_le_add hterm1 hterm2
  have hmul_le : (1 - α) * ‖x_star lam₁ - x_star lam₂‖ ≤ L_lam * |lam₁ - lam₂| := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' h1α]
  exact hmul_le

/-- Deterministic tracking error bound for `z_n = saDetIter F π a x_seq lam_seq n₀ n` relative to
`x^*(λ_n)`:
`‖z_n - x^*(λ_n)‖ ≤ exp(-(1 - α) * (stepClock a n - stepClock a n₀)) * ‖x_{n₀} - x^*(λ_{n₀})‖ +
  ((L_lam / (1 - α)) * K_f * eps_bar) / (1 - α)`. -/
theorem norm_saDetIter_sub_fixedPoint_le {E S : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype S]
    (F : E → S → ℝ → E) (π : E → S → ℝ) (x_star : ℝ → E)
    (a a' : ℕ → ℝ) (x_seq : ℕ → E) (lam_seq : ℕ → ℝ)
    {α L_lam K_f eps_bar : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL_lam : 0 ≤ L_lam) (hK_f : 0 ≤ K_f) (heps : 0 ≤ eps_bar)
    (hπ_nn : ∀ w i, 0 ≤ π w i) (hπ_sum : ∀ w, ∑ i : S, π w i = 1)
    (hF_contr : ∀ x z w lam,
      ‖∑ i : S, π w i • (F x i lam - F z i lam)‖ ≤ α * ‖x - z‖)
    (hF_fp : ∀ w lam, ∑ i : S, π w i • F (x_star lam) i lam = x_star lam)
    (hF_lam : ∀ x i lam₁ lam₂, ‖F x i lam₁ - F x i lam₂‖ ≤ L_lam * |lam₁ - lam₂|)
    {n₀ n : ℕ} (hn : n₀ ≤ n)
    (ha0 : ∀ k ∈ Finset.Ico n₀ n, 0 ≤ a k) (ha1 : ∀ k ∈ Finset.Ico n₀ n, a k ≤ 1)
    (ha'0 : ∀ k ∈ Finset.Ico n₀ n, 0 ≤ a' k)
    (ha'_eps : ∀ k ∈ Finset.Ico n₀ n, a' k ≤ eps_bar * a k)
    (hlam_step : ∀ k ∈ Finset.Ico n₀ n, |lam_seq (k + 1) - lam_seq k| ≤ a' k * K_f) :
    ‖saDetIter F π a x_seq lam_seq n₀ n - x_star (lam_seq n)‖ ≤
      Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) *
        ‖x_seq n₀ - x_star (lam_seq n₀)‖ +
        ((L_lam / (1 - α)) * K_f * eps_bar) / (1 - α) := by
  let z : ℕ → E := saDetIter F π a x_seq lam_seq n₀
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set L_x : ℝ := L_lam / (1 - α)
  have hL_x : 0 ≤ L_x := div_nonneg hL_lam h1α.le
  set K' : ℝ := L_x * K_f
  have hK' : 0 ≤ K' := mul_nonneg hL_x hK_f
  have hstep : ∀ k ∈ Finset.Ico n₀ n,
      ‖z (k + 1) - x_star (lam_seq (k + 1))‖ ≤
        (1 - (1 - α) * a k) * ‖z k - x_star (lam_seq k)‖ + (K' * eps_bar) * a k := by
    intro k hk
    have hnk : n₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hak0 : 0 ≤ a k := ha0 k hk
    have hak1 : a k ≤ 1 := ha1 k hk
    have h1ak : 0 ≤ 1 - a k := sub_nonneg.mpr hak1
    have hdiff_eq : z (k + 1) - x_star (lam_seq (k + 1)) =
        (1 - a k) • (z k - x_star (lam_seq k)) +
        a k • (∑ i : S, π (x_seq k) i •
          (F (z k) i (lam_seq k) - F (x_star (lam_seq k)) i (lam_seq k))) +
        (x_star (lam_seq k) - x_star (lam_seq (k + 1))) := by
      dsimp only [z]
      rw [saDetIter_succ_eq_one_sub F π a x_seq lam_seq hnk]
      have hfp : ∑ i : S, π (x_seq k) i •
          (F (z k) i (lam_seq k) - F (x_star (lam_seq k)) i (lam_seq k)) =
          (∑ i : S, π (x_seq k) i • F (z k) i (lam_seq k)) - x_star (lam_seq k) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, hF_fp (x_seq k) (lam_seq k)]
      dsimp only [z] at hfp
      rw [hfp]
      module
    have hfp_lip : ‖x_star (lam_seq k) - x_star (lam_seq (k + 1))‖ ≤ K' * eps_bar * a k := by
      calc ‖x_star (lam_seq k) - x_star (lam_seq (k + 1))‖
          ≤ L_x * |lam_seq k - lam_seq (k + 1)| :=
            norm_fixedPoint_sub_le F π x_star hα1 hπ_nn hπ_sum hF_contr hF_fp hF_lam
              (lam_seq k) (lam_seq (k + 1))
        _ = L_x * |lam_seq (k + 1) - lam_seq k| := by rw [abs_sub_comm]
        _ ≤ L_x * (a' k * K_f) := mul_le_mul_of_nonneg_left (hlam_step k hk) hL_x
        _ = K' * a' k := by dsimp only [K']; ring
        _ ≤ K' * (eps_bar * a k) := mul_le_mul_of_nonneg_left (ha'_eps k hk) hK'
        _ = K' * eps_bar * a k := by ring
    rw [hdiff_eq]
    calc ‖(1 - a k) • (z k - x_star (lam_seq k)) +
            a k • (∑ i : S, π (x_seq k) i •
              (F (z k) i (lam_seq k) - F (x_star (lam_seq k)) i (lam_seq k))) +
            (x_star (lam_seq k) - x_star (lam_seq (k + 1)))‖
        ≤ ‖(1 - a k) • (z k - x_star (lam_seq k)) +
            a k • (∑ i : S, π (x_seq k) i •
              (F (z k) i (lam_seq k) - F (x_star (lam_seq k)) i (lam_seq k)))‖ +
            ‖x_star (lam_seq k) - x_star (lam_seq (k + 1))‖ :=
          norm_add_le _ _
      _ ≤ ‖(1 - a k) • (z k - x_star (lam_seq k))‖ +
            ‖a k • (∑ i : S, π (x_seq k) i •
              (F (z k) i (lam_seq k) - F (x_star (lam_seq k)) i (lam_seq k)))‖ +
            ‖x_star (lam_seq k) - x_star (lam_seq (k + 1))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = (1 - a k) * ‖z k - x_star (lam_seq k)‖ +
            a k * ‖∑ i : S, π (x_seq k) i •
              (F (z k) i (lam_seq k) - F (x_star (lam_seq k)) i (lam_seq k))‖ +
            ‖x_star (lam_seq k) - x_star (lam_seq (k + 1))‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ak, abs_of_nonneg hak0]
      _ ≤ (1 - a k) * ‖z k - x_star (lam_seq k)‖ +
            a k * (α * ‖z k - x_star (lam_seq k)‖) + K' * eps_bar * a k := by
          gcongr
          exact hF_contr (z k) (x_star (lam_seq k)) (x_seq k) (lam_seq k)
      _ = (1 - (1 - α) * a k) * ‖z k - x_star (lam_seq k)‖ + (K' * eps_bar) * a k := by ring
  let α_seq : ℕ → ℝ := fun k ↦ (1 - α) * a k
  have hiter : ∀ m, n₀ ≤ m → m ≤ n →
      ‖z m - x_star (lam_seq m)‖ ≤
        (∏ k ∈ Finset.Ico n₀ m, (1 - α_seq k)) * ‖x_seq n₀ - x_star (lam_seq n₀)‖ +
          (K' * eps_bar) *
            ∑ k ∈ Finset.Ico n₀ m, (∏ j ∈ Finset.Ico (k + 1) m, (1 - α_seq j)) * a k := by
    intro m hnm hmn
    induction m, hnm using Nat.le_induction with
    | base =>
      simp [z]
    | succ m hm ih =>
      have hm_mem : m ∈ Finset.Ico n₀ n := Finset.mem_Ico.mpr ⟨hm, hmn⟩
      have ihm := ih (Nat.le_of_succ_le hmn)
      have h1αam : 0 ≤ 1 - α_seq m := by
        dsimp only [α_seq]
        have := ha0 m hm_mem; have := ha1 m hm_mem; nlinarith
      have hprod_m : (∏ k ∈ Finset.Ico n₀ (m + 1), (1 - α_seq k)) =
          (1 - α_seq m) * ∏ k ∈ Finset.Ico n₀ m, (1 - α_seq k) := by
        rw [Finset.prod_Ico_succ_top hm, mul_comm]
      have hsum_m :
          ∑ k ∈ Finset.Ico n₀ (m + 1), (∏ j ∈ Finset.Ico (k + 1) (m + 1), (1 - α_seq j)) * a k =
          (1 - α_seq m) *
            (∑ k ∈ Finset.Ico n₀ m, (∏ j ∈ Finset.Ico (k + 1) m, (1 - α_seq j)) * a k) +
            a m := by
        rw [Finset.sum_Ico_succ_top hm, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2
        rw [Finset.prod_Ico_succ_top hk_le]
        ring
      calc ‖z (m + 1) - x_star (lam_seq (m + 1))‖
          ≤ (1 - α_seq m) * ‖z m - x_star (lam_seq m)‖ + (K' * eps_bar) * a m :=
            hstep m hm_mem
        _ ≤ (1 - α_seq m) * ((∏ k ∈ Finset.Ico n₀ m, (1 - α_seq k)) *
              ‖x_seq n₀ - x_star (lam_seq n₀)‖ +
              (K' * eps_bar) *
                ∑ k ∈ Finset.Ico n₀ m, (∏ j ∈ Finset.Ico (k + 1) m, (1 - α_seq j)) * a k) +
              (K' * eps_bar) * a m := by gcongr
        _ = (∏ k ∈ Finset.Ico n₀ (m + 1), (1 - α_seq k)) * ‖x_seq n₀ - x_star (lam_seq n₀)‖ +
              (K' * eps_bar) * ∑ k ∈ Finset.Ico n₀ (m + 1),
                (∏ j ∈ Finset.Ico (k + 1) (m + 1), (1 - α_seq j)) * a k := by
            rw [hprod_m, hsum_m]
            ring
  have hfinal := hiter n hn le_rfl
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp only [Finset.Ico_self, Finset.prod_empty, one_mul, Finset.sum_empty, mul_zero, add_zero,
      sub_self, Real.exp_zero, le_add_iff_nonneg_right, z, saDetIter_self] at hfinal ⊢
    positivity
  · have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le n₀) hlt
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
    have hα_le1 : ∀ k ∈ Finset.Ico n₀ n, α_seq k ≤ 1 := fun k hk ↦ by
      dsimp only [α_seq]
      have := ha0 k hk; have := ha1 k hk; nlinarith
    have hdamp_exp : (∏ k ∈ Finset.Ico n₀ n, (1 - α_seq k)) ≤
        Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) := by
      have h1 := saDamping_le_exp_neg_sum (a := α_seq) (n := n - 1) (m := n₀)
        (by simpa only [hn_eq] using hα_le1)
      rw [saDamping_def, hn_eq] at h1
      refine h1.trans_eq (congrArg Real.exp ?_)
      rw [stepClock_sub_of_le hn, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hsum_le :
        ∑ k ∈ Finset.Ico n₀ n, (∏ j ∈ Finset.Ico (k + 1) n, (1 - α_seq j)) * a k ≤
          1 / (1 - α) := by
      have h1 := sum_saDamping_mul_one_sub_le (a := a) (α := α) (n₀ := n₀) (m := n - 1) hα1
        (by simpa only [hn_eq] using hα_le1)
      have hIco : Finset.Ico n₀ n = Finset.Icc n₀ (n - 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [hIco]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le h1
      rw [saDamping_def, hn_eq]
    calc ‖z n - x_star (lam_seq n)‖
        ≤ (∏ k ∈ Finset.Ico n₀ n, (1 - α_seq k)) * ‖x_seq n₀ - x_star (lam_seq n₀)‖ +
            (K' * eps_bar) *
              ∑ k ∈ Finset.Ico n₀ n, (∏ j ∈ Finset.Ico (k + 1) n, (1 - α_seq j)) * a k := hfinal
      _ ≤ Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) *
            ‖x_seq n₀ - x_star (lam_seq n₀)‖ + (K' * eps_bar) * (1 / (1 - α)) := by
          gcongr
      _ = Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) *
            ‖x_seq n₀ - x_star (lam_seq n₀)‖ +
            ((L_lam / (1 - α)) * K_f * eps_bar) / (1 - α) := by
          dsimp only [K', L_x]
          ring

/-- Step-clock index-shift bound: when `a` is nonnegative and nonincreasing on `[n₀, n]`,
`0 ≤ 1 - α`, and `‖u‖ ≤ M_diff`,
`exp(-(1 - α) * (stepClock a n - stepClock a n₀)) * ‖u‖ ≤
  exp(-(1 - α) * (stepClock a (n + 1) - stepClock a n₀)) * ‖u‖ + ((1 - α) * M_diff) * a n₀`. -/
lemma exp_neg_stepClock_sub_mul_le_succ {a : ℕ → ℝ} {α M_diff : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] (u : E) (h1α : 0 ≤ 1 - α) (hu : ‖u‖ ≤ M_diff)
    {n₀ n : ℕ} (ha_nn : 0 ≤ stepClock a n - stepClock a n₀)
    (han0 : 0 ≤ a n) (han : a n ≤ a n₀) :
    Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) * ‖u‖ ≤
      Real.exp (-(1 - α) * (stepClock a (n + 1) - stepClock a n₀)) * ‖u‖ +
        ((1 - α) * M_diff) * a n₀ := by
  have han₀ : 0 ≤ a n₀ := han0.trans han
  have hB_le : Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg h1α ha_nn)
  have hexp_le1 : Real.exp (-(1 - α) * a n) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg h1α han0)
  have hexp_sub : 1 - Real.exp (-(1 - α) * a n) ≤ (1 - α) * a n₀ := by
    have h1 := Real.add_one_le_exp (-(1 - α) * a n)
    have h2 : (1 - α) * a n ≤ (1 - α) * a n₀ := mul_le_mul_of_nonneg_left han h1α
    linarith
  have hsplit : Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) -
      Real.exp (-(1 - α) * (stepClock a (n + 1) - stepClock a n₀)) =
      Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) *
        (1 - Real.exp (-(1 - α) * a n)) := by
    have harg : -(1 - α) * (stepClock a (n + 1) - stepClock a n₀) =
        -(1 - α) * (stepClock a n - stepClock a n₀) + -(1 - α) * a n := by
      rw [stepClock_succ]
      ring
    rw [harg, Real.exp_add]
    ring
  have hdiff_le : Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) -
      Real.exp (-(1 - α) * (stepClock a (n + 1) - stepClock a n₀)) ≤ (1 - α) * a n₀ := by
    rw [hsplit]
    calc Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) *
            (1 - Real.exp (-(1 - α) * a n))
        ≤ 1 * ((1 - α) * a n₀) :=
          mul_le_mul hB_le hexp_sub (sub_nonneg.mpr hexp_le1) zero_le_one
      _ = (1 - α) * a n₀ := one_mul _
  have hmul_u : (Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) -
      Real.exp (-(1 - α) * (stepClock a (n + 1) - stepClock a n₀))) * ‖u‖ ≤
      ((1 - α) * M_diff) * a n₀ := by
    calc (Real.exp (-(1 - α) * (stepClock a n - stepClock a n₀)) -
            Real.exp (-(1 - α) * (stepClock a (n + 1) - stepClock a n₀))) * ‖u‖
        ≤ ((1 - α) * a n₀) * M_diff :=
          mul_le_mul hdiff_le hu (norm_nonneg u) (mul_nonneg h1α han₀)
      _ = ((1 - α) * M_diff) * a n₀ := by ring
  linarith

end DeterministicTracking

/-! ### 4. Slow-Timescale Error Recursion and Concentration Reduction -/

section SlowTimescaleRecursion

/-- Deterministic slow-timescale error bound: if `Γ` is 1-Lipschitz with `Γ β = β`,
`f` is `L₄`-Lipschitz, `f(x^*(β)) = 0` with lower slope `L₅ > 0`
(`-L₆(λ - β) ≤ f(x^*(λ)) ≤ -L₅(λ - β)` for `λ ≥ β` and reversed for `λ ≤ β`), and for all
`m ∈ Finset.Ico n_hat n`,
`‖x_m - x^*(λ_m)‖ ≤ exp(-(1 - α) * (stepClock a (m + 1) - stepClock a n_hat)) * M_init + Δ`, then
`|λ_n - β| ≤ exp(-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) * |λ_{n_hat} - β| +
  c_eps * eps_bar * M_init + (L₄ / L₅) * Δ` for a constant `c_eps` depending only on
`α, L₄, L₅, L₆, M_lam`. -/
theorem abs_saSlowIter_sub_root_le {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (Γ : ℝ → ℝ) (x_star : ℝ → E)
    (a a' : ℕ → ℝ) (x_seq : ℕ → E) (lam_seq : ℕ → ℝ) (β : ℝ)
    {α L₄ L₅ L₆ eps_bar M_init Δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₄ : 0 ≤ L₄) (hL₅ : 0 < L₅) (hL₅₆ : L₅ ≤ L₆)
    (heps : 0 ≤ eps_bar) (hM_init : 0 ≤ M_init) (hΔ : 0 ≤ Δ)
    (hΓ_fp : Γ β = β) (hΓ_lip : ∀ u v, |Γ u - Γ v| ≤ |u - v|)
    (hf_lip : ∀ x y, |f x - f y| ≤ L₄ * ‖x - y‖)
    (hf_root : f (x_star β) = 0)
    (hf_slope_ge : ∀ lam, β ≤ lam →
      -L₆ * (lam - β) ≤ f (x_star lam) ∧ f (x_star lam) ≤ -L₅ * (lam - β))
    (hf_slope_le : ∀ lam, lam ≤ β →
      -L₅ * (lam - β) ≤ f (x_star lam) ∧ f (x_star lam) ≤ -L₆ * (lam - β))
    {n_hat n : ℕ} (hn : n_hat ≤ n)
    (hlam_rec : ∀ m ∈ Finset.Ico n_hat n,
      lam_seq (m + 1) = Γ (lam_seq m + a' m * f (x_seq m)))
    (ha0 : ∀ m ∈ Finset.Icc n_hat n, 0 ≤ a m)
    (ha1 : ∀ m ∈ Finset.Icc n_hat n, a m ≤ 1)
    (ha'0 : ∀ m ∈ Finset.Icc n_hat n, 0 ≤ a' m)
    (ha'1 : ∀ m ∈ Finset.Icc n_hat n, a' m * L₆ ≤ 1)
    (ha'_eps : ∀ m ∈ Finset.Icc n_hat n, a' m ≤ eps_bar * a m)
    (hfast : ∀ m ∈ Finset.Ico n_hat n,
      ‖x_seq m - x_star (lam_seq m)‖ ≤
        Real.exp (-(1 - α) * (stepClock a (m + 1) - stepClock a n_hat)) * M_init + Δ) :
    |lam_seq n - β| ≤
      Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) * |lam_seq n_hat - β| +
        (L₄ / ((1 - Real.exp (-1)) * (1 - α)) * M_init + |lam_seq n_hat - β| * L₅) * eps_bar +
        (L₄ / L₅) * Δ := by
  set M_lam : ℝ := |lam_seq n_hat - β|
  have hlam_bd : |lam_seq n_hat - β| ≤ M_lam := le_rfl
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hslope_rep : ∀ lam : ℝ, ∃ s ∈ Set.Icc L₅ L₆, f (x_star lam) = -s * (lam - β) := by
    intro lam
    rcases lt_trichotomy lam β with hlt | rfl | hgt
    · have hsub_pos : 0 < β - lam := sub_pos.mpr hlt
      obtain ⟨hlo, hhi⟩ := hf_slope_le lam hlt.le
      refine ⟨f (x_star lam) / (β - lam), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hsub_pos]
        linarith
      · rw [div_le_iff₀ hsub_pos]
        linarith
      · field_simp [hsub_pos.ne']
        ring
    · refine ⟨L₅, ⟨le_rfl, hL₅₆⟩, ?_⟩
      simp [hf_root]
    · have hsub_pos : 0 < lam - β := sub_pos.mpr hgt
      obtain ⟨hlo, hhi⟩ := hf_slope_ge lam hgt.le
      refine ⟨-f (x_star lam) / (lam - β), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hsub_pos]
        linarith
      · rw [div_le_iff₀ hsub_pos]
        linarith
      · field_simp [hsub_pos.ne']
  have hstep : ∀ m ∈ Finset.Ico n_hat n,
      |lam_seq (m + 1) - β| ≤
        (1 - L₅ * a' m) * |lam_seq m - β| +
          L₄ * a' m * ‖x_seq m - x_star (lam_seq m)‖ := by
    intro m hm
    have hm_icc : m ∈ Finset.Icc n_hat n :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
    have ha'm0 : 0 ≤ a' m := ha'0 m hm_icc
    have ha'm6 : a' m * L₆ ≤ 1 := ha'1 m hm_icc
    obtain ⟨s, ⟨hs5, hs6⟩, hs_eq⟩ := hslope_rep (lam_seq m)
    have h1as_nn : 0 ≤ 1 - a' m * s := by
      have : a' m * s ≤ a' m * L₆ := mul_le_mul_of_nonneg_left hs6 ha'm0
      linarith
    have h1as_le : 1 - a' m * s ≤ 1 - L₅ * a' m := by
      have : L₅ * a' m ≤ a' m * s := by
        rw [mul_comm L₅]
        exact mul_le_mul_of_nonneg_left hs5 ha'm0
      linarith
    have hid : lam_seq m + a' m * f (x_seq m) - β =
        (1 - a' m * s) * (lam_seq m - β) +
          a' m * (f (x_seq m) - f (x_star (lam_seq m))) := by
      rw [hs_eq]
      ring
    calc |lam_seq (m + 1) - β|
        = |Γ (lam_seq m + a' m * f (x_seq m)) - Γ β| := by
          rw [hlam_rec m hm, hΓ_fp]
      _ ≤ |lam_seq m + a' m * f (x_seq m) - β| := hΓ_lip _ _
      _ = |(1 - a' m * s) * (lam_seq m - β) +
            a' m * (f (x_seq m) - f (x_star (lam_seq m)))| := by rw [hid]
      _ ≤ |(1 - a' m * s) * (lam_seq m - β)| +
            |a' m * (f (x_seq m) - f (x_star (lam_seq m)))| := abs_add_le _ _
      _ = (1 - a' m * s) * |lam_seq m - β| +
            a' m * |f (x_seq m) - f (x_star (lam_seq m))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1as_nn, abs_of_nonneg ha'm0]
      _ ≤ (1 - L₅ * a' m) * |lam_seq m - β| +
            a' m * (L₄ * ‖x_seq m - x_star (lam_seq m)‖) := by
          gcongr
          exact hf_lip (x_seq m) (x_star (lam_seq m))
      _ = (1 - L₅ * a' m) * |lam_seq m - β| +
            L₄ * a' m * ‖x_seq m - x_star (lam_seq m)‖ := by ring
  let β_seq : ℕ → ℝ := fun k ↦ L₅ * a' k
  have hiter : ∀ m, n_hat ≤ m → m ≤ n →
      |lam_seq m - β| ≤
        (∏ k ∈ Finset.Ico n_hat m, (1 - β_seq k)) * |lam_seq n_hat - β| +
          L₄ * ∑ k ∈ Finset.Ico n_hat m,
            (∏ j ∈ Finset.Ico (k + 1) m, (1 - β_seq j)) * a' k *
              ‖x_seq k - x_star (lam_seq k)‖ := by
    intro m hm hmn
    induction m, hm using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      have hm_mem : m ∈ Finset.Ico n_hat n := Finset.mem_Ico.mpr ⟨hm, hmn⟩
      have hm_icc : m ∈ Finset.Icc n_hat n :=
        Finset.mem_Icc.mpr ⟨hm, (Nat.le_of_succ_le hmn)⟩
      have ihm := ih (Nat.le_of_succ_le hmn)
      have h1βm : 0 ≤ 1 - β_seq m := by
        dsimp only [β_seq]
        have : L₅ * a' m ≤ a' m * L₆ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hL₅₆ (ha'0 m hm_icc)
        linarith [ha'1 m hm_icc]
      have hprod_m : (∏ k ∈ Finset.Ico n_hat (m + 1), (1 - β_seq k)) =
          (1 - β_seq m) * ∏ k ∈ Finset.Ico n_hat m, (1 - β_seq k) := by
        rw [Finset.prod_Ico_succ_top hm, mul_comm]
      have hsum_m :
          ∑ k ∈ Finset.Ico n_hat (m + 1),
            (∏ j ∈ Finset.Ico (k + 1) (m + 1), (1 - β_seq j)) * a' k *
              ‖x_seq k - x_star (lam_seq k)‖ =
          (1 - β_seq m) * (∑ k ∈ Finset.Ico n_hat m,
            (∏ j ∈ Finset.Ico (k + 1) m, (1 - β_seq j)) * a' k *
              ‖x_seq k - x_star (lam_seq k)‖) +
            a' m * ‖x_seq m - x_star (lam_seq m)‖ := by
        rw [Finset.sum_Ico_succ_top hm, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2
        rw [Finset.prod_Ico_succ_top hk_le]
        ring
      calc |lam_seq (m + 1) - β|
          ≤ (1 - β_seq m) * |lam_seq m - β| +
              L₄ * a' m * ‖x_seq m - x_star (lam_seq m)‖ := hstep m hm_mem
        _ ≤ (1 - β_seq m) * ((∏ k ∈ Finset.Ico n_hat m, (1 - β_seq k)) * |lam_seq n_hat - β| +
              L₄ * ∑ k ∈ Finset.Ico n_hat m,
                (∏ j ∈ Finset.Ico (k + 1) m, (1 - β_seq j)) * a' k *
                  ‖x_seq k - x_star (lam_seq k)‖) +
              L₄ * a' m * ‖x_seq m - x_star (lam_seq m)‖ := by gcongr
        _ = (∏ k ∈ Finset.Ico n_hat (m + 1), (1 - β_seq k)) * |lam_seq n_hat - β| +
              L₄ * ∑ k ∈ Finset.Ico n_hat (m + 1),
                (∏ j ∈ Finset.Ico (k + 1) (m + 1), (1 - β_seq j)) * a' k *
                  ‖x_seq k - x_star (lam_seq k)‖ := by
            rw [hprod_m, hsum_m]
            ring
  have hfinal := hiter n hn le_rfl
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have ha'n0 : 0 ≤ a' n_hat := ha'0 n_hat (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have harg : -(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat) ≤ 0 := by
      rw [stepClock_succ, add_sub_cancel_left]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL₅.le) ha'n0
    have ha'n_le : a' n_hat ≤ eps_bar := by
      have h1 := ha'_eps n_hat (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      have h2 := ha1 n_hat (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      have h3 := ha0 n_hat (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      nlinarith
    have hexp_diff :
        1 - Real.exp (-(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat)) ≤
          L₅ * eps_bar := by
      rw [stepClock_succ, add_sub_cancel_left]
      have h1 := Real.add_one_le_exp (-(1 - α) * L₅ * a' n_hat)
      have h2 : (1 - α) * L₅ * a' n_hat ≤ L₅ * eps_bar := by
        have h3 : (1 - α) * (L₅ * a' n_hat) ≤ 1 * (L₅ * a' n_hat) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL₅.le ha'n0)
        have h4 : L₅ * a' n_hat ≤ L₅ * eps_bar := mul_le_mul_of_nonneg_left ha'n_le hL₅.le
        linarith
      linarith
    have h1 : |lam_seq n_hat - β| ≤
        Real.exp (-(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat)) *
          |lam_seq n_hat - β| + M_lam * L₅ * eps_bar := by
      calc |lam_seq n_hat - β|
          = Real.exp (-(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| +
              (1 - Real.exp (-(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat))) *
                |lam_seq n_hat - β| := by ring
        _ ≤ Real.exp (-(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| + (L₅ * eps_bar) * M_lam :=
            add_le_add le_rfl (mul_le_mul hexp_diff hlam_bd (abs_nonneg _)
              (mul_nonneg hL₅.le heps))
        _ = Real.exp (-(1 - α) * L₅ * (stepClock a' (n_hat + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| + M_lam * L₅ * eps_bar := by ring
    have hrest_nn : 0 ≤ (L₄ / ((1 - Real.exp (-1)) * (1 - α)) * M_init) * eps_bar +
        (L₄ / L₅) * Δ := by
      have hc : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      positivity
    linarith
  · have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le n_hat) hlt
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
    have hβ_nn : ∀ k ∈ Finset.Ico n_hat n, 0 ≤ β_seq k := fun k hk ↦
      mul_nonneg hL₅.le (ha'0 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
        (Finset.mem_Ico.mp hk).2.le⟩))
    have hβ_le1 : ∀ k ∈ Finset.Ico n_hat n, β_seq k ≤ 1 := fun k hk ↦ by
      dsimp only [β_seq]
      have hk_icc := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
      have : L₅ * a' k ≤ a' k * L₆ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hL₅₆ (ha'0 k hk_icc)
      linarith [ha'1 k hk_icc]
    have hdamp_exp1 : (∏ k ∈ Finset.Ico n_hat n, (1 - β_seq k)) ≤
        Real.exp (-L₅ * (stepClock a' n - stepClock a' n_hat)) := by
      have h1 := saDamping_le_exp_neg_sum (a := β_seq) (n := n - 1) (m := n_hat)
        (by simpa only [hn_eq] using hβ_le1)
      rw [saDamping_def, hn_eq] at h1
      refine h1.trans_eq (congrArg Real.exp ?_)
      rw [stepClock_sub_of_le hn, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have ha'_sub_nn : 0 ≤ stepClock a' n - stepClock a' n_hat := by
      rw [stepClock_sub_of_le hn]
      exact Finset.sum_nonneg fun k hk ↦ ha'0 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
        (Finset.mem_Ico.mp hk).2.le⟩)
    have hdamp_exp2 : Real.exp (-L₅ * (stepClock a' n - stepClock a' n_hat)) ≤
        Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) +
          L₅ * eps_bar := by
      have ha'n_le : a' n ≤ eps_bar := by
        have h1 := ha'_eps n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
        have h2 := ha1 n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
        have h3 := ha0 n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
        nlinarith
      have hmon : Real.exp (-L₅ * (stepClock a' n - stepClock a' n_hat)) ≤
          Real.exp (-(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat)) := by
        refine Real.exp_le_exp.mpr ?_
        have hprod_nn : 0 ≤ L₅ * (stepClock a' n - stepClock a' n_hat) :=
          mul_nonneg hL₅.le ha'_sub_nn
        have : (1 - α) * (L₅ * (stepClock a' n - stepClock a' n_hat)) ≤
            1 * (L₅ * (stepClock a' n - stepClock a' n_hat)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
        linarith
      have hshift : Real.exp (-(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat)) -
          Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) ≤
          L₅ * eps_bar := by
        have ha'n0 : 0 ≤ a' n := ha'0 n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
        have harg_nn : 0 ≤ (1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat) :=
          mul_nonneg (mul_nonneg h1α.le hL₅.le) ha'_sub_nn
        have hB1 : Real.exp (-(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have harg2_nn : 0 ≤ (1 - α) * L₅ * a' n := mul_nonneg (mul_nonneg h1α.le hL₅.le) ha'n0
        have hexp_le1 : Real.exp (-(1 - α) * L₅ * a' n) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hsplit : Real.exp (-(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat)) -
            Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) =
            Real.exp (-(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat)) *
              (1 - Real.exp (-(1 - α) * L₅ * a' n)) := by
          have harg : -(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat) =
              -(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat) +
                -(1 - α) * L₅ * a' n := by
            rw [stepClock_succ]
            ring
          rw [harg, Real.exp_add]
          ring
        have h1e : 1 - Real.exp (-(1 - α) * L₅ * a' n) ≤ L₅ * eps_bar := by
          have h1 := Real.add_one_le_exp (-(1 - α) * L₅ * a' n)
          have h2 : (1 - α) * L₅ * a' n ≤ L₅ * eps_bar := by
            have h3 : (1 - α) * (L₅ * a' n) ≤ 1 * (L₅ * a' n) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL₅.le ha'n0)
            have h4 : L₅ * a' n ≤ L₅ * eps_bar := mul_le_mul_of_nonneg_left ha'n_le hL₅.le
            linarith
          linarith
        rw [hsplit]
        calc Real.exp (-(1 - α) * L₅ * (stepClock a' n - stepClock a' n_hat)) *
                (1 - Real.exp (-(1 - α) * L₅ * a' n))
            ≤ 1 * (L₅ * eps_bar) :=
              mul_le_mul hB1 h1e (sub_nonneg.mpr hexp_le1) zero_le_one
          _ = L₅ * eps_bar := one_mul _
      linarith
    have hterm1 : (∏ k ∈ Finset.Ico n_hat n, (1 - β_seq k)) * |lam_seq n_hat - β| ≤
        Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) *
          |lam_seq n_hat - β| + M_lam * L₅ * eps_bar := by
      calc (∏ k ∈ Finset.Ico n_hat n, (1 - β_seq k)) * |lam_seq n_hat - β|
          ≤ (Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) +
              L₅ * eps_bar) * |lam_seq n_hat - β| :=
            mul_le_mul_of_nonneg_right (hdamp_exp1.trans hdamp_exp2) (abs_nonneg _)
        _ = Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| + (L₅ * eps_bar) * |lam_seq n_hat - β| := by ring
        _ ≤ Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| + (L₅ * eps_bar) * M_lam := by
            gcongr
        _ = Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| + M_lam * L₅ * eps_bar := by ring
    have hdamp_nn : ∀ k ∈ Finset.Ico n_hat n,
        0 ≤ ∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j) := fun k hk ↦
      Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hβ_le1 j
        (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1.trans
          ((Finset.mem_Ico.mp hj).1.trans' (Nat.le_succ k)), (Finset.mem_Ico.mp hj).2⟩))
    have hdamp_le1 : ∀ k ∈ Finset.Ico n_hat n,
        (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) ≤ 1 := fun k hk ↦
      Finset.prod_le_one₀
        (fun j hj ↦ sub_nonneg.mpr (hβ_le1 j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hk).1.trans ((Finset.mem_Ico.mp hj).1.trans' (Nat.le_succ k)),
            (Finset.mem_Ico.mp hj).2⟩)))
        (fun j hj ↦ sub_le_self 1 (hβ_nn j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hk).1.trans ((Finset.mem_Ico.mp hj).1.trans' (Nat.le_succ k)),
            (Finset.mem_Ico.mp hj).2⟩)))
    have hsum_trans :
        ∑ k ∈ Finset.Ico n_hat n,
            (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k *
              Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat)) ≤
          eps_bar / ((1 - Real.exp (-1)) * (1 - α)) := by
      calc ∑ k ∈ Finset.Ico n_hat n,
              (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k *
                Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat))
          ≤ ∑ k ∈ Finset.Ico n_hat n,
              1 * (eps_bar * a k) *
                Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_icc :=
              Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
            have hmul1 : (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k ≤ 1 * (eps_bar * a k) :=
              mul_le_mul (hdamp_le1 k hk) (ha'_eps k hk_icc) (ha'0 k hk_icc) zero_le_one
            exact mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
        _ = eps_bar * ∑ k ∈ Finset.Ico n_hat n,
              a k * Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ ≤ eps_bar * ∑ k ∈ Finset.Icc n_hat n,
              a k * Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat)) := by
            refine mul_le_mul_of_nonneg_left ?_ heps
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦
                Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)
              fun k hk _ ↦ mul_nonneg (ha0 k hk) (Real.exp_pos _).le
        _ ≤ eps_bar * (1 / ((1 - Real.exp (-1)) * (1 - α))) :=
            mul_le_mul_of_nonneg_left (sum_mul_exp_neg_stepClock_le hα0 hα1 ha0 ha1) heps
        _ = eps_bar / ((1 - Real.exp (-1)) * (1 - α)) := by ring
    have hsum_const :
        ∑ k ∈ Finset.Ico n_hat n, (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k ≤
          1 / L₅ := by
      have hmul :
          L₅ * ∑ k ∈ Finset.Ico n_hat n, (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k ≤
            1 := by
        rw [Finset.mul_sum]
        have heq :
            ∑ k ∈ Finset.Ico n_hat n, L₅ * ((∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k) =
              ∑ k ∈ Finset.Icc n_hat (n - 1), saDamping β_seq (n - 1) (k + 1) * β_seq k := by
          have hIco : Finset.Ico n_hat n = Finset.Icc n_hat (n - 1) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_Icc]
            omega
          rw [hIco]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [saDamping_def, hn_eq]
          dsimp only [β_seq]
          ring
        rw [heq]
        exact sum_saDamping_mul_le_one (by simpa only [hn_eq] using hβ_le1)
      exact (le_div_iff₀' hL₅).mpr hmul
    have hsum_err :
        ∑ k ∈ Finset.Ico n_hat n,
            (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k * ‖x_seq k - x_star (lam_seq k)‖ ≤
          M_init * (eps_bar / ((1 - Real.exp (-1)) * (1 - α))) + Δ * (1 / L₅) := by
      calc ∑ k ∈ Finset.Ico n_hat n,
              (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k *
                ‖x_seq k - x_star (lam_seq k)‖
          ≤ ∑ k ∈ Finset.Ico n_hat n,
              (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k *
                (Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat)) * M_init + Δ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_icc :=
              Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
            exact mul_le_mul_of_nonneg_left (hfast k hk)
              (mul_nonneg (hdamp_nn k hk) (ha'0 k hk_icc))
        _ = M_init * (∑ k ∈ Finset.Ico n_hat n,
              (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k *
                Real.exp (-(1 - α) * (stepClock a (k + 1) - stepClock a n_hat))) +
              Δ * (∑ k ∈ Finset.Ico n_hat n,
                (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> ring
        _ ≤ M_init * (eps_bar / ((1 - Real.exp (-1)) * (1 - α))) + Δ * (1 / L₅) := by
            gcongr
    calc |lam_seq n - β|
        ≤ (∏ k ∈ Finset.Ico n_hat n, (1 - β_seq k)) * |lam_seq n_hat - β| +
            L₄ * ∑ k ∈ Finset.Ico n_hat n,
              (∏ j ∈ Finset.Ico (k + 1) n, (1 - β_seq j)) * a' k *
                ‖x_seq k - x_star (lam_seq k)‖ := hfinal
      _ ≤ (Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| + M_lam * L₅ * eps_bar) +
            L₄ * (M_init * (eps_bar / ((1 - Real.exp (-1)) * (1 - α))) + Δ * (1 / L₅)) := by
          gcongr
      _ = Real.exp (-(1 - α) * L₅ * (stepClock a' (n + 1) - stepClock a' n_hat)) *
              |lam_seq n_hat - β| +
            (L₄ / ((1 - Real.exp (-1)) * (1 - α)) * M_init + M_lam * L₅) * eps_bar +
            (L₄ / L₅) * Δ := by ring

end SlowTimescaleRecursion

end ProbabilityTheory
