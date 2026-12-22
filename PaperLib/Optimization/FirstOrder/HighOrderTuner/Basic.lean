/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Discrete-Time and Projected High-Order Tuner Iterations

Foundational discrete-time High-Order Tuner (HT) dynamics and Hilbert-projected HT iterations,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete-time High-Order Tuner (`PaperLib.Optimization.htThetaBar`,
   `PaperLib.Optimization.htStep`, `PaperLib.Optimization.htIter`, `PaperLib.Optimization.htTheta`,
   `PaperLib.Optimization.htNu`)**: unprojected discrete momentum-like HT update on an arbitrary
   real vector space `E`, with `_def`, `@[simp, grind =]` `_zero`/`_succ`, vanishing-gain, and
   stationary-point invariance lemmas.
2. **Projected discrete-time High-Order Tuner (`PaperLib.Optimization.htProjStep`,
   `PaperLib.Optimization.htProjIter`, `PaperLib.Optimization.htProjTheta`,
   `PaperLib.Optimization.htProjNu`)**: Hilbert-projected HT iteration onto any nonempty complete
   convex subset `K : Set E` via `GameTheory.hilbertProjection`, guaranteeing feasibility
   `htProjTheta ... k ∈ K` for all `k : ℕ`, coincidence with `htIter` when `K = Set.univ` on a
   complete space, and fixed-point invariance at feasible zeros of `g`.

## Main declarations

- **Unprojected HT**: `htThetaBar`, `htThetaBar_def`, `htThetaBar_zero_gamma`,
  `htThetaBar_zero_beta`, `htThetaBar_eq_self_of_grad_eq_zero`, `htStep`, `htStep_def`,
  `htStep_fst`, `htStep_snd`, `htStep_snd_eq`, `htIter`, `htIter_zero`, `htIter_succ`, `htTheta`,
  `htTheta_def`, `htTheta_zero`, `htNu`, `htNu_def`, `htNu_zero`, `htTheta_succ`, `htNu_succ`,
  `htNu_succ_eq_sub`, `htTheta_succ_zero_beta`, `htNu_succ_zero_gamma`,
  `htIter_fixed_of_grad_eq_zero`, `htTheta_succ_sub_htNu`, `htTheta_succ_sub_htTheta`,
  `norm_htTheta_succ_sub_htTheta_le`.
- **Projected HT**: `htProjStep`, `htProjStep_def`, `htProjStep_fst`, `htProjStep_snd`,
  `htProjStep_snd_eq`, `htProjIter`, `htProjIter_zero`, `htProjIter_succ`, `htProjTheta`,
  `htProjTheta_def`, `htProjTheta_zero`, `htProjNu`, `htProjNu_def`, `htProjNu_zero`,
  `htProjTheta_succ`, `htProjNu_succ`, `htProjNu_succ_eq_sub`, `htProjTheta_mem`,
  `htProjTheta_zero_of_mem`, `htProjIter_univ`, `htProjIter_fixed_of_grad_eq_zero`.

## References

- J. E. Gaudio, T. E. Gibson, A. M. Annaswamy, M. A. Bolender, and E. Lavretsky,
  *A Stable High-Order Tuner for General Convex Functions*,
  IEEE Control Systems Letters 5(6):2156–2161, 2021, DOI: `10.1109/lcsys.2021.3082875`.
- Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  DOI: `10.1007/978-1-4419-8853-9`.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  DOI: `10.1137/1.9781611974997`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI: `10.1007/978-3-319-48311-5`.
* Anjali Parashar, Priyank Srivastava, Anuradha M. Annaswamy, *Accelerated Algorithms for a
  Class of Optimization Problems with Constraints*, arXiv:2205.00583 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set

namespace PaperLib.Optimization

/-! ### Discrete-Time High-Order Tuner -/

section DiscreteHighOrderTuner

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Intermediate High-Order Tuner gradient extrapolation step
`θ̄ = θ - (γ * β / N) • g θ`. -/
@[expose]
def htThetaBar (g : E → E) (N β γ : ℝ) (θ : E) : E :=
  θ - (γ * β / N) • g θ

/-- Definitional unfolding of `PaperLib.Optimization.htThetaBar`. -/
theorem htThetaBar_def (g : E → E) (N β γ : ℝ) (θ : E) :
    htThetaBar g N β γ θ = θ - (γ * β / N) • g θ := rfl

@[simp, grind =]
theorem htThetaBar_zero_gamma (g : E → E) (N β : ℝ) (θ : E) :
    htThetaBar g N β 0 θ = θ := by
  simp [htThetaBar_def]

@[simp, grind =]
theorem htThetaBar_zero_beta (g : E → E) (N γ : ℝ) (θ : E) :
    htThetaBar g N 0 γ θ = θ := by
  simp [htThetaBar_def]

/-- Stationarity of `htThetaBar` at points where `g θ = 0`. -/
theorem htThetaBar_eq_self_of_grad_eq_zero {g : E → E} {θ : E} (hg : g θ = 0) (N β γ : ℝ) :
    htThetaBar g N β γ θ = θ := by
  simp [htThetaBar_def, hg]

/-- Single step of the discrete-time High-Order Tuner on state pair `(θ, ν) : E × E`. -/
@[expose]
def htStep (g : E → E) (N β γ : ℝ) (s : E × E) : E × E :=
  let θBar := htThetaBar g N β γ s.1
  let θNext := θBar - β • (θBar - s.2)
  let νNext := s.2 - (γ / N) • g θNext
  (θNext, νNext)

/-- Definitional unfolding of `PaperLib.Optimization.htStep`. -/
theorem htStep_def (g : E → E) (N β γ : ℝ) (s : E × E) :
    htStep g N β γ s =
      let θBar := htThetaBar g N β γ s.1
      let θNext := θBar - β • (θBar - s.2)
      let νNext := s.2 - (γ / N) • g θNext
      (θNext, νNext) := rfl

@[simp, grind =]
theorem htStep_fst (g : E → E) (N β γ : ℝ) (s : E × E) :
    (htStep g N β γ s).1 =
      htThetaBar g N β γ s.1 - β • (htThetaBar g N β γ s.1 - s.2) := rfl

@[simp, grind =]
theorem htStep_snd (g : E → E) (N β γ : ℝ) (s : E × E) :
    (htStep g N β γ s).2 =
      s.2 - (γ / N) • g (htThetaBar g N β γ s.1 - β • (htThetaBar g N β γ s.1 - s.2)) := rfl

/-- Recurrence identity expressing `(htStep g N β γ s).2` in terms of `(htStep g N β γ s).1`. -/
theorem htStep_snd_eq (g : E → E) (N β γ : ℝ) (s : E × E) :
    (htStep g N β γ s).2 = s.2 - (γ / N) • g (htStep g N β γ s).1 := rfl

/-- Discrete-time High-Order Tuner state trajectory `(θ_k, ν_k)` generated by `htStep` with
normalization sequence `N : ℕ → ℝ` and gains `β, γ : ℝ`. -/
@[expose]
def htIter (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) : ℕ → E × E
  | 0 => (θ₀, ν₀)
  | k + 1 => htStep g (N k) β γ (htIter g N β γ θ₀ ν₀ k)

@[simp, grind =]
theorem htIter_zero (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) :
    htIter g N β γ θ₀ ν₀ 0 = (θ₀, ν₀) := rfl

@[simp, grind =]
theorem htIter_succ (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htIter g N β γ θ₀ ν₀ (k + 1) = htStep g (N k) β γ (htIter g N β γ θ₀ ν₀ k) := rfl

/-- Primal iterate `θ_k` of the discrete-time High-Order Tuner. -/
@[expose]
def htTheta (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) : E :=
  (htIter g N β γ θ₀ ν₀ k).1

/-- Definitional unfolding of `PaperLib.Optimization.htTheta`. -/
theorem htTheta_def (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htTheta g N β γ θ₀ ν₀ k = (htIter g N β γ θ₀ ν₀ k).1 := rfl

@[simp, grind =]
theorem htTheta_zero (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) :
    htTheta g N β γ θ₀ ν₀ 0 = θ₀ := rfl

/-- Auxiliary momentum iterate `ν_k` of the discrete-time High-Order Tuner. -/
@[expose]
def htNu (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) : E :=
  (htIter g N β γ θ₀ ν₀ k).2

/-- Definitional unfolding of `PaperLib.Optimization.htNu`. -/
theorem htNu_def (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htNu g N β γ θ₀ ν₀ k = (htIter g N β γ θ₀ ν₀ k).2 := rfl

@[simp, grind =]
theorem htNu_zero (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) :
    htNu g N β γ θ₀ ν₀ 0 = ν₀ := rfl

@[simp, grind =]
theorem htTheta_succ (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htTheta g N β γ θ₀ ν₀ (k + 1) =
      htThetaBar g (N k) β γ (htTheta g N β γ θ₀ ν₀ k) -
        β • (htThetaBar g (N k) β γ (htTheta g N β γ θ₀ ν₀ k) -
          htNu g N β γ θ₀ ν₀ k) := rfl

@[simp, grind =]
theorem htNu_succ (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htNu g N β γ θ₀ ν₀ (k + 1) =
      htNu g N β γ θ₀ ν₀ k -
        (γ / N k) • g (htThetaBar g (N k) β γ (htTheta g N β γ θ₀ ν₀ k) -
          β • (htThetaBar g (N k) β γ (htTheta g N β γ θ₀ ν₀ k) -
            htNu g N β γ θ₀ ν₀ k)) := rfl

/-- Recurrence identity expressing `htNu` at `k + 1` in terms of `htTheta` at `k + 1`. -/
theorem htNu_succ_eq_sub (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htNu g N β γ θ₀ ν₀ (k + 1) =
      htNu g N β γ θ₀ ν₀ k - (γ / N k) • g (htTheta g N β γ θ₀ ν₀ (k + 1)) := rfl

/-- When `β = 0`, the primal iterate `htTheta` is invariant at each step. -/
theorem htTheta_succ_zero_beta (g : E → E) (N : ℕ → ℝ) (γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htTheta g N 0 γ θ₀ ν₀ (k + 1) = htTheta g N 0 γ θ₀ ν₀ k := by
  simp [htTheta_succ]

/-- When `γ = 0`, the momentum iterate `htNu` is invariant at each step. -/
theorem htNu_succ_zero_gamma (g : E → E) (N : ℕ → ℝ) (β : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htNu g N β 0 θ₀ ν₀ (k + 1) = htNu g N β 0 θ₀ ν₀ k := by
  simp

/-- If `g θ = 0`, then `(θ, θ)` is a fixed point of the discrete-time High-Order Tuner. -/
theorem htIter_fixed_of_grad_eq_zero {g : E → E} {θ : E} (hg : g θ = 0)
    (N : ℕ → ℝ) (β γ : ℝ) (k : ℕ) :
    htIter g N β γ θ θ k = (θ, θ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [htIter_succ, ih]
    ext <;> simp [htThetaBar_eq_self_of_grad_eq_zero hg, hg]

/-- One-step algebraic identity for `θ_{k+1} - ν_k` along the unconstrained High-Order Tuner. -/
theorem htTheta_succ_sub_htNu (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htTheta g N β γ θ₀ ν₀ (k + 1) - htNu g N β γ θ₀ ν₀ k =
      (1 - β) • ((htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k) -
        (γ * β / N k) • g (htTheta g N β γ θ₀ ν₀ k)) := by
  rw [htTheta_succ, htThetaBar_def]
  module

/-- One-step algebraic displacement identity for `θ_{k+1} - θ_k` along the unconstrained
High-Order Tuner. -/
theorem htTheta_succ_sub_htTheta (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htTheta g N β γ θ₀ ν₀ (k + 1) - htTheta g N β γ θ₀ ν₀ k =
      (-β) • (htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k) -
        (γ * β * (1 - β) / N k) • g (htTheta g N β γ θ₀ ν₀ k) := by
  rw [htTheta_succ, htThetaBar_def]
  module

end DiscreteHighOrderTuner

section DiscreteHighOrderTunerNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normed-space triangle-inequality displacement bound for one step of the unconstrained
High-Order Tuner when `0 < β < 1`, `0 < γ`, and `0 < N k`. -/
theorem norm_htTheta_succ_sub_htTheta_le (g : E → E) (N : ℕ → ℝ) {β γ : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hγ₀ : 0 < γ) (θ₀ ν₀ : E) {k : ℕ} (hNk : 0 < N k) :
    ‖htTheta g N β γ θ₀ ν₀ (k + 1) - htTheta g N β γ θ₀ ν₀ k‖ ≤
      β * ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ +
        (γ * β * (1 - β) / N k) * ‖g (htTheta g N β γ θ₀ ν₀ k)‖ := by
  rw [htTheta_succ_sub_htTheta]
  have hc : 0 ≤ γ * β * (1 - β) / N k := by
    have h1 : 0 < 1 - β := sub_pos.mpr hβ₁
    positivity
  calc
    ‖(-β) • (htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k) -
        (γ * β * (1 - β) / N k) • g (htTheta g N β γ θ₀ ν₀ k)‖
      ≤ ‖(-β) • (htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k)‖ +
          ‖(γ * β * (1 - β) / N k) • g (htTheta g N β γ θ₀ ν₀ k)‖ :=
        norm_sub_le _ _
    _ = β * ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ +
          (γ * β * (1 - β) / N k) * ‖g (htTheta g N β γ θ₀ ν₀ k)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ₀,
          Real.norm_of_nonneg hc]

end DiscreteHighOrderTunerNormed

/-! ### Projected Discrete-Time High-Order Tuner -/

section ProjectedHighOrderTuner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single step of the projected discrete-time High-Order Tuner onto a nonempty complete convex
subset `K : Set E` via `GameTheory.hilbertProjection`. -/
@[expose]
def htProjStep (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (g : E → E) (N β γ : ℝ) (s : E × E) : E × E :=
  let θBar := htThetaBar g N β γ s.1
  let θNext := GameTheory.hilbertProjection K hne hcomp hconv (θBar - β • (θBar - s.2))
  let νNext := s.2 - (γ / N) • g θNext
  (θNext, νNext)

/-- Definitional unfolding of `PaperLib.Optimization.htProjStep`. -/
theorem htProjStep_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N β γ : ℝ) (s : E × E) :
    htProjStep K hne hcomp hconv g N β γ s =
      let θBar := htThetaBar g N β γ s.1
      let θNext := GameTheory.hilbertProjection K hne hcomp hconv (θBar - β • (θBar - s.2))
      let νNext := s.2 - (γ / N) • g θNext
      (θNext, νNext) := rfl

@[simp, grind =]
theorem htProjStep_fst (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N β γ : ℝ) (s : E × E) :
    (htProjStep K hne hcomp hconv g N β γ s).1 =
      GameTheory.hilbertProjection K hne hcomp hconv
        (htThetaBar g N β γ s.1 - β • (htThetaBar g N β γ s.1 - s.2)) := rfl

@[simp, grind =]
theorem htProjStep_snd (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N β γ : ℝ) (s : E × E) :
    (htProjStep K hne hcomp hconv g N β γ s).2 =
      s.2 - (γ / N) • g (GameTheory.hilbertProjection K hne hcomp hconv
        (htThetaBar g N β γ s.1 - β • (htThetaBar g N β γ s.1 - s.2))) := rfl

/-- Recurrence identity expressing `(htProjStep ... s).2` in terms of `(htProjStep ... s).1`. -/
theorem htProjStep_snd_eq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N β γ : ℝ) (s : E × E) :
    (htProjStep K hne hcomp hconv g N β γ s).2 =
      s.2 - (γ / N) • g (htProjStep K hne hcomp hconv g N β γ s).1 := rfl

/-- Projected discrete-time High-Order Tuner trajectory onto a nonempty complete convex set `K`,
initializing `θ_0` by its Hilbert metric projection onto `K`. -/
@[expose]
def htProjIter (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) : ℕ → E × E
  | 0 => (GameTheory.hilbertProjection K hne hcomp hconv θ₀, ν₀)
  | k + 1 =>
    htProjStep K hne hcomp hconv g (N k) β γ
      (htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ k)

@[simp, grind =]
theorem htProjIter_zero (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) :
    htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ 0 =
      (GameTheory.hilbertProjection K hne hcomp hconv θ₀, ν₀) := rfl

@[simp, grind =]
theorem htProjIter_succ (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ (k + 1) =
      htProjStep K hne hcomp hconv g (N k) β γ
        (htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ k) := rfl

/-- Primal iterate `θ_k` of the projected discrete-time High-Order Tuner. -/
@[expose]
def htProjTheta (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) : E :=
  (htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ k).1

/-- Definitional unfolding of `PaperLib.Optimization.htProjTheta`. -/
theorem htProjTheta_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ k =
      (htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ k).1 := rfl

@[simp, grind =]
theorem htProjTheta_zero (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) :
    htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ 0 =
      GameTheory.hilbertProjection K hne hcomp hconv θ₀ := rfl

/-- Auxiliary momentum iterate `ν_k` of the projected discrete-time High-Order Tuner. -/
@[expose]
def htProjNu (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) : E :=
  (htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ k).2

/-- Definitional unfolding of `PaperLib.Optimization.htProjNu`. -/
theorem htProjNu_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ k =
      (htProjIter K hne hcomp hconv g N β γ θ₀ ν₀ k).2 := rfl

@[simp, grind =]
theorem htProjNu_zero (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) :
    htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ 0 = ν₀ := rfl

@[simp, grind =]
theorem htProjTheta_succ (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ (k + 1) =
      GameTheory.hilbertProjection K hne hcomp hconv
        (htThetaBar g (N k) β γ (htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ k) -
          β • (htThetaBar g (N k) β γ (htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ k) -
            htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ k)) := rfl

@[simp, grind =]
theorem htProjNu_succ (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ (k + 1) =
      htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ k -
        (γ / N k) • g (GameTheory.hilbertProjection K hne hcomp hconv
          (htThetaBar g (N k) β γ (htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ k) -
            β • (htThetaBar g (N k) β γ (htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ k) -
              htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ k))) := rfl

/-- Recurrence identity expressing `htProjNu` at `k + 1` in terms of `htProjTheta` at `k + 1`. -/
theorem htProjNu_succ_eq_sub (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ (k + 1) =
      htProjNu K hne hcomp hconv g N β γ θ₀ ν₀ k -
        (γ / N k) • g (htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ (k + 1)) := rfl

/-- Every primal iterate `htProjTheta ... k` belongs to the constraint set `K`. -/
theorem htProjTheta_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ k ∈ K := by
  cases k with
  | zero => exact GameTheory.hilbertProjection_mem K hne hcomp hconv θ₀
  | succ k => exact GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- When `θ₀ ∈ K`, the initial primal iterate `htProjTheta ... 0` equals `θ₀`. -/
theorem htProjTheta_zero_of_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) {θ₀ : E} (hθ₀ : θ₀ ∈ K)
    (ν₀ : E) :
    htProjTheta K hne hcomp hconv g N β γ θ₀ ν₀ 0 = θ₀ :=
  GameTheory.hilbertProjection_eq_self hne hcomp hconv hθ₀

/-- When `K = Set.univ` on a complete space `E`, the projected High-Order Tuner coincides with
the unprojected High-Order Tuner `htIter`. -/
theorem htProjIter_univ [CompleteSpace E] (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E)
    (k : ℕ) :
    htProjIter univ univ_nonempty isComplete_univ convex_univ g N β γ θ₀ ν₀ k =
      htIter g N β γ θ₀ ν₀ k := by
  induction k with
  | zero =>
    rw [htProjIter_zero, htIter_zero,
      GameTheory.hilbertProjection_eq_self univ_nonempty isComplete_univ convex_univ (mem_univ θ₀)]
  | succ k ih =>
    rw [htProjIter_succ, htIter_succ, ih]
    ext
    · rw [htProjStep_fst, htStep_fst,
        GameTheory.hilbertProjection_eq_self univ_nonempty isComplete_univ convex_univ
          (mem_univ _)]
    · rw [htProjStep_snd, htStep_snd,
        GameTheory.hilbertProjection_eq_self univ_nonempty isComplete_univ convex_univ
          (mem_univ _)]

/-- If `θ ∈ K` and `g θ = 0`, then `(θ, θ)` is a fixed point of the projected discrete-time
High-Order Tuner on `K`. -/
theorem htProjIter_fixed_of_grad_eq_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {g : E → E} {θ : E} (hθ : θ ∈ K) (hg : g θ = 0)
    (N : ℕ → ℝ) (β γ : ℝ) (k : ℕ) :
    htProjIter K hne hcomp hconv g N β γ θ θ k = (θ, θ) := by
  induction k with
  | zero =>
    rw [htProjIter_zero, GameTheory.hilbertProjection_eq_self hne hcomp hconv hθ]
  | succ k ih =>
    rw [htProjIter_succ, ih]
    ext
    · rw [htProjStep_fst, htThetaBar_eq_self_of_grad_eq_zero hg, sub_self, smul_zero, sub_zero,
        GameTheory.hilbertProjection_eq_self hne hcomp hconv hθ]
    · rw [htProjStep_snd, htThetaBar_eq_self_of_grad_eq_zero hg, sub_self, smul_zero, sub_zero,
        GameTheory.hilbertProjection_eq_self hne hcomp hconv hθ, hg, smul_zero, sub_zero]

end ProjectedHighOrderTuner

end PaperLib.Optimization

end
