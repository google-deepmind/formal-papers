module

public import PaperLib.Optimization.ADMM.Basic

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
/-!
# Alternating Direction Method of Multipliers: Ergodic Convergence

Global ergodic convergence theory and perturbation analysis for the Alternating Direction Method
of Multipliers (ADMM) on real inner product and Hilbert spaces `H₁`, `H₂`, `H₃` with bounded
linear operators `A : H₁ →L[ℝ] H₃`, `B : H₂ →L[ℝ] H₃`,
vector `c : H₃`, and penalty `ρ > 0`:

- **Ergodic averages**: `ADMM.ergodicAvg`, `ADMM.map_ergodicAvg`, `ADMM.ergodicAvg_mem_of_convex`,
  and `ADMM.convexOn_eval_ergodicAvg`.
- **Inexact ADMM trajectories and telescoping variational bounds**: `ADMM.IsInexactAdmmTraj`,
  `ADMM.admm_step_variational_le`, and `ADMM.ergodic_telescoping_le`.
- **Exact ADMM $O(1/N)$ ergodic convergence**: `ADMM.exact_admm_ergodic_rate` and
  `ADMM.exact_admm_admmLagrangian_le`.
- **Bounded-perturbation $O(1/N) + O(\varepsilon)$ ergodic convergence**:
  `ADMM.inexact_admm_bounded_rate` and `ADMM.inexact_admm_actual_lagrangian_le`.
- **Lyapunov stability and $O(1/N)$ ergodic convergence under summable perturbations**:
  `ADMM.admmLyapunovEnergy`, `ADMM.sqrt_admmLyapunovEnergy_succ_le`, and
  `ADMM.summable_inexact_admm_rate`.
- **Concrete trajectories and witnesses**: `ADMM.exists_hilbert_exact_admm_traj` (plus
  concrete exact and constant-error `example` trajectories).

## Main declarations

- `ADMM.ergodicAvg`, `ADMM.ergodicAvg_zero`, `ADMM.ergodicAvg_one`, `ADMM.map_ergodicAvg`,
  `ADMM.convexOn_eval_ergodicAvg`.
- `ADMM.IsInexactAdmmTraj`, `ADMM.admm_step_variational_le`, `ADMM.ergodic_telescoping_le`.
- `ADMM.exact_admm_ergodic_rate`, `ADMM.exact_admm_admmLagrangian_le`.
- `ADMM.inexact_admm_bounded_rate`, `ADMM.inexact_admm_actual_lagrangian_le`.
- `ADMM.admmLyapunovEnergy`, `ADMM.sqrt_admmLyapunovEnergy_succ_le`,
  `ADMM.summable_inexact_admm_rate`.
- `ADMM.exists_hilbert_exact_admm_traj`.

## References

* Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, Karl H. Johansson, *Asynchronous
  Distributed Optimization via ADMM with Efficient Communication*, arXiv:2309.04585 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace ADMM

/-! ### Ergodic averages -/

section ErgodicAvg

variable {H H' : Type*} [AddCommMonoid H] [Module ℝ H] [AddCommMonoid H'] [Module ℝ H']

/-- The `1`-shifted `N`-step ergodic average
`((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, u (k + 1)` of a sequence `u : ℕ → H`. -/
@[expose] noncomputable def ergodicAvg (u : ℕ → H) (N : ℕ) : H :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (k + 1)

/-- Definitional unfolding of `ADMM.ergodicAvg`. -/
theorem ergodicAvg_def (u : ℕ → H) (N : ℕ) :
    ergodicAvg u N = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (k + 1) :=
  rfl

@[simp, grind =]
theorem ergodicAvg_zero (u : ℕ → H) : ergodicAvg u 0 = 0 := by
  simp [ergodicAvg_def]

@[simp, grind =]
theorem ergodicAvg_one (u : ℕ → H) : ergodicAvg u 1 = u 1 := by
  simp [ergodicAvg_def]

/-- The `N`-step ergodic average of a constant sequence equals the constant whenever `0 < N`. -/
theorem ergodicAvg_const {N : ℕ} (hN : 0 < N) (v : H) :
    ergodicAvg (fun _ ↦ v) N = v := by
  rw [ergodicAvg_def, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]

/-- Additivity of `ADMM.ergodicAvg` in the sequence argument. -/
theorem ergodicAvg_add (u v : ℕ → H) (N : ℕ) :
    ergodicAvg (fun k ↦ u k + v k) N = ergodicAvg u N + ergodicAvg v N := by
  rw [ergodicAvg_def, Finset.sum_add_distrib, smul_add, ← ergodicAvg_def, ← ergodicAvg_def]

/-- Congruence of `ADMM.ergodicAvg` when two sequences agree on indices `1, ..., N`. -/
theorem ergodicAvg_congr {u v : ℕ → H} {N : ℕ} (h : ∀ k < N, u (k + 1) = v (k + 1)) :
    ergodicAvg u N = ergodicAvg v N := by
  rw [ergodicAvg_def, ergodicAvg_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- Any `ℝ`-linear map (including `ContinuousLinearMap` and `LinearMap`) commutes with
`ADMM.ergodicAvg`. -/
theorem map_ergodicAvg {F : Type*} [FunLike F H H'] [LinearMapClass F ℝ H H']
    (L : F) (u : ℕ → H) (N : ℕ) :
    L (ergodicAvg u N) = ergodicAvg (fun k ↦ L (u k)) N := by
  rw [ergodicAvg_def, map_smul, map_sum, ergodicAvg_def]

end ErgodicAvg

section ErgodicAvgGroup

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Compatibility of `ADMM.ergodicAvg` with pointwise subtraction. -/
theorem ergodicAvg_sub (u v : ℕ → H) (N : ℕ) :
    ergodicAvg (fun k ↦ u k - v k) N = ergodicAvg u N - ergodicAvg v N := by
  rw [ergodicAvg_def, Finset.sum_sub_distrib, smul_sub, ← ergodicAvg_def, ← ergodicAvg_def]

/-- Convex sets are closed under `ADMM.ergodicAvg` for `0 < N`. -/
theorem ergodicAvg_mem_of_convex {s : Set H} (hs : Convex ℝ s) {u : ℕ → H}
    {N : ℕ} (hN : 0 < N) (hu : ∀ k < N, u (k + 1) ∈ s) :
    ergodicAvg u N ∈ s := by
  have hw_sum : ∑ _k ∈ Finset.range N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
  have hsum : ergodicAvg u N = ∑ k ∈ Finset.range N, (N : ℝ)⁻¹ • u (k + 1) := by
    rw [ergodicAvg_def, Finset.smul_sum]
  rw [hsum]
  exact hs.sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N)) hw_sum
    fun k hk ↦ hu k (Finset.mem_range.mp hk)

/-- Jensen's inequality for `ADMM.ergodicAvg` on a convex function `φ` over `s` when `0 < N`. -/
theorem convexOn_eval_ergodicAvg {s : Set H} {φ : H → ℝ} (hφ : ConvexOn ℝ s φ)
    {u : ℕ → H} {N : ℕ} (hN : 0 < N) (hu : ∀ k < N, u (k + 1) ∈ s) :
    φ (ergodicAvg u N) ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, φ (u (k + 1)) := by
  have hw_sum : ∑ _k ∈ Finset.range N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
  have hsum : ergodicAvg u N = ∑ k ∈ Finset.range N, (N : ℝ)⁻¹ • u (k + 1) := by
    rw [ergodicAvg_def, Finset.smul_sum]
  rw [hsum, Finset.mul_sum]
  exact hφ.map_sum_le (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N)) hw_sum
    fun k hk ↦ hu k (Finset.mem_range.mp hk)

end ErgodicAvgGroup

/-! ### Inexact ADMM trajectories and telescoping variational bounds -/

section Telescoping

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Trajectory predicate for ADMM with inexact `z`-updates: at every step `k`, `x (k + 1)` solves
the `x`-subproblem at `(z k, lam k)`, `(z (k + 1), zTilde (k + 1), e (k + 1))` is an inexact
`z`-update at `(x (k + 1), lam k)`, and `lam (k + 1)` is the dual ascent update. -/
@[expose] def IsInexactAdmmTraj (f : H₁ → ℝ) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : ℕ → H₁) (zTilde z e : ℕ → H₂) (lam : ℕ → H₃) : Prop :=
  ∀ k : ℕ,
    IsAdmmXMin f A B c ρ (z k) (lam k) (x (k + 1)) ∧
      IsInexactZUpdate g A B c ρ (x (k + 1)) (lam k) (e (k + 1)) (zTilde (k + 1)) (z (k + 1)) ∧
      lam (k + 1) = admmDualUpdate A B c ρ (x (k + 1)) (z (k + 1)) (lam k)

/-- Definitional unfolding of `ADMM.IsInexactAdmmTraj`. -/
theorem isInexactAdmmTraj_def (f : H₁ → ℝ) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : ℕ → H₁) (zTilde z e : ℕ → H₂) (lam : ℕ → H₃) :
    IsInexactAdmmTraj f g A B c ρ x zTilde z e lam ↔
      ∀ k : ℕ,
        IsAdmmXMin f A B c ρ (z k) (lam k) (x (k + 1)) ∧
          IsInexactZUpdate g A B c ρ (x (k + 1)) (lam k) (e (k + 1))
            (zTilde (k + 1)) (z (k + 1)) ∧
          lam (k + 1) = admmDualUpdate A B c ρ (x (k + 1)) (z (k + 1)) (lam k) :=
  Iff.rfl

@[simp, grind =]
theorem isInexactAdmmTraj_iff {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃} :
    IsInexactAdmmTraj f g A B c ρ x zTilde z e lam ↔
      ∀ k : ℕ,
        IsAdmmXMin f A B c ρ (z k) (lam k) (x (k + 1)) ∧
          IsInexactZUpdate g A B c ρ (x (k + 1)) (lam k) (e (k + 1))
            (zTilde (k + 1)) (z (k + 1)) ∧
          lam (k + 1) = admmDualUpdate A B c ρ (x (k + 1)) (z (k + 1)) (lam k) :=
  Iff.rfl

/-- Extract the `x`-subproblem optimality condition at step `k` from `IsInexactAdmmTraj`. -/
theorem IsInexactAdmmTraj.isAdmmXMin {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam) (k : ℕ) :
    IsAdmmXMin f A B c ρ (z k) (lam k) (x (k + 1)) :=
  (htraj k).1

/-- Extract the exact reference `z`-minimizer condition at step `k` from `IsInexactAdmmTraj`. -/
theorem IsInexactAdmmTraj.isAdmmZMin {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam) (k : ℕ) :
    IsAdmmZMin g A B c ρ (x (k + 1)) (lam k) (zTilde (k + 1)) :=
  ((isInexactZUpdate_iff.mp (htraj k).2.1)).1

/-- Extract the perturbation relation `z (k + 1) = zTilde (k + 1) + e (k + 1)` at step `k`. -/
theorem IsInexactAdmmTraj.z_succ_eq {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam) (k : ℕ) :
    z (k + 1) = zTilde (k + 1) + e (k + 1) :=
  ((isInexactZUpdate_iff.mp (htraj k).2.1)).2

/-- Extract the dual multiplier update formula at step `k` from `IsInexactAdmmTraj`. -/
theorem IsInexactAdmmTraj.lam_succ_eq {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam) (k : ℕ) :
    lam (k + 1) = lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) := by
  rw [(htraj k).2.2, admmDualUpdate_def]

/-- Along any `IsInexactAdmmTraj`, if `g` is finite at some point `w`, then every exact reference
iterate `zTilde (k + 1)` lies in the effective domain `g (zTilde (k + 1)) ≠ ⊤`. -/
theorem IsInexactAdmmTraj.zTilde_ne_top {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam) {w : H₂} (hw_top : g w ≠ ⊤)
    (k : ℕ) :
    g (zTilde (k + 1)) ≠ ⊤ :=
  (htraj.isAdmmZMin k).ne_top_of_ne_top hw_top

/-- Along any `IsInexactAdmmTraj` where `g` has convex real epigraph and nonempty effective domain,
the ergodic average `ergodicAvg zTilde N` (`0 < N`) satisfies `g (ergodicAvg zTilde N) ≠ ⊤`. -/
theorem IsInexactAdmmTraj.ergodicAvg_zTilde_ne_top {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {w : H₂} (hw_top : g w ≠ ⊤) {N : ℕ} (hN : 0 < N) :
    g (ergodicAvg zTilde N) ≠ ⊤ :=
  ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hg_conv) hN
    fun k _ ↦ htraj.zTilde_ne_top hw_top k

/-- When all perturbations vanish (`∀ k, e (k + 1) = 0`), the ergodic averages of `z` and `zTilde`
coincide. -/
theorem IsInexactAdmmTraj.ergodicAvg_z_eq_of_zero_err {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0) (N : ℕ) :
    ergodicAvg z N = ergodicAvg zTilde N :=
  ergodicAvg_congr fun k _ ↦ by rw [htraj.z_succ_eq k, he k, add_zero]

private lemma admm_step_inner_identity {ρ : ℝ} (hρ : ρ ≠ 0) (v μ r q d w : H₃) :
    ⟪(v + μ) - ρ • d, q - r⟫_ℝ + ⟪(v + μ) - ρ • w, w - q⟫_ℝ +
        ⟪μ, r - w⟫_ℝ =
      (1 / (2 * ρ)) * (‖v - ρ • r‖ ^ 2 - ‖v‖ ^ 2) +
        (ρ / 2) * (‖q - d‖ ^ 2 - ‖q‖ ^ 2) -
        (ρ / 2) * ‖r - d‖ ^ 2 +
        ⟪v + ρ • (q - w), w⟫_ℝ := by
  have hnr : ‖ρ • r‖ ^ 2 = ρ ^ 2 * ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [norm_sub_sq_real v (ρ • r), hnr, norm_sub_sq_real q d, norm_sub_sq_real r d]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm d q, real_inner_comm d r, real_inner_comm w q]
  field_simp [hρ]
  ring

/-- **One-step ADMM variational inequality**: along an inexact ADMM trajectory with `0 < ρ`, convex
`f`, and proper convex-epigraph `g`, for any primally feasible reference `(xStar, zStar)` with
`g zStar ≠ ⊤` and any dual vector `μ : H₃`, the one-step Lagrangian directional residual is
bounded by the telescoping Lyapunov difference, the primal augmentation damping term, and the
perturbation inner product. -/
theorem admm_step_variational_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} (hfeas : A xStar + B zStar = c) (hzStar_top : g zStar ≠ ⊤)
    (μ : H₃) (k : ℕ) :
    f (x (k + 1)) - f xStar + (g (zTilde (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (zTilde (k + 1)) - c⟫_ℝ ≤
      (1 / (2 * ρ)) * (‖lam k - μ‖ ^ 2 - ‖lam (k + 1) - μ‖ ^ 2) +
        (ρ / 2) * (‖B (z k - zStar)‖ ^ 2 - ‖B (z (k + 1) - zStar)‖ ^ 2) -
        (ρ / 2) * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 +
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ := by
  have hx_sub := subgrad_of_isAdmmXMin hρ hf (htraj.isAdmmXMin k) xStar
  have hz_sub := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hzStar_top
  set v : H₃ := lam (k + 1) - μ
  set r : H₃ := A (x (k + 1)) + B (z (k + 1)) - c
  set q : H₃ := B (z (k + 1) - zStar)
  set d : H₃ := B (z (k + 1) - z k)
  set w : H₃ := B (e (k + 1))
  have hz_eq := htraj.z_succ_eq k
  have hlam_eq := htraj.lam_succ_eq k
  have hBz_eq : B (z (k + 1)) = B (zTilde (k + 1)) + w := by
    dsimp only [w]; rw [hz_eq, map_add]
  have hr_tilde : A (x (k + 1)) + B (zTilde (k + 1)) - c = r - w := by
    dsimp only [r]; rw [hBz_eq]; abel
  have hr_zk : A (x (k + 1)) + B (z k) - c = r - d := by
    dsimp only [r, d]; rw [map_sub]; abel
  have hAx : A (xStar - x (k + 1)) = q - r := by
    dsimp only [q, r]
    rw [map_sub, map_sub, ← hfeas]
    abel
  have hBz_star : B (zStar - zTilde (k + 1)) = w - q := by
    dsimp only [w, q]
    rw [hz_eq, map_sub, map_sub, map_add]
    abel
  have hBz_tilde : B (zTilde (k + 1) - zStar) = q - w := by
    dsimp only [w, q]
    rw [hz_eq, map_sub, map_sub, map_add]
    abel
  have hlam_x : lam k + ρ • (A (x (k + 1)) + B (z k) - c) = (v + μ) - ρ • d := by
    dsimp only [v]
    rw [hr_zk, smul_sub, sub_add_cancel, hlam_eq]
    abel
  have hlam_z : lam k + ρ • (A (x (k + 1)) + B (zTilde (k + 1)) - c) = (v + μ) - ρ • w := by
    dsimp only [v]
    rw [hr_tilde, smul_sub, sub_add_cancel, hlam_eq]
    abel
  have hv_sub : lam k - μ = v - ρ • r := by
    dsimp only [v, r]; rw [hlam_eq]; abel
  have hq_sub : B (z k - zStar) = q - d := by
    dsimp only [q, d]; rw [map_sub, map_sub, map_sub]; abel
  rw [hlam_x, hAx] at hx_sub
  rw [hlam_z, hBz_star] at hz_sub
  have hsum : f (x (k + 1)) - f xStar + (g (zTilde (k + 1))).toReal - (g zStar).toReal +
      ⟪μ, A (x (k + 1)) + B (zTilde (k + 1)) - c⟫_ℝ ≤
      ⟪(v + μ) - ρ • d, q - r⟫_ℝ +
        ⟪(v + μ) - ρ • w, w - q⟫_ℝ + ⟪μ, r - w⟫_ℝ := by
    rw [hr_tilde]
    linarith
  refine hsum.trans_eq ?_
  rw [admm_step_inner_identity hρ.ne' v μ r q d w,
    ← hv_sub, ← hq_sub, ← hr_zk, ← hBz_tilde]

/-- Summed ergodic upper bound prior to applying Jensen's inequality on `g`, keeping the average
`(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (zTilde (k + 1))).toReal` explicit. -/
private lemma ergodic_telescoping_sum_g_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} (hfeas : A xStar + B zStar = c) (hzStar_top : g zStar ≠ ⊤)
    (μ : H₃) {N : ℕ} (hN : 0 < N) :
    f (ergodicAvg x N) - f xStar +
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (zTilde (k + 1))).toReal) -
          (g zStar).toReal +
        ⟪μ, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ ≤
      ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2 +
          ∑ k ∈ Finset.range N,
            ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ) /
        (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set φ : ℕ → ℝ :=
    fun k ↦ (1 / (2 * ρ)) * ‖lam k - μ‖ ^ 2 + (ρ / 2) * ‖B (z k - zStar)‖ ^ 2
  have hstep : ∀ k ∈ Finset.range N,
      f (x (k + 1)) - f xStar + (g (zTilde (k + 1))).toReal - (g zStar).toReal +
          ⟪μ, A (x (k + 1)) + B (zTilde (k + 1)) - c⟫_ℝ ≤
        (φ k - φ (k + 1)) +
          ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ := by
    intro k _
    have hvar := admm_step_variational_le hρ hf hg_conv hg_bot htraj hfeas hzStar_top μ k
    have hdamp : 0 ≤ (ρ / 2) * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by positivity
    dsimp only [φ]
    linarith
  have hsum := Finset.sum_le_sum hstep
  have hrhs : ∑ k ∈ Finset.range N,
      ((φ k - φ (k + 1)) +
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ) =
      (φ 0 - φ N) + ∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub']
  rw [hrhs] at hsum
  have hφN_nonneg : 0 ≤ φ N := by dsimp only [φ]; positivity
  have hsum_le : ∑ k ∈ Finset.range N,
      (f (x (k + 1)) - f xStar + (g (zTilde (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (zTilde (k + 1)) - c⟫_ℝ) ≤
      φ 0 + ∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ := by
    linarith
  have hf_jensen :
      f (ergodicAvg x N) ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (x (k + 1)) :=
    convexOn_eval_ergodicAvg hf hN fun _ _ ↦ Set.mem_univ _
  have hinner_avg : ⟪μ, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ =
      (N : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, ⟪μ, A (x (k + 1)) + B (zTilde (k + 1)) - c⟫_ℝ := by
    conv_lhs =>
      rw [map_ergodicAvg A, map_ergodicAvg B, ← ergodicAvg_const hN c, ← ergodicAvg_add,
        ← ergodicAvg_sub, ergodicAvg_def, real_inner_smul_right, inner_sum]
  have hconst_avg : ∀ a : ℝ, (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, a = a := fun a ↦ by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul]
  have havg_lhs : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (f (x (k + 1)) - f xStar + (g (zTilde (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (zTilde (k + 1)) - c⟫_ℝ) =
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (x (k + 1))) - f xStar +
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (zTilde (k + 1))).toReal) -
          (g zStar).toReal +
        ⟪μ, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, hconst_avg,
      hinner_avg]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  rw [havg_lhs] at hmul
  dsimp only [φ] at hmul
  rw [div_eq_inv_mul]
  linarith

/-- **Ergodic ADMM telescoping bound**: for every `0 < N`, any feasible reference `(xStar, zStar)`
with `g zStar ≠ ⊤`, and any dual multiplier `μ : H₃`, the ergodic averages `ergodicAvg x N`
and `ergodicAvg zTilde N` satisfy the $1/N$-telescoped variational inequality. -/
theorem ergodic_telescoping_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} (hfeas : A xStar + B zStar = c) (hzStar_top : g zStar ≠ ⊤)
    (μ : H₃) {N : ℕ} (hN : 0 < N) :
    f (ergodicAvg x N) - f xStar + (g (ergodicAvg zTilde N)).toReal - (g zStar).toReal +
        ⟪μ, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ ≤
      ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2 +
          ∑ k ∈ Finset.range N,
            ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ) /
        (N : ℝ) := by
  have hg_jensen : (g (ergodicAvg zTilde N)).toReal ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (zTilde (k + 1))).toReal :=
    convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hg_conv hg_bot) hN
      fun k _ ↦ htraj.zTilde_ne_top hzStar_top k
  have hsum := ergodic_telescoping_sum_g_le hρ hf hg_conv hg_bot htraj hfeas hzStar_top μ hN
  linarith

end Telescoping

/-! ### Exact and inexact ergodic convergence rates -/

section ConvergenceRates

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Real saddle-point nonnegativity of the Lagrangian gap at any `(xBar, zBar)` with
`g zBar ≠ ⊤`. -/
private lemma lagrangian_gap_nonneg_of_saddle {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    (xBar : H₁) {zBar : H₂} (hzBar_top : g zBar ≠ ⊤) :
    0 ≤ f xBar + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
      (f xStar + (g zStar).toReal) := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hle := (isAdmmSaddlePoint_iff.mp hsad).2 xBar zBar
  rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def,
    ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
    ← EReal.coe_toReal hzBar_top (hg_bot zBar)] at hle
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- Unified derivation of Lagrangian gap, primal residual, and objective gap bounds from a
dual-ball variational upper bound around `lamStar`. -/
private lemma saddle_ergodic_bounds_of_dual_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    {xBar : H₁} {zBar : H₂} (hzBar_top : g zBar ≠ ⊤) {K₀ K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (h_at_star : f xBar - f xStar + (g zBar).toReal - (g zStar).toReal +
      ⟪lamStar, A xBar + B zBar - c⟫_ℝ ≤ K₀)
    (h_ball : ∀ μ : H₃, ‖μ - lamStar‖ ≤ 1 →
      f xBar - f xStar + (g zBar).toReal - (g zStar).toReal +
        ⟪μ, A xBar + B zBar - c⟫_ℝ ≤ K₁) :
    (0 ≤ f xBar + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
        (f xStar + (g zStar).toReal) ∧
      f xBar + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
        (f xStar + (g zStar).toReal) ≤ K₀) ∧
    ‖A xBar + B zBar - c‖ ≤ K₁ ∧
    |f xBar + (g zBar).toReal - f xStar - (g zStar).toReal| ≤ K₀ + ‖lamStar‖ * K₁ := by
  set rBar : H₃ := A xBar + B zBar - c
  have hnonneg := lagrangian_gap_nonneg_of_saddle hg_bot hg_dom hsad xBar hzBar_top
  have hupper : f xBar + (g zBar).toReal + ⟪lamStar, rBar⟫_ℝ -
      (f xStar + (g zStar).toReal) ≤ K₀ := by
    dsimp only [rBar]; linarith
  have hK₀ : 0 ≤ K₀ := hnonneg.trans hupper
  have hres : ‖rBar‖ ≤ K₁ := by
    by_cases hr : rBar = 0
    · simpa [hr] using hK₁
    · have hr_pos : 0 < ‖rBar‖ := norm_pos_iff.mpr hr
      set μ : H₃ := lamStar + ‖rBar‖⁻¹ • rBar
      have hμ_diff : μ - lamStar = ‖rBar‖⁻¹ • rBar := by dsimp only [μ]; abel
      have hμ_norm : ‖μ - lamStar‖ ≤ 1 := by
        rw [hμ_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      have hμ_inner : ⟪μ, rBar⟫_ℝ = ⟪lamStar, rBar⟫_ℝ + ‖rBar‖ := by
        dsimp only [μ]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ hr_pos.ne']
      have hb := h_ball μ hμ_norm
      rw [hμ_inner] at hb
      linarith
  have hcs1 : -⟪lamStar, rBar⟫_ℝ ≤ ‖lamStar‖ * ‖rBar‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm lamStar rBar)
  have hcs2 : ⟪lamStar, rBar⟫_ℝ ≤ ‖lamStar‖ * ‖rBar‖ :=
    real_inner_le_norm lamStar rBar
  have hmul : ‖lamStar‖ * ‖rBar‖ ≤ ‖lamStar‖ * K₁ :=
    mul_le_mul_of_nonneg_left hres (norm_nonneg lamStar)
  exact ⟨⟨hnonneg, hupper⟩, hres, abs_le.mpr ⟨by linarith, by linarith⟩⟩

omit [InnerProductSpace ℝ H₃] in
private lemma norm_sub_sq_le_add_one_sq {lam₀ lamStar μ : H₃}
    (hμ : ‖μ - lamStar‖ ≤ 1) :
    ‖lam₀ - μ‖ ^ 2 ≤ (‖lam₀ - lamStar‖ + 1) ^ 2 := by
  have htri : ‖lam₀ - μ‖ ≤ ‖lam₀ - lamStar‖ + 1 := by
    calc ‖lam₀ - μ‖ = ‖(lam₀ - lamStar) - (μ - lamStar)‖ := by congr 1; abel
      _ ≤ ‖lam₀ - lamStar‖ + ‖μ - lamStar‖ := norm_sub_le _ _
      _ ≤ ‖lam₀ - lamStar‖ + 1 := by linarith
  nlinarith [norm_nonneg (lam₀ - μ), norm_nonneg (lam₀ - lamStar)]

/-- Perturbation inner-product decomposition and norm bound along an inexact ADMM step. -/
private lemma inexact_err_inner_le (B : H₂ →L[ℝ] H₃) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {zTilde z e : H₂} (zStar : H₂) (hz : z = zTilde + e) (lamNext lamStar μ : H₃) :
    ⟪lamNext - μ + ρ • B (zTilde - zStar), B e⟫_ℝ ≤
      (‖lamNext - lamStar‖ + ρ * ‖B (z - zStar)‖ + ‖μ - lamStar‖) * ‖B e‖ := by
  have hsplit : lamNext - μ + ρ • B (zTilde - zStar) =
      ((lamNext - lamStar) - (μ - lamStar) + ρ • B (z - zStar)) - ρ • B e := by
    rw [hz, show zTilde + e - zStar = (zTilde - zStar) + e by abel, map_add, smul_add]
    abel
  rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ ρ * ‖B e‖ ^ 2 := by positivity
  have hcs := real_inner_le_norm ((lamNext - lamStar) - (μ - lamStar) + ρ • B (z - zStar)) (B e)
  have htri : ‖(lamNext - lamStar) - (μ - lamStar) + ρ • B (z - zStar)‖ ≤
      ‖lamNext - lamStar‖ + ρ * ‖B (z - zStar)‖ + ‖μ - lamStar‖ := by
    calc ‖(lamNext - lamStar) - (μ - lamStar) + ρ • B (z - zStar)‖
        ≤ ‖(lamNext - lamStar) - (μ - lamStar)‖ +
            ‖ρ • B (z - zStar)‖ := norm_add_le _ _
      _ ≤ ‖lamNext - lamStar‖ + ‖μ - lamStar‖ + ρ * ‖B (z - zStar)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
          linarith [norm_sub_le (lamNext - lamStar) (μ - lamStar)]
      _ = ‖lamNext - lamStar‖ + ρ * ‖B (z - zStar)‖ + ‖μ - lamStar‖ := by ring
  nlinarith [norm_nonneg (B e)]

/-- **Ergodic $O(1/N)$ convergence rate of exact ADMM**: when `∀ k, e (k + 1) = 0` and
`(xStar, zStar, lamStar)` is a saddle point of `admmLagrangian`, for every `0 < N` the ergodic
averages `(ergodicAvg x N, ergodicAvg z N)` satisfy $O(1/N)$ bounds in Lagrangian optimality gap,
primal feasibility residual, and objective value gap. -/
theorem exact_admm_ergodic_rate {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let gap : ℝ :=
      f (ergodicAvg x N) + (g (ergodicAvg z N)).toReal +
        ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ -
        (f xStar + (g zStar).toReal)
    g (ergodicAvg z N) ≠ ⊤ ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      ‖A (ergodicAvg x N) + B (ergodicAvg z N) - c‖ ≤ D₀Plus / (N : ℝ) ∧
      |f (ergodicAvg x N) + (g (ergodicAvg z N)).toReal - f xStar - (g zStar).toReal| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hz_eq := htraj.ergodicAvg_z_eq_of_zero_err he N
  have hz_top : g (ergodicAvg z N) ≠ ⊤ := by
    rw [hz_eq]
    exact htraj.ergodicAvg_zTilde_ne_top hg_conv hpf.2.2.2.1 hN
  set D₀ : ℝ :=
    (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  have hD₀Plus_nonneg : 0 ≤ D₀Plus / (N : ℝ) := by
    dsimp only [D₀Plus]; positivity
  have htele : ∀ μ : H₃,
      f (ergodicAvg x N) - f xStar + (g (ergodicAvg z N)).toReal - (g zStar).toReal +
          ⟪μ, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ ≤
        ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 +
            (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := by
    intro μ
    rw [hz_eq]
    have ht := ergodic_telescoping_le hρ hf hg_conv hg_bot htraj hpf.2.2.2.2 hpf.2.2.2.1 μ hN
    have herr : ∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [he k, map_zero, inner_zero_right]
    rw [herr, add_zero] at ht
    exact ht
  have hbnds :=
    saddle_ergodic_bounds_of_dual_le hg_bot ⟨z₀, hz₀⟩ hsad hz_top hD₀Plus_nonneg
    (htele lamStar) fun μ hμ ↦ (htele μ).trans <| by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have hsq := norm_sub_sq_le_add_one_sq (lam₀ := lam 0) hμ
      have hcoeff : 0 ≤ 1 / (2 * ρ) := by positivity
      dsimp only [D₀Plus]
      nlinarith
  refine ⟨hz_top, hbnds.1, hbnds.2.1, hbnds.2.2.trans_eq ?_⟩
  ring

/-- `EReal` `admmLagrangian` form of the exact ADMM ergodic optimality bound:
`admmLagrangian ... xStar zStar lamStar ≤ admmLagrangian ... (ergodicAvg x N) (ergodicAvg z N)
lamStar ≤ admmLagrangian ... xStar zStar lamStar + D₀ / N`. -/
theorem exact_admm_admmLagrangian_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    admmLagrangian (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar ≤
        admmLagrangian (fun u ↦ (f u : EReal)) g A B c
          (ergodicAvg x N) (ergodicAvg z N) lamStar ∧
      admmLagrangian (fun u ↦ (f u : EReal)) g A B c (ergodicAvg x N) (ergodicAvg z N) lamStar ≤
        admmLagrangian (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar +
          ((D₀ / (N : ℝ) : ℝ) : EReal) := by
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hrate := exact_admm_ergodic_rate hρ hf hg_conv hg_bot ⟨z₀, hz₀⟩ htraj he hsad hN
  refine ⟨(isAdmmSaddlePoint_iff.mp hsad).2 _ _, ?_⟩
  rw [admmLagrangian_def, admmLagrangian_of_feasible _ _ hpf.2.2.2.2,
    ← EReal.coe_toReal hrate.1 (hg_bot _), ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hrate.2.1.2]

/-- **Bounded-inexactness ergodic ADMM rate**: when `‖B (e (k + 1))‖ ≤ ε` and
`‖lam (k + 1) - lamStar‖ + ρ * ‖B (z (k + 1) - zStar)‖ ≤ R` along a trajectory
with `0 ≤ ε` and `0 ≤ R`, for every `0 < N` the ergodic averages `(ergodicAvg x N,
ergodicAvg zTilde N)` achieve $O(1/N) + O(ε)$ bounds in Lagrangian gap, primal residual, and
objective value gap. -/
theorem inexact_admm_bounded_rate {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (herr : ∀ k, ‖B (e (k + 1))‖ ≤ ε)
    (hbdd : ∀ k, ‖lam (k + 1) - lamStar‖ + ρ * ‖B (z (k + 1) - zStar)‖ ≤ R)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let gap : ℝ :=
      f (ergodicAvg x N) + (g (ergodicAvg zTilde N)).toReal +
        ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ -
        (f xStar + (g zStar).toReal)
    g (ergodicAvg zTilde N) ≠ ⊤ ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ) + R * ε) ∧
      ‖A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c‖ ≤
        D₀Plus / (N : ℝ) + (R + 1) * ε ∧
      |f (ergodicAvg x N) + (g (ergodicAvg zTilde N)).toReal - f xStar - (g zStar).toReal| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) + (R + ‖lamStar‖ * (R + 1)) * ε := by
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hz_top := htraj.ergodicAvg_zTilde_ne_top hg_conv hpf.2.2.2.1 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set D₀ : ℝ :=
    (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  have hK₁_nonneg : 0 ≤ D₀Plus / (N : ℝ) + (R + 1) * ε := by
    dsimp only [D₀Plus]; positivity
  have htele : ∀ μ : H₃,
      f (ergodicAvg x N) - f xStar + (g (ergodicAvg zTilde N)).toReal - (g zStar).toReal +
          ⟪μ, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ ≤
        ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) +
          (R + ‖μ - lamStar‖) * ε := by
    intro μ
    have ht := ergodic_telescoping_le hρ hf hg_conv hg_bot htraj hpf.2.2.2.2 hpf.2.2.2.1 μ hN
    have herr_sum : ∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ ≤
        (N : ℝ) * ((R + ‖μ - lamStar‖) * ε) := by
      calc ∑ k ∈ Finset.range N,
            ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ
          ≤ ∑ _k ∈ Finset.range N, (R + ‖μ - lamStar‖) * ε := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := inexact_err_inner_le B hρ.le zStar (htraj.z_succ_eq k) (lam (k + 1))
              lamStar μ
            have h2 :
                (‖lam (k + 1) - lamStar‖ +
                  ρ * ‖B (z (k + 1) - zStar)‖ + ‖μ - lamStar‖) *
                  ‖B (e (k + 1))‖ ≤ (R + ‖μ - lamStar‖) * ε :=
              mul_le_mul (by linarith [hbdd k]) (herr k) (norm_nonneg _)
                (by positivity)
            exact h1.trans h2
        _ = (N : ℝ) * ((R + ‖μ - lamStar‖) * ε) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine ht.trans ?_
    rw [add_div]
    have herr_div : (∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar),
          B (e (k + 1))⟫_ℝ) / (N : ℝ) ≤
        (R + ‖μ - lamStar‖) * ε := by
      rw [div_le_iff₀ hN_pos]
      linarith
    linarith
  have h_star : f (ergodicAvg x N) - f xStar + (g (ergodicAvg zTilde N)).toReal - (g zStar).toReal +
      ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ ≤
      D₀ / (N : ℝ) + R * ε := by
    simpa [D₀] using htele lamStar
  have hbnds := saddle_ergodic_bounds_of_dual_le hg_bot ⟨z₀, hz₀⟩ hsad hz_top hK₁_nonneg
    h_star fun μ hμ ↦ (htele μ).trans <| by
      have hsq := norm_sub_sq_le_add_one_sq (lam₀ := lam 0) hμ
      have hcoeff : 0 ≤ 1 / (2 * ρ) := by positivity
      have hdiv :
          ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 +
            (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) ≤
            D₀Plus / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        dsimp only [D₀Plus]; nlinarith
      have herr_μ : (R + ‖μ - lamStar‖) * ε ≤ (R + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε
      linarith
  refine ⟨hz_top, hbnds.1, hbnds.2.1, hbnds.2.2.trans_eq ?_⟩
  ring

/-- **Actual-iterate Lagrangian gap bound under bounded inexactness**: whenever `g` does not
increase from `zTilde (k + 1)` to `z (k + 1)` (for instance, when `g` is the characteristic
indicator of a convex constraint set containing the inexact projections `z (k + 1)`), the ergodic
average `ergodicAvg z N` lies in the effective domain of `g` and its Lagrangian optimality gap is
bounded by `D₀ / N + (R + ‖lamStar‖) * ε`. -/
theorem inexact_admm_actual_lagrangian_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (hgz_le : ∀ k, g (z (k + 1)) ≤ g (zTilde (k + 1)))
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    {ε R : ℝ} (hR : 0 ≤ R)
    (herr : ∀ k, ‖B (e (k + 1))‖ ≤ ε)
    (hbdd : ∀ k, ‖lam (k + 1) - lamStar‖ + ρ * ‖B (z (k + 1) - zStar)‖ ≤ R)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    g (ergodicAvg z N) ≠ ⊤ ∧
      0 ≤ f (ergodicAvg x N) + (g (ergodicAvg z N)).toReal +
          ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ -
          (f xStar + (g zStar).toReal) ∧
      f (ergodicAvg x N) + (g (ergodicAvg z N)).toReal +
          ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ -
          (f xStar + (g zStar).toReal) ≤
        D₀ / (N : ℝ) + (R + ‖lamStar‖) * ε := by
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hz_k_top : ∀ k, g (z (k + 1)) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top (htraj.zTilde_ne_top hpf.2.2.2.1 k) (hgz_le k)
  have hz_avg_top : g (ergodicAvg z N) ≠ ⊤ :=
    ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hg_conv) hN fun k _ ↦ hz_k_top k
  have hnonneg :=
    lagrangian_gap_nonneg_of_saddle hg_bot ⟨z₀, hz₀⟩ hsad (ergodicAvg x N) hz_avg_top
  have hg_jensen_z : (g (ergodicAvg z N)).toReal ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (z (k + 1))).toReal :=
    convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hg_conv hg_bot) hN fun k _ ↦ hz_k_top k
  have hg_sum_le : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (z (k + 1))).toReal ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (zTilde (k + 1))).toReal := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.mpr hN_pos.le)
    exact EReal.toReal_le_toReal (hgz_le k) (hg_bot _) (htraj.zTilde_ne_top hpf.2.2.2.1 k)
  have hsum_tilde := ergodic_telescoping_sum_g_le hρ hf hg_conv hg_bot htraj
    hpf.2.2.2.2 hpf.2.2.2.1 lamStar hN
  have herr_sum : ∑ k ∈ Finset.range N,
      ⟪lam (k + 1) - lamStar + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ ≤
      (N : ℝ) * (R * ε) := by
    calc ∑ k ∈ Finset.range N,
          ⟪lam (k + 1) - lamStar + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ
        ≤ ∑ _k ∈ Finset.range N, R * ε := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := inexact_err_inner_le B hρ.le zStar (htraj.z_succ_eq k) (lam (k + 1))
            lamStar lamStar
          rw [sub_self, norm_zero, add_zero] at h1
          exact h1.trans (mul_le_mul (hbdd k) (herr k) (norm_nonneg _) hR)
      _ = (N : ℝ) * (R * ε) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hz_avg_split : ergodicAvg z N = ergodicAvg zTilde N + ergodicAvg e N := by
    rw [← ergodicAvg_add]
    exact ergodicAvg_congr fun k _ ↦ htraj.z_succ_eq k
  have hBe_norm : ‖B (ergodicAvg e N)‖ ≤ ε := by
    rw [map_ergodicAvg B, ergodicAvg_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, B (e (k + 1))‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖B (e (k + 1))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, ε :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ herr k) (inv_nonneg.mpr hN_pos.le)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hinner_shift : ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ =
      ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ +
        ⟪lamStar, B (ergodicAvg e N)⟫_ℝ := by
    rw [hz_avg_split, map_add,
      show A (ergodicAvg x N) + (B (ergodicAvg zTilde N) + B (ergodicAvg e N)) - c =
        (A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c) + B (ergodicAvg e N) by abel,
      inner_add_right]
  have hinner_err : ⟪lamStar, B (ergodicAvg e N)⟫_ℝ ≤ ‖lamStar‖ * ε :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBe_norm (norm_nonneg _))
  set D₀ : ℝ :=
    (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  have hdiv_bound : (D₀ + ∑ k ∈ Finset.range N,
      ⟪lam (k + 1) - lamStar + ρ • B (zTilde (k + 1) - zStar),
        B (e (k + 1))⟫_ℝ) / (N : ℝ) ≤
      D₀ / (N : ℝ) + R * ε := by
    rw [add_div]
    have herr_div : (∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - lamStar + ρ • B (zTilde (k + 1) - zStar),
          B (e (k + 1))⟫_ℝ) / (N : ℝ) ≤
        R * ε := by
      rw [div_le_iff₀ hN_pos]
      linarith
    linarith
  refine ⟨hz_avg_top, hnonneg, ?_⟩
  rw [hinner_shift]
  linarith [hg_jensen_z.trans hg_sum_le, hsum_tilde.trans hdiv_bound]

end ConvergenceRates

/-! ### Lyapunov boundedness and $O(1/N)$ rate under summable inexactness -/

section LyapunovEnergy

variable {H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Quadratic ADMM Lyapunov energy
`V(z, lam) = (1 / ρ) * ‖lam - lamStar‖ ^ 2 + ρ * ‖B (z - zStar)‖ ^ 2`. -/
@[expose] noncomputable def admmLyapunovEnergy (B : H₂ →L[ℝ] H₃) (ρ : ℝ)
    (zStar : H₂) (lamStar : H₃) (z : H₂) (lam : H₃) : ℝ :=
  (1 / ρ) * ‖lam - lamStar‖ ^ 2 + ρ * ‖B (z - zStar)‖ ^ 2

/-- Definitional unfolding of `ADMM.admmLyapunovEnergy`. -/
theorem admmLyapunovEnergy_def (B : H₂ →L[ℝ] H₃) (ρ : ℝ)
    (zStar : H₂) (lamStar : H₃) (z : H₂) (lam : H₃) :
    admmLyapunovEnergy B ρ zStar lamStar z lam =
      (1 / ρ) * ‖lam - lamStar‖ ^ 2 + ρ * ‖B (z - zStar)‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem admmLyapunovEnergy_self (B : H₂ →L[ℝ] H₃) (ρ : ℝ)
    (zStar : H₂) (lamStar : H₃) :
    admmLyapunovEnergy B ρ zStar lamStar zStar lamStar = 0 := by
  simp [admmLyapunovEnergy_def]

/-- Nonnegativity of `ADMM.admmLyapunovEnergy` when `0 ≤ ρ`. -/
theorem admmLyapunovEnergy_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (B : H₂ →L[ℝ] H₃)
    (zStar : H₂) (lamStar : H₃) (z : H₂) (lam : H₃) :
    0 ≤ admmLyapunovEnergy B ρ zStar lamStar z lam := by
  rw [admmLyapunovEnergy_def]
  positivity

/-- Cauchy--Schwarz bound comparing `‖lam - lamStar‖ + ρ * ‖B (z - zStar)‖` against
`√(2 * ρ) * √(admmLyapunovEnergy B ρ zStar lamStar z lam)` for `0 < ρ`. -/
theorem norm_add_mul_norm_le_sqrt_admmLyapunovEnergy {ρ : ℝ} (hρ : 0 < ρ)
    (B : H₂ →L[ℝ] H₃) (zStar : H₂) (lamStar : H₃) (z : H₂) (lam : H₃) :
    ‖lam - lamStar‖ + ρ * ‖B (z - zStar)‖ ≤
      √(2 * ρ) * √(admmLyapunovEnergy B ρ zStar lamStar z lam) := by
  set u : ℝ := ‖lam - lamStar‖
  set v : ℝ := ‖B (z - zStar)‖
  set V : ℝ := admmLyapunovEnergy B ρ zStar lamStar z lam
  have hV_nonneg : 0 ≤ V := admmLyapunovEnergy_nonneg hρ.le B zStar lamStar z lam
  have hrhs_nonneg : 0 ≤ √(2 * ρ) * √V := by positivity
  have hsq_rhs : (√(2 * ρ) * √V) ^ 2 = 2 * u ^ 2 + 2 * ρ ^ 2 * v ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hV_nonneg]
    dsimp only [V]
    rw [admmLyapunovEnergy_def]
    dsimp only [u, v]
    field_simp [hρ.ne']
  have hsq_le : (u + ρ * v) ^ 2 ≤ (√(2 * ρ) * √V) ^ 2 := by
    rw [hsq_rhs]
    nlinarith [sq_nonneg (u - ρ * v)]
  nlinarith [norm_nonneg (lam - lamStar), norm_nonneg (B (z - zStar))]

end LyapunovEnergy

section LyapunovSummable

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- **One-step square-root Lyapunov bound**: along an inexact ADMM trajectory at a saddle point
`(xStar, zStar, lamStar)` with `0 < ρ`,
`√V_{k + 1} ≤ √V_k + 2 * √(2 * ρ) * ‖B (e (k + 1))‖`. -/
theorem sqrt_admmLyapunovEnergy_succ_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    (k : ℕ) :
    √(admmLyapunovEnergy B ρ zStar lamStar (z (k + 1)) (lam (k + 1))) ≤
      √(admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)) +
        2 * √(2 * ρ) * ‖B (e (k + 1))‖ := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hz_top := htraj.zTilde_ne_top hpf.2.2.2.1 k
  have hnonneg := lagrangian_gap_nonneg_of_saddle hg_bot ⟨z₀, hz₀⟩ hsad (x (k + 1)) hz_top
  have hvar := admm_step_variational_le hρ hf hg_conv hg_bot htraj
    hpf.2.2.2.2 hpf.2.2.2.1 lamStar k
  have hdamp : 0 ≤ (ρ / 2) * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by positivity
  set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)
  set V₁ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z (k + 1)) (lam (k + 1))
  have hV₀_nonneg : 0 ≤ V₀ := admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z k) (lam k)
  have hV₁_nonneg : 0 ≤ V₁ :=
    admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z (k + 1)) (lam (k + 1))
  have hV_diff : (1 / (2 * ρ)) * (‖lam k - lamStar‖ ^ 2 - ‖lam (k + 1) - lamStar‖ ^ 2) +
      (ρ / 2) * (‖B (z k - zStar)‖ ^ 2 - ‖B (z (k + 1) - zStar)‖ ^ 2) =
      (1 / 2) * (V₀ - V₁) := by
    dsimp only [V₀, V₁]
    rw [admmLyapunovEnergy_def, admmLyapunovEnergy_def]
    ring
  have herr := inexact_err_inner_le B hρ.le zStar (htraj.z_succ_eq k) (lam (k + 1)) lamStar
    lamStar
  rw [sub_self, norm_zero, add_zero] at herr
  have hcs := norm_add_mul_norm_le_sqrt_admmLyapunovEnergy hρ B zStar lamStar
    (z (k + 1)) (lam (k + 1))
  have herr_sqrt :
      ⟪lam (k + 1) - lamStar + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ ≤
      (√(2 * ρ) * ‖B (e (k + 1))‖) * √V₁ := by
    have hmul :
        (‖lam (k + 1) - lamStar‖ + ρ * ‖B (z (k + 1) - zStar)‖) * ‖B (e (k + 1))‖ ≤
          (√(2 * ρ) * √V₁) * ‖B (e (k + 1))‖ :=
      mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    linarith [herr.trans hmul]
  set a₀ : ℝ := √V₀
  set a₁ : ℝ := √V₁
  set b : ℝ := √(2 * ρ) * ‖B (e (k + 1))‖
  have ha₀_nonneg : 0 ≤ a₀ := Real.sqrt_nonneg V₀
  have ha₁_nonneg : 0 ≤ a₁ := Real.sqrt_nonneg V₁
  have hb_nonneg : 0 ≤ b := by dsimp only [b]; positivity
  have hquad : a₁ ^ 2 ≤ a₀ ^ 2 + 2 * b * a₁ := by
    rw [Real.sq_sqrt hV₁_nonneg, Real.sq_sqrt hV₀_nonneg]
    rw [hV_diff] at hvar
    linarith
  have hsq_cmp : (a₁ - b) ^ 2 ≤ (a₀ + b) ^ 2 := by
    nlinarith [mul_nonneg ha₀_nonneg hb_nonneg]
  have hlin : a₁ - b ≤ a₀ + b := by
    nlinarith
  dsimp only [a₀, a₁, b] at hlin
  linarith

/-- Finite-horizon unrolling of `sqrt_admmLyapunovEnergy_succ_le`:
`√V_k ≤ √V_0 + 2 * √(2 * ρ) * ∑ j ∈ Finset.range k, ‖B (e (j + 1))‖`. -/
theorem sqrt_admmLyapunovEnergy_le_sum {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    (k : ℕ) :
    √(admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)) ≤
      √(admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)) +
        2 * √(2 * ρ) * ∑ j ∈ Finset.range k, ‖B (e (j + 1))‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := sqrt_admmLyapunovEnergy_succ_le hρ hf hg_conv hg_bot hg_dom htraj hsad k
      rw [Finset.sum_range_succ, mul_add]
      linarith

/-- **Lyapunov boundedness and full $O(1/N)$ ergodic convergence under summable inexactness**:
if `Summable (fun k ↦ ‖B (e (k + 1))‖)` with sum `S = ∑' k, ‖B (e (k + 1))‖`, then the
Lyapunov energy `V_k = admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)` satisfies `√V_k ≤ M`
and `‖lam k - lamStar‖ + ρ * ‖B (z k - zStar)‖ ≤ √(2 * ρ) * M` uniformly for all `k`,
and the ergodic averages achieve full $O(1/N)$ convergence in Lagrangian gap, primal residual, and
objective gap. -/
theorem summable_inexact_admm_rate {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    (hsum : Summable (fun k ↦ ‖B (e (k + 1))‖)) :
    let S : ℝ := ∑' k, ‖B (e (k + 1))‖
    let V : ℕ → ℝ := fun k ↦ admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)
    let M : ℝ := √(V 0) + 2 * √(2 * ρ) * S
    let D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    (∀ k : ℕ,
        √(V k) ≤ M ∧
          ‖lam k - lamStar‖ + ρ * ‖B (z k - zStar)‖ ≤ √(2 * ρ) * M) ∧
      (∀ {N : ℕ}, 0 < N →
        let gap : ℝ :=
          f (ergodicAvg x N) + (g (ergodicAvg zTilde N)).toReal +
            ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ -
            (f xStar + (g zStar).toReal)
        g (ergodicAvg zTilde N) ≠ ⊤ ∧
          (0 ≤ gap ∧ gap ≤ (D₀ + √(2 * ρ) * M * S) / (N : ℝ)) ∧
          ‖A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 1) * S) / (N : ℝ) ∧
          |f (ergodicAvg x N) + (g (ergodicAvg zTilde N)).toReal - f xStar - (g zStar).toReal| ≤
            (D₀ + √(2 * ρ) * M * S + ‖lamStar‖ * (D₀Plus + (√(2 * ρ) * M + 1) * S)) /
              (N : ℝ)) := by
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  set S : ℝ := ∑' k, ‖B (e (k + 1))‖
  set V : ℕ → ℝ := fun k ↦ admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)
  set M : ℝ := √(V 0) + 2 * √(2 * ρ) * S
  set D₀ : ℝ :=
    (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ norm_nonneg _
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hpart_sum : ∀ n : ℕ, ∑ j ∈ Finset.range n, ‖B (e (j + 1))‖ ≤ S := fun n ↦
    hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ norm_nonneg _
  have hunif : ∀ k : ℕ, √(V k) ≤ M ∧
      ‖lam k - lamStar‖ + ρ * ‖B (z k - zStar)‖ ≤ √(2 * ρ) * M := by
    intro k
    have hVk : √(V k) ≤ M := by
      have hunroll :=
        sqrt_admmLyapunovEnergy_le_sum hρ hf hg_conv hg_bot ⟨z₀, hz₀⟩ htraj hsad k
      have hmul :
          2 * √(2 * ρ) * ∑ j ∈ Finset.range k, ‖B (e (j + 1))‖ ≤ 2 * √(2 * ρ) * S :=
        mul_le_mul_of_nonneg_left (hpart_sum k) (by positivity)
      dsimp only [V, M] at hunroll ⊢
      linarith
    refine ⟨hVk, ?_⟩
    exact (norm_add_mul_norm_le_sqrt_admmLyapunovEnergy hρ B zStar lamStar (z k) (lam k)).trans
      (mul_le_mul_of_nonneg_left hVk (by positivity))
  refine ⟨hunif, fun {N} hN ↦ ?_⟩
  have hz_top := htraj.ergodicAvg_zTilde_ne_top hg_conv hpf.2.2.2.1 hN
  have hK₁_nonneg : 0 ≤ (D₀Plus + (√(2 * ρ) * M + 1) * S) / (N : ℝ) := by
    dsimp only [D₀Plus]; positivity
  have htele : ∀ μ : H₃,
      f (ergodicAvg x N) - f xStar + (g (ergodicAvg zTilde N)).toReal - (g zStar).toReal +
          ⟪μ, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ ≤
        ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2 +
            (√(2 * ρ) * M + ‖μ - lamStar‖) * S) / (N : ℝ) := by
    intro μ
    have ht := ergodic_telescoping_le hρ hf hg_conv hg_bot htraj hpf.2.2.2.2 hpf.2.2.2.1 μ hN
    refine ht.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
    have herr_sum : ∑ k ∈ Finset.range N,
        ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ ≤
        (√(2 * ρ) * M + ‖μ - lamStar‖) * S := by
      calc ∑ k ∈ Finset.range N,
            ⟪lam (k + 1) - μ + ρ • B (zTilde (k + 1) - zStar), B (e (k + 1))⟫_ℝ
          ≤ ∑ k ∈ Finset.range N,
              (√(2 * ρ) * M + ‖μ - lamStar‖) * ‖B (e (k + 1))‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := inexact_err_inner_le B hρ.le zStar (htraj.z_succ_eq k) (lam (k + 1))
              lamStar μ
            have h2 := (hunif (k + 1)).2
            exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ = (√(2 * ρ) * M + ‖μ - lamStar‖) *
              ∑ k ∈ Finset.range N, ‖B (e (k + 1))‖ := by
            rw [← Finset.mul_sum]
        _ ≤ (√(2 * ρ) * M + ‖μ - lamStar‖) * S :=
            mul_le_mul_of_nonneg_left (hpart_sum N) (by positivity)
    linarith
  have h_star : f (ergodicAvg x N) - f xStar + (g (ergodicAvg zTilde N)).toReal - (g zStar).toReal +
      ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg zTilde N) - c⟫_ℝ ≤
      (D₀ + √(2 * ρ) * M * S) / (N : ℝ) := by
    simpa [D₀] using htele lamStar
  have hbnds := saddle_ergodic_bounds_of_dual_le hg_bot ⟨z₀, hz₀⟩ hsad hz_top hK₁_nonneg
    h_star fun μ hμ ↦ (htele μ).trans <| by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have hsq := norm_sub_sq_le_add_one_sq (lam₀ := lam 0) hμ
      have hcoeff : 0 ≤ 1 / (2 * ρ) := by positivity
      have herr_μ : (√(2 * ρ) * M + ‖μ - lamStar‖) * S ≤ (√(2 * ρ) * M + 1) * S :=
        mul_le_mul_of_nonneg_right (by linarith) hS_nonneg
      dsimp only [D₀Plus]
      nlinarith
  refine ⟨hz_top, hbnds.1, hbnds.2.1, hbnds.2.2.trans_eq ?_⟩
  ring

end LyapunovSummable

/-! ### Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Infinite-horizon exact ADMM trajectory witness on any complete real inner product space `H` for
`f u = ‖u‖ ^ 2`, `g = VariationalAnalysis.charIndicator C` (nonempty closed convex `C : Set H`),
`A = id`, `B = -id`, `c = 0`, and `ρ = 1`. -/
theorem exists_hilbert_exact_admm_traj (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (z₀ lam₀ : H) :
    ∃ (x z : ℕ → H) (lam : ℕ → H),
      z 0 = z₀ ∧ lam 0 = lam₀ ∧
      IsInexactAdmmTraj (fun u : H ↦ ‖u‖ ^ 2) (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 1
        x z z (fun _ ↦ 0) lam := by
  let stepX : H × H → H := fun p ↦ (1 / 3 : ℝ) • (p.1 - p.2)
  let stepZ : H × H → H := fun p ↦ Metric.nearestPointProj C (stepX p + p.2)
  let step : H × H → H × H := fun p ↦
    (stepZ p, admmDualUpdate (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 1
      (stepX p) (stepZ p) p.2)
  let state : ℕ → H × H := fun k ↦ step^[k] (z₀, lam₀)
  let x : ℕ → H := fun k ↦ match k with | 0 => 0 | k + 1 => stepX (state k)
  let z : ℕ → H := fun k ↦ (state k).1
  let lam : ℕ → H := fun k ↦ (state k).2
  have hconv : ConvexOn ℝ Set.univ (fun u : H ↦ ‖u‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hle : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (a • u + b • v), mul_nonneg ha hb]
  refine ⟨x, z, lam, rfl, rfl, fun k ↦ ?_⟩
  have hstate_succ : state (k + 1) = step (state k) :=
    Function.iterate_succ_apply' step k (z₀, lam₀)
  have hz_succ : z (k + 1) = stepZ (state k) := congrArg Prod.fst hstate_succ
  have hlam_succ : lam (k + 1) =
      admmDualUpdate (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 1
        (x (k + 1)) (z (k + 1)) (lam k) := by
    rw [hz_succ]
    exact congrArg Prod.snd hstate_succ
  refine ⟨?_, ?_, hlam_succ⟩
  · rw [isAdmmXMin_iff_mem_hilbertSubdiff one_pos hconv, Optimization.mem_hilbertSubdiff_iff]
    intro y
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, neg_apply,
      sub_zero, one_smul]
    set zk := z k
    set lamk := lam k
    have hx_eq : x (k + 1) = (1 / 3 : ℝ) • (zk - lamk) := rfl
    rw [hx_eq]
    have hgrad : -lamk - ((1 / 3 : ℝ) • (zk - lamk) + -zk) =
        (2 : ℝ) • ((1 / 3 : ℝ) • (zk - lamk)) := by
      module
    rw [hgrad]
    set xk := (1 / 3 : ℝ) • (zk - lamk)
    have hsq :
        ‖y‖ ^ 2 - ‖xk‖ ^ 2 - ⟪(2 : ℝ) • xk, y - xk⟫_ℝ = ‖y - xk‖ ^ 2 := by
      rw [real_inner_smul_left, inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq,
        real_inner_comm xk y]
      ring
    linarith [sq_nonneg ‖y - xk‖]
  · rw [isInexactZUpdate_zero_err]
    refine ⟨?_, rfl⟩
    rw [isAdmmZMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv one_pos]
    simp only [ContinuousLinearMap.id_apply, inv_one, one_smul]
    exact hz_succ

/- Concrete infinite-horizon exact ADMM trajectory on `ℝ` for `f t = t ^ 2` and
`g = VariationalAnalysis.charIndicator (Set.Ici 1)` starting from `(z₀, lam₀) = (0, 0)`. -/
example :
    let A := ContinuousLinearMap.id ℝ ℝ
    let B := -ContinuousLinearMap.id ℝ ℝ
    let g := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
    ∃ (x z lam : ℕ → ℝ),
      z 0 = 0 ∧ lam 0 = 0 ∧
      IsInexactAdmmTraj (fun t : ℝ ↦ t ^ 2) g A B 0 1 x z z (fun _ ↦ 0) lam ∧
      (1 / (2 * (1 : ℝ))) * ‖lam 0 - (-2 : ℝ)‖ ^ 2 +
        ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2 = 5 / 2 ∧
      ∀ {N : ℕ}, 0 < N →
        ‖A (ergodicAvg x N) + B (ergodicAvg z N) - 0‖ ≤ 5 / (N : ℝ) ∧
        |(ergodicAvg x N) ^ 2 + (g (ergodicAvg z N)).toReal - 1| ≤
          (25 / 2) / (N : ℝ) := by
  dsimp only
  have hfun : (fun t : ℝ ↦ t ^ 2) = fun u : ℝ ↦ ‖u‖ ^ 2 := by
    ext t; simp [Real.norm_eq_abs]
  obtain ⟨x, z, lam, hz0, hlam0, htraj⟩ := exists_hilbert_exact_admm_traj ℝ
    ⟨1, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici (convex_Ici 1) 0 0
  rw [← hfun] at htraj
  refine ⟨x, z, lam, hz0, hlam0, htraj, ?_, fun {N} hN ↦ ?_⟩
  · rw [hz0, hlam0]
    simp only [neg_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  · have hconv_f : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]⟩
    have hconv_g : Convex ℝ {p : ℝ × ℝ |
        VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) p.1 ≤ (p.2 : EReal)} := by
      have hepi : {p : ℝ × ℝ |
          VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) p.1 ≤ (p.2 : EReal)} =
          Set.Ici (1 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
        ext p
        rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici, Set.mem_Ici]
        by_cases hp : (1 : ℝ) ≤ p.1
        · have hp_mem : p.1 ∈ Set.Ici (1 : ℝ) := hp
          rw [VariationalAnalysis.charIndicator_of_mem hp_mem, EReal.coe_nonneg]
          exact ⟨fun h0 ↦ ⟨hp, h0⟩, fun h ↦ h.2⟩
        · have hp_nmem : p.1 ∉ Set.Ici (1 : ℝ) := hp
          rw [VariationalAnalysis.charIndicator_of_notMem hp_nmem]
          exact ⟨fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _),
            fun h ↦ absurd h.1 hp⟩
      rw [hepi]
      exact (convex_Ici 1).prod (convex_Ici 0)
    have hg_dom :
        ∃ z₀ : ℝ, VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) z₀ ≠ ⊤ :=
      ⟨1, by rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_Ici.mpr le_rfl)]; simp⟩
    have hrate := exact_admm_ergodic_rate one_pos hconv_f hconv_g
      (VariationalAnalysis.charIndicator_ne_bot _) hg_dom htraj (fun _ ↦ rfl)
      quadIci_isAdmmSaddlePoint hN
    have hg1 : (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) 1).toReal = 0 := by
      rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_Ici.mpr le_rfl), EReal.toReal_zero]
    have hD0 : (1 / (2 * (1 : ℝ))) * ‖lam 0 - (-2 : ℝ)‖ ^ 2 +
        ((1 : ℝ) / 2) * ‖(-ContinuousLinearMap.id ℝ ℝ) (z 0 - 1)‖ ^ 2 = 5 / 2 := by
      rw [hz0, hlam0]
      simp only [neg_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
      norm_num
    have hD0Plus : (1 / (2 * (1 : ℝ))) * (‖lam 0 - (-2 : ℝ)‖ + 1) ^ 2 +
        ((1 : ℝ) / 2) * ‖(-ContinuousLinearMap.id ℝ ℝ) (z 0 - 1)‖ ^ 2 = 5 := by
      rw [hz0, hlam0]
      simp only [neg_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
      norm_num
    have hlamStar_norm : ‖(-2 : ℝ)‖ = 2 := by norm_num
    refine ⟨hrate.2.2.1.trans_eq (by rw [hD0Plus]), ?_⟩
    have hobj := hrate.2.2.2
    rw [hg1, sub_zero, one_pow, hD0, hD0Plus, hlamStar_norm] at hobj
    exact hobj.trans_eq (by norm_num)

/- Sharpness of the inexact error floor and summability hypothesis on `ℝ` with `f = 0`,
`g = 0`, `A = id`, `B = -id`, `c = 0`, `ρ = 1`, and constant perturbation `e (k + 1) = ε`. -/
example {ε : ℝ} (hε : 0 < ε) :
    let A := ContinuousLinearMap.id ℝ ℝ
    let B := -ContinuousLinearMap.id ℝ ℝ
    let x : ℕ → ℝ := fun k ↦ (k : ℝ) * ε
    let zTilde : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k + 1 => (k : ℝ) * ε
    let z : ℕ → ℝ := fun k ↦ (k : ℝ) * ε
    let e : ℕ → ℝ := fun _ ↦ ε
    let lam : ℕ → ℝ := fun _ ↦ -ε
    z 0 = 0 ∧ lam 0 = -ε ∧ (∀ k, e (k + 1) = ε) ∧
      IsAdmmSaddlePoint (fun _ : ℝ ↦ (0 : EReal)) (fun _ : ℝ ↦ (0 : EReal)) A B 0 0 0 0 ∧
      IsInexactAdmmTraj (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ (0 : EReal))
        A B 0 1 x zTilde z e lam ∧
      (∀ {N : ℕ}, 0 < N → ‖A (ergodicAvg x N) + B (ergodicAvg zTilde N) - 0‖ = ε) ∧
      (∀ k : ℕ, ‖B (z k - 0)‖ = (k : ℝ) * ε) := by
  dsimp only
  refine ⟨by simp, rfl, fun _ ↦ rfl, ?_, ?_, fun {N} hN ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨fun lam ↦ by simp [admmLagrangian_def], fun u w ↦ by simp [admmLagrangian_def]⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [isAdmmXMin_iff]
      intro y
      simp only [zero_add, ContinuousLinearMap.id_apply, neg_apply, sub_zero,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg (y - ((k : ℝ) + 1) * ε)]
    · rw [isInexactZUpdate_iff, isAdmmZMin_iff]
      refine ⟨fun w ↦ ?_, ?_⟩
      · simp only [zero_add, EReal.coe_le_coe_iff, ContinuousLinearMap.id_apply, neg_apply,
          sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
          Nat.cast_add, Nat.cast_one]
        nlinarith [sq_nonneg (w - (k : ℝ) * ε)]
      · push_cast; ring
    · rw [admmDualUpdate_def]
      simp
  · have hdiff : ergodicAvg (fun k : ℕ ↦ (k : ℝ) * ε) N -
        ergodicAvg (fun k : ℕ ↦ match k with | 0 => 0 | k + 1 => (k : ℝ) * ε) N = ε := by
      rw [← ergodicAvg_sub]
      have hcongr : ergodicAvg (fun k : ℕ ↦ (k : ℝ) * ε -
          match k with | 0 => 0 | k + 1 => (k : ℝ) * ε) N =
          ergodicAvg (fun _ : ℕ ↦ ε) N := by
        refine ergodicAvg_congr fun k _ ↦ ?_
        push_cast; ring
      rw [hcongr, ergodicAvg_const hN]
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg, hdiff,
      Real.norm_eq_abs, abs_of_pos hε]
  · simp only [sub_zero, neg_apply, ContinuousLinearMap.id_apply, norm_neg,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hε.le)]

end Witnesses

end ADMM
