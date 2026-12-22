/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.VectorField

/-!
# Lie Brackets, Adjoint Pairing, Byrnes–Isidori Normal Form, and Zero Dynamics

Normal-form differential-geometric theory for single-input single-output (SISO) control-affine
systems $\dot{x} = f(x) + g(x) u$, $y = h(x)$ on real normed vector spaces, complementing
`PaperLib.Optimization.FeedbackLinearization.Basic` and
`PaperLib.Optimization.FeedbackLinearization.Brunovsky`:

1. **Lie brackets and commutator identity (`Dynamics.lieBracket`)**:
   $[X, Y](x) := DY(x)[X(x)] - DX(x)[Y(x)]$, skew-symmetry, regularity propagation on open sets
   (`Dynamics.contDiffOn_lieBracket`), and the commutator identity
   $L_X(L_Y \varphi) - L_Y(L_X \varphi) = L_{[X, Y]} \varphi$
   (`Dynamics.lieDeriv_lieBracket_eq`).
2. **Iterated adjoint vector fields and the Adjoint Pairing Lemma (`Dynamics.adIterated`)**:
   $\mathrm{ad}_f^0 g = g$, $\mathrm{ad}_f^{m+1} g = [f, \mathrm{ad}_f^m g]$, open-set regularity
   propagation (`Dynamics.contDiffOn_adIterated`), and the triangular pairing identities
   $L_{\mathrm{ad}_f^m g}(L_f^i h) = 0$ for $m + i < r - 1$
   (`Dynamics.lieDeriv_adIterated_iteratedLieDeriv_eq_zero`) and
   $L_{\mathrm{ad}_f^m g}(L_f^i h) = (-1)^m L_g L_f^{r-1} h$ for $m + i = r - 1$
   (`Dynamics.lieDeriv_adIterated_iteratedLieDeriv_eq_decoupling`).
3. **Linear independence of output differentials and relative degree bound**:
   at every $x \in U$, the covectors $\{D(L_f^i h)(x)\}_{0 \le i < r}$ are linearly independent
   over $\mathbb{R}$ (`Dynamics.linearIndependent_fderiv_iteratedLieDeriv`), forcing
   $r \le \dim_{\mathbb{R}} E$ whenever $E$ is finite-dimensional and $U$ is nonempty
   (`Dynamics.relDeg_le_finrank`).
4. **Byrnes–Isidori normal form, diffeomorphism equivalence, and zero dynamics**:
   inverse-chain cancellation for $C^n$ open-set diffeomorphisms ($n \ge 1$)
   (`Dynamics.fderiv_comp_diffeomorph_symm`, `Dynamics.fderiv_diffeomorph_comp_symm`), forward
   pushforward and converse pullback of trajectories between $\dot{x} = f(x) + g(x)u$ and the
   Byrnes–Isidori normal form $(\dot{\eta}, \dot{z})$
   (`Dynamics.hasDerivAt_normalForm_of_diffeomorph`,
   `Dynamics.hasDerivAt_of_normalForm_diffeomorph`,
   `Dynamics.hasDerivAt_iff_normalForm_diffeomorph`), normal-form decoupling under
   `feedbackLinearizingInput` (`Dynamics.hasDerivAt_normalForm_feedbackLinearizing`), and
   output-zeroing zero-dynamics invariance (`Dynamics.hasDerivAt_zero_of_zeroDynamics`,
   `Dynamics.isConst_of_zeroDynamics`).
5. **Concrete internal-stability separation witnesses on `Fin 2 → ℝ`**:
   a nonminimum-phase witness ($\dot{\eta} = \eta + z_0$, $\dot{z}_0 = u$, $y = z_0$) whose
   zero-output trajectory maintains $y(t) \equiv 0$ while $|\eta(t)| = |\eta_0| e^t \to +\infty$
   for $\eta_0 \neq 0$, contrasted with a minimum-phase witness ($\dot{\eta} = -\eta + z_0$,
   $\dot{z}_0 = u$, $y = z_0$) where $\eta(t) = \eta_0 e^{-t} \to 0$.

## Main declarations

* `Dynamics.lieBracket`, `Dynamics.lieBracket_def`, `Dynamics.lieBracket_self`,
  `Dynamics.lieBracket_skew`, `Dynamics.lieBracket_zero_left`, `Dynamics.lieBracket_zero_right`,
  `Dynamics.contDiffOn_lieBracket`, `Dynamics.lieDeriv_lieBracket_eq`.
* `Dynamics.adIterated`, `Dynamics.adIterated_def`, `Dynamics.adIterated_zero`,
  `Dynamics.adIterated_succ`, `Dynamics.adIterated_one`, `Dynamics.contDiffOn_adIterated`,
  `Dynamics.lieDeriv_adIterated_iteratedLieDeriv_eq_zero`,
  `Dynamics.lieDeriv_adIterated_iteratedLieDeriv_eq_decoupling`.
* `Dynamics.linearIndependent_fderiv_iteratedLieDeriv`, `Dynamics.relDeg_le_finrank`.
* `Dynamics.contDiffAt_of_diffeomorph`, `Dynamics.differentiableAt_of_diffeomorph`,
  `Dynamics.fderiv_comp_diffeomorph_symm`, `Dynamics.fderiv_diffeomorph_comp_symm`,
  `Dynamics.differentiableAt_normalForm_of_diffeomorph`,
  `Dynamics.hasDerivAt_normalForm_of_differentiableAt`,
  `Dynamics.hasDerivAt_normalForm_of_diffeomorph`,
  `Dynamics.hasDerivAt_of_normalForm_diffeomorph`,
  `Dynamics.hasDerivAt_iff_normalForm_diffeomorph`,
  `Dynamics.hasDerivAt_normalForm_feedbackLinearizing`,
  `Dynamics.hasDerivAt_normalForm_feedbackLinearizing_of_diffeomorph`,
  `Dynamics.hasDerivAt_zero_of_zeroDynamics`, `Dynamics.isConst_of_zeroDynamics`.
* `Dynamics.witnessNonminPhaseDrift`, `Dynamics.witnessMinPhaseDrift`,
  `Dynamics.witnessInternalInput`, `Dynamics.witnessInternalOutput`,
  `Dynamics.witnessInternalCoord`, `Dynamics.witnessNormalDiffeomorph`,
  `Dynamics.witnessNonminPhase_relDegOne`, `Dynamics.witnessMinPhase_relDegOne`,
  `Dynamics.witnessNonminPhase_normalForm_and_divergence`,
  `Dynamics.witnessMinPhase_normalForm_and_convergence`.

## References

* Alexey Starykh, *Nonlinear Control Synthesis for a Self-energizing Electro-Hydraulic Brake*,
  arXiv:1005.2694 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter
open scoped ContDiff Manifold Matrix Topology

namespace Dynamics

/-! ### 1. Lie Brackets and Commutator Identity -/

section LieBracket

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Lie bracket `[X, Y](x) := DY(x)[X(x)] - DX(x)[Y(x)]` of two vector fields
`X, Y : E → E` at `x : E`. -/
noncomputable def lieBracket (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

/-- Definitional unfolding of `Dynamics.lieBracket`. -/
theorem lieBracket_def (X Y : E → E) (x : E) :
    lieBracket X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := rfl

/-- Self-Lie bracket vanishes identically: `[X, X](x) = 0`. -/
@[simp, grind =]
theorem lieBracket_self (X : E → E) (x : E) : lieBracket X X x = 0 := by
  rw [lieBracket_def, sub_self]

/-- Skew-symmetry of `Dynamics.lieBracket`: `[X, Y](x) = -[Y, X](x)`. -/
theorem lieBracket_skew (X Y : E → E) (x : E) : lieBracket X Y x = -lieBracket Y X x := by
  rw [lieBracket_def, lieBracket_def, neg_sub]

/-- Lie bracket with the zero vector field on the left vanishes identically. -/
@[simp, grind =]
theorem lieBracket_zero_left (Y : E → E) (x : E) : lieBracket 0 Y x = 0 := by
  simp [lieBracket_def]

/-- Lie bracket with the zero vector field on the right vanishes identically. -/
@[simp, grind =]
theorem lieBracket_zero_right (X : E → E) (x : E) : lieBracket X 0 x = 0 := by
  simp [lieBracket_def]

/-- Regularity propagation for `Dynamics.lieBracket`: on an open set `U`, if `X` and `Y` are
`C^n` with `m + 1 ≤ n`, then `lieBracket X Y` is `C^m` on `U`. -/
theorem contDiffOn_lieBracket {X Y : E → E} {U : Set E} {m n : ℕ∞ω}
    (hU : IsOpen U) (hX : ContDiffOn ℝ n X U) (hY : ContDiffOn ℝ n Y U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (lieBracket X Y) U :=
  ((hY.fderiv_of_isOpen hU hmn).clm_apply (hX.of_le (le_trans le_self_add hmn))).sub
    ((hX.fderiv_of_isOpen hU hmn).clm_apply (hY.of_le (le_trans le_self_add hmn)))

/-- **Commutator identity for Lie derivatives**: if `X` and `Y` are differentiable at `x` and
`φ : E → F` is `C^n` at `x` with `2 ≤ n`, then
`lieDeriv X (lieDeriv Y φ) x - lieDeriv Y (lieDeriv X φ) x = lieDeriv (lieBracket X Y) φ x`. -/
theorem lieDeriv_lieBracket_eq {X Y : E → E} {φ : E → F} {x : E} {n : ℕ∞ω}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hφ : ContDiffAt ℝ n φ x) (hn : 2 ≤ n) :
    lieDeriv X (lieDeriv Y φ) x - lieDeriv Y (lieDeriv X φ) x =
      lieDeriv (lieBracket X Y) φ x := by
  have hcomm := VectorField.fderiv_apply_lieBracket hφ (by simpa using hn) hX hY
  have hX_eq : (fun y ↦ fderiv ℝ φ y (X y)) = lieDeriv X φ :=
    funext fun y ↦ (lieDeriv_def X φ y).symm
  have hY_eq : (fun y ↦ fderiv ℝ φ y (Y y)) = lieDeriv Y φ :=
    funext fun y ↦ (lieDeriv_def Y φ y).symm
  have hvb : VectorField.lieBracket ℝ X Y x = lieBracket X Y x := rfl
  rw [hX_eq, hY_eq, hvb] at hcomm
  simpa only [lieDeriv_def] using hcomm.symm

end LieBracket

/-! ### 2. Iterated Adjoint Vector Fields and the Adjoint Pairing Lemma -/

section AdjointPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated adjoint vector field $\mathrm{ad}_f^m g$ along vector fields `f, g : E → E`,
defined recursively by `adIterated f g 0 = g` and
`adIterated f g (m + 1) = lieBracket f (adIterated f g m)`. -/
noncomputable def adIterated (f g : E → E) : ℕ → E → E
  | 0 => g
  | m + 1 => lieBracket f (adIterated f g m)

/-- Structural recursion characterization of `Dynamics.adIterated`. -/
theorem adIterated_def (f g : E → E) (m : ℕ) :
    adIterated f g m = Nat.rec g (fun _ acc ↦ lieBracket f acc) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIterated, ih]

/-- Zeroth iterated adjoint vector field is `g`. -/
@[simp, grind =]
theorem adIterated_zero (f g : E → E) : adIterated f g 0 = g := rfl

/-- Successor step for `Dynamics.adIterated`:
`adIterated f g (m + 1) = lieBracket f (adIterated f g m)`. -/
@[simp, grind =]
theorem adIterated_succ (f g : E → E) (m : ℕ) :
    adIterated f g (m + 1) = lieBracket f (adIterated f g m) := rfl

/-- First iterated adjoint vector field equals `lieBracket f g`. -/
@[simp, grind =]
theorem adIterated_one (f g : E → E) : adIterated f g 1 = lieBracket f g := rfl

/-- Regularity propagation for `Dynamics.adIterated` on an open set `U`: if `g` is `C^{ng}` with
`m + k ≤ ng` and (whenever `k ≠ 0`) `f` is `C^{nf}` with `m + k ≤ nf`, then `adIterated f g k` is
`C^m` on `U`. -/
theorem contDiffOn_adIterated {f g : E → E} {U : Set E} {m nf ng : ℕ∞ω}
    (hU : IsOpen U) (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) :
    ∀ (k : ℕ), (k ≠ 0 → m + (k : ℕ∞ω) ≤ nf) → m + (k : ℕ∞ω) ≤ ng →
      ContDiffOn ℝ m (adIterated f g k) U := by
  intro k hkf hkg
  induction k generalizing m with
  | zero =>
    simpa only [adIterated_zero, Nat.cast_zero, add_zero] using hg.of_le hkg
  | succ k ih =>
    rw [adIterated_succ]
    have hmf1 : m + 1 ≤ nf := by
      refine le_trans ?_ (hkf (Nat.succ_ne_zero k))
      have hle : (1 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos k
      exact add_le_add_right hle m
    refine contDiffOn_lieBracket hU (hf.of_le hmf1) ?_ le_rfl
    refine ih ?_ ?_
    · intro _
      rw [show m + 1 + (k : ℕ∞ω) = m + ((k + 1 : ℕ) : ℕ∞ω) by
        simp only [Nat.cast_add, Nat.cast_one]; ac_rfl]
      exact hkf (Nat.succ_ne_zero k)
    · rw [show m + 1 + (k : ℕ∞ω) = m + ((k + 1 : ℕ) : ℕ∞ω) by
        simp only [Nat.cast_add, Nat.cast_one]; ac_rfl]
      exact hkg

private lemma lieDeriv_adIterated_iteratedLieDeriv_aux
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : 1 < r → (r : ℕ∞ω) ≤ nh) :
    ∀ m i : ℕ, (∀ x ∈ U, m + i < r - 1 →
        lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) x = 0) ∧
      (∀ x ∈ U, m + i = r - 1 →
        lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) x =
          (-1 : ℝ) ^ m * lieDeriv g (iteratedLieDeriv f (r - 1) h) x)
  | 0, i => by
    refine ⟨fun x hx hlt ↦ ?_, fun x _ heq ↦ ?_⟩
    · rw [adIterated_zero]
      exact hr.lieDeriv_g_eq_zero (by omega) hx
    · have hir : i = r - 1 := by omega
      subst hir
      simp
  | m + 1, i => by
    have ih_same := lieDeriv_adIterated_iteratedLieDeriv_aux hr hU hf hg hh hrf hrg hrh m i
    have ih_next := lieDeriv_adIterated_iteratedLieDeriv_aux hr hU hf hg hh hrf hrg hrh m (i + 1)
    have hStep (hsum : m + 1 + i ≤ r - 1) {x : E} (hx : x ∈ U) :
        lieDeriv (adIterated f g (m + 1)) (iteratedLieDeriv f i h) x =
          -lieDeriv (adIterated f g m) (iteratedLieDeriv f (i + 1) h) x := by
      have hr1 : 1 < r := by omega
      have hnf : ((r - 1 : ℕ) : ℕ∞ω) ≤ nf := hrf hr1
      have hng : ((r - 1 : ℕ) : ℕ∞ω) ≤ ng := hrg hr1
      have hnh : (r : ℕ∞ω) ≤ nh := hrh hr1
      have hf_diff : DifferentiableAt ℝ f x := by
        have h1 : (1 : ℕ∞ω) ≤ nf :=
          le_trans (by exact_mod_cast (by omega : 1 ≤ r - 1)) hnf
        exact ((hf.of_le h1).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
      have had_diff : DifferentiableAt ℝ (adIterated f g m) x := by
        have h1 : ContDiffOn ℝ 1 (adIterated f g m) U := by
          refine contDiffOn_adIterated hU hf hg m ?_ ?_
          · intro _
            exact le_trans (by norm_cast; omega) hnf
          · exact le_trans (by norm_cast; omega) hng
        exact (h1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
      have hiter_c2 : ContDiffAt ℝ 2 (iteratedLieDeriv f i h) x := by
        have h2 : ContDiffOn ℝ 2 (iteratedLieDeriv f i h) U := by
          refine contDiffOn_iteratedLieDeriv hU hf hh i ?_ ?_
          · intro _
            exact le_trans (by norm_cast; omega) hnf
          · exact le_trans (by norm_cast; omega) hnh
        exact h2.contDiffAt (hU.mem_nhds hx)
      rw [adIterated_succ, ← lieDeriv_lieBracket_eq hf_diff had_diff hiter_c2 le_rfl]
      have hvanish : ∀ y ∈ U, lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) y = 0 :=
        fun y hy ↦ ih_same.1 y hy (by omega)
      have hev : lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hvanish
      have hfirst : lieDeriv f (lieDeriv (adIterated f g m) (iteratedLieDeriv f i h)) x = 0 := by
        simp [lieDeriv_def, hev.fderiv_eq]
      rw [hfirst, zero_sub, ← iteratedLieDeriv_succ]
    refine ⟨fun x hx hlt ↦ ?_, fun x hx heq ↦ ?_⟩
    · rw [hStep (by omega) hx, ih_next.1 x hx (by omega), neg_zero]
    · rw [hStep (by omega) hx, ih_next.2 x hx (by omega), pow_succ']
      ring

/-- **Adjoint Pairing Lemma (vanishing region)**: under `HasNonlinearRelativeDegreeOn f g h U r`
on an open set `U` with `f, g` of class `C^{r-1}` and `h` of class `C^r` (for `r > 1`),
`lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) x = 0` whenever `m + i < r - 1` and
`x ∈ U`. -/
theorem lieDeriv_adIterated_iteratedLieDeriv_eq_zero
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : 1 < r → (r : ℕ∞ω) ≤ nh)
    {m i : ℕ} (hmi : m + i < r - 1) {x : E} (hx : x ∈ U) :
    lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) x = 0 :=
  (lieDeriv_adIterated_iteratedLieDeriv_aux hr hU hf hg hh hrf hrg hrh m i).1 x hx hmi

/-- **Adjoint Pairing Lemma (anti-diagonal decoupling)**: under
`HasNonlinearRelativeDegreeOn f g h U r` on an open set `U` with `f, g` of class `C^{r-1}` and
`h` of class `C^r` (for `r > 1`), on the anti-diagonal `m + i = r - 1` we have
`lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) x = (-1) ^ m * L_g L_f^{r-1} h(x)`
for every `x ∈ U`. -/
theorem lieDeriv_adIterated_iteratedLieDeriv_eq_decoupling
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : 1 < r → (r : ℕ∞ω) ≤ nh)
    {m i : ℕ} (hmi : m + i = r - 1) {x : E} (hx : x ∈ U) :
    lieDeriv (adIterated f g m) (iteratedLieDeriv f i h) x =
      (-1 : ℝ) ^ m * lieDeriv g (iteratedLieDeriv f (r - 1) h) x :=
  (lieDeriv_adIterated_iteratedLieDeriv_aux hr hU hf hg hh hrf hrg hrh m i).2 x hx hmi

end AdjointPairing

/-! ### 3. Linear Independence of Output Differentials -/

section OutputDifferentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linear independence of output differentials**: under `HasNonlinearRelativeDegreeOn f g h U r`
on an open set `U` with `f, g` of class `C^{r-1}` and `h` of class `C^r` (for `r > 1`), at every
`x ∈ U` the `r` Fréchet differentials `i ↦ fderiv ℝ (iteratedLieDeriv f i.1 h) x` are linearly
independent over `ℝ`. -/
theorem linearIndependent_fderiv_iteratedLieDeriv
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : 1 < r → (r : ℕ∞ω) ≤ nh)
    {x : E} (hx : x ∈ U) :
    LinearIndependent ℝ (fun i : Fin r ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdesc : ∀ (m : ℕ) (_ : m < r), c ⟨r - 1 - m, by omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let k : ℕ := r - 1 - m
      have hk_lt : k < r := by omega
      have heval := DFunLike.congr_fun hc (adIterated f g m x)
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, zero_apply] at heval
      have hterm : ∑ i : Fin r, c i * fderiv ℝ (iteratedLieDeriv f i.val h) x (adIterated f g m x) =
          c ⟨k, hk_lt⟩ * lieDeriv (adIterated f g m) (iteratedLieDeriv f k h) x := by
        rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
        · rw [lieDeriv_def]
        · intro i _ hik
          rcases lt_trichotomy i.val k with hlt | heq | hgt
          · have hzero := lieDeriv_adIterated_iteratedLieDeriv_eq_zero hr hU hf hg hh
              hrf hrg hrh (m := m) (i := i.val) (by omega) hx
            rw [← lieDeriv_def, hzero, mul_zero]
          · exact absurd (Fin.ext heq) hik
          · have hm' : r - 1 - i.val < m := by omega
            have hci := ih (r - 1 - i.val) hm' (by omega)
            have hi_eq : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := by
              ext; dsimp; omega
            rw [hi_eq] at hci
            rw [hci, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hterm, lieDeriv_adIterated_iteratedLieDeriv_eq_decoupling hr hU hf hg hh
        hrf hrg hrh (m := m) (i := k) (by omega) hx, mul_eq_zero] at heval
      rcases heval with hc0 | hdec
      · exact hc0
      · exfalso
        rw [mul_eq_zero] at hdec
        rcases hdec with hpow | hne
        · exact (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hpow
        · exact hr.decoupling_ne_zero hx hne
  intro i
  have hi_eq : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := by
    ext; dsimp; omega
  simpa only [hi_eq] using hdesc (r - 1 - i.val) (by omega)

/-- **Dimension bound for nonlinear relative degree**: if `E` is finite-dimensional over `ℝ` and
`U` is nonempty, then any nonlinear relative degree `r` realized on open `U` by `f, g, h` of
class `C^{r-1}, C^{r-1}, C^r` satisfies `r ≤ Module.finrank ℝ E`. -/
theorem relDeg_le_finrank [FiniteDimensional ℝ E]
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) (hU_ne : U.Nonempty)
    {nf ng nh : ℕ∞ω} (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U)
    (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : 1 < r → (r : ℕ∞ω) ≤ nh) :
    r ≤ Module.finrank ℝ E := by
  obtain ⟨x, hx⟩ := hU_ne
  have hli := linearIndependent_fderiv_iteratedLieDeriv hr hU hf hg hh hrf hrg hrh hx
  have hdual : LinearIndependent ℝ
      ((ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ E) ∘
        fun i : Fin r ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x) :=
    hli.map' _ (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦
      ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hxy v)
  have hcard := hdual.fintype_card_le_finrank
  rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at hcard

end OutputDifferentials

/-! ### 4. Byrnes–Isidori Normal Form, Diffeomorphism Equivalence, and Zero Dynamics -/

section ByrnesIsidoriNormalForm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Any map `φ : E → G` agreeing on an open set `U` with a `C^n` diffeomorphism
`Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯ V` is `ContDiffAt ℝ n φ x` at every `x ∈ U`. -/
theorem contDiffAt_of_diffeomorph
    {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens G} {n : ℕ∞ω}
    (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯ V) {φ : E → G}
    (hφ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = φ x) {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ n φ x := by
  have hsub : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) n (fun u : U ↦ φ u.val) := by
    have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) n (Subtype.val ∘ Φ) :=
      contMDiff_subtypeVal.comp Φ.contMDiff
    have heq : (fun u : U ↦ φ u.val) = Subtype.val ∘ Φ :=
      funext fun u ↦ (hφ u.val u.property).symm
    rwa [heq]
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp (hsub ⟨x, hx⟩))

/-- Any map `φ : E → G` agreeing on `U` with a `C^n` diffeomorphism (`1 ≤ n`) is Fréchet
differentiable at every `x ∈ U`. -/
theorem differentiableAt_of_diffeomorph
    {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens G} {n : ℕ∞ω}
    (hn : (1 : ℕ∞ω) ≤ n) (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯ V) {φ : E → G}
    (hφ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = φ x) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ φ x :=
  (contDiffAt_of_diffeomorph Φ hφ hx).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))

/-- **Inverse-map differential identity for open-set diffeomorphisms**: if `φ : E → G` agrees with
`Φ` on `U` and `ψ : G → E` agrees with `Φ.symm` on `V` (with `1 ≤ n`), then
`fderiv ℝ ψ (φ x) ∘L fderiv ℝ φ x = ContinuousLinearMap.id ℝ E` at every `x ∈ U`. -/
theorem fderiv_comp_diffeomorph_symm
    {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens G} {n : ℕ∞ω}
    (hn : (1 : ℕ∞ω) ≤ n) (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯ V) {φ : E → G} {ψ : G → E}
    (hφ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = φ x)
    (hψ : ∀ (y : G) (hy : y ∈ V), (Φ.symm ⟨y, hy⟩).val = ψ y)
    {x : E} (hx : x ∈ U) :
    (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ E := by
  have hφ_diff : DifferentiableAt ℝ φ x := differentiableAt_of_diffeomorph hn Φ hφ hx
  have hφxV : φ x ∈ V := by
    rw [← hφ x hx]
    exact (Φ ⟨x, hx⟩).property
  have hψ_diff : DifferentiableAt ℝ ψ (φ x) :=
    differentiableAt_of_diffeomorph hn Φ.symm hψ hφxV
  have hev : ψ ∘ φ =ᶠ[𝓝 x] id := by
    refine Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx) fun z hz ↦ ?_
    have hmemV : φ z ∈ V := by
      rw [← hφ z hz]
      exact (Φ ⟨z, hz⟩).property
    change ψ (φ z) = z
    rw [← hψ (φ z) hmemV]
    have hsub : (⟨φ z, hmemV⟩ : V) = Φ ⟨z, hz⟩ := Subtype.ext (hφ z hz).symm
    rw [hsub, Φ.symm_apply_apply]
  rw [← fderiv_comp x hψ_diff hφ_diff, hev.fderiv_eq, fderiv_id]

/-- Symmetric inverse-map differential identity:
`fderiv ℝ φ (ψ y) ∘L fderiv ℝ ψ y = ContinuousLinearMap.id ℝ G` at every `y ∈ V`. -/
theorem fderiv_diffeomorph_comp_symm
    {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens G} {n : ℕ∞ω}
    (hn : (1 : ℕ∞ω) ≤ n) (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯ V) {φ : E → G} {ψ : G → E}
    (hφ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = φ x)
    (hψ : ∀ (y : G) (hy : y ∈ V), (Φ.symm ⟨y, hy⟩).val = ψ y)
    {y : G} (hy : y ∈ V) :
    (fderiv ℝ φ (ψ y)).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ G :=
  fderiv_comp_diffeomorph_symm hn Φ.symm hψ hφ hy

/-- A `C^n` Byrnes–Isidori coordinate diffeomorphism (`1 ≤ n`) whose underlying map on `U` is
`(T, normalOutputCoord f h r)` guarantees Fréchet differentiability of `T` and every output
coordinate `iteratedLieDeriv f i.1 h` (`i : Fin r`) at every `x ∈ U`. -/
theorem differentiableAt_normalForm_of_diffeomorph
    {r : ℕ} {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens (F × (Fin r → ℝ))}
    {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F × (Fin r → ℝ))⟯ V)
    {f : E → E} {h : E → ℝ} {T : E → F}
    (hΦ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x))
    {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ T x ∧ ∀ i : Fin r, DifferentiableAt ℝ (iteratedLieDeriv f i.val h) x := by
  have hpair := differentiableAt_of_diffeomorph hn Φ hΦ hx
  refine ⟨hpair.fst, fun i ↦ ?_⟩
  have hpi : DifferentiableAt ℝ (fun y ↦ normalOutputCoord f h r y i) x :=
    (differentiableAt_pi.mp hpair.snd) i
  have heq : (fun y ↦ normalOutputCoord f h r y i) = iteratedLieDeriv f i.val h :=
    funext fun y ↦ normalOutputCoord_def f h r y i
  rwa [heq] at hpi

private lemma normalOutputCoord_fderiv_add_smul
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {x₀ : E} (hx₀ : x₀ ∈ U) (u : ℝ)
    (hH : ∀ i : Fin r, DifferentiableAt ℝ (iteratedLieDeriv f i.val h) x₀) :
    fderiv ℝ (normalOutputCoord f h r) x₀ (f x₀ + u • g x₀) =
      Matrix.brunovskyA r *ᵥ normalOutputCoord f h r x₀ +
        (iteratedLieDeriv f r h x₀ + u * lieDeriv g (iteratedLieDeriv f (r - 1) h) x₀) •
          Matrix.brunovskyB r := by
  have hpi_hasFDeriv :
      HasFDerivAt (normalOutputCoord f h r)
        (ContinuousLinearMap.pi fun i : Fin r ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x₀) x₀ := by
    rw [hasFDerivAt_pi]
    intro i
    have hfun : (fun y ↦ normalOutputCoord f h r y i) = iteratedLieDeriv f i.val h :=
      funext fun y ↦ normalOutputCoord_def f h r y i
    rw [hfun]
    exact (hH i).hasFDerivAt
  rw [hpi_hasFDeriv.fderiv]
  ext i
  simp only [ContinuousLinearMap.pi_apply, map_add, map_smul, ← lieDeriv_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.brunovskyA_mulVec, Matrix.brunovskyB_apply]
  by_cases hi : i.val + 1 < r
  · have hg0 : lieDeriv g (iteratedLieDeriv f i.val h) x₀ = 0 :=
      hr.lieDeriv_g_eq_zero (by omega) hx₀
    have hne : i.val + 1 ≠ r := by omega
    rw [hg0, mul_zero, add_zero, dite_eq_left hi, ite_eq_right hne, mul_zero, add_zero,
      ← iteratedLieDeriv_succ, normalOutputCoord_def]
  · have hir : i.val = r - 1 := by omega
    have hsucc : (r - 1) + 1 = r := by omega
    rw [dite_eq_right hi, hir, ite_eq_left hsucc, mul_one, zero_add, ← iteratedLieDeriv_succ,
      hsucc]

/-- **Forward Byrnes–Isidori pushforward** (from pointwise differentiability): if `x` satisfies
`HasDerivAt x (f (x t) + u • g (x t)) t` with `x t ∈ U`, and `T` and all `iteratedLieDeriv f i.1 h`
(`i : Fin r`) are differentiable at `x t`, then `(T (x s), normalOutputCoord f h r (x s))` obeys
the Byrnes–Isidori normal-form equations at `t`. -/
theorem hasDerivAt_normalForm_of_differentiableAt
    {f g : E → E} {h : E → ℝ} {T : E → F} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {x : ℝ → E} {u t : ℝ}
    (hxU : x t ∈ U) (hx : HasDerivAt x (f (x t) + u • g (x t)) t)
    (hT : DifferentiableAt ℝ T (x t))
    (hH : ∀ i : Fin r, DifferentiableAt ℝ (iteratedLieDeriv f i.val h) (x t)) :
    HasDerivAt (fun s ↦ T (x s)) (lieDeriv f T (x t) + u • lieDeriv g T (x t)) t ∧
      HasDerivAt (fun s ↦ normalOutputCoord f h r (x s))
        (Matrix.brunovskyA r *ᵥ normalOutputCoord f h r (x t) +
          (iteratedLieDeriv f r h (x t) +
            u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
            Matrix.brunovskyB r) t := by
  refine ⟨hasDerivAt_comp_of_hasDerivAt_add_smul hx hT, ?_⟩
  rw [hasDerivAt_pi]
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.brunovskyA_mulVec,
    Matrix.brunovskyB_apply]
  by_cases hi : i.val + 1 < r
  · have hlt := hasDerivAt_normalOutputCoord_lt hr hxU hx hi (hH i)
    have hne : i.val + 1 ≠ r := by omega
    simpa only [dite_eq_left hi, ite_eq_right hne, mul_zero, add_zero] using hlt
  · have hir : i.val + 1 = r := by omega
    have hlast := hasDerivAt_normalOutputCoord_last hx hir (hH ⟨r - 1, by omega⟩)
    simpa only [dite_eq_right hi, ite_eq_left hir, mul_one, zero_add] using hlast

/-- **Forward Byrnes–Isidori pushforward (diffeomorphism form)**: given a `C^n` diffeomorphism
`Φ` (`1 ≤ n`) agreeing with `(T, normalOutputCoord f h r)` on `U`, any control-affine trajectory
with `x t ∈ U` pushes forward to the Byrnes–Isidori normal-form ODEs at `t`. -/
theorem hasDerivAt_normalForm_of_diffeomorph
    {r : ℕ} {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens (F × (Fin r → ℝ))}
    {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F × (Fin r → ℝ))⟯ V)
    {f g : E → E} {h : E → ℝ} {T : E → F}
    (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hΦ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x))
    {x : ℝ → E} {u t : ℝ} (hxU : x t ∈ U) (hx : HasDerivAt x (f (x t) + u • g (x t)) t) :
    HasDerivAt (fun s ↦ T (x s)) (lieDeriv f T (x t) + u • lieDeriv g T (x t)) t ∧
      HasDerivAt (fun s ↦ normalOutputCoord f h r (x s))
        (Matrix.brunovskyA r *ᵥ normalOutputCoord f h r (x t) +
          (iteratedLieDeriv f r h (x t) +
            u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
            Matrix.brunovskyB r) t := by
  obtain ⟨hT, hH⟩ := differentiableAt_normalForm_of_diffeomorph hn Φ hΦ hxU
  exact hasDerivAt_normalForm_of_differentiableAt hr hxU hx hT hH

/-- **Converse Byrnes–Isidori pullback**: if `(η, z) : ℝ → F × (Fin r → ℝ)` stays in `V` on a
neighborhood `s ∈ 𝓝 t` and satisfies the Byrnes–Isidori normal-form equations at `t`, with
`x τ = (Φ.symm ⟨(η τ, z τ), _⟩).1` on `s`, then `x` satisfies
`HasDerivAt x (f (x t) + u • g (x t)) t`. -/
theorem hasDerivAt_of_normalForm_diffeomorph
    {r : ℕ} {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens (F × (Fin r → ℝ))}
    {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F × (Fin r → ℝ))⟯ V)
    {f g : E → E} {h : E → ℝ} {T : E → F}
    (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hΦ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x))
    {s : Set ℝ} {t u : ℝ} (hs : s ∈ 𝓝 t)
    {η : ℝ → F} {z : ℝ → Fin r → ℝ} {x : ℝ → E}
    (hV : ∀ τ ∈ s, (η τ, z τ) ∈ V)
    (hx : ∀ (τ : ℝ) (hτ : τ ∈ s), x τ = (Φ.symm ⟨(η τ, z τ), hV τ hτ⟩).val)
    (hη : HasDerivAt η (lieDeriv f T (x t) + u • lieDeriv g T (x t)) t)
    (hz : HasDerivAt z
      (Matrix.brunovskyA r *ᵥ z t +
        (iteratedLieDeriv f r h (x t) +
          u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
          Matrix.brunovskyB r) t) :
    HasDerivAt x (f (x t) + u • g (x t)) t := by
  classical
  let φ : E → F × (Fin r → ℝ) := fun y ↦ (T y, normalOutputCoord f h r y)
  let ψ : F × (Fin r → ℝ) → E := fun p ↦ if hp : p ∈ V then (Φ.symm ⟨p, hp⟩).val else 0
  have hψ_eq : ∀ (p : F × (Fin r → ℝ)) (hp : p ∈ V), (Φ.symm ⟨p, hp⟩).val = ψ p := by
    intro p hp
    dsimp only [ψ]
    split_ifs
    rfl
  have ht : t ∈ s := mem_of_mem_nhds hs
  let xₜ : U := Φ.symm ⟨(η t, z t), hV t ht⟩
  have hxt_eq : x t = xₜ.val := hx t ht
  have hxU : x t ∈ U := hxt_eq ▸ xₜ.property
  have hηz_eq : (η t, z t) = φ (x t) := by
    have hsub : (⟨(η t, z t), hV t ht⟩ : V) = Φ ⟨x t, hxU⟩ := by
      have hxt_sub : (⟨x t, hxU⟩ : U) = xₜ := Subtype.ext hxt_eq
      rw [hxt_sub, Φ.apply_symm_apply]
    have h1 := congrArg Subtype.val hsub
    rw [hΦ (x t) hxU] at h1
    exact h1
  have hz_eq : z t = normalOutputCoord f h r (x t) := congrArg Prod.snd hηz_eq
  obtain ⟨hT, hH⟩ := differentiableAt_normalForm_of_diffeomorph hn Φ hΦ hxU
  have hH_pi : DifferentiableAt ℝ (normalOutputCoord f h r) (x t) := by
    rw [differentiableAt_pi]
    intro i
    have heq : (fun y ↦ normalOutputCoord f h r y i) = iteratedLieDeriv f i.val h :=
      funext fun y ↦ normalOutputCoord_def f h r y i
    rw [heq]
    exact hH i
  have hφ_fderiv :
      fderiv ℝ φ (x t) (f (x t) + u • g (x t)) =
        (lieDeriv f T (x t) + u • lieDeriv g T (x t),
          Matrix.brunovskyA r *ᵥ z t +
            (iteratedLieDeriv f r h (x t) +
              u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
              Matrix.brunovskyB r) := by
    rw [(hT.hasFDerivAt.prodMk hH_pi.hasFDerivAt).fderiv, ContinuousLinearMap.prod_apply]
    ext1
    · simp only [map_add, map_smul, lieDeriv_def]
    · dsimp only
      rw [hz_eq]
      exact normalOutputCoord_fderiv_add_smul hr hxU u hH
  have hψ_diff : DifferentiableAt ℝ ψ (η t, z t) :=
    differentiableAt_of_diffeomorph hn Φ.symm hψ_eq (hV t ht)
  have hcomp : HasDerivAt (fun τ ↦ ψ (η τ, z τ))
      (fderiv ℝ ψ (η t, z t)
        (lieDeriv f T (x t) + u • lieDeriv g T (x t),
          Matrix.brunovskyA r *ᵥ z t +
            (iteratedLieDeriv f r h (x t) +
              u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
              Matrix.brunovskyB r)) t := by
    simpa only [Function.comp_def] using hψ_diff.hasFDerivAt.comp_hasDerivAt t (hη.prodMk hz)
  have hev : (fun τ ↦ ψ (η τ, z τ)) =ᶠ[𝓝 t] x :=
    Filter.eventuallyEq_of_mem hs fun τ hτ ↦
      (hψ_eq (η τ, z τ) (hV τ hτ)).symm.trans (hx τ hτ).symm
  have hcancel :
      fderiv ℝ ψ (η t, z t)
        (lieDeriv f T (x t) + u • lieDeriv g T (x t),
          Matrix.brunovskyA r *ᵥ z t +
            (iteratedLieDeriv f r h (x t) +
              u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
              Matrix.brunovskyB r) = f (x t) + u • g (x t) := by
    rw [← hφ_fderiv, hηz_eq, ← ContinuousLinearMap.comp_apply,
      fderiv_comp_diffeomorph_symm hn Φ hΦ hψ_eq hxU, ContinuousLinearMap.id_apply]
  rw [hcancel] at hcomp
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- **Bidirectional Byrnes–Isidori diffeomorphism equivalence**: on a neighborhood `s ∈ 𝓝 t`
where `x` remains in `U` and `(η τ, z τ) = (T (x τ), normalOutputCoord f h r (x τ))`, `x`
solves `x'(t) = f(x t) + u • g(x t)` if and only if `(η, z)` solves the Byrnes–Isidori
normal-form equations at `t`. -/
theorem hasDerivAt_iff_normalForm_diffeomorph
    {r : ℕ} {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens (F × (Fin r → ℝ))}
    {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F × (Fin r → ℝ))⟯ V)
    {f g : E → E} {h : E → ℝ} {T : E → F}
    (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hΦ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x))
    {s : Set ℝ} {t u : ℝ} (hs : s ∈ 𝓝 t)
    {x : ℝ → E} {η : ℝ → F} {z : ℝ → Fin r → ℝ}
    (hxU : ∀ τ ∈ s, x τ ∈ U)
    (hηz : ∀ τ ∈ s, (η τ, z τ) = (T (x τ), normalOutputCoord f h r (x τ))) :
    HasDerivAt x (f (x t) + u • g (x t)) t ↔
      HasDerivAt η (lieDeriv f T (x t) + u • lieDeriv g T (x t)) t ∧
        HasDerivAt z
          (Matrix.brunovskyA r *ᵥ z t +
            (iteratedLieDeriv f r h (x t) +
              u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) •
              Matrix.brunovskyB r) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hz_t : z t = normalOutputCoord f h r (x t) := congrArg Prod.snd (hηz t ht)
  constructor
  · intro hx_deriv
    obtain ⟨hη_d, hz_d⟩ := hasDerivAt_normalForm_of_diffeomorph hn Φ hr hΦ (hxU t ht) hx_deriv
    have hη_ev : (fun τ ↦ T (x τ)) =ᶠ[𝓝 t] η :=
      Filter.eventuallyEq_of_mem hs fun τ hτ ↦ (congrArg Prod.fst (hηz τ hτ)).symm
    have hz_ev : (fun τ ↦ normalOutputCoord f h r (x τ)) =ᶠ[𝓝 t] z :=
      Filter.eventuallyEq_of_mem hs fun τ hτ ↦ (congrArg Prod.snd (hηz τ hτ)).symm
    refine ⟨hη_d.congr_of_eventuallyEq hη_ev.symm, ?_⟩
    rw [hz_t]
    exact hz_d.congr_of_eventuallyEq hz_ev.symm
  · rintro ⟨hη_d, hz_d⟩
    have hV : ∀ τ ∈ s, (η τ, z τ) ∈ V := fun τ hτ ↦ by
      rw [hηz τ hτ, ← hΦ (x τ) (hxU τ hτ)]
      exact (Φ ⟨x τ, hxU τ hτ⟩).property
    have hpull : ∀ (τ : ℝ) (hτ : τ ∈ s), x τ = (Φ.symm ⟨(η τ, z τ), hV τ hτ⟩).val := by
      intro τ hτ
      have hsub : (⟨(η τ, z τ), hV τ hτ⟩ : V) = Φ ⟨x τ, hxU τ hτ⟩ :=
        Subtype.ext ((hηz τ hτ).trans (hΦ (x τ) (hxU τ hτ)).symm)
      rw [hsub, Φ.symm_apply_apply]
    exact hasDerivAt_of_normalForm_diffeomorph hn Φ hr hΦ hs hV hpull hη_d hz_d

/-- **Normal-form decoupling under feedback linearization**: under
`feedbackLinearizingInput f g h r (x t) ν`, the external normal coordinate
`z = normalOutputCoord f h r ∘ x` satisfies the exact linear Brunovsky ODE
`z'(t) = brunovskyA r *ᵥ z t + ν • brunovskyB r`. -/
theorem hasDerivAt_normalForm_feedbackLinearizing
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {x : ℝ → E} {t ν : ℝ}
    (hxU : x t ∈ U)
    (hx : HasDerivAt x (f (x t) + feedbackLinearizingInput f g h r (x t) ν • g (x t)) t)
    (hH : ∀ i : Fin r, DifferentiableAt ℝ (iteratedLieDeriv f i.val h) (x t)) :
    HasDerivAt (fun s ↦ normalOutputCoord f h r (x s))
      (Matrix.brunovskyA r *ᵥ normalOutputCoord f h r (x t) + ν • Matrix.brunovskyB r) t := by
  have hnf := (hasDerivAt_normalForm_of_differentiableAt hr hxU hx
    (differentiableAt_const (0 : ℝ)) hH).2
  rwa [feedbackLinearizingInput_identity (hr.decoupling_ne_zero hxU)] at hnf

/-- **Diffeomorphism version of normal-form decoupling**: given a `C^n` Byrnes–Isidori
diffeomorphism `Φ` (`1 ≤ n`) with `Φ = (T, normalOutputCoord f h r)` on `U`, substituting
`feedbackLinearizingInput f g h r (x t) ν` decouples the external Brunovsky chain. -/
theorem hasDerivAt_normalForm_feedbackLinearizing_of_diffeomorph
    {r : ℕ} {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens (F × (Fin r → ℝ))}
    {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (Φ : U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F × (Fin r → ℝ))⟯ V)
    {f g : E → E} {h : E → ℝ} {T : E → F}
    (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hΦ : ∀ (x : E) (hx : x ∈ U), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x))
    {x : ℝ → E} {t ν : ℝ} (hxU : x t ∈ U)
    (hx : HasDerivAt x (f (x t) + feedbackLinearizingInput f g h r (x t) ν • g (x t)) t) :
    HasDerivAt (fun s ↦ normalOutputCoord f h r (x s))
      (Matrix.brunovskyA r *ᵥ normalOutputCoord f h r (x t) + ν • Matrix.brunovskyB r) t :=
  hasDerivAt_normalForm_feedbackLinearizing hr hxU hx
    (differentiableAt_normalForm_of_diffeomorph hn Φ hΦ hxU).2

/-- **Zero-dynamics invariance (pointwise derivative)**: if `L_g T = 0` on `U`, `L_f T = 0` on
the output-zeroing locus `{y ∈ U : normalOutputCoord f h r y = 0}`, and `z t = 0` at `t` with
`z t = normalOutputCoord f h r (x t)` and `x t ∈ U`, then any trajectory satisfying
`HasDerivAt η (lieDeriv f T (x t) + u • lieDeriv g T (x t)) t` has `HasDerivAt η 0 t`. -/
theorem hasDerivAt_zero_of_zeroDynamics
    {f g : E → E} {h : E → ℝ} {T : E → F} {U : Set E} {r : ℕ}
    {x : ℝ → E} {η : ℝ → F} {z : ℝ → Fin r → ℝ} {u t : ℝ}
    (hxU : x t ∈ U) (hz_eq : z t = normalOutputCoord f h r (x t)) (hz0 : z t = 0)
    (hgT : ∀ y ∈ U, lieDeriv g T y = 0)
    (hfT : ∀ y ∈ U, normalOutputCoord f h r y = 0 → lieDeriv f T y = 0)
    (hη : HasDerivAt η (lieDeriv f T (x t) + u • lieDeriv g T (x t)) t) :
    HasDerivAt η 0 t := by
  have hzero_coord : normalOutputCoord f h r (x t) = 0 := hz_eq.symm.trans hz0
  have hf0 : lieDeriv f T (x t) = 0 := hfT (x t) hxU hzero_coord
  have hg0 : lieDeriv g T (x t) = 0 := hgT (x t) hxU
  simpa only [hf0, hg0, smul_zero, add_zero] using hη

/-- **Zero-dynamics constancy on open connected intervals**: when `z = 0` throughout an open
preconnected time set `I`, `L_g T = 0` on `U`, and `L_f T = 0` on `{y ∈ U : H(y) = 0}`, the
internal state `η` is constant on `I`. -/
theorem isConst_of_zeroDynamics
    {f g : E → E} {h : E → ℝ} {T : E → F} {U : Set E} {r : ℕ}
    {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → E} {η : ℝ → F} {z : ℝ → Fin r → ℝ} {u : ℝ → ℝ}
    (hxU : ∀ t ∈ I, x t ∈ U)
    (hz_eq : ∀ t ∈ I, z t = normalOutputCoord f h r (x t))
    (hz0 : ∀ t ∈ I, z t = 0)
    (hgT : ∀ y ∈ U, lieDeriv g T y = 0)
    (hfT : ∀ y ∈ U, normalOutputCoord f h r y = 0 → lieDeriv f T y = 0)
    (hη : ∀ t ∈ I, HasDerivAt η (lieDeriv f T (x t) + u t • lieDeriv g T (x t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    η t₁ = η t₂ := by
  have hderiv0 : ∀ t ∈ I, HasDerivAt η 0 t := fun t ht ↦
    hasDerivAt_zero_of_zeroDynamics (hxU t ht) (hz_eq t ht) (hz0 t ht) hgT hfT (hη t ht)
  exact hI.is_const_of_deriv_eq_zero hIc
    (fun t ht ↦ (hderiv0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv0 t ht).deriv) ht₁ ht₂

end ByrnesIsidoriNormalForm

/-! ### 5. Concrete Nonminimum-Phase vs. Minimum-Phase Witnesses on `Fin 2 → ℝ` -/

section ZeroDynamicsWitnesses

/-- Drift of the nonminimum-phase planar witness: `f(η, z₀) = (η + z₀, 0)`. -/
def witnessNonminPhaseDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + x 1, 0]

/-- Drift of the minimum-phase planar witness: `f₋(η, z₀) = (-η + z₀, 0)`. -/
def witnessMinPhaseDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-x 0 + x 1, 0]

/-- Control vector field shared by both zero-dynamics witnesses: `g(η, z₀) = (0, 1)`. -/
def witnessInternalInput (_ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, 1]

/-- Output function shared by both zero-dynamics witnesses: `h(η, z₀) = z₀`. -/
def witnessInternalOutput (x : Fin 2 → ℝ) : ℝ := x 1

/-- Complementary internal coordinate `T(η, z₀) = η`. -/
def witnessInternalCoord (x : Fin 2 → ℝ) : ℝ := x 0

/-- Global $C^\infty$ Byrnes–Isidori coordinate diffeomorphism `(η, z₀) ↦ (η, ![z₀])` between
`⊤ : Opens (Fin 2 → ℝ)` and `⊤ : Opens (ℝ × (Fin 1 → ℝ))`. -/
noncomputable def witnessNormalDiffeomorph :
    (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ)) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, ℝ × (Fin 1 → ℝ))⟯
      (⊤ : TopologicalSpace.Opens (ℝ × (Fin 1 → ℝ))) :=
  Diffeomorph.ofContDiffOn ⊤ ⊤
    (fun x ↦ (x 0, ![x 1]))
    (fun p ↦ ![p.1, p.2 0])
    (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial)
    (fun x _ ↦ by ext i; fin_cases i <;> rfl)
    (fun p _ ↦ Prod.ext rfl (by ext i; fin_cases i; rfl))
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).contDiffOn)
    ((contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_fst
      · exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd).contDiffOn)

private lemma witnessNormalDiffeomorph_eq (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hx : x ∈ (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ))) :
    (witnessNormalDiffeomorph ⟨x, hx⟩).val =
      (witnessInternalCoord x, normalOutputCoord f witnessInternalOutput 1 x) :=
  Prod.ext rfl (by ext i; fin_cases i; rfl)

private lemma witnessInternal_lieDeriv (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    lieDeriv f witnessInternalCoord x = f x 0 ∧
      lieDeriv witnessInternalInput witnessInternalCoord x = 0 := by
  have h1 : lieDeriv f witnessInternalCoord x = f x 0 := by
    change lieDeriv f (fun y : Fin 2 → ℝ ↦ y 0) x = f x 0
    exact lieDeriv_apply f 0 x
  have h2 : lieDeriv witnessInternalInput witnessInternalCoord x = 0 := by
    change lieDeriv witnessInternalInput (fun y : Fin 2 → ℝ ↦ y 0) x = 0
    rw [lieDeriv_apply, witnessInternalInput, Matrix.cons_val_zero]
  exact ⟨h1, h2⟩

private lemma witness_decoupling_cancel {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf1 : ∀ y, f y 1 = 0) (x : Fin 2 → ℝ) (u : ℝ) :
    iteratedLieDeriv f 1 witnessInternalOutput x +
      u * lieDeriv witnessInternalInput (iteratedLieDeriv f 0 witnessInternalOutput) x = u := by
  change lieDeriv f (fun y : Fin 2 → ℝ ↦ y 1) x +
    u * lieDeriv witnessInternalInput (fun y : Fin 2 → ℝ ↦ y 1) x = u
  rw [lieDeriv_apply, lieDeriv_apply, hf1, witnessInternalInput]
  simp

private lemma witness_relDegOne_aux (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    HasNonlinearRelativeDegreeOn f witnessInternalInput witnessInternalOutput Set.univ 1 := by
  refine ⟨by norm_num, fun k hk ↦ by omega, fun x _ ↦ ?_⟩
  rw [Nat.sub_self, iteratedLieDeriv_zero]
  change lieDeriv witnessInternalInput (fun y : Fin 2 → ℝ ↦ y 1) x ≠ 0
  rw [lieDeriv_apply, witnessInternalInput, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact one_ne_zero

/-- The nonminimum-phase system `(witnessNonminPhaseDrift, witnessInternalInput,
witnessInternalOutput)` has global nonlinear relative degree `1` on `Set.univ`. -/
theorem witnessNonminPhase_relDegOne :
    HasNonlinearRelativeDegreeOn witnessNonminPhaseDrift witnessInternalInput
      witnessInternalOutput Set.univ 1 :=
  witness_relDegOne_aux witnessNonminPhaseDrift

/-- The minimum-phase system `(witnessMinPhaseDrift, witnessInternalInput,
witnessInternalOutput)` has global nonlinear relative degree `1` on `Set.univ`. -/
theorem witnessMinPhase_relDegOne :
    HasNonlinearRelativeDegreeOn witnessMinPhaseDrift witnessInternalInput
      witnessInternalOutput Set.univ 1 :=
  witness_relDegOne_aux witnessMinPhaseDrift

/-- **Nonminimum-phase internal instability witness** (`η' = η + z₀, z₀' = u, y = z₀`):
1. Under `witnessNormalDiffeomorph`, a trajectory `x` solves the system if and only if
   `η' = η + z₀` and `z' = brunovskyA 1 *ᵥ z + u • brunovskyB 1`.
2. For every `η₀ : ℝ`, `x(t) = ![η₀ * exp t, 0]` solves the zero-input (`u = 0`) ODE with
   `y(t) = 0` for all `t : ℝ`, `η(0) = η₀`, and `η(t) = η₀ * exp t`, which diverges
   (`|η(t)| → +∞` as `t → +∞`) whenever `η₀ ≠ 0`. -/
theorem witnessNonminPhase_normalForm_and_divergence :
    (∀ (x : ℝ → Fin 2 → ℝ) (u t : ℝ),
      HasDerivAt x (witnessNonminPhaseDrift (x t) + u • witnessInternalInput (x t)) t ↔
        HasDerivAt (fun s ↦ witnessInternalCoord (x s))
          (witnessInternalCoord (x t) +
            normalOutputCoord witnessNonminPhaseDrift witnessInternalOutput 1 (x t) 0) t ∧
        HasDerivAt (fun s ↦ normalOutputCoord witnessNonminPhaseDrift witnessInternalOutput 1 (x s))
          (Matrix.brunovskyA 1 *ᵥ
              normalOutputCoord witnessNonminPhaseDrift witnessInternalOutput 1 (x t) +
            u • Matrix.brunovskyB 1) t) ∧
    (∀ η₀ : ℝ,
      let x : ℝ → Fin 2 → ℝ := fun t ↦ ![η₀ * Real.exp t, 0]
      (∀ t : ℝ, HasDerivAt x (witnessNonminPhaseDrift (x t) + 0 • witnessInternalInput (x t)) t) ∧
        (∀ t : ℝ, witnessInternalOutput (x t) = 0) ∧
        witnessInternalCoord (x 0) = η₀ ∧
        (∀ t : ℝ, witnessInternalCoord (x t) = η₀ * Real.exp t) ∧
        (η₀ ≠ 0 → Tendsto (fun t ↦ |witnessInternalCoord (x t)|) atTop atTop)) := by
  refine ⟨fun x u t ↦ ?_, fun η₀ ↦ ?_⟩
  · have hiff := hasDerivAt_iff_normalForm_diffeomorph (n := ∞) (by simp)
      witnessNormalDiffeomorph witnessNonminPhase_relDegOne
      (witnessNormalDiffeomorph_eq witnessNonminPhaseDrift)
      (s := Set.univ) (t := t) (u := u) (x := x)
      (η := fun s ↦ witnessInternalCoord (x s))
      (z := fun s ↦ normalOutputCoord witnessNonminPhaseDrift witnessInternalOutput 1 (x s))
      Filter.univ_mem (fun _ _ ↦ TopologicalSpace.Opens.mem_top _) (fun _ _ ↦ rfl)
    obtain ⟨hfT, hgT⟩ := witnessInternal_lieDeriv witnessNonminPhaseDrift (x t)
    have hdrift : witnessNonminPhaseDrift (x t) 0 =
        witnessInternalCoord (x t) +
          normalOutputCoord witnessNonminPhaseDrift witnessInternalOutput 1 (x t) 0 := rfl
    have hdec := witness_decoupling_cancel (f := witnessNonminPhaseDrift) (fun _ ↦ rfl) (x t) u
    simpa only [hfT, hgT, smul_zero, add_zero, hdrift, Nat.sub_self, hdec] using hiff
  · intro x
    refine ⟨fun t ↦ ?_, fun _ ↦ rfl, ?_, fun _ ↦ rfl, fun hη₀ ↦ ?_⟩
    · have h0 : HasDerivAt (fun s : ℝ ↦ η₀ * Real.exp s) (η₀ * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul η₀
      have hpi : HasDerivAt x ![η₀ * Real.exp t, 0] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa [x] using h0
        · simpa [x] using hasDerivAt_const t (0 : ℝ)
      refine hpi.congr_deriv ?_
      ext i; fin_cases i <;> simp [x, witnessNonminPhaseDrift]
    · simp [x, witnessInternalCoord]
    · have habs : (fun t : ℝ ↦ |witnessInternalCoord (x t)|) = fun t ↦ |η₀| * Real.exp t := by
        funext t; change |η₀ * Real.exp t| = _; rw [abs_mul, abs_of_pos (Real.exp_pos t)]
      rw [habs]
      exact Real.tendsto_exp_atTop.const_mul_atTop (abs_pos.mpr hη₀)

/-- **Minimum-phase internal stability witness** (`η' = -η + z₀, z₀' = u, y = z₀`):
1. Under `witnessNormalDiffeomorph`, a trajectory `x` solves the system if and only if
   `η' = -η + z₀` and `z' = brunovskyA 1 *ᵥ z + u • brunovskyB 1`.
2. For every `η₀ : ℝ`, `x(t) = ![η₀ * exp (-t), 0]` solves the zero-input (`u = 0`) ODE with
   `y(t) = 0` for all `t : ℝ`, `η(0) = η₀`, `η(t) = η₀ * exp (-t)`, and `η(t) → 0` as `t → +∞`. -/
theorem witnessMinPhase_normalForm_and_convergence :
    (∀ (x : ℝ → Fin 2 → ℝ) (u t : ℝ),
      HasDerivAt x (witnessMinPhaseDrift (x t) + u • witnessInternalInput (x t)) t ↔
        HasDerivAt (fun s ↦ witnessInternalCoord (x s))
          (-witnessInternalCoord (x t) +
            normalOutputCoord witnessMinPhaseDrift witnessInternalOutput 1 (x t) 0) t ∧
        HasDerivAt (fun s ↦ normalOutputCoord witnessMinPhaseDrift witnessInternalOutput 1 (x s))
          (Matrix.brunovskyA 1 *ᵥ
              normalOutputCoord witnessMinPhaseDrift witnessInternalOutput 1 (x t) +
            u • Matrix.brunovskyB 1) t) ∧
    (∀ η₀ : ℝ,
      let x : ℝ → Fin 2 → ℝ := fun t ↦ ![η₀ * Real.exp (-t), 0]
      (∀ t : ℝ, HasDerivAt x (witnessMinPhaseDrift (x t) + 0 • witnessInternalInput (x t)) t) ∧
        (∀ t : ℝ, witnessInternalOutput (x t) = 0) ∧
        witnessInternalCoord (x 0) = η₀ ∧
        (∀ t : ℝ, witnessInternalCoord (x t) = η₀ * Real.exp (-t)) ∧
        Tendsto (fun t ↦ witnessInternalCoord (x t)) atTop (𝓝 0)) := by
  refine ⟨fun x u t ↦ ?_, fun η₀ ↦ ?_⟩
  · have hiff := hasDerivAt_iff_normalForm_diffeomorph (n := ∞) (by simp)
      witnessNormalDiffeomorph witnessMinPhase_relDegOne
      (witnessNormalDiffeomorph_eq witnessMinPhaseDrift)
      (s := Set.univ) (t := t) (u := u) (x := x)
      (η := fun s ↦ witnessInternalCoord (x s))
      (z := fun s ↦ normalOutputCoord witnessMinPhaseDrift witnessInternalOutput 1 (x s))
      Filter.univ_mem (fun _ _ ↦ TopologicalSpace.Opens.mem_top _) (fun _ _ ↦ rfl)
    obtain ⟨hfT, hgT⟩ := witnessInternal_lieDeriv witnessMinPhaseDrift (x t)
    have hdrift : witnessMinPhaseDrift (x t) 0 =
        -witnessInternalCoord (x t) +
          normalOutputCoord witnessMinPhaseDrift witnessInternalOutput 1 (x t) 0 := rfl
    have hdec := witness_decoupling_cancel (f := witnessMinPhaseDrift) (fun _ ↦ rfl) (x t) u
    simpa only [hfT, hgT, smul_zero, add_zero, hdrift, Nat.sub_self, hdec] using hiff
  · intro x
    refine ⟨fun t ↦ ?_, fun _ ↦ rfl, ?_, fun _ ↦ rfl, ?_⟩
    · have h0 : HasDerivAt (fun s : ℝ ↦ η₀ * Real.exp (-s)) (-(η₀ * Real.exp (-t))) t := by
        simpa [mul_neg, mul_one] using ((hasDerivAt_neg t).exp).const_mul η₀
      have hpi : HasDerivAt x ![-(η₀ * Real.exp (-t)), 0] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa [x] using h0
        · simpa [x] using hasDerivAt_const t (0 : ℝ)
      refine hpi.congr_deriv ?_
      ext i; fin_cases i <;> simp [x, witnessMinPhaseDrift]
    · simp [x, witnessInternalCoord]
    · change Tendsto (fun t ↦ η₀ * Real.exp (-t)) atTop (𝓝 0)
      simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul η₀

end ZeroDynamicsWitnesses

end Dynamics
