module

public import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Topology.Compactness.Compact

/-!
# Global Existence and Uniqueness for Time-Dependent Globally Lipschitz ODEs

This module establishes global existence, uniqueness, and the canonical two-parameter evolution
flow $\Phi^f_{t_0, t}(x_0)$ for time-dependent ordinary differential equations
$\dot{\alpha}(t) = f(t, \alpha(t))$ on a real Banach space $E$, assuming that $f(t, \cdot)$ is
globally $K$-Lipschitz uniformly in $t \in \mathbb{R}$ and $t \mapsto f(t, x)$ is continuous for
every $x \in E$.

## Mathematical summary

Given a time-dependent vector field $f \colon \mathbb{R} \to E \to E$ on a real Banach space $E$
such that `∀ t, LipschitzWith K (f t)` for some $K \in \mathbb{R}_{\ge 0}$ and
`∀ x, Continuous (fun t ↦ f t x)`:

1. **Global uniqueness (`ODE.eq_of_hasDerivAt_of_lipschitzWith`)**: any two global solutions
   $\alpha, \beta \colon \mathbb{R} \to E$ of $\dot{\alpha}(t) = f(t, \alpha(t))$ agreeing at a
   single time $t_0 \in \mathbb{R}$ coincide everywhere on $\mathbb{R}$.
2. **Uniform-step Picard–Lindelöf extension and global existence
   (`ODE.exists_forall_hasDerivAt_of_lipschitzWith`,
   `ODE.existsUnique_hasDerivAt_of_lipschitzWith`)**: setting $\delta = (2(K + 1))^{-1} > 0$, we
   have $K \delta \le 1/2$. Around any $(t_1, x_1) \in \mathbb{R} \times E$, continuity of
   $t \mapsto \|f(t, x_1)\|$ on the compact interval $[t_1 - \delta, t_1 + \delta]$ yields a
   uniform bound $M \ge 0$; taking spatial radius $a = 2 M \delta$ and slope bound
   $L = M + K a$ satisfies `IsPicardLindelof` on $[t_1 - \delta, t_1 + \delta]$ since
   $L \delta = M \delta + (K \delta) a \le a / 2 + a / 2 = a$. Iteratively extending both forward
   and backward by $\delta$ and gluing piecewise derivatives produces solutions on
   $[t_0 - (n + 1)\delta, t_0 + (n + 1)\delta]$ for every $n \in \mathbb{N}$; uniqueness on
   overlapping open intervals assembles these into a unique global solution on $\mathbb{R}$.
3. **Two-parameter evolution flow (`ODE.timeDependentFlow`)**: selecting the unique global
   solution when one exists (defaulting to $x_0$ otherwise) yields a canonical evolution map
   satisfying the initial condition $\Phi^f_{t_0, t_0}(x_0) = x_0$ (`ODE.timeDependentFlow_self`),
   the differential equation $\frac{d}{dt}\Phi^f_{t_0, t}(x_0) = f(t, \Phi^f_{t_0, t}(x_0))$
   (`ODE.hasDerivAt_timeDependentFlow`), global uniqueness
   (`ODE.eq_timeDependentFlow_of_hasDerivAt`), the cocycle / propagator identity
   $\Phi^f_{t_1, t_2}(\Phi^f_{t_0, t_1}(x_0)) = \Phi^f_{t_0, t_2}(x_0)$
   (`ODE.timeDependentFlow_trans`), and two-sided inversion (`ODE.timeDependentFlow_inv`).

## Main declarations

* `ODE.eq_of_hasDerivAt_of_lipschitzWith`: global uniqueness on `ℝ` for uniformly Lipschitz
  time-dependent ODEs.
* `ODE.exists_forall_hasDerivAt_of_lipschitzWith`: global existence on `ℝ` for continuous-in-time,
  uniformly globally Lipschitz time-dependent ODEs.
* `ODE.existsUnique_hasDerivAt_of_lipschitzWith`: combined global existence and uniqueness on `ℝ`.
* `ODE.timeDependentFlow`: canonical two-parameter evolution flow
  `f ↦ t₀ ↦ t ↦ x₀ ↦ Φ^f_{t₀, t}(x₀)`.
* `ODE.timeDependentFlow_self`: initial condition `timeDependentFlow f t₀ t₀ x₀ = x₀`.
* `ODE.hasDerivAt_timeDependentFlow`: everywhere time-differentiability along trajectories.
* `ODE.eq_timeDependentFlow_of_hasDerivAt`: global uniqueness against `timeDependentFlow`.
* `ODE.timeDependentFlow_trans`, `ODE.timeDependentFlow_inv`: two-parameter cocycle and inversion
  identities.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Umberto Casti, Sandro Zampieri, *Anti-windup design for internal model online constrained
  optimization*, arXiv:2505.07384 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

universe u

namespace ODE

section Construction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform Picard–Lindelöf step radius $\delta(K) = (2(K + 1))^{-1} > 0$. -/
private def tdStepRadius (K : ℝ≥0) : ℝ :=
  1 / (2 * ((K : ℝ) + 1))

private lemma tdStepRadius_pos (K : ℝ≥0) : 0 < tdStepRadius K := by
  unfold tdStepRadius
  positivity

private lemma mul_tdStepRadius_le_half (K : ℝ≥0) : (K : ℝ) * tdStepRadius K ≤ 1 / 2 := by
  unfold tdStepRadius
  have hpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [K.coe_nonneg]

/-- Piecewise gluing of two `HasDerivWithinAt` solutions of $\dot{\gamma}(t) = f(t, \gamma(t))$
on adjacent closed intervals `[p, q]` and `[q, r]` agreeing at the junction `q`. -/
private lemma hasDerivWithinAt_Icc_piecewise_timeDep {f : ℝ → E → E} {p q r : ℝ}
    (hpq : p ≤ q) (hqr : q ≤ r) {γ₁ γ₂ : ℝ → E} (hjoin : γ₁ q = γ₂ q)
    (hγ₁ : ∀ t ∈ Set.Icc p q, HasDerivWithinAt γ₁ (f t (γ₁ t)) (Set.Icc p q) t)
    (hγ₂ : ∀ t ∈ Set.Icc q r, HasDerivWithinAt γ₂ (f t (γ₂ t)) (Set.Icc q r) t) :
    ∀ t ∈ Set.Icc p r,
      HasDerivWithinAt (fun s ↦ if s ≤ q then γ₁ s else γ₂ s)
        (f t (if t ≤ q then γ₁ t else γ₂ t)) (Set.Icc p r) t := by
  let γ : ℝ → E := fun s ↦ if s ≤ q then γ₁ s else γ₂ s
  have heq₁ : Set.EqOn γ γ₁ (Set.Icc p q) := fun s hs ↦ by
    simp only [γ, hs.2, ↓reduceIte]
  have heq₂ : Set.EqOn γ γ₂ (Set.Icc q r) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp only [γ, le_rfl, ↓reduceIte, hjoin]
    · simp only [γ, not_le.mpr hgt, ↓reduceIte]
  intro t ht
  rcases lt_trichotomy t q with hlt | rfl | hgt
  · have hnhds : Set.Icc p q ∈ 𝓝[Set.Icc p r] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio q, isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, le_of_lt hs1⟩⟩
    have hd : HasDerivWithinAt γ₁ (f t (γ₁ t)) (Set.Icc p r) t :=
      (hγ₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    have hval : γ t = γ₁ t := heq₁ ⟨ht.1, hlt.le⟩
    exact (hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem hnhds fun s hs ↦ heq₁ hs) hval).congr_deriv
      (congrArg (f t) hval.symm)
  · have hd₁ : HasDerivWithinAt γ (f t (γ t)) (Set.Icc p t) t :=
      ((hγ₁ t ⟨hpq, le_rfl⟩).congr heq₁ (heq₁ ⟨hpq, le_rfl⟩)).congr_deriv
        (congrArg (f t) (heq₁ ⟨hpq, le_rfl⟩).symm)
    have hd₂ : HasDerivWithinAt γ (f t (γ t)) (Set.Icc t r) t :=
      ((hγ₂ t ⟨le_rfl, hqr⟩).congr heq₂ (heq₂ ⟨le_rfl, hqr⟩)).congr_deriv
        (congrArg (f t) (heq₂ ⟨le_rfl, hqr⟩).symm)
    simpa only [Set.Icc_union_Icc_eq_Icc hpq hqr] using hd₁.union hd₂
  · have hnhds : Set.Icc q r ∈ 𝓝[Set.Icc p r] t :=
      mem_nhdsWithin.mpr ⟨Set.Ioi q, isOpen_Ioi, hgt, fun s ⟨hs1, hs2⟩ ↦ ⟨le_of_lt hs1, hs2.2⟩⟩
    have hd : HasDerivWithinAt γ₂ (f t (γ₂ t)) (Set.Icc p r) t :=
      (hγ₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnhds
    have hval : γ t = γ₂ t := heq₂ ⟨hgt.le, ht.2⟩
    exact (hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem hnhds fun s hs ↦ heq₂ hs) hval).congr_deriv
      (congrArg (f t) hval.symm)

section Complete

variable [CompleteSpace E]

/-- One-step local Picard–Lindelöf solution on `[t₁ - δ(K), t₁ + δ(K)]` passing through `x₁`
at time `t₁`. -/
private lemma exists_local_step_sol {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₁ : ℝ) (x₁ : E) :
    ∃ β : ℝ → E, β t₁ = x₁ ∧
      ∀ t ∈ Set.Icc (t₁ - tdStepRadius K) (t₁ + tdStepRadius K),
        HasDerivWithinAt β (f t (β t))
          (Set.Icc (t₁ - tdStepRadius K) (t₁ + tdStepRadius K)) t := by
  let δ : ℝ := tdStepRadius K
  have hδ : 0 < δ := tdStepRadius_pos K
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := mul_tdStepRadius_le_half K
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont x₁).continuousOn
  let M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  let a : ℝ≥0 := ⟨2 * (M : ℝ) * δ, by positivity⟩
  let L : ℝ≥0 := M + K * a
  have ht₁_mem : t₁ ∈ Set.Icc (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof f (⟨t₁, ht₁_mem⟩ : Set.Icc (t₁ - δ) (t₁ + δ)) x₁ a 0 L K := by
    refine
      { lipschitzOnWith := fun t _ ↦ (hf_lip t).lipschitzOnWith
        continuousOn := fun x _ ↦ (hf_cont x).continuousOn
        norm_le := fun t ht z hz ↦ ?_
        mul_max_le := ?_ }
    · rw [Metric.mem_closedBall] at hz
      have hf₁ : ‖f t x₁‖ ≤ (M : ℝ) := (hC t ht).trans (le_max_left C 0)
      have hlip : ‖f t z - f t x₁‖ ≤ (K : ℝ) * (a : ℝ) := by
        rw [← dist_eq_norm]
        exact ((hf_lip t).dist_le_mul z x₁).trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
      have htri : ‖f t z‖ ≤ ‖f t x₁‖ + ‖f t z - f t x₁‖ := by
        simpa using norm_add_le (f t x₁) (f t z - f t x₁)
      change ‖f t z‖ ≤ (M : ℝ) + (K : ℝ) * (a : ℝ)
      linarith
    · have hmax : max (t₁ + δ - t₁) (t₁ - (t₁ - δ)) = δ := by simp
      have h1 : ((M : ℝ) + (K : ℝ) * (a : ℝ)) * δ =
          (1 / 2) * (a : ℝ) + ((K : ℝ) * δ) * (a : ℝ) := by
        change ((M : ℝ) + (K : ℝ) * (2 * (M : ℝ) * δ)) * δ =
          (1 / 2) * (2 * (M : ℝ) * δ) + ((K : ℝ) * δ) * (2 * (M : ℝ) * δ)
        ring
      have h2 : ((K : ℝ) * δ) * (a : ℝ) ≤ (1 / 2) * (a : ℝ) :=
        mul_le_mul_of_nonneg_right hKδ a.coe_nonneg
      change ((M : ℝ) + (K : ℝ) * (a : ℝ)) * max (t₁ + δ - t₁) (t₁ - (t₁ - δ)) ≤ (a : ℝ) - 0
      rw [hmax, h1]
      linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Iterated symmetric-interval solutions on `[t₀ - (n + 1) * δ(K), t₀ + (n + 1) * δ(K)]`
for every `n : ℕ`. -/
private lemma exists_symmetric_step_sol {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ : ℝ) (x₀ : E) (n : ℕ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Set.Icc (t₀ - ((n + 1 : ℕ) : ℝ) * tdStepRadius K)
          (t₀ + ((n + 1 : ℕ) : ℝ) * tdStepRadius K),
        HasDerivWithinAt α (f t (α t))
          (Set.Icc (t₀ - ((n + 1 : ℕ) : ℝ) * tdStepRadius K)
            (t₀ + ((n + 1 : ℕ) : ℝ) * tdStepRadius K)) t := by
  induction n with
  | zero =>
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
      exists_local_step_sol hf_lip hf_cont t₀ x₀
  | succ n ih =>
    let δ : ℝ := tdStepRadius K
    have hδ : 0 < δ := tdStepRadius_pos K
    let p : ℝ := t₀ - ((n + 1 : ℕ) : ℝ) * δ
    let q : ℝ := t₀ + ((n + 1 : ℕ) : ℝ) * δ
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * δ := by positivity
    have hp_lt_t₀ : p < t₀ := by dsimp [p]; linarith
    have ht₀q : t₀ ≤ q := by dsimp [q]; linarith
    have hpq_lt : p < q := by dsimp [p, q]; linarith
    obtain ⟨α, hα₀, hαd⟩ := ih
    obtain ⟨βL, hβL_eq, hβL_d⟩ := exists_local_step_sol hf_lip hf_cont p (α p)
    obtain ⟨βR, hβR_eq, hβR_d⟩ := exists_local_step_sol hf_lip hf_cont q (α q)
    have hsubL : Set.Icc (p - δ) p ⊆ Set.Icc (p - δ) (p + δ) :=
      Set.Icc_subset_Icc_right (by linarith)
    have hsubR : Set.Icc q (q + δ) ⊆ Set.Icc (q - δ) (q + δ) :=
      Set.Icc_subset_Icc_left (by linarith)
    have hβL_d' : ∀ t ∈ Set.Icc (p - δ) p,
        HasDerivWithinAt βL (f t (βL t)) (Set.Icc (p - δ) p) t :=
      fun t ht ↦ (hβL_d t (hsubL ht)).mono hsubL
    have hβR_d' : ∀ t ∈ Set.Icc q (q + δ),
        HasDerivWithinAt βR (f t (βR t)) (Set.Icc q (q + δ)) t :=
      fun t ht ↦ (hβR_d t (hsubR ht)).mono hsubR
    let γ₁ : ℝ → E := fun s ↦ if s ≤ p then βL s else α s
    have hγ₁_d : ∀ t ∈ Set.Icc (p - δ) q,
        HasDerivWithinAt γ₁ (f t (γ₁ t)) (Set.Icc (p - δ) q) t :=
      hasDerivWithinAt_Icc_piecewise_timeDep (by linarith) hpq_lt.le hβL_eq hβL_d' hαd
    have hγ₁_q : γ₁ q = βR q := by
      simp only [γ₁, not_le.mpr hpq_lt, ↓reduceIte, hβR_eq]
    have hγ₁_t₀ : γ₁ t₀ = x₀ := by
      simp only [γ₁, not_le.mpr hp_lt_t₀, ↓reduceIte, hα₀]
    let γ₂ : ℝ → E := fun s ↦ if s ≤ q then γ₁ s else βR s
    have hγ₂_d : ∀ t ∈ Set.Icc (p - δ) (q + δ),
        HasDerivWithinAt γ₂ (f t (γ₂ t)) (Set.Icc (p - δ) (q + δ)) t :=
      hasDerivWithinAt_Icc_piecewise_timeDep (by linarith) (by linarith) hγ₁_q hγ₁_d hβR_d'
    have hleft : p - δ = t₀ - ((n + 1 + 1 : ℕ) : ℝ) * δ := by
      dsimp [p]
      push_cast
      ring
    have hright : q + δ = t₀ + ((n + 1 + 1 : ℕ) : ℝ) * δ := by
      dsimp [q]
      push_cast
      ring
    refine ⟨γ₂, ?_, ?_⟩
    · simp only [γ₂, ht₀q, ↓reduceIte, hγ₁_t₀]
    · rw [← hleft, ← hright]
      exact hγ₂_d

end Complete

end Construction

section GlobalTheory

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Global uniqueness**: any two global solutions `α, β : ℝ → E` of
$\dot{\alpha}(t) = f(t, \alpha(t))$ for a uniformly `K`-Lipschitz time-dependent vector field `f`
that agree at some `t₀ : ℝ` are equal everywhere on `ℝ`. -/
theorem eq_of_hasDerivAt_of_lipschitzWith {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t)) {α β : ℝ → E} {t₀ : ℝ}
    (heq : α t₀ = β t₀) (hα : ∀ t : ℝ, HasDerivAt α (f t (α t)) t)
    (hβ : ∀ t : ℝ, HasDerivAt β (f t (β t)) t) : α = β :=
  ODE_solution_unique_univ (v := f) (s := fun _ ↦ Set.univ)
    (fun t ↦ (hf_lip t).lipschitzOnWith) (fun t ↦ ⟨hα t, trivial⟩)
    (fun t ↦ ⟨hβ t, trivial⟩) heq

/-- **Global existence**: every time-dependent vector field `f : ℝ → E → E` on a real Banach space
that is globally `K`-Lipschitz uniformly in `t` and continuous in `t` for each fixed `x : E`
admits a global solution on `ℝ` passing through `(t₀, x₀)`. -/
theorem exists_forall_hasDerivAt_of_lipschitzWith [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt α (f t (α t)) t := by
  let δ : ℝ := tdStepRadius K
  have hδ : 0 < δ := tdStepRadius_pos K
  let rad : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * δ
  have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ by dsimp [rad]; positivity
  let sol : ℕ → ℝ → E := fun n ↦
    (exists_symmetric_step_sol hf_lip hf_cont t₀ x₀ n).choose
  have hsol_t₀ : ∀ n : ℕ, sol n t₀ = x₀ := fun n ↦
    (exists_symmetric_step_sol hf_lip hf_cont t₀ x₀ n).choose_spec.1
  have hsol_deriv : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Ioo (t₀ - rad n) (t₀ + rad n) →
      HasDerivAt (sol n) (f t (sol n t)) t := fun n t ht ↦
    ((exists_symmetric_step_sol hf_lip hf_cont t₀ x₀ n).choose_spec.2 t
      (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hsol_agree : ∀ (n₁ n₂ : ℕ) {t : ℝ},
      t ∈ Set.Ioo (t₀ - rad n₁) (t₀ + rad n₁) →
      t ∈ Set.Ioo (t₀ - rad n₂) (t₀ + rad n₂) →
      sol n₁ t = sol n₂ t := by
    have hle : ∀ (m n : ℕ) {t : ℝ}, m ≤ n →
        t ∈ Set.Ioo (t₀ - rad m) (t₀ + rad m) → sol m t = sol n t := by
      intro m n t hmn ht
      have hrad_le : rad m ≤ rad n := by
        dsimp [rad]
        gcongr
      have hsub : Set.Ioo (t₀ - rad m) (t₀ + rad m) ⊆ Set.Ioo (t₀ - rad n) (t₀ + rad n) :=
        Set.Ioo_subset_Ioo (by linarith) (by linarith)
      have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - rad m) (t₀ + rad m) :=
        ⟨by linarith [hrad_pos m], by linarith [hrad_pos m]⟩
      exact ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ ↦ Set.univ)
        (fun s _ ↦ (hf_lip s).lipschitzOnWith) ht₀_mem
        (fun s hs ↦ ⟨hsol_deriv m hs, trivial⟩)
        (fun s hs ↦ ⟨hsol_deriv n (hsub hs), trivial⟩)
        (by rw [hsol_t₀ m, hsol_t₀ n]) ht
    intro n₁ n₂ t ht₁ ht₂
    rcases le_total n₁ n₂ with h | h
    · exact hle n₁ n₂ h ht₁
    · exact (hle n₂ n₁ h ht₂).symm
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil (|t - t₀| / δ)
  have hmem_idx : ∀ t : ℝ, t ∈ Set.Ioo (t₀ - rad (idx t)) (t₀ + rad (idx t)) := by
    intro t
    have hlt : |t - t₀| < rad (idx t) := by
      dsimp [rad, idx]
      have h1 : |t - t₀| / δ ≤ (Nat.ceil (|t - t₀| / δ) : ℝ) := Nat.le_ceil _
      have h2 : |t - t₀| ≤ (Nat.ceil (|t - t₀| / δ) : ℝ) * δ := (div_le_iff₀ hδ).mp h1
      push_cast
      linarith
    rw [abs_lt] at hlt
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  let α : ℝ → E := fun t ↦ sol (idx t) t
  refine ⟨α, hsol_t₀ (idx t₀), fun t ↦ ?_⟩
  let n : ℕ := idx t
  have ht_mem : t ∈ Set.Ioo (t₀ - rad n) (t₀ + rad n) := hmem_idx t
  have hev : α =ᶠ[𝓝 t] sol n := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    exact hsol_agree (idx s) n (hmem_idx s) hs
  have hval : α t = sol n t := rfl
  have hd : HasDerivAt (sol n) (f t (α t)) t := by
    rw [hval]
    exact hsol_deriv n ht_mem
  exact hd.congr_of_eventuallyEq hev

/-- **Global existence and uniqueness**: a continuous-in-time, uniformly globally Lipschitz
time-dependent vector field `f : ℝ → E → E` on a real Banach space admits a unique global solution
on `ℝ` with prescribed initial value `α t₀ = x₀`. -/
theorem existsUnique_hasDerivAt_of_lipschitzWith [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ : ℝ) (x₀ : E) :
    ∃! α : ℝ → E, α t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt α (f t (α t)) t := by
  obtain ⟨α, hα₀, hαd⟩ := exists_forall_hasDerivAt_of_lipschitzWith hf_lip hf_cont t₀ x₀
  exact ⟨α, ⟨hα₀, hαd⟩, fun β ⟨hβ₀, hβd⟩ ↦
    eq_of_hasDerivAt_of_lipschitzWith hf_lip (hβ₀.trans hα₀.symm) hβd hαd⟩

/-- Canonical two-parameter evolution flow $\Phi^f_{t_0, t}(x_0)$ of a time-dependent vector field
`f : ℝ → E → E`: when a global solution `α : ℝ → E` with `α t₀ = x₀` exists, this selects a chosen
global solution evaluated at `t`; otherwise it defaults to `x₀`. -/
def timeDependentFlow (f : ℝ → E → E) (t₀ t : ℝ) (x₀ : E) : E :=
  @dite _ (∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ s : ℝ, HasDerivAt α (f s (α s)) s)
    (Classical.propDecidable _)
    (fun h ↦ h.choose t)
    (fun _ ↦ x₀)

/-- At `t = t₀`, `ODE.timeDependentFlow` evaluates to the initial state `x₀`. -/
@[simp, grind =]
theorem timeDependentFlow_self (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) :
    timeDependentFlow f t₀ t₀ x₀ = x₀ := by
  unfold timeDependentFlow
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

/-- For a continuous-in-time, uniformly globally Lipschitz vector field `f : ℝ → E → E`, the
trajectory `s ↦ timeDependentFlow f t₀ s x₀` solves $\dot{\alpha}(t) = f(t, \alpha(t))$ at every
`t : ℝ`. -/
theorem hasDerivAt_timeDependentFlow [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ timeDependentFlow f t₀ s x₀)
      (f t (timeDependentFlow f t₀ t x₀)) t := by
  have hex : ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ s : ℝ, HasDerivAt α (f s (α s)) s :=
    exists_forall_hasDerivAt_of_lipschitzWith hf_lip hf_cont t₀ x₀
  have hflow : ∀ s : ℝ, timeDependentFlow f t₀ s x₀ = hex.choose s := fun s ↦ by
    unfold timeDependentFlow
    split_ifs with h
    · rfl
    · exact absurd hex h
  have hfun : (fun s ↦ timeDependentFlow f t₀ s x₀) = hex.choose := funext hflow
  rw [hfun, hflow t]
  exact hex.choose_spec.2 t

/-- Any global solution `α : ℝ → E` of a uniformly globally Lipschitz time-dependent ODE with
`α t₀ = x₀` coincides everywhere with `t ↦ timeDependentFlow f t₀ t x₀`. -/
theorem eq_timeDependentFlow_of_hasDerivAt {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t)) {α : ℝ → E} {t₀ : ℝ} {x₀ : E}
    (hα₀ : α t₀ = x₀) (hα : ∀ s : ℝ, HasDerivAt α (f s (α s)) s) (t : ℝ) :
    α t = timeDependentFlow f t₀ t x₀ := by
  have hex : ∃ β : ℝ → E, β t₀ = x₀ ∧ ∀ s : ℝ, HasDerivAt β (f s (β s)) s := ⟨α, hα₀, hα⟩
  have hflow : timeDependentFlow f t₀ t x₀ = hex.choose t := by
    unfold timeDependentFlow
    split_ifs with h
    · rfl
    · exact absurd hex h
  rw [hflow]
  exact congrFun (eq_of_hasDerivAt_of_lipschitzWith hf_lip
    (hα₀.trans hex.choose_spec.1.symm) hα hex.choose_spec.2) t

/-- **Two-parameter cocycle / propagator law**: evolving from `(t₀, x₀)` to `t₁` and then from
`(t₁, Φ^f_{t₀, t₁}(x₀))` to `t₂` equals evolving directly from `(t₀, x₀)` to `t₂`. -/
theorem timeDependentFlow_trans [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ t₁ t₂ : ℝ) (x₀ : E) :
    timeDependentFlow f t₁ t₂ (timeDependentFlow f t₀ t₁ x₀) =
      timeDependentFlow f t₀ t₂ x₀ :=
  (eq_timeDependentFlow_of_hasDerivAt hf_lip rfl
    (hasDerivAt_timeDependentFlow hf_lip hf_cont t₀ x₀) t₂).symm

/-- **Two-sided inversion**: evolving from `t₀` to `t₁` and back from `t₁` to `t₀` recovers the
initial state `x₀`. -/
theorem timeDependentFlow_inv [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ t₁ : ℝ) (x₀ : E) :
    timeDependentFlow f t₁ t₀ (timeDependentFlow f t₀ t₁ x₀) = x₀ := by
  rw [timeDependentFlow_trans hf_lip hf_cont, timeDependentFlow_self]

end GlobalTheory

end ODE
