/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.AlteringDistance

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bivariate Auxiliary Functions (Choudhury–Dutta Condition-A)

This module develops bivariate auxiliary distance-control functions on
$\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$ satisfying Choudhury and Dutta's Condition-A.

1. **Predicate and carrier set**: continuity on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$,
   coordinatewise monotonicity, vanishing at $(0, 0)$, and first-coordinate zero reflection
   $\psi(t, 0) = 0 \implies t = 0$.
2. **Structural properties and diagonal bridge**: joint monotonicity, unconditional
   first-coordinate zero reflection ($\psi(s, t) = 0 \implies s = 0$), and diagonal reduction to
   Khan–Swaleh–Sessa altering distance functions.
3. **Canonical parametric families and sharpness obstructions**: power sums
   $(s, t) \mapsto s^p + t^q$, power maxima $(s, t) \mapsto \max\{s^p, t^q\}$, weighted power sums
   $(s, t) \mapsto (s^p + r t^q)^\lambda$, and boundary counterexamples showing necessity of the
   zero-reflection and origin-vanishing conditions.

## Main definitions

- `IsBivariateAuxiliary`: predicate for Choudhury–Dutta bivariate auxiliary functions satisfying
  Condition-A on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$.
- `bivariateAuxiliarySet`: the set $\Psi$ of all bivariate auxiliary functions on
  $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$.

## Main results

- `IsBivariateAuxiliary.monotone`, `IsBivariateAuxiliary.fst_eq_zero_of_eq_zero`,
  `IsBivariateAuxiliary.isAlteringDistance_diag`, `IsBivariateAuxiliary.tendsto_diag_zero_iff`,
  `IsBivariateAuxiliary.comp_alteringDistance`, `isBivariateAuxiliary_fst`: structural closure,
  unconditional first-coordinate zero reflection, and diagonal altering-distance reduction.
- `isBivariateAuxiliary_rpow_add`, `isBivariateAuxiliary_max_rpow`,
  `isBivariateAuxiliary_rpow_add_mul_rpow`, `not_isBivariateAuxiliary_mul_add_snd`,
  `not_isBivariateAuxiliary_rpow_add_mul_rpow_zero_of_ne_zero`: canonical parametric families and
  boundary sharpness counterexamples.

## References

- B. S. Choudhury and P. N. Dutta, *A unified fixed point result in metric spaces involving a two
  variable function* (2000), Filomat 14, 43–48, Zbl 1012.54047.
- M. S. Khan, M. Swaleh, and S. Sessa, *Fixed point theorems by altering distances between the
  points* (1984), Bulletin of the Australian Mathematical Society 30, 1–9,
  doi:10.1017/s0004972700001659.
- R. P. Agarwal, M. Meehan, and D. O'Regan, *Fixed Point Theory and Applications* (2001),
  Cambridge University Press, ISBN 9780521802505, doi:10.1017/cbo9780511543005.
- V. Berinde, *Iterative Approximation of Fixed Points* (2007), Springer, ISBN 9783540722335,
  doi:10.1007/978-3-540-72234-2.
* Babu G. V. R., Alemayehu G. Negash, Meaza F. Bogale, *Common Fixed Points for Weakly
  Compatible Mappings via Bivariate Auxiliary Functions*, arXiv:2508.08260 (2025) (source
  licensed under CC BY 4.0).

## Tags

fixed point, bivariate auxiliary function, Condition-A, altering distance, Choudhury–Dutta
-/

public section

open Set Filter Function
open scoped NNReal

section BivariateAuxiliary

variable {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0}

/-- A map $\psi : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ satisfies
Choudhury and Dutta's *Condition-A* (`IsBivariateAuxiliary`) if $\psi$ is continuous,
nondecreasing in each coordinate separately, vanishes at $(0, 0)$, and satisfies
$\psi(t, 0) = 0 \implies t = 0$. -/
@[expose]
def IsBivariateAuxiliary (ψ : ℝ≥0 × ℝ≥0 → ℝ≥0) : Prop :=
  Continuous ψ ∧ (∀ t, Monotone fun s ↦ ψ (s, t)) ∧ (∀ s, Monotone fun t ↦ ψ (s, t)) ∧
    ψ (0, 0) = 0 ∧ ∀ t, ψ (t, 0) = 0 → t = 0

/-- Unfolding identity for `IsBivariateAuxiliary`. -/
lemma isBivariateAuxiliary_def (ψ : ℝ≥0 × ℝ≥0 → ℝ≥0) :
    IsBivariateAuxiliary ψ =
      (Continuous ψ ∧ (∀ t, Monotone fun s ↦ ψ (s, t)) ∧ (∀ s, Monotone fun t ↦ ψ (s, t)) ∧
        ψ (0, 0) = 0 ∧ ∀ t, ψ (t, 0) = 0 → t = 0) := rfl

/-- Unfolding characterization of `IsBivariateAuxiliary ψ`. -/
lemma isBivariateAuxiliary_iff :
    IsBivariateAuxiliary ψ ↔
      Continuous ψ ∧ (∀ t, Monotone fun s ↦ ψ (s, t)) ∧ (∀ s, Monotone fun t ↦ ψ (s, t)) ∧
        ψ (0, 0) = 0 ∧ ∀ t, ψ (t, 0) = 0 → t = 0 := Iff.rfl

/-- The set $\Psi$ of all Choudhury–Dutta bivariate auxiliary functions on
$\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
@[expose]
def bivariateAuxiliarySet : Set (ℝ≥0 × ℝ≥0 → ℝ≥0) := {ψ | IsBivariateAuxiliary ψ}

/-- Unfolding identity for `bivariateAuxiliarySet`. -/
lemma bivariateAuxiliarySet_def : bivariateAuxiliarySet = {ψ | IsBivariateAuxiliary ψ} := rfl

/-- Membership characterization for `bivariateAuxiliarySet`. -/
@[simp, grind =]
lemma mem_bivariateAuxiliarySet_iff : ψ ∈ bivariateAuxiliarySet ↔ IsBivariateAuxiliary ψ :=
  Iff.rfl

/-- Every bivariate auxiliary function is jointly continuous on
$\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
@[fun_prop]
theorem IsBivariateAuxiliary.continuous (hψ : IsBivariateAuxiliary ψ) : Continuous ψ := hψ.1

/-- Every bivariate auxiliary function is nondecreasing in its first coordinate. -/
theorem IsBivariateAuxiliary.monotone_left (hψ : IsBivariateAuxiliary ψ) (t : ℝ≥0) :
    Monotone fun s ↦ ψ (s, t) := hψ.2.1 t

/-- Every bivariate auxiliary function is nondecreasing in its second coordinate. -/
theorem IsBivariateAuxiliary.monotone_right (hψ : IsBivariateAuxiliary ψ) (s : ℝ≥0) :
    Monotone fun t ↦ ψ (s, t) := hψ.2.2.1 s

/-- Every bivariate auxiliary function is jointly monotone with respect to the product order on
$\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
theorem IsBivariateAuxiliary.monotone (hψ : IsBivariateAuxiliary ψ) : Monotone ψ :=
  fun p q hpq ↦ (hψ.monotone_left p.2 hpq.1).trans (hψ.monotone_right q.1 hpq.2)

/-- Every bivariate auxiliary function vanishes at $(0, 0)$. -/
theorem IsBivariateAuxiliary.map_zero_zero (hψ : IsBivariateAuxiliary ψ) : ψ (0, 0) = 0 :=
  hψ.2.2.2.1

/-- Boundary zero reflection: if $\psi(t, 0) = 0$, then $t = 0$. -/
theorem IsBivariateAuxiliary.fst_eq_zero_of_map_zero_right (hψ : IsBivariateAuxiliary ψ)
    {t : ℝ≥0} (ht : ψ (t, 0) = 0) : t = 0 :=
  hψ.2.2.2.2 t ht

/-- First-coordinate zero reflection: for any $s, t \in \mathbb{R}_{\ge 0}$, $\psi(s, t) = 0$
implies $s = 0$. -/
theorem IsBivariateAuxiliary.fst_eq_zero_of_eq_zero (hψ : IsBivariateAuxiliary ψ)
    {s t : ℝ≥0} (hst : ψ (s, t) = 0) : s = 0 := by
  have hle : ψ (s, 0) ≤ ψ (s, t) := hψ.monotone_right s zero_le
  exact hψ.fst_eq_zero_of_map_zero_right (le_antisymm (hst ▸ hle) zero_le)

/-- Diagonal zero characterization: $\psi(t, t) = 0$ if and only if $t = 0$. -/
theorem IsBivariateAuxiliary.map_diag_eq_zero_iff (hψ : IsBivariateAuxiliary ψ) {t : ℝ≥0} :
    ψ (t, t) = 0 ↔ t = 0 :=
  ⟨hψ.fst_eq_zero_of_eq_zero, fun ht ↦ ht ▸ hψ.map_zero_zero⟩

/-- Diagonal positivity characterization: $0 < \psi(t, t)$ if and only if $0 < t$. -/
theorem IsBivariateAuxiliary.map_diag_pos_iff (hψ : IsBivariateAuxiliary ψ) {t : ℝ≥0} :
    0 < ψ (t, t) ↔ 0 < t := by
  simp only [pos_iff_ne_zero, ne_eq, hψ.map_diag_eq_zero_iff]

/-- The diagonal restriction $t \mapsto \psi(t, t)$ of any bivariate auxiliary function is a
Khan–Swaleh–Sessa altering distance function on $\mathbb{R}_{\ge 0}$. -/
theorem IsBivariateAuxiliary.isAlteringDistance_diag (hψ : IsBivariateAuxiliary ψ) :
    IsAlteringDistance (fun t ↦ ψ (t, t)) :=
  ⟨fun _ ↦ hψ.map_diag_eq_zero_iff,
    hψ.continuous.comp (continuous_id.prodMk continuous_id),
    fun _ _ hst ↦ hψ.monotone ⟨hst, hst⟩⟩

/-- Sequential diagonal zero reflection: $\psi(u_n, u_n) \to 0$ if and only if $u_n \to 0$. -/
theorem IsBivariateAuxiliary.tendsto_diag_zero_iff (hψ : IsBivariateAuxiliary ψ) {u : ℕ → ℝ≥0} :
    Tendsto (fun n ↦ ψ (u n, u n)) atTop (nhds 0) ↔ Tendsto u atTop (nhds 0) :=
  hψ.isAlteringDistance_diag.tendsto_atTop_zero_iff

/-- Postcomposing a bivariate auxiliary function with a Khan–Swaleh–Sessa altering distance
function yields a bivariate auxiliary function. -/
theorem IsBivariateAuxiliary.comp_alteringDistance (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsAlteringDistance φ) : IsBivariateAuxiliary (φ ∘ ψ) :=
  ⟨hφ.continuous.comp hψ.continuous,
    fun t _ _ hst ↦ hφ.monotone (hψ.monotone_left t hst),
    fun s _ _ hst ↦ hφ.monotone (hψ.monotone_right s hst),
    by simp only [Function.comp_apply, hψ.map_zero_zero, hφ.map_zero],
    fun _ ht ↦ hψ.fst_eq_zero_of_map_zero_right (hφ.map_eq_zero_iff.mp ht)⟩

/-- First-coordinate projection $(s, t) \mapsto s$ is a bivariate auxiliary function. -/
@[simp]
theorem isBivariateAuxiliary_fst : IsBivariateAuxiliary Prod.fst :=
  ⟨continuous_fst, fun _ _ _ hst ↦ hst, fun _ _ _ _ ↦ le_rfl, rfl, fun _ ht ↦ ht⟩

end BivariateAuxiliary

section CanonicalFamilies

/-- For any $p > 0$ and $q > 0$, $(s, t) \mapsto s^p + t^q$ is a bivariate auxiliary function on
$\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
theorem isBivariateAuxiliary_rpow_add {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ x.1 ^ p + x.2 ^ q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((NNReal.continuous_rpow_const hp.le).comp continuous_fst).add
      ((NNReal.continuous_rpow_const hq.le).comp continuous_snd)
  · exact fun _ _ _ hst ↦ add_le_add_left (NNReal.rpow_le_rpow hst hp.le) _
  · exact fun _ _ _ hst ↦ add_le_add_right (NNReal.rpow_le_rpow hst hq.le) _
  · simp only [NNReal.zero_rpow hp.ne', NNReal.zero_rpow hq.ne', add_zero]
  · intro t ht
    dsimp only at ht
    rw [NNReal.zero_rpow hq.ne', add_zero] at ht
    exact (NNReal.rpow_eq_zero hp.ne').mp ht

/-- For any $p > 0$ and $q > 0$, $(s, t) \mapsto \max\{s^p, t^q\}$ is a bivariate auxiliary
function on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
theorem isBivariateAuxiliary_max_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ max (x.1 ^ p) (x.2 ^ q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((NNReal.continuous_rpow_const hp.le).comp continuous_fst).max
      ((NNReal.continuous_rpow_const hq.le).comp continuous_snd)
  · exact fun _ _ _ hst ↦ max_le_max_right _ (NNReal.rpow_le_rpow hst hp.le)
  · exact fun _ _ _ hst ↦ max_le_max_left _ (NNReal.rpow_le_rpow hst hq.le)
  · simp only [NNReal.zero_rpow hp.ne', NNReal.zero_rpow hq.ne', max_self]
  · intro t ht
    dsimp only at ht
    rw [NNReal.zero_rpow hq.ne', max_eq_left zero_le] at ht
    exact (NNReal.rpow_eq_zero hp.ne').mp ht

/-- For $p, \lambda > 0$, $q \ge 0$, and $r \in \mathbb{R}_{\ge 0}$ with $r = 0 \lor q > 0$, the
weighted power sum $(s, t) \mapsto (s^p + r t^q)^\lambda$ is a bivariate auxiliary function on
$\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
theorem isBivariateAuxiliary_rpow_add_mul_rpow {p q lam : ℝ} {r : ℝ≥0}
    (hp : 0 < p) (hq : 0 ≤ q) (hlam : 0 < lam) (hrq : r = 0 ∨ 0 < q) :
    IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ (x.1 ^ p + r * x.2 ^ q) ^ lam) := by
  have hr0q : r * (0 : ℝ≥0) ^ q = 0 := by
    rcases hrq with rfl | hq_pos
    · simp only [zero_mul]
    · simp only [NNReal.zero_rpow hq_pos.ne', mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (NNReal.continuous_rpow_const hlam.le).comp
      (((NNReal.continuous_rpow_const hp.le).comp continuous_fst).add
        ((continuous_const (y := r)).mul
          ((NNReal.continuous_rpow_const hq).comp continuous_snd)))
  · exact fun _ _ _ hst ↦
      NNReal.rpow_le_rpow (add_le_add_left (NNReal.rpow_le_rpow hst hp.le) _) hlam.le
  · exact fun _ _ _ hst ↦
      NNReal.rpow_le_rpow
        (add_le_add_right (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hst hq) zero_le) _)
        hlam.le
  · simp only [NNReal.zero_rpow hp.ne', hr0q, add_zero, NNReal.zero_rpow hlam.ne']
  · intro t ht
    dsimp only at ht
    rw [hr0q, add_zero, ← NNReal.rpow_mul] at ht
    exact (NNReal.rpow_eq_zero (mul_ne_zero hp.ne' hlam.ne')).mp ht

/-- Sharpness obstruction for multiplicative terms: $(s, t) \mapsto s t + t$ fails Condition-A
because $(1, 0) \mapsto 0$ with $1 \ne 0$. -/
theorem not_isBivariateAuxiliary_mul_add_snd :
    ¬ IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ x.1 * x.2 + x.2) := by
  intro hψ
  have h1 : (1 : ℝ≥0) = 0 := hψ.fst_eq_zero_of_map_zero_right (by simp only [mul_zero, add_zero])
  exact one_ne_zero h1

/-- Compatibility alias for `not_isBivariateAuxiliary_mul_add_snd`. -/
theorem not_isBivariateAuxiliary_mul_add_rpow :
    ¬ IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ x.1 * x.2 + x.2) :=
  not_isBivariateAuxiliary_mul_add_snd

/-- Sharpness obstruction for zeroth-power weights: for any $p, \lambda > 0$ and $r \ne 0$,
$(s, t) \mapsto (s^p + r t^0)^\lambda$ fails Condition-A because $(0, 0) \mapsto r^\lambda \ne 0$.
This shows the necessity of the hypothesis $r = 0 \lor q > 0$ in
`isBivariateAuxiliary_rpow_add_mul_rpow`. -/
theorem not_isBivariateAuxiliary_rpow_add_mul_rpow_zero_of_ne_zero {p lam : ℝ} {r : ℝ≥0}
    (hp : 0 < p) (hlam : 0 < lam) (hr : r ≠ 0) :
    ¬ IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ (x.1 ^ p + r * x.2 ^ (0 : ℝ)) ^ lam) := by
  intro hψ
  have h0 : ((0 : ℝ≥0) ^ p + r * (0 : ℝ≥0) ^ (0 : ℝ)) ^ lam = 0 := hψ.map_zero_zero
  rw [NNReal.zero_rpow hp.ne', NNReal.rpow_zero, mul_one, zero_add] at h0
  exact hr ((NNReal.rpow_eq_zero hlam.ne').mp h0)

/-- Sharpness obstruction for zeroth-power weights: $(s, t) \mapsto (s^1 + 1 \cdot t^0)^1$ fails
Condition-A because $(0, 0) \mapsto 1 \ne 0$. -/
theorem not_isBivariateAuxiliary_rpow_add_mul_rpow_zero :
    ¬ IsBivariateAuxiliary
      (fun x : ℝ≥0 × ℝ≥0 ↦ (x.1 ^ (1 : ℝ) + (1 : ℝ≥0) * x.2 ^ (0 : ℝ)) ^ (1 : ℝ)) :=
  not_isBivariateAuxiliary_rpow_add_mul_rpow_zero_of_ne_zero zero_lt_one zero_lt_one one_ne_zero

end CanonicalFamilies
