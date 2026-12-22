module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bernoulli Generating Kernels and Taylor/Decay Estimates for Shintani Cone Zeta Functions

This module defines the Bernoulli generating functions $\phi_-(u) = u/(e^u - 1)$ and
$\phi_+(u) = u e^u/(e^u - 1) = \phi_-(u) + u$ together with their fourth-order Taylor polynomials
at $u = 0$, and proves their $C^2$ remainder bounds near $0$, exponential decay as
$u \to \infty$, and geometric-series expansions on $(0, \infty)$.

## Main definitions

- `PaperLib.NumberTheory.phiMinus`: the Bernoulli kernel $\phi_-(u) = u/(e^u - 1)$
  (with $\phi_-(0) = 1$).
- `PaperLib.NumberTheory.phiPlus`: the shifted Bernoulli kernel $\phi_+(u) = \phi_-(u) + u$.
- `PaperLib.NumberTheory.polyMinus`, `PaperLib.NumberTheory.polyPlus`: fourth-order Taylor
  polynomials of $\phi_-$ and $\phi_+$ at $0$.
- `PaperLib.NumberTheory.psiRem`: fourth-order Taylor remainder $\phi_-(u) - \mathrm{poly}_-(u)$.

## Main results

- `PaperLib.NumberTheory.exp_sub_sum_nonneg_and_le`: Taylor remainder bounds for $\exp(x)$.
- `PaperLib.NumberTheory.quadratic_taylor_bound`: uniform second-order Taylor remainder bound
  on $[0, 1]$.
- `PaperLib.NumberTheory.abs_psiRem_all_le`: $C^2$ remainder bounds of orders $u^6, u^5, u^4$
  for `psiRem` on $(0, M]$.
- `PaperLib.NumberTheory.abs_phiMinus_expDecay`: exponential decay bounds for $\phi_-$,
  $\phi_-'$, and $\phi_-''$ on $[u_0, \infty)$.
- `PaperLib.NumberTheory.phiMinus_div_eq_tsum`, `PaperLib.NumberTheory.phiPlus_div_eq_tsum`:
  geometric-series identities on $(0, \infty)$.

## References

- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI `10.15083/00039702`, zbMATH `0349.12007`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI `10.5169/seals-48175`,
  zbMATH `0327.12008`.
-/

public section

open Real Set Filter
open scoped Topology

namespace PaperLib.NumberTheory

/-- The Bernoulli generating kernel $\phi_-(u) = u / (e^u - 1)$ with $\phi_-(0) = 1$. -/
@[expose] noncomputable def phiMinus (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (Real.exp u - 1)

/-- The shifted Bernoulli kernel $\phi_+(u) = u e^u / (e^u - 1) = \phi_-(u) + u$. -/
@[expose] noncomputable def phiPlus (u : ℝ) : ℝ :=
  phiMinus u + u

/-- Fourth-order Taylor polynomial of `phiMinus` at $0$. -/
@[expose] noncomputable def polyMinus (u : ℝ) : ℝ :=
  1 - u / 2 + u ^ 2 / 12 - u ^ 4 / 720

/-- Fourth-order Taylor polynomial of `phiPlus` at $0$. -/
@[expose] noncomputable def polyPlus (u : ℝ) : ℝ :=
  1 + u / 2 + u ^ 2 / 12 - u ^ 4 / 720

/-- Fourth-order Taylor remainder of `phiMinus` at $0$. -/
@[expose] noncomputable def psiRem (u : ℝ) : ℝ :=
  phiMinus u - polyMinus u

/-- First derivative of `phiMinus` on $\mathbb{R}$. -/
@[expose] noncomputable def phiMinusDeriv (u : ℝ) : ℝ :=
  if u = 0 then -(1 / 2)
  else (Real.exp u - 1 - u * Real.exp u) / (Real.exp u - 1) ^ 2

/-- Second derivative of `phiMinus` on $(0, \infty)$. -/
@[expose] noncomputable def phiMinusDeriv2 (u : ℝ) : ℝ :=
  ((u * Real.exp u - 2 * (Real.exp u - 1)) * Real.exp u + u * Real.exp u) /
    (Real.exp u - 1) ^ 3

/-- First derivative of `psiRem` on $(0, \infty)$. -/
@[expose] noncomputable def psiRemDeriv (u : ℝ) : ℝ :=
  phiMinusDeriv u - (-(1 / 2) + u / 6 - u ^ 3 / 180)

/-- Second derivative of `psiRem` on $(0, \infty)$. -/
@[expose] noncomputable def psiRemDeriv2 (u : ℝ) : ℝ :=
  phiMinusDeriv2 u - (1 / 6 - u ^ 2 / 60)

/-- Definitional unfolding of `PaperLib.NumberTheory.phiMinus`. -/
theorem phiMinus_def (u : ℝ) :
    phiMinus u = if u = 0 then 1 else u / (Real.exp u - 1) := rfl

/-- Value of `phiMinus` at $0$. -/
@[simp] theorem phiMinus_zero : phiMinus 0 = 1 := by simp [phiMinus]

/-- Value of `phiMinus` for nonzero $u$. -/
theorem phiMinus_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    phiMinus u = u / (Real.exp u - 1) := by simp [phiMinus, hu]

/-- Definitional unfolding of `PaperLib.NumberTheory.phiPlus`. -/
theorem phiPlus_def (u : ℝ) : phiPlus u = phiMinus u + u := rfl

/-- Value of `phiPlus` at $0$. -/
@[simp] theorem phiPlus_zero : phiPlus 0 = 1 := by simp [phiPlus]

/-- Definitional unfolding of `PaperLib.NumberTheory.polyMinus`. -/
theorem polyMinus_def (u : ℝ) :
    polyMinus u = 1 - u / 2 + u ^ 2 / 12 - u ^ 4 / 720 := rfl

/-- Value of `polyMinus` at $0$. -/
@[simp] theorem polyMinus_zero : polyMinus 0 = 1 := by norm_num [polyMinus]

/-- Definitional unfolding of `PaperLib.NumberTheory.polyPlus`. -/
theorem polyPlus_def (u : ℝ) :
    polyPlus u = 1 + u / 2 + u ^ 2 / 12 - u ^ 4 / 720 := rfl

/-- Value of `polyPlus` at $0$. -/
@[simp] theorem polyPlus_zero : polyPlus 0 = 1 := by norm_num [polyPlus]

/-- Definitional unfolding of `PaperLib.NumberTheory.psiRem`. -/
theorem psiRem_def (u : ℝ) : psiRem u = phiMinus u - polyMinus u := rfl

/-- Value of `psiRem` at $0$. -/
@[simp] theorem psiRem_zero : psiRem 0 = 0 := by simp [psiRem]

/-- Nonnegativity and exponential upper bound for the $n$-th Taylor remainder of $\exp$. -/
theorem exp_sub_sum_nonneg_and_le :
    ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ∧
      Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤
        x ^ n / (Nat.factorial n : ℝ) * Real.exp x := by
  intro n
  induction n with
  | zero =>
    intro x _
    simp [(Real.exp_pos x).le]
  | succ n ih =>
    intro x hx
    let f : ℝ → ℝ := fun u ↦ Real.exp u - ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ)
    let h : ℝ → ℝ := fun u ↦ u ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp u - f u
    have hf_deriv : ∀ u : ℝ, HasDerivAt f
        (Real.exp u - ∑ k ∈ Finset.range n, u ^ k / (k.factorial : ℝ)) u := by
      intro u
      have hsum : HasDerivAt (fun v ↦ ∑ k ∈ Finset.range (n + 1), v ^ k / (k.factorial : ℝ))
          (∑ k ∈ Finset.range n, u ^ k / (k.factorial : ℝ)) u := by
        have h1 : HasDerivAt (fun v ↦ ∑ k ∈ Finset.range (n + 1), v ^ k / (k.factorial : ℝ))
            (∑ k ∈ Finset.range (n + 1),
              ((k : ℝ) * u ^ (k - 1)) / (k.factorial : ℝ)) u :=
          HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k u).div_const (k.factorial : ℝ)
        convert h1 using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp
      exact (Real.hasDerivAt_exp u).sub hsum
    have hf0 : f 0 = 0 := by simp [f, Finset.sum_range_succ']
    have hf_mono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by rw [(hf_deriv u).deriv]; exact (ih u (le_of_lt (by simpa using hu))).1)
    have hf_nn : 0 ≤ f x := hf0 ▸ hf_mono (by simp) hx hx
    have hh_deriv : ∀ u : ℝ, HasDerivAt h
        ((u ^ n / (n.factorial : ℝ) + u ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp u -
          (Real.exp u - ∑ k ∈ Finset.range n, u ^ k / (k.factorial : ℝ))) u := by
      intro u
      have hp : HasDerivAt (fun v ↦ v ^ (n + 1) / ((n + 1).factorial : ℝ))
          (u ^ n / (n.factorial : ℝ)) u := by
        have h1 := (hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℝ)
        convert h1 using 1
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp
      convert (hp.mul (Real.hasDerivAt_exp u)).sub (hf_deriv u) using 1
      ring
    have hh0 : h 0 = 0 := by simp [h, hf0]
    have hh_mono : MonotoneOn h (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
          rw [(hh_deriv u).deriv]
          have hle := (ih u hu0).2
          have hpos : 0 ≤ u ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp u := by positivity
          linarith)
    exact ⟨hf_nn, sub_nonneg.mp (hh0 ▸ hh_mono (by simp) hx hx)⟩

private lemma exp_sub_one_ge_self (u : ℝ) : u ≤ Real.exp u - 1 := by
  linarith [Real.add_one_le_exp u]

private lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  linarith [Real.add_one_le_exp u]

private lemma exp_sub_one_le_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have h := (exp_sub_sum_nonneg_and_le 1 u hu).2
  simpa [Finset.sum_range_one, Nat.factorial] using h

private lemma abs_exp_sub_poly_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp u - ∑ k ∈ Finset.range n, u ^ k / (Nat.factorial k : ℝ)| ≤
      u ^ n / (Nat.factorial n : ℝ) * Real.exp u := by
  have h := exp_sub_sum_nonneg_and_le n u hu
  rw [abs_of_nonneg h.1]
  exact h.2

/-- Uniform quadratic Taylor remainder bound on $[0, 1]$ from a $C^2$ bound. -/
theorem quadratic_taylor_bound {f f' f'' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |f'' x| ≤ K) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - f 0 - f' 0 * x| ≤ K * x ^ 2 := by
  intro x hx
  have hf'_bound : ∀ y ∈ Icc (0 : ℝ) x, |f' y - f' 0| ≤ K * x := by
    intro y hy
    have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f') (f' := f'') (s := Icc 0 x) (C := K)
      (fun u hu ↦ (hf' u (hsub hu)).hasDerivWithinAt)
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbd u (hsub hu))
      (convex_Icc 0 x) (left_mem_Icc.mpr hx.1) hy
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hy.2 hK)
  let g : ℝ → ℝ := fun u ↦ f u - f 0 - f' 0 * u
  have hg : ∀ y ∈ Icc (0 : ℝ) x, HasDerivWithinAt g (f' y - f' 0) (Icc 0 x) y := by
    intro y hy
    have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have h1 := ((hf y (hsub hy)).sub_const (f 0)).fun_sub
      ((hasDerivAt_id y).const_mul (f' 0))
    simpa [g] using h1.hasDerivWithinAt
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun y ↦ f' y - f' 0) (s := Icc 0 x) (C := K * x)
    hg (fun y hy ↦ by simpa [Real.norm_eq_abs] using hf'_bound y hy)
    (convex_Icc 0 x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  have hg0 : g 0 = 0 := by simp [g]
  simp only [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1, g] at hmv2
  simpa [sq, mul_assoc] using hmv2

/-- First derivative of `phiMinus` on $(0, \infty)$. -/
theorem hasDerivAt_phiMinus {u : ℝ} (hu : 0 < u) :
    HasDerivAt phiMinus (phiMinusDeriv u) u := by
  have hne : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
  have heq : phiMinus =ᶠ[𝓝 u] fun v ↦ v / (Real.exp v - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    simp [phiMinus, ne_of_gt hv]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  simp only [phiMinusDeriv, hu.ne', ↓reduceIte]
  have h1 := (hasDerivAt_id u).fun_div ((Real.hasDerivAt_exp u).sub_const 1) hne
  simpa [mul_comm] using h1

/-- First derivative of `phiPlus` on $(0, \infty)$. -/
theorem hasDerivAt_phiPlus {u : ℝ} (hu : 0 < u) :
    HasDerivAt phiPlus (phiMinusDeriv u + 1) u :=
  (hasDerivAt_phiMinus hu).fun_add (hasDerivAt_id u)

/-- Second derivative of `phiMinus` on $(0, \infty)$. -/
theorem hasDerivAt_phiMinusDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt phiMinusDeriv (phiMinusDeriv2 u) u := by
  have hne : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
  have hne2 : (Real.exp u - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have heq : phiMinusDeriv =ᶠ[𝓝 u]
      fun v ↦ (Real.exp v - 1 - v * Real.exp v) / (Real.exp v - 1) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    simp [phiMinusDeriv, ne_of_gt hv]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hnum : HasDerivAt (fun v ↦ Real.exp v - 1 - v * Real.exp v)
      (Real.exp u - (1 * Real.exp u + u * Real.exp u)) u :=
    ((Real.hasDerivAt_exp u).sub_const 1).fun_sub
      ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_exp u))
  have hden : HasDerivAt (fun v ↦ (Real.exp v - 1) ^ 2)
      (2 * (Real.exp u - 1) ^ 1 * Real.exp u) u := by
    simpa using ((Real.hasDerivAt_exp u).sub_const 1).fun_pow 2
  unfold phiMinusDeriv2
  convert hnum.fun_div hden hne2 using 1
  field_simp
  ring

/-- First derivative of `psiRem` on $(0, \infty)$. -/
theorem hasDerivAt_psiRem {u : ℝ} (hu : 0 < u) :
    HasDerivAt psiRem (psiRemDeriv u) u := by
  unfold psiRem psiRemDeriv
  refine (hasDerivAt_phiMinus hu).fun_sub ?_
  have h1 := (((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).div_const 2)).fun_add
    ((hasDerivAt_pow 2 u).div_const 12)).fun_sub ((hasDerivAt_pow 4 u).div_const 720)
  have h2 : (fun v : ℝ ↦ 1 - v / 2 + v ^ 2 / 12 - v ^ 4 / 720) = polyMinus := rfl
  rw [← h2]
  simpa [id] using (h1.congr_deriv (by ring))

/-- Second derivative of `psiRem` on $(0, \infty)$. -/
theorem hasDerivAt_psiRemDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt psiRemDeriv (psiRemDeriv2 u) u := by
  unfold psiRemDeriv psiRemDeriv2
  refine (hasDerivAt_phiMinusDeriv hu).fun_sub ?_
  have h1 := ((hasDerivAt_const u (-(1 / 2 : ℝ))).fun_add
    ((hasDerivAt_id u).div_const 6)).fun_sub ((hasDerivAt_pow 3 u).div_const 180)
  simpa [id] using (h1.congr_deriv (by ring))

private lemma poly_deg4_abs_le {c0 c1 c2 c3 c4 u M : ℝ}
    (hc0 : |c0| ≤ 1) (hc1 : |c1| ≤ 1) (hc2 : |c2| ≤ 1) (hc3 : |c3| ≤ 1) (hc4 : |c4| ≤ 1)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    |c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4| ≤ (1 + M) ^ 4 := by
  have hM : 0 ≤ M := hu0.trans huM
  have htri : |c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4| ≤
      |c0| + |c1| * u + |c2| * u ^ 2 + |c3| * u ^ 3 + |c4| * u ^ 4 := by
    calc _ ≤ |c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3| + |c4 * u ^ 4| := abs_add_le _ _
      _ ≤ |c0 + c1 * u + c2 * u ^ 2| + |c3 * u ^ 3| + |c4 * u ^ 4| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |c0 + c1 * u| + |c2 * u ^ 2| + |c3 * u ^ 3| + |c4 * u ^ 4| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |c0| + |c1 * u| + |c2 * u ^ 2| + |c3 * u ^ 3| + |c4 * u ^ 4| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu0,
            abs_of_nonneg (sq_nonneg u), abs_of_nonneg (pow_nonneg hu0 3),
            abs_of_nonneg (pow_nonneg hu0 4)]
  have h1 : |c0| + |c1| * u + |c2| * u ^ 2 + |c3| * u ^ 3 + |c4| * u ^ 4 ≤
      1 + M + M ^ 2 + M ^ 3 + M ^ 4 := by
    have p1 : |c1| * u ≤ 1 * M := mul_le_mul hc1 huM hu0 zero_le_one
    have p2 : |c2| * u ^ 2 ≤ 1 * M ^ 2 :=
      mul_le_mul hc2 (pow_le_pow_left₀ hu0 huM 2) (sq_nonneg u) zero_le_one
    have p3 : |c3| * u ^ 3 ≤ 1 * M ^ 3 :=
      mul_le_mul hc3 (pow_le_pow_left₀ hu0 huM 3) (pow_nonneg hu0 3) zero_le_one
    have p4 : |c4| * u ^ 4 ≤ 1 * M ^ 4 :=
      mul_le_mul hc4 (pow_le_pow_left₀ hu0 huM 4) (pow_nonneg hu0 4) zero_le_one
    linarith
  have hbin : (1 + M) ^ 4 = 1 + 4 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4 := by ring
  have h2 : 1 + M + M ^ 2 + M ^ 3 + M ^ 4 ≤ (1 + M) ^ 4 := by
    rw [hbin]
    have := sq_nonneg M
    have := pow_nonneg hM 3
    linarith
  exact htri.trans (h1.trans h2)

private lemma abs_psiRem_N0_le {M u : ℝ} (hu : u ∈ Ioc (0 : ℝ) M) :
    |u - (Real.exp u - 1) * polyMinus u| ≤ (Real.exp M + 1) * (1 + M) ^ 4 * u ^ 7 := by
  have hu0 : 0 ≤ u := hu.1.le
  have hE := abs_exp_sub_poly_le 7 hu0
  have hsum7 : ∑ k ∈ Finset.range 7, u ^ k / (k.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hf7 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hsum7, hf7] at hE
  set E := Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720)
  have hEq : Real.exp u =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 + E := by
    dsimp [E]; ring
  have hN0_eq : u - (Real.exp u - 1) * polyMinus u = -(E * polyMinus u) +
      u ^ 7 * (1 / 4320 + (-1 / 17280) * u + (1 / 86400) * u ^ 2 + (1 / 518400) * u ^ 3 +
        0 * u ^ 4) := by
    rw [hEq]; unfold polyMinus; ring
  have hP : |polyMinus u| ≤ (1 + M) ^ 4 := by
    have heq : polyMinus u =
        1 + (-1 / 2) * u + (1 / 12) * u ^ 2 + 0 * u ^ 3 + (-1 / 720) * u ^ 4 := by
      unfold polyMinus; ring
    rw [heq]
    exact poly_deg4_abs_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu0 hu.2
  have hR : |1 / 4320 + (-1 / 17280) * u + (1 / 86400) * u ^ 2 + (1 / 518400) * u ^ 3 +
      0 * u ^ 4| ≤ (1 + M) ^ 4 :=
    poly_deg4_abs_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu0 hu.2
  have hE_le : |E| ≤ u ^ 7 * Real.exp M := by
    refine hE.trans ?_
    have hexp : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr hu.2
    have hdiv : u ^ 7 / 5040 ≤ u ^ 7 := by
      have : 0 ≤ u ^ 7 := pow_nonneg hu0 7
      linarith
    exact mul_le_mul hdiv hexp (Real.exp_pos u).le (pow_nonneg hu0 7)
  rw [hN0_eq]
  calc |-(E * polyMinus u) +
          u ^ 7 * (1 / 4320 + (-1 / 17280) * u + (1 / 86400) * u ^ 2 + (1 / 518400) * u ^ 3 +
            0 * u ^ 4)|
      ≤ |E| * |polyMinus u| +
          u ^ 7 * |1 / 4320 + (-1 / 17280) * u + (1 / 86400) * u ^ 2 + (1 / 518400) * u ^ 3 +
            0 * u ^ 4| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 7)]
    _ ≤ (u ^ 7 * Real.exp M) * (1 + M) ^ 4 + u ^ 7 * (1 + M) ^ 4 := by gcongr
    _ = (Real.exp M + 1) * (1 + M) ^ 4 * u ^ 7 := by ring

private lemma abs_psiRem_N1_le {M u : ℝ} (hu : u ∈ Ioc (0 : ℝ) M) :
    |1 - Real.exp u * (polyMinus u + (-(1 / 2) + u / 6 - u ^ 3 / 180)) +
      (-(1 / 2) + u / 6 - u ^ 3 / 180)| ≤ (Real.exp M + 1) * (1 + M) ^ 4 * u ^ 6 := by
  have hu0 : 0 ≤ u := hu.1.le
  have hE := abs_exp_sub_poly_le 6 hu0
  have hsum6 : ∑ k ∈ Finset.range 6, u ^ k / (k.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hf6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hsum6, hf6] at hE
  set E := Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120)
  have hEq : Real.exp u = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + E := by
    dsimp [E]; ring
  have hN1_eq : 1 - Real.exp u * (polyMinus u + (-(1 / 2) + u / 6 - u ^ 3 / 180)) +
        (-(1 / 2) + u / 6 - u ^ 3 / 180) =
      -(E * (1 / 2 + (-1 / 3) * u + (1 / 12) * u ^ 2 + (-1 / 180) * u ^ 3 +
          (-1 / 720) * u ^ 4)) +
        u ^ 6 * (1 / 1080 + (-1 / 4320) * u + (1 / 9600) * u ^ 2 + (1 / 86400) * u ^ 3 +
          0 * u ^ 4) := by
    rw [hEq]; unfold polyMinus; ring
  have hP : |1 / 2 + (-1 / 3) * u + (1 / 12) * u ^ 2 + (-1 / 180) * u ^ 3 +
      (-1 / 720) * u ^ 4| ≤ (1 + M) ^ 4 :=
    poly_deg4_abs_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu0 hu.2
  have hR : |1 / 1080 + (-1 / 4320) * u + (1 / 9600) * u ^ 2 + (1 / 86400) * u ^ 3 +
      0 * u ^ 4| ≤ (1 + M) ^ 4 :=
    poly_deg4_abs_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu0 hu.2
  have hE_le : |E| ≤ u ^ 6 * Real.exp M := by
    refine hE.trans ?_
    have hexp : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr hu.2
    have hdiv : u ^ 6 / 720 ≤ u ^ 6 := by
      have : 0 ≤ u ^ 6 := pow_nonneg hu0 6
      linarith
    exact mul_le_mul hdiv hexp (Real.exp_pos u).le (pow_nonneg hu0 6)
  rw [hN1_eq]
  calc |-(E * (1 / 2 + (-1 / 3) * u + (1 / 12) * u ^ 2 + (-1 / 180) * u ^ 3 +
            (-1 / 720) * u ^ 4)) +
          u ^ 6 * (1 / 1080 + (-1 / 4320) * u + (1 / 9600) * u ^ 2 + (1 / 86400) * u ^ 3 +
            0 * u ^ 4)|
      ≤ |E| * |1 / 2 + (-1 / 3) * u + (1 / 12) * u ^ 2 + (-1 / 180) * u ^ 3 +
            (-1 / 720) * u ^ 4| +
          u ^ 6 * |1 / 1080 + (-1 / 4320) * u + (1 / 9600) * u ^ 2 + (1 / 86400) * u ^ 3 +
            0 * u ^ 4| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 6)]
    _ ≤ (u ^ 6 * Real.exp M) * (1 + M) ^ 4 + u ^ 6 * (1 + M) ^ 4 := by gcongr
    _ = (Real.exp M + 1) * (1 + M) ^ 4 * u ^ 6 := by ring

private lemma abs_psiRem_N2_le {M u : ℝ} (hu : u ∈ Ioc (0 : ℝ) M) :
    |-Real.exp u * (polyMinus u + 2 * (-(1 / 2) + u / 6 - u ^ 3 / 180) + (1 / 6 - u ^ 2 / 60)) +
      (1 / 6 - u ^ 2 / 60)| ≤ (Real.exp M + 1) * (1 + M) ^ 4 * u ^ 5 := by
  have hu0 : 0 ≤ u := hu.1.le
  have hE := abs_exp_sub_poly_le 5 hu0
  have hsum5 : ∑ k ∈ Finset.range 5, u ^ k / (k.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hf5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hsum5, hf5] at hE
  set E := Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)
  have hEq : Real.exp u = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + E := by
    dsimp [E]; ring
  have hN2_eq : -Real.exp u *
        (polyMinus u + 2 * (-(1 / 2) + u / 6 - u ^ 3 / 180) + (1 / 6 - u ^ 2 / 60)) +
        (1 / 6 - u ^ 2 / 60) =
      -(E * (1 / 6 + (-1 / 6) * u + (1 / 15) * u ^ 2 + (-1 / 90) * u ^ 3 +
          (-1 / 720) * u ^ 4)) +
        u ^ 5 * (1 / 360 + (-1 / 4320) * u + (1 / 1440) * u ^ 2 + (1 / 17280) * u ^ 3 +
          0 * u ^ 4) := by
    rw [hEq]; unfold polyMinus; ring
  have hP : |1 / 6 + (-1 / 6) * u + (1 / 15) * u ^ 2 + (-1 / 90) * u ^ 3 +
      (-1 / 720) * u ^ 4| ≤ (1 + M) ^ 4 :=
    poly_deg4_abs_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu0 hu.2
  have hR : |1 / 360 + (-1 / 4320) * u + (1 / 1440) * u ^ 2 + (1 / 17280) * u ^ 3 +
      0 * u ^ 4| ≤ (1 + M) ^ 4 :=
    poly_deg4_abs_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu0 hu.2
  have hE_le : |E| ≤ u ^ 5 * Real.exp M := by
    refine hE.trans ?_
    have hexp : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr hu.2
    have hdiv : u ^ 5 / 120 ≤ u ^ 5 := by
      have : 0 ≤ u ^ 5 := pow_nonneg hu0 5
      linarith
    exact mul_le_mul hdiv hexp (Real.exp_pos u).le (pow_nonneg hu0 5)
  rw [hN2_eq]
  calc |-(E * (1 / 6 + (-1 / 6) * u + (1 / 15) * u ^ 2 + (-1 / 90) * u ^ 3 +
            (-1 / 720) * u ^ 4)) +
          u ^ 5 * (1 / 360 + (-1 / 4320) * u + (1 / 1440) * u ^ 2 + (1 / 17280) * u ^ 3 +
            0 * u ^ 4)|
      ≤ |E| * |1 / 6 + (-1 / 6) * u + (1 / 15) * u ^ 2 + (-1 / 90) * u ^ 3 +
            (-1 / 720) * u ^ 4| +
          u ^ 5 * |1 / 360 + (-1 / 4320) * u + (1 / 1440) * u ^ 2 + (1 / 17280) * u ^ 3 +
            0 * u ^ 4| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 5)]
    _ ≤ (u ^ 5 * Real.exp M) * (1 + M) ^ 4 + u ^ 5 * (1 + M) ^ 4 := by gcongr
    _ = (Real.exp M + 1) * (1 + M) ^ 4 * u ^ 5 := by ring

/-- Uniform $C^2$ Taylor remainder bounds for `psiRem` on $(0, M]$. -/
theorem abs_psiRem_all_le {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioc (0 : ℝ) M,
      |psiRem u| ≤ C * u ^ 6 ∧
      |psiRemDeriv u| ≤ C * u ^ 5 ∧
      |psiRemDeriv2 u| ≤ C * u ^ 4 := by
  let N0 : ℝ → ℝ := fun u ↦ u - (Real.exp u - 1) * polyMinus u
  let N1 : ℝ → ℝ := fun u ↦ 1 - Real.exp u * (polyMinus u + (-(1 / 2) + u / 6 - u ^ 3 / 180)) +
    (-(1 / 2) + u / 6 - u ^ 3 / 180)
  let N2 : ℝ → ℝ := fun u ↦
    -Real.exp u * (polyMinus u + 2 * (-(1 / 2) + u / 6 - u ^ 3 / 180) + (1 / 6 - u ^ 2 / 60)) +
      (1 / 6 - u ^ 2 / 60)
  let B := (Real.exp M + 1) * (1 + M) ^ 4
  let C := B * (4 * Real.exp M ^ 2 + 2 * Real.exp M + 1)
  have hB : 0 ≤ B := by positivity
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hu.1
  have hexp_pos : 0 < Real.exp u - 1 := exp_sub_one_pos hu0
  have hexp_ge : u ≤ Real.exp u - 1 := exp_sub_one_ge_self u
  have hexp_le : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr hu.2
  have hexp_sub_le : Real.exp u - 1 ≤ u * Real.exp M :=
    (exp_sub_one_le_mul_exp hu0.le).trans (mul_le_mul_of_nonneg_left hexp_le hu0.le)
  have hN0 : |N0 u| ≤ B * u ^ 7 := abs_psiRem_N0_le hu
  have hN1 : |N1 u| ≤ B * u ^ 6 := abs_psiRem_N1_le hu
  have hN2 : |N2 u| ≤ B * u ^ 5 := abs_psiRem_N2_le hu
  have hpsi_eq : psiRem u = N0 u / (Real.exp u - 1) := by
    simp only [psiRem, phiMinus, hu0.ne', ↓reduceIte, N0]; field_simp
  have hpsi1_eq : psiRemDeriv u =
      (N1 u * (Real.exp u - 1) - N0 u * Real.exp u) / (Real.exp u - 1) ^ 2 := by
    simp only [psiRemDeriv, phiMinusDeriv, hu0.ne', ↓reduceIte, N0, N1, polyMinus]
    field_simp; ring
  have hpsi2_eq : psiRemDeriv2 u =
      (N2 u * (Real.exp u - 1) ^ 2 - 2 * N1 u * Real.exp u * (Real.exp u - 1) +
        N0 u * Real.exp u * (Real.exp u + 1)) / (Real.exp u - 1) ^ 3 := by
    simp only [psiRemDeriv2, phiMinusDeriv2, N0, N1, N2, polyMinus]
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hpsi_eq, abs_div, abs_of_pos hexp_pos]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) hu0 hexp_ge).trans ?_
    rw [div_le_iff₀ hu0]
    refine hN0.trans ?_
    have hBC : B ≤ C := by dsimp [C]; nlinarith [sq_nonneg (Real.exp M), Real.exp_pos M]
    calc B * u ^ 7 = B * (u ^ 6 * u) := by ring
      _ ≤ C * (u ^ 6 * u) := mul_le_mul_of_nonneg_right hBC (by positivity)
      _ = C * u ^ 6 * u := by ring
  · rw [hpsi1_eq, abs_div, abs_of_pos (pow_pos hexp_pos 2)]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hu0 2)
      (pow_le_pow_left₀ hu0.le hexp_ge 2)).trans ?_
    rw [div_le_iff₀ (pow_pos hu0 2)]
    calc |N1 u * (Real.exp u - 1) - N0 u * Real.exp u|
        ≤ |N1 u| * (Real.exp u - 1) + |N0 u| * Real.exp u := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hexp_pos, abs_of_pos (Real.exp_pos u)]
      _ ≤ (B * u ^ 6) * (u * Real.exp M) + (B * u ^ 7) * Real.exp M := by gcongr
      _ = (2 * B * Real.exp M) * (u ^ 5 * u ^ 2) := by ring
      _ ≤ C * (u ^ 5 * u ^ 2) := by
          have hBC : 2 * B * Real.exp M ≤ C := by dsimp [C]; nlinarith [sq_nonneg (Real.exp M)]
          exact mul_le_mul_of_nonneg_right hBC (by positivity)
      _ = C * u ^ 5 * u ^ 2 := by ring
  · rw [hpsi2_eq, abs_div, abs_of_pos (pow_pos hexp_pos 3)]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hu0 3)
      (pow_le_pow_left₀ hu0.le hexp_ge 3)).trans ?_
    rw [div_le_iff₀ (pow_pos hu0 3)]
    have htri : |N2 u * (Real.exp u - 1) ^ 2 - 2 * N1 u * Real.exp u * (Real.exp u - 1) +
        N0 u * Real.exp u * (Real.exp u + 1)| ≤
        |N2 u| * (Real.exp u - 1) ^ 2 + 2 * |N1 u| * Real.exp u * (Real.exp u - 1) +
        |N0 u| * Real.exp u * (Real.exp u + 1) := by
      calc _ ≤ |N2 u * (Real.exp u - 1) ^ 2 - 2 * N1 u * Real.exp u * (Real.exp u - 1)| +
              |N0 u * Real.exp u * (Real.exp u + 1)| := abs_add_le _ _
        _ ≤ |N2 u * (Real.exp u - 1) ^ 2| + |2 * N1 u * Real.exp u * (Real.exp u - 1)| +
              |N0 u * Real.exp u * (Real.exp u + 1)| := by gcongr; exact abs_sub _ _
        _ = _ := by
            simp only [abs_mul, abs_of_pos (pow_pos hexp_pos 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos u),
              abs_of_pos hexp_pos, abs_of_pos (by linarith [Real.exp_pos u] : 0 < Real.exp u + 1)]
    refine htri.trans ?_
    have h1 : |N2 u| * (Real.exp u - 1) ^ 2 ≤ (B * u ^ 5) * (u * Real.exp M) ^ 2 := by gcongr
    have h2 : 2 * |N1 u| * Real.exp u * (Real.exp u - 1) ≤
        2 * (B * u ^ 6) * Real.exp M * (u * Real.exp M) := by gcongr
    have h3 : |N0 u| * Real.exp u * (Real.exp u + 1) ≤
        (B * u ^ 7) * Real.exp M * (Real.exp M + 1) := by gcongr
    have hsum : (B * u ^ 5) * (u * Real.exp M) ^ 2 +
        2 * (B * u ^ 6) * Real.exp M * (u * Real.exp M) +
        (B * u ^ 7) * Real.exp M * (Real.exp M + 1) =
        B * (4 * Real.exp M ^ 2 + Real.exp M) * (u ^ 4 * u ^ 3) := by ring
    have hC : B * (4 * Real.exp M ^ 2 + Real.exp M) ≤ C := by
      dsimp [C]; nlinarith [Real.exp_pos M]
    calc _ ≤ (B * u ^ 5) * (u * Real.exp M) ^ 2 +
            2 * (B * u ^ 6) * Real.exp M * (u * Real.exp M) +
            (B * u ^ 7) * Real.exp M * (Real.exp M + 1) := by linarith
      _ = B * (4 * Real.exp M ^ 2 + Real.exp M) * (u ^ 4 * u ^ 3) := hsum
      _ ≤ C * (u ^ 4 * u ^ 3) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = C * u ^ 4 * u ^ 3 := by ring

/-- Uniform exponential decay bounds for `phiMinus`, `phiMinusDeriv`, and `phiMinusDeriv2`
on $[u_0, \infty)$. -/
theorem abs_phiMinus_expDecay {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, u₀ ≤ u →
      |phiMinus u| ≤ C * (1 + u) * Real.exp (-u) ∧
      |phiMinusDeriv u| ≤ C * (1 + u) * Real.exp (-u) ∧
      |phiMinusDeriv2 u| ≤ C * (1 + u) * Real.exp (-u) := by
  set d := 1 - Real.exp (-u₀)
  have hd : 0 < d := by
    dsimp [d]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀)]
  refine ⟨4 / d ^ 3, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀ hu
  have hexp_pos : 0 < Real.exp u - 1 := exp_sub_one_pos hu_pos
  have hden : d * Real.exp u ≤ Real.exp u - 1 := by
    have hle : Real.exp (-u) ≤ Real.exp (-u₀) := Real.exp_le_exp.mpr (neg_le_neg hu)
    have hmul : (1 - Real.exp (-u₀)) * Real.exp u ≤ (1 - Real.exp (-u)) * Real.exp u :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le
    have hid : (1 - Real.exp (-u)) * Real.exp u = Real.exp u - 1 := by
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hd1 : d ≤ 1 := by dsimp [d]; linarith [Real.exp_pos (-u₀)]
  have hd3 : d ^ 3 ≤ d := by
    have : d ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hd2 : d ^ 3 ≤ d ^ 2 := by nlinarith [sq_nonneg d]
  have h1u : 0 ≤ 1 + u := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [phiMinus, hu_pos.ne', ↓reduceIte]
    rw [abs_div, abs_of_pos hu_pos, abs_of_pos hexp_pos]
    refine (div_le_div_of_nonneg_left hu_pos.le (by positivity) hden).trans ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
    have hinv : d⁻¹ ≤ 4 / d ^ 3 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hd (pow_pos hd 3)]; nlinarith
    calc u * (d⁻¹ * Real.exp (-u)) = d⁻¹ * u * Real.exp (-u) := by ring
      _ ≤ (4 / d ^ 3) * (1 + u) * Real.exp (-u) := by
          gcongr; linarith
  · simp only [phiMinusDeriv, hu_pos.ne', ↓reduceIte]
    rw [abs_div, abs_of_pos (pow_pos hexp_pos 2)]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hden 2)).trans ?_
    have hnum : |Real.exp u - 1 - u * Real.exp u| ≤ (1 + u) * Real.exp u := by
      calc _ ≤ |Real.exp u - 1| + |u * Real.exp u| := abs_sub _ _
        _ = (Real.exp u - 1) + u * Real.exp u := by
            rw [abs_of_pos hexp_pos, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.exp_pos u)]
        _ ≤ (1 + u) * Real.exp u := by linarith
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    have hsimp : (1 + u) * Real.exp u / (d * Real.exp u) ^ 2 =
        d⁻¹ ^ 2 * (1 + u) * Real.exp (-u) := by
      rw [Real.exp_neg]; field_simp [hd.ne', (Real.exp_pos u).ne']
    rw [hsimp]
    have hinv : d⁻¹ ^ 2 ≤ 4 / d ^ 3 := by
      rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos hd 2) (pow_pos hd 3)]
      nlinarith
    have : 0 ≤ (1 + u) * Real.exp (-u) := by positivity
    calc d⁻¹ ^ 2 * (1 + u) * Real.exp (-u) = d⁻¹ ^ 2 * ((1 + u) * Real.exp (-u)) := by ring
      _ ≤ (4 / d ^ 3) * ((1 + u) * Real.exp (-u)) := mul_le_mul_of_nonneg_right hinv this
      _ = _ := by ring
  · unfold phiMinusDeriv2
    rw [abs_div, abs_of_pos (pow_pos hexp_pos 3)]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hden 3)).trans ?_
    have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu_pos.le
    have hnum : |((u * Real.exp u - 2 * (Real.exp u - 1)) * Real.exp u + u * Real.exp u)| ≤
        4 * (1 + u) * Real.exp u ^ 2 := by
      have hrew : (u * Real.exp u - 2 * (Real.exp u - 1)) * Real.exp u + u * Real.exp u =
          u * Real.exp u ^ 2 - 2 * (Real.exp u - 1) * Real.exp u + u * Real.exp u := by ring
      rw [hrew]
      calc _ ≤ |u * Real.exp u ^ 2 - 2 * (Real.exp u - 1) * Real.exp u| + |u * Real.exp u| :=
            abs_add_le _ _
        _ ≤ |u * Real.exp u ^ 2| + |2 * (Real.exp u - 1) * Real.exp u| + |u * Real.exp u| := by
            gcongr; exact abs_sub _ _
        _ = u * Real.exp u ^ 2 + 2 * (Real.exp u - 1) * Real.exp u + u * Real.exp u := by
            rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
        _ ≤ u * Real.exp u ^ 2 + 2 * Real.exp u ^ 2 + u * Real.exp u ^ 2 := by
            have : Real.exp u ≤ Real.exp u ^ 2 := by nlinarith [Real.exp_pos u]
            nlinarith [Real.exp_pos u]
        _ ≤ 4 * (1 + u) * Real.exp u ^ 2 := by nlinarith [sq_pos_of_pos (Real.exp_pos u)]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    have hsimp : 4 * (1 + u) * Real.exp u ^ 2 / (d * Real.exp u) ^ 3 =
        (4 / d ^ 3) * (1 + u) * Real.exp (-u) := by
      rw [Real.exp_neg]; field_simp [hd.ne', (Real.exp_pos u).ne']
    rw [hsimp]


/-- Geometric-series expansion of $\phi_-(u) / u = 1 / (e^u - 1)$ on $(0, \infty)$. -/
theorem phiMinus_div_eq_tsum {u : ℝ} (hu : 0 < u) :
    phiMinus u / u = ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) * u) := by
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hge : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-u) ^ n) (1 - Real.exp (-u))⁻¹ :=
    hasSum_geometric_of_lt_one hge hlt
  have hmul : HasSum (fun n : ℕ ↦ Real.exp (-u) * Real.exp (-u) ^ n)
      (Real.exp (-u) * (1 - Real.exp (-u))⁻¹) := hgeom.mul_left _
  have hfun : (fun n : ℕ ↦ Real.exp (-u) * Real.exp (-u) ^ n) =
      fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) * u) := by
    ext n
    rw [← exp_natCast_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hfun] at hmul
  rw [hmul.tsum_eq]
  simp only [phiMinus, hu.ne', ↓reduceIte]
  rw [div_div, mul_comm (Real.exp u - 1) u, ← div_div, div_self hu.ne', one_div, Real.exp_neg]
  have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hsub : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
  have h1 : 1 - (Real.exp u)⁻¹ ≠ 0 := by
    intro h
    have : (Real.exp u)⁻¹ = 1 := by linarith
    have : Real.exp u = 1 := inv_eq_one.mp this
    exact hsub (by linarith)
  field_simp [he, hsub, h1]

/-- Geometric-series expansion of $\phi_+(u) / u = e^u / (e^u - 1)$ on $(0, \infty)$. -/
theorem phiPlus_div_eq_tsum {u : ℝ} (hu : 0 < u) :
    phiPlus u / u = ∑' n : ℕ, Real.exp (-(n : ℝ) * u) := by
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hge : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-u) ^ n) (1 - Real.exp (-u))⁻¹ :=
    hasSum_geometric_of_lt_one hge hlt
  have hfun : (fun n : ℕ ↦ Real.exp (-u) ^ n) = fun n : ℕ ↦ Real.exp (-(n : ℝ) * u) := by
    ext n
    rw [← exp_natCast_mul]
    congr 1; ring
  rw [hfun] at hgeom
  rw [hgeom.tsum_eq]
  simp only [phiPlus, phiMinus, hu.ne', ↓reduceIte, add_div, div_self hu.ne']
  rw [div_div, mul_comm (Real.exp u - 1) u, ← div_div, div_self hu.ne', one_div, Real.exp_neg]
  have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hsub : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
  have h1 : 1 - (Real.exp u)⁻¹ ≠ 0 := by
    intro h
    have : (Real.exp u)⁻¹ = 1 := by linarith
    have : Real.exp u = 1 := inv_eq_one.mp this
    exact hsub (by linarith)
  field_simp [he, hsub, h1]
  ring

end PaperLib.NumberTheory
