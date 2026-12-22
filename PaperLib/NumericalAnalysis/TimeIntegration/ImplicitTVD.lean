module

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

/-!
# Implicit Harten Incremental TVD Theory and Periodic Grid Stability

Unconditional total-variation diminishing (TVD) and maximum-principle theory for implicit
incremental finite-difference and finite-volume schemes on `ℤ → ℝ` and on periodic finite grids
`Fin N → ℝ` (`[NeZero N]`), together with applications to implicit Rusanov / local Lax–Friedrichs
steps and explicit-vs-implicit CFL separation witnesses, proved under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.hasBoundedDiscreteTV_of_hartenImplicitIncremental`,
  `NumericalAnalysis.discreteTotalVariation_le_of_hartenImplicitIncremental`,
  `NumericalAnalysis.discreteTotalVariation_le_of_hartenImplicitIncremental_of_bounded`,
  `NumericalAnalysis.hasBoundedDiscreteTV_of_hartenBackwardEuler`,
  `NumericalAnalysis.discreteTotalVariation_le_of_hartenBackwardEuler`,
  `NumericalAnalysis.abs_sub_zero_le_discreteTotalVariation`,
  `NumericalAnalysis.bddAbove_range_of_hasBoundedDiscreteTV`,
  `NumericalAnalysis.bddBelow_range_of_hasBoundedDiscreteTV`,
  `NumericalAnalysis.mem_Icc_of_hartenImplicitIncremental`,
  `NumericalAnalysis.mem_Icc_of_hartenImplicitIncremental_of_hasBoundedDiscreteTV`:
  Harten's unconditional implicit incremental TVD theorem (general summable-coefficient and
  bounded-coefficient forms), pure backward-Euler specialization, and global maximum principles.
- `NumericalAnalysis.IsImplicitConservativeFVStep`,
  `NumericalAnalysis.isImplicitConservativeFVStep_def`,
  `NumericalAnalysis.isImplicitConservativeFVStep_iff`,
  `NumericalAnalysis.hasBoundedDiscreteTV_of_isImplicitConservativeFVStep_rusanovFlux`,
  `NumericalAnalysis.discreteTotalVariation_le_of_isImplicitConservativeFVStep_rusanovFlux`,
  `NumericalAnalysis.isImplicitConservativeFVStep_rusanovFlux_bounds`:
  implicit conservative finite-volume formulation and unconditional TVD and $L^\infty$ bounds for
  implicit Rusanov / local Lax–Friedrichs schemes for all $\lambda \ge 0$.
- `NumericalAnalysis.periodicNext`, `NumericalAnalysis.periodicPrev`,
  `NumericalAnalysis.periodicShiftEquiv`, `NumericalAnalysis.periodicTotalVariation`,
  `NumericalAnalysis.periodicConservativeFVStep`,
  `NumericalAnalysis.IsPeriodicImplicitConservativeFVStep`,
  `NumericalAnalysis.periodicTotalVariation_const`,
  `NumericalAnalysis.periodicTotalVariation_nonneg`,
  `NumericalAnalysis.periodicTotalVariation_eq_zero_iff_const`,
  `NumericalAnalysis.periodicTotalVariation_le_of_hartenIncremental`,
  `NumericalAnalysis.mem_Icc_of_periodicHartenIncremental`,
  `NumericalAnalysis.periodicTotalVariation_le_of_hartenImplicitIncremental`,
  `NumericalAnalysis.mem_Icc_of_periodicHartenImplicitIncremental`,
  `NumericalAnalysis.periodicTotalVariation_le_of_explicitRusanov`,
  `NumericalAnalysis.periodicConservativeFVStep_rusanovFlux_bounds`,
  `NumericalAnalysis.periodicTotalVariation_le_of_implicitRusanov`,
  `NumericalAnalysis.isPeriodicImplicitConservativeFVStep_rusanovFlux_bounds`:
  periodic finite-grid index shifts, discrete total variation on `Fin N → ℝ`, explicit conditional
  and implicit unconditional Harten TVD theorems and maximum principles, and Rusanov applications.
- `NumericalAnalysis.periodicTotalVariation_step4`,
  `NumericalAnalysis.explicitRusanov_not_tvd_and_not_mem_Icc_witness`,
  `NumericalAnalysis.implicitRusanov_tvd_and_mem_Icc_witness`,
  `NumericalAnalysis.implicitRusanov_int_step_witness`:
  concrete periodic and infinite-grid witnesses separating explicit CFL breakdown at
  $\lambda \alpha > 1$ from unconditional implicit TVD stability.

## References

* Jingcheng Lu, James D. Baeder, *Non-Oscillatory Limited-Time Integration for Conservation Laws
  and Convection-Diffusion Equations*, arXiv:2210.14075 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace NumericalAnalysis

/-! ## 1. Harten's Unconditional Implicit Incremental TVD Theorem on `ℤ → ℝ` -/

section ImplicitHartenInt

private lemma summable_mul_of_nonneg_le {Δ : ℤ → ℝ} (w : ℤ → ℝ) {B : ℝ} (hΔ : Summable Δ)
    (hΔ_nn : ∀ k : ℤ, 0 ≤ Δ k) (hw0 : ∀ k : ℤ, 0 ≤ w k) (hwB : ∀ k : ℤ, w k ≤ B) :
    Summable (fun k : ℤ ↦ w k * Δ k) :=
  (hΔ.mul_left B).of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k) (hΔ_nn k))
    (fun k ↦ mul_le_mul_of_nonneg_right (hwB k) (hΔ_nn k))

private lemma hartenImplicitIncremental_aux {u uPlus Ctilde Dtilde C D : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_sum : Summable (fun j : ℤ ↦ Ctilde j * |uPlus (j + 1) - uPlus j|))
    (hDtilde_sum : Summable (fun j : ℤ ↦ Dtilde j * |uPlus (j + 1) - uPlus j|))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    HasBoundedDiscreteTV uPlus ∧ discreteTotalVariation uPlus ≤ discreteTotalVariation u := by
  let w : ℤ → ℝ := fun j ↦
    uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) + Dtilde (j - 1) * (uPlus j - uPlus (j - 1))
  have hw_inc : ∀ j : ℤ,
      w j = u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)) := h_inc
  have hw_sum : HasBoundedDiscreteTV w :=
    hasBoundedDiscreteTV_of_hartenIncremental hu hw_inc hC hD hCD
  have hw_tv : discreteTotalVariation w ≤ discreteTotalVariation u :=
    discreteTotalVariation_le_of_hartenIncremental hu hw_inc hC hD hCD
  let Δp : ℤ → ℝ := fun k ↦ |uPlus (k + 1) - uPlus k|
  have hC_shift : Summable (fun j : ℤ ↦ Ctilde (j + 1) * Δp (j + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hCtilde_sum
  have hD_shift : Summable (fun j : ℤ ↦ Dtilde (j - 1) * Δp (j - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hDtilde_sum
  have hmaj_sum : Summable (fun j : ℤ ↦
      |w (j + 1) - w j| + Ctilde (j + 1) * Δp (j + 1) + Dtilde (j - 1) * Δp (j - 1)) :=
    (hw_sum.add hC_shift).add hD_shift
  have h_ptwise : ∀ j : ℤ, (1 + Ctilde j + Dtilde j) * Δp j ≤
      |w (j + 1) - w j| + Ctilde (j + 1) * Δp (j + 1) + Dtilde (j - 1) * Δp (j - 1) := by
    intro j
    have hcoeff : 0 ≤ 1 + Ctilde j + Dtilde j := by linarith [hCtilde j, hDtilde j]
    have hid : (1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j) =
        (w (j + 1) - w j) + Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)) +
          Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1)) := by
      dsimp only [w]; simp only [add_sub_cancel_right, sub_add_cancel]; ring
    have htri : |(1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j)| ≤
        |w (j + 1) - w j| + |Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1))| +
          |Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1))| := by
      rw [hid]
      linarith [abs_add_le (w (j + 1) - w j + Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)))
          (Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1))),
        abs_add_le (w (j + 1) - w j) (Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)))]
    rw [abs_mul, abs_of_nonneg hcoeff] at htri
    rw [abs_mul, abs_of_nonneg (hCtilde (j + 1))] at htri
    rw [abs_mul, abs_of_nonneg (hDtilde (j - 1))] at htri
    exact htri
  have hΔp_le : ∀ j : ℤ, Δp j ≤ (1 + Ctilde j + Dtilde j) * Δp j := fun j ↦ by
    have h1 : 1 ≤ 1 + Ctilde j + Dtilde j := by linarith [hCtilde j, hDtilde j]
    calc Δp j = 1 * Δp j := (one_mul _).symm
      _ ≤ (1 + Ctilde j + Dtilde j) * Δp j := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have huPlus_sum : HasBoundedDiscreteTV uPlus :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ (hΔp_le j).trans (h_ptwise j)
  have hlhs_sum : Summable (fun j : ℤ ↦ (1 + Ctilde j + Dtilde j) * Δp j) :=
    (huPlus_sum.add hCtilde_sum).add hDtilde_sum |>.congr fun j ↦ by ring
  have htsum_le : (∑' j : ℤ, (1 + Ctilde j + Dtilde j) * Δp j) ≤
      ∑' j : ℤ,
        (|w (j + 1) - w j| + Ctilde (j + 1) * Δp (j + 1) + Dtilde (j - 1) * Δp (j - 1)) :=
    Summable.tsum_le_tsum h_ptwise hlhs_sum hmaj_sum
  have hlhs_eq : (∑' j : ℤ, (1 + Ctilde j + Dtilde j) * Δp j) =
      (∑' j : ℤ, Δp j) + (∑' j : ℤ, Ctilde j * Δp j) + (∑' j : ℤ, Dtilde j * Δp j) := by
    dsimp only [Δp]
    rw [← Summable.tsum_add huPlus_sum hCtilde_sum,
      ← Summable.tsum_add (huPlus_sum.add hCtilde_sum) hDtilde_sum]
    exact tsum_congr fun j ↦ by ring
  have hrhs_eq :
      (∑' j : ℤ,
        (|w (j + 1) - w j| + Ctilde (j + 1) * Δp (j + 1) + Dtilde (j - 1) * Δp (j - 1))) =
      (∑' j : ℤ, |w (j + 1) - w j|) + (∑' j : ℤ, Ctilde j * Δp j) +
        (∑' j : ℤ, Dtilde j * Δp j) := by
    have hC_tsum : (∑' j : ℤ, Ctilde (j + 1) * Δp (j + 1)) = ∑' j : ℤ, Ctilde j * Δp j :=
      (Equiv.addRight (1 : ℤ)).tsum_eq (fun k ↦ Ctilde k * Δp k)
    have hD_tsum : (∑' j : ℤ, Dtilde (j - 1) * Δp (j - 1)) = ∑' j : ℤ, Dtilde j * Δp j :=
      (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ Dtilde k * Δp k)
    rw [Summable.tsum_add (hw_sum.add hC_shift) hD_shift, Summable.tsum_add hw_sum hC_shift,
      hC_tsum, hD_tsum]
  rw [hlhs_eq, hrhs_eq] at htsum_le
  have htv_w : discreteTotalVariation uPlus ≤ discreteTotalVariation w := by
    rw [discreteTotalVariation_def, discreteTotalVariation_def]
    linarith
  exact ⟨huPlus_sum, htv_w.trans hw_tv⟩

/-- **Harten's Unconditional Implicit Incremental TVD Theorem (TV summability)** on `ℤ → ℝ`.
Requires no upper bound on the implicit coefficients `Ctilde` and `Dtilde`. -/
theorem hasBoundedDiscreteTV_of_hartenImplicitIncremental {u uPlus Ctilde Dtilde C D : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_sum : Summable (fun j : ℤ ↦ Ctilde j * |uPlus (j + 1) - uPlus j|))
    (hDtilde_sum : Summable (fun j : ℤ ↦ Dtilde j * |uPlus (j + 1) - uPlus j|))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    HasBoundedDiscreteTV uPlus :=
  (hartenImplicitIncremental_aux hu h_inc hCtilde hDtilde hCtilde_sum hDtilde_sum hC hD hCD).1

/-- **Harten's Unconditional Implicit Incremental TVD Theorem (TVD bound)** on `ℤ → ℝ`.
Establishes `discreteTotalVariation uPlus ≤ discreteTotalVariation u` unconditionally in the
implicit coefficients `Ctilde, Dtilde ≥ 0`. -/
theorem discreteTotalVariation_le_of_hartenImplicitIncremental
    {u uPlus Ctilde Dtilde C D : ℤ → ℝ} (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_sum : Summable (fun j : ℤ ↦ Ctilde j * |uPlus (j + 1) - uPlus j|))
    (hDtilde_sum : Summable (fun j : ℤ ↦ Dtilde j * |uPlus (j + 1) - uPlus j|))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    discreteTotalVariation uPlus ≤ discreteTotalVariation u :=
  (hartenImplicitIncremental_aux hu h_inc hCtilde hDtilde hCtilde_sum hDtilde_sum hC hD hCD).2

/-- **Harten's Unconditional Implicit Incremental TVD Theorem (bounded-coefficient form)** on
`ℤ → ℝ`: when `Ctilde` and `Dtilde` are bounded above and `HasBoundedDiscreteTV uPlus` holds,
the coefficient-weighted variation series are automatically summable. -/
theorem discreteTotalVariation_le_of_hartenImplicitIncremental_of_bounded
    {u uPlus Ctilde Dtilde C D : ℤ → ℝ} {BC BD : ℝ}
    (hu : HasBoundedDiscreteTV u) (huPlus : HasBoundedDiscreteTV uPlus)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_bdd : ∀ j : ℤ, Ctilde j ≤ BC) (hDtilde_bdd : ∀ j : ℤ, Dtilde j ≤ BD)
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    discreteTotalVariation uPlus ≤ discreteTotalVariation u :=
  discreteTotalVariation_le_of_hartenImplicitIncremental hu h_inc hCtilde hDtilde
    (summable_mul_of_nonneg_le Ctilde huPlus (fun _ ↦ abs_nonneg _) hCtilde hCtilde_bdd)
    (summable_mul_of_nonneg_le Dtilde huPlus (fun _ ↦ abs_nonneg _) hDtilde hDtilde_bdd)
    hC hD hCD

/-- **Pure Backward-Euler Implicit Harten TVD Theorem (TV summability)** on `ℤ → ℝ`,
corresponding to `C = 0` and `D = 0`. -/
theorem hasBoundedDiscreteTV_of_hartenBackwardEuler {u uPlus Ctilde Dtilde : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) = u j)
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_sum : Summable (fun j : ℤ ↦ Ctilde j * |uPlus (j + 1) - uPlus j|))
    (hDtilde_sum : Summable (fun j : ℤ ↦ Dtilde j * |uPlus (j + 1) - uPlus j|)) :
    HasBoundedDiscreteTV uPlus :=
  hasBoundedDiscreteTV_of_hartenImplicitIncremental (C := 0) (D := 0) hu
    (fun j ↦ by simpa using h_inc j) hCtilde hDtilde hCtilde_sum hDtilde_sum
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)

/-- **Pure Backward-Euler Implicit Harten TVD Theorem (TVD bound)** on `ℤ → ℝ`,
corresponding to `C = 0` and `D = 0`. -/
theorem discreteTotalVariation_le_of_hartenBackwardEuler {u uPlus Ctilde Dtilde : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) = u j)
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_sum : Summable (fun j : ℤ ↦ Ctilde j * |uPlus (j + 1) - uPlus j|))
    (hDtilde_sum : Summable (fun j : ℤ ↦ Dtilde j * |uPlus (j + 1) - uPlus j|)) :
    discreteTotalVariation uPlus ≤ discreteTotalVariation u :=
  discreteTotalVariation_le_of_hartenImplicitIncremental (C := 0) (D := 0) hu
    (fun j ↦ by simpa using h_inc j) hCtilde hDtilde hCtilde_sum hDtilde_sum
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)

private lemma abs_sub_nat_le_sum (u : ℤ → ℝ) (n : ℕ) :
    |u (n : ℤ) - u 0| ≤ ∑ i ∈ Finset.range n, |u ((i : ℤ) + 1) - u (i : ℤ)| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    calc |u ((k : ℤ) + 1) - u 0|
        = |(u ((k : ℤ) + 1) - u (k : ℤ)) + (u (k : ℤ) - u 0)| := by ring_nf
      _ ≤ |u ((k : ℤ) + 1) - u (k : ℤ)| + |u (k : ℤ) - u 0| := abs_add_le _ _
      _ ≤ (∑ i ∈ Finset.range k, |u ((i : ℤ) + 1) - u (i : ℤ)|) +
            |u ((k : ℤ) + 1) - u (k : ℤ)| := by linarith

private lemma abs_sub_neg_nat_le_sum (u : ℤ → ℝ) (n : ℕ) :
    |u (-(n : ℤ)) - u 0| ≤
      ∑ i ∈ Finset.range n, |u (-((i + 1 : ℕ) : ℤ) + 1) - u (-((i + 1 : ℕ) : ℤ))| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    calc |u (-((k + 1 : ℕ) : ℤ)) - u 0|
        = |(u (-((k + 1 : ℕ) : ℤ)) - u (-(k : ℤ))) + (u (-(k : ℤ)) - u 0)| := by ring_nf
      _ ≤ |u (-((k + 1 : ℕ) : ℤ)) - u (-(k : ℤ))| + |u (-(k : ℤ)) - u 0| := abs_add_le _ _
      _ = |u (-((k + 1 : ℕ) : ℤ) + 1) - u (-((k + 1 : ℕ) : ℤ))| + |u (-(k : ℤ)) - u 0| := by
          rw [hstep, abs_sub_comm]
      _ ≤ (∑ i ∈ Finset.range k, |u (-((i + 1 : ℕ) : ℤ) + 1) - u (-((i + 1 : ℕ) : ℤ))|) +
            |u (-((k + 1 : ℕ) : ℤ) + 1) - u (-((k + 1 : ℕ) : ℤ))| := by linarith

/-- Every sequence `u : ℤ → ℝ` with `HasBoundedDiscreteTV u` satisfies the global excursion
bound `|u k - u 0| ≤ discreteTotalVariation u` for all `k : ℤ`. -/
theorem abs_sub_zero_le_discreteTotalVariation {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u)
    (k : ℤ) : |u k - u 0| ≤ discreteTotalVariation u := by
  rw [discreteTotalVariation_def]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · refine (abs_sub_nat_le_sum u n).trans ?_
    have hinj : Function.Injective (fun i : ℕ ↦ (i : ℤ)) := Int.ofNat_injective
    rw [← Finset.sum_image (f := fun j : ℤ ↦ |u (j + 1) - u j|) (g := fun i : ℕ ↦ (i : ℤ))
      (fun a _ b _ h ↦ hinj h)]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _) hu
  · refine (abs_sub_neg_nat_le_sum u n).trans ?_
    have hinj : Function.Injective (fun i : ℕ ↦ -((i + 1 : ℕ) : ℤ)) := fun a b h ↦ by
      have h1 : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := by linarith
      exact Nat.succ.inj (Int.ofNat.inj h1)
    rw [← Finset.sum_image (f := fun j : ℤ ↦ |u (j + 1) - u j|)
      (g := fun i : ℕ ↦ -((i + 1 : ℕ) : ℤ)) (fun a _ b _ h ↦ hinj h)]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _) hu

/-- A sequence `u : ℤ → ℝ` with `HasBoundedDiscreteTV u` has range bounded above. -/
theorem bddAbove_range_of_hasBoundedDiscreteTV {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    BddAbove (Set.range u) := by
  refine ⟨u 0 + discreteTotalVariation u, ?_⟩
  rintro _ ⟨k, rfl⟩
  linarith [(abs_le.mp (abs_sub_zero_le_discreteTotalVariation hu k)).2]

/-- A sequence `u : ℤ → ℝ` with `HasBoundedDiscreteTV u` has range bounded below. -/
theorem bddBelow_range_of_hasBoundedDiscreteTV {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    BddBelow (Set.range u) := by
  refine ⟨u 0 - discreteTotalVariation u, ?_⟩
  rintro _ ⟨k, rfl⟩
  linarith [(abs_le.mp (abs_sub_zero_le_discreteTotalVariation hu k)).1]

/-- **Implicit Harten Pointwise Maximum Principle** on `ℤ → ℝ`: when `uPlus` has bounded range
and bounded non-negative implicit coefficients `Ctilde ≤ BC`, `Dtilde ≤ BD`, while explicit
coefficients satisfy `0 ≤ C j`, `0 ≤ D j`, `C j + D (j - 1) ≤ 1`, bounds `u k ∈ [m, M]`
propagate unconditionally to `uPlus j ∈ [m, M]`. -/
theorem mem_Icc_of_hartenImplicitIncremental {u uPlus Ctilde Dtilde C D : ℤ → ℝ}
    {BC BD m M : ℝ}
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_bdd : ∀ j : ℤ, Ctilde j ≤ BC) (hDtilde_bdd : ∀ j : ℤ, Dtilde j ≤ BD)
    (h_bddBelow : BddBelow (Set.range uPlus)) (h_bddAbove : BddAbove (Set.range uPlus))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j)
    (hCD_shift : ∀ j : ℤ, C j + D (j - 1) ≤ 1)
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ uPlus j ∧ uPlus j ≤ M := by
  let w : ℤ → ℝ := fun k ↦
    uPlus k - Ctilde k * (uPlus (k + 1) - uPlus k) + Dtilde (k - 1) * (uPlus k - uPlus (k - 1))
  have hw_bdd : ∀ k : ℤ, m ≤ w k ∧ w k ≤ M :=
    mem_Icc_of_hartenIncremental h_inc hC hD hCD_shift hu_bdd
  have hBC : 0 ≤ BC := (hCtilde 0).trans (hCtilde_bdd 0)
  have hBD : 0 ≤ BD := (hDtilde 0).trans (hDtilde_bdd 0)
  have hK_pos : 0 < 1 + BC + BD := by linarith
  set S : ℝ := ⨆ k : ℤ, uPlus k
  set s : ℝ := ⨅ k : ℤ, uPlus k
  have hle_S : ∀ k : ℤ, uPlus k ≤ S := fun k ↦ le_ciSup h_bddAbove k
  have hs_le : ∀ k : ℤ, s ≤ uPlus k := fun k ↦ ciInf_le h_bddBelow k
  have hS_le : S ≤ M := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (1 + BC + BD)
    have hδ_pos : 0 < δ := div_pos hε hK_pos
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (sub_lt_self S hδ_pos)
    have hC_term : -BC * δ ≤ Ctilde k * (uPlus k - uPlus (k + 1)) := by
      have hdiff : -δ ≤ uPlus k - uPlus (k + 1) := by linarith [hle_S (k + 1)]
      calc -BC * δ = BC * (-δ) := by ring
        _ ≤ Ctilde k * (-δ) := mul_le_mul_of_nonpos_right (hCtilde_bdd k) (by linarith)
        _ ≤ Ctilde k * (uPlus k - uPlus (k + 1)) :=
            mul_le_mul_of_nonneg_left hdiff (hCtilde k)
    have hD_term : -BD * δ ≤ Dtilde (k - 1) * (uPlus k - uPlus (k - 1)) := by
      have hdiff : -δ ≤ uPlus k - uPlus (k - 1) := by linarith [hle_S (k - 1)]
      calc -BD * δ = BD * (-δ) := by ring
        _ ≤ Dtilde (k - 1) * (-δ) :=
            mul_le_mul_of_nonpos_right (hDtilde_bdd (k - 1)) (by linarith)
        _ ≤ Dtilde (k - 1) * (uPlus k - uPlus (k - 1)) :=
            mul_le_mul_of_nonneg_left hdiff (hDtilde (k - 1))
    have hw_eq : w k = uPlus k + Ctilde k * (uPlus k - uPlus (k + 1)) +
        Dtilde (k - 1) * (uPlus k - uPlus (k - 1)) := by dsimp only [w]; ring
    have hstep : S ≤ M + (1 + BC + BD) * δ := by linarith [(hw_bdd k).2]
    rwa [show (1 + BC + BD) * δ = ε by dsimp only [δ]; field_simp [hK_pos.ne']] at hstep
  have hm_le : m ≤ s := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (1 + BC + BD)
    have hδ_pos : 0 < δ := div_pos hε hK_pos
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right s hδ_pos)
    have hC_term : Ctilde k * (uPlus k - uPlus (k + 1)) ≤ BC * δ := by
      have hdiff : uPlus k - uPlus (k + 1) ≤ δ := by linarith [hs_le (k + 1)]
      calc Ctilde k * (uPlus k - uPlus (k + 1))
          ≤ Ctilde k * δ := mul_le_mul_of_nonneg_left hdiff (hCtilde k)
        _ ≤ BC * δ := mul_le_mul_of_nonneg_right (hCtilde_bdd k) hδ_pos.le
    have hD_term : Dtilde (k - 1) * (uPlus k - uPlus (k - 1)) ≤ BD * δ := by
      have hdiff : uPlus k - uPlus (k - 1) ≤ δ := by linarith [hs_le (k - 1)]
      calc Dtilde (k - 1) * (uPlus k - uPlus (k - 1))
          ≤ Dtilde (k - 1) * δ := mul_le_mul_of_nonneg_left hdiff (hDtilde (k - 1))
        _ ≤ BD * δ := mul_le_mul_of_nonneg_right (hDtilde_bdd (k - 1)) hδ_pos.le
    have hw_eq : w k = uPlus k + Ctilde k * (uPlus k - uPlus (k + 1)) +
        Dtilde (k - 1) * (uPlus k - uPlus (k - 1)) := by dsimp only [w]; ring
    have hstep : m ≤ s + (1 + BC + BD) * δ := by linarith [(hw_bdd k).1]
    rwa [show (1 + BC + BD) * δ = ε by dsimp only [δ]; field_simp [hK_pos.ne']] at hstep
  exact ⟨hm_le.trans (hs_le j), (hle_S j).trans hS_le⟩

/-- **Implicit Harten Pointwise Maximum Principle** on `ℤ → ℝ` under `HasBoundedDiscreteTV uPlus`
and bounded implicit coefficients `Ctilde ≤ BC`, `Dtilde ≤ BD`. -/
theorem mem_Icc_of_hartenImplicitIncremental_of_hasBoundedDiscreteTV
    {u uPlus Ctilde Dtilde C D : ℤ → ℝ} {BC BD m M : ℝ} (huPlus : HasBoundedDiscreteTV uPlus)
    (h_inc : ∀ j : ℤ,
      uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
          Dtilde (j - 1) * (uPlus j - uPlus (j - 1)) =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hCtilde : ∀ j : ℤ, 0 ≤ Ctilde j) (hDtilde : ∀ j : ℤ, 0 ≤ Dtilde j)
    (hCtilde_bdd : ∀ j : ℤ, Ctilde j ≤ BC) (hDtilde_bdd : ∀ j : ℤ, Dtilde j ≤ BD)
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j)
    (hCD_shift : ∀ j : ℤ, C j + D (j - 1) ≤ 1)
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ uPlus j ∧ uPlus j ≤ M :=
  mem_Icc_of_hartenImplicitIncremental h_inc hCtilde hDtilde hCtilde_bdd hDtilde_bdd
    (bddBelow_range_of_hasBoundedDiscreteTV huPlus)
    (bddAbove_range_of_hasBoundedDiscreteTV huPlus) hC hD hCD_shift hu_bdd j

end ImplicitHartenInt

/-! ## 2. Implicit Conservative Finite-Volume Steps and Rusanov TVD Stability on `ℤ → ℝ` -/

section ImplicitRusanovInt

/-- An implicit conservative finite-volume step on `ℤ` with mesh ratio `lam` and numerical flux
`fHat`, relating `u` at the current step and `uPlus` at the next step. -/
def IsImplicitConservativeFVStep (lam : ℝ) (fHat : ℝ → ℝ → ℝ) (u uPlus : ℤ → ℝ) : Prop :=
  ∀ j : ℤ, uPlus j + lam * (fHat (uPlus j) (uPlus (j + 1)) - fHat (uPlus (j - 1)) (uPlus j)) = u j

/-- Definitional unfolding of `IsImplicitConservativeFVStep`. -/
lemma isImplicitConservativeFVStep_def (lam : ℝ) (fHat : ℝ → ℝ → ℝ) (u uPlus : ℤ → ℝ) :
    IsImplicitConservativeFVStep lam fHat u uPlus =
      (∀ j : ℤ,
        uPlus j + lam * (fHat (uPlus j) (uPlus (j + 1)) - fHat (uPlus (j - 1)) (uPlus j)) =
          u j) := by rfl

/-- Characterization of `IsImplicitConservativeFVStep` as pointwise residual identity on `ℤ`. -/
lemma isImplicitConservativeFVStep_iff {lam : ℝ} {fHat : ℝ → ℝ → ℝ}
    {u uPlus : ℤ → ℝ} :
    IsImplicitConservativeFVStep lam fHat u uPlus ↔
      ∀ j : ℤ,
        uPlus j + lam * (fHat (uPlus j) (uPlus (j + 1)) - fHat (uPlus (j - 1)) (uPlus j)) =
          u j := Iff.rfl

private lemma rusanov_implicit_harten_coeffs {f : ℝ → ℝ} {aMax α lam : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α)
    (hlam : 0 ≤ lam) (uPlus : ℤ → ℝ) :
    ∃ Ctilde Dtilde : ℤ → ℝ,
      (∀ j : ℤ,
        uPlus j + lam * (rusanovFlux f α (uPlus j) (uPlus (j + 1)) -
            rusanovFlux f α (uPlus (j - 1)) (uPlus j)) =
          uPlus j - Ctilde j * (uPlus (j + 1) - uPlus j) +
            Dtilde (j - 1) * (uPlus j - uPlus (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ Ctilde j) ∧ (∀ j : ℤ, 0 ≤ Dtilde j) ∧
      (∀ j : ℤ, Ctilde j ≤ lam * α) ∧ (∀ j : ℤ, Dtilde j ≤ lam * α) := by
  have haMax : 0 ≤ aMax := by simpa using (abs_nonneg (f 1 - f 0)).trans (hf 0 1)
  let q : ℤ → ℝ := fun j ↦
    if uPlus (j + 1) = uPlus j then 0
    else (f (uPlus (j + 1)) - f (uPlus j)) / (uPlus (j + 1) - uPlus j)
  have hq_mul : ∀ j : ℤ, f (uPlus (j + 1)) - f (uPlus j) = q j * (uPlus (j + 1) - uPlus j) := by
    intro j; dsimp only [q]; split_ifs with h_eq
    · simp [h_eq]
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h_eq)).symm
  have hq_abs : ∀ j : ℤ, |q j| ≤ α := fun j ↦ by
    dsimp only [q]; split_ifs with h_eq
    · simpa using haMax.trans hα
    · have hpos : 0 < |uPlus (j + 1) - uPlus j| := abs_pos.mpr (sub_ne_zero.mpr h_eq)
      rw [abs_div, div_le_iff₀ hpos]
      exact (hf (uPlus j) (uPlus (j + 1))).trans (mul_le_mul_of_nonneg_right hα hpos.le)
  refine ⟨fun j ↦ (lam / 2) * (α - q j), fun j ↦ (lam / 2) * (α + q j),
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h1 := hq_mul j; have h2 := hq_mul (j - 1); simp only [sub_add_cancel] at h2
    have hflux : f (uPlus j) + f (uPlus (j + 1)) - (f (uPlus (j - 1)) + f (uPlus j)) =
        q j * (uPlus (j + 1) - uPlus j) + q (j - 1) * (uPlus j - uPlus (j - 1)) := by linarith
    rw [rusanovFlux_def, rusanovFlux_def]
    linear_combination lam * (1 / 2) * hflux
  · exact mul_nonneg (div_nonneg hlam zero_le_two) (by linarith [(abs_le.mp (hq_abs j)).2])
  · exact mul_nonneg (div_nonneg hlam zero_le_two) (by linarith [(abs_le.mp (hq_abs j)).1])
  · have hα_nonneg : 0 ≤ α := haMax.trans hα
    have hq_bdd : α - q j ≤ 2 * α := by linarith [(abs_le.mp (hq_abs j)).1]
    calc (lam / 2) * (α - q j) ≤ (lam / 2) * (2 * α) :=
          mul_le_mul_of_nonneg_left hq_bdd (div_nonneg hlam zero_le_two)
      _ = lam * α := by ring
  · have hα_nonneg : 0 ≤ α := haMax.trans hα
    have hq_bdd : α + q j ≤ 2 * α := by linarith [(abs_le.mp (hq_abs j)).2]
    calc (lam / 2) * (α + q j) ≤ (lam / 2) * (2 * α) :=
          mul_le_mul_of_nonneg_left hq_bdd (div_nonneg hlam zero_le_two)
      _ = lam * α := by ring

/-- **Implicit Rusanov Bounded-TV Propagation** on `ℤ → ℝ`: for an `aMax`-Lipschitz flux `f`,
`aMax ≤ α`, and any `lam ≥ 0`, if `uPlus` has bounded discrete total variation and satisfies
`IsImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus`, then `u` also has bounded discrete
total variation. -/
theorem hasBoundedDiscreteTV_of_isImplicitConservativeFVStep_rusanovFlux
    {f : ℝ → ℝ} {aMax α lam : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) {u uPlus : ℤ → ℝ}
    (huPlus : HasBoundedDiscreteTV uPlus)
    (hstep : IsImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus) :
    HasBoundedDiscreteTV u := by
  obtain ⟨Ctilde, Dtilde, h_rep, hCtilde, hDtilde, hCtilde_bdd, hDtilde_bdd⟩ :=
    rusanov_implicit_harten_coeffs hf hα hlam uPlus
  let Δp : ℤ → ℝ := fun k ↦ |uPlus (k + 1) - uPlus k|
  have hC_sum := summable_mul_of_nonneg_le Ctilde huPlus (fun _ ↦ abs_nonneg _) hCtilde hCtilde_bdd
  have hD_sum := summable_mul_of_nonneg_le Dtilde huPlus (fun _ ↦ abs_nonneg _) hDtilde hDtilde_bdd
  have hC_shift : Summable (fun j : ℤ ↦ Ctilde (j + 1) * Δp (j + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hC_sum
  have hD_shift : Summable (fun j : ℤ ↦ Dtilde (j - 1) * Δp (j - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hD_sum
  have hmaj : Summable (fun j : ℤ ↦
      (1 + Ctilde j + Dtilde j) * Δp j + Ctilde (j + 1) * Δp (j + 1) +
        Dtilde (j - 1) * Δp (j - 1)) :=
    (((huPlus.add hC_sum).add hD_sum |>.congr fun j ↦ by ring).add hC_shift).add hD_shift
  refine hmaj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ ?_
  have hj1 := (hstep (j + 1)).symm.trans (h_rep (j + 1))
  have hj0 := (hstep j).symm.trans (h_rep j)
  have hdiff : u (j + 1) - u j =
      (1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j) -
        Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)) -
        Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1)) := by
    rw [hj1, hj0]; simp only [add_sub_cancel_right, sub_add_cancel]; ring
  rw [hdiff]
  have htri : |(1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j) -
        Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)) -
        Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1))| ≤
      |(1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j)| +
        |Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1))| +
        |Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1))| := by
    linarith [abs_sub ((1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j) -
          Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)))
        (Dtilde (j - 1) * (uPlus (j - 1 + 1) - uPlus (j - 1))),
      abs_sub ((1 + Ctilde j + Dtilde j) * (uPlus (j + 1) - uPlus j))
        (Ctilde (j + 1) * (uPlus (j + 1 + 1) - uPlus (j + 1)))]
  refine htri.trans_eq ?_
  rw [abs_mul, abs_of_nonneg (by linarith [hCtilde j, hDtilde j]),
    abs_mul, abs_of_nonneg (hCtilde (j + 1)),
    abs_mul, abs_of_nonneg (hDtilde (j - 1))]

/-- **Unconditional Implicit Rusanov / Lax–Friedrichs TVD Theorem** on `ℤ → ℝ`: for any
`aMax`-Lipschitz flux `f`, `aMax ≤ α`, and **all** `lam ≥ 0` (no CFL restriction), every
solution `uPlus` with `HasBoundedDiscreteTV uPlus` of
`IsImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus` satisfies
`discreteTotalVariation uPlus ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_le_of_isImplicitConservativeFVStep_rusanovFlux
    {f : ℝ → ℝ} {aMax α lam : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) {u uPlus : ℤ → ℝ}
    (huPlus : HasBoundedDiscreteTV uPlus)
    (hstep : IsImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus) :
    discreteTotalVariation uPlus ≤ discreteTotalVariation u := by
  have hu : HasBoundedDiscreteTV u :=
    hasBoundedDiscreteTV_of_isImplicitConservativeFVStep_rusanovFlux hf hα hlam huPlus hstep
  obtain ⟨Ctilde, Dtilde, h_rep, hCtilde, hDtilde, hCtilde_bdd, hDtilde_bdd⟩ :=
    rusanov_implicit_harten_coeffs hf hα hlam uPlus
  exact discreteTotalVariation_le_of_hartenImplicitIncremental_of_bounded hu huPlus
    (fun j ↦ (h_rep j).symm.trans (by simpa using hstep j))
    hCtilde hDtilde hCtilde_bdd hDtilde_bdd (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num)

/-- **Unconditional Implicit Rusanov Pointwise Maximum Principle** on `ℤ → ℝ`: for any
`aMax`-Lipschitz flux `f`, `aMax ≤ α`, and all `lam ≥ 0`, bounds `u k ∈ [m, M]` propagate to any
bounded-TV solution `uPlus` of `IsImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus`. -/
theorem isImplicitConservativeFVStep_rusanovFlux_bounds
    {f : ℝ → ℝ} {aMax α lam m M : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) {u uPlus : ℤ → ℝ}
    (huPlus : HasBoundedDiscreteTV uPlus)
    (hstep : IsImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus)
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ uPlus j ∧ uPlus j ≤ M := by
  obtain ⟨Ctilde, Dtilde, h_rep, hCtilde, hDtilde, hCtilde_bdd, hDtilde_bdd⟩ :=
    rusanov_implicit_harten_coeffs hf hα hlam uPlus
  exact mem_Icc_of_hartenImplicitIncremental_of_hasBoundedDiscreteTV huPlus
    (fun k ↦ (h_rep k).symm.trans (by simpa using hstep k))
    hCtilde hDtilde hCtilde_bdd hDtilde_bdd (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) hu_bdd j

end ImplicitRusanovInt

/-! ## 3. Periodic Finite-Grid Total Variation and Explicit/Implicit Harten TVD on `Fin N → ℝ` -/

section PeriodicGridTVD

/-- Forward periodic grid index `(j + 1) mod N` on `Fin N` (`[NeZero N]`). -/
def periodicNext {N : ℕ} [NeZero N] (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Definitional unfolding of `periodicNext`. -/
lemma periodicNext_def {N : ℕ} [NeZero N] :
    (periodicNext : Fin N → Fin N) = fun j ↦ ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  rfl

/-- Value of `(periodicNext j).1` in `ℕ`. -/
@[simp, grind =] lemma periodicNext_val {N : ℕ} [NeZero N] (j : Fin N) :
    (periodicNext j).val = (j.val + 1) % N := by rfl

/-- Backward periodic grid index `(j + N - 1) mod N` on `Fin N` (`[NeZero N]`). -/
def periodicPrev {N : ℕ} [NeZero N] (j : Fin N) : Fin N :=
  ⟨(j.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Definitional unfolding of `periodicPrev`. -/
lemma periodicPrev_def {N : ℕ} [NeZero N] :
    (periodicPrev : Fin N →
        Fin N) = fun j ↦ ⟨(j.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  rfl

/-- Value of `(periodicPrev j).1` in `ℕ`. -/
@[simp, grind =] lemma periodicPrev_val {N : ℕ} [NeZero N] (j : Fin N) :
    (periodicPrev j).val = (j.val + N - 1) % N := by rfl

/-- `periodicNext` is left-inverse to `periodicPrev` on `Fin N`. -/
@[simp] theorem periodicNext_periodicPrev {N : ℕ} [NeZero N] (j : Fin N) :
    periodicNext (periodicPrev j) = j := by
  ext
  have hN : 1 ≤ N := NeZero.pos N
  rw [periodicNext_val, periodicPrev_val, Nat.mod_add_mod,
    show j.val + N - 1 + 1 = j.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- `periodicPrev` is left-inverse to `periodicNext` on `Fin N`. -/
@[simp] theorem periodicPrev_periodicNext {N : ℕ} [NeZero N] (j : Fin N) :
    periodicPrev (periodicNext j) = j := by
  ext
  have hN : 1 ≤ N := NeZero.pos N
  rw [periodicPrev_val, periodicNext_val,
    show (j.val + 1) % N + N - 1 = (j.val + 1) % N + (N - 1) by omega,
    Nat.mod_add_mod, show j.val + 1 + (N - 1) = j.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-- Periodic shift equivalence `j ↦ periodicNext j` on `Fin N` (`[NeZero N]`). -/
def periodicShiftEquiv (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun := periodicNext
  invFun := periodicPrev
  left_inv := periodicPrev_periodicNext
  right_inv := periodicNext_periodicPrev

/-- Definitional unfolding of `periodicShiftEquiv`. -/
lemma periodicShiftEquiv_def (N : ℕ) [NeZero N] :
    periodicShiftEquiv N =
      ⟨periodicNext, periodicPrev, periodicPrev_periodicNext, periodicNext_periodicPrev⟩ := by rfl

/-- Forward evaluation of `periodicShiftEquiv`. -/
@[simp, grind =] lemma periodicShiftEquiv_apply {N : ℕ} [NeZero N] (j : Fin N) :
    periodicShiftEquiv N j = periodicNext j := by rfl

/-- Inverse evaluation of `periodicShiftEquiv`. -/
@[simp, grind =] lemma periodicShiftEquiv_symm_apply {N : ℕ} [NeZero N] (j : Fin N) :
    (periodicShiftEquiv N).symm j = periodicPrev j := by rfl

/-- Summing a function over `periodicNext j` on `Fin N` equals summing over `j`. -/
theorem sum_periodicNext {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : Fin N → M) :
    ∑ j : Fin N, F (periodicNext j) = ∑ j : Fin N, F j :=
  Equiv.sum_comp (periodicShiftEquiv N) F

/-- Summing a function over `periodicPrev j` on `Fin N` equals summing over `j`. -/
theorem sum_periodicPrev {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : Fin N → M) :
    ∑ j : Fin N, F (periodicPrev j) = ∑ j : Fin N, F j :=
  Equiv.sum_comp (periodicShiftEquiv N).symm F

/-- Periodic discrete total variation `∑ j : Fin N, |u (periodicNext j) - u j|` on `Fin N → ℝ`. -/
def periodicTotalVariation {N : ℕ} [NeZero N] (u : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |u (periodicNext j) - u j|

/-- Definitional unfolding of `periodicTotalVariation`. -/
lemma periodicTotalVariation_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    periodicTotalVariation u = ∑ j : Fin N, |u (periodicNext j) - u j| := by rfl

/-- Pointwise evaluation form of `periodicTotalVariation`. -/
@[grind =] lemma periodicTotalVariation_apply {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    periodicTotalVariation u = ∑ j : Fin N, |u (periodicNext j) - u j| := by rfl

/-- Constant periodic grid profiles have zero periodic total variation. -/
@[simp] theorem periodicTotalVariation_const {N : ℕ} [NeZero N] (c : ℝ) :
    periodicTotalVariation (fun _ : Fin N ↦ c) = 0 := by
  rw [periodicTotalVariation_def]; simp

/-- Periodic discrete total variation is non-negative. -/
@[simp] theorem periodicTotalVariation_nonneg {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    0 ≤ periodicTotalVariation u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- A periodic grid profile has zero periodic total variation if and only if it is constant. -/
theorem periodicTotalVariation_eq_zero_iff_const {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    periodicTotalVariation u = 0 ↔ ∃ c : ℝ, u = fun _ : Fin N ↦ c := by
  constructor
  · intro h0
    rw [periodicTotalVariation_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h0
    have hstep : ∀ j : Fin N, u (periodicNext j) = u j := fun j ↦
      sub_eq_zero.mp (abs_eq_zero.mp (h0 j (Finset.mem_univ j)))
    have hwalk : ∀ k : ℕ, u ⟨k % N, Nat.mod_lt _ (NeZero.pos N)⟩ = u 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        have hsucc : (⟨(k + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) =
            periodicNext ⟨k % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
          ext; rw [periodicNext_val, Nat.mod_add_mod]
        rw [hsucc, hstep, ih]
    refine ⟨u 0, funext fun j ↦ ?_⟩
    simpa [Nat.mod_eq_of_lt j.isLt] using hwalk j.val
  · rintro ⟨c, rfl⟩
    exact periodicTotalVariation_const c

/-- **Periodic Explicit Harten Incremental TVD Theorem** on `Fin N → ℝ`. -/
theorem periodicTotalVariation_le_of_hartenIncremental {N : ℕ} [NeZero N]
    {u uPlus C D : Fin N → ℝ}
    (h_inc : ∀ j : Fin N,
      uPlus j =
        u j + C j * (u (periodicNext j) - u j) - D (periodicPrev j) * (u j - u (periodicPrev j)))
    (hC : ∀ j : Fin N, 0 ≤ C j) (hD : ∀ j : Fin N, 0 ≤ D j)
    (hCD : ∀ j : Fin N, C j + D j ≤ 1) :
    periodicTotalVariation uPlus ≤ periodicTotalVariation u := by
  let Δ : Fin N → ℝ := fun k ↦ |u (periodicNext k) - u k|
  have h_ptwise : ∀ j : Fin N, |uPlus (periodicNext j) - uPlus j| ≤
      (1 - C j - D j) * Δ j + C (periodicNext j) * Δ (periodicNext j) +
        D (periodicPrev j) * Δ (periodicPrev j) := fun j ↦ by
    have h1 := h_inc (periodicNext j)
    have h2 := h_inc j
    rw [periodicPrev_periodicNext] at h1
    have hdiff : uPlus (periodicNext j) - uPlus j =
        (1 - C j - D j) * (u (periodicNext j) - u j) +
          C (periodicNext j) * (u (periodicNext (periodicNext j)) - u (periodicNext j)) +
          D (periodicPrev j) * (u (periodicNext (periodicPrev j)) - u (periodicPrev j)) := by
      rw [h1, h2, periodicNext_periodicPrev]; ring
    rw [hdiff]
    have htri : |(1 - C j - D j) * (u (periodicNext j) - u j) +
          C (periodicNext j) * (u (periodicNext (periodicNext j)) - u (periodicNext j)) +
          D (periodicPrev j) * (u (periodicNext (periodicPrev j)) - u (periodicPrev j))| ≤
        |(1 - C j - D j) * (u (periodicNext j) - u j)| +
          |C (periodicNext j) * (u (periodicNext (periodicNext j)) - u (periodicNext j))| +
          |D (periodicPrev j) * (u (periodicNext (periodicPrev j)) - u (periodicPrev j))| := by
      linarith [abs_add_le ((1 - C j - D j) * (u (periodicNext j) - u j) +
            C (periodicNext j) * (u (periodicNext (periodicNext j)) - u (periodicNext j)))
          (D (periodicPrev j) * (u (periodicNext (periodicPrev j)) - u (periodicPrev j))),
        abs_add_le ((1 - C j - D j) * (u (periodicNext j) - u j))
          (C (periodicNext j) * (u (periodicNext (periodicNext j)) - u (periodicNext j)))]
    refine htri.trans_eq ?_
    rw [abs_mul, abs_of_nonneg (by linarith [hCD j]),
      abs_mul, abs_of_nonneg (hC (periodicNext j)),
      abs_mul, abs_of_nonneg (hD (periodicPrev j))]
  refine (Finset.sum_le_sum fun j _ ↦ h_ptwise j).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_periodicNext (fun k ↦ C k * Δ k), sum_periodicPrev (fun k ↦ D k * Δ k),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Periodic Explicit Harten Pointwise Maximum Principle** on `Fin N → ℝ`. -/
theorem mem_Icc_of_periodicHartenIncremental {N : ℕ} [NeZero N]
    {u uPlus C D : Fin N → ℝ} {m M : ℝ}
    (h_inc : ∀ j : Fin N,
      uPlus j =
        u j + C j * (u (periodicNext j) - u j) - D (periodicPrev j) * (u j - u (periodicPrev j)))
    (hC : ∀ j : Fin N, 0 ≤ C j) (hD : ∀ j : Fin N, 0 ≤ D j)
    (hCD_shift : ∀ j : Fin N, C j + D (periodicPrev j) ≤ 1)
    (hu_bdd : ∀ k : Fin N, m ≤ u k ∧ u k ≤ M) (j : Fin N) :
    m ≤ uPlus j ∧ uPlus j ≤ M := by
  have hw0 : 0 ≤ 1 - C j - D (periodicPrev j) := by linarith [hCD_shift j]
  rw [show uPlus j = (1 - C j - D (periodicPrev j)) * u j + C j * u (periodicNext j) +
      D (periodicPrev j) * u (periodicPrev j) by rw [h_inc j]; ring]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).1 hw0,
      mul_le_mul_of_nonneg_left (hu_bdd (periodicNext j)).1 (hC j),
      mul_le_mul_of_nonneg_left (hu_bdd (periodicPrev j)).1 (hD (periodicPrev j))],
    by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).2 hw0,
      mul_le_mul_of_nonneg_left (hu_bdd (periodicNext j)).2 (hC j),
      mul_le_mul_of_nonneg_left (hu_bdd (periodicPrev j)).2 (hD (periodicPrev j))]⟩

/-- **Periodic Unconditional Implicit Harten Incremental TVD Theorem** on `Fin N → ℝ`: requires no
summability or upper-bound hypotheses on the non-negative implicit coefficients `Ctilde, Dtilde`. -/
theorem periodicTotalVariation_le_of_hartenImplicitIncremental {N : ℕ} [NeZero N]
    {u uPlus Ctilde Dtilde C D : Fin N → ℝ}
    (h_inc : ∀ j : Fin N,
      uPlus j - Ctilde j * (uPlus (periodicNext j) - uPlus j) +
          Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j)) =
        u j + C j * (u (periodicNext j) - u j) - D (periodicPrev j) * (u j - u (periodicPrev j)))
    (hCtilde : ∀ j : Fin N, 0 ≤ Ctilde j) (hDtilde : ∀ j : Fin N, 0 ≤ Dtilde j)
    (hC : ∀ j : Fin N, 0 ≤ C j) (hD : ∀ j : Fin N, 0 ≤ D j)
    (hCD : ∀ j : Fin N, C j + D j ≤ 1) :
    periodicTotalVariation uPlus ≤ periodicTotalVariation u := by
  let w : Fin N → ℝ := fun j ↦
    uPlus j - Ctilde j * (uPlus (periodicNext j) - uPlus j) +
      Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j))
  have hw_tv : periodicTotalVariation w ≤ periodicTotalVariation u :=
    periodicTotalVariation_le_of_hartenIncremental h_inc hC hD hCD
  let Δp : Fin N → ℝ := fun k ↦ |uPlus (periodicNext k) - uPlus k|
  have h_ptwise : ∀ j : Fin N, (1 + Ctilde j + Dtilde j) * Δp j ≤
      |w (periodicNext j) - w j| + Ctilde (periodicNext j) * Δp (periodicNext j) +
        Dtilde (periodicPrev j) * Δp (periodicPrev j) := fun j ↦ by
    have hcoeff : 0 ≤ 1 + Ctilde j + Dtilde j := by linarith [hCtilde j, hDtilde j]
    have hid : (1 + Ctilde j + Dtilde j) * (uPlus (periodicNext j) - uPlus j) =
        (w (periodicNext j) - w j) +
          Ctilde (periodicNext j) *
            (uPlus (periodicNext (periodicNext j)) - uPlus (periodicNext j)) +
          Dtilde (periodicPrev j) *
            (uPlus (periodicNext (periodicPrev j)) - uPlus (periodicPrev j)) := by
      dsimp only [w]; rw [periodicPrev_periodicNext, periodicNext_periodicPrev]; ring
    have htri : |(1 + Ctilde j + Dtilde j) * (uPlus (periodicNext j) - uPlus j)| ≤
        |w (periodicNext j) - w j| +
          |Ctilde (periodicNext j) *
            (uPlus (periodicNext (periodicNext j)) - uPlus (periodicNext j))| +
          |Dtilde (periodicPrev j) *
            (uPlus (periodicNext (periodicPrev j)) - uPlus (periodicPrev j))| := by
      rw [hid]
      linarith [abs_add_le (w (periodicNext j) - w j +
            Ctilde (periodicNext j) *
              (uPlus (periodicNext (periodicNext j)) - uPlus (periodicNext j)))
          (Dtilde (periodicPrev j) *
            (uPlus (periodicNext (periodicPrev j)) - uPlus (periodicPrev j))),
        abs_add_le (w (periodicNext j) - w j)
          (Ctilde (periodicNext j) *
            (uPlus (periodicNext (periodicNext j)) - uPlus (periodicNext j)))]
    calc (1 + Ctilde j + Dtilde j) * Δp j
        = |(1 + Ctilde j + Dtilde j) * (uPlus (periodicNext j) - uPlus j)| := by
          rw [abs_mul, abs_of_nonneg hcoeff]
      _ ≤ |w (periodicNext j) - w j| + Ctilde (periodicNext j) * Δp (periodicNext j) +
            Dtilde (periodicPrev j) * Δp (periodicPrev j) := by
          refine htri.trans_eq ?_
          rw [abs_mul, abs_of_nonneg (hCtilde (periodicNext j)),
            abs_mul, abs_of_nonneg (hDtilde (periodicPrev j))]
  have hsum_le : (∑ j : Fin N, (1 + Ctilde j + Dtilde j) * Δp j) ≤
      ∑ j : Fin N,
        (|w (periodicNext j) - w j| + Ctilde (periodicNext j) * Δp (periodicNext j) +
          Dtilde (periodicPrev j) * Δp (periodicPrev j)) :=
    Finset.sum_le_sum fun j _ ↦ h_ptwise j
  have hlhs_eq : (∑ j : Fin N, (1 + Ctilde j + Dtilde j) * Δp j) =
      (∑ j : Fin N, Δp j) + (∑ j : Fin N, Ctilde j * Δp j) +
        (∑ j : Fin N, Dtilde j * Δp j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_eq : (∑ j : Fin N, (|w (periodicNext j) - w j| +
        Ctilde (periodicNext j) * Δp (periodicNext j) +
        Dtilde (periodicPrev j) * Δp (periodicPrev j))) =
      (∑ j : Fin N, |w (periodicNext j) - w j|) + (∑ j : Fin N, Ctilde j * Δp j) +
        (∑ j : Fin N, Dtilde j * Δp j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_periodicNext (fun k ↦ Ctilde k * Δp k), sum_periodicPrev (fun k ↦ Dtilde k * Δp k)]
  rw [hlhs_eq, hrhs_eq] at hsum_le
  have htv_w : periodicTotalVariation uPlus ≤ periodicTotalVariation w := by
    rw [periodicTotalVariation_def, periodicTotalVariation_def]; linarith
  exact htv_w.trans hw_tv

/-- **Periodic Unconditional Implicit Harten Pointwise Maximum Principle** on `Fin N → ℝ`:
since `Fin N` (`[NeZero N]`) attains both its maximum and minimum, `u k ∈ [m, M]` implies
`uPlus j ∈ [m, M]` unconditionally for all `Ctilde, Dtilde ≥ 0`. -/
theorem mem_Icc_of_periodicHartenImplicitIncremental {N : ℕ} [NeZero N]
    {u uPlus Ctilde Dtilde C D : Fin N → ℝ} {m M : ℝ}
    (h_inc : ∀ j : Fin N,
      uPlus j - Ctilde j * (uPlus (periodicNext j) - uPlus j) +
          Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j)) =
        u j + C j * (u (periodicNext j) - u j) - D (periodicPrev j) * (u j - u (periodicPrev j)))
    (hCtilde : ∀ j : Fin N, 0 ≤ Ctilde j) (hDtilde : ∀ j : Fin N, 0 ≤ Dtilde j)
    (hC : ∀ j : Fin N, 0 ≤ C j) (hD : ∀ j : Fin N, 0 ≤ D j)
    (hCD_shift : ∀ j : Fin N, C j + D (periodicPrev j) ≤ 1)
    (hu_bdd : ∀ k : Fin N, m ≤ u k ∧ u k ≤ M) (j : Fin N) :
    m ≤ uPlus j ∧ uPlus j ≤ M := by
  let w : Fin N → ℝ := fun k ↦
    uPlus k - Ctilde k * (uPlus (periodicNext k) - uPlus k) +
      Dtilde (periodicPrev k) * (uPlus k - uPlus (periodicPrev k))
  have hw_bdd : ∀ k : Fin N, m ≤ w k ∧ w k ≤ M :=
    mem_Icc_of_periodicHartenIncremental h_inc hC hD hCD_shift hu_bdd
  obtain ⟨jMax, _, hjMax⟩ := Finset.univ.exists_max_image uPlus Finset.univ_nonempty
  obtain ⟨jMin, _, hjMin⟩ := Finset.univ.exists_min_image uPlus Finset.univ_nonempty
  have hMax_le : uPlus jMax ≤ M := by
    have h1 : Ctilde jMax * (uPlus (periodicNext jMax) - uPlus jMax) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hCtilde jMax)
        (sub_nonpos.mpr (hjMax (periodicNext jMax) (Finset.mem_univ _)))
    have h2 : 0 ≤ Dtilde (periodicPrev jMax) * (uPlus jMax - uPlus (periodicPrev jMax)) :=
      mul_nonneg (hDtilde (periodicPrev jMax))
        (sub_nonneg.mpr (hjMax (periodicPrev jMax) (Finset.mem_univ _)))
    have hle_w : uPlus jMax ≤ w jMax := by dsimp only [w]; linarith
    exact hle_w.trans (hw_bdd jMax).2
  have hm_le_Min : m ≤ uPlus jMin := by
    have h1 : 0 ≤ Ctilde jMin * (uPlus (periodicNext jMin) - uPlus jMin) :=
      mul_nonneg (hCtilde jMin)
        (sub_nonneg.mpr (hjMin (periodicNext jMin) (Finset.mem_univ _)))
    have h2 : Dtilde (periodicPrev jMin) * (uPlus jMin - uPlus (periodicPrev jMin)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hDtilde (periodicPrev jMin))
        (sub_nonpos.mpr (hjMin (periodicPrev jMin) (Finset.mem_univ _)))
    have hw_le : w jMin ≤ uPlus jMin := by dsimp only [w]; linarith
    exact (hw_bdd jMin).1.trans hw_le
  exact ⟨hm_le_Min.trans (hjMin j (Finset.mem_univ j)), (hjMax j (Finset.mem_univ j)).trans hMax_le⟩

/-- Explicit periodic conservative finite-volume step on `Fin N → ℝ` (`[NeZero N]`). -/
def periodicConservativeFVStep {N : ℕ} [NeZero N] (lam : ℝ) (fHat : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  u j - lam * (fHat (u j) (u (periodicNext j)) - fHat (u (periodicPrev j)) (u j))

/-- Definitional unfolding of `periodicConservativeFVStep`. -/
lemma periodicConservativeFVStep_def {N : ℕ} [NeZero N] (lam : ℝ) (fHat : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) :
    periodicConservativeFVStep lam fHat u =
      fun j : Fin N ↦
        u j - lam * (fHat (u j) (u (periodicNext j)) - fHat (u (periodicPrev j)) (u j)) := by rfl

/-- Pointwise evaluation of `periodicConservativeFVStep` at cell index `j : Fin N`. -/
@[simp, grind =] lemma periodicConservativeFVStep_apply {N : ℕ} [NeZero N] (lam : ℝ)
    (fHat : ℝ → ℝ → ℝ) (u : Fin N → ℝ) (j : Fin N) :
    periodicConservativeFVStep lam fHat u j =
      u j - lam * (fHat (u j) (u (periodicNext j)) - fHat (u (periodicPrev j)) (u j)) := by rfl

/-- Implicit periodic conservative finite-volume step predicate on `Fin N → ℝ` (`[NeZero N]`). -/
def IsPeriodicImplicitConservativeFVStep {N : ℕ} [NeZero N] (lam : ℝ) (fHat : ℝ → ℝ → ℝ)
    (u uPlus : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    uPlus j + lam * (fHat (uPlus j) (uPlus (periodicNext j)) -
        fHat (uPlus (periodicPrev j)) (uPlus j)) = u j

/-- Definitional unfolding of `IsPeriodicImplicitConservativeFVStep`. -/
lemma isPeriodicImplicitConservativeFVStep_def {N : ℕ} [NeZero N] (lam : ℝ)
    (fHat : ℝ → ℝ → ℝ) (u uPlus : Fin N → ℝ) :
    IsPeriodicImplicitConservativeFVStep lam fHat u uPlus =
      (∀ j : Fin N,
        uPlus j + lam * (fHat (uPlus j) (uPlus (periodicNext j)) -
            fHat (uPlus (periodicPrev j)) (uPlus j)) = u j) := by rfl

/-- Characterization of `IsPeriodicImplicitConservativeFVStep` on `Fin N`. -/
lemma isPeriodicImplicitConservativeFVStep_iff {N : ℕ} [NeZero N]
    {lam : ℝ} {fHat : ℝ → ℝ → ℝ} {u uPlus : Fin N → ℝ} :
    IsPeriodicImplicitConservativeFVStep lam fHat u uPlus ↔
      ∀ j : Fin N,
        uPlus j + lam * (fHat (uPlus j) (uPlus (periodicNext j)) -
            fHat (uPlus (periodicPrev j)) (uPlus j)) = u j := Iff.rfl

private lemma periodic_rusanov_harten_coeffs {N : ℕ} [NeZero N] {f : ℝ → ℝ} {aMax α lam : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α) (hlam : 0 ≤ lam)
    (v : Fin N → ℝ) :
    ∃ C D : Fin N → ℝ,
      (∀ j : Fin N,
        lam * (rusanovFlux f α (v j) (v (periodicNext j)) -
            rusanovFlux f α (v (periodicPrev j)) (v j)) =
          -(C j * (v (periodicNext j) - v j) - D (periodicPrev j) * (v j - v (periodicPrev j)))) ∧
      (∀ j : Fin N, 0 ≤ C j) ∧ (∀ j : Fin N, 0 ≤ D j) ∧
      (∀ j : Fin N, C j + D j = lam * α) := by
  have haMax : 0 ≤ aMax := by simpa using (abs_nonneg (f 1 - f 0)).trans (hf 0 1)
  let q : Fin N → ℝ := fun j ↦
    if v (periodicNext j) = v j then 0
    else (f (v (periodicNext j)) - f (v j)) / (v (periodicNext j) - v j)
  have hq_mul : ∀ j : Fin N, f (v (periodicNext j)) - f (v j) =
      q j * (v (periodicNext j) - v j) := fun j ↦ by
    dsimp only [q]; split_ifs with h_eq
    · simp [h_eq]
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h_eq)).symm
  have hq_abs : ∀ j : Fin N, |q j| ≤ α := fun j ↦ by
    dsimp only [q]; split_ifs with h_eq
    · simpa using haMax.trans hα
    · have hpos : 0 < |v (periodicNext j) - v j| := abs_pos.mpr (sub_ne_zero.mpr h_eq)
      rw [abs_div, div_le_iff₀ hpos]
      exact (hf (v j) (v (periodicNext j))).trans (mul_le_mul_of_nonneg_right hα hpos.le)
  refine ⟨fun j ↦ (lam / 2) * (α - q j), fun j ↦ (lam / 2) * (α + q j),
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ by ring⟩
  · have h1 := hq_mul j; have h2 := hq_mul (periodicPrev j)
    rw [periodicNext_periodicPrev] at h2
    have hflux : f (v j) + f (v (periodicNext j)) - (f (v (periodicPrev j)) + f (v j)) =
        q j * (v (periodicNext j) - v j) + q (periodicPrev j) * (v j - v (periodicPrev j)) := by
      linarith
    rw [rusanovFlux_def, rusanovFlux_def]
    linear_combination lam * (1 / 2) * hflux
  · exact mul_nonneg (div_nonneg hlam zero_le_two) (by linarith [(abs_le.mp (hq_abs j)).2])
  · exact mul_nonneg (div_nonneg hlam zero_le_two) (by linarith [(abs_le.mp (hq_abs j)).1])

/-- **Periodic Explicit Rusanov / Lax–Friedrichs CFL TVD Theorem** on `Fin N → ℝ`. -/
theorem periodicTotalVariation_le_of_explicitRusanov {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α lam : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) (u : Fin N → ℝ) :
    periodicTotalVariation (periodicConservativeFVStep lam (rusanovFlux f α) u) ≤
      periodicTotalVariation u := by
  obtain ⟨C, D, hflux, hC, hD, hCD⟩ := periodic_rusanov_harten_coeffs hf hα hlam u
  exact periodicTotalVariation_le_of_hartenIncremental
    (fun j ↦ by
      rw [periodicConservativeFVStep_apply, hflux j]; ring)
    hC hD (fun j ↦ (hCD j).le.trans hcfl)

/-- **Periodic Explicit Rusanov Pointwise Maximum Principle** on `Fin N → ℝ` under `lam * α ≤ 1`. -/
theorem periodicConservativeFVStep_rusanovFlux_bounds {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α lam m M : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) {u : Fin N → ℝ}
    (hu_bdd : ∀ k : Fin N, m ≤ u k ∧ u k ≤ M) (j : Fin N) :
    m ≤ periodicConservativeFVStep lam (rusanovFlux f α) u j ∧
      periodicConservativeFVStep lam (rusanovFlux f α) u j ≤ M := by
  have hg : ∀ {a b : ℝ}, a ≤ b → (α * a - f a ≤ α * b - f b) ∧ (α * a + f a ≤ α * b + f b) :=
    fun {a b} hab ↦ by
      have hlip := abs_le.mp ((hf a b).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]))
      have hmul := mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hab)
      exact ⟨by linarith [hlip.2], by linarith [hlip.1]⟩
  rw [periodicConservativeFVStep_apply, rusanovFlux_def, rusanovFlux_def,
    show u j - lam * ((1 / 2 : ℝ) * (f (u j) + f (u (periodicNext j))) -
        (α / 2) * (u (periodicNext j) - u j) -
      ((1 / 2 : ℝ) * (f (u (periodicPrev j)) + f (u j)) -
        (α / 2) * (u j - u (periodicPrev j)))) =
      (1 - lam * α) * u j + (lam / 2) * (α * u (periodicNext j) - f (u (periodicNext j))) +
        (lam / 2) * (α * u (periodicPrev j) + f (u (periodicPrev j))) by ring]
  have h1 : 0 ≤ 1 - lam * α := sub_nonneg.mpr hcfl
  have h2 : 0 ≤ lam / 2 := div_nonneg hlam zero_le_two
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).1 h1,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (periodicNext j)).1).1) h2,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (periodicPrev j)).1).2) h2],
    by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).2 h1,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (periodicNext j)).2).1) h2,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (periodicPrev j)).2).2) h2]⟩

/-- **Periodic Unconditional Implicit Rusanov TVD Theorem** on `Fin N → ℝ`: for any
`aMax`-Lipschitz flux `f`, `aMax ≤ α`, and **all** `lam ≥ 0` (no CFL restriction), any solution
`uPlus` of `IsPeriodicImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus` satisfies
`periodicTotalVariation uPlus ≤ periodicTotalVariation u`. -/
theorem periodicTotalVariation_le_of_implicitRusanov {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α lam : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) {u uPlus : Fin N → ℝ}
    (hstep : IsPeriodicImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus) :
    periodicTotalVariation uPlus ≤ periodicTotalVariation u := by
  obtain ⟨Ctilde, Dtilde, hflux, hCtilde, hDtilde, _⟩ :=
    periodic_rusanov_harten_coeffs hf hα hlam uPlus
  exact periodicTotalVariation_le_of_hartenImplicitIncremental (C := 0) (D := 0)
    (fun j ↦ by
      have h0 := hstep j
      rw [hflux j] at h0
      simpa using (by linarith :
        uPlus j - Ctilde j * (uPlus (periodicNext j) - uPlus j) +
            Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j)) = u j))
    hCtilde hDtilde (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)

/-- **Periodic Unconditional Implicit Rusanov Pointwise Maximum Principle** on `Fin N → ℝ` for all
`lam ≥ 0`. -/
theorem isPeriodicImplicitConservativeFVStep_rusanovFlux_bounds {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α lam m M : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hlam : 0 ≤ lam) {u uPlus : Fin N → ℝ}
    (hstep : IsPeriodicImplicitConservativeFVStep lam (rusanovFlux f α) u uPlus)
    (hu_bdd : ∀ k : Fin N, m ≤ u k ∧ u k ≤ M) (j : Fin N) :
    m ≤ uPlus j ∧ uPlus j ≤ M := by
  obtain ⟨Ctilde, Dtilde, hflux, hCtilde, hDtilde, _⟩ :=
    periodic_rusanov_harten_coeffs hf hα hlam uPlus
  exact mem_Icc_of_periodicHartenImplicitIncremental (C := 0) (D := 0)
    (fun k ↦ by
      have h0 := hstep k
      rw [hflux k] at h0
      simpa using (by linarith :
        uPlus k - Ctilde k * (uPlus (periodicNext k) - uPlus k) +
            Dtilde (periodicPrev k) * (uPlus k - uPlus (periodicPrev k)) = u k))
    hCtilde hDtilde (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) hu_bdd j

end PeriodicGridTVD

/-! ## 4. Explicit CFL Breakdown and Unconditional Implicit TVD Witnesses -/

section Witnesses

/-- Nontrivial periodic total-variation witness: the step profile `![1, 1, 0, 0]` on `Fin 4`
has periodic total variation `2`. -/
theorem periodicTotalVariation_step4 :
    let u : Fin 4 → ℝ := ![1, 1, 0, 0]
    periodicTotalVariation u = 2 := by
  intro u
  rw [periodicTotalVariation_def, Fin.sum_univ_four]
  norm_num [u, periodicNext]

/-- Negative CFL-violation witness on `Fin 4`: for the linear flux `f = id` (`aMax = 1`, `α = 1`)
at mesh ratio `lam = 2` (violating `lam * α ≤ 1`), the explicit Rusanov step on `![65, 0, 0, 0]`
amplifies periodic total variation (`390 > 130`) and exits `[0, 65]`. -/
theorem explicitRusanov_not_tvd_and_not_mem_Icc_witness :
    let u : Fin 4 → ℝ := ![65, 0, 0, 0]
    periodicTotalVariation u = 130 ∧
      periodicTotalVariation (periodicConservativeFVStep 2 (rusanovFlux id 1) u) = 390 ∧
      periodicTotalVariation u <
        periodicTotalVariation (periodicConservativeFVStep 2 (rusanovFlux id 1) u) ∧
      periodicConservativeFVStep 2 (rusanovFlux id 1) u 0 = -65 := by
  intro u
  have h0 : periodicTotalVariation u = 130 := by
    rw [periodicTotalVariation_def, Fin.sum_univ_four]
    norm_num [u, periodicNext]
  have h1 : periodicTotalVariation (periodicConservativeFVStep 2 (rusanovFlux id 1) u) = 390 := by
    rw [periodicTotalVariation_def, Fin.sum_univ_four]
    simp only [periodicConservativeFVStep_apply, rusanovFlux_def]
    norm_num [u, periodicNext, periodicPrev]
  have h2 : periodicConservativeFVStep 2 (rusanovFlux id 1) u 0 = -65 := by
    simp only [periodicConservativeFVStep_apply, rusanovFlux_def]
    norm_num [u, periodicNext, periodicPrev]
  exact ⟨h0, h1, by linarith, h2⟩

/-- Positive unconditional implicit TVD witness on `Fin 4`: at the same CFL-violating ratio
`lam = 2` (`f = id`, `α = 1`) and on the same datum `![65, 0, 0, 0]`, the implicit Rusanov
solution `![27, 18, 12, 8]` satisfies `IsPeriodicImplicitConservativeFVStep 2 (rusanovFlux id 1)`,
reduces periodic total variation (`38 ≤ 130`), and stays within `[0, 65]`. -/
theorem implicitRusanov_tvd_and_mem_Icc_witness :
    let u : Fin 4 → ℝ := ![65, 0, 0, 0]
    let uPlus : Fin 4 → ℝ := ![27, 18, 12, 8]
    IsPeriodicImplicitConservativeFVStep 2 (rusanovFlux id 1) u uPlus ∧
      periodicTotalVariation uPlus = 38 ∧
      periodicTotalVariation uPlus ≤ periodicTotalVariation u ∧
      ∀ j : Fin 4, 0 ≤ uPlus j ∧ uPlus j ≤ 65 := by
  intro u uPlus
  have hstep : IsPeriodicImplicitConservativeFVStep 2 (rusanovFlux id 1) u uPlus := by
    intro j
    rw [rusanovFlux_def, rusanovFlux_def]
    fin_cases j <;> norm_num [u, uPlus, periodicNext, periodicPrev]
  have htv_sol : periodicTotalVariation uPlus = 38 := by
    rw [periodicTotalVariation_def, Fin.sum_univ_four]
    norm_num [uPlus, periodicNext]
  have htv_le := periodicTotalVariation_le_of_implicitRusanov (f := id) (aMax := 1) (α := 1)
    (lam := 2) (fun a b ↦ by simp) le_rfl (by norm_num) hstep
  have hbdd : ∀ j : Fin 4, 0 ≤ uPlus j ∧ uPlus j ≤ 65 :=
    isPeriodicImplicitConservativeFVStep_rusanovFlux_bounds (f := id) (aMax := 1) (α := 1)
      (lam := 2) (m := 0) (M := 65) (fun a b ↦ by simp) le_rfl (by norm_num) hstep
      (fun k ↦ by fin_cases k <;> norm_num [u])
  exact ⟨hstep, htv_sol, htv_le, hbdd⟩

/-- Positive infinite-grid witness on `ℤ → ℝ`: for `f = id`, `α = 1`, and `lam = 2`, the
Heaviside step `uPlus j = if 0 ≤ j then 1 else 0` is an implicit Rusanov update of
`u j = if j < 0 then 0 else if j = 0 then 3 else 1`, satisfying `1 ≤ 5` for discrete total
variation while violating explicit CFL (`lam * α = 2 > 1`). -/
theorem implicitRusanov_int_step_witness :
    let u : ℤ → ℝ := fun j ↦ if j < 0 then 0 else if j = 0 then 3 else 1
    let uPlus : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    IsImplicitConservativeFVStep 2 (rusanovFlux id 1) u uPlus ∧
      discreteTotalVariation uPlus = 1 ∧ discreteTotalVariation u = 5 ∧
      discreteTotalVariation uPlus ≤ discreteTotalVariation u := by
  intro u uPlus
  have hstep : IsImplicitConservativeFVStep 2 (rusanovFlux id 1) u uPlus := by
    intro j
    rw [rusanovFlux_def, rusanovFlux_def]
    dsimp only [id_eq]
    rw [show uPlus j + 2 * ((1 / 2 : ℝ) * (uPlus j + uPlus (j + 1)) -
          (1 / 2) * (uPlus (j + 1) - uPlus j) -
          ((1 / 2 : ℝ) * (uPlus (j - 1) + uPlus j) - (1 / 2) * (uPlus j - uPlus (j - 1)))) =
        3 * uPlus j - 2 * uPlus (j - 1) by ring]
    dsimp only [u, uPlus]
    split_ifs <;> try omega
    all_goals norm_num
  have htv_plus : discreteTotalVariation uPlus = 1 := discreteTotalVariation_unitStep
  have htv_u : discreteTotalVariation u = 5 := by
    rw [discreteTotalVariation_def, tsum_eq_sum (s := {(-1 : ℤ), 0})]
    · norm_num [u]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      dsimp only [u]
      split_ifs <;> try omega
      all_goals norm_num
  have htv_le := discreteTotalVariation_le_of_isImplicitConservativeFVStep_rusanovFlux
    (f := id) (aMax := 1) (α := 1) (lam := 2) (fun a b ↦ by simp) le_rfl (by norm_num)
    hasBoundedDiscreteTV_unitStep hstep
  exact ⟨hstep, htv_plus, htv_u, htv_le⟩

end Witnesses

end NumericalAnalysis

end

end
