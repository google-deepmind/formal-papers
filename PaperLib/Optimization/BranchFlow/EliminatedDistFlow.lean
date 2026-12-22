/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.BranchFlow.Basic
public import PaperLib.Optimization.BranchFlow.RadialTree
public import Mathlib.Analysis.Complex.Basic

/-!
# Eliminated Nonlinear DistFlow System, Complex Phasor Realization, and Current Bounds

Exact algebraic elimination and complex phasor realization theory for the nonlinear Baran--Wu
branch-flow (DistFlow) equations on a rooted radial distribution tree `T : RadialTreeTopology N`
with slack reference bus `0` and non-reference buses `Fin N`:

1. **Nonlinear radial DistFlow system (`Optimization.IsRadialDistFlow`)**: coupled active and
   reactive nodal balance, branch Ohm voltage-drop, and quadratic apparent-power current equations
   on `T`, nonnegativity of squared branch currents under positive bus voltages, and equivalence
   with the general network primitives `Optimization.nodalNetBranchFlow` and
   `Optimization.IsDistFlowOhm` from `PaperLib.Optimization.BranchFlow.Basic`.
2. **Eliminated `(v, l)` DistFlow equivalence (`Optimization.IsEliminatedDistFlow`,
   `Optimization.isRadialDistFlow_elim`,
   `Optimization.isRadialDistFlow_iff_isEliminatedDistFlow`)**:
   closed-form elimination `P = -D *ᵥ (p - r * l)` and `Q = -D *ᵥ (q - x * l)` of active and
   reactive branch power flows, yielding exact equivalence with the reduced system
   `v = v₀ 1 + 2 R p + 2 X q + M l` and
   `l n = (v n)⁻¹ * ‖(D (p + j q) - (D - I) diag(r + j x) l) n‖²` whenever squared bus voltages
   are nonzero.
3. **Complex phasor realization and Kirchhoff's Current Law
   (`Optimization.exists_complexPhasors_of_isRadialDistFlow`,
   `Optimization.isRadialDistFlow_sqrt_current_le_sum_descendants`)**: recursive construction of
   complex bus voltage phasors, branch current phasors, and net bus current injections realizing
   every positive-voltage radial DistFlow solution, together with the consequent subtree
   triangle-inequality upper bound on branch current magnitudes.

## Main declarations

- `Optimization.IsRadialDistFlow`, `Optimization.IsRadialDistFlow.nonneg_current`,
  `Optimization.isRadialDistFlow_iff_nodalNetBranchFlow_and_isDistFlowOhm`.
- `Optimization.IsEliminatedDistFlow`, `Optimization.IsRadialDistFlow.P_eq`,
  `Optimization.IsRadialDistFlow.Q_eq`, `Optimization.isRadialDistFlow_elim`,
  `Optimization.isRadialDistFlow_iff_isEliminatedDistFlow`.
- `Optimization.exists_complexPhasors_of_isRadialDistFlow`,
  `Optimization.isRadialDistFlow_sqrt_current_le_sum_descendants`.

## References

* Kin Cheong Sou, Henrik Sandberg, *Resilient Scheduling of Control Software Updates in Radial
  Power Distribution Systems*, arXiv:2307.12277 (2023) (source licensed under CC BY 4.0).
-/

public section

open Matrix Complex

namespace Optimization

/-! ### 1. Nonlinear Radial DistFlow System and Eliminated Equivalence -/

section EliminatedDistFlow

/-- Full four-equation Baran--Wu nonlinear DistFlow system on a rooted radial tree `T`:
1. Active nodal balance: `p = Aᵀ *ᵥ P + r * l`
2. Reactive nodal balance: `q = Aᵀ *ᵥ Q + x * l`
3. Ohm voltage drop: `A *ᵥ v + v₀ • a₀ = 2 (r * P + x * Q) - (r² + x²) * l`
4. Apparent-power current law: `l m = ((P m)² + (Q m)²) / busVoltage v₀ v (parent m)`. -/
structure IsRadialDistFlow {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (r x p q P Q v l : Fin N → ℝ) : Prop where
  /-- Active nodal power conservation across non-reference buses. -/
  p_balance : p = T.incidenceSubmatrixᵀ *ᵥ P + fun n ↦ r n * l n
  /-- Reactive nodal power conservation across non-reference buses. -/
  q_balance : q = T.incidenceSubmatrixᵀ *ᵥ Q + fun n ↦ x n * l n
  /-- Branch Ohm squared-voltage drop across all distribution lines. -/
  ohm_drop :
    T.incidenceSubmatrix *ᵥ v + v₀ • T.referenceIncidenceCol =
      fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m
  /-- Branch quadratic apparent-power and squared-current relation. -/
  branch_current :
    ∀ m : Fin N, l m = ((P m) ^ 2 + (Q m) ^ 2) / T.busVoltage v₀ v (T.parent m)

/-- Every radial DistFlow solution with positive slack and non-reference bus squared voltages has
nonnegative squared branch currents on every line. -/
theorem IsRadialDistFlow.nonneg_current {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x p q P Q v l : Fin N → ℝ}
    (h : IsRadialDistFlow T v₀ r x p q P Q v l)
    (hv₀ : 0 < v₀) (hv : ∀ n : Fin N, 0 < v n) (m : Fin N) :
    0 ≤ l m := by
  rw [h.branch_current m]
  refine div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨k, hps⟩
  · rw [hp0, T.busVoltage_zero]; exact hv₀.le
  · rw [hps, T.busVoltage_succ]; exact (hv k).le

/-- Bridge connecting `IsRadialDistFlow` to the general network primitives
`nodalNetBranchFlow` and `IsDistFlowOhm` from `PaperLib.Optimization.BranchFlow.Basic`. -/
theorem isRadialDistFlow_iff_nodalNetBranchFlow_and_isDistFlowOhm {N : ℕ}
    (T : RadialTreeTopology N) (v₀ : ℝ) (r x p q P Q v l : Fin N → ℝ) :
    IsRadialDistFlow T v₀ r x p q P Q v l ↔
      (∀ n : Fin N, nodalNetBranchFlow T.parent Fin.succ r P l n.succ = -p n) ∧
      (∀ n : Fin N, nodalNetBranchFlow T.parent Fin.succ x Q l n.succ = -q n) ∧
      IsDistFlowOhm T.parent Fin.succ r x P Q (T.busVoltage v₀ v) l ∧
      (∀ m : Fin N, l m = ((P m) ^ 2 + (Q m) ^ 2) / T.busVoltage v₀ v (T.parent m)) := by
  have hbal : ∀ (d F : Fin N → ℝ) (n : Fin N),
      nodalNetBranchFlow T.parent Fin.succ d F l n.succ =
        -(T.incidenceSubmatrixᵀ *ᵥ F + fun k ↦ d k * l k) n := by
    intro d F n
    simp only [nodalNetBranchFlow_apply, Pi.add_apply, mulVec, dotProduct,
      Matrix.transpose_apply, RadialTreeTopology.incidenceSubmatrix_apply, Fin.succ_inj]
    have hpt : ∀ e : Fin N,
        ((if n = e then F e - d e * l e else 0) - (if n.succ = T.parent e then F e else 0)) =
        -(((if T.parent e = n.succ then (1 : ℝ) else 0) - (if e = n then 1 else 0)) * F e +
          if n = e then d e * l e else 0) := fun e ↦ by
      by_cases h1 : n = e
      · subst h1
        by_cases h2 : n.succ = T.parent n <;> simp [h2, eq_comm]; ring
      · by_cases h2 : n.succ = T.parent e <;> simp [h1, h2, eq_comm]
    simp_rw [hpt, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hohm : IsDistFlowOhm T.parent Fin.succ r x P Q (T.busVoltage v₀ v) l ↔
      T.incidenceSubmatrix *ᵥ v + v₀ • T.referenceIncidenceCol =
        fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m := by
    rw [isDistFlowOhm_iff, funext_iff]
    refine forall_congr' fun m ↦ ?_
    rw [T.busVoltage_succ, T.busVoltage_parent_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun n ↦ ?_, hohm.mpr h.ohm_drop, h.branch_current⟩,
    fun ⟨hp, hq, ho, hc⟩ ↦ ⟨?_, ?_, hohm.mp ho, hc⟩⟩
  · rw [hbal, ← h.p_balance]
  · rw [hbal, ← h.q_balance]
  · ext n; have hpn := hp n; rw [hbal] at hpn; linarith
  · ext n; have hqn := hq n; rw [hbal] at hqn; linarith

/-- Eliminated nonlinear DistFlow system on `(v, l)` with active and reactive branch power flows
`P` and `Q` eliminated via incidence--descendant duality:
1. `v = v₀ 1 + 2 R p + 2 X q + M l`
2. `l n = (v n)⁻¹ * ‖(D (p + j q) - (D - I) diag(r + j x) l) n‖²`. -/
structure IsEliminatedDistFlow {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (r x p q v l : Fin N → ℝ) : Prop where
  /-- Eliminated squared bus voltage equation across non-reference buses. -/
  v_eq :
    v = (fun _ ↦ v₀) + (2 : ℝ) • (T.resistanceMatrix r *ᵥ p) +
      (2 : ℝ) • (T.reactanceMatrix x *ᵥ q) + T.lossVoltageMatrix r x *ᵥ l
  /-- Eliminated squared branch current equation across distribution lines. -/
  l_eq :
    ∀ n : Fin N,
      l n = (v n)⁻¹ *
        ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
              (fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) -
            (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
              (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
              (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ))) : Fin N → ℂ) n‖ ^ 2

private theorem neg_one_mulVec_eq {N : ℕ} (x : Fin N → ℝ) :
    ((-1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ x) = -x := by
  ext i; simp [mulVec, dotProduct, Matrix.one_apply]

/-- Eliminated active branch power flow identity `P = -D *ᵥ (p - r * l)` for any solution of
`IsRadialDistFlow`. -/
theorem IsRadialDistFlow.P_eq {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x p q P Q v l : Fin N → ℝ} (h : IsRadialDistFlow T v₀ r x p q P Q v l) :
    P = -T.descendantMatrix *ᵥ (p - fun n ↦ r n * l n) := by
  have hp : T.incidenceSubmatrixᵀ *ᵥ P = p - fun n ↦ r n * l n :=
    eq_sub_of_add_eq h.p_balance.symm
  have hmul := congrArg (T.descendantMatrix *ᵥ ·) hp
  rw [mulVec_mulVec, T.descendantMatrix_mul_incidenceSubmatrix_transpose,
    neg_one_mulVec_eq] at hmul
  rw [Matrix.neg_mulVec, ← hmul, neg_neg]

/-- Eliminated reactive branch power flow identity `Q = -D *ᵥ (q - x * l)` for any solution of
`IsRadialDistFlow`. -/
theorem IsRadialDistFlow.Q_eq {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x p q P Q v l : Fin N → ℝ} (h : IsRadialDistFlow T v₀ r x p q P Q v l) :
    Q = -T.descendantMatrix *ᵥ (q - fun n ↦ x n * l n) := by
  have hq : T.incidenceSubmatrixᵀ *ᵥ Q = q - fun n ↦ x n * l n :=
    eq_sub_of_add_eq h.q_balance.symm
  have hmul := congrArg (T.descendantMatrix *ᵥ ·) hq
  rw [mulVec_mulVec, T.descendantMatrix_mul_incidenceSubmatrix_transpose,
    neg_one_mulVec_eq] at hmul
  rw [Matrix.neg_mulVec, ← hmul, neg_neg]

private theorem normSq_eliminated_complex_term {N : ℕ} (T : RadialTreeTopology N)
    (r x p q l : Fin N → ℝ) (n : Fin N) :
    ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
            (fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) -
          (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
            (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
            (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ))) : Fin N → ℂ) n‖ ^ 2 =
      ((-T.descendantMatrix *ᵥ (p - fun m ↦ r m * l m)) n - r n * l n) ^ 2 +
        ((-T.descendantMatrix *ᵥ (q - fun m ↦ x m * l m)) n - x n * l n) ^ 2 := by
  set w : ℂ :=
    ((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
          (fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) -
        (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
          (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
          (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ))) : Fin N → ℂ) n
  rw [← Complex.normSq_eq_norm_sq w, Complex.normSq_apply]
  have hcomp : ∀ (u d : Fin N → ℝ),
      ∑ m : Fin N, (T.descendantMatrix n m * u m -
        (T.descendantMatrix n m - (if n = m then (1 : ℝ) else 0)) * (d m * l m)) =
      (T.descendantMatrix *ᵥ (u - fun m ↦ d m * l m)) n + d n * l n := by
    intro u d
    simp only [mulVec, dotProduct, Pi.sub_apply]
    have hpt : ∀ m : Fin N,
        (T.descendantMatrix n m * u m -
          (T.descendantMatrix n m - (if n = m then (1 : ℝ) else 0)) * (d m * l m)) =
        T.descendantMatrix n m * (u m - d m * l m) +
          (if n = m then d m * l m else 0) := fun m ↦ by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hre : w.re = (T.descendantMatrix *ᵥ (p - fun m ↦ r m * l m)) n + r n * l n := by
    simpa [w, mulVec, dotProduct, Matrix.one_apply, apply_ite Complex.re,
      apply_ite Complex.im] using hcomp p r
  have him : w.im = (T.descendantMatrix *ᵥ (q - fun m ↦ x m * l m)) n + x n * l n := by
    simpa [w, mulVec, dotProduct, Matrix.one_apply, apply_ite Complex.re,
      apply_ite Complex.im] using hcomp q x
  rw [hre, him]
  simp only [Matrix.neg_mulVec, Pi.neg_apply]
  ring

private theorem ohm_drop_elim_identity {N : ℕ} (T : RadialTreeTopology N)
    (r x p q l : Fin N → ℝ) :
    let P := -T.descendantMatrix *ᵥ (p - fun n ↦ r n * l n)
    let Q := -T.descendantMatrix *ᵥ (q - fun n ↦ x n * l n)
    T.descendantMatrixᵀ *ᵥ
      (fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m) =
      -(2 : ℝ) • (T.resistanceMatrix r *ᵥ p) - (2 : ℝ) • (T.reactanceMatrix x *ᵥ q) -
        T.lossVoltageMatrix r x *ᵥ l := by
  intro P Q
  ext n
  have hPQ : ∀ (d u : Fin N → ℝ) (m : Fin N),
      (-T.descendantMatrix *ᵥ (u - fun k ↦ d k * l k)) m =
      -(∑ j, T.descendantMatrix m j * u j) + ∑ k, T.descendantMatrix m k * (d k * l k) := by
    intro d u m
    rw [Matrix.neg_mulVec, Pi.neg_apply]
    simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hRp : (T.resistanceMatrix r *ᵥ p) n =
      ∑ m : Fin N, T.descendantMatrix m n *
        (r m * ∑ j : Fin N, T.descendantMatrix m j * p j) := by
    simp only [mulVec, dotProduct, RadialTreeTopology.resistanceMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_assoc]
  have hXq : (T.reactanceMatrix x *ᵥ q) n =
      ∑ m : Fin N, T.descendantMatrix m n *
        (x m * ∑ j : Fin N, T.descendantMatrix m j * q j) := by
    simp only [mulVec, dotProduct, RadialTreeTopology.reactanceMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_assoc]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hRp, hXq,
    T.lossVoltageMatrix_mulVec_apply]
  simp only [mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [show P = -T.descendantMatrix *ᵥ (p - fun k ↦ r k * l k) from rfl,
    show Q = -T.descendantMatrix *ᵥ (q - fun k ↦ x k * l k) from rfl, hPQ]
  simp_rw [show ∀ m : Fin N,
      T.descendantMatrix m n *
        (2 * (r m * (-(∑ j, T.descendantMatrix m j * p j) +
                ∑ k, T.descendantMatrix m k * (r k * l k)) +
              x m * (-(∑ j, T.descendantMatrix m j * q j) +
                ∑ k, T.descendantMatrix m k * (x k * l k))) -
          ((r m) ^ 2 + (x m) ^ 2) * l m) =
      -2 * (T.descendantMatrix m n * (r m * ∑ j, T.descendantMatrix m j * p j)) +
      -2 * (T.descendantMatrix m n * (x m * ∑ j, T.descendantMatrix m j * q j)) -
      (T.descendantMatrix m n *
          ((r m) ^ 2 * l m - 2 * r m * ∑ k, T.descendantMatrix m k * (r k * l k)) +
       T.descendantMatrix m n *
          ((x m) ^ 2 * l m - 2 * x m * ∑ k, T.descendantMatrix m k * (x k * l k)))
    from fun m ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Forward elimination theorem: every solution of the full nonlinear DistFlow system
`IsRadialDistFlow` with nonzero bus squared voltages satisfies `IsEliminatedDistFlow`. -/
theorem isRadialDistFlow_elim {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x p q P Q v l : Fin N → ℝ}
    (hv₀ : v₀ ≠ 0) (hv : ∀ n : Fin N, v n ≠ 0)
    (h : IsRadialDistFlow T v₀ r x p q P Q v l) :
    IsEliminatedDistFlow T v₀ r x p q v l := by
  have hP := h.P_eq
  have hQ := h.Q_eq
  refine ⟨?_, ?_⟩
  · have hmul := congrArg (T.descendantMatrixᵀ *ᵥ ·) h.ohm_drop
    rw [mulVec_add, mulVec_mulVec, T.descendantMatrix_transpose_mul_incidenceSubmatrix,
      neg_one_mulVec_eq, mulVec_smul, T.descendantMatrix_transpose_mulVec_reference] at hmul
    have heq := ohm_drop_elim_identity T r x p q l
    rw [← hP, ← hQ] at heq
    rw [heq] at hmul
    ext n
    have hn := congrFun hmul n
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hn ⊢
    linarith
  · intro m
    have hohm := congrFun h.ohm_drop m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hohm
    have hp_eq : T.busVoltage v₀ v (T.parent m) =
        v m + 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m := by
      linarith [T.busVoltage_parent_eq v₀ v m]
    have hp_pos : T.busVoltage v₀ v (T.parent m) ≠ 0 := by
      rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨p, hps⟩
      · simpa [hp0] using hv₀
      · simpa [hps] using hv p
    have hpq : (P m) ^ 2 + (Q m) ^ 2 = T.busVoltage v₀ v (T.parent m) * l m := by
      rw [mul_comm]
      exact ((eq_div_iff hp_pos).mp (h.branch_current m)).symm
    have hvm_lm : v m * l m = (P m - r m * l m) ^ 2 + (Q m - x m * l m) ^ 2 := by
      rw [hp_eq] at hpq; linarith
    have hlm_eq : l m = (v m)⁻¹ * ((P m - r m * l m) ^ 2 + (Q m - x m * l m) ^ 2) := by
      rw [← hvm_lm, ← mul_assoc, inv_mul_cancel₀ (hv m), one_mul]
    rw [hlm_eq, normSq_eliminated_complex_term, hP, hQ]

/-- Exact equivalence between the eliminated DistFlow system `IsEliminatedDistFlow` and the full
nonlinear DistFlow system `IsRadialDistFlow` whenever bus squared voltages are nonzero. -/
theorem isRadialDistFlow_iff_isEliminatedDistFlow {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} {r x p q v l : Fin N → ℝ} (hv₀ : v₀ ≠ 0) (hv : ∀ n : Fin N, v n ≠ 0) :
    IsEliminatedDistFlow T v₀ r x p q v l ↔
      ∃ P Q : Fin N → ℝ, IsRadialDistFlow T v₀ r x p q P Q v l := by
  constructor
  · intro helim
    let P : Fin N → ℝ := -T.descendantMatrix *ᵥ (p - fun n ↦ r n * l n)
    let Q : Fin N → ℝ := -T.descendantMatrix *ᵥ (q - fun n ↦ x n * l n)
    have h_ohm : T.incidenceSubmatrix *ᵥ v + v₀ • T.referenceIncidenceCol =
        fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m := by
      have heq := ohm_drop_elim_identity T r x p q l
      change T.descendantMatrixᵀ *ᵥ
          (fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m) = _ at heq
      have hlhs : -(T.descendantMatrixᵀ *ᵥ
          (T.incidenceSubmatrix *ᵥ v + v₀ • T.referenceIncidenceCol)) =
          v - (fun _ ↦ v₀) := by
        rw [mulVec_add, mulVec_mulVec,
          T.descendantMatrix_transpose_mul_incidenceSubmatrix, neg_one_mulVec_eq, mulVec_smul,
          T.descendantMatrix_transpose_mulVec_reference]
        ext n; simp; ring
      have hv_sub : -(v - fun _ ↦ v₀) =
          T.descendantMatrixᵀ *ᵥ
            (fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m) := by
        rw [heq]
        ext n
        have hn := congrFun helim.v_eq n
        simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn ⊢
        linarith
      have hdt : T.descendantMatrixᵀ *ᵥ
          (T.incidenceSubmatrix *ᵥ v + v₀ • T.referenceIncidenceCol) =
          T.descendantMatrixᵀ *ᵥ
            (fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m) := by
        have h1 : -(T.descendantMatrixᵀ *ᵥ
            (T.incidenceSubmatrix *ᵥ v + v₀ • T.referenceIncidenceCol)) =
            -(T.descendantMatrixᵀ *ᵥ
              (fun m ↦ 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m)) := by
          rw [hlhs, ← hv_sub, neg_neg]
        exact neg_inj.mp h1
      have hfin := congrArg (T.incidenceSubmatrix *ᵥ ·) hdt
      simp only [mulVec_mulVec, T.incidenceSubmatrix_mul_descendantMatrix_transpose,
        neg_one_mulVec_eq] at hfin
      exact neg_inj.mp hfin
    refine ⟨P, Q, ?_, ?_, h_ohm, ?_⟩
    · have hmul : T.incidenceSubmatrixᵀ *ᵥ P = p - fun n ↦ r n * l n := by
        dsimp [P]
        rw [neg_mulVec, mulVec_neg, mulVec_mulVec,
          T.incidenceSubmatrix_transpose_mul_descendantMatrix, neg_one_mulVec_eq, neg_neg]
      ext n
      have hn := congrFun hmul n
      simp only [Pi.add_apply, Pi.sub_apply] at hn ⊢
      linarith
    · have hmul : T.incidenceSubmatrixᵀ *ᵥ Q = q - fun n ↦ x n * l n := by
        dsimp [Q]
        rw [neg_mulVec, mulVec_neg, mulVec_mulVec,
          T.incidenceSubmatrix_transpose_mul_descendantMatrix, neg_one_mulVec_eq, neg_neg]
      ext n
      have hn := congrFun hmul n
      simp only [Pi.add_apply, Pi.sub_apply] at hn ⊢
      linarith
    · intro m
      have hlm := helim.l_eq m
      rw [normSq_eliminated_complex_term] at hlm
      change l m = (v m)⁻¹ * ((P m - r m * l m) ^ 2 + (Q m - x m * l m) ^ 2) at hlm
      have hvm_lm : v m * l m = (P m - r m * l m) ^ 2 + (Q m - x m * l m) ^ 2 := by
        calc v m * l m
            = v m * ((v m)⁻¹ * ((P m - r m * l m) ^ 2 + (Q m - x m * l m) ^ 2)) :=
              congrArg (v m * ·) hlm
          _ = (P m - r m * l m) ^ 2 + (Q m - x m * l m) ^ 2 := by
              rw [← mul_assoc, mul_inv_cancel₀ (hv m), one_mul]
      have hohm_m := congrFun h_ohm m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hohm_m
      have hp_val : T.busVoltage v₀ v (T.parent m) =
          v m + 2 * (r m * P m + x m * Q m) - ((r m) ^ 2 + (x m) ^ 2) * l m := by
        linarith [T.busVoltage_parent_eq v₀ v m]
      have hp_pos : T.busVoltage v₀ v (T.parent m) ≠ 0 := by
        rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨p, hps⟩
        · simpa [hp0] using hv₀
        · simpa [hps] using hv p
      exact eq_div_of_mul_eq hp_pos (by rw [hp_val]; linarith [hvm_lm])
  · rintro ⟨P, Q, h⟩
    exact isRadialDistFlow_elim hv₀ hv h

end EliminatedDistFlow

/-! ### 2. Complex Phasor Realization and Kirchhoff's Current Law -/

section Phasors

private noncomputable def buildBusPhasorsAux {N : ℕ} (parent : Fin N → Fin (N + 1))
    (v₀ : ℝ) (r x P Q : Fin N → ℝ) : ℕ → Fin (N + 1) → ℂ
  | 0, _ => (Real.sqrt v₀ : ℂ)
  | k + 1, u =>
      Fin.cases (Real.sqrt v₀ : ℂ) (fun m : Fin N ↦
        if (m : ℕ) ≤ k then
          let vp := buildBusPhasorsAux parent v₀ r x P Q k (parent m)
          vp - ((r m : ℂ) + Complex.I * (x m : ℂ)) *
            starRingEnd ℂ (((P m : ℂ) + Complex.I * (Q m : ℂ)) / vp)
        else (Real.sqrt v₀ : ℂ)) u

private theorem buildBusPhasorsAux_succ {N : ℕ} (parent : Fin N → Fin (N + 1))
    (v₀ : ℝ) (r x P Q : Fin N → ℝ) (k : ℕ) (m : Fin N) (hm : (m : ℕ) ≤ k) :
    buildBusPhasorsAux parent v₀ r x P Q (k + 1) m.succ =
      let vp := buildBusPhasorsAux parent v₀ r x P Q k (parent m)
      vp - ((r m : ℂ) + Complex.I * (x m : ℂ)) *
        starRingEnd ℂ (((P m : ℂ) + Complex.I * (Q m : ℂ)) / vp) := by
  conv_lhs => unfold buildBusPhasorsAux
  simp only [Fin.cases_succ, hm, ite_true]

private theorem buildBusPhasorsAux_stable {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (r x P Q : Fin N → ℝ) :
    ∀ {k₁ k₂ : ℕ} {u : Fin (N + 1)},
      (u : ℕ) ≤ k₁ → k₁ ≤ k₂ →
        buildBusPhasorsAux T.parent v₀ r x P Q k₁ u =
          buildBusPhasorsAux T.parent v₀ r x P Q k₂ u
  | k₁, k₂, u, huk, hk => by
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨m, rfl⟩
      · cases k₁ <;> cases k₂ <;> rfl
      · have huk₁ : (m : ℕ) + 1 ≤ k₁ := by simpa [Fin.val_succ] using huk
        rcases k₁ with _ | k₁'
        · omega
        · rcases k₂ with _ | k₂'
          · omega
          · have hm₁ : (m : ℕ) ≤ k₁' := by omega
            have hm₂ : (m : ℕ) ≤ k₂' := by omega
            have hp₁ : (T.parent m : ℕ) ≤ k₁' := le_trans (T.parent_le m) hm₁
            have hk' : k₁' ≤ k₂' := by omega
            have hdec : (T.parent m : ℕ) < (m.succ : ℕ) := by
              have := T.parent_le m
              simp only [Fin.val_succ]
              omega
            rw [buildBusPhasorsAux_succ _ _ _ _ _ _ k₁' m hm₁,
              buildBusPhasorsAux_succ _ _ _ _ _ _ k₂' m hm₂,
              buildBusPhasorsAux_stable T v₀ r x P Q hp₁ hk']
termination_by _ _ u => (u : ℕ)

private theorem normSq_real_add_I_mul_real (a b : ℝ) :
    Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq_apply]
  ring

private theorem buildBusPhasorsAux_normSq {N : ℕ} (T : RadialTreeTopology N)
    (v₀ : ℝ) (hv₀ : 0 < v₀) (r x p q P Q v l : Fin N → ℝ)
    (hv : ∀ n : Fin N, 0 < v n)
    (h : IsRadialDistFlow T v₀ r x p q P Q v l) :
    ∀ (k : ℕ) (u : Fin (N + 1)), (u : ℕ) ≤ k →
      Complex.normSq (buildBusPhasorsAux T.parent v₀ r x P Q k u) = T.busVoltage v₀ v u
  | k, u, huk => by
      induction k using Nat.strong_induction_on generalizing u with
      | ind k ih =>
          rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨m, rfl⟩
          · cases k <;> simp [buildBusPhasorsAux, Complex.normSq_ofReal, hv₀.le]
          · cases hk : k with
            | zero =>
                subst hk
                simp [Fin.val_succ] at huk
            | succ k' =>
                subst hk
                have hm_le : (m : ℕ) ≤ k' := by
                  have huk' : (m : ℕ) + 1 ≤ k' + 1 := by simpa [Fin.val_succ] using huk
                  omega
                have hp_le : (T.parent m : ℕ) ≤ k' := le_trans (T.parent_le m) hm_le
                have ihp :
                    Complex.normSq (buildBusPhasorsAux T.parent v₀ r x P Q k' (T.parent m)) =
                      T.busVoltage v₀ v (T.parent m) :=
                  ih k' (Nat.lt_succ_self k') (T.parent m) hp_le
                simp only [buildBusPhasorsAux, Fin.cases_succ, hm_le, ite_true]
                set vp := buildBusPhasorsAux T.parent v₀ r x P Q k' (T.parent m)
                set z : ℂ := (r m : ℂ) + Complex.I * (x m : ℂ)
                set S : ℂ := (P m : ℂ) + Complex.I * (Q m : ℂ)
                set Ibr : ℂ := starRingEnd ℂ (S / vp)
                have hvp_pos : 0 < Complex.normSq vp := by
                  rw [ihp]
                  rcases Fin.eq_zero_or_eq_succ (T.parent m) with hp0 | ⟨p, hps⟩
                  · simpa [hp0] using hv₀
                  · simpa [hps] using hv p
                have hvp_Ibr : vp * starRingEnd ℂ Ibr = S := by
                  simp only [Ibr, starRingEnd_self_apply]
                  exact mul_div_cancel₀ S (Complex.normSq_pos.mp hvp_pos)
                have hIbr_norm : Complex.normSq Ibr = l m := by
                  simp only [Ibr, S, Complex.normSq_conj, Complex.normSq_div,
                    normSq_real_add_I_mul_real, ihp, h.branch_current m]
                have hsub : Complex.normSq (vp - z * Ibr) =
                    Complex.normSq vp - 2 * (z * starRingEnd ℂ (vp * starRingEnd ℂ Ibr)).re +
                      Complex.normSq z * Complex.normSq Ibr := by
                  have hre : (vp * starRingEnd ℂ (z * Ibr)).re =
                      (z * starRingEnd ℂ (vp * starRingEnd ℂ Ibr)).re := by
                    simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
                      Complex.conj_im]
                    ring
                  rw [Complex.normSq_sub, hre, Complex.normSq_mul]
                  ring
                have hre_zS : (z * starRingEnd ℂ S).re = r m * P m + x m * Q m := by
                  simp only [z, S, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
                    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im,
                    Complex.mul_im]
                  ring
                rw [hsub, hvp_Ibr, hIbr_norm, ihp, hre_zS, normSq_real_add_I_mul_real]
                have hohm := congrFun h.ohm_drop m
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hohm
                have hpv := T.busVoltage_parent_eq v₀ v m
                simp only [T.busVoltage_succ] at hpv ⊢
                linarith

/-- Complex phasor realization of any positive-voltage radial DistFlow solution: constructs
complex bus voltage phasors `V`, complex branch current phasors `Ibr`, and complex net bus current
injections `iInj` realizing bus squared voltages, branch squared currents, Kirchhoff's Current Law
over subtrees, and nodal complex power injections. -/
theorem exists_complexPhasors_of_isRadialDistFlow {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x p q P Q v l : Fin N → ℝ}
    (hv₀ : 0 < v₀) (hv : ∀ n : Fin N, 0 < v n)
    (h : IsRadialDistFlow T v₀ r x p q P Q v l) :
    ∃ (V : Fin (N + 1) → ℂ) (Ibr : Fin N → ℂ) (iInj : Fin N → ℂ),
      (∀ j : Fin (N + 1), ‖V j‖ ^ 2 = T.busVoltage v₀ v j) ∧
      (∀ n : Fin N, ‖Ibr n‖ ^ 2 = l n) ∧
      (∀ n : Fin N, Ibr n = ∑ m ∈ T.descendantSet n, iInj m) ∧
      (∀ m : Fin N, V m.succ * starRingEnd ℂ (iInj m) = (p m : ℂ) + Complex.I * (q m : ℂ)) := by
  let V : Fin (N + 1) → ℂ := buildBusPhasorsAux T.parent v₀ r x P Q N
  let J : Fin N → ℂ := fun m ↦
    starRingEnd ℂ (((P m : ℂ) + Complex.I * (Q m : ℂ)) / V (T.parent m))
  let Ibr : Fin N → ℂ := fun m ↦ -J m
  let iInj : Fin N → ℂ := fun m ↦ (∑ c ∈ T.childrenSet m, J c) - J m
  have hV_norm : ∀ j : Fin (N + 1), ‖V j‖ ^ 2 = T.busVoltage v₀ v j := by
    intro j
    rw [← Complex.normSq_eq_norm_sq]
    exact buildBusPhasorsAux_normSq T v₀ hv₀ r x p q P Q v l hv h N j (Nat.le_of_lt_succ j.isLt)
  have hV_ne : ∀ j : Fin (N + 1), V j ≠ 0 := by
    intro j hj
    have hns := hV_norm j
    rw [hj, norm_zero, zero_pow two_ne_zero] at hns
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · simp only [T.busVoltage_zero] at hns; linarith
    · simp only [T.busVoltage_succ] at hns; linarith [hv m]
  have hV_rec : ∀ m : Fin N,
      V m.succ = V (T.parent m) - ((r m : ℂ) + Complex.I * (x m : ℂ)) * J m := by
    intro m
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 :=
      ⟨N - 1, (Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) m.isLt)).symm⟩
    subst hN'
    have hm_le : (m : ℕ) ≤ N' := Nat.lt_succ_iff.mp m.isLt
    have hV_p : V (T.parent m) = buildBusPhasorsAux T.parent v₀ r x P Q N' (T.parent m) :=
      (buildBusPhasorsAux_stable T v₀ r x P Q (le_trans (T.parent_le m) hm_le)
        (Nat.le_succ N')).symm
    change buildBusPhasorsAux T.parent v₀ r x P Q (N' + 1) m.succ =
      V (T.parent m) - ((r m : ℂ) + Complex.I * (x m : ℂ)) * J m
    simp only [buildBusPhasorsAux, Fin.cases_succ, hm_le, ite_true, J, ← hV_p]
  have hJ_norm : ∀ n : Fin N, ‖J n‖ ^ 2 = l n := by
    intro n
    rw [← Complex.normSq_eq_norm_sq]
    simp only [J, Complex.normSq_conj, Complex.normSq_div, normSq_real_add_I_mul_real]
    rw [Complex.normSq_eq_norm_sq, hV_norm (T.parent n), h.branch_current n]
  have hI_norm : ∀ n : Fin N, ‖Ibr n‖ ^ 2 = l n := fun n ↦ by
    simp only [Ibr, norm_neg, hJ_norm n]
  have hI_sum : ∀ n : Fin N, Ibr n = ∑ m ∈ T.descendantSet n, iInj m := by
    intro n
    symm
    suffices ∀ (k : ℕ) (n : Fin N), N - (n : ℕ) = k →
        (∑ m ∈ T.descendantSet n, iInj m) = Ibr n from this (N - (n : ℕ)) n rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro n hnv
        rw [T.sum_descendantSet_eq_add_children n iInj]
        have hch : ∀ c ∈ T.childrenSet n, (∑ m ∈ T.descendantSet c, iInj m) = Ibr c := by
          intro c hc
          have hcp : T.parent c = n.succ := (T.mem_childrenSet_iff).mp hc
          have hcn : N - (c : ℕ) < k := by
            have := T.parent_le c
            have : (T.parent c : ℕ) = (n : ℕ) + 1 := Fin.val_eq_of_eq hcp
            have := c.isLt
            omega
          exact ih (N - (c : ℕ)) hcn c rfl
        rw [Finset.sum_congr rfl hch]
        simp only [iInj, Ibr, Finset.sum_neg_distrib]
        ring
  have hVi : ∀ m : Fin N,
      V m.succ * starRingEnd ℂ (iInj m) = (p m : ℂ) + Complex.I * (q m : ℂ) := by
    intro m
    have hself : V (T.parent m) * starRingEnd ℂ (J m) = (P m : ℂ) + Complex.I * (Q m : ℂ) := by
      simp only [J, starRingEnd_self_apply]
      exact mul_div_cancel₀ _ (hV_ne (T.parent m))
    have hvm_J : V m.succ * starRingEnd ℂ (J m) =
        ((P m - r m * l m : ℝ) : ℂ) + Complex.I * ((Q m - x m * l m : ℝ) : ℂ) := by
      rw [hV_rec m, sub_mul, hself]
      have hmul : J m * starRingEnd ℂ (J m) = (l m : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hJ_norm m]
      calc
        (P m : ℂ) + Complex.I * (Q m : ℂ) -
            ((r m : ℂ) + Complex.I * (x m : ℂ)) * J m * starRingEnd ℂ (J m)
            = (P m : ℂ) + Complex.I * (Q m : ℂ) -
                ((r m : ℂ) + Complex.I * (x m : ℂ)) * (J m * starRingEnd ℂ (J m)) := by ring
        _ = (P m : ℂ) + Complex.I * (Q m : ℂ) -
              ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ) := by rw [hmul]
        _ = ((P m - r m * l m : ℝ) : ℂ) + Complex.I * ((Q m - x m * l m : ℝ) : ℂ) := by
            push_cast; ring
    have hch_m : ∀ c ∈ T.childrenSet m,
        V m.succ * starRingEnd ℂ (J c) = (P c : ℂ) + Complex.I * (Q c : ℂ) := by
      intro c hc
      have hcp : T.parent c = m.succ := (T.mem_childrenSet_iff).mp hc
      simp only [J, hcp, starRingEnd_self_apply]
      exact mul_div_cancel₀ _ (hV_ne m.succ)
    have hsum_ch : ∀ F : Fin N → ℝ,
        ∑ c : Fin N, ((if T.parent c = m.succ then (1 : ℝ) else 0) -
          (if c = m then 1 else 0)) * F c =
        (∑ c ∈ T.childrenSet m, F c) - F m := by
      intro F
      have hpt : ∀ c : Fin N,
          ((if T.parent c = m.succ then (1 : ℝ) else 0) - (if c = m then 1 else 0)) * F c =
          (if T.parent c = m.succ then F c else 0) - (if c = m then F c else 0) := fun c ↦ by
        split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [T.childrenSet_def, Finset.sum_filter]
    have hp_m := congrFun h.p_balance m
    have hq_m := congrFun h.q_balance m
    simp only [mulVec, dotProduct, Matrix.transpose_apply,
      RadialTreeTopology.incidenceSubmatrix_apply, Pi.add_apply] at hp_m hq_m
    have hp_real : p m = (∑ c ∈ T.childrenSet m, P c) - (P m - r m * l m) := by
      rw [hsum_ch P] at hp_m; linarith
    have hq_real : q m = (∑ c ∈ T.childrenSet m, Q c) - (Q m - x m * l m) := by
      rw [hsum_ch Q] at hq_m; linarith
    simp only [iInj, map_sub, map_sum, mul_sub, Finset.mul_sum, hvm_J]
    rw [Finset.sum_congr rfl hch_m, hp_real, hq_real]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast; ring
  exact ⟨V, Ibr, iInj, hV_norm, hI_norm, hI_sum, hVi⟩

/-- Kirchhoff's Current Law branch current magnitude bound: for every positive-voltage radial
DistFlow solution and every branch `n : Fin N`,
`√(l n) ≤ ∑ m ∈ T.descendantSet n, ‖(p m : ℂ) + Complex.I * (q m : ℂ)‖ / √(v m)`. -/
theorem isRadialDistFlow_sqrt_current_le_sum_descendants {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x p q P Q v l : Fin N → ℝ}
    (hv₀ : 0 < v₀) (hv : ∀ n : Fin N, 0 < v n)
    (h : IsRadialDistFlow T v₀ r x p q P Q v l) (n : Fin N) :
    Real.sqrt (l n) ≤
      ∑ m ∈ T.descendantSet n, ‖(p m : ℂ) + Complex.I * (q m : ℂ)‖ / Real.sqrt (v m) := by
  obtain ⟨V, Ibr, iInj, hV_norm, hI_norm, hI_sum, hVi⟩ :=
    exists_complexPhasors_of_isRadialDistFlow hv₀ hv h
  have hsqrt_ln : Real.sqrt (l n) = ‖Ibr n‖ := by
    rw [← hI_norm n, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt_ln, hI_sum n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hV_eq : ‖V m.succ‖ = Real.sqrt (v m) := by
    have hsq := hV_norm m.succ
    simp only [T.busVoltage_succ] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_Vi : ‖V m.succ * starRingEnd ℂ (iInj m)‖ =
      ‖(p m : ℂ) + Complex.I * (q m : ℂ)‖ := by rw [hVi m]
  rw [norm_mul, Complex.norm_conj, hV_eq, mul_comm] at hnorm_Vi
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (hv m)), hnorm_Vi]

end Phasors

end Optimization
