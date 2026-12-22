/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Billiard.LocallyMaxOrbit

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Discrete Picone Identity, E. Hopf Slope Function, and Conjugate-Point Maximality

This module develops positive discrete Jacobi fields and the discrete Picone identity, local
maximality of invariant non-vertical line fields, backward Green Riccati slopes and the measurable
E. Hopf slope function $\omega$ on `Dynamics.locallyMaxSet`, and the connected no-conjugate-points
maximality theorem for `Dynamics.billiardMap` on `Dynamics.billiardPhaseSpace`. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `Dynamics.greenSlope`: $k$-step backward Green Riccati slope $\omega_k(z)$.
- `Dynamics.hopfOmega`: the E. Hopf slope function $\omega(z) = \sup_k \omega_k(z)$ on
  `Dynamics.locallyMaxSet`, extended by `0` outside.
- `Dynamics.HasNoConjugatePoints`: predicate asserting that $D(T_h^n)(z)(1, 0)$ stays non-vertical
  for every $z \in B$ and $n \ge 1$.

## Main results

- `Dynamics.jacobiQuadForm_neg_of_pos_jacobiField`: discrete Picone identity and strict negative
  definiteness of `Dynamics.jacobiQuadForm` in the presence of a positive discrete Jacobi field.
- `Dynamics.isLocallyMaxOrbit_of_invariant_nonvertical_lineField`: local maximality from an
  invariant non-vertical oriented line field.
- `Dynamics.greenSlope_add_S11_neg`, `Dynamics.greenSlope_strictMono`,
  `Dynamics.continuousOn_greenSlope_locallyMaxSet`: denominator negativity, strict monotonicity, and
  continuity of `Dynamics.greenSlope` on `Dynamics.locallyMaxSet`.
- `Dynamics.tendsto_greenSlope_hopfOmega`, `Dynamics.measurable_hopfOmega`,
  `Dynamics.hopfOmega_gt_S22`, `Dynamics.hopfOmega_lt_neg_S11`, `Dynamics.abs_hopfOmega_le_max`,
  `Dynamics.hopfOmega_riccati`, `Dynamics.hopfOmega_sub_ge`: convergence, Borel measurability,
  pointwise bounds, Riccati identity, and E. Hopf's discrete divergence inequality
  $S_{11} + S_{22} + 2 S_{12} \le \omega(T_h z) - \omega(z)$.
- `Dynamics.isLocallyMaxOrbit_of_connected_no_conjugate`: absence of conjugate points on a
  connected invariant region meeting `Dynamics.locallyMaxSet` implies every orbit in the region is
  locally maximizing.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff--Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. (2) **196** (2022), no. 1, 389–413, `doi:10.4007/annals.2022.196.1.2`.
* E. Hopf, *Closed surfaces without conjugate points*, Proc. Nat. Acad. Sci. U.S.A. **34** (1948),
  47–51, `doi:10.1073/pnas.34.2.47`.
* S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library, Vol. 30, American
  Mathematical Society, Providence, RI, 2005, `doi:10.1090/stml/030`, `ISBN 978-0-8218-3919-5`.
* Misha Bialy, *Effective rigidity away from the boundary for centrally-symmetric billiards*,
  arXiv:2209.12743 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff

/-! ### Part 4: Positive Jacobi fields and invariant non-vertical line fields -/

section PositiveJacobiAndLineField

private lemma billiardOrbit_mem_of_inv {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {B : Set (ℝ × ℝ)} (hB_sub : B ⊆ billiardPhaseSpace h)
    (hB_inv : ∀ z ∈ B, billiardMap h z ∈ B ∧ billiardMapInv h z ∈ B)
    {z : ℝ × ℝ} (hzB : z ∈ B) (n : ℤ) :
    billiardOrbit h z n ∈ B := by
  have hzP : z ∈ billiardPhaseSpace h := hB_sub hzB
  induction n using Int.induction_on with
  | zero => simpa using hzB
  | succ k ih => rw [billiardOrbit_add_one hh hper hρ hzP]; exact (hB_inv _ ih).1
  | pred k ih => rw [billiardOrbit_sub_one hh hper hρ hzP]; exact (hB_inv _ ih).2

private lemma jacobiQuadForm_picone {h : ℝ → ℝ} {z : ℝ × ℝ} {u : ℤ → ℝ}
    (hu_jac : IsJacobiField h z u) (hu_pos : ∀ n : ℤ, 0 < u n) (M : ℤ) {K : ℕ}
    (v : Fin K → ℝ) :
    jacobiQuadForm h z M K v =
      -∑ j : Fin (K + 1),
        jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
          (extendEndpoints 0 0 (fun i : Fin K ↦ v i / u (M + 1 + (i : ℕ))) j.succ -
            extendEndpoints 0 0
              (fun i : Fin K ↦ v i / u (M + 1 + (i : ℕ))) (Fin.castSucc j)) ^ 2 := by
  set c := extendEndpoints 0 0 (fun i : Fin K ↦ v i / u (M + 1 + (i : ℕ)))
  rcases K with _ | m
  · rw [jacobiQuadForm_zero_len, Fin.sum_univ_one]
    have hcast_zero : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
    have hsucc_zero : (0 : Fin 1).succ = Fin.last 1 := rfl
    have hc0 : c 0 = 0 := extendEndpoints_zero _ _ _
    have hc1 : c (Fin.last 1) = 0 := extendEndpoints_last _ _ _
    rw [hcast_zero, hsucc_zero, hc0, hc1]; ring
  · -- Step 1: Express `v` via normalized ratios `c`
    have hvc : ∀ i : Fin (m + 1), v i = c (Fin.castSucc i).succ * u (M + 1 + (i : ℕ)) := by
      intro i
      simp only [c, extendEndpoints_succ_castSucc]
      exact (div_mul_cancel₀ _ (hu_pos _).ne').symm
    -- Step 2: Substitute the discrete Jacobi equation on diagonal terms
    have hdiag_jac : ∀ i : Fin (m + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2 =
        -(jacobiOff h z (M + (i : ℕ)) * u (M + (i : ℕ)) * u (M + 1 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2 +
          jacobiOff h z (M + 1 + (i : ℕ)) * u (M + 1 + (i : ℕ)) * u (M + 2 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2) := by
      intro i
      have hj := hu_jac (M + 1 + (i : ℕ))
      rw [show M + 1 + (i : ℕ) - 1 = M + (i : ℕ) by ring,
        show M + 1 + (i : ℕ) + 1 = M + 2 + (i : ℕ) by ring] at hj
      have hmul : jacobiDiag h z (M + 1 + (i : ℕ)) * u (M + 1 + (i : ℕ)) =
          -(jacobiOff h z (M + (i : ℕ)) * u (M + (i : ℕ)) +
            jacobiOff h z (M + 1 + (i : ℕ)) * u (M + 2 + (i : ℕ))) := by linarith
      rw [hvc i]
      calc jacobiDiag h z (M + 1 + (i : ℕ)) * (c (Fin.castSucc i).succ * u (M + 1 + (i : ℕ))) ^ 2
          = (jacobiDiag h z (M + 1 + (i : ℕ)) * u (M + 1 + (i : ℕ))) *
              u (M + 1 + (i : ℕ)) * c (Fin.castSucc i).succ ^ 2 := by ring
        _ = -(jacobiOff h z (M + (i : ℕ)) * u (M + (i : ℕ)) * u (M + 1 + (i : ℕ)) *
              c (Fin.castSucc i).succ ^ 2 +
            jacobiOff h z (M + 1 + (i : ℕ)) * u (M + 1 + (i : ℕ)) * u (M + 2 + (i : ℕ)) *
              c (Fin.castSucc i).succ ^ 2) := by rw [hmul]; ring
    -- Step 3: Expand and telescope the Picone sum
    have hrhs_expand : (∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            (c j.succ - c (Fin.castSucc j)) ^ 2) =
        (∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) ^ 2) +
        (∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) * c j.succ ^ 2) -
        2 * ∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) * c j.succ := by
      have hpt : ∀ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            (c j.succ - c (Fin.castSucc j)) ^ 2 =
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) ^ 2 +
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) * c j.succ ^ 2 -
          2 * (jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) * c j.succ) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : (∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) ^ 2) =
        ∑ i : Fin (m + 1),
          jacobiOff h z (M + 1 + (i : ℕ)) * u (M + 1 + (i : ℕ)) * u (M + 2 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2 := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl]
      have hc0 : c 0 = 0 := extendEndpoints_zero _ _ _
      rw [hc0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Fin.castSucc i.succ = (Fin.castSucc i).succ by ext; simp [Fin.val_castSucc],
        show M + ((i.succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by simp [Fin.val_succ]; ring,
        show M + ((i.succ.succ : ℕ) : ℤ) = M + 2 + (i : ℕ) by simp [Fin.val_succ]; ring]
    have hs2 : (∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) * c j.succ ^ 2) =
        ∑ i : Fin (m + 1),
          jacobiOff h z (M + (i : ℕ)) * u (M + (i : ℕ)) * u (M + 1 + (i : ℕ)) *
            c (Fin.castSucc i).succ ^ 2 := by
      rw [Fin.sum_univ_castSucc, show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl]
      have hcl : c (Fin.last (m + 2)) = 0 := extendEndpoints_last _ _ _
      rw [hcl]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show M + ((Fin.castSucc i : ℕ) : ℤ) = M + (i : ℕ) by simp [Fin.val_castSucc],
        show M + (((Fin.castSucc i).succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by
          simp [Fin.val_succ, Fin.val_castSucc]; ring]
    have hs3 : (∑ j : Fin (m + 2),
          jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
            c (Fin.castSucc j) * c j.succ) =
        ∑ i : Fin m,
          jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl]
      have hc0 : c 0 = 0 := extendEndpoints_zero _ _ _
      rw [hc0, mul_zero, zero_mul, zero_add, Fin.sum_univ_castSucc,
        show (Fin.last m).succ.succ = Fin.last (m + 2) by ext; simp]
      have hcl : c (Fin.last (m + 2)) = 0 := extendEndpoints_last _ _ _
      rw [hcl, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hca : Fin.castSucc (Fin.castSucc i).succ = (Fin.castSucc (Fin.castSucc i)).succ := by
        ext; simp [Fin.val_castSucc]
      have hcb : (Fin.castSucc i).succ.succ = (Fin.castSucc i.succ).succ := by
        ext; simp [Fin.val_castSucc]
      have hm1 : M + (((Fin.castSucc i).succ : ℕ) : ℤ) = M + 1 + (i : ℕ) := by
        simp [Fin.val_succ, Fin.val_castSucc]; ring
      have hm2 : M + (((Fin.castSucc i).succ.succ : ℕ) : ℤ) = M + 1 + ((i.succ : ℕ) : ℤ) := by
        simp [Fin.val_succ, Fin.val_castSucc]; ring
      rw [hm1, hm2, hca, hcb]
      have hv_left : v ⟨i.val, by omega⟩ =
          c (Fin.castSucc (Fin.castSucc i)).succ * u (M + 1 + (i : ℕ)) := hvc (Fin.castSucc i)
      have hv_right : v ⟨i.val + 1, by omega⟩ =
          c (Fin.castSucc i.succ).succ * u (M + 1 + ((i.succ : ℕ) : ℤ)) := hvc i.succ
      rw [hv_left, hv_right]; ring
    have hlhs : jacobiQuadForm h z M (m + 1) v =
        (∑ i : Fin (m + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) +
          2 * ∑ i : Fin m,
            jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ :=
      jacobiQuadForm_def h z M (m + 1) v
    have hdiag_sum : (∑ i : Fin (m + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) =
        -((∑ i : Fin (m + 1), jacobiOff h z (M + (i : ℕ)) * u (M + (i : ℕ)) * u (M + 1 + (i : ℕ)) *
              c (Fin.castSucc i).succ ^ 2) +
          (∑ i : Fin (m + 1), jacobiOff h z (M + 1 + (i : ℕ)) * u (M + 1 + (i : ℕ)) *
              u (M + 2 + (i : ℕ)) * c (Fin.castSucc i).succ ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hdiag_jac i
    rw [hlhs, hdiag_sum, hrhs_expand, hs1, hs2, hs3]; ring

/-- Discrete Picone theorem: if the orbit of $z \in \text{billiardPhaseSpace } h$ admits a strictly
positive Jacobi field $u_n > 0$, then every nonzero finite-segment variation has strictly negative
`Dynamics.jacobiQuadForm`. -/
theorem jacobiQuadForm_neg_of_pos_jacobiField {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) {u : ℤ → ℝ}
    (hu_jac : IsJacobiField h z u) (hu_pos : ∀ n : ℤ, 0 < u n)
    (M : ℤ) {K : ℕ} (_hK : 1 ≤ K) {v : Fin K → ℝ} (hv : v ≠ 0) :
    jacobiQuadForm h z M K v < 0 := by
  rw [jacobiQuadForm_picone hu_jac hu_pos M v, Left.neg_neg_iff]
  set c := extendEndpoints 0 0 (fun i : Fin K ↦ v i / u (M + 1 + (i : ℕ)))
  have hnonneg : ∀ j : Fin (K + 1),
      0 ≤ jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
        (c j.succ - c (Fin.castSucc j)) ^ 2 := fun j ↦
    mul_nonneg (mul_nonneg (mul_nonneg (jacobiOff_pos hh hper hρ hz _).le (hu_pos _).le)
      (hu_pos _).le) (sq_nonneg _)
  by_contra hnotpos
  have hall0 : ∀ j : Fin (K + 1),
      jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
        (c j.succ - c (Fin.castSucc j)) ^ 2 = 0 := by
    have hle0 : (∑ j : Fin (K + 1),
        jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) *
          (c j.succ - c (Fin.castSucc j)) ^ 2) ≤ 0 := not_lt.mp hnotpos
    have hsum0 := le_antisymm hle0 (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    exact fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnonneg r).mp hsum0 j
      (Finset.mem_univ j)
  have hstep_eq : ∀ j : Fin (K + 1), c j.succ = c (Fin.castSucc j) := by
    intro j
    have hcoeff : 0 < jacobiOff h z (M + (j : ℕ)) * u (M + (j : ℕ)) * u (M + (j.succ : ℕ)) :=
      mul_pos (mul_pos (jacobiOff_pos hh hper hρ hz _) (hu_pos _)) (hu_pos _)
    have hsq := (mul_eq_zero.mp (hall0 j)).resolve_left hcoeff.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hc_zero : ∀ r : Fin (K + 2), c r = 0 := by
    intro ⟨r, hr⟩
    induction r with
    | zero => exact extendEndpoints_zero _ _ _
    | succ r ih =>
      have hstep_r := hstep_eq ⟨r, by omega⟩
      have hs : (⟨r, by omega⟩ : Fin (K + 1)).succ = ⟨r + 1, hr⟩ := rfl
      have hc : Fin.castSucc (⟨r, by omega⟩ : Fin (K + 1)) = ⟨r, by omega⟩ := rfl
      rw [hs, hc] at hstep_r
      exact hstep_r.trans (ih (by omega))
  apply hv
  ext i
  have hci : v i / u (M + 1 + (i : ℕ)) = 0 := by
    simpa [c] using hc_zero (Fin.castSucc i).succ
  exact (div_eq_zero_iff.mp hci).resolve_right (hu_pos _).ne'

/-- Local maximality criterion from an invariant non-vertical oriented line field: if
$B \subseteq \text{billiardPhaseSpace } h$ is $T_h$-invariant and carries a slope field
$w : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with $DT_h(z)(w(z), 1)$ having positive second
component and slope $w(T_h z)$ for all $z \in B$, then $B \subseteq \text{locallyMaxSet } h$. -/
theorem isLocallyMaxOrbit_of_invariant_nonvertical_lineField {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {B : Set (ℝ × ℝ)} (hB_sub : B ⊆ billiardPhaseSpace h)
    (hB_inv : ∀ z ∈ B, billiardMap h z ∈ B ∧ billiardMapInv h z ∈ B)
    {w : ℝ × ℝ → ℝ}
    (hw_pos : ∀ z ∈ B, 0 < (fderiv ℝ (billiardMap h) z (w z, 1)).2)
    (hw_inv : ∀ z ∈ B, (fderiv ℝ (billiardMap h) z (w z, 1)).1 =
      w (billiardMap h z) * (fderiv ℝ (billiardMap h) z (w z, 1)).2) :
    B ⊆ locallyMaxSet h := by
  intro z hzB
  have hzP : z ∈ billiardPhaseSpace h := hB_sub hzB
  have horb_B : ∀ n : ℤ, billiardOrbit h z n ∈ B :=
    billiardOrbit_mem_of_inv hh hper hρ hB_sub hB_inv hzB
  set lam : ℤ → ℝ := fun n ↦ (fderiv ℝ (billiardMap h) (billiardOrbit h z n)
    (w (billiardOrbit h z n), 1)).2
  have hlam_pos : ∀ n : ℤ, 0 < lam n := fun n ↦ hw_pos _ (horb_B n)
  let uPos : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, lam i
  let uNeg : ℕ → ℝ := fun k ↦ (∏ i ∈ Finset.range k, lam (-((i + 1 : ℕ) : ℤ)))⁻¹
  let u : ℤ → ℝ := fun n ↦ if 0 ≤ n then uPos n.toNat else uNeg (-n).toNat
  have hu_pos : ∀ n : ℤ, 0 < u n := by
    intro n; dsimp only [u]; split_ifs
    · exact Finset.prod_pos fun i _ ↦ hlam_pos i
    · exact inv_pos.mpr (Finset.prod_pos fun i _ ↦ hlam_pos _)
  have hu_step : ∀ n : ℤ, u (n + 1) = lam n * u n := by
    intro n
    rcases Int.lt_trichotomy n (-1) with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 2 : ℕ) : ℤ) := ⟨(-n - 2).toNat, by omega⟩
      dsimp only [u]; split_ifs <;> try omega
      rw [show (-(-((k + 2 : ℕ) : ℤ) + 1)).toNat = k + 1 by omega,
        show (- -((k + 2 : ℕ) : ℤ)).toNat = k + 2 by omega]
      dsimp only [uNeg]
      rw [show k + 2 = (k + 1) + 1 from rfl, Finset.prod_range_succ _ (k + 1), mul_inv,
        show -((k + 1 + 1 : ℕ) : ℤ) = -((k + 2 : ℕ) : ℤ) by omega]
      have hne : lam (-((k + 2 : ℕ) : ℤ)) ≠ 0 := (hlam_pos _).ne'
      calc (∏ i ∈ Finset.range (k + 1), lam (-((i + 1 : ℕ) : ℤ)))⁻¹
          = (lam (-((k + 2 : ℕ) : ℤ)) * (lam (-((k + 2 : ℕ) : ℤ)))⁻¹) *
              (∏ i ∈ Finset.range (k + 1), lam (-((i + 1 : ℕ) : ℤ)))⁻¹ := by
              rw [mul_inv_cancel₀ hne, one_mul]
        _ = _ := by ring
    · dsimp only [u]; split_ifs <;> try omega
      rw [show (-1 + 1 : ℤ).toNat = 0 by omega, show (-(-1 : ℤ)).toNat = 1 by omega]
      simp only [uPos, Finset.prod_range_zero, uNeg, Finset.prod_range_one, Nat.zero_add,
        Nat.cast_one]
      exact (mul_inv_cancel₀ (hlam_pos (-1)).ne').symm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
      dsimp only [u]; split_ifs <;> try omega
      rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast]
      dsimp only [uPos]
      rw [Finset.prod_range_succ, mul_comm]
  let V : ℤ → ℝ × ℝ := fun n ↦ u n • (w (billiardOrbit h z n), 1)
  have hV_step : ∀ n : ℤ, V (n + 1) = fderiv ℝ (billiardMap h) (billiardOrbit h z n) (V n) := by
    intro n
    dsimp only [V]
    rw [ContinuousLinearMap.map_smul, billiardOrbit_add_one hh hper hρ hzP n, hu_step n]
    ext
    · change lam n * u n * w (billiardMap h (billiardOrbit h z n)) =
        u n * (fderiv ℝ (billiardMap h) (billiardOrbit h z n) (w (billiardOrbit h z n), 1)).1
      rw [hw_inv _ (horb_B n)]; dsimp only [lam]; ring
    · change (lam n * u n) * 1 = u n * lam n; ring
  have hV2 : (fun n : ℤ ↦ (V n).2) = u := by ext n; simp [V]
  have hu_jac : IsJacobiField h z u := hV2 ▸ isJacobiField_of_tangentOrbit hh hper hρ hzP hV_step
  exact isLocallyMaxOrbit_of_forall_jacobiQuadForm_neg hh hper hρ hzP
    fun M K hK v hv ↦ jacobiQuadForm_neg_of_pos_jacobiField hh hper hρ hzP hu_jac hu_pos M hK hv

end PositiveJacobiAndLineField

/-! ### Part 5: Backward Green Riccati slopes and E. Hopf function `hopfOmega` -/

section HopfOmega

/-- $k$-step backward Green Riccati slope $\omega_k(z)$ defined recursively by
$\omega_0(z) = S_{22}(T_h^{-1} z)$ and
$\omega_{k+1}(z) = S_{22}(z') - S_{12}(z')^2 / (\omega_k(z') + S_{11}(z'))$ for
$z' = T_h^{-1} z$. -/
@[expose] noncomputable def greenSlope (h : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0, z => billiardS22 h (billiardMapInv h z)
  | k + 1, z =>
      let z' := billiardMapInv h z
      billiardS22 h z' - billiardS12 h z' ^ 2 / (greenSlope h k z' + billiardS11 h z')

/-- Base step of the backward Green Riccati slope: $\omega_0(z) = S_{22}(T_h^{-1} z)$. -/
@[simp, grind =]
lemma greenSlope_zero (h : ℝ → ℝ) (z : ℝ × ℝ) :
    greenSlope h 0 z = billiardS22 h (billiardMapInv h z) := rfl

/-- Recursive step of the backward Green Riccati slope. -/
@[simp, grind =]
lemma greenSlope_succ (h : ℝ → ℝ) (k : ℕ) (z : ℝ × ℝ) :
    greenSlope h (k + 1) z =
      billiardS22 h (billiardMapInv h z) -
        billiardS12 h (billiardMapInv h z) ^ 2 /
          (greenSlope h k (billiardMapInv h z) + billiardS11 h (billiardMapInv h z)) := rfl

private lemma greenSlope_quadForm_witness {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ∀ (k : ℕ) {z : ℝ × ℝ}, z ∈ locallyMaxSet h →
      ∃ v : Fin (k + 1) → ℝ, v (Fin.last k) = 1 ∧
        jacobiQuadForm h z (-((k + 1 : ℕ) : ℤ)) (k + 1) v =
          greenSlope h k z + billiardS11 h z := by
  intro k
  induction k with
  | zero =>
    intro z _
    refine ⟨fun _ ↦ 1, rfl, ?_⟩
    rw [jacobiQuadForm_one_len, show -((0 + 1 : ℕ) : ℤ) + 1 = 0 by ring, jacobiDiag_apply,
      show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by ring, billiardOrbit_neg_natCast, billiardOrbit_zero,
      Function.iterate_one, greenSlope_zero]
    ring
  | succ k ih =>
    intro z hz
    set z' := billiardMapInv h z
    have hz'_max : z' ∈ locallyMaxSet h :=
      (isLocallyMaxOrbit_billiardMapInv_iff hh hper hρ z).mpr hz
    obtain ⟨u, hu_last, hu_Q⟩ := ih hz'_max
    have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hu_last
    have hd_neg : greenSlope h k z' + billiardS11 h z' < 0 := by
      rw [← hu_Q]
      exact jacobiQuadForm_neg_of_forall_nonpos hh hper hρ hz'_max.1
        (jacobiQuadForm_nonpos_of_isLocallyMaxOrbit hh hper hρ hz'_max)
        (-((k + 1 : ℕ) : ℤ)) (Nat.succ_pos k) hu_ne
    set d := greenSlope h k z' + billiardS11 h z'
    set b := billiardS12 h z'
    set t := -b / d
    let v : Fin (k + 2) → ℝ := fun r ↦ if hr : (r : ℕ) < k + 1 then t * u ⟨r, hr⟩ else 1
    refine ⟨v, by simp [v], ?_⟩
    rw [jacobiQuadForm_succ_right]
    have hinit : (fun i : Fin (k + 1) ↦ v (Fin.castSucc i)) = t • u := by
      ext i; dsimp only [v]
      split_ifs with hr <;> [simp [Pi.smul_apply, smul_eq_mul]; exact absurd i.isLt hr]
    have hvk : v ⟨k, by omega⟩ = t := by
      dsimp only [v]
      split_ifs with hk
      · simp [show (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k from rfl, hu_last]
      · omega
    have hvlast : v (Fin.last (k + 1)) = 1 := by simp [v]
    have hshift : jacobiQuadForm h z (-((k + 2 : ℕ) : ℤ)) (k + 1) (t • u) = t ^ 2 * d := by
      rw [jacobiQuadForm_smul]
      have hz'_ph : z' ∈ billiardPhaseSpace h := hz'_max.1
      have hTz' : billiardMap h z' = z := billiardMap_billiardMapInv hh hper hρ hz.1
      have hQ_eq := jacobiQuadForm_billiardMap hh hper hρ hz'_ph (-((k + 2 : ℕ) : ℤ)) (k + 1) u
      rw [hTz', show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega] at hQ_eq
      rw [hQ_eq, hu_Q]
    have hoff : jacobiOff h z (-((k + 2 : ℕ) : ℤ) + 1 + (k : ℤ)) = b := by
      rw [show -((k + 2 : ℕ) : ℤ) + 1 + (k : ℤ) = -((1 : ℕ) : ℤ) by omega,
        jacobiOff_apply, billiardOrbit_neg_natCast, Function.iterate_one]
    have hdiag : jacobiDiag h z (-((k + 2 : ℕ) : ℤ) + 2 + (k : ℤ)) =
        billiardS22 h z' + billiardS11 h z := by
      rw [show -((k + 2 : ℕ) : ℤ) + 2 + (k : ℤ) = 0 by omega, jacobiDiag_apply,
        show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by ring, billiardOrbit_neg_natCast, billiardOrbit_zero,
        Function.iterate_one]
    rw [hinit, hvk, hvlast, hshift, hoff, hdiag, greenSlope_succ]
    change t ^ 2 * d + 2 * b * t * 1 + (billiardS22 h z' + billiardS11 h z) * 1 ^ 2 =
      billiardS22 h z' - b ^ 2 / d + billiardS11 h z
    have hd_inv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_neg.ne
    simp only [t, div_eq_mul_inv]
    calc (-b * d⁻¹) ^ 2 * d + 2 * b * (-b * d⁻¹) * 1 +
            (billiardS22 h z' + billiardS11 h z) * 1 ^ 2
        = billiardS22 h z' - b ^ 2 * d⁻¹ * (2 - d * d⁻¹) + billiardS11 h z := by ring
      _ = billiardS22 h z' - b ^ 2 * d⁻¹ + billiardS11 h z := by rw [hd_inv]; ring

/-- Strict negativity $\omega_k(z) + S_{11}(z) < 0$ of the Riccati denominator on
`Dynamics.locallyMaxSet`. -/
theorem greenSlope_add_S11_neg {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    greenSlope h k z + billiardS11 h z < 0 := by
  obtain ⟨v, hv_last, hv_Q⟩ := greenSlope_quadForm_witness hh hper hρ k hz
  rw [← hv_Q]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv_last
  exact jacobiQuadForm_neg_of_forall_nonpos hh hper hρ hz.1
    (jacobiQuadForm_nonpos_of_isLocallyMaxOrbit hh hper hρ hz)
    (-((k + 1 : ℕ) : ℤ)) (Nat.succ_pos k) hv_ne

/-- Strict monotonicity $\omega_k(z) < \omega_{k+1}(z)$ of `Dynamics.greenSlope` on
`Dynamics.locallyMaxSet`. -/
theorem greenSlope_strictMono {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    StrictMono (fun k : ℕ ↦ greenSlope h k z) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  induction k generalizing z with
  | zero =>
    set z' := billiardMapInv h z
    have hz'_max : z' ∈ locallyMaxSet h :=
      (isLocallyMaxOrbit_billiardMapInv_iff hh hper hρ z).mpr hz
    have hd_neg := greenSlope_add_S11_neg hh hper hρ 0 hz'_max
    have hb_pos := billiardS12_pos hh hρ hz'_max.1
    rw [greenSlope_zero, greenSlope_succ]
    have hquot_neg : billiardS12 h z' ^ 2 / (greenSlope h 0 z' + billiardS11 h z') < 0 :=
      div_neg_of_pos_of_neg (sq_pos_of_pos hb_pos) hd_neg
    linarith
  | succ k ih =>
    set z' := billiardMapInv h z
    have hz'_max : z' ∈ locallyMaxSet h :=
      (isLocallyMaxOrbit_billiardMapInv_iff hh hper hρ z).mpr hz
    have hlt := ih hz'_max
    have hd1 := greenSlope_add_S11_neg hh hper hρ k hz'_max
    have hd2 := greenSlope_add_S11_neg hh hper hρ (k + 1) hz'_max
    have hb_sq : 0 < billiardS12 h z' ^ 2 := sq_pos_of_pos (billiardS12_pos hh hρ hz'_max.1)
    rw [greenSlope_succ, greenSlope_succ]
    have hprod_pos : 0 < (greenSlope h k z' + billiardS11 h z') *
        (greenSlope h (k + 1) z' + billiardS11 h z') := mul_pos_of_neg_of_neg hd1 hd2
    have hdiff : (billiardS22 h z' - billiardS12 h z' ^ 2 /
          (greenSlope h (k + 1) z' + billiardS11 h z')) -
        (billiardS22 h z' - billiardS12 h z' ^ 2 / (greenSlope h k z' + billiardS11 h z')) =
        billiardS12 h z' ^ 2 * (greenSlope h (k + 1) z' - greenSlope h k z') /
          ((greenSlope h k z' + billiardS11 h z') *
            (greenSlope h (k + 1) z' + billiardS11 h z')) := by
      rw [sub_sub_sub_cancel_left, div_sub_div _ _ hd1.ne hd2.ne]; ring
    have hrhs_pos : 0 < billiardS12 h z' ^ 2 * (greenSlope h (k + 1) z' - greenSlope h k z') /
        ((greenSlope h k z' + billiardS11 h z') *
          (greenSlope h (k + 1) z' + billiardS11 h z')) :=
      div_pos (mul_pos hb_sq (sub_pos.mpr hlt)) hprod_pos
    linarith

/-- $2\pi$-periodicity of `Dynamics.greenSlope` in the angle coordinate. -/
theorem greenSlope_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (k : ℕ) (p φ : ℝ) :
    greenSlope h k (p, φ + 2 * Real.pi) = greenSlope h k (p, φ) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  induction k generalizing p φ with
  | zero =>
    rw [greenSlope_zero, billiardMapInv_add_two_pi hh1 hper, billiardS22_add_two_pi hh hper,
      greenSlope_zero]
  | succ k ih =>
    rw [greenSlope_succ, billiardMapInv_add_two_pi hh1 hper, billiardS22_add_two_pi hh hper,
      billiardS12_add_two_pi hh hper, billiardS11_add_two_pi hh hper, ih, greenSlope_succ]

/-- Continuity of `Dynamics.greenSlope` on `Dynamics.locallyMaxSet`. -/
theorem continuousOn_greenSlope_locallyMaxSet {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (k : ℕ) :
    ContinuousOn (greenSlope h k) (locallyMaxSet h) := by
  have hinv_cont : ContinuousOn (billiardMapInv h) (locallyMaxSet h) :=
    (contDiffOn_billiardMapInv hh hper hρ).continuousOn.mono (locallyMaxSet_subset_phaseSpace h)
  have hinv_maps : MapsTo (billiardMapInv h) (locallyMaxSet h) (locallyMaxSet h) :=
    fun z hz ↦ (isLocallyMaxOrbit_billiardMapInv_iff hh hper hρ z).mpr hz
  have hinv_ph : MapsTo (billiardMapInv h) (locallyMaxSet h) (billiardPhaseSpace h) :=
    fun z hz ↦ (hinv_maps hz).1
  induction k with
  | zero => exact (continuousOn_billiardS22 hh hρ).comp hinv_cont hinv_ph
  | succ k ih =>
    have hc22 := (continuousOn_billiardS22 hh hρ).comp hinv_cont hinv_ph
    have hc12 := ((continuousOn_billiardS12 hh hρ).comp hinv_cont hinv_ph).pow 2
    have hden := (ih.comp hinv_cont hinv_maps).add
      ((continuousOn_billiardS11 hh hρ).comp hinv_cont hinv_ph)
    exact hc22.sub (hc12.div hden fun z hz ↦
      (greenSlope_add_S11_neg hh hper hρ k (hinv_maps hz)).ne)

/-- Borel measurability of `Dynamics.greenSlope` on `ℝ × ℝ` when restricted to
`Dynamics.locallyMaxSet` via `Set.indicator`. -/
theorem measurable_greenSlope_indicator {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (k : ℕ) :
    Measurable ((locallyMaxSet h).indicator (greenSlope h k)) := by
  classical
  have hM := measurableSet_locallyMaxSet hh hper hρ
  have heq : (locallyMaxSet h).indicator (greenSlope h k) =
      fun z ↦ if z ∈ locallyMaxSet h then greenSlope h k z else 0 := by
    ext z; by_cases hz : z ∈ locallyMaxSet h <;> simp [hz]
  rw [heq]
  refine Measurable.dite (s := locallyMaxSet h)
    (f := (locallyMaxSet h).domRestrict (greenSlope h k)) (g := fun _ ↦ (0 : ℝ))
    ?_ measurable_const hM
  exact (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_greenSlope_locallyMaxSet hh hper hρ k)).measurable

/-- The E. Hopf Riccati slope function $\omega : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$,
defined on `Dynamics.locallyMaxSet` as $\sup_{k \in \mathbb{N}} \omega_k(z)$ and extended by $0$
outside `Dynamics.locallyMaxSet`. -/
@[expose] noncomputable def hopfOmega (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (locallyMaxSet h).indicator (fun w ↦ ⨆ k : ℕ, greenSlope h k w) z

/-- Unfolding lemma for `Dynamics.hopfOmega`. -/
lemma hopfOmega_def (h : ℝ → ℝ) (z : ℝ × ℝ) :
    hopfOmega h z = (locallyMaxSet h).indicator (fun w ↦ ⨆ k : ℕ, greenSlope h k w) z := rfl

/-- Value of `Dynamics.hopfOmega` on `Dynamics.locallyMaxSet`. -/
lemma hopfOmega_of_mem {h : ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    hopfOmega h z = ⨆ k : ℕ, greenSlope h k z :=
  Set.indicator_of_mem hz _

/-- Vanishing of `Dynamics.hopfOmega` outside `Dynamics.locallyMaxSet`. -/
lemma hopfOmega_of_not_mem {h : ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∉ locallyMaxSet h) :
    hopfOmega h z = 0 := by simp [hopfOmega_def, hz]

private lemma bddAbove_greenSlope {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    BddAbove (range fun k : ℕ ↦ greenSlope h k z) := by
  refine ⟨-billiardS11 h z, ?_⟩
  rintro _ ⟨k, rfl⟩
  linarith [greenSlope_add_S11_neg hh hper hρ k hz]

/-- Sequential convergence $\omega_k(z) \to \omega(z)$ as $k \to \infty$ on
`Dynamics.locallyMaxSet`. -/
theorem tendsto_greenSlope_hopfOmega {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    Tendsto (fun k : ℕ ↦ greenSlope h k z) atTop (𝓝 (hopfOmega h z)) := by
  rw [hopfOmega_of_mem hz]
  exact tendsto_atTop_ciSup (greenSlope_strictMono hh hper hρ hz).monotone
    (bddAbove_greenSlope hh hper hρ hz)

/-- Borel measurability of `Dynamics.hopfOmega`. -/
theorem measurable_hopfOmega {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    Measurable (hopfOmega h) := by
  refine measurable_of_tendsto_metrizable (fun k ↦ measurable_greenSlope_indicator hh hper hρ k)
    (tendsto_pi_nhds.mpr fun z ↦ ?_)
  by_cases hz : z ∈ locallyMaxSet h
  · simpa [Set.indicator_of_mem hz] using tendsto_greenSlope_hopfOmega hh hper hρ hz
  · simp [hz, hopfOmega_of_not_mem hz]

/-- $2\pi$-periodicity of `Dynamics.hopfOmega` in the angle coordinate. -/
theorem hopfOmega_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (p φ : ℝ) :
    hopfOmega h (p, φ + 2 * Real.pi) = hopfOmega h (p, φ) := by
  have hmem : (p, φ + 2 * Real.pi) ∈ locallyMaxSet h ↔ (p, φ) ∈ locallyMaxSet h :=
    isLocallyMaxOrbit_add_two_pi_iff hh hper hρ p φ
  by_cases hz : (p, φ) ∈ locallyMaxSet h
  · rw [hopfOmega_of_mem (hmem.mpr hz), hopfOmega_of_mem hz]
    simp_rw [greenSlope_add_two_pi hh hper]
  · rw [hopfOmega_of_not_mem (mt hmem.mp hz), hopfOmega_of_not_mem hz]

/-- Strict lower bound $S_{22}(T_h^{-1} z) < \omega(z)$ on `Dynamics.locallyMaxSet`. -/
theorem hopfOmega_gt_S22 {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    billiardS22 h (billiardMapInv h z) < hopfOmega h z := by
  have hlt01 : greenSlope h 0 z < greenSlope h 1 z :=
    greenSlope_strictMono hh hper hρ hz zero_lt_one
  have hle1 : greenSlope h 1 z ≤ hopfOmega h z := by
    rw [hopfOmega_of_mem hz]
    exact le_ciSup (bddAbove_greenSlope hh hper hρ hz) 1
  rw [← greenSlope_zero]
  exact hlt01.trans_le hle1

/-- Exact Riccati equation $\omega(T_h z) = S_{22}(z) - S_{12}(z)^2 / (\omega(z) + S_{11}(z))$
and strict denominator negativity $\omega(z) + S_{11}(z) < 0$ on `Dynamics.locallyMaxSet`. -/
theorem hopfOmega_lt_neg_S11_and_riccati {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    hopfOmega h z + billiardS11 h z < 0 ∧
      hopfOmega h (billiardMap h z) =
        billiardS22 h z - billiardS12 h z ^ 2 / (hopfOmega h z + billiardS11 h z) := by
  have hTz_max : billiardMap h z ∈ locallyMaxSet h :=
    (isLocallyMaxOrbit_billiardMap_iff hh hper hρ z).mpr hz
  have hinv_Tz : billiardMapInv h (billiardMap h z) = z :=
    billiardMapInv_billiardMap hh hper hρ hz.1
  have hle0 : hopfOmega h z + billiardS11 h z ≤ 0 := by
    have hsup_le : hopfOmega h z ≤ -billiardS11 h z := by
      rw [hopfOmega_of_mem hz]
      exact ciSup_le fun k ↦ by linarith [greenSlope_add_S11_neg hh hper hρ k hz]
    linarith
  have hstep_Tz : ∀ k : ℕ, greenSlope h (k + 1) (billiardMap h z) =
      billiardS22 h z - billiardS12 h z ^ 2 / (greenSlope h k z + billiardS11 h z) := by
    intro k; rw [greenSlope_succ, hinv_Tz]
  have htend_Tz : Tendsto (fun k ↦ greenSlope h (k + 1) (billiardMap h z)) atTop
      (𝓝 (hopfOmega h (billiardMap h z))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_greenSlope_hopfOmega hh hper hρ hTz_max)
  have hne0 : hopfOmega h z + billiardS11 h z ≠ 0 := by
    intro hzero
    set b := billiardS12 h z
    have hb_pos : 0 < b := billiardS12_pos hh hρ hz.1
    set M := |billiardS22 h z - hopfOmega h (billiardMap h z)| + 1
    have hM_pos : 0 < M := by positivity
    set ε := b ^ 2 / M
    have hε_pos : 0 < ε := div_pos (sq_pos_of_pos hb_pos) hM_pos
    have htend_z := tendsto_greenSlope_hopfOmega hh hper hρ hz
    have hnhds : Ioo (hopfOmega h z - ε) (hopfOmega h z + ε) ∈ 𝓝 (hopfOmega h z) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := (htend_z.eventually hnhds).exists
    have hdk_neg : greenSlope h k z + billiardS11 h z < 0 :=
      greenSlope_add_S11_neg hh hper hρ k hz
    have hdk_gt : -ε < greenSlope h k z + billiardS11 h z := by linarith [hk.1, hzero]
    have hquot_lt : b ^ 2 / (greenSlope h k z + billiardS11 h z) < -M := by
      have hneg_den : 0 < -(greenSlope h k z + billiardS11 h z) := neg_pos.mpr hdk_neg
      have hneg_den_lt : -(greenSlope h k z + billiardS11 h z) < ε := by linarith [hdk_gt]
      have hdiv_gt : b ^ 2 / ε < b ^ 2 / -(greenSlope h k z + billiardS11 h z) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hb_pos) hneg_den hneg_den_lt
      have hbe : b ^ 2 / ε = M := div_div_cancel₀ (sq_pos_of_pos hb_pos).ne'
      rw [hbe, div_neg] at hdiv_gt
      linarith [hdiv_gt]
    have hval_gt : hopfOmega h (billiardMap h z) < greenSlope h (k + 1) (billiardMap h z) := by
      rw [hstep_Tz k]
      have habs := le_abs_self (hopfOmega h (billiardMap h z) - billiardS22 h z)
      rw [abs_sub_comm] at habs
      linarith
    have hval_le : greenSlope h (k + 1) (billiardMap h z) ≤ hopfOmega h (billiardMap h z) := by
      rw [hopfOmega_of_mem hTz_max]
      exact le_ciSup (bddAbove_greenSlope hh hper hρ hTz_max) (k + 1)
    linarith
  have hlt_neg : hopfOmega h z + billiardS11 h z < 0 := lt_of_le_of_ne hle0 hne0
  refine ⟨hlt_neg, ?_⟩
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ billiardS22 h z - billiardS12 h z ^ 2 / (greenSlope h k z + billiardS11 h z))
      atTop (𝓝 (billiardS22 h z - billiardS12 h z ^ 2 / (hopfOmega h z + billiardS11 h z))) := by
    have htend_den := (tendsto_greenSlope_hopfOmega hh hper hρ hz).add_const (billiardS11 h z)
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div htend_den hne0)
  simp_rw [← hstep_Tz] at htend_rhs
  exact tendsto_nhds_unique htend_Tz htend_rhs

/-- Strict upper bound $\omega(z) < -S_{11}(z)$ on `Dynamics.locallyMaxSet`. -/
theorem hopfOmega_lt_neg_S11 {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    hopfOmega h z < -billiardS11 h z := by
  linarith [(hopfOmega_lt_neg_S11_and_riccati hh hper hρ hz).1]

/-- Pointwise bound $|\omega(z)| \le \max(|S_{11}(z)|, |S_{22}(T_h^{-1} z)|)$ on
`Dynamics.locallyMaxSet`. -/
theorem abs_hopfOmega_le_max {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    |hopfOmega h z| ≤ max |billiardS11 h z| |billiardS22 h (billiardMapInv h z)| := by
  have hgt := hopfOmega_gt_S22 hh hper hρ hz
  have hlt := hopfOmega_lt_neg_S11 hh hper hρ hz
  rw [abs_le]
  constructor
  · have hneg_abs_le : -|billiardS22 h (billiardMapInv h z)| ≤ billiardS22 h (billiardMapInv h z) :=
      neg_abs_le _
    linarith [le_max_right |billiardS11 h z| |billiardS22 h (billiardMapInv h z)|]
  · have hneg_le_abs : -billiardS11 h z ≤ |billiardS11 h z| := neg_le_abs _
    linarith [le_max_left |billiardS11 h z| |billiardS22 h (billiardMapInv h z)|]

/-- Riccati equation $\omega(T_h z) = S_{22}(z) - S_{12}(z)^2 / (\omega(z) + S_{11}(z))$ on
`Dynamics.locallyMaxSet`. -/
theorem hopfOmega_riccati {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    hopfOmega h (billiardMap h z) =
      billiardS22 h z - billiardS12 h z ^ 2 / (hopfOmega h z + billiardS11 h z) :=
  (hopfOmega_lt_neg_S11_and_riccati hh hper hρ hz).2

/-- E. Hopf fundamental divergence inequality on `Dynamics.locallyMaxSet`:
$S_{11}(z) + S_{22}(z) + 2 S_{12}(z) \le \omega(T_h z) - \omega(z)$. -/
theorem hopfOmega_sub_ge {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSet h) :
    billiardS11 h z + billiardS22 h z + 2 * billiardS12 h z ≤
      hopfOmega h (billiardMap h z) - hopfOmega h z := by
  obtain ⟨hd_neg, hric⟩ := hopfOmega_lt_neg_S11_and_riccati hh hper hρ hz
  rw [hric]
  set d := hopfOmega h z + billiardS11 h z
  set b := billiardS12 h z
  have hdiff : (billiardS22 h z - b ^ 2 / d - hopfOmega h z) -
      (billiardS11 h z + billiardS22 h z + 2 * b) = (d + b) ^ 2 / (-d) := by
    have hd_eq : hopfOmega h z = d - billiardS11 h z := by simp [d]
    have hd_inv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_neg.ne
    rw [hd_eq, div_neg, div_eq_mul_inv, div_eq_mul_inv]
    calc (billiardS22 h z - b ^ 2 * d⁻¹ - (d - billiardS11 h z)) -
          (billiardS11 h z + billiardS22 h z + 2 * b)
        = -b ^ 2 * d⁻¹ - (d + 2 * b) * 1 := by ring
      _ = -b ^ 2 * d⁻¹ - (d + 2 * b) * (d * d⁻¹) := by rw [hd_inv]
      _ = -((d + b) ^ 2 * d⁻¹) := by ring
  have hnonneg : 0 ≤ (d + b) ^ 2 / (-d) := div_nonneg (sq_nonneg _) (neg_pos.mpr hd_neg).le
  linarith

end HopfOmega

/-! ### Part 6: Conjugate points and connected no-conjugate-points criterion -/

section NoConjugatePoints

/-- A subset $B \subseteq \mathbb{R} \times \mathbb{R}$ has no conjugate points for
`Dynamics.billiardMap` if for every $z \in B$ and every $n \ge 1$, the image of the vertical
vector $(1, 0)$ under $D(T_h^n)(z)$ is non-vertical (has nonzero second component). -/
@[expose] def HasNoConjugatePoints (h : ℝ → ℝ) (B : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ B, ∀ n : ℕ, 1 ≤ n → (fderiv ℝ ((billiardMap h)^[n]) z (1, 0)).2 ≠ 0

/-- Unfolding lemma for `Dynamics.HasNoConjugatePoints`. -/
lemma hasNoConjugatePoints_def (h : ℝ → ℝ) (B : Set (ℝ × ℝ)) :
    HasNoConjugatePoints h B =
      ∀ z ∈ B, ∀ n : ℕ, 1 ≤ n → (fderiv ℝ ((billiardMap h)^[n]) z (1, 0)).2 ≠ 0 := rfl

/-- Characterization of `Dynamics.HasNoConjugatePoints`. -/
@[simp, grind =]
lemma hasNoConjugatePoints_iff {h : ℝ → ℝ} {B : Set (ℝ × ℝ)} :
    HasNoConjugatePoints h B ↔
      ∀ z ∈ B, ∀ n : ℕ, 1 ≤ n → (fderiv ℝ ((billiardMap h)^[n]) z (1, 0)).2 ≠ 0 := Iff.rfl

private lemma fderiv_iterate_succ_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℕ) (v : ℝ × ℝ) :
    fderiv ℝ ((billiardMap h)^[n + 1]) z v =
      fderiv ℝ (billiardMap h) ((billiardMap h)^[n] z) (fderiv ℝ ((billiardMap h)^[n]) z v) := by
  have hopen := isOpen_billiardPhaseSpace hh.continuous
  have hcd_n : ContDiffOn ℝ 1 ((billiardMap h)^[n]) (billiardPhaseSpace h) := by
    simpa using contDiffOn_billiardOrbit hh hper hρ (n : ℤ)
  have hdiff_n : DifferentiableAt ℝ ((billiardMap h)^[n]) z :=
    (hcd_n.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
  have hzn : (billiardMap h)^[n] z ∈ billiardPhaseSpace h := by
    simpa using billiardOrbit_mem_phaseSpace hh hper hρ hz (n : ℤ)
  have hdiff_T : DifferentiableAt ℝ (billiardMap h) ((billiardMap h)^[n] z) :=
    ((contDiffOn_billiardMap hh hρ).contDiffAt (hopen.mem_nhds hzn)).differentiableAt one_ne_zero
  rw [Function.iterate_succ', fderiv_comp z hdiff_T hdiff_n, ContinuousLinearMap.comp_apply]

private lemma greenSlope_eq_vertical_tangent_slope {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {B : Set (ℝ × ℝ)} (hB_sub : B ⊆ billiardPhaseSpace h)
    (hB_inv : ∀ z ∈ B, billiardMap h z ∈ B ∧ billiardMapInv h z ∈ B)
    (hnoconj : HasNoConjugatePoints h B) :
    ∀ (k : ℕ) {z : ℝ × ℝ}, z ∈ B →
      greenSlope h k ((billiardMap h)^[k + 1] z) =
        (fderiv ℝ ((billiardMap h)^[k + 1]) z (1, 0)).1 /
          (fderiv ℝ ((billiardMap h)^[k + 1]) z (1, 0)).2 ∧
      greenSlope h k z + billiardS11 h z ≠ 0 := by
  have hiter_B : ∀ {z : ℝ × ℝ}, z ∈ B → ∀ m : ℕ, (billiardMap h)^[m] z ∈ B := by
    intro z hz m; induction m with
    | zero => exact hz
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hB_inv _ ih).1
  have hinv_iter_B : ∀ {z : ℝ × ℝ}, z ∈ B → ∀ m : ℕ, (billiardMapInv h)^[m] z ∈ B := by
    intro z hz m; induction m with
    | zero => exact hz
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hB_inv _ ih).2
  have hright_inv_iter : ∀ {z : ℝ × ℝ}, z ∈ B → ∀ m : ℕ,
      (billiardMap h)^[m] ((billiardMapInv h)^[m] z) = z := by
    intro z hz m; induction m generalizing z with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        ih ((hB_inv z hz).2), billiardMap_billiardMapInv hh hper hρ (hB_sub hz)]
  have hslope_rel : ∀ (k : ℕ) {z : ℝ × ℝ}, z ∈ B →
      greenSlope h k ((billiardMap h)^[k + 1] z) =
        (fderiv ℝ ((billiardMap h)^[k + 1]) z (1, 0)).1 /
          (fderiv ℝ ((billiardMap h)^[k + 1]) z (1, 0)).2 := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have hzP := hB_sub hz
      simp only [Nat.zero_add, Function.iterate_one, greenSlope_zero,
        billiardMapInv_billiardMap hh hper hρ hzP]
      have hf1 := fderiv_billiardMap_fst hh hρ hzP (1, 0)
      have hne : (fderiv ℝ (billiardMap h) z (1, 0)).2 ≠ 0 := hnoconj z hz 1 le_rfl
      rw [hf1]; dsimp only; rw [mul_zero, zero_add, mul_div_cancel_right₀ _ hne]
    | succ k ih =>
      intro z hz
      set w := (billiardMap h)^[k + 1] z
      have hwB : w ∈ B := hiter_B hz (k + 1)
      have hwP : w ∈ billiardPhaseSpace h := hB_sub hwB
      have hne_k : (fderiv ℝ ((billiardMap h)^[k + 1]) z (1, 0)).2 ≠ 0 :=
        hnoconj z hz (k + 1) (by omega)
      have hne_succ : (fderiv ℝ ((billiardMap h)^[k + 2]) z (1, 0)).2 ≠ 0 :=
        hnoconj z hz (k + 2) (by omega)
      have hstep_v := fderiv_iterate_succ_billiardMap hh hper hρ (hB_sub hz) (k + 1) (1, 0)
      set vk := fderiv ℝ ((billiardMap h)^[k + 1]) z (1, 0)
      rw [show (billiardMap h)^[k + 1] z = w from rfl] at hstep_v
      have hf_snd := fderiv_billiardMap_snd hh hρ hwP vk
      have hf_fst := fderiv_billiardMap_fst hh hρ hwP vk
      have hk_slope : greenSlope h k w = vk.1 / vk.2 := ih hz
      have hvk1 : vk.1 = greenSlope h k w * vk.2 := by
        rw [hk_slope, div_mul_cancel₀ _ hne_k]
      have hD_eq : (fderiv ℝ (billiardMap h) w vk).2 =
          -(greenSlope h k w + billiardS11 h w) * vk.2 / billiardS12 h w := by
        rw [hf_snd, hvk1]; ring
      have hD_ne : (fderiv ℝ (billiardMap h) w vk).2 ≠ 0 := by rwa [← hstep_v]
      have hden_ne : greenSlope h k w + billiardS11 h w ≠ 0 := by
        intro hden0; rw [hden0, neg_zero, zero_mul, zero_div] at hD_eq; exact hD_ne hD_eq
      have hb_ne : billiardS12 h w ≠ 0 := (billiardS12_pos hh hρ hwP).ne'
      have hTw : (billiardMap h)^[k + 2] z = billiardMap h w := Function.iterate_succ_apply' _ _ _
      rw [hTw, greenSlope_succ, billiardMapInv_billiardMap hh hper hρ hwP, hstep_v, hf_fst,
        add_div, mul_div_cancel_right₀ _ hD_ne]
      have hq : billiardS12 h w * vk.2 / (fderiv ℝ (billiardMap h) w vk).2 =
          -(billiardS12 h w ^ 2 / (greenSlope h k w + billiardS11 h w)) := by
        rw [hD_eq]; field_simp [hD_ne, hden_ne, hb_ne]
      rw [hq]; ring
  intro k z hz
  refine ⟨hslope_rel k hz, ?_⟩
  set y := (billiardMapInv h)^[k + 1] z
  have hyB : y ∈ B := hinv_iter_B hz (k + 1)
  have hyz : (billiardMap h)^[k + 1] y = z := hright_inv_iter hz (k + 1)
  have hslope_y := hslope_rel k hyB
  rw [hyz] at hslope_y
  set vk := fderiv ℝ ((billiardMap h)^[k + 1]) y (1, 0)
  have hvk2_ne : vk.2 ≠ 0 := hnoconj y hyB (k + 1) (by omega)
  have hstep_v := fderiv_iterate_succ_billiardMap hh hper hρ (hB_sub hyB) (k + 1) (1, 0)
  rw [hyz] at hstep_v
  have hnext_ne : (fderiv ℝ ((billiardMap h)^[k + 2]) y (1, 0)).2 ≠ 0 :=
    hnoconj y hyB (k + 2) (by omega)
  intro hden0
  apply hnext_ne
  rw [hstep_v, fderiv_billiardMap_snd hh hρ (hB_sub hz) vk]
  have hnum0 : vk.1 + billiardS11 h z * vk.2 = 0 := by
    have hvk1_eq : vk.1 = vk.2 * (vk.1 / vk.2) := (mul_div_cancel₀ _ hvk2_ne).symm
    rw [hvk1_eq, ← hslope_y]; linear_combination vk.2 * hden0
  rw [hnum0, neg_zero, zero_div]

private lemma jacobiQuadForm_neg_of_greenSlope_neg {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h)
    (hd_neg : ∀ (k : ℕ) (n : ℤ),
      greenSlope h k (billiardOrbit h z n) + billiardS11 h (billiardOrbit h z n) < 0) :
    ∀ (K : ℕ) (M : ℤ) (v : Fin K → ℝ), 1 ≤ K → v ≠ 0 → jacobiQuadForm h z M K v < 0 := by
  have hldl : ∀ (k : ℕ) (M : ℤ) (v : Fin (k + 1) → ℝ),
      jacobiQuadForm h z M (k + 1) v ≤
        (greenSlope h k (billiardOrbit h z (M + 1 + (k : ℤ))) +
          billiardS11 h (billiardOrbit h z (M + 1 + (k : ℤ)))) * v (Fin.last k) ^ 2 ∧
      (jacobiQuadForm h z M (k + 1) v = 0 → v = 0) := by
    intro k
    induction k with
    | zero =>
      intro M v
      have hq_one : jacobiQuadForm h z M 1 v =
          (greenSlope h 0 (billiardOrbit h z (M + 1 + (0 : ℤ))) +
            billiardS11 h (billiardOrbit h z (M + 1 + (0 : ℤ)))) * v (Fin.last 0) ^ 2 := by
        rw [jacobiQuadForm_one_len, add_zero, greenSlope_zero,
          ← billiardOrbit_sub_one hh hper hρ hz (M + 1), jacobiDiag_apply]
        rfl
      refine ⟨hq_one.le, fun hq0 ↦ ?_⟩
      rw [hq_one] at hq0
      have hd := hd_neg 0 (M + 1 + (0 : ℤ))
      have hv0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hq0).resolve_left hd.ne)
      ext i; fin_cases i; exact hv0
    | succ k ih =>
      intro M v
      obtain ⟨hle_prev, hzero_prev⟩ := ih M (fun i ↦ v (Fin.castSucc i))
      set zk := billiardOrbit h z (M + 1 + (k : ℤ))
      set zk1 := billiardOrbit h z (M + 2 + (k : ℤ))
      have hzk_inv : billiardMapInv h zk1 = zk := by
        have horb_pred := billiardOrbit_sub_one hh hper hρ hz (M + 2 + (k : ℤ))
        rw [show M + 2 + (k : ℤ) - 1 = M + 1 + (k : ℤ) by ring] at horb_pred
        exact horb_pred.symm
      set dk := greenSlope h k zk + billiardS11 h zk
      set dk1 := greenSlope h (k + 1) zk1 + billiardS11 h zk1
      set bk := jacobiOff h z (M + 1 + (k : ℤ))
      have hdk_neg : dk < 0 := hd_neg k (M + 1 + (k : ℤ))
      have hdk1_neg : dk1 < 0 := hd_neg (k + 1) (M + 2 + (k : ℤ))
      have hdk1_eq : dk1 = jacobiDiag h z (M + 2 + (k : ℤ)) - bk ^ 2 / dk := by
        simp only [dk1, greenSlope_succ, hzk_inv, jacobiDiag_apply,
          show M + 2 + (k : ℤ) - 1 = M + 1 + (k : ℤ) by ring, bk, jacobiOff_apply, zk, zk1, dk]
        ring
      have hsplit := jacobiQuadForm_succ_right h z M k v
      have hvk_eq : v ⟨k, by omega⟩ = v (Fin.last k).castSucc := rfl
      rw [← hvk_eq] at hle_prev
      have hsq_id : dk * v ⟨k, by omega⟩ ^ 2 +
            2 * bk * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
            jacobiDiag h z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 =
          dk * (v ⟨k, by omega⟩ + bk / dk * v (Fin.last (k + 1))) ^ 2 +
            dk1 * v (Fin.last (k + 1)) ^ 2 := by
        have hdk_inv : dk * dk⁻¹ = 1 := mul_inv_cancel₀ hdk_neg.ne
        rw [hdk1_eq, div_eq_mul_inv, div_eq_mul_inv]
        calc dk * v ⟨k, by omega⟩ ^ 2 + 2 * bk * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
              jacobiDiag h z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2
            = dk * v ⟨k, by omega⟩ ^ 2 +
                2 * 1 * bk * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
                (1 - 1) * bk ^ 2 * dk⁻¹ * v (Fin.last (k + 1)) ^ 2 +
                jacobiDiag h z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 := by ring
          _ = dk * v ⟨k, by omega⟩ ^ 2 +
                2 * (dk * dk⁻¹) * bk * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
                ((dk * dk⁻¹) - 1) * bk ^ 2 * dk⁻¹ * v (Fin.last (k + 1)) ^ 2 +
                jacobiDiag h z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 := by rw [hdk_inv]
          _ = _ := by ring
      have hterm_nonpos : dk * (v ⟨k, by omega⟩ + bk / dk * v (Fin.last (k + 1))) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdk_neg.le (sq_nonneg _)
      have hle_tot : jacobiQuadForm h z M (k + 2) v ≤
          (greenSlope h (k + 1) (billiardOrbit h z (M + 1 + ((k + 1 : ℕ) : ℤ))) +
            billiardS11 h (billiardOrbit h z (M + 1 + ((k + 1 : ℕ) : ℤ)))) *
            v (Fin.last (k + 1)) ^ 2 := by
        have hidx : M + 1 + ((k + 1 : ℕ) : ℤ) = M + 2 + (k : ℤ) := by omega
        rw [hidx]
        change jacobiQuadForm h z M (k + 2) v ≤ dk1 * v (Fin.last (k + 1)) ^ 2
        rw [hsplit]
        have hbk_eq : jacobiOff h z (M + 1 + (k : ℤ)) = bk := rfl
        rw [hbk_eq]
        linarith [hle_prev, hsq_id, hterm_nonpos]
      refine ⟨hle_tot, fun hq0 ↦ ?_⟩
      have hidx : M + 1 + ((k + 1 : ℕ) : ℤ) = M + 2 + (k : ℤ) := by omega
      have hlast_nonpos : dk1 * v (Fin.last (k + 1)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdk1_neg.le (sq_nonneg _)
      have hlast_sq0 : dk1 * v (Fin.last (k + 1)) ^ 2 = 0 := by
        have hlast_nonneg : 0 ≤ dk1 * v (Fin.last (k + 1)) ^ 2 := by
          have hle_tot' := hle_tot; rwa [hq0, hidx] at hle_tot'
        exact le_antisymm hlast_nonpos hlast_nonneg
      have hvlast0 : v (Fin.last (k + 1)) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hlast_sq0).resolve_left hdk1_neg.ne)
      rw [hq0, hvlast0] at hsplit
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hsplit
      have hinit0 := hzero_prev hsplit.symm
      ext i
      exact Fin.lastCases hvlast0 (fun j ↦ congrFun hinit0 j) i
  intro K M v hK hv
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨hle, hzero⟩ := hldl k M v
  have hnonpos : jacobiQuadForm h z M (k + 1) v ≤ 0 :=
    hle.trans (mul_nonpos_of_nonpos_of_nonneg (hd_neg k _).le (sq_nonneg _))
  exact lt_of_le_of_ne hnonpos fun hq0 ↦ hv (hzero hq0)

/-- Connected no-conjugate-points maximality theorem: if $B \subseteq \text{billiardPhaseSpace } h$
is connected, $T_h$-invariant, contains at least one locally maximizing orbit $z_0 \in B$, and
satisfies `HasNoConjugatePoints h B`, then every orbit in $B$ is locally maximizing
($B \subseteq \text{locallyMaxSet } h$). -/
theorem isLocallyMaxOrbit_of_connected_no_conjugate {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {B : Set (ℝ × ℝ)} (hB_sub : B ⊆ billiardPhaseSpace h) (hB_conn : IsConnected B)
    (hB_inv : ∀ z ∈ B, billiardMap h z ∈ B ∧ billiardMapInv h z ∈ B)
    (hB_base : ∃ z₀ ∈ B, z₀ ∈ locallyMaxSet h)
    (hnoconj : HasNoConjugatePoints h B) :
    B ⊆ locallyMaxSet h := by
  obtain ⟨z₀, hz₀B, hz₀_max⟩ := hB_base
  have hne0 : ∀ (k : ℕ), ∀ z ∈ B, greenSlope h k z + billiardS11 h z ≠ 0 :=
    fun k z hz ↦ (greenSlope_eq_vertical_tangent_slope hh hper hρ hB_sub hB_inv hnoconj k hz).2
  have hinv_cont : ContinuousOn (billiardMapInv h) B :=
    (contDiffOn_billiardMapInv hh hper hρ).continuousOn.mono hB_sub
  have hinv_maps : MapsTo (billiardMapInv h) B B := fun z hz ↦ (hB_inv z hz).2
  have hcont_B : ∀ k : ℕ, ContinuousOn (greenSlope h k) B := by
    intro k; induction k with
    | zero =>
      exact (continuousOn_billiardS22 hh hρ).comp hinv_cont (hinv_maps.mono_right hB_sub)
    | succ k ih =>
      have hc22 := (continuousOn_billiardS22 hh hρ).comp hinv_cont (hinv_maps.mono_right hB_sub)
      have hc12 := ((continuousOn_billiardS12 hh hρ).comp hinv_cont
        (hinv_maps.mono_right hB_sub)).pow 2
      have hden := (ih.comp hinv_cont hinv_maps).add
        ((continuousOn_billiardS11 hh hρ).comp hinv_cont (hinv_maps.mono_right hB_sub))
      exact hc22.sub (hc12.div hden fun z hz ↦ hne0 k _ (hinv_maps hz))
  have hd_neg_B : ∀ (k : ℕ), ∀ z ∈ B, greenSlope h k z + billiardS11 h z < 0 := by
    intro k z hz
    set f : ℝ × ℝ → ℝ := fun w ↦ greenSlope h k w + billiardS11 h w
    have hf_cont : ContinuousOn f B :=
      (hcont_B k).add ((continuousOn_billiardS11 hh hρ).mono hB_sub)
    have hf_z0 : f z₀ < 0 := greenSlope_add_S11_neg hh hper hρ k hz₀_max
    by_contra hge
    push Not at hge
    obtain ⟨w, hwB, hfw0⟩ := hB_conn.isPreconnected.intermediate_value₂ hz₀B hz
      hf_cont continuousOn_const hf_z0.le hge
    exact hne0 k w hwB hfw0
  intro z hzB
  have hzP := hB_sub hzB
  have horb_B : ∀ n : ℤ, billiardOrbit h z n ∈ B :=
    billiardOrbit_mem_of_inv hh hper hρ hB_sub hB_inv hzB
  exact isLocallyMaxOrbit_of_forall_jacobiQuadForm_neg hh hper hρ hzP
    fun M K hK v hv ↦ jacobiQuadForm_neg_of_greenSlope_neg hh hper hρ hzP
      (fun k n ↦ hd_neg_B k _ (horb_B n)) K M v hK hv

end NoConjugatePoints

end Dynamics
