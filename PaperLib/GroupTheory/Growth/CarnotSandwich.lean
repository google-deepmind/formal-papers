module

public import PaperLib.GroupTheory.Growth.CarnotBallBox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-to-Carnot Comparison and Forward Ball Sandwich

This module proves the quantitative telescoping comparison between discrete products of generator
powers in a torsion-free nilpotent group $G$ (represented in Mal'cev–Hall coordinates) and
continuous Carnot products in its asymptotic cone $G_\infty$, and deduces the forward ball
sandwich embedding discrete word balls into slightly enlarged graded Carnot balls.

## Main Results

* `PaperLib.GroupTheory.Growth.abs_prod_sub_prod_le`,
  `PaperLib.GroupTheory.Growth.abs_pow_sub_pow_le`,
  `PaperLib.GroupTheory.Growth.abs_monomial_sub_le`:
  telescoping difference bounds for products, powers, and monomials.
* `PaperLib.GroupTheory.Growth.HallGroup.carnotMul_inv_diff_bound` and
  `PaperLib.GroupTheory.Growth.HallGroup.mulReal_inv_diff_bound`:
  weighted-coordinate error bounds for $y^{-1} x$ in both the Carnot and Mal'cev group laws.
* `PaperLib.GroupTheory.Growth.HallGroup.coordReal_sub_evalCarnot_le`:
  unified discrete-vs-Carnot comparison for arbitrary sequences of generator powers.
* `PaperLib.GroupTheory.Growth.HallGroup.mem_carnotBall_of_mem_wordBall`:
  forward sandwich $B_S(n) \subseteq B_{\mathrm{Carnot}}(n + C n^{1 - 1/r})$.

## References

* E. Breuillard and E. Le Donne, "On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry", *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220–19226.
* P. Pansu, "Croissance des boules et des géodésiques fermées dans les nilvariétés",
  *Ergodic Theory Dynam. Systems* **3** (1983), no. 3, 415–445.
-/

public section

open scoped BigOperators

namespace PaperLib.GroupTheory.Growth

section TelescopingBounds

/-- Telescoping difference bound for finite products in `ℝ`. -/
lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤
      ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max |a j| |b j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.erase_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have h1 : |(a x - b x) * ∏ i ∈ s, a i| ≤
        |a x - b x| * ∏ j ∈ s, max |a j| |b j| := by
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ le_max_left _ _) (abs_nonneg _)
    have h2 : |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| ≤
        ∑ i ∈ s, |a i - b i| * ∏ j ∈ (insert x s).erase i, max |a j| |b j| := by
      rw [abs_mul]
      calc |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i|
          ≤ max |a x| |b x| * ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max |a j| |b j| :=
            mul_le_mul (le_max_right _ _) ih (abs_nonneg _)
              (le_trans (abs_nonneg _) (le_max_right _ _))
        _ = ∑ i ∈ s, |a i - b i| * (max |a x| |b x| * ∏ j ∈ s.erase i, max |a j| |b j|) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ s, |a i - b i| * ∏ j ∈ (insert x s).erase i, max |a j| |b j| := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : x ≠ i := fun h ↦ hx (h ▸ hi)
            rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hx])]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Telescoping difference bound for natural-number powers in `ℝ`. -/
lemma abs_pow_sub_pow_le (x y : ℝ) :
    ∀ n : ℕ, |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| * max |x| |y| ^ (n - 1) := fun n ↦ by
  rw [mul_comm (n : ℝ)]
  exact _root_.abs_pow_sub_pow_le x y n

/-- Telescoping difference bound for monomials in `ℝ`. -/
lemma abs_monomial_sub_le {σ : Type*} [DecidableEq σ] (mon : σ →₀ ℕ) (u v : σ → ℝ) :
    |mon.prod (fun s k ↦ u s ^ k) - mon.prod (fun s k ↦ v s ^ k)| ≤
      ∑ s ∈ mon.support, (mon s : ℝ) * |u s - v s| * (max |u s| |v s|) ^ (mon s - 1) *
        ∏ t ∈ mon.support.erase s, (max |u t| |v t|) ^ mon t := by
  dsimp only [Finsupp.prod]
  refine (abs_prod_sub_prod_le mon.support (fun s ↦ u s ^ mon s) (fun s ↦ v s ^ mon s)).trans ?_
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have h1 : |u s ^ mon s - v s ^ mon s| ≤
      (mon s : ℝ) * |u s - v s| * (max |u s| |v s|) ^ (mon s - 1) := by
    rw [mul_comm (mon s : ℝ)]
    exact _root_.abs_pow_sub_pow_le (u s) (v s) (mon s)
  have h2 : (∏ t ∈ mon.support.erase s, max |u t ^ mon t| |v t ^ mon t|) ≤
      ∏ t ∈ mon.support.erase s, (max |u t| |v t|) ^ mon t := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)) fun t _ ↦ ?_
    rw [abs_pow, abs_pow]
    exact max_le (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _))
    (by positivity)

/-- Weighted exponent conversion: for `wt l ≤ r`, `0 ≤ α`, and `R ≥ 1`,
`C * R ^ (wt l - α) ≤ (max C 1 * R ^ (1 - α / r)) ^ wt l`. -/
lemma HallGroup.rpow_sub_le_pow_rpow {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (hr : 1 ≤ r) {α R C : ℝ} (hα0 : 0 ≤ α) (hR1 : 1 ≤ R) (l : Fin M.sys.dim) :
    C * R ^ ((M.sys.wt l : ℝ) - α) ≤
      (max C 1 * R ^ (1 - α / (r : ℝ))) ^ M.sys.wt l := by
  have hR_pos : 0 < R := by linarith
  have hw_pos : 1 ≤ M.sys.wt l := M.sys.wt_pos l
  have hw_ne : M.sys.wt l ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_le : C ≤ (max C 1) ^ M.sys.wt l :=
    (le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1) hw_ne)
  have hexp : (M.sys.wt l : ℝ) - α ≤ (M.sys.wt l : ℝ) * (1 - α / (r : ℝ)) := by
    have hw_le : (M.sys.wt l : ℝ) ≤ (r : ℝ) := by exact_mod_cast M.sys.wt_le l
    have hdiv : (M.sys.wt l : ℝ) * (α / (r : ℝ)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ hr_pos]
      nlinarith
    linarith
  have hrpow : R ^ ((M.sys.wt l : ℝ) - α) ≤ (R ^ (1 - α / (r : ℝ))) ^ M.sys.wt l := by
    rw [← Real.rpow_natCast (R ^ (1 - α / (r : ℝ))), ← Real.rpow_mul hR_pos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hR1 hexp
  rw [mul_pow]
  exact mul_le_mul hC_le hrpow (Real.rpow_nonneg hR_pos.le _)
    (pow_nonneg (le_trans zero_le_one (le_max_right C 1)) _)

/-- Helper: weighted-polynomial difference bound when only the right input varies. -/
private lemma aeval_right_diff_bound {ι : Type*} (wt : ι → ℕ)
    (D : ℕ) (P : MvPolynomial (ι ⊕ ι) ℚ)
    (hP : ∀ mon ∈ P.support, monoWeight (Sum.elim wt wt) mon ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : ℝ), 1 ≤ B → ∀ (α : ℝ), 0 ≤ α → α ≤ 1 →
      ∀ (R : ℝ), 1 ≤ R → ∀ (E : ℝ), 0 ≤ E →
      ∀ (z x y : ι → ℝ),
        (∀ i, |z i| ≤ (B * R) ^ wt i) →
        (∀ j, |x j| ≤ (B * R) ^ wt j) →
        (∀ j, |y j| ≤ (B * R) ^ wt j) →
        (∀ j, |x j - y j| ≤ E * R ^ ((wt j : ℝ) - α)) →
        |MvPolynomial.aeval (Sum.elim z x) P - MvPolynomial.aeval (Sum.elim z y) P| ≤
          K * B ^ D * E * R ^ ((D : ℝ) - α) := by
  classical
  let K : ℝ := ∑ mon ∈ P.support, |(P.coeff mon : ℝ)| *
    ∑ s ∈ mon.support, (mon s : ℝ)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  refine ⟨K, hK_nn, fun B hB α hα0 hα1 R hR E hE z x y hz hx hy hdiff ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hB_pos : 0 < B := by linarith
  have hBR1 : 1 ≤ B * R := one_le_mul_of_one_le_of_one_le hB hR
  rw [MvPolynomial.as_sum P, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ mon ∈ P.support,
      |(MvPolynomial.aeval (Sum.elim z x)) (MvPolynomial.monomial mon (P.coeff mon)) -
        (MvPolynomial.aeval (Sum.elim z y)) (MvPolynomial.monomial mon (P.coeff mon))| ≤
      |(P.coeff mon : ℝ)| * (∑ s ∈ mon.support, (mon s : ℝ)) *
        B ^ D * E * R ^ ((D : ℝ) - α) := by
    intro mon hmon
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    have hrc : (algebraMap ℚ ℝ) (P.coeff mon) = (P.coeff mon : ℝ) := rfl
    rw [hrc, ← mul_sub, abs_mul]
    have hD_mon : monoWeight (Sum.elim wt wt) mon ≤ D := hP mon hmon
    have hmon_bd : |mon.prod (fun s k ↦ Sum.elim z x s ^ k) -
        mon.prod (fun s k ↦ Sum.elim z y s ^ k)| ≤
        (∑ s ∈ mon.support, (mon s : ℝ)) * B ^ D * E * R ^ ((D : ℝ) - α) := by
      refine (abs_monomial_sub_le mon (Sum.elim z x) (Sum.elim z y)).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hmax_bd : ∀ t : ι ⊕ ι,
          max |Sum.elim z x t| |Sum.elim z y t| ≤ (B * R) ^ Sum.elim wt wt t := by
        rintro (i | j)
        · simp only [Sum.elim_inl, max_self]; exact hz i
        · simp only [Sum.elim_inr]; exact max_le (hx j) (hy j)
      cases s with
      | inl i =>
        simp only [Sum.elim_inl, sub_self, abs_zero, mul_zero, zero_mul]
        positivity
      | inr j =>
        simp only [Sum.elim_inr]
        have hs_pos : 1 ≤ mon (Sum.inr j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
        have hwt_le_mon : wt j ≤ monoWeight (Sum.elim wt wt) mon := by
          dsimp only [monoWeight_def, Finsupp.sum]
          have hmem : Sum.inr j ∈ mon.support := hs
          calc wt j = 1 * Sum.elim wt wt (Sum.inr j) := by simp
            _ ≤ mon (Sum.inr j) * Sum.elim wt wt (Sum.inr j) :=
                Nat.mul_le_mul_right _ hs_pos
            _ ≤ ∑ t ∈ mon.support, mon t * Sum.elim wt wt t :=
                Finset.single_le_sum (f := fun t ↦ mon t * Sum.elim wt wt t)
                  (fun _ _ ↦ Nat.zero_le _) hmem
        have hrem_exp : (mon (Sum.inr j) - 1) * wt j +
            ∑ t ∈ mon.support.erase (Sum.inr j), mon t * Sum.elim wt wt t =
            monoWeight (Sum.elim wt wt) mon - wt j := by
          dsimp only [monoWeight_def, Finsupp.sum]
          have hsum := Finset.add_sum_erase mon.support (fun t ↦ mon t * Sum.elim wt wt t) hs
          have hsub : mon (Sum.inr j) * wt j = wt j + (mon (Sum.inr j) - 1) * wt j := by
            conv_lhs => rw [show mon (Sum.inr j) = (mon (Sum.inr j) - 1) + 1 by omega]
            rw [add_mul, one_mul, add_comm]
          simp only [Sum.elim_inr] at hsum
          omega
        have hfac1 : (max |x j| |y j|) ^ (mon (Sum.inr j) - 1) ≤
            (B * R) ^ ((mon (Sum.inr j) - 1) * wt j) := by
          rw [pow_mul']
          exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
            (hmax_bd (Sum.inr j)) _
        have hfac2 : (∏ t ∈ mon.support.erase (Sum.inr j),
            (max |Sum.elim z x t| |Sum.elim z y t|) ^ mon t) ≤
            (B * R) ^ (∑ t ∈ mon.support.erase (Sum.inr j), mon t * Sum.elim wt wt t) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod₀
            (fun _ _ ↦ pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) fun t _ ↦ ?_
          rw [pow_mul']
          exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (hmax_bd t) _
        have hprod_fac : (max |x j| |y j|) ^ (mon (Sum.inr j) - 1) *
            (∏ t ∈ mon.support.erase (Sum.inr j),
              (max |Sum.elim z x t| |Sum.elim z y t|) ^ mon t) ≤
            (B * R) ^ (monoWeight (Sum.elim wt wt) mon - wt j) := by
          rw [← hrem_exp, pow_add]
          exact mul_le_mul hfac1 hfac2
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
              (le_trans (abs_nonneg _) (le_max_left _ _)) _)
            (pow_nonneg (by positivity) _)
        have hB_le : B ^ (monoWeight (Sum.elim wt wt) mon - wt j) ≤ B ^ D :=
          pow_le_pow_right₀ hB (le_trans (Nat.sub_le _ _) hD_mon)
        have hR_combine : R ^ ((wt j : ℝ) - α) *
            R ^ (monoWeight (Sum.elim wt wt) mon - wt j) ≤ R ^ ((D : ℝ) - α) := by
          rw [← Real.rpow_natCast R (monoWeight (Sum.elim wt wt) mon - wt j),
            ← Real.rpow_add hR_pos, Nat.cast_sub hwt_le_mon]
          refine Real.rpow_le_rpow_of_exponent_le hR ?_
          have hD_r : (monoWeight (Sum.elim wt wt) mon : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_mon
          linarith
        calc (mon (Sum.inr j) : ℝ) * |x j - y j| * (max |x j| |y j|) ^ (mon (Sum.inr j) - 1) *
              ∏ t ∈ mon.support.erase (Sum.inr j), (max |Sum.elim z x t| |Sum.elim z y t|) ^ mon t
            = (mon (Sum.inr j) : ℝ) * |x j - y j| *
                ((max |x j| |y j|) ^ (mon (Sum.inr j) - 1) *
                  ∏ t ∈ mon.support.erase (Sum.inr j),
                    (max |Sum.elim z x t| |Sum.elim z y t|) ^ mon t) := by ring
          _ ≤ (mon (Sum.inr j) : ℝ) * (E * R ^ ((wt j : ℝ) - α)) *
                (B * R) ^ (monoWeight (Sum.elim wt wt) mon - wt j) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hdiff j) (Nat.cast_nonneg _))
                hprod_fac (mul_nonneg (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                  (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                    (le_trans (abs_nonneg _) (le_max_left _ _)) _))
                (by positivity)
          _ = (mon (Sum.inr j) : ℝ) * B ^ (monoWeight (Sum.elim wt wt) mon - wt j) * E *
                (R ^ ((wt j : ℝ) - α) * R ^ (monoWeight (Sum.elim wt wt) mon - wt j)) := by
              rw [mul_pow]; ring
          _ ≤ (mon (Sum.inr j) : ℝ) * B ^ D * E * R ^ ((D : ℝ) - α) := by
              have h1 : (mon (Sum.inr j) : ℝ) * B ^ (monoWeight (Sum.elim wt wt) mon - wt j) * E ≤
                  (mon (Sum.inr j) : ℝ) * B ^ D * E :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)) hE
              exact mul_le_mul h1 hR_combine (by positivity) (by positivity)
    calc |(P.coeff mon : ℝ)| * |mon.prod (fun s k ↦ Sum.elim z x s ^ k) -
            mon.prod (fun s k ↦ Sum.elim z y s ^ k)|
        ≤ |(P.coeff mon : ℝ)| *
            ((∑ s ∈ mon.support, (mon s : ℝ)) * B ^ D * E * R ^ ((D : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left hmon_bd (abs_nonneg _)
      _ = |(P.coeff mon : ℝ)| * (∑ s ∈ mon.support, (mon s : ℝ)) *
            B ^ D * E * R ^ ((D : ℝ) - α) := by ring
  calc ∑ mon ∈ P.support,
        |(MvPolynomial.aeval (Sum.elim z x)) (MvPolynomial.monomial mon (P.coeff mon)) -
          (MvPolynomial.aeval (Sum.elim z y)) (MvPolynomial.monomial mon (P.coeff mon))|
      ≤ ∑ mon ∈ P.support, |(P.coeff mon : ℝ)| * (∑ s ∈ mon.support, (mon s : ℝ)) *
          B ^ D * E * R ^ ((D : ℝ) - α) := Finset.sum_le_sum hterm
    _ = K * B ^ D * E * R ^ ((D : ℝ) - α) := by
        dsimp only [K]; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- Weighted-coordinate error bound for `M.carnotMul (M.carnotInv y) x`:
if `|x l|, |y l| ≤ A * R ^ wt l` and `|x l - y l| ≤ E * R ^ (wt l - α)` (`0 ≤ α ≤ 1`, `R ≥ 1`),
then `|M.carnotMul (M.carnotInv y) x l| ≤ C * E * R ^ (wt l - α)`. -/
lemma HallGroup.carnotMul_inv_diff_bound {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    {A : ℝ} (hA1 : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (R : ℝ), 1 ≤ R → ∀ (E : ℝ), 0 ≤ E →
      ∀ (x y : Fin M.sys.dim → ℝ),
        (∀ l, |x l| ≤ A * R ^ M.sys.wt l) →
        (∀ l, |y l| ≤ A * R ^ M.sys.wt l) →
        (∀ l, |x l - y l| ≤ E * R ^ ((M.sys.wt l : ℝ) - α)) →
        ∀ l, |M.carnotMul (M.carnotInv y) x l| ≤ C * E * R ^ ((M.sys.wt l : ℝ) - α) := by
  obtain ⟨C_inv, hC_inv1, hC_inv⟩ := M.carnotInv_box_bound
  have hB1 : 1 ≤ C_inv * A := one_le_mul_of_one_le_of_one_le hC_inv1 hA1
  have hK_ex : ∀ l : Fin M.sys.dim, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (R : ℝ), 1 ≤ R → ∀ (E : ℝ), 0 ≤ E →
      ∀ (z x y : Fin M.sys.dim → ℝ),
        (∀ i, |z i| ≤ (C_inv * A * R) ^ M.sys.wt i) →
        (∀ j, |x j| ≤ (C_inv * A * R) ^ M.sys.wt j) →
        (∀ j, |y j| ≤ (C_inv * A * R) ^ M.sys.wt j) →
        (∀ j, |x j - y j| ≤ E * R ^ ((M.sys.wt j : ℝ) - α)) →
        |MvPolynomial.aeval (Sum.elim z x) (M.carnotPoly l) -
          MvPolynomial.aeval (Sum.elim z y) (M.carnotPoly l)| ≤
          K * E * R ^ ((M.sys.wt l : ℝ) - α) := fun l ↦ by
    have hP : ∀ mon ∈ (M.carnotPoly l).support,
        monoWeight (Sum.elim M.sys.wt M.sys.wt) mon ≤ M.sys.wt l := fun mon hmon ↦
      (support_topWeightedPart_subset (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
        (M.polyMul l) mon hmon).2.le
    obtain ⟨K₀, hK₀_nn, hK₀⟩ := aeval_right_diff_bound M.sys.wt (M.sys.wt l) (M.carnotPoly l) hP
    exact ⟨K₀ * (C_inv * A) ^ M.sys.wt l, mul_nonneg hK₀_nn (pow_nonneg (by positivity) _),
      fun α hα0 hα1 R hR E hE z x y hz hx hy hdiff ↦ by
        have h := hK₀ (C_inv * A) hB1 α hα0 hα1 R hR E hE z x y hz hx hy hdiff
        linarith⟩
  choose K hK_nn hK using hK_ex
  let C : ℝ := 1 + ∑ l : Fin M.sys.dim, K l
  have hC1 : 1 ≤ C := by
    dsimp only [C]; linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ hK_nn l]
  refine ⟨C, hC1, fun α hα0 hα1 R hR E hE x y hx hy hdiff l ↦ ?_⟩
  have hR_nn : 0 ≤ R := by linarith
  have hbox_xy : ∀ u : Fin M.sys.dim → ℝ, (∀ j, |u j| ≤ A * R ^ M.sys.wt j) →
      ∀ j, |u j| ≤ (A * R) ^ M.sys.wt j := fun u hu j ↦ by
    have hw_ne : M.sys.wt j ≠ 0 := by have := M.sys.wt_pos j; omega
    calc |u j| ≤ A * R ^ M.sys.wt j := hu j
      _ ≤ A ^ M.sys.wt j * R ^ M.sys.wt j :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA1 hw_ne) (pow_nonneg hR_nn _)
      _ = (A * R) ^ M.sys.wt j := (mul_pow A R _).symm
  have hz_bd : ∀ i, |M.carnotInv y i| ≤ (C_inv * A * R) ^ M.sys.wt i := fun i ↦ by
    have h1 := hC_inv (A * R) (by positivity) y (hbox_xy y hy) i
    have hw_ne : M.sys.wt i ≠ 0 := by have := M.sys.wt_pos i; omega
    calc |M.carnotInv y i| ≤ C_inv * (A * R) ^ M.sys.wt i := h1
      _ ≤ C_inv ^ M.sys.wt i * (A * R) ^ M.sys.wt i :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC_inv1 hw_ne) (pow_nonneg (by positivity) _)
      _ = (C_inv * A * R) ^ M.sys.wt i := by rw [← mul_pow]; ring_nf
  have hAR_le : A * R ≤ C_inv * A * R :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC_inv1) hR_nn
  have hx_bd : ∀ j, |x j| ≤ (C_inv * A * R) ^ M.sys.wt j := fun j ↦
    (hbox_xy x hx j).trans (pow_le_pow_left₀ (by positivity) hAR_le _)
  have hy_bd : ∀ j, |y j| ≤ (C_inv * A * R) ^ M.sys.wt j := fun j ↦
    (hbox_xy y hy j).trans (pow_le_pow_left₀ (by positivity) hAR_le _)
  have hzero : M.carnotMul (M.carnotInv y) y l = 0 := congrFun (M.inv_carnotMul y) l
  rw [← sub_zero (M.carnotMul (M.carnotInv y) x l), ← hzero]
  have h1 := hK l α hα0 hα1 R hR E hE (M.carnotInv y) x y hz_bd hx_bd hy_bd hdiff
  have hK_le : K l ≤ C := by
    dsimp only [C]
    linarith [Finset.single_le_sum (f := K) (fun j _ ↦ hK_nn j) (Finset.mem_univ l)]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK_le hE) (Real.rpow_nonneg hR_nn _))

/-- Weighted-coordinate error bound for `M.mulReal (M.invReal y) x`:
if `|x l|, |y l| ≤ A * R ^ wt l` and `|x l - y l| ≤ E * R ^ (wt l - α)` (`0 ≤ α ≤ 1`, `R ≥ 1`),
then `|M.mulReal (M.invReal y) x l| ≤ C * E * R ^ (wt l - α)`. -/
lemma HallGroup.mulReal_inv_diff_bound {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    {A : ℝ} (hA1 : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (R : ℝ), 1 ≤ R → ∀ (E : ℝ), 0 ≤ E →
      ∀ (x y : Fin M.sys.dim → ℝ),
        (∀ l, |x l| ≤ A * R ^ M.sys.wt l) →
        (∀ l, |y l| ≤ A * R ^ M.sys.wt l) →
        (∀ l, |x l - y l| ≤ E * R ^ ((M.sys.wt l : ℝ) - α)) →
        ∀ l, |M.mulReal (M.invReal y) x l| ≤ C * E * R ^ ((M.sys.wt l : ℝ) - α) := by
  obtain ⟨C_inv, hC_inv1, hC_inv⟩ := M.invReal_box_bound
  have hB1 : 1 ≤ C_inv * A := one_le_mul_of_one_le_of_one_le hC_inv1 hA1
  have hK_ex : ∀ l : Fin M.sys.dim, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (R : ℝ), 1 ≤ R → ∀ (E : ℝ), 0 ≤ E →
      ∀ (z x y : Fin M.sys.dim → ℝ),
        (∀ i, |z i| ≤ (C_inv * A * R) ^ M.sys.wt i) →
        (∀ j, |x j| ≤ (C_inv * A * R) ^ M.sys.wt j) →
        (∀ j, |y j| ≤ (C_inv * A * R) ^ M.sys.wt j) →
        (∀ j, |x j - y j| ≤ E * R ^ ((M.sys.wt j : ℝ) - α)) →
        |MvPolynomial.aeval (Sum.elim z x) (M.polyMul l) -
          MvPolynomial.aeval (Sum.elim z y) (M.polyMul l)| ≤
          K * E * R ^ ((M.sys.wt l : ℝ) - α) := fun l ↦ by
    obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
      aeval_right_diff_bound M.sys.wt (M.sys.wt l) (M.polyMul l) (M.polyMul_wdeg l)
    exact ⟨K₀ * (C_inv * A) ^ M.sys.wt l, mul_nonneg hK₀_nn (pow_nonneg (by positivity) _),
      fun α hα0 hα1 R hR E hE z x y hz hx hy hdiff ↦ by
        have h := hK₀ (C_inv * A) hB1 α hα0 hα1 R hR E hE z x y hz hx hy hdiff
        linarith⟩
  choose K hK_nn hK using hK_ex
  let C : ℝ := 1 + ∑ l : Fin M.sys.dim, K l
  have hC1 : 1 ≤ C := by
    dsimp only [C]; linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ hK_nn l]
  refine ⟨C, hC1, fun α hα0 hα1 R hR E hE x y hx hy hdiff l ↦ ?_⟩
  have hR_nn : 0 ≤ R := by linarith
  have hAR1 : 1 ≤ A * R := one_le_mul_of_one_le_of_one_le hA1 hR
  have hbox_xy : ∀ u : Fin M.sys.dim → ℝ, (∀ j, |u j| ≤ A * R ^ M.sys.wt j) →
      ∀ j, |u j| ≤ (A * R) ^ M.sys.wt j := fun u hu j ↦ by
    have hw_ne : M.sys.wt j ≠ 0 := by have := M.sys.wt_pos j; omega
    calc |u j| ≤ A * R ^ M.sys.wt j := hu j
      _ ≤ A ^ M.sys.wt j * R ^ M.sys.wt j :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA1 hw_ne) (pow_nonneg hR_nn _)
      _ = (A * R) ^ M.sys.wt j := (mul_pow A R _).symm
  have hz_bd : ∀ i, |M.invReal y i| ≤ (C_inv * A * R) ^ M.sys.wt i := fun i ↦ by
    have h1 := hC_inv (A * R) hAR1 y (hbox_xy y hy) i
    have hw_ne : M.sys.wt i ≠ 0 := by have := M.sys.wt_pos i; omega
    calc |M.invReal y i| ≤ C_inv * (A * R) ^ M.sys.wt i := h1
      _ ≤ C_inv ^ M.sys.wt i * (A * R) ^ M.sys.wt i :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC_inv1 hw_ne) (pow_nonneg (by positivity) _)
      _ = (C_inv * A * R) ^ M.sys.wt i := by rw [← mul_pow]; ring_nf
  have hAR_le : A * R ≤ C_inv * A * R :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC_inv1) hR_nn
  have hx_bd : ∀ j, |x j| ≤ (C_inv * A * R) ^ M.sys.wt j := fun j ↦
    (hbox_xy x hx j).trans (pow_le_pow_left₀ (by positivity) hAR_le _)
  have hy_bd : ∀ j, |y j| ≤ (C_inv * A * R) ^ M.sys.wt j := fun j ↦
    (hbox_xy y hy j).trans (pow_le_pow_left₀ (by positivity) hAR_le _)
  have hzero : M.mulReal (M.invReal y) y l = 0 := congrFun (M.inv_mulReal y) l
  rw [← sub_zero (M.mulReal (M.invReal y) x l), ← hzero]
  have h1 := hK l α hα0 hα1 R hR E hE (M.invReal y) x y hz_bd hx_bd hy_bd hdiff
  have hK_le : K l ≤ C := by
    dsimp only [C]
    linarith [Finset.single_le_sum (f := K) (fun j _ ↦ hK_nn j) (Finset.mem_univ l)]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK_le hE) (Real.rpow_nonneg hR_nn _))

end TelescopingBounds

section DiscreteVsCarnot

private lemma sum_map_natCast (l : List ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).sum = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private lemma powPoly_coeff_zero {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (g : G) (l : Fin M.sys.dim) : (M.powPoly g l).coeff 0 = 0 := by
  have h0 := M.powPoly_eval g 0 l
  simp only [Int.cast_zero, zpow_zero] at h0
  have h1r : (M.sys.evalProd.symm 1 l : ℝ) = 0 := congrFun M.coordReal_one l
  have h1z : M.sys.evalProd.symm 1 l = 0 := by exact_mod_cast h1r
  rw [h1z, Int.cast_zero] at h0
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h0

private lemma coordReal_pow_eq_sum {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (g : G) (m : ℕ) (l : Fin M.sys.dim) :
    M.coordReal (g ^ m) l =
      ∑ d ∈ Finset.Ico 1 (M.sys.wt l + 1), ((M.powPoly g l).coeff d : ℝ) * (m : ℝ) ^ d := by
  have hev : (M.powPoly g l).eval (m : ℚ) = (M.sys.evalProd.symm (g ^ m) l : ℚ) := by
    simpa only [zpow_natCast, Int.cast_natCast] using M.powPoly_eval g (m : ℤ) l
  have hcast : M.coordReal (g ^ m) l = (((M.powPoly g l).eval (m : ℚ) : ℚ) : ℝ) := by
    rw [hev]; simp [HallGroup.coordReal_def]
  rw [hcast, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (M.powPoly_deg g l))]
  push_cast
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), powPoly_coeff_zero M g l]
  simp

private lemma coordReal_pow_sub_carnotRay_eq {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (g : G) (m : ℕ) (l : Fin M.sys.dim) :
    M.coordReal (g ^ m) l - M.carnotRay g (m : ℝ) l =
      ∑ d ∈ Finset.Ico 1 (M.sys.wt l), ((M.powPoly g l).coeff d : ℝ) * (m : ℝ) ^ d := by
  rw [coordReal_pow_eq_sum M g m l, HallGroup.carnotRay_def]
  have hsplit : Finset.Ico 1 (M.sys.wt l + 1) =
      insert (M.sys.wt l) (Finset.Ico 1 (M.sys.wt l)) := by
    ext d; simp only [Finset.mem_Ico, Finset.mem_insert]
    have := M.sys.wt_pos l; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  ring

private lemma coordReal_pow_bound_mul {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    {k : ℕ} (s : Fin k → G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : Fin k) (m : ℕ) (T : ℝ), (m : ℝ) ≤ T → 0 ≤ T →
      ∀ l : Fin M.sys.dim,
        |M.coordReal (s i ^ m) l| ≤ C * (m : ℝ) * (T + 1) ^ (M.sys.wt l - 1) ∧
        (2 ≤ M.sys.wt l →
          |M.coordReal (s i ^ m) l - M.carnotRay (s i) (m : ℝ) l| ≤
            C * (m : ℝ) * (T + 1) ^ (M.sys.wt l - 2)) := by
  let C : ℝ := 1 + ∑ i : Fin k, ∑ l : Fin M.sys.dim,
    ∑ d ∈ Finset.range (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)|
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    have hnn : 0 ≤ ∑ i : Fin k, ∑ l : Fin M.sys.dim,
        ∑ d ∈ Finset.range (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨C, hC1, fun i m T hmT hT l ↦ ?_⟩
  have hsum_le :
      (∑ d ∈ Finset.range (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)|) ≤ C := by
    dsimp only [C]
    have h1 : (∑ d ∈ Finset.range (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)|) ≤
        ∑ l' : Fin M.sys.dim, ∑ d ∈ Finset.range (M.sys.wt l' + 1),
          |((M.powPoly (s i) l').coeff d : ℝ)| :=
      Finset.single_le_sum
        (f := fun l' ↦ ∑ d ∈ Finset.range (M.sys.wt l' + 1),
          |((M.powPoly (s i) l').coeff d : ℝ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have h2 : (∑ l' : Fin M.sys.dim, ∑ d ∈ Finset.range (M.sys.wt l' + 1),
          |((M.powPoly (s i) l').coeff d : ℝ)|) ≤
        ∑ i' : Fin k, ∑ l' : Fin M.sys.dim, ∑ d ∈ Finset.range (M.sys.wt l' + 1),
          |((M.powPoly (s i') l').coeff d : ℝ)| :=
      Finset.single_le_sum
        (f := fun i' ↦ ∑ l' : Fin M.sys.dim,
          ∑ d ∈ Finset.range (M.sys.wt l' + 1), |((M.powPoly (s i') l').coeff d : ℝ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  have hm_le_T1 : (m : ℝ) ≤ T + 1 := by linarith
  have hT1 : 1 ≤ T + 1 := by linarith
  have habs_m : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
  constructor
  · rw [coordReal_pow_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ d ∈ Finset.Ico 1 (M.sys.wt l + 1),
          |((M.powPoly (s i) l).coeff d : ℝ) * (m : ℝ) ^ d|) ≤
        (∑ d ∈ Finset.Ico 1 (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)|) *
          ((m : ℝ) * (T + 1) ^ (M.sys.wt l - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_Ico] at hd
      rw [abs_mul, abs_pow, habs_m]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      conv_lhs => rw [← Nat.sub_add_cancel hd.1, pow_succ']
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_T1 _).trans
          (pow_le_pow_right₀ hT1 (by omega))) (Nat.cast_nonneg m)
    have hsub : Finset.Ico 1 (M.sys.wt l + 1) ⊆ Finset.range (M.sys.wt l + 1) := by
      intro d hd; rw [Finset.mem_Ico] at hd; exact Finset.mem_range.mpr hd.2
    have h2 : (∑ d ∈ Finset.Ico 1 (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)|) ≤ C :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans hsum_le
    calc ∑ d ∈ Finset.Ico 1 (M.sys.wt l + 1),
          |((M.powPoly (s i) l).coeff d : ℝ) * (m : ℝ) ^ d|
        ≤ (∑ d ∈ Finset.Ico 1 (M.sys.wt l + 1), |((M.powPoly (s i) l).coeff d : ℝ)|) *
            ((m : ℝ) * (T + 1) ^ (M.sys.wt l - 1)) := h1
      _ ≤ C * ((m : ℝ) * (T + 1) ^ (M.sys.wt l - 1)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C * (m : ℝ) * (T + 1) ^ (M.sys.wt l - 1) := by ring
  · intro hw2
    rw [coordReal_pow_sub_carnotRay_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ d ∈ Finset.Ico 1 (M.sys.wt l),
          |((M.powPoly (s i) l).coeff d : ℝ) * (m : ℝ) ^ d|) ≤
        (∑ d ∈ Finset.Ico 1 (M.sys.wt l), |((M.powPoly (s i) l).coeff d : ℝ)|) *
          ((m : ℝ) * (T + 1) ^ (M.sys.wt l - 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_Ico] at hd
      rw [abs_mul, abs_pow, habs_m]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      conv_lhs => rw [← Nat.sub_add_cancel hd.1, pow_succ']
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_T1 _).trans
          (pow_le_pow_right₀ hT1 (by omega))) (Nat.cast_nonneg m)
    have hsub : Finset.Ico 1 (M.sys.wt l) ⊆ Finset.range (M.sys.wt l + 1) := by
      intro d hd; rw [Finset.mem_Ico] at hd; exact Finset.mem_range.mpr (by omega)
    have h2 : (∑ d ∈ Finset.Ico 1 (M.sys.wt l), |((M.powPoly (s i) l).coeff d : ℝ)|) ≤ C :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans hsum_le
    calc ∑ d ∈ Finset.Ico 1 (M.sys.wt l),
          |((M.powPoly (s i) l).coeff d : ℝ) * (m : ℝ) ^ d|
        ≤ (∑ d ∈ Finset.Ico 1 (M.sys.wt l), |((M.powPoly (s i) l).coeff d : ℝ)|) *
            ((m : ℝ) * (T + 1) ^ (M.sys.wt l - 2)) := h1
      _ ≤ C * ((m : ℝ) * (T + 1) ^ (M.sys.wt l - 2)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C * (m : ℝ) * (T + 1) ^ (M.sys.wt l - 2) := by ring

private lemma list_pow_mem_wordBall {G : Type*} [Group G] [DecidableEq G] {k : ℕ}
    (s : Fin k → G) (L : List (Fin k × ℕ)) :
    (L.map fun p ↦ (s p.1) ^ p.2).prod ∈
      Group.wordBall (Finset.univ.image s) (L.map Prod.snd).sum := by
  let S := Finset.univ.image s
  have hmem_one : ∀ i : Fin k, s i ∈ Group.wordBall S 1 := fun i ↦ by
    rw [Group.wordBall_one]
    exact Group.mem_symmUnitFinset_iff.mpr (Or.inl (Finset.mem_image_of_mem s (Finset.mem_univ i)))
  have hpow : ∀ (i : Fin k) (m : ℕ), s i ^ m ∈ Group.wordBall S m := by
    intro i m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, Group.wordBall_add]
      exact Finset.mul_mem_mul ihm (hmem_one i)
  induction L with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Group.wordBall_add]
    exact Finset.mul_mem_mul (hpow p.1 p.2) ih

/-- Exact equality on weight-1 coordinates between discrete products of generator powers and
their continuous Carnot products. -/
lemma HallGroup.coordReal_eq_evalCarnot_of_wt_one {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    {k : ℕ} (s : Fin k → G) (L : List (Fin k × ℕ)) (l : Fin M.sys.dim) (hl : M.sys.wt l = 1) :
    M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod) l =
      M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) l := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, HallGroup.evalCarnot_nil, M.coordReal_one]
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, HallGroup.evalCarnot_cons]
    rw [M.coordReal_mul, M.carnotMul_wt_one l hl]
    have hmul1 : M.mulReal (M.coordReal (s p.1 ^ p.2))
        (M.coordReal (rest.map fun q ↦ s q.1 ^ q.2).prod) l =
        M.coordReal (s p.1 ^ p.2) l + M.coordReal (rest.map fun q ↦ s q.1 ^ q.2).prod l := by
      dsimp only [HallGroup.mulReal_def]
      rw [M.polyMul_wt_one l hl, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp
    have hpow1 : M.coordReal (s p.1 ^ p.2) l = M.carnotRay (s p.1) (p.2 : ℝ) l := by
      have hsub := coordReal_pow_sub_carnotRay_eq M (s p.1) p.2 l
      rw [hl] at hsub
      simp only [Finset.Ico_self, Finset.sum_empty] at hsub
      linarith
    rw [hmul1, hpow1, ih]

/-- **Unified Discrete-vs-Carnot Comparison**: for any list `L : List (Fin k × ℕ)` of generator
powers with total exponent sum `T = (L.map Prod.snd).sum`, the discrete Mal'cev coordinates of
`∏ s_{i_a}^{m_a}` and the continuous Carnot coordinates of `evalCarnot s [(i_a, m_a)]` differ by
at most `C * (T + 1) ^ (wt l - 1)` in every coordinate `l`. -/
theorem HallGroup.coordReal_sub_evalCarnot_le {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    {k : ℕ} (s : Fin k → G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : List (Fin k × ℕ)) (l : Fin M.sys.dim),
      |M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod) l -
        M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) l| ≤
        C * (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l - 1) := by
  classical
  let S := Finset.univ.image s
  obtain ⟨A_wb, hA_wb1, hA_wb⟩ := M.wordBall_coord_bound S
  obtain ⟨C_ev, hC_ev1, hC_ev⟩ := M.evalCarnot_coord_bound s
  obtain ⟨C_pow, hC_pow1, hC_pow⟩ := coordReal_pow_bound_mul M s
  let B₀ : ℝ := max (max A_wb C_ev) C_pow
  have hB₀1 : 1 ≤ B₀ := le_trans hC_pow1 (le_max_right _ _)
  have hdisc_box : ∀ (L : List (Fin k × ℕ)) (j : Fin M.sys.dim),
      |M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod) j| ≤
        (B₀ * (((L.map Prod.snd).sum : ℝ) + 1)) ^ M.sys.wt j := fun L j ↦ by
    have hwb := list_pow_mem_wordBall s L
    have h1 := hA_wb (L.map Prod.snd).sum _ hwb j
    have hle : A_wb * ((L.map Prod.snd).sum : ℝ) ≤ B₀ * (((L.map Prod.snd).sum : ℝ) + 1) := by
      have hA_le : A_wb ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hT_nn : (0 : ℝ) ≤ (L.map Prod.snd).sum := Nat.cast_nonneg _
      nlinarith
    exact h1.trans (pow_le_pow_left₀ (by positivity) hle _)
  have hcar_box : ∀ (L : List (Fin k × ℕ)) (j : Fin M.sys.dim),
      |M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) j| ≤
        (B₀ * (((L.map Prod.snd).sum : ℝ) + 1)) ^ M.sys.wt j := fun L j ↦ by
    have hnn : ∀ p ∈ L.map fun p ↦ (p.1, (p.2 : ℝ)), (0 : ℝ) ≤ p.2 := by
      rintro _ hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact Nat.cast_nonneg _
    have hcost : contCost (L.map fun p ↦ (p.1, (p.2 : ℝ))) = ((L.map Prod.snd).sum : ℝ) := by
      dsimp only [contCost_def]; rw [List.map_map]
      have : List.map (Prod.snd ∘ fun p : Fin k × ℕ ↦ (p.1, (p.2 : ℝ))) L =
          (L.map Prod.snd).map (Nat.cast : ℕ → ℝ) := by rw [List.map_map]; rfl
      rw [this, sum_map_natCast]
    have h1 := hC_ev (L.map fun p ↦ (p.1, (p.2 : ℝ))) hnn j
    rw [hcost] at h1
    have hw_ne : M.sys.wt j ≠ 0 := by have := M.sys.wt_pos j; omega
    have hC_le : C_ev ≤ B₀ ^ M.sys.wt j :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans (le_self_pow₀ hB₀1 hw_ne)
    calc |M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) j|
        ≤ C_ev * ((L.map Prod.snd).sum : ℝ) ^ M.sys.wt j := h1
      _ ≤ B₀ ^ M.sys.wt j * (((L.map Prod.snd).sum : ℝ) + 1) ^ M.sys.wt j :=
          mul_le_mul hC_le (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by positivity) _)
      _ = (B₀ * (((L.map Prod.snd).sum : ℝ) + 1)) ^ M.sys.wt j := (mul_pow _ _ _).symm
  have hray_box : ∀ (i : Fin k) (m : ℕ) (T : ℝ), (m : ℝ) ≤ T → 0 ≤ T →
      ∀ j : Fin M.sys.dim, |M.carnotRay (s i) (m : ℝ) j| ≤
        B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt j - 1) := fun i m T hmT hT j ↦ by
    have h1 := hC_ev [(i, (m : ℝ))] (by simp) j
    have hcost : contCost [(i, (m : ℝ))] = (m : ℝ) := by simp [contCost_def]
    have hev : M.evalCarnot s [(i, (m : ℝ))] = M.carnotRay (s i) (m : ℝ) := by
      simp [M.carnotMul_zero]
    rw [hcost, hev] at h1
    have hw1 : 1 ≤ M.sys.wt j := M.sys.wt_pos j
    have hpow_le : (m : ℝ) ^ M.sys.wt j ≤ (m : ℝ) * (T + 1) ^ (M.sys.wt j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hw1, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) _) (Nat.cast_nonneg m)
    have hC_le : C_ev ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    calc |M.carnotRay (s i) (m : ℝ) j| ≤ C_ev * (m : ℝ) ^ M.sys.wt j := h1
      _ ≤ B₀ * ((m : ℝ) * (T + 1) ^ (M.sys.wt j - 1)) :=
          mul_le_mul hC_le hpow_le (pow_nonneg (Nat.cast_nonneg m) _) (by positivity)
      _ = B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt j - 1) := by ring
  -- Strong induction on coordinate index `n ≤ M.sys.dim`.
  have hind : ∀ n : ℕ, n ≤ M.sys.dim → ∃ C_n : ℝ, 1 ≤ C_n ∧
      ∀ (L : List (Fin k × ℕ)) (l : Fin M.sys.dim), l.val < n →
        |M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod) l -
          M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) l| ≤
          C_n * (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l - 1) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨1, le_rfl, fun _ l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨C₀, hC₀1, hih⟩ := ih (Nat.le_of_succ_le hn)
      let l₀ : Fin M.sys.dim := ⟨n, hn⟩
      by_cases hw1 : M.sys.wt l₀ = 1
      · refine ⟨C₀, hC₀1, fun L l hl ↦ ?_⟩
        by_cases hlt : l.val < n
        · exact hih L l hlt
        · have heq : l = l₀ := Fin.ext (by dsimp only [l₀]; omega)
          subst heq
          rw [M.coordReal_eq_evalCarnot_of_wt_one s L l₀ hw1, sub_self, abs_zero]
          positivity
      · have hw2 : 2 ≤ M.sys.wt l₀ := by have := M.sys.wt_pos l₀; omega
        let R_l := M.polyMul l₀ - M.carnotPoly l₀
        let Q_C := M.carnotPoly l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
        -- Remainder `R_l` has weight `≤ wt l₀ - 1`, lower-triangular, with a left variable.
        have hRl_prop : ∀ mon ∈ R_l.support,
            monoWeight (Sum.elim M.sys.wt M.sys.wt) mon ≤ M.sys.wt l₀ - 1 ∧
            (∃ i : Fin M.sys.dim, 0 < mon (Sum.inl i)) := fun mon hmon ↦ by
          have hne : R_l.coeff mon ≠ 0 := MvPolynomial.mem_support_iff.mp hmon
          dsimp only [R_l] at hne
          rw [AddMonoidAlgebra.coeff_sub, sub_apply, HallGroup.carnotPoly_def,
            coeff_topWeightedPart] at hne
          have hneq_wt : monoWeight (Sum.elim M.sys.wt M.sys.wt) mon ≠ M.sys.wt l₀ := by
            intro heq; simp [heq] at hne
          have hpm_ne : (M.polyMul l₀).coeff mon ≠ 0 := by
            simp only [hneq_wt, ↓reduceIte, sub_zero] at hne; exact hne
          have hle_wt : monoWeight (Sum.elim M.sys.wt M.sys.wt) mon ≤ M.sys.wt l₀ :=
            M.polyMul_wdeg l₀ mon (MvPolynomial.mem_support_iff.mpr hpm_ne)
          have hnot_inl : mon ≠ Finsupp.single (Sum.inl l₀) 1 := by
            intro h; subst h; apply hneq_wt
            simp [monoWeight_def]
          have hnot_inr : mon ≠ Finsupp.single (Sum.inr l₀) 1 := by
            intro h; subst h; apply hneq_wt
            simp [monoWeight_def]
          have hmem_tri : mon ∈ (M.polyMul l₀ - MvPolynomial.X (Sum.inl l₀) -
              MvPolynomial.X (Sum.inr l₀)).support := by
            rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply,
              AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X,
              MvPolynomial.coeff_X]
            simp [hnot_inl, hnot_inr, hpm_ne]
          exact ⟨by omega, (M.polyMul_lower_tri l₀ mon hmem_tri).2.2.1⟩
        let K_R : ℝ := ∑ mon ∈ R_l.support, |(R_l.coeff mon : ℝ)| * B₀ ^ M.sys.wt l₀
        have hKR_nn : 0 ≤ K_R := Finset.sum_nonneg fun _ _ ↦ by positivity
        -- `Q_C` has homogeneous weight `wt l₀`, lower-triangular, with both left and right vars.
        let K_Q : ℝ := ∑ mon ∈ Q_C.support, |(Q_C.coeff mon : ℝ)| *
          (∑ t ∈ mon.support, (mon t : ℝ)) * (B₀ ^ M.sys.wt l₀ * max C₀ C_pow)
        have hKQ_nn : 0 ≤ K_Q := Finset.sum_nonneg fun _ _ ↦ by positivity
        let K_step : ℝ := C_pow + K_R + K_Q
        have hKstep_nn : 0 ≤ K_step := by positivity
        let C₁ : ℝ := max C₀ (max K_step 1)
        have hC₁1 : 1 ≤ C₁ := le_trans (le_max_right _ _) (le_max_right _ _)
        -- List induction for coordinate `l₀`: diff `≤ K_step * T * (T + 1) ^ (wt l₀ - 2)`.
        have hlist : ∀ L : List (Fin k × ℕ),
            |M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod) l₀ -
              M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) l₀| ≤
              K_step * ((L.map Prod.snd).sum : ℝ) *
                (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l₀ - 2) := by
          intro L
          induction L with
          | nil =>
            simp only [List.map_nil, List.prod_nil, HallGroup.evalCarnot_nil, M.coordReal_one,
              Pi.zero_apply, sub_self, abs_zero, List.sum_nil, Nat.cast_zero, mul_zero, zero_mul,
              le_refl]
          | cons p rest ihrest =>
            let m := p.2
            let T_r : ℝ := ((rest.map Prod.snd).sum : ℝ)
            let T : ℝ := (m : ℝ) + T_r
            have hT_eq : (((p :: rest).map Prod.snd).sum : ℝ) = T := by
              simp [T, T_r, m]
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
            have hTr_nn : 0 ≤ T_r := Nat.cast_nonneg _
            have hmT : (m : ℝ) ≤ T := by dsimp only [T]; linarith
            have hT_nn : 0 ≤ T := by positivity
            have hT1 : 1 ≤ T + 1 := by linarith
            let u := M.coordReal (s p.1 ^ m)
            let u_C := M.carnotRay (s p.1) (m : ℝ)
            let v := M.coordReal ((rest.map fun q ↦ (s q.1) ^ q.2).prod)
            let v_C := M.evalCarnot s (rest.map fun q ↦ (q.1, (q.2 : ℝ)))
            have hu_mul : ∀ i : Fin M.sys.dim,
                |u i| ≤ B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i - 1) := fun i ↦
              ((hC_pow p.1 m T hmT hT_nn i).1).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hm_nn) (by positivity))
            have huC_mul : ∀ i : Fin M.sys.dim,
                |u_C i| ≤ B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i - 1) :=
              fun i ↦ hray_box p.1 m T hmT hT_nn i
            have hu_box : ∀ i : Fin M.sys.dim, |u i| ≤ (B₀ * (T + 1)) ^ M.sys.wt i := fun i ↦ by
              have hw_i := M.sys.wt_pos i
              have hw_ne : M.sys.wt i ≠ 0 := by omega
              calc |u i| ≤ B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i - 1) := hu_mul i
                _ ≤ B₀ ^ M.sys.wt i * ((T + 1) * (T + 1) ^ (M.sys.wt i - 1)) := by
                    rw [mul_assoc]
                    exact mul_le_mul (le_self_pow₀ hB₀1 hw_ne)
                      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                      (by positivity) (by positivity)
                _ = (B₀ * (T + 1)) ^ M.sys.wt i := by
                    rw [mul_pow]; congr 1
                    conv_rhs => rw [← Nat.sub_add_cancel hw_i, pow_succ']
            have huC_box : ∀ i : Fin M.sys.dim, |u_C i| ≤ (B₀ * (T + 1)) ^ M.sys.wt i := fun i ↦ by
              have hw_i := M.sys.wt_pos i
              have hw_ne : M.sys.wt i ≠ 0 := by omega
              calc |u_C i| ≤ B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i - 1) := huC_mul i
                _ ≤ B₀ ^ M.sys.wt i * ((T + 1) * (T + 1) ^ (M.sys.wt i - 1)) := by
                    rw [mul_assoc]
                    exact mul_le_mul (le_self_pow₀ hB₀1 hw_ne)
                      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                      (by positivity) (by positivity)
                _ = (B₀ * (T + 1)) ^ M.sys.wt i := by
                    rw [mul_pow]; congr 1
                    conv_rhs => rw [← Nat.sub_add_cancel hw_i, pow_succ']
            have hv_box : ∀ j : Fin M.sys.dim, |v j| ≤ (B₀ * (T + 1)) ^ M.sys.wt j := fun j ↦
              (hdisc_box rest j).trans (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (by dsimp only [T, T_r]; linarith) (by positivity)) _)
            have hvC_box : ∀ j : Fin M.sys.dim, |v_C j| ≤ (B₀ * (T + 1)) ^ M.sys.wt j := fun j ↦
              (hcar_box rest j).trans (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (by dsimp only [T, T_r]; linarith) (by positivity)) _)
            -- 1. Bound `|R_l(u, v)| ≤ K_R * m * (T + 1) ^ (wt l₀ - 2)`.
            have hR_bd : |MvPolynomial.aeval (Sum.elim u v) R_l| ≤
                K_R * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) := by
              rw [MvPolynomial.as_sum R_l, map_sum]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              dsimp only [K_R]
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_le_sum fun mon hmon ↦ ?_
              obtain ⟨hwt_mon, i₀, hi₀_pos⟩ := hRl_prop mon hmon
              rw [MvPolynomial.aeval_monomial, abs_mul, Finsupp.prod]
              have hrc : (algebraMap ℚ ℝ) (R_l.coeff mon) = (R_l.coeff mon : ℝ) := rfl
              rw [hrc, Finset.abs_prod]
              have hi₀_mem : Sum.inl i₀ ∈ mon.support := Finsupp.mem_support_iff.mpr (by omega)
              have hprod_le : (∏ t ∈ mon.support, |Sum.elim u v t ^ mon t|) ≤
                  B₀ ^ M.sys.wt l₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) := by
                rw [← Finset.mul_prod_erase mon.support _ hi₀_mem]
                simp only [Sum.elim_inl]
                have hfac1 : |u i₀ ^ mon (Sum.inl i₀)| ≤
                    B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * (m : ℝ) *
                      (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) := by
                  rw [abs_pow]
                  conv_lhs => rw [← Nat.sub_add_cancel hi₀_pos, pow_succ']
                  have h1 := hu_mul i₀
                  have h2 : |u i₀| ^ (mon (Sum.inl i₀) - 1) ≤
                      (B₀ * (T + 1)) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) := by
                    rw [pow_mul']; exact pow_le_pow_left₀ (abs_nonneg _) (hu_box i₀) _
                  have hwi := M.sys.wt_pos i₀
                  have hm1 : mon (Sum.inl i₀) * M.sys.wt i₀ =
                      M.sys.wt i₀ + (mon (Sum.inl i₀) - 1) * M.sys.wt i₀ := by
                    conv_lhs => rw [show mon (Sum.inl i₀) = (mon (Sum.inl i₀) - 1) + 1 by omega]
                    rw [add_mul, one_mul, add_comm]
                  have hexp1 : M.sys.wt i₀ - 1 + (mon (Sum.inl i₀) - 1) * M.sys.wt i₀ =
                      mon (Sum.inl i₀) * M.sys.wt i₀ - 1 := by omega
                  have hB_exp : B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) ≤
                      B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) := by
                    rw [← pow_succ']; exact pow_le_pow_right₀ hB₀1 (by omega)
                  calc |u i₀| * |u i₀| ^ (mon (Sum.inl i₀) - 1)
                      ≤ (B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i₀ - 1)) *
                          (B₀ * (T + 1)) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) :=
                        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (by positivity)
                    _ = (B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀)) * (m : ℝ) *
                          ((T + 1) ^ (M.sys.wt i₀ - 1) *
                            (T + 1) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀)) := by
                        rw [mul_pow]; ring
                    _ = (B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀)) * (m : ℝ) *
                          (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) := by
                        rw [← pow_add, hexp1]
                    _ ≤ B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * (m : ℝ) *
                          (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hB_exp hm_nn) (by positivity)
                have hfac2 : (∏ t ∈ mon.support.erase (Sum.inl i₀), |Sum.elim u v t ^ mon t|) ≤
                    (B₀ * (T + 1)) ^ (∑ t ∈ mon.support.erase (Sum.inl i₀),
                      mon t * Sum.elim M.sys.wt M.sys.wt t) := by
                  rw [← Finset.prod_pow_eq_pow_sum]
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_
                  rw [abs_pow, pow_mul']
                  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
                  cases t with
                  | inl i => exact hu_box i
                  | inr j => exact hv_box j
                have hsum_wt : mon (Sum.inl i₀) * M.sys.wt i₀ +
                    ∑ t ∈ mon.support.erase (Sum.inl i₀), mon t * Sum.elim M.sys.wt M.sys.wt t =
                    monoWeight (Sum.elim M.sys.wt M.sys.wt) mon := by
                  dsimp only [monoWeight_def, Finsupp.sum]
                  simpa only [Sum.elim_inl] using
                    Finset.add_sum_erase mon.support (fun t ↦ mon t * Sum.elim M.sys.wt M.sys.wt t)
                      hi₀_mem
                have h1pos : 1 ≤ mon (Sum.inl i₀) * M.sys.wt i₀ :=
                  Nat.mul_pos hi₀_pos (M.sys.wt_pos i₀)
                have hexp_tot : mon (Sum.inl i₀) * M.sys.wt i₀ - 1 +
                    ∑ t ∈ mon.support.erase (Sum.inl i₀), mon t * Sum.elim M.sys.wt M.sys.wt t ≤
                    M.sys.wt l₀ - 2 := by omega
                calc |u i₀ ^ mon (Sum.inl i₀)| *
                      ∏ t ∈ mon.support.erase (Sum.inl i₀), |Sum.elim u v t ^ mon t|
                    ≤ (B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * (m : ℝ) *
                        (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1)) *
                      (B₀ * (T + 1)) ^ (∑ t ∈ mon.support.erase (Sum.inl i₀),
                        mon t * Sum.elim M.sys.wt M.sys.wt t) :=
                      mul_le_mul hfac1 hfac2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                        (by positivity)
                  _ = B₀ ^ (monoWeight (Sum.elim M.sys.wt M.sys.wt) mon) * (m : ℝ) *
                        (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1 +
                          ∑ t ∈ mon.support.erase (Sum.inl i₀),
                            mon t * Sum.elim M.sys.wt M.sys.wt t) := by
                      rw [mul_pow, ← hsum_wt, pow_add, pow_add]; ring
                  _ ≤ B₀ ^ M.sys.wt l₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) := by
                      refine mul_le_mul
                        (mul_le_mul_of_nonneg_right
                          (pow_le_pow_right₀ hB₀1 (by omega)) hm_nn)
                        (pow_le_pow_right₀ hT1 hexp_tot)
                        (by positivity) (by positivity)
              calc |(R_l.coeff mon : ℝ)| * ∏ t ∈ mon.support, |Sum.elim u v t ^ mon t|
                  ≤ |(R_l.coeff mon : ℝ)| * (B₀ ^ M.sys.wt l₀ * (m : ℝ) *
                      (T + 1) ^ (M.sys.wt l₀ - 2)) :=
                    mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
                _ = |(R_l.coeff mon : ℝ)| * B₀ ^ M.sys.wt l₀ * (m : ℝ) *
                      (T + 1) ^ (M.sys.wt l₀ - 2) := by ring
            -- 2. Bound `|Q_C(u, v) - Q_C(u_C, v_C)| ≤ K_Q * m * (T + 1) ^ (wt l₀ - 2)`.
            have hQ_bd : |MvPolynomial.aeval (Sum.elim u v) Q_C -
                MvPolynomial.aeval (Sum.elim u_C v_C) Q_C| ≤
                K_Q * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) := by
              rw [MvPolynomial.as_sum Q_C, map_sum, map_sum, ← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              dsimp only [K_Q]
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_le_sum fun mon hmon ↦ ?_
              have hmon_tri := M.carnotPoly_lower_tri l₀ mon hmon
              have hmon_wt : monoWeight (Sum.elim M.sys.wt M.sys.wt) mon = M.sys.wt l₀ := by
                have hmem_c : mon ∈ (M.carnotPoly l₀).support := by
                  rw [MvPolynomial.mem_support_iff] at hmon ⊢
                  intro h0
                  apply hmon
                  dsimp only [Q_C]
                  rw [AddMonoidAlgebra.coeff_sub, sub_apply, AddMonoidAlgebra.coeff_sub,
                    sub_apply, h0, zero_sub]
                  have hne_l : ∀ i, 0 < mon (Sum.inl i) → i < l₀ := hmon_tri.1
                  have hne_r : ∀ j, 0 < mon (Sum.inr j) → j < l₀ := hmon_tri.2.1
                  have hnot1 : mon ≠ Finsupp.single (Sum.inl l₀) 1 := fun h ↦ by
                    have := hne_l l₀ (by rw [h]; simp); exact lt_irrefl _ this
                  have hnot2 : mon ≠ Finsupp.single (Sum.inr l₀) 1 := fun h ↦ by
                    have := hne_r l₀ (by rw [h]; simp); exact lt_irrefl _ this
                  rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                  simp [hnot1, hnot2]
                exact (support_topWeightedPart_subset (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l₀)
                  (M.polyMul l₀) mon hmem_c).2
              rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
              have hrc : (algebraMap ℚ ℝ) (Q_C.coeff mon) = (Q_C.coeff mon : ℝ) := rfl
              rw [hrc, ← mul_sub, abs_mul]
              have hmax_bd : ∀ t : Fin M.sys.dim ⊕ Fin M.sys.dim,
                  max |Sum.elim u v t| |Sum.elim u_C v_C t| ≤
                    (B₀ * (T + 1)) ^ Sum.elim M.sys.wt M.sys.wt t := by
                rintro (i | j)
                · exact max_le (hu_box i) (huC_box i)
                · exact max_le (hv_box j) (hvC_box j)
              have hmon_diff : |mon.prod (fun t k ↦ Sum.elim u v t ^ k) -
                  mon.prod (fun t k ↦ Sum.elim u_C v_C t ^ k)| ≤
                  (∑ t ∈ mon.support, (mon t : ℝ)) * (B₀ ^ M.sys.wt l₀ * max C₀ C_pow) *
                    (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) := by
                refine (abs_monomial_sub_le mon (Sum.elim u v) (Sum.elim u_C v_C)).trans ?_
                rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_le_sum fun t ht ↦ ?_
                have ht_pos : 1 ≤ mon t := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
                have hrem_exp : (mon t - 1) * Sum.elim M.sys.wt M.sys.wt t +
                    ∑ t' ∈ mon.support.erase t, mon t' * Sum.elim M.sys.wt M.sys.wt t' =
                    M.sys.wt l₀ - Sum.elim M.sys.wt M.sys.wt t := by
                  have hsum := Finset.add_sum_erase mon.support
                    (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') ht
                  have hsub : mon t * Sum.elim M.sys.wt M.sys.wt t =
                      Sum.elim M.sys.wt M.sys.wt t +
                        (mon t - 1) * Sum.elim M.sys.wt M.sys.wt t := by
                    conv_lhs => rw [show mon t = (mon t - 1) + 1 by omega]
                    rw [add_mul, one_mul, add_comm]
                  dsimp only [monoWeight_def, Finsupp.sum] at hmon_wt
                  omega
                cases t with
                | inl i =>
                  simp only [Sum.elim_inl] at hrem_exp ⊢
                  by_cases hwi1 : M.sys.wt i = 1
                  · have heq_ui : u i = u_C i := by
                      have hsub := coordReal_pow_sub_carnotRay_eq M (s p.1) m i
                      rw [hwi1] at hsub
                      simp only [Finset.Ico_self, Finset.sum_empty] at hsub
                      linarith
                    rw [heq_ui, sub_self, abs_zero, mul_zero, zero_mul, zero_mul]
                    positivity
                  · have hwi2 : 2 ≤ M.sys.wt i := by have := M.sys.wt_pos i; omega
                    have hdi : |u i - u_C i| ≤ C_pow * (m : ℝ) * (T + 1) ^ (M.sys.wt i - 2) :=
                      (hC_pow p.1 m T hmT hT_nn i).2 hwi2
                    have hrest_fac : (max |u i| |u_C i|) ^ (mon (Sum.inl i) - 1) *
                        (∏ t' ∈ mon.support.erase (Sum.inl i),
                          (max |Sum.elim u v t'| |Sum.elim u_C v_C t'|) ^ mon t') ≤
                        (B₀ * (T + 1)) ^ (M.sys.wt l₀ - M.sys.wt i) := by
                      rw [← hrem_exp, pow_add]
                      refine mul_le_mul ?_ ?_
                        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                          (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
                      · rw [pow_mul']
                        exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
                          (hmax_bd (Sum.inl i)) _
                      · rw [← Finset.prod_pow_eq_pow_sum]
                        refine Finset.prod_le_prod₀
                          (fun _ _ ↦ pow_nonneg
                            (le_trans (abs_nonneg _) (le_max_left _ _)) _) fun t' _ ↦ ?_
                        rw [pow_mul']
                        exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
                          (hmax_bd t') _
                    have hwi_le_l : M.sys.wt i ≤ M.sys.wt l₀ := by
                      have hsum := Finset.single_le_sum
                        (f := fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t')
                        (fun _ _ ↦ Nat.zero_le _) ht
                      dsimp only [monoWeight_def, Finsupp.sum] at hmon_wt
                      simp only [Sum.elim_inl] at hsum
                      have : M.sys.wt i ≤ mon (Sum.inl i) * M.sys.wt i :=
                        Nat.le_mul_of_pos_left _ ht_pos
                      omega
                    have hexp : M.sys.wt i - 2 + (M.sys.wt l₀ - M.sys.wt i) = M.sys.wt l₀ - 2 := by
                      omega
                    calc (mon (Sum.inl i) : ℝ) * |u i - u_C i| *
                          (max |u i| |u_C i|) ^ (mon (Sum.inl i) - 1) *
                          ∏ t' ∈ mon.support.erase (Sum.inl i),
                            (max |Sum.elim u v t'| |Sum.elim u_C v_C t'|) ^ mon t'
                        = (mon (Sum.inl i) : ℝ) * |u i - u_C i| *
                            ((max |u i| |u_C i|) ^ (mon (Sum.inl i) - 1) *
                              ∏ t' ∈ mon.support.erase (Sum.inl i),
                                (max |Sum.elim u v t'| |Sum.elim u_C v_C t'|) ^ mon t') := by ring
                      _ ≤ (mon (Sum.inl i) : ℝ) *
                            (C_pow * (m : ℝ) * (T + 1) ^ (M.sys.wt i - 2)) *
                            (B₀ * (T + 1)) ^ (M.sys.wt l₀ - M.sys.wt i) := by
                          refine mul_le_mul
                            (mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg _)) hrest_fac
                            (mul_nonneg (pow_nonneg
                              (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                                (le_trans (abs_nonneg _) (le_max_left _ _)) _))
                            (by positivity)
                      _ = (mon (Sum.inl i) : ℝ) *
                            (B₀ ^ (M.sys.wt l₀ - M.sys.wt i) * C_pow) * (m : ℝ) *
                            (T + 1) ^ (M.sys.wt l₀ - 2) := by
                          rw [mul_pow, ← hexp, pow_add]; ring
                      _ ≤ (mon (Sum.inl i) : ℝ) * (B₀ ^ M.sys.wt l₀ * max C₀ C_pow) * (m : ℝ) *
                            (T + 1) ^ (M.sys.wt l₀ - 2) := by
                          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left
                              (mul_le_mul (pow_le_pow_right₀ hB₀1 (Nat.sub_le _ _))
                                (le_max_right C₀ C_pow) (by positivity) (by positivity))
                              (Nat.cast_nonneg _)) hm_nn) (by positivity)
                | inr j =>
                  simp only [Sum.elim_inr] at hrem_exp ⊢
                  have hj_lt : j.val < n := hmon_tri.2.1 j ht_pos
                  have hdj : |v j - v_C j| ≤ C₀ * (T + 1) ^ (M.sys.wt j - 1) :=
                    (hih rest j hj_lt).trans (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by positivity)
                        (by dsimp only [T, T_r]; linarith) _) (by positivity))
                  obtain ⟨i₀, hi₀_pos⟩ := hmon_tri.2.2.1
                  have hi₀_mem : Sum.inl i₀ ∈ mon.support.erase (Sum.inr j) :=
                    Finset.mem_erase.mpr ⟨by simp, Finsupp.mem_support_iff.mpr (by omega)⟩
                  have hleft_fac : (max |u i₀| |u_C i₀|) ^ mon (Sum.inl i₀) ≤
                      B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * (m : ℝ) *
                        (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) := by
                    have hmax_mul : max |u i₀| |u_C i₀| ≤
                        B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i₀ - 1) :=
                      max_le (hu_mul i₀) (huC_mul i₀)
                    conv_lhs => rw [← Nat.sub_add_cancel hi₀_pos, pow_succ']
                    have h2 : (max |u i₀| |u_C i₀|) ^ (mon (Sum.inl i₀) - 1) ≤
                        (B₀ * (T + 1)) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) := by
                      rw [pow_mul']
                      exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
                        (hmax_bd (Sum.inl i₀)) _
                    have hwi := M.sys.wt_pos i₀
                    have hm1 : mon (Sum.inl i₀) * M.sys.wt i₀ =
                        M.sys.wt i₀ + (mon (Sum.inl i₀) - 1) * M.sys.wt i₀ := by
                      conv_lhs => rw [show mon (Sum.inl i₀) = (mon (Sum.inl i₀) - 1) + 1 by omega]
                      rw [add_mul, one_mul, add_comm]
                    have hexp1 : M.sys.wt i₀ - 1 + (mon (Sum.inl i₀) - 1) * M.sys.wt i₀ =
                        mon (Sum.inl i₀) * M.sys.wt i₀ - 1 := by omega
                    have hB_exp : B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) ≤
                        B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) := by
                      rw [← pow_succ']; exact pow_le_pow_right₀ hB₀1 (by omega)
                    calc max |u i₀| |u_C i₀| * (max |u i₀| |u_C i₀|) ^ (mon (Sum.inl i₀) - 1)
                        ≤ (B₀ * (m : ℝ) * (T + 1) ^ (M.sys.wt i₀ - 1)) *
                            (B₀ * (T + 1)) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) :=
                          mul_le_mul hmax_mul h2
                            (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                            (by positivity)
                      _ = (B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀)) * (m : ℝ) *
                            (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) := by
                          rw [mul_pow, ← hexp1, pow_add]; ring
                      _ ≤ B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * (m : ℝ) *
                            (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right hB_exp hm_nn) (by positivity)
                  have hother_fac : (max |v j| |v_C j|) ^ (mon (Sum.inr j) - 1) *
                      (∏ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                        (max |Sum.elim u v t'| |Sum.elim u_C v_C t'|) ^ mon t') ≤
                      (B₀ * (T + 1)) ^ (M.sys.wt l₀ - M.sys.wt j -
                        mon (Sum.inl i₀) * M.sys.wt i₀) := by
                    have hsum_er := Finset.add_sum_erase (mon.support.erase (Sum.inr j))
                      (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') hi₀_mem
                    simp only [Sum.elim_inl] at hsum_er
                    have hsub_exp : (mon (Sum.inr j) - 1) * M.sys.wt j +
                        ∑ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                          mon t' * Sum.elim M.sys.wt M.sys.wt t' =
                        M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀ := by omega
                    rw [← hsub_exp, pow_add]
                    refine mul_le_mul ?_ ?_
                      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                        (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
                    · rw [pow_mul']
                      exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
                        (hmax_bd (Sum.inr j)) _
                    · rw [← Finset.prod_pow_eq_pow_sum]
                      refine Finset.prod_le_prod₀
                        (fun _ _ ↦ pow_nonneg
                          (le_trans (abs_nonneg _) (le_max_left _ _)) _) fun t' _ ↦ ?_
                      rw [pow_mul']
                      exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
                        (hmax_bd t') _
                  have hsum_er := Finset.add_sum_erase (mon.support.erase (Sum.inr j))
                    (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') hi₀_mem
                  simp only [Sum.elim_inl] at hsum_er
                  have hwi0_pos : 1 ≤ mon (Sum.inl i₀) * M.sys.wt i₀ :=
                    Nat.mul_pos hi₀_pos (M.sys.wt_pos i₀)
                  have hwj_pos : 1 ≤ M.sys.wt j := M.sys.wt_pos j
                  have hle_tot : M.sys.wt j + mon (Sum.inl i₀) * M.sys.wt i₀ ≤ M.sys.wt l₀ := by
                    have hsum := Finset.add_sum_erase mon.support
                      (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') ht
                    dsimp only [monoWeight_def, Finsupp.sum] at hmon_wt
                    simp only [Sum.elim_inr] at hsum
                    have : M.sys.wt j ≤ mon (Sum.inr j) * M.sys.wt j :=
                      Nat.le_mul_of_pos_left _ ht_pos
                    omega
                  have hexp_T : M.sys.wt j - 1 + (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) +
                      (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀) =
                      M.sys.wt l₀ - 2 := by omega
                  have hexp_B : mon (Sum.inl i₀) * M.sys.wt i₀ +
                      (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀) ≤
                      M.sys.wt l₀ := by omega
                  rw [← Finset.mul_prod_erase (mon.support.erase (Sum.inr j)) _ hi₀_mem]
                  simp only [Sum.elim_inl]
                  calc (mon (Sum.inr j) : ℝ) * |v j - v_C j| *
                        (max |v j| |v_C j|) ^ (mon (Sum.inr j) - 1) *
                        ((max |u i₀| |u_C i₀|) ^ mon (Sum.inl i₀) *
                          ∏ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                            (max |Sum.elim u v t'| |Sum.elim u_C v_C t'|) ^ mon t')
                      = (mon (Sum.inr j) : ℝ) * |v j - v_C j| *
                          (max |u i₀| |u_C i₀|) ^ mon (Sum.inl i₀) *
                          ((max |v j| |v_C j|) ^ (mon (Sum.inr j) - 1) *
                            ∏ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                              (max |Sum.elim u v t'| |Sum.elim u_C v_C t'|) ^ mon t') := by ring
                    _ ≤ (mon (Sum.inr j) : ℝ) * (C₀ * (T + 1) ^ (M.sys.wt j - 1)) *
                          (B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * (m : ℝ) *
                            (T + 1) ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1)) *
                          (B₀ * (T + 1)) ^ (M.sys.wt l₀ - M.sys.wt j -
                            mon (Sum.inl i₀) * M.sys.wt i₀) := by
                        refine mul_le_mul
                          (mul_le_mul (mul_le_mul_of_nonneg_left hdj (Nat.cast_nonneg _))
                            hleft_fac (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                            (by positivity))
                          hother_fac
                          (mul_nonneg (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                              (le_trans (abs_nonneg _) (le_max_left _ _)) _))
                          (by positivity)
                    _ = (mon (Sum.inr j) : ℝ) *
                          (B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀ +
                            (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀)) * C₀) *
                          (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) := by
                        rw [mul_pow, ← hexp_T, pow_add, pow_add, pow_add]; ring
                    _ ≤ (mon (Sum.inr j) : ℝ) * (B₀ ^ M.sys.wt l₀ * max C₀ C_pow) * (m : ℝ) *
                          (T + 1) ^ (M.sys.wt l₀ - 2) := by
                        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left
                            (mul_le_mul (pow_le_pow_right₀ hB₀1 hexp_B)
                              (le_max_left C₀ C_pow) (by positivity) (by positivity))
                            (Nat.cast_nonneg _)) hm_nn) (by positivity)
              calc |(Q_C.coeff mon : ℝ)| * |mon.prod (fun t k ↦ Sum.elim u v t ^ k) -
                      mon.prod (fun t k ↦ Sum.elim u_C v_C t ^ k)|
                  ≤ |(Q_C.coeff mon : ℝ)| *
                      ((∑ t ∈ mon.support, (mon t : ℝ)) * (B₀ ^ M.sys.wt l₀ * max C₀ C_pow) *
                        (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2)) :=
                    mul_le_mul_of_nonneg_left hmon_diff (abs_nonneg _)
                _ = |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ)) *
                      (B₀ ^ M.sys.wt l₀ * max C₀ C_pow) * (m : ℝ) *
                      (T + 1) ^ (M.sys.wt l₀ - 2) := by ring
            -- Combine all 4 terms at cons step.
            have hdecomp : M.coordReal (((p :: rest).map fun q ↦ (s q.1) ^ q.2).prod) l₀ -
                M.evalCarnot s ((p :: rest).map fun q ↦ (q.1, (q.2 : ℝ))) l₀ =
                (u l₀ - u_C l₀) + (v l₀ - v_C l₀) + MvPolynomial.aeval (Sum.elim u v) R_l +
                  (MvPolynomial.aeval (Sum.elim u v) Q_C -
                    MvPolynomial.aeval (Sum.elim u_C v_C) Q_C) := by
              simp only [List.map_cons, List.prod_cons, HallGroup.evalCarnot_cons, M.coordReal_mul]
              dsimp only [HallGroup.mulReal_def, HallGroup.carnotMul_def, R_l, Q_C, u, u_C, v, v_C]
              simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
              ring
            rw [hdecomp, hT_eq]
            have h1_u : |u l₀ - u_C l₀| ≤ C_pow * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) :=
              (hC_pow p.1 m T hmT hT_nn l₀).2 hw2
            have h2_v : |v l₀ - v_C l₀| ≤ K_step * T_r * (T + 1) ^ (M.sys.wt l₀ - 2) :=
              ihrest.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by dsimp only [T, T_r]; linarith) _)
                (by positivity))
            have htri : |(u l₀ - u_C l₀) + (v l₀ - v_C l₀) + MvPolynomial.aeval (Sum.elim u v) R_l +
                (MvPolynomial.aeval (Sum.elim u v) Q_C -
                  MvPolynomial.aeval (Sum.elim u_C v_C) Q_C)| ≤
                |u l₀ - u_C l₀| + |v l₀ - v_C l₀| + |MvPolynomial.aeval (Sum.elim u v) R_l| +
                  |MvPolynomial.aeval (Sum.elim u v) Q_C -
                    MvPolynomial.aeval (Sum.elim u_C v_C) Q_C| :=
              (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
            calc |(u l₀ - u_C l₀) + (v l₀ - v_C l₀) + MvPolynomial.aeval (Sum.elim u v) R_l +
                    (MvPolynomial.aeval (Sum.elim u v) Q_C -
                      MvPolynomial.aeval (Sum.elim u_C v_C) Q_C)|
                ≤ C_pow * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) +
                    K_step * T_r * (T + 1) ^ (M.sys.wt l₀ - 2) +
                    K_R * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) +
                    K_Q * (m : ℝ) * (T + 1) ^ (M.sys.wt l₀ - 2) :=
                  htri.trans (add_le_add (add_le_add (add_le_add h1_u h2_v) hR_bd) hQ_bd)
              _ = K_step * T * (T + 1) ^ (M.sys.wt l₀ - 2) := by
                  dsimp only [K_step, T]; ring
        refine ⟨C₁, hC₁1, fun L l hl ↦ ?_⟩
        by_cases hlt : l.val < n
        · exact (hih L l hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have heq : l = l₀ := Fin.ext (by dsimp only [l₀]; omega)
          subst heq
          have hT_nn : (0 : ℝ) ≤ (L.map Prod.snd).sum := Nat.cast_nonneg _
          have hpow : (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l₀ - 1) =
              (((L.map Prod.snd).sum : ℝ) + 1) *
                (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l₀ - 2) := by
            conv_lhs => rw [show M.sys.wt l₀ - 1 = (M.sys.wt l₀ - 2) + 1 by omega, pow_succ']
          calc |M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod) l₀ -
                  M.evalCarnot s (L.map fun p ↦ (p.1, (p.2 : ℝ))) l₀|
              ≤ K_step * ((L.map Prod.snd).sum : ℝ) *
                  (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l₀ - 2) := hlist L
            _ ≤ C₁ * (((L.map Prod.snd).sum : ℝ) + 1) *
                  (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l₀ - 2) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
                    hT_nn (by positivity)) (by positivity)
            _ = C₁ * (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l₀ - 1) := by
                rw [hpow, mul_assoc]
  obtain ⟨C, hC1, hC⟩ := hind M.sys.dim le_rfl
  exact ⟨C, hC1, fun L l ↦ hC L l l.isLt⟩

end DiscreteVsCarnot

section ForwardSandwich

private lemma exists_list_of_mem_wordBall {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {k : ℕ} (s : Fin k → G)
    (hs_cov : ∀ a ∈ Group.symmUnitFinset S, ∃ idx : Fin k, s idx = a) :
    ∀ (n : ℕ) (g : G), g ∈ Group.wordBall S n →
      ∃ L : List (Fin k × ℕ), (L.map Prod.snd).sum ≤ n ∧
        g = (L.map fun p ↦ (s p.1) ^ p.2).prod := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [Group.wordBall_zero, Finset.mem_singleton] at hg
    exact ⟨[], by simp, by simp [hg]⟩
  | succ n ih =>
    intro g hg
    rw [Group.wordBall_add, Group.wordBall_one, Finset.mem_mul] at hg
    obtain ⟨x, hx, a, ha, rfl⟩ := hg
    obtain ⟨L, hL_sum, rfl⟩ := ih x hx
    obtain ⟨idx, hidx⟩ := hs_cov a ha
    refine ⟨L ++ [(idx, 1)], ?_, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      omega
    · simp [hidx]

/-- **Forward Ball Sandwich**: for any finite generating set `S` of a torsion-free nilpotent group
`G` of class `r ≥ 1` and any generator enumeration `s : Fin k → G` covering `symmUnitFinset S`,
there exists `C_fwd ≥ 1` such that for all `n ≥ 1` and `g ∈ wordBall S n`,
`M.coordReal g ∈ M.carnotBall s (n + C_fwd * n ^ (1 - 1 / r))`. -/
theorem HallGroup.mem_carnotBall_of_mem_wordBall {G : Type*} [Group G] [Group.IsNilpotent G]
    [DecidableEq G] {r : ℕ} (M : HallGroup G r) (hr : 1 ≤ r)
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (s : Fin k → G)
    (hs_cov : ∀ a ∈ Group.symmUnitFinset S, ∃ idx : Fin k, s idx = a) :
    ∃ C_fwd : ℝ, 1 ≤ C_fwd ∧ ∀ (n : ℕ), 1 ≤ n → ∀ g ∈ Group.wordBall S n,
      M.coordReal g ∈ M.carnotBall s ((n : ℝ) + C_fwd * (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by
  obtain ⟨A_wb, hA_wb1, hA_wb⟩ := M.wordBall_coord_bound S
  obtain ⟨C_ev, hC_ev1, hC_ev⟩ := M.evalCarnot_coord_bound s
  obtain ⟨C_cmp, hC_cmp1, hC_cmp⟩ := M.coordReal_sub_evalCarnot_le s
  obtain ⟨K_box, hK_box1, hK_box⟩ := M.exists_carnotBall_of_box hS s hs_cov
  let A : ℝ := max (A_wb ^ r) C_ev
  have hA1 : 1 ≤ A := le_trans hC_ev1 (le_max_right _ _)
  obtain ⟨C_diff, hC_diff1, hC_diff⟩ := M.carnotMul_inv_diff_bound hA1
  let E₀ : ℝ := C_cmp * (2 : ℝ) ^ r
  have hE₀_nn : 0 ≤ E₀ := by positivity
  let C_fwd : ℝ := K_box * max (C_diff * E₀) 1
  have hCfwd1 : 1 ≤ C_fwd := one_le_mul_of_one_le_of_one_le hK_box1 (le_max_right _ _)
  refine ⟨C_fwd, hCfwd1, fun n hn g hg ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨L, hL_sum, rfl⟩ := exists_list_of_mem_wordBall s hs_cov n g hg
  let L_r := L.map fun p ↦ (p.1, (p.2 : ℝ))
  let x := M.coordReal ((L.map fun p ↦ (s p.1) ^ p.2).prod)
  let y := M.evalCarnot s L_r
  have hL_nn : ∀ p ∈ L_r, (0 : ℝ) ≤ p.2 := by
    rintro _ hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact Nat.cast_nonneg _
  have hL_cost : contCost L_r = ((L.map Prod.snd).sum : ℝ) := by
    dsimp only [contCost_def, L_r]; rw [List.map_map]
    have : List.map (Prod.snd ∘ fun p : Fin k × ℕ ↦ (p.1, (p.2 : ℝ))) L =
        (L.map Prod.snd).map (Nat.cast : ℕ → ℝ) := by rw [List.map_map]; rfl
    rw [this, sum_map_natCast]
  have hy_ball : y ∈ M.carnotBall s (n : ℝ) :=
    ⟨L_r, hL_nn, hL_cost.le.trans (by exact_mod_cast hL_sum), rfl⟩
  have hx_bd : ∀ l : Fin M.sys.dim, |x l| ≤ A * (n : ℝ) ^ M.sys.wt l := fun l ↦ by
    have h1 := hA_wb n _ hg l
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hA_wb1 (M.sys.wt_le l)).trans (le_max_left _ _)) (by positivity))
  have hy_bd : ∀ l : Fin M.sys.dim, |y l| ≤ A * (n : ℝ) ^ M.sys.wt l := fun l ↦ by
    have h1 := hC_ev L_r hL_nn l
    rw [hL_cost] at h1
    exact h1.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL_sum) _)
      (by positivity) (by positivity))
  have hxy_diff : ∀ l : Fin M.sys.dim, |x l - y l| ≤ E₀ * (n : ℝ) ^ ((M.sys.wt l : ℝ) - 1) := by
    intro l
    have h1 := hC_cmp L l
    have hle_2n : ((L.map Prod.snd).sum : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have hcast : ((L.map Prod.snd).sum : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL_sum
      linarith
    have hw1 : 1 ≤ M.sys.wt l := M.sys.wt_pos l
    have hrpow_eq : (n : ℝ) ^ ((M.sys.wt l : ℝ) - 1) = (n : ℝ) ^ (M.sys.wt l - 1) := by
      rw [← Real.rpow_natCast (n : ℝ), Nat.cast_sub hw1, Nat.cast_one]
    rw [hrpow_eq]
    calc |x l - y l|
        ≤ C_cmp * (((L.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt l - 1) := h1
      _ ≤ C_cmp * (2 * (n : ℝ)) ^ (M.sys.wt l - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_2n _) (by positivity)
      _ = (C_cmp * (2 : ℝ) ^ (M.sys.wt l - 1)) * (n : ℝ) ^ (M.sys.wt l - 1) := by
          rw [mul_pow]; ring
      _ ≤ E₀ * (n : ℝ) ^ (M.sys.wt l - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
              (le_trans (Nat.sub_le _ _) (M.sys.wt_le l))) (by positivity))
            (by positivity)
  let z := M.carnotMul (M.carnotInv y) x
  have hz_box : ∀ l : Fin M.sys.dim,
      |z l| ≤ (max (C_diff * E₀) 1 * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ M.sys.wt l := fun l ↦
    (hC_diff 1 zero_le_one le_rfl (n : ℝ) hn1 E₀ hE₀_nn x y hx_bd hy_bd hxy_diff l).trans
      (M.rpow_sub_le_pow_rpow hr zero_le_one hn1 l)
  have hz_ball : z ∈ M.carnotBall s (C_fwd * (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by
    have h1 := hK_box (max (C_diff * E₀) 1 * (n : ℝ) ^ (1 - 1 / (r : ℝ))) z (by positivity) hz_box
    rwa [← mul_assoc] at h1
  have hx_eq : x = M.carnotMul y z := by
    dsimp only [z]
    rw [← M.carnotMul_assoc, M.carnotMul_inv, M.zero_carnotMul]
  change x ∈ M.carnotBall s ((n : ℝ) + C_fwd * (n : ℝ) ^ (1 - 1 / (r : ℝ)))
  rw [hx_eq]
  exact M.carnotBall_mul_subset s hy_ball hz_ball

end ForwardSandwich

end PaperLib.GroupTheory.Growth
