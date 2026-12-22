module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.NumberTheory.SmoothNumbers.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rough-Prime Homogeneous $\Omega$-Shells and Rankin–Mertens Upper Bound

This module defines the $N_0$-rough homogeneous prime-factor shell
`SteinhausMultiplicative.roughOmegaShell N₀ N k`, consisting of integers $1 \le b \le N$ whose prime
factors all exceed $N_0$ and whose total prime-factor multiplicity satisfies $\Omega(b) = k$, and
proves a quantitative Rankin–Mertens Euler-product upper bound on its cardinality under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SteinhausMultiplicative.roughOmegaShell`, `SteinhausMultiplicative.roughOmegaShell_def`,
  `SteinhausMultiplicative.mem_roughOmegaShell`: $N_0$-rough $\Omega$-shell up to $N$.
- `SteinhausMultiplicative.card_roughOmegaShell_le`: quantitative Rankin–Mertens upper bound
  $|N_\Omega^{> y_0}(k, x)| \le x w^{-k} \exp(w(\log\log x + 8))$ for $x, y_0 \ge 4$ and
  $0 < w \le y_0 / 2$.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Real

namespace SteinhausMultiplicative

/-- Set of $N_0$-rough integers $1 \le b \le N$ with total prime-factor multiplicity
$\Omega(b) = k$. -/
def roughOmegaShell (N₀ N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun b ↦
    (∀ p ∈ b.primeFactors, N₀ < p) ∧ ArithmeticFunction.cardFactors b = k

/-- Definitional expansion of `roughOmegaShell`. -/
lemma roughOmegaShell_def (N₀ N k : ℕ) :
    roughOmegaShell N₀ N k = (Finset.Icc 1 N).filter fun b ↦
      (∀ p ∈ b.primeFactors, N₀ < p) ∧ ArithmeticFunction.cardFactors b = k := by
  unfold roughOmegaShell; rfl

/-- Membership characterization for `roughOmegaShell`. -/
@[simp] lemma mem_roughOmegaShell {N₀ N k b : ℕ} :
    b ∈ roughOmegaShell N₀ N k ↔
      1 ≤ b ∧ b ≤ N ∧ (∀ p ∈ b.primeFactors, N₀ < p) ∧ ArithmeticFunction.cardFactors b = k := by
  simp only [roughOmegaShell, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma sum_Icc_inv_sub_inv {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Icc K N, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) = ((K : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [Finset.sum_Icc_succ_top (by omega : K ≤ m + 1), ih]; push_cast; ring

private lemma sum_Icc_inv_sq_le {K N : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc K N, ((k : ℝ) ^ 2)⁻¹ ≤ ((K : ℝ) - 1)⁻¹ := by
  rcases le_or_gt K N with hKN | hNK
  · calc ∑ k ∈ Finset.Icc K N, ((k : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc K N, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) := Finset.sum_le_sum fun k hk ↦ by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK.trans (Finset.mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          rw [inv_sub_inv hk1.ne' hk0.ne', sub_sub_cancel, one_div]
          exact inv_anti₀ (mul_pos hk1 hk0) (by nlinarith)
      _ = ((K : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := sum_Icc_inv_sub_inv hKN
      _ ≤ ((K : ℝ) - 1)⁻¹ := by linarith [show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  · rw [Finset.Icc_eq_empty (not_le.mpr hNK), Finset.sum_empty]
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact inv_nonneg.mpr (by linarith)

/-- Multiplicative Euler-product expansion of `∑ b ∈ factoredNumbersIcc P H, w ^ Ω(b) / b`. -/
private lemma sum_factoredNumbersIcc_pow_cardFactors_div_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (H : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ e ∈ Nat.factoredNumbersIcc P H, w ^ ArithmeticFunction.cardFactors e / (e : ℝ) ≤
      ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), (w / (p : ℝ)) ^ j := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : Nat.factoredNumbersIcc ∅ H ⊆ {1} := by
      intro e he
      rw [Nat.mem_factoredNumbersIcc, Finset.subset_empty, Nat.primeFactors_eq_empty] at he
      rcases he.2 with rfl | rfl
      · omega
      · simp
    calc ∑ e ∈ Nat.factoredNumbersIcc ∅ H, w ^ ArithmeticFunction.cardFactors e / (e : ℝ)
        ≤ ∑ e ∈ ({1} : Finset ℕ), w ^ ArithmeticFunction.cardFactors e / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp
  | insert q P hqP ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqP]
    let f : ℕ → ℕ × ℕ := fun e ↦ (e.factorization q, ordCompl[q] e)
    have hf_inj : Set.InjOn f (Nat.factoredNumbersIcc (insert q P) H) := by
      intro e₁ _ e₂ _ hf
      calc e₁ = q ^ (f e₁).1 * (f e₁).2 := (Nat.ordProj_mul_ordCompl_eq_self e₁ q).symm
        _ = q ^ (f e₂).1 * (f e₂).2 := by rw [hf]
        _ = e₂ := Nat.ordProj_mul_ordCompl_eq_self e₂ q
    have hf_sub : (Nat.factoredNumbersIcc (insert q P) H).image f ⊆
        Finset.range (H + 1) ×ˢ Nat.factoredNumbersIcc P H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [Nat.mem_factoredNumbersIcc] at he
      have he0 : e ≠ 0 := by omega
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_factoredNumbersIcc]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · have hlt : e.factorization q < e :=
          (Nat.lt_pow_self hq.one_lt).trans_le (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e q))
        exact Nat.lt_succ_of_le (hlt.le.trans he.1.2)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ordCompl_pos q he0).ne'
      · exact (Nat.div_le_self e _).trans he.1.2
      · intro p hp
        have hp_dvd : p ∣ ordCompl[q] e := Nat.dvd_of_mem_primeFactors hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_e : p ∈ e.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd.trans (Nat.ordCompl_dvd e q), he0⟩
        rcases Finset.mem_insert.mp (he.2 hp_e) with rfl | hpP
        · exact False.elim (Nat.not_dvd_ordCompl hq he0 hp_dvd)
        · exact hpP
    have hterm : ∀ e ∈ Nat.factoredNumbersIcc (insert q P) H,
        w ^ ArithmeticFunction.cardFactors e / (e : ℝ) =
          (w / (q : ℝ)) ^ (f e).1 *
            (w ^ ArithmeticFunction.cardFactors (f e).2 / ((f e).2 : ℝ)) := by
      intro e he
      rw [Nat.mem_factoredNumbersIcc] at he
      have he0 : e ≠ 0 := by omega
      have he_eq : e = q ^ (f e).1 * (f e).2 := (Nat.ordProj_mul_ordCompl_eq_self e q).symm
      have he_cast : (e : ℝ) = (q : ℝ) ^ (f e).1 * ((f e).2 : ℝ) := by exact_mod_cast he_eq
      have hcf : ArithmeticFunction.cardFactors e =
          (f e).1 + ArithmeticFunction.cardFactors (f e).2 := by
        conv_lhs => rw [he_eq]
        rw [ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hq.ne_zero)
          (Nat.ordCompl_pos q he0).ne', ArithmeticFunction.cardFactors_pow,
          ArithmeticFunction.cardFactors_apply_prime hq, mul_one]
      rw [hcf, he_cast, pow_add, div_pow]
      ring
    calc ∑ e ∈ Nat.factoredNumbersIcc (insert q P) H,
            w ^ ArithmeticFunction.cardFactors e / (e : ℝ)
        = ∑ e ∈ Nat.factoredNumbersIcc (insert q P) H,
            ((w / (q : ℝ)) ^ (f e).1 *
              (w ^ ArithmeticFunction.cardFactors (f e).2 / ((f e).2 : ℝ))) :=
          Finset.sum_congr rfl hterm
      _ = ∑ x ∈ (Nat.factoredNumbersIcc (insert q P) H).image f,
            ((w / (q : ℝ)) ^ x.1 * (w ^ ArithmeticFunction.cardFactors x.2 / (x.2 : ℝ))) :=
          (Finset.sum_image
            (f := fun x : ℕ × ℕ ↦ (w / (q : ℝ)) ^ x.1 *
              (w ^ ArithmeticFunction.cardFactors x.2 / (x.2 : ℝ))) hf_inj).symm
      _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ Nat.factoredNumbersIcc P H,
            ((w / (q : ℝ)) ^ x.1 * (w ^ ArithmeticFunction.cardFactors x.2 / (x.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦ by positivity
      _ = (∑ j ∈ Finset.range (H + 1), (w / (q : ℝ)) ^ j) *
            ∑ d ∈ Nat.factoredNumbersIcc P H, w ^ ArithmeticFunction.cardFactors d / (d : ℝ) := by
          simp only [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ (∑ j ∈ Finset.range (H + 1), (w / (q : ℝ)) ^ j) *
            ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), (w / (p : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_left (ih hP') (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Quantitative Rankin–Mertens Euler-product upper bound on the $y_0$-rough homogeneous shell
`roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k` for $x, y_0 \ge 4$, $0 < w \le y_0 / 2$, and $k \in \mathbb{N}$. -/
theorem card_roughOmegaShell_le {x y₀ w : ℝ} (hx : 4 ≤ x) (hy₀ : 4 ≤ y₀)
    (hw_pos : 0 < w) (hw_le : w ≤ y₀ / 2) (k : ℕ) :
    ((roughOmegaShell ⌊y₀⌋₊ ⌊x⌋₊ k).card : ℝ) ≤
      x * (w ^ k)⁻¹ * Real.exp (w * (Real.log (Real.log x) + 8)) := by
  set N₀ := ⌊y₀⌋₊
  set N := ⌊x⌋₊
  let P_rough : Finset ℕ := (Nat.primesLE N).filter fun p ↦ N₀ < p
  have hP_prime : ∀ p ∈ P_rough, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hB_sub : roughOmegaShell N₀ N k ⊆ Nat.factoredNumbersIcc P_rough N := by
    intro b hb
    rw [mem_roughOmegaShell] at hb
    obtain ⟨hb1, hbN, hb_gt, _⟩ := hb
    rw [Nat.mem_factoredNumbersIcc]
    refine ⟨⟨hb1, hbN⟩, fun p hp ↦ Finset.mem_filter.mpr ⟨?_, hb_gt p hp⟩⟩
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hb1 (Nat.dvd_of_mem_primeFactors hp)).trans hbN,
      Nat.prime_of_mem_primeFactors hp⟩
  have hsum_ge : ((roughOmegaShell N₀ N k).card : ℝ) ≤
      x * (w ^ k)⁻¹ * ∑ e ∈ Nat.factoredNumbersIcc P_rough N,
        w ^ ArithmeticFunction.cardFactors e / (e : ℝ) := by
    have hcard_eq :
        ((roughOmegaShell N₀ N k).card : ℝ) = ∑ _b ∈ roughOmegaShell N₀ N k, (1 : ℝ) := by simp
    rw [hcard_eq, Finset.mul_sum]
    refine (Finset.sum_le_sum fun b hb ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ by positivity)
    rw [mem_roughOmegaShell] at hb
    obtain ⟨hb1, hbN, _, hcf_eq⟩ := hb
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hbx : (b : ℝ) ≤ x := (Nat.cast_le.mpr hbN).trans (Nat.floor_le (by linarith))
    rw [hcf_eq]
    calc (1 : ℝ) = (b : ℝ) / (b : ℝ) := (div_self hb_pos.ne').symm
      _ ≤ x / (b : ℝ) := div_le_div_of_nonneg_right hbx hb_pos.le
      _ = x * (w ^ k)⁻¹ * (w ^ k / (b : ℝ)) := by
          have hw_ne : w ^ k ≠ 0 := pow_ne_zero k hw_pos.ne'
          field_simp [hw_ne, hb_pos.ne']
  have heuler := sum_factoredNumbersIcc_pow_cardFactors_div_le P_rough hP_prime N hw_pos.le
  have hgeom_prod : ∏ p ∈ P_rough, ∑ j ∈ Finset.range (N + 1), (w / (p : ℝ)) ^ j ≤
      ∏ p ∈ P_rough, Real.exp (w / (p : ℝ) + 2 * (w / (p : ℝ)) ^ 2) := by
    gcongr with p hp
    have hp_gt : N₀ < p := (Finset.mem_filter.mp hp).2
    have hy₀_lt_p : y₀ < (p : ℝ) :=
      (Nat.lt_floor_add_one y₀).trans_le (by exact_mod_cast Nat.succ_le_of_lt hp_gt)
    have hp_pos : (0 : ℝ) < p := by linarith
    set u := w / (p : ℝ)
    have hu_pos : 0 < u := div_pos hw_pos hp_pos
    have hu_half : u ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos two_pos]; linarith
    have hgeom : ∑ j ∈ Finset.range (N + 1), u ^ j ≤ (1 - u)⁻¹ := by
      have h1u : 0 < 1 - u := by linarith
      rw [geom_sum_eq (by linarith : u ≠ 1)]
      have hrew : (u ^ (N + 1) - 1) / (u - 1) = (1 - u ^ (N + 1)) / (1 - u) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      calc (1 - u ^ (N + 1)) / (1 - u)
          ≤ 1 / (1 - u) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hu_pos.le (N + 1)]) h1u.le
        _ = (1 - u)⁻¹ := one_div _
    have hinv_le : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - u)]
      nlinarith [sq_nonneg u]
    exact hgeom.trans (hinv_le.trans (by linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]))
  rw [← Real.exp_sum] at hgeom_prod
  have hsum_exp : ∑ p ∈ P_rough, (w / (p : ℝ) + 2 * (w / (p : ℝ)) ^ 2) ≤
      w * (Real.log (Real.log x) + 8) := by
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ p ∈ P_rough, w / (p : ℝ) ≤ w * (Real.log (Real.log x) + 6) := by
      have hsub_P : P_rough ⊆ Nat.primesLE N := Finset.filter_subset _ _
      calc ∑ p ∈ P_rough, w / (p : ℝ)
          ≤ ∑ p ∈ Nat.primesLE N, w * (p : ℝ)⁻¹ :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun _ _ _ ↦ by positivity).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _)
        _ = w * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ w * (Real.log (Real.log x) + 6) :=
            mul_le_mul_of_nonneg_left (Nat.sum_primesLE_floor_inv_le (by linarith)) hw_pos.le
    have hsum2 : ∑ p ∈ P_rough, 2 * (w / (p : ℝ)) ^ 2 ≤ 2 * w := by
      have hN₀_half : y₀ / 2 ≤ (N₀ : ℝ) := by
        have hlt := Nat.lt_floor_add_one y₀
        linarith
      have hsub_Icc : P_rough ⊆ Finset.Icc (N₀ + 1) N := fun p hp ↦
        Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Finset.mem_filter.mp hp).2,
          (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1⟩
      have hsq_tail : ∑ p ∈ P_rough, ((p : ℝ) ^ 2)⁻¹ ≤ (y₀ / 2)⁻¹ := by
        have hN₀_ge1 : 1 ≤ N₀ := Nat.le_floor (by norm_num; linarith)
        calc ∑ p ∈ P_rough, ((p : ℝ) ^ 2)⁻¹
            ≤ ∑ m ∈ Finset.Icc (N₀ + 1) N, ((m : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
          _ ≤ (((N₀ + 1 : ℕ) : ℝ) - 1)⁻¹ := sum_Icc_inv_sq_le (by omega)
          _ = (N₀ : ℝ)⁻¹ := by push_cast; ring_nf
          _ ≤ (y₀ / 2)⁻¹ := inv_anti₀ (by positivity) hN₀_half
      calc ∑ p ∈ P_rough, 2 * (w / (p : ℝ)) ^ 2
          = 2 * w ^ 2 * ∑ p ∈ P_rough, ((p : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [div_pow, div_eq_mul_inv]; ring
        _ ≤ 2 * w ^ 2 * (y₀ / 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hsq_tail (by positivity)
        _ = 2 * w * (w / (y₀ / 2)) := by ring
        _ ≤ 2 * w * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr hw_le) (by positivity)
        _ = 2 * w := mul_one _
    linarith
  have hprod_le : ∑ e ∈ Nat.factoredNumbersIcc P_rough N,
      w ^ ArithmeticFunction.cardFactors e / (e : ℝ) ≤
        Real.exp (w * (Real.log (Real.log x) + 8)) :=
    heuler.trans (hgeom_prod.trans (Real.exp_le_exp.mpr hsum_exp))
  exact hsum_ge.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))

end SteinhausMultiplicative

end

end
