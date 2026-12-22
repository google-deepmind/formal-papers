module

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct.Koornwinder
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Gasper Endpoint Expansion, Beta-Integral Lift, and Cesàro Kernel Reductions

This module establishes the endpoint and structural reductions underlying Gasper's positivity
theorem for Cesàro means of Jacobi polynomial expansions, proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.Polynomial.sum_jacobiPoly_eval_one_mul_div_normalizedJacobiNormSq`: the
  Christoffel–Darboux closed form for the reproducing partial sum of Jacobi polynomials at the
  right endpoint `t = 1`.
* `PaperLib.Polynomial.ringChoose_mul_jacobiCesaroKernel_one_right_eq`: expansion of the
  critical-order Jacobi Cesàro kernel `jacobiCesaroKernel α β (α + β + 2) n s 1` in powers of
  `(1 + s) / 2`.
* `PaperLib.Polynomial.sum_div_ascPochhammer_nonneg_of_half`: fractional Beta-integral positivity
  lift transferring nonnegativity from parameter `1 / 2` to `β + 1` for every `-1 / 2 ≤ β`.
* `PaperLib.Polynomial.jacobiCesaroKernel_nonneg_of_le`: monotonicity of nonnegativity of the
  Jacobi Cesàro kernel in the summability order `δ₁ ≤ δ₂`.
* `PaperLib.Polynomial.jacobiCesaroKernel_eq_integral_one_right`: Koornwinder integral reduction
  expressing `jacobiCesaroKernel α β δ n s t` as an average of the endpoint kernel at `t = 1`.

## References

* G. Gasper, *Positive sums of the classical orthogonal polynomials*, SIAM J. Math. Anal. 8
  (1977), no. 3, 423–447.
* T. Koornwinder, *Jacobi polynomials, III. An analytic proof of the addition formula*, SIAM J.
  Math. Anal. 6 (1975), no. 3, 533–543.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

open Finset MeasureTheory Set Polynomial
open scoped Nat

public section

namespace PaperLib.Polynomial

/-! ### Private algebraic and integration helpers -/

private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem intervalIntegrable_sum_range (f : ℕ → ℝ → ℝ) (a b : ℝ) (n : ℕ)
    (hf : ∀ k ∈ Finset.range n, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ k ∈ Finset.range n, f k t) volume a b := by
  induction n with
  | zero => simp [intervalIntegrable_const]
  | succ n ih =>
    have h1 := ih fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have h2 := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simpa [Finset.sum_range_succ] using h1.add h2

private theorem intervalIntegral_sum_range (f : ℕ → ℝ → ℝ) (a b : ℝ) (n : ℕ)
    (hf : ∀ k ∈ Finset.range n, IntervalIntegrable (f k) volume a b) :
    ∫ t in a..b, ∑ k ∈ Finset.range n, f k t = ∑ k ∈ Finset.range n, ∫ t in a..b, f k t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : ∀ k ∈ Finset.range n, IntervalIntegrable (f k) volume a b :=
      fun k hk ↦ hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (intervalIntegrable_sum_range f a b n hmem)
      (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))), ih hmem]

private theorem integrableOn_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) (f : ℕ → α → ℝ) (n : ℕ)
    (hf : ∀ k ∈ Finset.range n, IntegrableOn (f k) s μ) :
    IntegrableOn (fun x ↦ ∑ k ∈ Finset.range n, f k x) s μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have h2 := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simp only [Finset.sum_range_succ]
    exact MeasureTheory.Integrable.add h1 h2

private theorem setIntegral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) (f : ℕ → α → ℝ) (n : ℕ)
    (hf : ∀ k ∈ Finset.range n, IntegrableOn (f k) s μ) :
    ∫ x in s, ∑ k ∈ Finset.range n, f k x ∂μ = ∑ k ∈ Finset.range n, ∫ x in s, f k x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : ∀ k ∈ Finset.range n, IntegrableOn (f k) s μ :=
      fun k hk ↦ hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    simp only [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add (integrableOn_sum_range s f n hmem)
      (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))), ih hmem]

private theorem mul_ringChoose_succ_succ (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose (r + 1) (k + 1) = (r + 1) * Ring.choose r k := by
  have h := Ring.choose_add_smul_choose r k 1
  rw [show Nat.choose (k + 1) 1 = k + 1 by simp, nsmul_eq_mul, Ring.choose_one_right] at h
  push_cast at h ⊢
  linarith

private theorem sub_mul_ringChoose_succ_left (r : ℝ) (k : ℕ) :
    (r + 1 - (k : ℝ)) * Ring.choose (r + 1) k = (r + 1) * Ring.choose r k := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := mul_ringChoose_succ_succ r k
    have h2 := Ring.choose_succ_succ r k
    push_cast at h1 h2 ⊢
    linear_combination (r + 1) * h2 - h1

private theorem mul_ringChoose_succ_right (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose r (k + 1) = (r - (k : ℝ)) * Ring.choose r k := by
  have h1 := mul_ringChoose_succ_succ r k
  have h2 := Ring.choose_succ_succ r k
  linear_combination h1 - ((k : ℝ) + 1) * h2

private theorem ringChoose_add_nat_eq_ascPochhammer (x : ℝ) (k : ℕ) :
    Ring.choose (x + (k : ℝ)) k = (ascPochhammer ℝ k).eval (x + 1) / (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_ringChoose_succ_succ (x + (k : ℝ)) k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : Ring.choose (x + ((k + 1 : ℕ) : ℝ)) (k + 1) =
        (x + (k : ℝ) + 1) * Ring.choose (x + (k : ℝ)) k / ((k : ℝ) + 1) := by
      rw [eq_div_iff hk1, mul_comm,
        show x + ((k + 1 : ℕ) : ℝ) = x + (k : ℝ) + 1 by push_cast; ring]
      exact h1
    rw [h2, ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp [hk1, (Nat.factorial_pos k).ne']
    ring

private theorem ringChoose_add_nat_pos {x : ℝ} (hx : -1 < x) (k : ℕ) :
    0 < Ring.choose (x + (k : ℝ)) k := by
  rw [ringChoose_add_nat_eq_ascPochhammer]
  exact div_pos (ascPochhammer_pos k (x + 1) (by linarith)) (by positivity)

private theorem ascPochhammer_eval_add_nat (m n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + n)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ n).eval (a + (m : ℝ)) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private theorem sum_range_ringChoose_add_nat (c : ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), Ring.choose (c - 1 + (t : ℝ)) t =
      Ring.choose (c + (N : ℝ)) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      show c - 1 + ((N + 1 : ℕ) : ℝ) = c + (N : ℝ) by push_cast; ring,
      show c + ((N + 1 : ℕ) : ℝ) = c + (N : ℝ) + 1 by push_cast; ring,
      Ring.choose_succ_succ]

private theorem sum_range_ringChoose_sub_mul (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Ring.choose (c + ((n - k : ℕ) : ℝ)) (n - k) * a k =
      ∑ m ∈ Finset.range (n + 1),
        Ring.choose (c - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
          (∑ k ∈ Finset.range (m + 1), a k) := by
  calc
    ∑ k ∈ Finset.range (n + 1), Ring.choose (c + ((n - k : ℕ) : ℝ)) (n - k) * a k
        = ∑ k ∈ Finset.range (n + 1),
            (∑ t ∈ Finset.range (n - k + 1), Ring.choose (c - 1 + (t : ℝ)) t) * a k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [sum_range_ringChoose_add_nat]
    _ = ∑ k ∈ Finset.range (n + 1),
            ∑ m ∈ Finset.Ico k (n + 1),
              Ring.choose (c - 1 + ((n - m : ℕ) : ℝ)) (n - m) * a k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun t _ ↦ n - t) ?_ ?_ ?_ ?_
          · intro t ht
            have ht' : t ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro t₁ ht₁ t₂ ht₂ h
            have h1 : t₁ ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
            have h2 : t₂ ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)
            omega
          · intro m hm
            rcases Finset.mem_Ico.mp hm with ⟨hkm, hmn⟩
            exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t ht
            have ht' : t ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            rw [show n - (n - t) = t by omega]
    _ = ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (m + 1),
            Ring.choose (c - 1 + ((n - m : ℕ) : ℝ)) (n - m) * a k := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨k, m⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
            exact ⟨hp.2.2, Nat.lt_succ_of_le hp.2.1⟩
          · intro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢
            exact ⟨h.2, h.1⟩
          · intro ⟨m, k⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            refine ⟨⟨k, m⟩, ?_, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
            exact ⟨by omega, Nat.lt_succ_iff.mp hp.2, hp.1⟩
          · intro _ _; rfl
    _ = ∑ m ∈ Finset.range (n + 1),
          Ring.choose (c - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
            (∑ k ∈ Finset.range (m + 1), a k) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]

private theorem ascPochhammer_chu_vandermonde (u v : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (u + v) / (k ! : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
        ((ascPochhammer ℝ (k - j)).eval u / ((k - j)! : ℝ)) *
          ((ascPochhammer ℝ j).eval v / (j ! : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    suffices hmul :
        ((k : ℝ) + 1) * ((ascPochhammer ℝ (k + 1)).eval (u + v) / ((k + 1)! : ℝ)) =
          ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 2),
            ((ascPochhammer ℝ (k + 1 - j)).eval u / ((k + 1 - j)! : ℝ)) *
              ((ascPochhammer ℝ j).eval v / (j ! : ℝ)) from
      mul_left_cancel₀ hk1 hmul
    have hlhs :
        ((k : ℝ) + 1) * ((ascPochhammer ℝ (k + 1)).eval (u + v) / ((k + 1)! : ℝ)) =
          (u + v + (k : ℝ)) * ((ascPochhammer ℝ k).eval (u + v) / (k ! : ℝ)) := by
      rw [ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast
      field_simp [hk1, (Nat.factorial_pos k).ne']
    rw [hlhs, ih, Finset.mul_sum]
    let f : ℕ → ℝ := fun j ↦
      ((ascPochhammer ℝ (k + 1 - j)).eval u / ((k + 1 - j)! : ℝ)) *
        ((ascPochhammer ℝ j).eval v / (j ! : ℝ))
    have hsplit :
        ∑ j ∈ Finset.range (k + 1),
            (u + v + (k : ℝ)) *
              (((ascPochhammer ℝ (k - j)).eval u / ((k - j)! : ℝ)) *
                ((ascPochhammer ℝ j).eval v / (j ! : ℝ))) =
          (∑ j ∈ Finset.range (k + 1), (((k - j : ℕ) : ℝ) + 1) * f j) +
          (∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * f (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = k - j + 1 := by omega
      have hcast : ((k - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hjk
      have hu : (u + ((k - j : ℕ) : ℝ)) * ((ascPochhammer ℝ (k - j)).eval u / ((k - j)! : ℝ)) =
          (((k - j : ℕ) : ℝ) + 1) *
            ((ascPochhammer ℝ (k + 1 - j)).eval u / ((k + 1 - j)! : ℝ)) := by
        rw [hsub, ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast
        have h1 : ((k - j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1, (Nat.factorial_pos (k - j)).ne']
      have hv : (v + (j : ℝ)) * ((ascPochhammer ℝ j).eval v / (j ! : ℝ)) =
          ((j : ℝ) + 1) * ((ascPochhammer ℝ (j + 1)).eval v / ((j + 1)! : ℝ)) := by
        rw [ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast
        have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1, (Nat.factorial_pos j).ne']
      simp only [f, Nat.succ_sub_succ_eq_sub]
      calc
        (u + v + (k : ℝ)) *
            (((ascPochhammer ℝ (k - j)).eval u / ((k - j)! : ℝ)) *
              ((ascPochhammer ℝ j).eval v / (j ! : ℝ)))
            = ((u + ((k - j : ℕ) : ℝ)) * ((ascPochhammer ℝ (k - j)).eval u / ((k - j)! : ℝ))) *
                ((ascPochhammer ℝ j).eval v / (j ! : ℝ)) +
              ((ascPochhammer ℝ (k - j)).eval u / ((k - j)! : ℝ)) *
                ((v + (j : ℝ)) * ((ascPochhammer ℝ j).eval v / (j ! : ℝ))) := by
              rw [← hcast]; ring
        _ = _ := by rw [hu, hv]; ring
    have hsum1 :
        ∑ j ∈ Finset.range (k + 1), (((k - j : ℕ) : ℝ) + 1) * f j =
          ∑ j ∈ Finset.range (k + 2), ((k + 1 - j : ℕ) : ℝ) * f j := by
      rw [Finset.sum_range_succ (fun j ↦ ((k + 1 - j : ℕ) : ℝ) * f j)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - j = k - j + 1 by omega]; push_cast; rfl
    have hsum2 :
        ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * f (j + 1) =
          ∑ j ∈ Finset.range (k + 2), (j : ℝ) * f j := by
      rw [Finset.sum_range_succ' (fun j ↦ (j : ℝ) * f j)]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((k + 1 - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) + 1 := by
      exact_mod_cast Nat.sub_add_cancel hj1
    calc
      ((k + 1 - j : ℕ) : ℝ) * f j + (j : ℝ) * f j
          = (((k + 1 - j : ℕ) : ℝ) + (j : ℝ)) * f j := by ring
      _ = ((k : ℝ) + 1) * f j := by rw [hcast]

private theorem ringChoose_add_nat_chu_vandermonde (x y : ℝ) (k : ℕ) :
    Ring.choose (x + y + 1 + (k : ℝ)) k =
      ∑ j ∈ Finset.range (k + 1),
        Ring.choose (x + ((k - j : ℕ) : ℝ)) (k - j) * Ring.choose (y + (j : ℝ)) j := by
  rw [ringChoose_add_nat_eq_ascPochhammer,
    show x + y + 1 + 1 = (x + 1) + (y + 1) by ring, ascPochhammer_chu_vandermonde]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ringChoose_add_nat_eq_ascPochhammer, ringChoose_add_nat_eq_ascPochhammer]

/-! ### Theorem 1: Christoffel–Darboux partial sum at `t = 1` -/

private theorem jacobiPoly_contiguous_alpha (α β : ℝ) (m : ℕ) (s : ℝ) :
    (α + β + (m : ℝ) + 2) * (jacobiPoly ℝ (α + 1) β (m + 1)).eval s -
        (β + (m : ℝ) + 1) * (jacobiPoly ℝ (α + 1) β m).eval s =
      (α + β + 2 * (m : ℝ) + 3) * (jacobiPoly ℝ α β (m + 1)).eval s := by
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  simp only [eval_finset_sum_poly, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ _ (m + 1),
    Finset.sum_range_succ _ (m + 1), add_sub_right_comm, ← Finset.sum_sub_distrib]
  have htop :
      (α + β + (m : ℝ) + 2) *
          (Ring.choose (α + 1 + ((m + 1 : ℕ) : ℝ)) (m + 1 - (m + 1)) *
            Ring.choose (((m + 1 : ℕ) : ℝ) + (α + 1) + β + ((m + 1 : ℕ) : ℝ)) (m + 1) *
            ((2 : ℝ)⁻¹ * (s - 1)) ^ (m + 1)) =
        (α + β + 2 * (m : ℝ) + 3) *
          (Ring.choose (α + ((m + 1 : ℕ) : ℝ)) (m + 1 - (m + 1)) *
            Ring.choose (((m + 1 : ℕ) : ℝ) + α + β + ((m + 1 : ℕ) : ℝ)) (m + 1) *
            ((2 : ℝ)⁻¹ * (s - 1)) ^ (m + 1)) := by
    simp only [Nat.sub_self, Ring.choose_zero_right, one_mul]
    have h := sub_mul_ringChoose_succ_left (α + β + 2 * (m : ℝ) + 2) (m + 1)
    rw [show α + β + 2 * (m : ℝ) + 2 + 1 - ((m + 1 : ℕ) : ℝ) = α + β + (m : ℝ) + 2 by
          push_cast; ring,
      show α + β + 2 * (m : ℝ) + 2 + 1 = α + β + 2 * (m : ℝ) + 3 by ring] at h
    rw [show ((m + 1 : ℕ) : ℝ) + (α + 1) + β + ((m + 1 : ℕ) : ℝ) =
          α + β + 2 * (m : ℝ) + 3 by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) + α + β + ((m + 1 : ℕ) : ℝ) =
          α + β + 2 * (m : ℝ) + 2 by push_cast; ring]
    linear_combination h * ((2 : ℝ)⁻¹ * (s - 1)) ^ (m + 1)
  rw [htop]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  set k : ℕ := m - j
  have hksub : m + 1 - j = k + 1 := by omega
  have hkj : ((k : ℝ) + (j : ℝ)) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hjm
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hksub]
  set A : ℝ := α + (m : ℝ) + 1
  set B : ℝ := (m : ℝ) + α + β + 1
  have hA1 : Ring.choose (A + 1) (k + 1) = (A + 1) / ((k : ℝ) + 1) * Ring.choose A k := by
    rw [div_mul_eq_mul_div, eq_div_iff hk1, mul_comm]; exact mul_ringChoose_succ_succ A k
  have hA2 : Ring.choose A (k + 1) = (A - (k : ℝ)) / ((k : ℝ) + 1) * Ring.choose A k := by
    rw [div_mul_eq_mul_div, eq_div_iff hk1, mul_comm]; exact mul_ringChoose_succ_right A k
  have hB : (α + β + (m : ℝ) + 2) * Ring.choose (B + (j : ℝ) + 1) j =
      (B + (j : ℝ) + 1) * Ring.choose (B + (j : ℝ)) j := by
    have h := sub_mul_ringChoose_succ_left (B + (j : ℝ)) j
    rw [show B + (j : ℝ) + 1 - (j : ℝ) = α + β + (m : ℝ) + 2 by simp [B]; ring] at h
    exact h
  rw [show α + 1 + ((m + 1 : ℕ) : ℝ) = A + 1 by simp [A]; ring,
    show α + 1 + (m : ℝ) = A by simp [A]; ring,
    show α + ((m + 1 : ℕ) : ℝ) = A by simp [A]; ring,
    show ((m + 1 : ℕ) : ℝ) + (α + 1) + β + (j : ℝ) = B + (j : ℝ) + 1 by simp [B]; ring,
    show (m : ℝ) + (α + 1) + β + (j : ℝ) = B + (j : ℝ) by simp [B]; ring,
    show ((m + 1 : ℕ) : ℝ) + α + β + (j : ℝ) = B + (j : ℝ) by simp [B]; ring,
    hA1, hA2]
  have hcalc :
      (α + β + (m : ℝ) + 2) *
          ((A + 1) / ((k : ℝ) + 1) * Ring.choose A k * Ring.choose (B + (j : ℝ) + 1) j) -
        (β + (m : ℝ) + 1) * (Ring.choose A k * Ring.choose (B + (j : ℝ)) j) =
      (α + β + 2 * (m : ℝ) + 3) *
        ((A - (k : ℝ)) / ((k : ℝ) + 1) * Ring.choose A k * Ring.choose (B + (j : ℝ)) j) := by
    have hcoeff :
        (A + 1) * (B + (j : ℝ) + 1) - ((k : ℝ) + 1) * (β + (m : ℝ) + 1) =
          (α + β + 2 * (m : ℝ) + 3) * (A - (k : ℝ)) := by
      simp only [A, B]; rw [← hkj]; ring
    field_simp [hk1]
    linear_combination
      Ring.choose A k * ((A + 1) * hB + Ring.choose (B + (j : ℝ)) j * hcoeff)
  linear_combination hcalc * ((2 : ℝ)⁻¹ * (s - 1)) ^ j

/-- Christoffel–Darboux closed form for the reproducing partial sum of Jacobi polynomials at the
right endpoint `t = 1`. -/
theorem sum_jacobiPoly_eval_one_mul_div_normalizedJacobiNormSq
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (s : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
      (jacobiPoly ℝ α β k).eval 1 * (jacobiPoly ℝ α β k).eval s /
        normalizedJacobiNormSq α β k =
      (ascPochhammer ℝ m).eval (α + β + 2) / (ascPochhammer ℝ m).eval (β + 1) *
        (jacobiPoly ℝ (α + 1) β m).eval s := by
  induction m with
  | zero =>
    simp [jacobiPoly_zero, normalizedJacobiNormSq_zero hα hβ]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, eval_one_jacobiPoly, ringChoose_add_nat_eq_ascPochhammer,
      normalizedJacobiNormSq_eq_pochhammer hα hβ (m + 1) (Or.inl (Nat.succ_ne_zero m)),
      ascPochhammer_succ_eval (n := m) (k := α + 1),
      ascPochhammer_succ_eval (n := m) (k := β + 1),
      ascPochhammer_succ_eval (n := m) (k := α + β + 2)]
    have hPa : (ascPochhammer ℝ m).eval (α + 1) ≠ 0 :=
      (ascPochhammer_pos m (α + 1) (by linarith)).ne'
    have ham1 : α + 1 + (m : ℝ) ≠ 0 := by linarith
    have hPb : (ascPochhammer ℝ m).eval (β + 1) ≠ 0 :=
      (ascPochhammer_pos m (β + 1) (by linarith)).ne'
    have hbm1 : β + 1 + (m : ℝ) ≠ 0 := by linarith
    have hfac : (((m + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    have habm : α + β + ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by push_cast; linarith
    have hab2m : α + β + 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by push_cast; linarith
    have hcontig := jacobiPoly_contiguous_alpha α β m s
    field_simp [hPa, ham1, hPb, hbm1, hfac, habm, hab2m]
    push_cast
    linear_combination -(ascPochhammer ℝ m).eval (α + β + 2) *
      (α + β + (m : ℝ) + 2) * hcontig

/-! ### Theorem 2: Critical Cesàro kernel endpoint expansion at `t = 1` -/

/-- Expansion of the critical-order Jacobi Cesàro kernel at `t = 1` in powers of `(1 + s) / 2`. -/
theorem ringChoose_mul_jacobiCesaroKernel_one_right_eq
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (s : ℝ) :
    Ring.choose (α + β + 2 + (n : ℝ)) n * jacobiCesaroKernel α β (α + β + 2) n s 1 =
      ∑ r ∈ Finset.range (n + 1),
        ((ascPochhammer ℝ (2 * r)).eval (α + β + 2) /
          ((ascPochhammer ℝ r).eval (β + 1) * (r ! : ℝ)) *
          ∑ j ∈ Finset.range (n - r + 1),
            (ascPochhammer ℝ (n - r - j)).eval (α + β + 2) / ((n - r - j)! : ℝ) *
              (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (α + β + 2 + 2 * (r : ℝ)) / (j ! : ℝ)) *
        ((1 + s) / 2) ^ r := by
  set c : ℝ := α + β + 2
  have hc : 0 < c := by linarith
  have hch_ne : Ring.choose (c + (n : ℝ)) n ≠ 0 :=
    (ringChoose_add_nat_pos (by linarith : -1 < c) n).ne'
  rw [jacobiCesaroKernel_def, ← mul_assoc, mul_inv_cancel₀ hch_ne, one_mul]
  have hstep1 :
      ∑ k ∈ Finset.range (n + 1),
          Ring.choose (c + ((n - k : ℕ) : ℝ)) (n - k) *
            ((jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval 1 /
              normalizedJacobiNormSq α β k) =
        ∑ m ∈ Finset.range (n + 1),
          ((ascPochhammer ℝ (n - m)).eval c / ((n - m)! : ℝ)) *
            ((ascPochhammer ℝ m).eval c / (ascPochhammer ℝ m).eval (β + 1) *
              (jacobiPoly ℝ (α + 1) β m).eval s) := by
    rw [sum_range_ringChoose_sub_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ringChoose_add_nat_eq_ascPochhammer, show c - 1 + 1 = c by ring]
    congr 1
    calc
      ∑ k ∈ Finset.range (m + 1),
          (jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval 1 /
            normalizedJacobiNormSq α β k
          = ∑ k ∈ Finset.range (m + 1),
              (jacobiPoly ℝ α β k).eval 1 * (jacobiPoly ℝ α β k).eval s /
                normalizedJacobiNormSq α β k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
      _ = (ascPochhammer ℝ m).eval c / (ascPochhammer ℝ m).eval (β + 1) *
            (jacobiPoly ℝ (α + 1) β m).eval s :=
            sum_jacobiPoly_eval_one_mul_div_normalizedJacobiNormSq hα hβ m s
  rw [hstep1]
  have hstep2 :
      ∀ m : ℕ,
        (ascPochhammer ℝ m).eval c / (ascPochhammer ℝ m).eval (β + 1) *
            (jacobiPoly ℝ (α + 1) β m).eval s =
          ∑ r ∈ Finset.range (m + 1),
            (ascPochhammer ℝ (2 * r)).eval c /
                ((ascPochhammer ℝ r).eval (β + 1) * (r ! : ℝ)) *
              ((-1 : ℝ) ^ (m - r) *
                (ascPochhammer ℝ (m - r)).eval (c + 2 * (r : ℝ)) / ((m - r)! : ℝ)) *
              ((1 + s) / 2) ^ r := by
    intro m
    have hneg : (jacobiPoly ℝ (α + 1) β m).eval s =
        (-1 : ℝ) ^ m * (jacobiPoly ℝ β (α + 1) m).eval (-s) := by
      simpa using jacobiPoly_eval_neg (K := ℝ) (α + 1) β m (-s)
    rw [hneg, jacobiPoly_eq_sum_sub_one]
    simp only [eval_finset_sum_poly, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hneg_pow : ((2 : ℝ)⁻¹ * (-s - 1)) ^ r = (-1 : ℝ) ^ r * ((1 + s) / 2) ^ r := by
      rw [show (2 : ℝ)⁻¹ * (-s - 1) = (-1 : ℝ) * ((1 + s) / 2) by ring, mul_pow]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (m - r) := by
      calc
        (-1 : ℝ) ^ m * (-1 : ℝ) ^ r
            = (-1 : ℝ) ^ (m - r + r) * (-1 : ℝ) ^ r := by rw [Nat.sub_add_cancel hrm]
        _ = (-1 : ℝ) ^ (m - r) * ((-1 : ℝ) * (-1 : ℝ)) ^ r := by rw [pow_add, mul_pow]; ring
        _ = (-1 : ℝ) ^ (m - r) := by norm_num
    have hch1 : Ring.choose (β + (m : ℝ)) (m - r) =
        (ascPochhammer ℝ (m - r)).eval (β + 1 + (r : ℝ)) / ((m - r)! : ℝ) := by
      rw [show β + (m : ℝ) = (β + (r : ℝ)) + ((m - r : ℕ) : ℝ) by
            have : (r : ℝ) + ((m - r : ℕ) : ℝ) = (m : ℝ) := by
              exact_mod_cast Nat.add_sub_cancel' hrm
            linarith,
        ringChoose_add_nat_eq_ascPochhammer, show β + (r : ℝ) + 1 = β + 1 + (r : ℝ) by ring]
    have hch2 : Ring.choose ((m : ℝ) + β + (α + 1) + (r : ℝ)) r =
        (ascPochhammer ℝ r).eval (c + (m : ℝ)) / (r ! : ℝ) := by
      rw [show (m : ℝ) + β + (α + 1) + (r : ℝ) = (c - 1 + (m : ℝ)) + (r : ℝ) by simp [c]; ring,
        ringChoose_add_nat_eq_ascPochhammer, show c - 1 + (m : ℝ) + 1 = c + (m : ℝ) by ring]
    have hPb_split : (ascPochhammer ℝ m).eval (β + 1) =
        (ascPochhammer ℝ r).eval (β + 1) * (ascPochhammer ℝ (m - r)).eval (β + 1 + (r : ℝ)) := by
      rw [← ascPochhammer_eval_add_nat, Nat.add_sub_cancel' hrm]
    have hPc_split : (ascPochhammer ℝ m).eval c * (ascPochhammer ℝ r).eval (c + (m : ℝ)) =
        (ascPochhammer ℝ (2 * r)).eval c *
          (ascPochhammer ℝ (m - r)).eval (c + 2 * (r : ℝ)) := by
      rw [← ascPochhammer_eval_add_nat, show m + r = 2 * r + (m - r) by omega,
        ascPochhammer_eval_add_nat]
      push_cast; rfl
    have hPbr : (ascPochhammer ℝ r).eval (β + 1) ≠ 0 :=
      (ascPochhammer_pos r (β + 1) (by linarith)).ne'
    have hPbmr : (ascPochhammer ℝ (m - r)).eval (β + 1 + (r : ℝ)) ≠ 0 :=
      (ascPochhammer_pos (m - r) (β + 1 + (r : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
    have hfacr : ((r ! : ℕ) : ℝ) ≠ 0 := by positivity
    have hfacmr : (((m - r)! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hneg_pow, hch1, hch2, hPb_split]
    field_simp [hPbr, hPbmr, hfacr, hfacmr]
    calc
      (ascPochhammer ℝ m).eval c * (-1 : ℝ) ^ m * (ascPochhammer ℝ r).eval (c + (m : ℝ)) *
          (-1 : ℝ) ^ r * ((1 + s) / 2) ^ r
          = ((ascPochhammer ℝ m).eval c * (ascPochhammer ℝ r).eval (c + (m : ℝ))) *
              ((-1 : ℝ) ^ m * (-1 : ℝ) ^ r) * ((1 + s) / 2) ^ r := by ring
      _ = ((1 + s) / 2) ^ r * (ascPochhammer ℝ (2 * r)).eval c * (-1 : ℝ) ^ (m - r) *
            (ascPochhammer ℝ (m - r)).eval (c + (r : ℝ) * 2) := by
          rw [hPc_split, hsign, mul_comm (2 : ℝ) (r : ℝ)]; ring
  calc
    ∑ m ∈ Finset.range (n + 1),
        ((ascPochhammer ℝ (n - m)).eval c / ((n - m)! : ℝ)) *
          ((ascPochhammer ℝ m).eval c / (ascPochhammer ℝ m).eval (β + 1) *
            (jacobiPoly ℝ (α + 1) β m).eval s)
        = ∑ m ∈ Finset.range (n + 1),
            ∑ r ∈ Finset.range (m + 1),
              ((ascPochhammer ℝ (n - m)).eval c / ((n - m)! : ℝ)) *
                ((ascPochhammer ℝ (2 * r)).eval c /
                    ((ascPochhammer ℝ r).eval (β + 1) * (r ! : ℝ)) *
                  ((-1 : ℝ) ^ (m - r) *
                    (ascPochhammer ℝ (m - r)).eval (c + 2 * (r : ℝ)) / ((m - r)! : ℝ)) *
                  ((1 + s) / 2) ^ r) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hstep2 m, Finset.mul_sum]
    _ = ∑ r ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n - r + 1),
            ((ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ)) *
              ((ascPochhammer ℝ (2 * r)).eval c /
                  ((ascPochhammer ℝ r).eval (β + 1) * (r ! : ℝ)) *
                ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ)) *
                ((1 + s) / 2) ^ r) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨m, r⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            exact ⟨by omega, by omega⟩
          · intro ⟨m₁, r₁⟩ hp₁ ⟨m₂, r₂⟩ hp₂ h
            simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢
            exact ⟨by omega, h.1⟩
          · intro ⟨r, j⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            refine ⟨⟨r + j, r⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
            · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
              exact Nat.add_sub_cancel_left r j
          · intro ⟨m, r⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            rw [show n - r - (m - r) = n - m by omega]
    _ = ∑ r ∈ Finset.range (n + 1),
          ((ascPochhammer ℝ (2 * r)).eval c / ((ascPochhammer ℝ r).eval (β + 1) * (r ! : ℝ)) *
            ∑ j ∈ Finset.range (n - r + 1),
              (ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ) *
                (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ)) *
          ((1 + s) / 2) ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Theorem 3: Beta-integral parameter lift from `1/2` to `β + 1` -/

/-- Fractional Beta-integral positivity lift: if `∑ r ≤ n, a r / (1/2)_r * x^r ≥ 0` on `[0, 1]`,
then `∑ r ≤ n, a r / (β + 1)_r * y^r ≥ 0` for every `-1/2 ≤ β` and `y ∈ [0, 1]`. -/
theorem sum_div_ascPochhammer_nonneg_of_half
    (a : ℕ → ℝ) (n : ℕ) {β y : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ∑ r ∈ Finset.range (n + 1), a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * x ^ r) :
    0 ≤ ∑ r ∈ Finset.range (n + 1), a r / (ascPochhammer ℝ r).eval (β + 1) * y ^ r := by
  rcases hβ.eq_or_lt with rfl | hβlt
  · rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]; exact h y hy
  set α' : ℝ := -(1 / 2)
  set β' : ℝ := β - 1 / 2
  have hα' : -1 < α' := by dsimp only [α']; norm_num
  have hβ' : -1 < β' := by dsimp only [α', β'] at *; linarith
  have hα'1 : α' + 1 = 1 / 2 := by dsimp only [α']; norm_num
  have hαβ'2 : α' + β' + 2 = β + 1 := by dsimp only [α', β']; ring
  have hterm_int : ∀ r : ℕ,
      IntervalIntegrable
        (fun t : ℝ ↦
          (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
            (t ^ α' * (1 - t) ^ β')) volume 0 1 := by
    intro r
    have hbase : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (α' + (r : ℝ)) * (1 - t) ^ β') volume 0 1 := by
      have hi := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
        (a := α' + (r : ℝ) + 1) (b := β' + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith) (u := 0) (v := 1)
      simpa only [add_sub_cancel_right] using hi
    refine (hbase.const_mul (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * y ^ r)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [mul_pow, Real.rpow_add ht.1, Real.rpow_natCast]; ring
  have hterm_eq : ∀ r : ℕ,
      a r / (ascPochhammer ℝ r).eval (β + 1) * y ^ r =
        jacobiBetaConst α' β' *
          ∫ t in (0 : ℝ)..1,
            (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
              (t ^ α' * (1 - t) ^ β') := by
    intro r
    have hcongr :
        ∫ t in (0 : ℝ)..1,
            (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
              (t ^ α' * (1 - t) ^ β') =
          (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * y ^ r) *
            ∫ t in (0 : ℝ)..1, t ^ (α' + (r : ℝ)) * (1 - t) ^ β' := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [mul_pow, Real.rpow_add ht.1, Real.rpow_natCast]; ring
    rw [hcongr, intervalIntegral_rpow_one_sub_rpow (by linarith : -1 < α' + (r : ℝ)) hβ']
    have hratio := jacobiBetaConst_div_add_nat hα' hβ' r
    rw [hα'1, hαβ'2] at hratio
    have hhalf_ne : (ascPochhammer ℝ r).eval (1 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_pos r (1 / 2 : ℝ) (by norm_num)).ne'
    calc
      a r / (ascPochhammer ℝ r).eval (β + 1) * y ^ r
          = (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * y ^ r) *
              ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) / (ascPochhammer ℝ r).eval (β + 1)) := by
            field_simp [hhalf_ne]
      _ = (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * y ^ r) *
            (jacobiBetaConst α' β' / jacobiBetaConst (α' + (r : ℝ)) β') := by rw [hratio]
      _ = jacobiBetaConst α' β' *
            ((a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * y ^ r) *
              (jacobiBetaConst (α' + (r : ℝ)) β')⁻¹) := by rw [div_eq_mul_inv]; ring
  have hsum_eq :
      ∑ r ∈ Finset.range (n + 1), a r / (ascPochhammer ℝ r).eval (β + 1) * y ^ r =
        jacobiBetaConst α' β' *
          ∫ t in (0 : ℝ)..1,
            (∑ r ∈ Finset.range (n + 1),
              a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
              (t ^ α' * (1 - t) ^ β') := by
    calc
      ∑ r ∈ Finset.range (n + 1), a r / (ascPochhammer ℝ r).eval (β + 1) * y ^ r
          = ∑ r ∈ Finset.range (n + 1),
              jacobiBetaConst α' β' *
                ∫ t in (0 : ℝ)..1,
                  (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
                    (t ^ α' * (1 - t) ^ β') := Finset.sum_congr rfl fun r _ ↦ hterm_eq r
      _ = jacobiBetaConst α' β' *
            ∑ r ∈ Finset.range (n + 1),
              ∫ t in (0 : ℝ)..1,
                (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
                  (t ^ α' * (1 - t) ^ β') := by rw [← Finset.mul_sum]
      _ = jacobiBetaConst α' β' *
            ∫ t in (0 : ℝ)..1,
              ∑ r ∈ Finset.range (n + 1),
                (a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (t * y) ^ r) *
                  (t ^ α' * (1 - t) ^ β') := by
            rw [← intervalIntegral_sum_range _ 0 1 (n + 1) fun r _ ↦ hterm_int r]
      _ = _ := by
            congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [← Finset.sum_mul]
  rw [hsum_eq]
  refine mul_nonneg (jacobiBetaConst_pos hα' hβ').le ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
  have hty : t * y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 hy.1, by nlinarith [ht.1, ht.2, hy.1, hy.2]⟩
  exact mul_nonneg (h (t * y) hty)
    (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))

/-! ### Theorem 4: Cesàro `(C, δ)` monotonicity (`δ₁ ≤ δ₂`) -/

/-- Monotonicity of nonnegativity of the Jacobi Cesàro kernel in the order `δ`: if `-1 < δ₁ ≤ δ₂`
and `jacobiCesaroKernel α β δ₁ m s t ≥ 0` for all `m ≤ n`, then
`jacobiCesaroKernel α β δ₂ n s t ≥ 0`. -/
theorem jacobiCesaroKernel_nonneg_of_le
    {α β δ₁ δ₂ : ℝ} (hδ₁ : -1 < δ₁) (hδ : δ₁ ≤ δ₂) (n : ℕ) (s t : ℝ)
    (h : ∀ m ≤ n, 0 ≤ jacobiCesaroKernel α β δ₁ m s t) :
    0 ≤ jacobiCesaroKernel α β δ₂ n s t := by
  rcases hδ.eq_or_lt with rfl | hδlt
  · exact h n le_rfl
  let a : ℕ → ℝ := fun k ↦
    (jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t / normalizedJacobiNormSq α β k
  have hrepr :
      jacobiCesaroKernel α β δ₂ n s t =
        (Ring.choose (δ₂ + (n : ℝ)) n)⁻¹ *
          ∑ m ∈ Finset.range (n + 1),
            Ring.choose (δ₂ - δ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
              Ring.choose (δ₁ + (m : ℝ)) m * jacobiCesaroKernel α β δ₁ m s t := by
    rw [jacobiCesaroKernel_def]
    congr 1
    calc
      ∑ k ∈ Finset.range (n + 1), Ring.choose (δ₂ + ((n - k : ℕ) : ℝ)) (n - k) * a k
          = ∑ k ∈ Finset.range (n + 1),
              (∑ j ∈ Finset.range (n - k + 1),
                Ring.choose (δ₂ - δ₁ - 1 + ((n - k - j : ℕ) : ℝ)) (n - k - j) *
                  Ring.choose (δ₁ + (j : ℝ)) j) * a k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcv := ringChoose_add_nat_chu_vandermonde (δ₂ - δ₁ - 1) δ₁ (n - k)
            rw [show δ₂ - δ₁ - 1 + δ₁ + 1 = δ₂ by ring] at hcv
            rw [hcv]
      _ = ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n - k + 1),
              Ring.choose (δ₂ - δ₁ - 1 + ((n - k - j : ℕ) : ℝ)) (n - k - j) *
                Ring.choose (δ₁ + (j : ℝ)) j * a k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
      _ = ∑ m ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (m + 1),
              Ring.choose (δ₂ - δ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
                Ring.choose (δ₁ + ((m - k : ℕ) : ℝ)) (m - k) * a k := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro ⟨k, j⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
              exact ⟨by omega, by omega⟩
            · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
              exact ⟨heq.2, by omega⟩
            · intro ⟨m, k⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range] at hp
              refine ⟨⟨k, m - k⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
              · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
                exact Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hp.2)
            · intro ⟨k, j⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range] at hp
              rw [show n - (k + j) = n - k - j by omega, Nat.add_sub_cancel_left k j]
      _ = ∑ m ∈ Finset.range (n + 1),
            Ring.choose (δ₂ - δ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
              Ring.choose (δ₁ + (m : ℝ)) m * jacobiCesaroKernel α β δ₁ m s t := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hcm : Ring.choose (δ₁ + (m : ℝ)) m ≠ 0 := (ringChoose_add_nat_pos hδ₁ m).ne'
            rw [jacobiCesaroKernel_def, mul_assoc, ← mul_assoc (Ring.choose (δ₁ + (m : ℝ)) m),
              mul_inv_cancel₀ hcm, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrepr]
  refine mul_nonneg (inv_nonneg.mpr (ringChoose_add_nat_pos (by linarith) n).le) ?_
  refine Finset.sum_nonneg fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact mul_nonneg
    (mul_nonneg (ringChoose_add_nat_pos (by linarith : -1 < δ₂ - δ₁ - 1) (n - m)).le
      (ringChoose_add_nat_pos hδ₁ m).le)
    (h m hmn)

/-! ### Theorem 5: Koornwinder 2D integral representation of `jacobiCesaroKernel` -/

/-- Koornwinder positive-product representation expressing `jacobiCesaroKernel α β δ n s t` as
the `jacobiProductWeight α β`-average of the endpoint kernel at `t = 1` for `-1 / 2 < β < α`. -/
theorem jacobiCesaroKernel_eq_integral_one_right
    {α β : ℝ} (hβ : -(1 / 2 : ℝ) < β) (hβα : β < α) (δ : ℝ) (n : ℕ)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    jacobiCesaroKernel α β δ n s t =
      jacobiProductNormConst α β *
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi,
          jacobiCesaroKernel α β δ n (jacobiProductArg s t p.1 p.2) 1 *
            jacobiProductWeight α β p := by
  have hα : -1 < α := by linarith
  have hβ' : (-1 / 2 : ℝ) < β := by linarith
  have hcont_arg : Continuous (fun p : ℝ × ℝ ↦ jacobiProductArg s t p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ jacobiProductArg s t p.1 p.2) =
        fun p : ℝ × ℝ ↦
          (1 + s) * (1 + t) / 2 + p.1 ^ 2 * ((1 - s) * (1 - t) / 2) +
            p.1 * Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos p.2 - 1 := by
      ext p; exact jacobiProductArg_def s t p.1 p.2
    rw [hfun]; fun_prop
  let D : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi
  let term : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
      ((jacobiPoly ℝ α β k).eval (jacobiProductArg s t p.1 p.2) *
        (jacobiPoly ℝ α β k).eval 1 / normalizedJacobiNormSq α β k) *
      jacobiProductWeight α β p
  have hterm_int : ∀ k : ℕ, IntegrableOn (term k) D volume := by
    intro k
    have hg : Continuous (fun p : ℝ × ℝ ↦
        Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
          ((jacobiPoly ℝ α β k).eval (jacobiProductArg s t p.1 p.2) *
            (jacobiPoly ℝ α β k).eval 1 / normalizedJacobiNormSq α β k)) := by
      have hpoly : Continuous (fun p : ℝ × ℝ ↦
          (jacobiPoly ℝ α β k).eval (jacobiProductArg s t p.1 p.2)) :=
        (jacobiPoly ℝ α β k).continuous.comp hcont_arg
      fun_prop
    have hi := Polynomial.JacobiProduct.integrableOn_cont_mul_weight
      hβ' hβα (2 * β + 1) (by linarith) hg
    refine hi.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    simp only [term, jacobiProductWeight_def]
  have hterm_eq : ∀ k : ℕ,
      Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
          ((jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t /
            normalizedJacobiNormSq α β k) =
        jacobiProductNormConst α β * ∫ p in D, term k p := by
    intro k
    have hP1_ne : (jacobiPoly ℝ α β k).eval 1 ≠ 0 := by
      rw [eval_one_jacobiPoly]; exact (ringChoose_add_nat_pos hα k).ne'
    have hkoor := jacobiPoly_div_eval_one_mul_eq_integral hβ' hβα k hs ht
    have hprod :
        (jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t =
          jacobiProductNormConst α β *
            ∫ p in D,
              ((jacobiPoly ℝ α β k).eval (jacobiProductArg s t p.1 p.2) *
                (jacobiPoly ℝ α β k).eval 1) * jacobiProductWeight α β p := by
      have hmul := congrArg (fun z ↦ ((jacobiPoly ℝ α β k).eval 1) ^ 2 * z) hkoor
      have hlhs : ((jacobiPoly ℝ α β k).eval 1) ^ 2 *
          ((jacobiPoly ℝ α β k).eval s / (jacobiPoly ℝ α β k).eval 1 *
            ((jacobiPoly ℝ α β k).eval t / (jacobiPoly ℝ α β k).eval 1)) =
          (jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t := by field_simp [hP1_ne]
      rw [hlhs] at hmul
      rw [hmul, mul_left_comm, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun
        (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
      field_simp [hP1_ne]
    rw [hprod]
    set c : ℝ := Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) / normalizedJacobiNormSq α β k
    calc
      Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
          (jacobiProductNormConst α β *
            (∫ p in D,
              (jacobiPoly ℝ α β k).eval (jacobiProductArg s t p.1 p.2) *
                (jacobiPoly ℝ α β k).eval 1 * jacobiProductWeight α β p) /
            normalizedJacobiNormSq α β k)
          = jacobiProductNormConst α β *
              (c * ∫ p in D,
                (jacobiPoly ℝ α β k).eval (jacobiProductArg s t p.1 p.2) *
                  (jacobiPoly ℝ α β k).eval 1 * jacobiProductWeight α β p) := by
            simp only [c]; ring
      _ = jacobiProductNormConst α β * ∫ p in D, term k p := by
            rw [← MeasureTheory.integral_const_mul]
            congr 1
            refine MeasureTheory.setIntegral_congr_fun
              (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
            simp only [term, c]; ring
  rw [jacobiCesaroKernel_def]
  calc
    (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
            ((jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t /
              normalizedJacobiNormSq α β k)
        = (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
            ∑ k ∈ Finset.range (n + 1), jacobiProductNormConst α β * ∫ p in D, term k p := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm_eq k
    _ = jacobiProductNormConst α β *
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ *
            ∑ k ∈ Finset.range (n + 1), ∫ p in D, term k p) := by
          rw [← Finset.mul_sum]; ring
    _ = jacobiProductNormConst α β *
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ *
            ∫ p in D, ∑ k ∈ Finset.range (n + 1), term k p) := by
          rw [← setIntegral_sum_range D term (n + 1) fun k _ ↦ hterm_int k]
    _ = jacobiProductNormConst α β *
          ∫ p in D,
            jacobiCesaroKernel α β δ n (jacobiProductArg s t p.1 p.2) 1 *
              jacobiProductWeight α β p := by
          rw [← MeasureTheory.integral_const_mul]
          congr 1
          refine MeasureTheory.setIntegral_congr_fun
            (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
          rw [jacobiCesaroKernel_def, mul_assoc, ← Finset.sum_mul]

end PaperLib.Polynomial
