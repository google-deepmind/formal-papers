module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Boundary Reductions and Limit Theorems for Appell's $F_1$

This module establishes boundary reductions, joint-limit continuity at $(1, 1)$, and
concrete/sharpness witnesses for Appell's first hypergeometric function `Hypergeometric.appellF1`
under standard Lean axioms:

1. **Complex boundary reductions (`namespace Complex`)**: absolute and unconditional summability
   at `z = 1` when `‖w‖ < 1` and `0 < (c - a - b₂).re`, reduction of `F₁(a; b₁, b₂; c; w, 1)` to
   `(Γ(c) Γ(c - a - b₂) / (Γ(c - a) Γ(c - b₂))) * ₂F₁(a, b₁; c - b₂; w)` and
   `₂F₁(a, b₂; c; 1) * ₂F₁(a, b₁; c - b₂; w)`, absolute summability at `(1, 1)` when
   `0 < (c - a).re - max b₁.re 0 - max b₂.re 0`, Gauss evaluation at `(1, 1)`, and diagonal
   reduction at `(-1, -1)`.
2. **Real boundary reductions and joint limit (`namespace Real`)**: real analogues of the `z = 1`,
   `(1, 1)`, and `(-1, -1)` formulas, plus the dominated-convergence limit
   `Real.tendsto_appellF1_one_one` as `(w u, z u) → (1, 1)` with `|w u| ≤ 1`, `|z u| ≤ 1`.
3. **Non-vacuity and sharpness witnesses**: concrete evaluations at `(1, 1)`, `(1/2, 1)`, and
   `(-1, -1)`, together with divergence counterexamples at `c - a - b₁ - b₂ = 0` and `|w| = 1`.

## Main declarations

* `Complex.summable_norm_appellF1Term_one_right`, `Complex.summable_appellF1Term_one_right`,
  `Complex.appellF1_one_right_of_summable`, `Complex.appellF1_one_right`,
  `Complex.appellF1_one_right_eq_ordinaryHypergeometric_mul`,
  `Complex.summable_norm_appellF1Term_one_one`, `Complex.summable_appellF1Term_one_one`,
  `Complex.appellF1_one_one`, `Complex.appellF1_neg_one_neg_one`.
* `Real.summable_norm_appellF1Term_one_right`, `Real.summable_appellF1Term_one_right`,
  `Real.appellF1_one_right_of_summable`, `Real.appellF1_one_right`,
  `Real.appellF1_one_right_eq_ordinaryHypergeometric_mul`,
  `Real.summable_norm_appellF1Term_one_one`, `Real.summable_appellF1Term_one_one`,
  `Real.appellF1_one_one`, `Real.tendsto_appellF1_one_one`, `Real.appellF1_neg_one_neg_one`.
* `Real.appellF1_one_one_witness`, `Real.appellF1_one_right_witness`,
  `Real.appellF1_neg_one_neg_one_witness`, `Real.not_summable_appellF1Term_one_one`,
  `Real.not_summable_appellF1Term_one_zero`.

## References

* Malte Henkel, Stoimen Stoimenov, *Critical ageing correlators from Schrödinger-invariance*,
  arXiv:2505.22301 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

section Helpers

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ofReal_eval_ascPochhammer (k : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ascPochhammer_eval_ne_zero_of_add_ne_zero {K : Type*} [Field K] {c : K}
    (hc : ∀ n : ℕ, c + n ≠ 0) (N : ℕ) : (ascPochhammer K N).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma exists_le_mul_pow_of_step {f : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ n, 0 ≤ f n) (K : ℕ) (hstep : ∀ N, K ≤ N → f (N + 1) ≤ r * f N) :
    ∃ C > 0, ∀ N : ℕ, f N ≤ C * r ^ N := by
  let C : ℝ := 1 + ∑ k ∈ range (K + 1), f k
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), f k := sum_nonneg fun k _ ↦ hf k
  refine ⟨C, by dsimp [C]; linarith, fun N ↦ ?_⟩
  induction N with
  | zero =>
    have hle : f 0 ≤ ∑ k ∈ range (K + 1), f k :=
      single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.zero_lt_succ K))
    dsimp [C]; linarith [pow_zero r]
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · have hle : f (N + 1) ≤ ∑ k ∈ range (K + 1), f k :=
        single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.lt_succ_of_le hNK))
      have hpow : (1 : ℝ) ≤ r ^ (N + 1) := one_le_pow₀ hr
      dsimp [C]; nlinarith
    · calc f (N + 1) ≤ r * f N := hstep N (by omega)
        _ ≤ r * (C * r ^ N) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * r ^ (N + 1) := by rw [pow_succ]; ring

private lemma exists_norm_ascPochhammer_div_factorial_le {𝕂 : Type*} [RCLike 𝕂] (u : 𝕂)
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, ‖(ascPochhammer 𝕂 N).eval u‖ / (N ! : ℝ) ≤ C * (1 + η) ^ N := by
  let r : ℕ → ℝ := fun N ↦ ‖(ascPochhammer 𝕂 N).eval u‖ / (N ! : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt (‖u‖ / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) K fun N hKN ↦ ?_
  have hfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrec : r (N + 1) = r N * (‖u + (N : 𝕂)‖ / ((N : ℝ) + 1)) := by
    dsimp only [r]
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hfac_pos.ne', hN1_pos.ne']
  have hKN1 : (K : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ N + 1)
  have huN : ‖u‖ ≤ η * ((N : ℝ) + 1) :=
    ((div_lt_iff₀ hη).mp hK).le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN1 hη.le)
  have hstep : ‖u + (N : 𝕂)‖ / ((N : ℝ) + 1) ≤ 1 + η := by
    rw [div_le_iff₀ hN1_pos]
    calc ‖u + (N : 𝕂)‖ ≤ ‖u‖ + ‖(N : 𝕂)‖ := norm_add_le u (N : 𝕂)
      _ = ‖u‖ + (N : ℝ) := by rw [RCLike.norm_natCast]
      _ ≤ η * ((N : ℝ) + 1) + ((N : ℝ) + 1) := by linarith
      _ = (1 + η) * ((N : ℝ) + 1) := by ring
  change r (N + 1) ≤ (1 + η) * r N
  rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep
    (div_nonneg (norm_nonneg ((ascPochhammer 𝕂 N).eval u)) (Nat.cast_nonneg N !))

private lemma summable_prod_of_zero_right {f : ℕ × ℕ → ℝ}
    (h0 : Summable (fun m : ℕ ↦ f (m, 0)))
    (h1 : Summable (fun p : ℕ × ℕ ↦ f (p.1, p.2 + 1))) :
    Summable f := by
  let f0 : ℕ × ℕ → ℝ := fun p ↦ if p.2 = 0 then f p else 0
  let f1 : ℕ × ℕ → ℝ := fun p ↦ if p.2 = 0 then 0 else f p
  have hf : f = f0 + f1 := by ext p; by_cases hp : p.2 = 0 <;> simp [f0, f1, hp]
  have hs0 : Summable f0 := by
    refine ((Function.Injective.summable_iff (f := f0) (g := fun m : ℕ ↦ (m, 0))
      (fun _ _ h ↦ (Prod.mk.inj h).1) ?_).mp (h0.congr fun m ↦ by simp [f0]))
    rintro ⟨m, n⟩ hmn
    by_cases hn : n = 0
    · exact False.elim (hmn ⟨m, Prod.ext rfl hn.symm⟩)
    · simp [f0, hn]
  have hs1 : Summable f1 := by
    refine ((Function.Injective.summable_iff (f := f1) (g := fun p : ℕ × ℕ ↦ (p.1, p.2 + 1))
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)) ?_).mp
      (h1.congr fun p ↦ by simp [f1]))
    rintro ⟨m, (_ | k)⟩ hmn
    · simp [f1]
    · exact False.elim (hmn ⟨(m, k), rfl⟩)
  rw [hf]
  exact hs0.add hs1

private lemma summable_prod_of_slices {f : ℕ × ℕ → ℝ}
    (h0 : Summable (fun n : ℕ ↦ f (0, n)))
    (h1 : Summable (fun m : ℕ ↦ f (m, 0)))
    (h2 : Summable (fun p : ℕ × ℕ ↦ f (p.1 + 1, p.2 + 1))) :
    Summable f := by
  refine summable_prod_of_zero_right h1 ?_
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  refine summable_prod_of_zero_right (((summable_nat_add_iff 1).mpr h0).congr fun _ ↦ rfl) ?_
  exact ((Equiv.prodComm ℕ ℕ).summable_iff.mpr h2).congr fun _ ↦ rfl

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w + (k : ℂ) ≠ 0 := by
  intro h
  have hre : w.re + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ofReal_appellF1Coeff (a b₁ b₂ c : ℝ) (m n : ℕ) :
    ((Hypergeometric.appellF1Coeff a b₁ b₂ c m n : ℝ) : ℂ) =
      Hypergeometric.appellF1Coeff (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (c : ℂ) m n := by
  simp only [Hypergeometric.appellF1Coeff_apply, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, ofReal_eval_ascPochhammer]

private lemma appellF1_ofReal_eq (a b₁ b₂ c w z : ℝ) :
    ((Hypergeometric.appellF1 a b₁ b₂ c w z : ℝ) : ℂ) =
      Hypergeometric.appellF1 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (c : ℂ) (w : ℂ) (z : ℂ) := by
  rw [Hypergeometric.appellF1_eq_tsum_prod, Hypergeometric.appellF1_eq_tsum_prod,
    Complex.ofReal_tsum]
  refine tsum_congr fun p ↦ ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ofReal_appellF1Coeff]

private lemma tsum_prod_eq_tsum_antidiagonal {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [T3Space α] [ContinuousAdd α] {F : ℕ × ℕ → α} (hF : Summable F) :
    ∑' p : ℕ × ℕ, F p = ∑' k : ℕ, ∑ ij ∈ antidiagonal k, F ij := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF).tsum_sigma'
    fun _ ↦ (hasSum_fintype _).summable).trans <|
    tsum_congr fun k ↦ (tsum_fintype (L := .unconditional _) _).trans
      (Finset.sum_finset_coe F (antidiagonal k))

private lemma choose_eq_factorial_mul_inv {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) * ((k ! : K)⁻¹ * ((n - k)! : K)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [← hcast]
  field_simp [hk_ne, hnk_ne]

private lemma appellF1_diag_of_summable {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] [TopologicalSpace 𝕂]
    [IsTopologicalRing 𝕂] [T3Space 𝕂] (α β β' γ x : 𝕂)
    (hs : Summable (fun p : ℕ × ℕ ↦
      Hypergeometric.appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * x ^ p.2)) :
    Hypergeometric.appellF1 α β β' γ x x = ordinaryHypergeometric α (β + β') γ x := by
  rw [Hypergeometric.appellF1_eq_tsum_prod, tsum_prod_eq_tsum_antidiagonal hs,
    ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n ↦ Hypergeometric.appellF1Coeff α β β' γ m n * x ^ m * x ^ n)]
  have hk_ne : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hterm : ∀ m ∈ range (k + 1),
      Hypergeometric.appellF1Coeff α β β' γ m (k - m) * x ^ m * x ^ (k - m) =
        ((k ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval α * ((ascPochhammer 𝕂 k).eval γ)⁻¹ * x ^ k) *
          ((k.choose m : 𝕂) * (ascPochhammer 𝕂 m).eval β *
            (ascPochhammer 𝕂 (k - m)).eval β') := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpow : x ^ m * x ^ (k - m) = x ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
    have hchoose := choose_eq_factorial_mul_inv (K := 𝕂) hmk
    rw [mul_assoc (Hypergeometric.appellF1Coeff _ _ _ _ _ _), hpow,
      Hypergeometric.appellF1Coeff_apply, Nat.add_sub_of_le hmk, hchoose]
    field_simp [hk_ne]
  rw [sum_congr rfl hterm, ← mul_sum, ← ascPochhammer_eval_add_eq_sum β β' k, smul_eq_mul]
  ring

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, ofReal_eval_ascPochhammer]

end Helpers

/-! ### 1. Complex Boundary Reductions -/

namespace Complex

open Hypergeometric

private lemma isEquivalent_ascPochhammer_div (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0)
    (ha : ∀ k : ℕ, a ≠ -k) :
    (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c) ~[atTop]
      fun k : ℕ ↦ (Gamma c / Gamma a) * (k : ℂ) ^ (a - c) := by
  have hc' : ∀ k : ℕ, c ≠ -k := fun k hk ↦ hc k (by linear_combination hk)
  have hGa := Gamma_ne_zero ha
  have hGc := Gamma_ne_zero hc'
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ Gamma c / Gamma a)).mul
    ((isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
      (isEquivalent_Gamma_natCast_add_one_add (c - 1)))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hGck_ne : Gamma (c + k) ≠ 0 :=
      Gamma_ne_zero fun j hj ↦ hc (k + j) (by push_cast; linear_combination hj)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show (k : ℂ) + 1 + (a - 1) = a + k by ring,
      show (k : ℂ) + 1 + (c - 1) = c + k by ring,
      ← Gamma_add_nat_div_Gamma_eq a ha, ← Gamma_add_nat_div_Gamma_eq c hc']
    field_simp [hGa, hGc, hGck_ne]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply]
    congr 1
    rw [show (k : ℂ) ^ (a - 1) * (k ! : ℂ) / ((k : ℂ) ^ (c - 1) * (k ! : ℂ)) =
        (k : ℂ) ^ (a - 1) / (k : ℂ) ^ (c - 1) by field_simp [hfac],
      ← cpow_sub _ _ hk_ne]
    congr 1; ring

private lemma exists_norm_ascPochhammer_div_le_rpow (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) :
    ∃ M ≥ 0, ∀ k : ℕ, 1 ≤ k →
      ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c‖ ≤ M * (k : ℝ) ^ (a.re - c.re) := by
  have h_asymp : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ k : ℕ, K ≤ k →
      ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c‖ ≤
        C * (k : ℝ) ^ (a.re - c.re) := by
    by_cases ha : ∃ j : ℕ, a = -j
    · obtain ⟨j, rfl⟩ := ha
      refine ⟨0, j + 1, le_rfl, fun k hk ↦ ?_⟩
      simp [ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) (by omega : j < k)]
    · push Not at ha
      have hbig : (fun k : ℕ ↦ ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c‖)
          =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (a.re - c.re) := by
        refine (isEquivalent_ascPochhammer_div a hc ha).isBigO.norm_left.trans ?_
        refine Asymptotics.IsBigO.of_bound ‖Gamma c / Gamma a‖ ?_
        filter_upwards [eventually_ne_atTop 0] with k hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hk_pos, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hk_pos _), sub_re]
      obtain ⟨C, hC_ev⟩ := hbig.bound
      obtain ⟨K, hK⟩ := eventually_atTop.mp hC_ev
      refine ⟨max C 0, K, le_max_right C 0, fun k hk ↦ ?_⟩
      have h := hK k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  obtain ⟨C, K, hC0, hK⟩ := h_asymp
  let M : ℝ := C + ∑ j ∈ range K,
    if j = 0 then 0 else
      ‖(ascPochhammer ℂ j).eval a / (ascPochhammer ℂ j).eval c‖ * (j : ℝ) ^ (-(a.re - c.re))
  have hM0 : 0 ≤ M := by
    refine add_nonneg hC0 (sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> positivity
  refine ⟨M, hM0, fun k hk1 ↦ ?_⟩
  by_cases hKk : K ≤ k
  · exact (hK k hKk).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sum_nonneg fun j _ ↦ by split_ifs <;> positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  · have hk_lt : k ∈ range K := mem_range.mpr (not_le.mp hKk)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hle_sum : ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c‖ *
        (k : ℝ) ^ (-(a.re - c.re)) ≤ M := by
      have hsingle := single_le_sum (f := fun j : ℕ ↦ if j = 0 then 0 else
          ‖(ascPochhammer ℂ j).eval a / (ascPochhammer ℂ j).eval c‖ * (j : ℝ) ^ (-(a.re - c.re)))
        (fun j _ ↦ by split_ifs <;> positivity) hk_lt
      simp only [Nat.pos_iff_ne_zero.mp hk1, ↓reduceIte] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left hC0)
    have hrp : 0 < (k : ℝ) ^ (a.re - c.re) := Real.rpow_pos_of_pos hk_pos _
    calc ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c‖
        = (‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval c‖ *
            (k : ℝ) ^ (-(a.re - c.re))) * (k : ℝ) ^ (a.re - c.re) := by
          rw [mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ M * (k : ℝ) ^ (a.re - c.re) := mul_le_mul_of_nonneg_right hle_sum hrp.le

private lemma rpow_add_le_mul_rpow {m n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ((m + n : ℕ) : ℝ) ^ α ≤ ((m : ℝ) + 1) ^ (max α 0) * (n : ℝ) ^ α := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by push_cast; linarith
  by_cases hα : α ≤ 0
  · rw [max_eq_right hα, Real.rpow_zero, one_mul]
    have hle : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by push_cast; linarith
    exact Real.rpow_le_rpow_of_nonpos hn_pos hle hα
  · have hα_pos : 0 < α := lt_of_not_ge hα
    rw [max_eq_left hα_pos.le]
    have hle : ((m + n : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * (n : ℝ) := by
      have hnat : m + n ≤ (m + 1) * n := by nlinarith
      exact_mod_cast hnat
    rw [← Real.mul_rpow hm1_pos.le hn_pos.le]
    exact Real.rpow_le_rpow hmn_pos.le hle hα_pos.le

private lemma summable_add_one_rpow_mul_norm {b w : ℂ} (hw : ‖w‖ < 1) (p : ℝ) :
    Summable (fun m : ℕ ↦
      ((m : ℝ) + 1) ^ p * ‖(ascPochhammer ℂ m).eval b / (m ! : ℂ) * w ^ m‖) := by
  let q : ℝ := (1 + ‖w‖) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith [norm_nonneg w]
  have hw_le : ‖w‖ ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let η : ℝ := (1 - q) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let t : ℝ := (1 + η) * q
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    have h1 : (1 + η) * q = 1 - (1 - q) * (1 - q / 2) := by dsimp [η]; ring
    have h2 : 0 < (1 - q) * (1 - q / 2) := mul_pos (by linarith) (by linarith)
    dsimp [t]; linarith
  let s : ℝ := (1 + t) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hts : t / s < 1 := (div_lt_one hs_pos).mpr (by dsimp [s]; linarith)
  let N : ℕ := Nat.ceil p
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ N * (t / s) ^ m) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_const_mul_const_pow_of_lt_one N (div_nonneg ht_pos.le hs_pos.le)
      hts).comp (tendsto_add_atTop_nat 1)).mul_const (t / s)⁻¹
    rw [zero_mul] at h0
    refine h0.congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    have hts_ne : t / s ≠ 0 := (div_pos ht_pos hs_pos).ne'
    field_simp [hts_ne]
  obtain ⟨M, hM0, hM⟩ := htend.bddAbove_range.exists_ge (0 : ℝ)
  obtain ⟨C, _, hC⟩ := exists_norm_ascPochhammer_div_factorial_le b hη
  refine ((summable_geometric_of_lt_one hs_pos.le hs1).mul_left (C * M)).of_nonneg_of_le
    (fun m ↦ by positivity) fun m ↦ ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpN : ((m : ℝ) + 1) ^ p ≤ ((m : ℝ) + 1) ^ N := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil p)
  have hnorm_le : ‖(ascPochhammer ℂ m).eval b / (m ! : ℂ) * w ^ m‖ ≤ C * t ^ m := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc (‖(ascPochhammer ℂ m).eval b‖ / (m ! : ℝ)) * ‖w‖ ^ m
        ≤ (C * (1 + η) ^ m) * q ^ m :=
          mul_le_mul (hC m) (pow_le_pow_left₀ (norm_nonneg w) hw_le m)
            (by positivity) (by positivity)
      _ = C * t ^ m := by dsimp [t]; rw [mul_pow]; ring
  have hMN : ((m : ℝ) + 1) ^ N * (t / s) ^ m ≤ M := hM _ ⟨m, rfl⟩
  have hts_mul : ((m : ℝ) + 1) ^ N * t ^ m ≤ M * s ^ m := by
    have hsp : 0 < s ^ m := pow_pos hs_pos m
    rw [div_pow] at hMN
    calc ((m : ℝ) + 1) ^ N * t ^ m = (((m : ℝ) + 1) ^ N * (t ^ m / s ^ m)) * s ^ m := by
          field_simp [hsp.ne']
      _ ≤ M * s ^ m := mul_le_mul_of_nonneg_right hMN hsp.le
  calc ((m : ℝ) + 1) ^ p * ‖(ascPochhammer ℂ m).eval b / (m ! : ℂ) * w ^ m‖
      ≤ ((m : ℝ) + 1) ^ N * (C * t ^ m) := mul_le_mul hpN hnorm_le (norm_nonneg _) (by positivity)
    _ = C * (((m : ℝ) + 1) ^ N * t ^ m) := by ring
    _ ≤ C * (M * s ^ m) := mul_le_mul_of_nonneg_left hts_mul (by positivity)
    _ = (C * M) * s ^ m := by ring

private lemma summable_add_one_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)).congr fun _ ↦ by push_cast; rfl

private lemma exists_norm_ascPochhammer_div_factorial_le_rpow (b : ℂ) :
    ∃ M ≥ 0, ∀ k : ℕ, 1 ≤ k →
      ‖(ascPochhammer ℂ k).eval b / (k ! : ℂ)‖ ≤ M * (k : ℝ) ^ (b.re - 1) := by
  simpa only [ascPochhammer_eval_one, one_re] using exists_norm_ascPochhammer_div_le_rpow b
    (add_natCast_ne_zero_of_re_pos (by norm_num : (0 : ℝ) < (1 : ℂ).re))

/-- Absolute summability of the Appell `F₁` series at `z = 1` over `ℂ` when `c + n ≠ 0`
(`∀ n : ℕ`), `0 < (c - a - b₂).re`, and `‖w‖ < 1`. -/
theorem summable_norm_appellF1Term_one_right (a b₁ b₂ : ℂ) {c w : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab₂ : 0 < (c - a - b₂).re) (hw : ‖w‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖appellF1Coeff a b₁ b₂ c p.1 p.2 * w ^ p.1 * (1 : ℂ) ^ p.2‖) := by
  refine summable_prod_of_zero_right ?_ ?_
  · refine ((summable_norm_appellF1Term a b₁ b₂ c hw
      (by norm_num : ‖(0 : ℂ)‖ < 1)).comp_injective (i := fun m : ℕ ↦ (m, 0))
      (fun _ _ h ↦ (Prod.mk.inj h).1)).congr fun m ↦ ?_
    simp
  · obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_ascPochhammer_div_le_rpow a hc
    obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_ascPochhammer_div_factorial_le_rpow b₂
    have hm_sum := summable_add_one_rpow_mul_norm (b := b₁) hw (max (a.re - c.re) 0)
    have hn_sum := summable_add_one_rpow (p := a.re - c.re + b₂.re - 1)
      (by simp only [sub_re] at hcab₂; linarith)
    refine ((hm_sum.mul_of_nonneg hn_sum (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left (M₁ * M₂)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
    have h_ac := hM₁ (m + (n + 1)) (by omega)
    have h_b₂ := hM₂ (n + 1) (by omega)
    have h_rpow := rpow_add_le_mul_rpow (m := m) (n := n + 1) (by omega) (a.re - c.re)
    have hpc_ne : (ascPochhammer ℂ (m + (n + 1))).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc (m + (n + 1))
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn1_ne : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    have hterm_eq : appellF1Coeff a b₁ b₂ c m (n + 1) * w ^ m * (1 : ℂ) ^ (n + 1) =
        ((ascPochhammer ℂ (m + (n + 1))).eval a / (ascPochhammer ℂ (m + (n + 1))).eval c) *
          ((ascPochhammer ℂ m).eval b₁ / (m ! : ℂ) * w ^ m) *
          ((ascPochhammer ℂ (n + 1)).eval b₂ / ((n + 1)! : ℂ)) := by
      rw [appellF1Coeff_apply, one_pow, mul_one]
      field_simp [hpc_ne, hm_ne, hn1_ne]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr_add : ((n : ℝ) + 1) ^ (a.re - c.re) * ((n : ℝ) + 1) ^ (b₂.re - 1) =
        ((n : ℝ) + 1) ^ (a.re - c.re + b₂.re - 1) := by
      rw [← Real.rpow_add hn1_pos]; congr 1; ring
    have h1 : ‖appellF1Coeff a b₁ b₂ c m (n + 1) * w ^ m * (1 : ℂ) ^ (n + 1)‖ ≤
        (M₁ * (((m : ℝ) + 1) ^ max (a.re - c.re) 0 * ((n : ℝ) + 1) ^ (a.re - c.re))) *
          ‖(ascPochhammer ℂ m).eval b₁ / (m ! : ℂ) * w ^ m‖ *
          (M₂ * ((n : ℝ) + 1) ^ (b₂.re - 1)) := by
      rw [hterm_eq, norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul (h_ac.trans ?_) le_rfl (norm_nonneg _) (by positivity))
        (by simpa only [Nat.cast_add, Nat.cast_one] using h_b₂) (norm_nonneg _) (by positivity)
      push_cast at h_rpow ⊢; exact mul_le_mul_of_nonneg_left h_rpow hM₁0
    calc ‖appellF1Coeff a b₁ b₂ c m (n + 1) * w ^ m * (1 : ℂ) ^ (n + 1)‖
        ≤ _ := h1
      _ = (M₁ * M₂) * (((m : ℝ) + 1) ^ max (a.re - c.re) 0 *
            ‖(ascPochhammer ℂ m).eval b₁ / (m ! : ℂ) * w ^ m‖ *
            (((n : ℝ) + 1) ^ (a.re - c.re) * ((n : ℝ) + 1) ^ (b₂.re - 1))) := by ring
      _ = _ := by rw [hr_add]

/-- Summability of the Appell `F₁` series at `z = 1` over `ℂ` when `c + n ≠ 0` (`∀ n : ℕ`),
`0 < (c - a - b₂).re`, and `‖w‖ < 1`. -/
theorem summable_appellF1Term_one_right (a b₁ b₂ : ℂ) {c w : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab₂ : 0 < (c - a - b₂).re) (hw : ‖w‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * w ^ p.1 * (1 : ℂ) ^ p.2) :=
  (summable_norm_appellF1Term_one_right a b₁ b₂ hc hcab₂ hw).of_norm

/-- Boundary reduction at `z = 1` over `ℂ` under an explicit summability hypothesis:
`F₁(a; b₁, b₂; c; w, 1) = (Γ(c) Γ(c - a - b₂) / (Γ(c - a) Γ(c - b₂))) * ₂F₁(a, b₁; c - b₂; w)`. -/
theorem appellF1_one_right_of_summable {a b₁ b₂ c w : ℂ}
    (hs : Summable (fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * w ^ p.1 * (1 : ℂ) ^ p.2))
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb₂ : ∀ n : ℕ, c - b₂ + n ≠ 0) (hcab₂ : 0 < (c - a - b₂).re) :
    appellF1 a b₁ b₂ c w 1 =
      (Gamma c * Gamma (c - a - b₂)) / (Gamma (c - a) * Gamma (c - b₂)) *
        ordinaryHypergeometric a b₁ (c - b₂) w := by
  rw [appellF1_eq_tsum_prod, hs.tsum_prod]
  have hc' : ∀ k : ℕ, c ≠ -k := fun k hk ↦ hc k (by linear_combination hk)
  have hcb₂' : ∀ k : ℕ, c - b₂ ≠ -k := fun k hk ↦ hcb₂ k (by linear_combination hk)
  have hGc_ne : Gamma c ≠ 0 := Gamma_ne_zero hc'
  have hGcb₂_ne : Gamma (c - b₂) ≠ 0 := Gamma_ne_zero hcb₂'
  have hinner : ∀ m : ℕ, (∑' n : ℕ, appellF1Coeff a b₁ b₂ c m n * w ^ m * (1 : ℂ) ^ n) =
      (Gamma c * Gamma (c - a - b₂) / (Gamma (c - a) * Gamma (c - b₂))) *
        (((m ! : ℂ)⁻¹ * (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ *
          ((ascPochhammer ℂ m).eval (c - b₂))⁻¹) * w ^ m) := by
    intro m
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hcm_ne : (ascPochhammer ℂ m).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc m
    have hcb₂m_ne : (ascPochhammer ℂ m).eval (c - b₂) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hcb₂ m
    have hterm : ∀ n : ℕ, appellF1Coeff a b₁ b₂ c m n * w ^ m * (1 : ℂ) ^ n =
        (((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
            ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) * w ^ m) *
          ordinaryHypergeometricCoefficient (a + m) b₂ (c + m) n := by
      intro n
      have hcn_ne : (ascPochhammer ℂ n).eval (c + m) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k ↦ by
          simpa [add_assoc, Nat.cast_add] using hc (m + k)) n
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [appellF1Coeff_apply, one_pow, mul_one,
        ascPochhammer_eval_add_nat m n a, ascPochhammer_eval_add_nat m n c]
      simp only [ordinaryHypergeometricCoefficient]
      field_simp [hm_ne, hn_ne, hcm_ne, hcn_ne]
    simp_rw [hterm, tsum_mul_left]
    have hc_m : ∀ n : ℕ, (c + m) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_add] using hc (m + n)
    have hcab₂_m : 0 < ((c + m) - (a + m) - b₂).re := by
      simpa [show (c + (m : ℂ)) - (a + (m : ℂ)) - b₂ = c - a - b₂ by ring] using hcab₂
    rw [tsum_ordinaryHypergeometricCoefficient hc_m hcab₂_m,
      show (c + (m : ℂ)) - (a + (m : ℂ)) = c - a by ring,
      show (c + (m : ℂ)) - b₂ = (c - b₂) + m by ring]
    have hGm : Gamma (c + m) = (ascPochhammer ℂ m).eval c * Gamma c := by
      rw [← Gamma_add_nat_div_Gamma_eq c hc', div_mul_cancel₀ _ hGc_ne]
    have hGcb₂m : Gamma ((c - b₂) + m) = (ascPochhammer ℂ m).eval (c - b₂) * Gamma (c - b₂) := by
      rw [← Gamma_add_nat_div_Gamma_eq (c - b₂) hcb₂', div_mul_cancel₀ _ hGcb₂_ne]
    by_cases hGca : Gamma (c - a) = 0
    · simp [hGca]
    · rw [hGm, hGcb₂m]; field_simp [hGca, hGc_ne, hGcb₂_ne, hcm_ne, hcb₂m_ne, hm_ne]
  simp_rw [hinner, tsum_mul_left]
  rw [ordinaryHypergeometric_eq_tsum]
  simp_rw [smul_eq_mul]

/-- **Complex boundary reduction of Appell's `F₁` at `z = 1`**: for `‖w‖ < 1`, `c + n ≠ 0`,
`c - b₂ + n ≠ 0`, and `0 < (c - a - b₂).re`,
`F₁(a; b₁, b₂; c; w, 1) = (Γ(c) Γ(c - a - b₂) / (Γ(c - a) Γ(c - b₂))) * ₂F₁(a, b₁; c - b₂; w)`. -/
theorem appellF1_one_right {a b₁ b₂ c w : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb₂ : ∀ n : ℕ, c - b₂ + n ≠ 0)
    (hcab₂ : 0 < (c - a - b₂).re) (hw : ‖w‖ < 1) :
    appellF1 a b₁ b₂ c w 1 =
      (Gamma c * Gamma (c - a - b₂)) / (Gamma (c - a) * Gamma (c - b₂)) *
        ordinaryHypergeometric a b₁ (c - b₂) w :=
  appellF1_one_right_of_summable
    (summable_appellF1Term_one_right a b₁ b₂ hc hcab₂ hw) hc hcb₂ hcab₂

/-- Product-of-`₂F₁` form of `Complex.appellF1_one_right`:
`F₁(a; b₁, b₂; c; w, 1) = ₂F₁(a, b₂; c; 1) * ₂F₁(a, b₁; c - b₂; w)`. -/
theorem appellF1_one_right_eq_ordinaryHypergeometric_mul {a b₁ b₂ c w : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb₂ : ∀ n : ℕ, c - b₂ + n ≠ 0)
    (hcab₂ : 0 < (c - a - b₂).re) (hw : ‖w‖ < 1) :
    appellF1 a b₁ b₂ c w 1 =
      ordinaryHypergeometric a b₂ c 1 * ordinaryHypergeometric a b₁ (c - b₂) w := by
  rw [appellF1_one_right hc hcb₂ hcab₂ hw, ← tsum_ordinaryHypergeometricCoefficient hc hcab₂]
  congr 1
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [ordinaryHypergeometricCoefficient, smul_eq_mul, one_pow, mul_one]

/-- Absolute summability of the Appell `F₁` series at `(1, 1)` over `ℂ` when `c + n ≠ 0`
(`∀ n : ℕ`) and `0 < (c - a).re - max b₁.re 0 - max b₂.re 0`. -/
theorem summable_norm_appellF1Term_one_one (a b₁ b₂ : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a).re - max b₁.re 0 - max b₂.re 0) :
    Summable (fun p : ℕ × ℕ ↦
      ‖appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 : ℂ) ^ p.1 * (1 : ℂ) ^ p.2‖) := by
  have hb₁_pos : 0 < (c - a - b₁).re := by
    simp only [sub_re] at hcab ⊢; linarith [le_max_left b₁.re 0, le_max_right b₂.re 0]
  have hb₂_pos : 0 < (c - a - b₂).re := by
    simp only [sub_re] at hcab ⊢; linarith [le_max_right b₁.re 0, le_max_left b₂.re 0]
  refine summable_prod_of_slices ?_ ?_ ?_
  · refine (summable_norm_ordinaryHypergeometricCoefficient hc hb₂_pos).congr fun n ↦ ?_
    congr 1
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [appellF1Coeff_apply]
    simp only [ordinaryHypergeometricCoefficient, zero_add, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    field_simp [hn_ne]
  · refine (summable_norm_ordinaryHypergeometricCoefficient hc hb₁_pos).congr fun m ↦ ?_
    congr 1
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [appellF1Coeff_apply]
    simp only [ordinaryHypergeometricCoefficient, add_zero, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    field_simp [hm_ne]
  · obtain ⟨M₀, hM₀0, hM₀⟩ := exists_norm_ascPochhammer_div_le_rpow a hc
    obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_ascPochhammer_div_factorial_le_rpow b₁
    obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_ascPochhammer_div_factorial_le_rpow b₂
    let δ : ℝ := (c - a).re - max b₁.re 0 - max b₂.re 0
    let p₁ : ℝ := max b₁.re 0 + δ / 2
    let p₂ : ℝ := max b₂.re 0 + δ / 2
    have hδ : 0 < δ := hcab
    have hp₁_pos : 0 < p₁ := add_pos_of_nonneg_of_pos (le_max_right _ _) (half_pos hδ)
    have hp₂_pos : 0 < p₂ := add_pos_of_nonneg_of_pos (le_max_right _ _) (half_pos hδ)
    have hexp₁ : b₁.re - p₁ - 1 < -1 := by
      have : b₁.re ≤ max b₁.re 0 := le_max_left _ _
      dsimp [p₁]; linarith
    have hexp₂ : b₂.re - p₂ - 1 < -1 := by
      have : b₂.re ≤ max b₂.re 0 := le_max_left _ _
      dsimp [p₂]; linarith
    have hs₁ := summable_add_one_rpow hexp₁
    have hs₂ := summable_add_one_rpow hexp₂
    refine ((hs₁.mul_of_nonneg hs₂ (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left (M₀ * M₁ * M₂)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmn_pos : (0 : ℝ) < ((m : ℝ) + 1) + ((n : ℝ) + 1) := by positivity
    have h_ac := hM₀ ((m + 1) + (n + 1)) (by omega)
    have h_b₁ := hM₁ (m + 1) (by omega)
    have h_b₂ := hM₂ (n + 1) (by omega)
    have h_sum_rpow : (((m + 1) + (n + 1) : ℕ) : ℝ) ^ (a.re - c.re) ≤
        ((m : ℝ) + 1) ^ (-p₁) * ((n : ℝ) + 1) ^ (-p₂) := by
      have hex : a.re - c.re = (-p₁) + (-p₂) := by dsimp [p₁, p₂, δ]; ring
      push_cast; rw [hex, Real.rpow_add hmn_pos]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hm1_pos (by linarith) (by linarith))
        (Real.rpow_le_rpow_of_nonpos hn1_pos (by linarith) (by linarith))
        (Real.rpow_nonneg hmn_pos.le _) (Real.rpow_nonneg hm1_pos.le _)
    have hpc_ne : (ascPochhammer ℂ ((m + 1) + (n + 1))).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc ((m + 1) + (n + 1))
    have hm1_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hn1_ne : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    have hterm_eq : appellF1Coeff a b₁ b₂ c (m + 1) (n + 1) * (1 : ℂ) ^ (m + 1) *
          (1 : ℂ) ^ (n + 1) =
        ((ascPochhammer ℂ ((m + 1) + (n + 1))).eval a /
            (ascPochhammer ℂ ((m + 1) + (n + 1))).eval c) *
          ((ascPochhammer ℂ (m + 1)).eval b₁ / ((m + 1)! : ℂ)) *
          ((ascPochhammer ℂ (n + 1)).eval b₂ / ((n + 1)! : ℂ)) := by
      rw [appellF1Coeff_apply, one_pow, one_pow, mul_one, mul_one]
      field_simp [hpc_ne, hm1_ne, hn1_ne]
    have hm_rpow : ((m : ℝ) + 1) ^ (-p₁) * ((m : ℝ) + 1) ^ (b₁.re - 1) =
        ((m : ℝ) + 1) ^ (b₁.re - p₁ - 1) := by
      rw [← Real.rpow_add hm1_pos]; congr 1; ring
    have hn_rpow : ((n : ℝ) + 1) ^ (-p₂) * ((n : ℝ) + 1) ^ (b₂.re - 1) =
        ((n : ℝ) + 1) ^ (b₂.re - p₂ - 1) := by
      rw [← Real.rpow_add hn1_pos]; congr 1; ring
    have h1 : ‖appellF1Coeff a b₁ b₂ c (m + 1) (n + 1) * (1 : ℂ) ^ (m + 1) * (1 : ℂ) ^ (n + 1)‖ ≤
        (M₀ * (((m : ℝ) + 1) ^ (-p₁) * ((n : ℝ) + 1) ^ (-p₂))) *
          (M₁ * ((m : ℝ) + 1) ^ (b₁.re - 1)) * (M₂ * ((n : ℝ) + 1) ^ (b₂.re - 1)) := by
      rw [hterm_eq, norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul (h_ac.trans (mul_le_mul_of_nonneg_left h_sum_rpow hM₀0))
        (by simpa only [Nat.cast_add, Nat.cast_one] using h_b₁) (norm_nonneg _) (by positivity))
        (by simpa only [Nat.cast_add, Nat.cast_one] using h_b₂) (norm_nonneg _) (by positivity)
    calc ‖appellF1Coeff a b₁ b₂ c (m + 1) (n + 1) * (1 : ℂ) ^ (m + 1) * (1 : ℂ) ^ (n + 1)‖
        ≤ _ := h1
      _ = (M₀ * M₁ * M₂) * ((((m : ℝ) + 1) ^ (-p₁) * ((m : ℝ) + 1) ^ (b₁.re - 1)) *
            (((n : ℝ) + 1) ^ (-p₂) * ((n : ℝ) + 1) ^ (b₂.re - 1))) := by ring
      _ = _ := by rw [hm_rpow, hn_rpow]

/-- Summability of the Appell `F₁` series at `(1, 1)` over `ℂ` when `c + n ≠ 0` (`∀ n : ℕ`)
and `0 < (c - a).re - max b₁.re 0 - max b₂.re 0`. -/
theorem summable_appellF1Term_one_one (a b₁ b₂ : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a).re - max b₁.re 0 - max b₂.re 0) :
    Summable (fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 : ℂ) ^ p.1 * (1 : ℂ) ^ p.2) :=
  (summable_norm_appellF1Term_one_one a b₁ b₂ hc hcab).of_norm

/-- **Complex Gauss-type evaluation of Appell's `F₁` at `(1, 1)`**: whenever the series at
`(1, 1)` is summable, `c + n ≠ 0` (`∀ n : ℕ`), and `0 < (c - a - b₁ - b₂).re`,
`F₁(a; b₁, b₂; c; 1, 1) = Γ(c) Γ(c - a - b₁ - b₂) / (Γ(c - a) Γ(c - b₁ - b₂))`. -/
theorem appellF1_one_one {a b₁ b₂ c : ℂ}
    (hs : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 : ℂ) ^ p.1 * (1 : ℂ) ^ p.2))
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b₁ - b₂).re) :
    appellF1 a b₁ b₂ c 1 1 =
      Gamma c * Gamma (c - a - b₁ - b₂) / (Gamma (c - a) * Gamma (c - b₁ - b₂)) := by
  rw [appellF1_diag_of_summable a b₁ b₂ c 1 hs, ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hcab' : 0 < (c - a - (b₁ + b₂)).re := by
    simpa [show c - a - (b₁ + b₂) = c - a - b₁ - b₂ by ring] using hcab
  have hsum := tsum_ordinaryHypergeometricCoefficient hc hcab'
  simp only [ordinaryHypergeometricCoefficient] at hsum
  simpa only [smul_eq_mul, one_pow, mul_one, show c - a - (b₁ + b₂) = c - a - b₁ - b₂ by ring,
    show c - (b₁ + b₂) = c - b₁ - b₂ by ring] using hsum

/-- Diagonal reduction of complex `F₁` at `(-1, -1)` under summability:
`F₁(a; b₁, b₂; c; -1, -1) = ₂F₁(a, b₁ + b₂; c; -1)`. -/
theorem appellF1_neg_one_neg_one (a b₁ b₂ c : ℂ)
    (hs : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff a b₁ b₂ c p.1 p.2 * (-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2)) :
    appellF1 a b₁ b₂ c (-1) (-1) = ordinaryHypergeometric a (b₁ + b₂) c (-1) :=
  appellF1_diag_of_summable a b₁ b₂ c (-1) hs

end Complex

/-! ### 2. Real Boundary Reductions and Joint Limit at `(1, 1)` -/

namespace Real

open Hypergeometric

/-- Absolute summability of the Appell `F₁` series at `z = 1` over `ℝ` when `c + n ≠ 0`
(`∀ n : ℕ`), `0 < c - a - b₂`, and `|w| < 1`. -/
theorem summable_norm_appellF1Term_one_right (a b₁ b₂ : ℝ) {c w : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab₂ : 0 < c - a - b₂) (hw : |w| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖appellF1Coeff a b₁ b₂ c p.1 p.2 * w ^ p.1 * (1 : ℝ) ^ p.2‖) := by
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦
    hc n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcab₂C : 0 < ((c : ℂ) - (a : ℂ) - (b₂ : ℂ)).re := by simpa using hcab₂
  have hwC : ‖(w : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hw
  refine (Complex.summable_norm_appellF1Term_one_right (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) hcC hcab₂C
    hwC).congr fun p ↦ ?_
  rw [← Complex.norm_real]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, ofReal_appellF1Coeff]

/-- Summability of the Appell `F₁` series at `z = 1` over `ℝ` when `c + n ≠ 0` (`∀ n : ℕ`),
`0 < c - a - b₂`, and `|w| < 1`. -/
theorem summable_appellF1Term_one_right (a b₁ b₂ : ℝ) {c w : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab₂ : 0 < c - a - b₂) (hw : |w| < 1) :
    Summable (fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * w ^ p.1 * (1 : ℝ) ^ p.2) :=
  (summable_norm_appellF1Term_one_right a b₁ b₂ hc hcab₂ hw).of_norm

/-- Real boundary reduction at `z = 1` under an explicit summability hypothesis:
`F₁(a; b₁, b₂; c; w, 1) = (Γ(c) Γ(c - a - b₂) / (Γ(c - a) Γ(c - b₂))) * ₂F₁(a, b₁; c - b₂; w)`. -/
theorem appellF1_one_right_of_summable {a b₁ b₂ c w : ℝ}
    (hs : Summable (fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * w ^ p.1 * (1 : ℝ) ^ p.2))
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb₂ : ∀ n : ℕ, c - b₂ + n ≠ 0) (hcab₂ : 0 < c - a - b₂) :
    appellF1 a b₁ b₂ c w 1 =
      (Real.Gamma c * Real.Gamma (c - a - b₂)) / (Real.Gamma (c - a) * Real.Gamma (c - b₂)) *
        ordinaryHypergeometric a b₁ (c - b₂) w := by
  apply Complex.ofReal_inj.mp
  have hsC : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (c : ℂ) p.1 p.2 *
        (w : ℂ) ^ p.1 * (1 : ℂ) ^ p.2) := by
    refine (Complex.ofRealCLM.hasSum hs.hasSum).summable.congr fun p ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      ofReal_appellF1Coeff]
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦
    hc n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcb₂C : ∀ n : ℕ, (c : ℂ) - (b₂ : ℂ) + n ≠ 0 := fun n h ↦
    hcb₂ n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcab₂C : 0 < ((c : ℂ) - (a : ℂ) - (b₂ : ℂ)).re := by simpa using hcab₂
  rw [appellF1_ofReal_eq a b₁ b₂ c w 1, Complex.ofReal_one,
    Complex.appellF1_one_right_of_summable hsC hcC hcb₂C hcab₂C]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, ← Complex.ofReal_sub, Complex.Gamma_ofReal,
    ofReal_ordinaryHypergeometric]

/-- **Real boundary reduction of Appell's `F₁` at `z = 1`**: for `|w| < 1`, `c + n ≠ 0`,
`c - b₂ + n ≠ 0`, and `0 < c - a - b₂`,
`F₁(a; b₁, b₂; c; w, 1) = (Γ(c) Γ(c - a - b₂) / (Γ(c - a) Γ(c - b₂))) * ₂F₁(a, b₁; c - b₂; w)`. -/
theorem appellF1_one_right {a b₁ b₂ c w : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb₂ : ∀ n : ℕ, c - b₂ + n ≠ 0)
    (hcab₂ : 0 < c - a - b₂) (hw : |w| < 1) :
    appellF1 a b₁ b₂ c w 1 =
      (Real.Gamma c * Real.Gamma (c - a - b₂)) / (Real.Gamma (c - a) * Real.Gamma (c - b₂)) *
        ordinaryHypergeometric a b₁ (c - b₂) w :=
  appellF1_one_right_of_summable
    (summable_appellF1Term_one_right a b₁ b₂ hc hcab₂ hw) hc hcb₂ hcab₂

/-- Product-of-`₂F₁` form of `Real.appellF1_one_right`:
`F₁(a; b₁, b₂; c; w, 1) = ₂F₁(a, b₂; c; 1) * ₂F₁(a, b₁; c - b₂; w)`. -/
theorem appellF1_one_right_eq_ordinaryHypergeometric_mul {a b₁ b₂ c w : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb₂ : ∀ n : ℕ, c - b₂ + n ≠ 0)
    (hcab₂ : 0 < c - a - b₂) (hw : |w| < 1) :
    appellF1 a b₁ b₂ c w 1 =
      ordinaryHypergeometric a b₂ c 1 * ordinaryHypergeometric a b₁ (c - b₂) w := by
  apply Complex.ofReal_inj.mp
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦
    hc n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcb₂C : ∀ n : ℕ, (c : ℂ) - (b₂ : ℂ) + n ≠ 0 := fun n h ↦
    hcb₂ n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcab₂C : 0 < ((c : ℂ) - (a : ℂ) - (b₂ : ℂ)).re := by simpa using hcab₂
  have hwC : ‖(w : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hw
  rw [appellF1_ofReal_eq a b₁ b₂ c w 1, Complex.ofReal_one,
    Complex.appellF1_one_right_eq_ordinaryHypergeometric_mul hcC hcb₂C hcab₂C hwC]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    ofReal_ordinaryHypergeometric]

/-- Absolute summability of the Appell `F₁` series at `(1, 1)` over `ℝ` when `c + n ≠ 0`
(`∀ n : ℕ`) and `0 < c - a - max b₁ 0 - max b₂ 0`. -/
theorem summable_norm_appellF1Term_one_one (a b₁ b₂ : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - max b₁ 0 - max b₂ 0) :
    Summable
      (fun p : ℕ × ℕ ↦ ‖appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 : ℝ) ^ p.1 * (1 : ℝ) ^ p.2‖) := by
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦
    hc n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcabC : 0 < ((c : ℂ) - (a : ℂ)).re - max (b₁ : ℂ).re 0 - max (b₂ : ℂ).re 0 := by
    simpa using hcab
  refine (Complex.summable_norm_appellF1Term_one_one (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) hcC
    hcabC).congr fun p ↦ ?_
  rw [← Complex.norm_real]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, ofReal_appellF1Coeff]

/-- Summability of the Appell `F₁` series at `(1, 1)` over `ℝ` when `c + n ≠ 0` (`∀ n : ℕ`)
and `0 < c - a - max b₁ 0 - max b₂ 0`. -/
theorem summable_appellF1Term_one_one (a b₁ b₂ : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - max b₁ 0 - max b₂ 0) :
    Summable (fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 : ℝ) ^ p.1 * (1 : ℝ) ^ p.2) :=
  (summable_norm_appellF1Term_one_one a b₁ b₂ hc hcab).of_norm

/-- **Real Gauss-type evaluation of Appell's `F₁` at `(1, 1)`**: whenever the series at
`(1, 1)` is summable, `c + n ≠ 0` (`∀ n : ℕ`), and `0 < c - a - b₁ - b₂`,
`F₁(a; b₁, b₂; c; 1, 1) = Γ(c) Γ(c - a - b₁ - b₂) / (Γ(c - a) Γ(c - b₁ - b₂))`. -/
theorem appellF1_one_one {a b₁ b₂ c : ℝ}
    (hs : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 : ℝ) ^ p.1 * (1 : ℝ) ^ p.2))
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b₁ - b₂) :
    appellF1 a b₁ b₂ c 1 1 =
      Real.Gamma c * Real.Gamma (c - a - b₁ - b₂) /
        (Real.Gamma (c - a) * Real.Gamma (c - b₁ - b₂)) := by
  apply Complex.ofReal_inj.mp
  have hsC : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (c : ℂ) p.1 p.2 * (1 : ℂ) ^ p.1 * (1 : ℂ) ^ p.2) := by
    refine (Complex.ofRealCLM.hasSum hs.hasSum).summable.congr fun p ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      ofReal_appellF1Coeff]
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦
    hc n (Complex.ofReal_eq_zero.mp (by push_cast; exact h))
  have hcabC : 0 < ((c : ℂ) - (a : ℂ) - (b₁ : ℂ) - (b₂ : ℂ)).re := by simpa using hcab
  rw [appellF1_ofReal_eq a b₁ b₂ c 1 1, Complex.ofReal_one,
    Complex.appellF1_one_one hsC hcC hcabC]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, ← Complex.ofReal_sub, Complex.Gamma_ofReal]

/-- **Dominated-convergence boundary limit of real `F₁` at `(1, 1)`**: if
`c + n ≠ 0` (`∀ n : ℕ`), `0 < c - a - max b₁ 0 - max b₂ 0`, `|w u| ≤ 1` and `|z u| ≤ 1`
eventually along `l`, and `(w u, z u) → (1, 1)` along `l`, then `F₁(a; b₁, b₂; c; w u, z u)`
converges to `Γ(c) Γ(c - a - b₁ - b₂) / (Γ(c - a) Γ(c - b₁ - b₂))`. -/
theorem tendsto_appellF1_one_one {α : Type*} {l : Filter α}
    (a b₁ b₂ c : ℝ) {w z : α → ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : 0 < c - a - max b₁ 0 - max b₂ 0)
    (hw_le : ∀ᶠ u in l, |w u| ≤ 1)
    (hz_le : ∀ᶠ u in l, |z u| ≤ 1)
    (hw : Tendsto w l (𝓝 1))
    (hz : Tendsto z l (𝓝 1)) :
    Tendsto (fun u ↦ appellF1 a b₁ b₂ c (w u) (z u)) l
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b₁ - b₂) /
        (Real.Gamma (c - a) * Real.Gamma (c - b₁ - b₂)))) := by
  have hcab' : 0 < c - a - b₁ - b₂ := by
    linarith [le_max_left b₁ 0, le_max_left b₂ 0]
  have hs := summable_appellF1Term_one_one a b₁ b₂ hc hcab
  have hbound := summable_norm_appellF1Term_one_one a b₁ b₂ hc hcab
  rw [← appellF1_one_one hs hc hcab']
  simp_rw [appellF1_eq_tsum_prod]
  refine tendsto_tsum_of_dominated_convergence (G := ℝ) hbound (fun p ↦ ?_) ?_
  · exact ((hw.pow p.1).const_mul (appellF1Coeff a b₁ b₂ c p.1 p.2)).mul (hz.pow p.2)
  · filter_upwards [hw_le, hz_le] with u huw huz p
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
    simp only [Real.norm_eq_abs, abs_one, one_pow, mul_one]
    have hwp : |w u| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) huw
    have hzp : |z u| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) huz
    calc |appellF1Coeff a b₁ b₂ c p.1 p.2| * |w u| ^ p.1 * |z u| ^ p.2
        ≤ |appellF1Coeff a b₁ b₂ c p.1 p.2| * 1 * 1 := by gcongr
      _ = |appellF1Coeff a b₁ b₂ c p.1 p.2| := by ring

/-- Diagonal reduction of real `F₁` at `(-1, -1)` under summability:
`F₁(a; b₁, b₂; c; -1, -1) = ₂F₁(a, b₁ + b₂; c; -1)`. -/
theorem appellF1_neg_one_neg_one (a b₁ b₂ c : ℝ)
    (hs : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff a b₁ b₂ c p.1 p.2 * (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2)) :
    appellF1 a b₁ b₂ c (-1) (-1) = ordinaryHypergeometric a (b₁ + b₂) c (-1) :=
  appellF1_diag_of_summable a b₁ b₂ c (-1) hs

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

/-- Non-terminating `(1, 1)` evaluation: `F₁(1/2; 0, 1/2; 3/2; 1, 1) = π / 2`. -/
theorem appellF1_one_one_witness :
    appellF1 (1 / 2 : ℝ) 0 (1 / 2) (3 / 2) 1 1 = Real.pi / 2 := by
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : (0 : ℝ) < 3 / 2 - 1 / 2 - max 0 0 - max (1 / 2) 0 := by norm_num
  have hs := summable_appellF1Term_one_one (1 / 2) 0 (1 / 2) hc hcab
  rw [appellF1_one_one hs hc (by norm_num)]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [hG32, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
    show (3 / 2 : ℝ) - 0 - 1 / 2 = 1 by norm_num,
    show (1 : ℝ) - 0 - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one, Real.Gamma_one_half_eq]
  nlinarith [Real.mul_self_sqrt Real.pi_nonneg]

/-- Unit-argument `z = 1` evaluation with `w = 1/2` and nonzero `(a, b₁, b₂)`:
`F₁(1; -1, 1; 3; 1/2, 1) = 3 / 2`. -/
theorem appellF1_one_right_witness :
    appellF1 (1 : ℝ) (-1) 1 3 (1 / 2) 1 = 3 / 2 := by
  have hc : ∀ n : ℕ, (3 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcb₂ : ∀ n : ℕ, (3 : ℝ) - 1 + n ≠ 0 := fun n ↦ by positivity
  rw [appellF1_one_right (a := (1 : ℝ)) (b₁ := -1) (b₂ := 1) (c := 3) (w := 1 / 2) hc hcb₂
    (by norm_num) (by norm_num)]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    simp [Nat.factorial]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    simp [Nat.factorial]
  have hG1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
  have h2F1 : ordinaryHypergeometric (1 : ℝ) (-1) ((3 : ℝ) - 1) (1 / 2 : ℝ) = 3 / 4 := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_sum (s := range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [smul_eq_mul, ascPochhammer_zero,
        ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, pow_zero, pow_one]
      norm_num
    · intro n hn
      have hn2 : 1 < n := by
        simp only [mem_range, not_lt] at hn
        omega
      have hzero : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
        simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hn2 (k := 1)
      simp [hzero]
  rw [show (3 : ℝ) - 1 - 1 = 1 by norm_num, h2F1, hG3, show (3 : ℝ) - 1 = 2 by norm_num,
    hG2, hG1]
  norm_num

/-- Diagonal `(-1, -1)` evaluation: `F₁(-1; 1/2, 1/2; 2; -1, -1) = 3 / 2`. -/
theorem appellF1_neg_one_neg_one_witness :
    appellF1 (-1 : ℝ) (1 / 2) (1 / 2) 2 (-1) (-1) = 3 / 2 := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff (-1 : ℝ) (1 / 2) (1 / 2) 2 p.1 p.2 * (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2) := by
    refine summable_of_ne_finset_zero (s := {(0, 0), (1, 0), (0, 1)}) fun ⟨m, n⟩ hmem ↦ ?_
    have hmn : 1 < m + n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hmem
      omega
    have hzero : (ascPochhammer ℝ (m + n)).eval (-1 : ℝ) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hmn (k := 1)
    simp [appellF1Coeff_apply, hzero]
  rw [appellF1_neg_one_neg_one (-1 : ℝ) (1 / 2) (1 / 2) 2 hs, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [smul_eq_mul, ascPochhammer_zero,
      ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, pow_zero, pow_one]
    norm_num
  · intro n hn
    have hn2 : 1 < n := by
      simp only [mem_range, not_lt] at hn
      omega
    have hzero : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hn2 (k := 1)
    simp [hzero]

/-- Sharpness witness: the Appell `F₁` series at `(1, 0, 1; 2; 1, 1)` fails summability on the
boundary `c - a - b₁ - b₂ = 0`. -/
theorem not_summable_appellF1Term_one_one :
    ¬ Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff (1 : ℝ) 0 1 2 p.1 p.2 * (1 : ℝ) ^ p.1 * (1 : ℝ) ^ p.2) := by
  intro hs
  have hcol : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    refine (hs.comp_injective (i := fun n : ℕ ↦ (0, n))
      (fun _ _ h ↦ (Prod.mk.inj h).2)).congr fun n ↦ ?_
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
      have h := ascPochhammer_eval_one (S := ℝ) (n + 1)
      rw [Nat.add_comm n 1, ascPochhammer_eval_add_nat 1 n 1, ascPochhammer_one, eval_X] at h
      simpa [one_add_one_eq_two, Nat.add_comm 1 n] using h
    simp only [Function.comp_apply, appellF1Coeff_apply, zero_add, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_pow, mul_one,
      ascPochhammer_eval_one, h2, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn_ne, hn1_ne]
    simp [Nat.cast_add, Nat.cast_one]
  have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine hcol.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg_one]
  exact (Real.summable_nat_rpow.mp hpow).false

/-- Sharpness witness: the Appell `F₁` series at `(1, 1, 0; 1; 1, 0)` fails summability on the
boundary `|w| = 1`. -/
theorem not_summable_appellF1Term_one_zero :
    ¬ Summable (fun p : ℕ × ℕ ↦
      appellF1Coeff (1 : ℝ) 1 0 1 p.1 p.2 * (1 : ℝ) ^ p.1 * (0 : ℝ) ^ p.2) := by
  intro hs
  have hrow : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine (hs.comp_injective (i := fun m : ℕ ↦ (m, 0))
      (fun _ _ h ↦ (Prod.mk.inj h).1)).congr fun m ↦ ?_
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [Function.comp_apply, appellF1Coeff_apply]
    dsimp only
    rw [add_zero, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
      one_pow, mul_one, mul_one, mul_one, ascPochhammer_eval_one]
    field_simp [hm_ne]
  exact one_ne_zero (tendsto_const_nhds_iff.mp hrow.tendsto_atTop_zero)

end Real
