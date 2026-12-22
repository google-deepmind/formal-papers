/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.KajiharaExtension

/-!
# Kajihara--Noumi Multiple Elliptic Hypergeometric Duality

This module proves the full Kajihara--Noumi multiple elliptic hypergeometric duality
transformation (`RuijsenaarsMacdonald.kajiharaNoumi_duality`) for every nonzero entire solution `f`
of
Hirota's three-term addition equation (`Complex.IsHirotaEntire`), together with its
natural-multiple specialization `RuijsenaarsMacdonald.kajiharaNoumi_duality_nat` and a concrete
elliptic
non-vacuity witness at $\tau = i$.

Using `Complex.IsHirotaEntire.classification` (`HirotaTheta.lean`), every `Complex.IsHirotaEntire f`
factors as $f(z) = C e^{c z^2} g(b z)$ where $g$ is `UpperHalfPlane.jacobiOddTheta`,
`Complex.sin`, or `id`. Quadratic-exponential gauge invariance
(`kajiharaNoumiSum_const_mul_exp_sq_comp_mul`) reduces the general identity to the canonical
results proved in `KajiharaExtension.lean`, and reducing empty index sets via
`RuijsenaarsMacdonald.exists_avoiding_shift` covers all $m, n, r \in \mathbb{N}$.

## Main declarations

* `RuijsenaarsMacdonald.kajiharaNoumi_duality`: the general $(m, n, r)$ Kajihara--Noumi duality
  identity for any
  `Complex.IsHirotaEntire f` under the balancing condition $\sum_i a_i = \sum_k b_k$ and
  nonvanishing denominators.
* `RuijsenaarsMacdonald.kajiharaNoumi_duality_nat`: specialization of Kajihara--Noumi duality at
  $a_i = M_i \delta$ and $b_k = N_k \delta$ with $\sum_i M_i = \sum_k N_k$.
* `RuijsenaarsMacdonald.kajiharaNoumi_duality_elliptic_witness`: domain-authentic elliptic witness
  at
  $\tau = i$, $m = n = 2$, $r = 1$ with explicit nonvanishing denominators.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators PeriodPair Real UpperHalfPlane

namespace RuijsenaarsMacdonald

/-! ### 1. Quadratic-exponential gauge invariance -/

section GaugeInvariance

private lemma sum_Ioi_of_symm {m : ℕ} (A : Fin m → Fin m → ℂ)
    (hsymm : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    (2 : ℂ) * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, A i j = ∑ i : Fin m, ∑ j : Fin m, A i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIoi0 : (∑ j ∈ Finset.Ioi (0 : Fin (m + 1)), A 0 j) = ∑ j : Fin m, A 0 j.succ := by
      refine (Finset.sum_bij (fun (j : Fin m) _ ↦ j.succ)
        (fun j _ ↦ Finset.mem_Ioi.mpr (Fin.succ_pos j))
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun j hj ↦ ⟨j.pred (ne_of_gt (Finset.mem_Ioi.mp hj)), Finset.mem_univ _,
          Fin.succ_pred _ _⟩) (fun _ _ ↦ rfl)).symm
    have hIoi_succ : (∑ i : Fin m, ∑ j ∈ Finset.Ioi i.succ, A i.succ j) =
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, A i.succ j.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine (Finset.sum_bij (fun (j : Fin m) _ ↦ j.succ)
        (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
      have hj_pos : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj))
      exact ⟨j.pred hj_pos, Finset.mem_Ioi.mpr
        (Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using Finset.mem_Ioi.mp hj)),
        Fin.succ_pred _ _⟩
    have hL : (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, A i j) =
        (∑ j : Fin m, A 0 j.succ) + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, A i.succ j.succ := by
      rw [Fin.sum_univ_succ, hIoi0, hIoi_succ]
    have hR : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j) =
        (∑ j : Fin m, A 0 j.succ) + (∑ i : Fin m, A i.succ 0) +
          ∑ i : Fin m, ∑ j : Fin m, A i.succ j.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun j ↦ A 0 j), hdiag 0, zero_add]
      simp_rw [Fin.sum_univ_succ (fun j ↦ A _ j), Finset.sum_add_distrib]
      ring
    have hcol : (∑ i : Fin m, A i.succ 0) = ∑ j : Fin m, A 0 j.succ :=
      Finset.sum_congr rfl fun i _ ↦ hsymm i.succ 0
    have ih' := ih (fun i j ↦ A i.succ j.succ) (fun i j ↦ hsymm _ _) (fun i ↦ hdiag _)
    rw [hL, hR, hcol]
    linear_combination ih'

private lemma two_mul_sum_range (k : ℕ) :
    (2 : ℂ) * ∑ s ∈ Finset.range k, (s : ℂ) = (k : ℂ) * ((k : ℂ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma prod_exp_eq_exp_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    (∏ i ∈ s, Complex.exp (u i)) = Complex.exp (∑ i ∈ s, u i) :=
  (Complex.exp_sum s u).symm

private lemma kajiharaNoumiSum_const_mul_exp_sq_comp_mul {g : ℂ → ℂ} {C c b : ℂ}
    (hC : C ≠ 0) {m n : ℕ} (r : ℕ)
    {x a : Fin m → ℂ} {y b_param : Fin n → ℂ} {δ : ℂ} (hbal : ∑ i, a i = ∑ k, b_param k)
    (hx : ∀ i j : Fin m, i ≠ j → g (b * (x i - x j)) ≠ 0)
    (hxδ : ∀ i j : Fin m, ∀ s < r, g (b * (x i - x j + ((s : ℂ) + 1) * δ)) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s < r, g (b * (x i + y k + (s : ℂ) * δ)) ≠ 0) :
    kajiharaNoumiSum (fun z ↦ C * Complex.exp (c * z ^ 2) * g (b * z)) r x a y b_param δ =
      Complex.exp (c * (-2 * (r : ℂ) * ∑ i, a i * x i - 2 * (r : ℂ) * ∑ k, b_param k * y k +
          (r : ℂ) * (∑ i, a i ^ 2 + ∑ k, b_param k ^ 2 - (r : ℂ) * δ ^ 2))) *
        kajiharaNoumiSum g r (fun i ↦ b * x i) (fun i ↦ b * a i)
          (fun k ↦ b * y k) (fun k ↦ b * b_param k) (b * δ) := by
  let f : ℂ → ℂ := fun z ↦ C * Complex.exp (c * z ^ 2) * g (b * z)
  have hdiff_fac (u : Fin m → ℂ) :
      diffProd f u = (∏ i : Fin m, ∏ _ ∈ Finset.Ioi i, C) *
        Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (u i - u j) ^ 2) *
          diffProd g (fun i ↦ b * u i) := by
    simp only [diffProd_def, f, Finset.prod_mul_distrib]
    simp_rw [prod_exp_eq_exp_sum]
    have hexp_eq : Complex.exp (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, c * (u i - u j) ^ 2) =
        Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (u i - u j) ^ 2) := by
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hg_eq : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g (b * (u i - u j))) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g (b * u i - b * u j) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ congrArg g (by ring)
    rw [hexp_eq, hg_eq]
  have hshift_fac (A : ℂ) (k : ℕ) :
      thetaShiftFac f A δ k = C ^ k *
        Complex.exp (c * ∑ s ∈ Finset.range k, (A + (s : ℂ) * δ) ^ 2) *
          thetaShiftFac g (b * A) (b * δ) k := by
    simp only [thetaShiftFac_def, f, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    rw [prod_exp_eq_exp_sum, ← Finset.mul_sum]
    congr 1
    exact Finset.prod_congr rfl fun s _ ↦ congrArg g (by ring)
  have hshift_ratio (A B : ℂ) (k : ℕ) (hg : thetaShiftFac g (b * B) (b * δ) k ≠ 0) :
      thetaShiftFac f A δ k / thetaShiftFac f B δ k =
        Complex.exp (c * ((k : ℂ) * (A ^ 2 - B ^ 2) + (k : ℂ) * ((k : ℂ) - 1) * δ * (A - B))) *
          (thetaShiftFac g (b * A) (b * δ) k / thetaShiftFac g (b * B) (b * δ) k) := by
    rw [hshift_fac A k, hshift_fac B k]
    have hCk : C ^ k ≠ 0 := pow_ne_zero k hC
    have hexp_sum : (∑ s ∈ Finset.range k, (A + (s : ℂ) * δ) ^ 2) -
        ∑ s ∈ Finset.range k, (B + (s : ℂ) * δ) ^ 2 =
        (k : ℂ) * (A ^ 2 - B ^ 2) + (k : ℂ) * ((k : ℂ) - 1) * δ * (A - B) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (s : ℕ) : (A + (s : ℂ) * δ) ^ 2 - (B + (s : ℂ) * δ) ^ 2 =
          (A ^ 2 - B ^ 2) + (2 * (s : ℂ)) * δ * (A - B) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum]
      have h2 := two_mul_sum_range k
      linear_combination (δ * (A - B)) * h2
    have hE1 : Complex.exp (c * ∑ s ∈ Finset.range k, (A + (s : ℂ) * δ) ^ 2) =
        Complex.exp (c * ((k : ℂ) * (A ^ 2 - B ^ 2) + (k : ℂ) * ((k : ℂ) - 1) * δ * (A - B))) *
          Complex.exp (c * ∑ s ∈ Finset.range k, (B + (s : ℂ) * δ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; linear_combination c * hexp_sum
    have hE2_ne : Complex.exp (c * ∑ s ∈ Finset.range k, (B + (s : ℂ) * δ) ^ 2) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [hE1]
    field_simp [hCk, hE2_ne, hg]
  rw [kajiharaNoumiSum_def, kajiharaNoumiSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hsum_μ : ∑ i : Fin m, μ i = r := (Finset.mem_piAntidiag.mp hμ).1
  have hμ_le (i : Fin m) : μ i ≤ r := by
    rw [← hsum_μ]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hCprod_ne : (∏ i : Fin m, ∏ _ ∈ Finset.Ioi i, C) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hC
  have hdx_g_ne : diffProd g (fun i ↦ b * x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      rw [← mul_sub]; exact hx i j (ne_of_lt (Finset.mem_Ioi.mp hj))
  have hdiff_ratio : diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x =
      Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          (((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2 - (x i - x j) ^ 2)) *
        (diffProd g (fun i ↦ b * x i + (μ i : ℂ) * (b * δ)) / diffProd g (fun i ↦ b * x i)) := by
    rw [hdiff_fac (fun i ↦ x i + (μ i : ℂ) * δ), hdiff_fac x]
    have hexp_diff : (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          ((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2) -
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 =
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          (((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2 - (x i - x j) ^ 2) := by
      simp_rw [← Finset.sum_sub_distrib]
    have hE1 : Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          ((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2) =
        Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          (((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2 - (x i - x j) ^ 2)) *
          Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; linear_combination c * hexp_diff
    have hE2_ne : Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2) ≠ 0 :=
      Complex.exp_ne_zero _
    have hmul_b : (fun i : Fin m ↦ b * (x i + (μ i : ℂ) * δ)) =
        fun i ↦ b * x i + (μ i : ℂ) * (b * δ) := funext fun i ↦ by ring
    rw [hE1, hmul_b]
    field_simp [hCprod_ne, hE2_ne, hdx_g_ne]
    rw [mul_comm (diffProd g _)]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hJ_ratio (i j : Fin m) :
      thetaShiftFac f (x i - x j + a j) δ (μ i) / thetaShiftFac f (x i - x j + δ) δ (μ i) =
        Complex.exp (c * ((μ i : ℂ) * ((x i - x j + a j) ^ 2 - (x i - x j + δ) ^ 2) +
            (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i - x j + a j) - (x i - x j + δ)))) *
          (thetaShiftFac g (b * x i - b * x j + b * a j) (b * δ) (μ i) /
            thetaShiftFac g (b * x i - b * x j + b * δ) (b * δ) (μ i)) := by
    have hg_ne : thetaShiftFac g (b * (x i - x j + δ)) (b * δ) (μ i) ≠ 0 :=
      thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ by
        rw [show b * (x i - x j + δ) + (s : ℂ) * (b * δ) =
          b * (x i - x j + ((s : ℂ) + 1) * δ) by ring]
        exact hxδ i j s (lt_of_lt_of_le hs (hμ_le i))
    have hr := hshift_ratio (x i - x j + a j) (x i - x j + δ) (μ i) hg_ne
    rwa [show b * (x i - x j + a j) = b * x i - b * x j + b * a j by ring,
      show b * (x i - x j + δ) = b * x i - b * x j + b * δ by ring] at hr
  have hK_ratio (i : Fin m) (k : Fin n) :
      thetaShiftFac f (x i + y k - b_param k) δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i) =
        Complex.exp (c * ((μ i : ℂ) * ((x i + y k - b_param k) ^ 2 - (x i + y k) ^ 2) +
            (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i + y k - b_param k) - (x i + y k)))) *
          (thetaShiftFac g (b * x i + b * y k - b * b_param k) (b * δ) (μ i) /
            thetaShiftFac g (b * x i + b * y k) (b * δ) (μ i)) := by
    have hg_ne : thetaShiftFac g (b * (x i + y k)) (b * δ) (μ i) ≠ 0 :=
      thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ by
        rw [show b * (x i + y k) + (s : ℂ) * (b * δ) =
          b * (x i + y k + (s : ℂ) * δ) by ring]
        exact hxy i k s (lt_of_lt_of_le hs (hμ_le i))
    have hr := hshift_ratio (x i + y k - b_param k) (x i + y k) (μ i) hg_ne
    rwa [show b * (x i + y k - b_param k) = b * x i + b * y k - b * b_param k by ring,
      show b * (x i + y k) = b * x i + b * y k by ring] at hr
  change kajiharaNoumiTerm f x a y b_param δ μ = _
  rw [kajiharaNoumiTerm_def, hdiff_ratio]
  simp_rw [hJ_ratio, hK_ratio, Finset.prod_mul_distrib]
  simp_rw [prod_exp_eq_exp_sum]
  have hsum_Ioi : (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        (((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2 - (x i - x j) ^ 2)) =
      2 * (m : ℂ) * δ * ∑ i, (μ i : ℂ) * x i - 2 * (r : ℂ) * δ * ∑ j, x j +
        ((m : ℂ) * δ ^ 2 * ∑ i, (μ i : ℂ) ^ 2 - (r : ℂ) ^ 2 * δ ^ 2) := by
    let A : Fin m → Fin m → ℂ := fun i j ↦
      ((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2 - (x i - x j) ^ 2
    have hsymm : ∀ i j, A i j = A j i := fun i j ↦ by dsimp only [A]; ring
    have hdiag : ∀ i, A i i = 0 := fun i ↦ by dsimp only [A]; ring
    have h2 := sum_Ioi_of_symm A hsymm hdiag
    have hfull : (∑ i : Fin m, ∑ j : Fin m, A i j) =
        4 * (m : ℂ) * δ * ∑ i, (μ i : ℂ) * x i - 4 * (r : ℂ) * δ * ∑ j, x j +
          (2 * (m : ℂ) * δ ^ 2 * ∑ i, (μ i : ℂ) ^ 2 - 2 * (r : ℂ) ^ 2 * δ ^ 2) := by
      have hterm (i j : Fin m) : A i j =
          ((μ i : ℂ) * x i) * (2 * δ) - x i * (2 * δ * (μ j : ℂ)) -
            (μ i : ℂ) * (2 * δ * x j) + (1 : ℂ) * (2 * δ * ((μ j : ℂ) * x j)) +
            ((μ i : ℂ) ^ 2 * δ ^ 2 - (μ i : ℂ) * (2 * δ ^ 2 * (μ j : ℂ)) +
              (1 : ℂ) * (δ ^ 2 * (μ j : ℂ) ^ 2)) := by
        dsimp only [A]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hsum_c : (∑ i : Fin m, (μ i : ℂ)) = (r : ℂ) := by exact_mod_cast hsum_μ
      simp_rw [hsum_c]; ring
    change (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, A i j) = _
    linear_combination (h2.trans hfull) / 2
  have hsum_J : (∑ i : Fin m, ∑ j : Fin m,
        ((μ i : ℂ) * ((x i - x j + a j) ^ 2 - (x i - x j + δ) ^ 2) +
          (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i - x j + a j) - (x i - x j + δ)))) =
      (2 * (∑ j, a j - (m : ℂ) * δ)) * ∑ i, (μ i : ℂ) * x i -
        2 * (r : ℂ) * ∑ j, a j * x j + 2 * (r : ℂ) * δ * ∑ j, x j +
        ((∑ j, a j - (m : ℂ) * δ) * δ * ∑ i, (μ i : ℂ) * ((μ i : ℂ) - 1) +
          (r : ℂ) * ∑ j, a j ^ 2 - (r : ℂ) * (m : ℂ) * δ ^ 2) := by
    have hterm (i j : Fin m) :
        (μ i : ℂ) * ((x i - x j + a j) ^ 2 - (x i - x j + δ) ^ 2) +
          (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i - x j + a j) - (x i - x j + δ)) =
        ((μ i : ℂ) * x i) * (2 * (a j - δ)) - (μ i : ℂ) * (2 * (a j * x j)) +
          (μ i : ℂ) * (2 * δ * x j) +
          ((μ i : ℂ) * ((μ i : ℂ) - 1)) * (δ * (a j - δ)) +
          (μ i : ℂ) * (a j ^ 2) - (μ i : ℂ) * δ ^ 2 := by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_c : (∑ i : Fin m, (μ i : ℂ)) = (r : ℂ) := by exact_mod_cast hsum_μ
    rw [hsum_c]
    ring
  have hsum_K : (∑ i : Fin m, ∑ k : Fin n,
        ((μ i : ℂ) * ((x i + y k - b_param k) ^ 2 - (x i + y k) ^ 2) +
          (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i + y k - b_param k) - (x i + y k)))) =
      (-2 * ∑ k, b_param k) * ∑ i, (μ i : ℂ) * x i - 2 * (r : ℂ) * ∑ k, b_param k * y k -
        (∑ k, b_param k) * δ * ∑ i, (μ i : ℂ) * ((μ i : ℂ) - 1) +
        (r : ℂ) * ∑ k, b_param k ^ 2 := by
    have hterm (i : Fin m) (k : Fin n) :
        (μ i : ℂ) * ((x i + y k - b_param k) ^ 2 - (x i + y k) ^ 2) +
          (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i + y k - b_param k) - (x i + y k)) =
        ((μ i : ℂ) * x i) * (-2 * b_param k) - (μ i : ℂ) * (2 * (b_param k * y k)) -
          ((μ i : ℂ) * ((μ i : ℂ) - 1)) * (δ * b_param k) +
          (μ i : ℂ) * (b_param k ^ 2) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum,
      ← Finset.mul_sum]
    have hsum_c : (∑ i : Fin m, (μ i : ℂ)) = (r : ℂ) := by exact_mod_cast hsum_μ
    rw [hsum_c]
    ring
  have hexp_tot :
      Complex.exp (c * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          (((x i + (μ i : ℂ) * δ) - (x j + (μ j : ℂ) * δ)) ^ 2 - (x i - x j) ^ 2)) *
        (Complex.exp (∑ i : Fin m, ∑ j : Fin m,
            c * ((μ i : ℂ) * ((x i - x j + a j) ^ 2 - (x i - x j + δ) ^ 2) +
              (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i - x j + a j) - (x i - x j + δ)))) *
          Complex.exp (∑ i : Fin m, ∑ k : Fin n,
            c * ((μ i : ℂ) * ((x i + y k - b_param k) ^ 2 - (x i + y k) ^ 2) +
              (μ i : ℂ) * ((μ i : ℂ) - 1) * δ * ((x i + y k - b_param k) - (x i + y k))))) =
      Complex.exp (c * (-2 * (r : ℂ) * ∑ i, a i * x i - 2 * (r : ℂ) * ∑ k, b_param k * y k +
          (r : ℂ) * (∑ i, a i ^ 2 + ∑ k, b_param k ^ 2 - (r : ℂ) * δ ^ 2))) := by
    simp only [← Finset.mul_sum]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [← mul_add, ← mul_add]
    congr 1
    rw [hsum_Ioi, hsum_J, hsum_K, ← hbal]
    have hsum_c : (∑ i : Fin m, (μ i : ℂ)) = (r : ℂ) := by exact_mod_cast hsum_μ
    have hsub_sq : (∑ i : Fin m, (μ i : ℂ) * ((μ i : ℂ) - 1)) =
        (∑ i : Fin m, (μ i : ℂ) ^ 2) - (r : ℂ) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← sq, hsum_c]
    rw [hsub_sq]
    ring
  rw [kajiharaNoumiTerm_def g]
  linear_combination
    (diffProd g (fun i ↦ b * x i + (μ i : ℂ) * (b * δ)) / diffProd g (fun i ↦ b * x i) *
      (∏ i : Fin m, ∏ j : Fin m,
        thetaShiftFac g (b * x i - b * x j + b * a j) (b * δ) (μ i) /
          thetaShiftFac g (b * x i - b * x j + b * δ) (b * δ) (μ i)) *
      (∏ i : Fin m, ∏ k : Fin n,
        thetaShiftFac g (b * x i + b * y k - b * b_param k) (b * δ) (μ i) /
          thetaShiftFac g (b * x i + b * y k) (b * δ) (μ i))) * hexp_tot

end GaugeInvariance

/-! ### 2. Main Kajihara--Noumi duality theorems and elliptic witness -/

section MainTheorem

private lemma kajiharaNoumi_duality_succ {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m' n' : ℕ} (r : ℕ) {x a : Fin (m' + 1) → ℂ} {y b : Fin (n' + 1) → ℂ} {δ : ℂ}
    (hbal : ∑ i, a i = ∑ k, b k)
    (hx : ∀ i j : Fin (m' + 1), i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin (m' + 1), ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin (n' + 1), k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin (n' + 1), ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy : ∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r, f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
  obtain ⟨C, c, hb_param, hC, _, hclass⟩ := hf.classification
  have hg_case : ∃ (g : ℂ → ℂ) (C' : ℂ), C' ≠ 0 ∧
      (g = Complex.sin ∨ g = id ∨ ∃ τ : ℍ, g = τ.jacobiOddTheta) ∧
      (∀ z : ℂ, f z = C' * Complex.exp (c * z ^ 2) * g (hb_param * z)) := by
    rcases hclass with ⟨τ, hτ⟩ | hsin | hid
    · obtain ⟨C₁, hC₁, hθ_eq⟩ := UpperHalfPlane.exists_const_mul_jacobiOddTheta_eq_oddTheta τ
      refine ⟨τ.jacobiOddTheta, C * C₁, mul_ne_zero hC hC₁, Or.inr (Or.inr ⟨τ, rfl⟩), fun z ↦ ?_⟩
      rw [hτ z, ← hθ_eq (hb_param * z)]; ring
    · exact ⟨Complex.sin, C, hC, Or.inl rfl, hsin⟩
    · exact ⟨id, C, hC, Or.inr (Or.inl rfl), hid⟩
  obtain ⟨g, C', hC', hg_fam, hf_eq⟩ := hg_case
  have hfun_eq : f = fun z ↦ C' * Complex.exp (c * z ^ 2) * g (hb_param * z) := funext hf_eq
  rw [hfun_eq]
  have hne_of_f : ∀ {z : ℂ}, f z ≠ 0 → g (hb_param * z) ≠ 0 := fun {z} hfz hgz ↦
    hfz (by rw [hf_eq z, hgz, mul_zero])
  have hx_g : ∀ i j : Fin (m' + 1), i ≠ j → g (hb_param * (x i - x j)) ≠ 0 :=
    fun i j hij ↦ hne_of_f (hx i j hij)
  have hxδ_g : ∀ i j : Fin (m' + 1), ∀ s < r,
      g (hb_param * (x i - x j + ((s : ℂ) + 1) * δ)) ≠ 0 :=
    fun i j s hs ↦ hne_of_f (hxδ i j s hs)
  have hy_g : ∀ k l : Fin (n' + 1), k ≠ l → g (hb_param * (y k - y l)) ≠ 0 :=
    fun k l hkl ↦ hne_of_f (hy k l hkl)
  have hyδ_g : ∀ k l : Fin (n' + 1), ∀ s < r,
      g (hb_param * (y k - y l + ((s : ℂ) + 1) * δ)) ≠ 0 :=
    fun k l s hs ↦ hne_of_f (hyδ k l s hs)
  have hxy_g : ∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r,
      g (hb_param * (x i + y k + (s : ℂ) * δ)) ≠ 0 :=
    fun i k s hs ↦ hne_of_f (hxy i k s hs)
  rw [kajiharaNoumiSum_const_mul_exp_sq_comp_mul hC' r hbal hx_g hxδ_g hxy_g,
    kajiharaNoumiSum_const_mul_exp_sq_comp_mul hC' r hbal.symm hy_g hyδ_g
      (fun k i s hs ↦ by rw [add_comm (y k) (x i)]; exact hxy_g i k s hs)]
  have hbal_b : ∑ i, hb_param * a i = ∑ k, hb_param * b k := by
    simp_rw [← Finset.mul_sum, hbal]
  have hx' : ∀ i j : Fin (m' + 1), i ≠ j → g (hb_param * x i - hb_param * x j) ≠ 0 :=
    fun i j hij ↦ by rw [← mul_sub]; exact hx_g i j hij
  have hxδ' : ∀ i j : Fin (m' + 1), ∀ s < r,
      g (hb_param * x i - hb_param * x j + ((s : ℂ) + 1) * (hb_param * δ)) ≠ 0 :=
    fun i j s hs ↦ by
      rw [show hb_param * x i - hb_param * x j + ((s : ℂ) + 1) * (hb_param * δ) =
        hb_param * (x i - x j + ((s : ℂ) + 1) * δ) by ring]
      exact hxδ_g i j s hs
  have hy' : ∀ k l : Fin (n' + 1), k ≠ l → g (hb_param * y k - hb_param * y l) ≠ 0 :=
    fun k l hkl ↦ by rw [← mul_sub]; exact hy_g k l hkl
  have hyδ' : ∀ k l : Fin (n' + 1), ∀ s < r,
      g (hb_param * y k - hb_param * y l + ((s : ℂ) + 1) * (hb_param * δ)) ≠ 0 :=
    fun k l s hs ↦ by
      rw [show hb_param * y k - hb_param * y l + ((s : ℂ) + 1) * (hb_param * δ) =
        hb_param * (y k - y l + ((s : ℂ) + 1) * δ) by ring]
      exact hyδ_g k l s hs
  have hxy' : ∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r,
      g (hb_param * x i + hb_param * y k + (s : ℂ) * (hb_param * δ)) ≠ 0 :=
    fun i k s hs ↦ by
      rw [show hb_param * x i + hb_param * y k + (s : ℂ) * (hb_param * δ) =
        hb_param * (x i + y k + (s : ℂ) * δ) by ring]
      exact hxy_g i k s hs
  have hdu : kajiharaNoumiSum g r (fun i ↦ hb_param * x i) (fun i ↦ hb_param * a i)
      (fun k ↦ hb_param * y k) (fun k ↦ hb_param * b k) (hb_param * δ) =
      kajiharaNoumiSum g r (fun k ↦ hb_param * y k) (fun k ↦ hb_param * b k)
        (fun i ↦ hb_param * x i) (fun i ↦ hb_param * a i) (hb_param * δ) := by
    rcases hg_fam with rfl | rfl | ⟨τ, rfl⟩
    · exact kajiharaNoumi_duality_sin r hbal_b hx' hxδ' hy' hyδ' hxy'
    · exact kajiharaNoumi_duality_id r hbal_b hx' hxδ' hy' hyδ' hxy'
    · exact kajiharaNoumi_duality_jacobiOddTheta τ r hbal_b hx' hxδ' hy' hyδ' hxy'
  rw [hdu]
  congr 1
  congr 1
  simp_rw [mul_comm (a _) (x _), mul_comm (b _) (y _)]
  ring

private lemma kajiharaNoumi_duality_zero_left {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n' r : ℕ) {x a : Fin 0 → ℂ} {y b : Fin (n' + 1) → ℂ} {δ : ℂ}
    (hbal : ∑ i, a i = ∑ k, b k)
    (hy : ∀ k l : Fin (n' + 1), k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin (n' + 1), ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0) :
    kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
  obtain ⟨c, hc⟩ := exists_avoiding_shift hf.differentiable hf.exists_ne_zero y δ r
  have hbal' : ∑ i : Fin 1, (![0] : Fin 1 → ℂ) i = ∑ k, b k := by
    simpa using hbal
  have h1 := kajiharaNoumi_duality_succ hf r (x := ![c]) (a := ![0]) (y := y) (b := b) (δ := δ)
    hbal' (fun i j hij ↦ (hij (Subsingleton.elim (α := Fin 1) i j)).elim)
    (fun _ _ s hs ↦ by simpa using hyδ 0 0 s hs) hy hyδ
    (fun _ k s hs ↦ by simpa using hc k s hs)
  have hLHS_eq : kajiharaNoumiSum f r x a y b δ =
      kajiharaNoumiSum f r ![c] ![0] y b δ := by
    rcases r with _ | r'
    · simp only [kajiharaNoumiSum_def, Finset.piAntidiag_zero, Finset.sum_singleton]
      rw [kajiharaNoumiTerm_def, kajiharaNoumiTerm_def]
      simp [diffProd_zero]
    · have hemp : (Finset.univ : Finset (Fin 0)).piAntidiag (r' + 1) = ∅ := by
        ext μ
        simp only [Finset.mem_piAntidiag, Fin.sum_univ_zero, Finset.notMem_empty, iff_false]
        intro h; exact Nat.zero_ne_add_one r' h.1
      have hsing : (Finset.univ : Finset (Fin 1)).piAntidiag (r' + 1) = {![r' + 1]} := by
        ext μ
        simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
          Finset.mem_singleton, Fin.sum_univ_one]
        constructor
        · intro h; ext i; fin_cases i; exact h
        · intro h; rw [h]; simp
      rw [kajiharaNoumiSum_def, hemp, Finset.sum_empty, kajiharaNoumiSum_def, hsing,
        Finset.sum_singleton]
      have h0 : thetaShiftFac f (c - c + (0 : ℂ)) δ (r' + 1) = 0 := by
        rw [thetaShiftFac_succ', sub_self, zero_add, hf.map_zero, zero_mul]
      have hfac0 : (∏ i : Fin 1, ∏ j : Fin 1,
          thetaShiftFac f (![c] i - ![c] j + ![0] j) δ (![r' + 1] i) /
            thetaShiftFac f (![c] i - ![c] j + δ) δ (![r' + 1] i)) = 0 := by
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
        rw [h0, zero_div]
      rw [kajiharaNoumiTerm_def, hfac0, mul_zero, zero_mul]
  have hRHS_eq : kajiharaNoumiSum f r y b x a δ =
      kajiharaNoumiSum f r y b ![c] ![0] δ := by
    simp only [kajiharaNoumiSum_def]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_le : ∀ k, ν k ≤ r := fun k ↦ by
      rw [← (Finset.mem_piAntidiag.mp hν).1]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    rw [kajiharaNoumiTerm_def]
    simp only [Fin.prod_univ_zero]
    congr 1
    simp_rw [Fin.prod_univ_one]
    have hprod1 : (∏ k : Fin (n' + 1),
        thetaShiftFac f (y k + ![c] 0 - ![0] 0) δ (ν k) /
          thetaShiftFac f (y k + ![c] 0) δ (ν k)) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hne : thetaShiftFac f (y k + c) δ (ν k) ≠ 0 :=
        thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ by
          rw [show y k + c + (s : ℂ) * δ = c + y k + (s : ℂ) * δ by ring]
          exact hc k s (lt_of_lt_of_le hs (hν_le k))
      simpa using div_self hne
    rw [Finset.prod_const_one, hprod1]
  rw [hLHS_eq, hRHS_eq, h1]

/-- **Kajihara--Noumi multiple elliptic hypergeometric duality theorem** (Theorem 2.2 of
Kajihara--Noumi 2003): for any nonzero entire
solution $f : \mathbb{C} \to \mathbb{C}$ of Hirota's three-term addition equation
(`Complex.IsHirotaEntire`), any $m, n, r \in \mathbb{N}$, and parameters
$x, a : \mathrm{Fin}\,m \to \mathbb{C}$, $y, b : \mathrm{Fin}\,n \to \mathbb{C}$,
$\delta \in \mathbb{C}$ satisfying the balancing condition $\sum_{i} a_i = \sum_{k} b_k$ and
nonvanishing denominators,
$$
\sum_{|\mu| = r} \frac{\Delta(x + \mu\delta)}{\Delta(x)}
  \prod_{i, j} \frac{[x_i - x_j + a_j]_{\mu_i}}{[x_i - x_j + \delta]_{\mu_i}}
  \prod_{i, k} \frac{[x_i + y_k - b_k]_{\mu_i}}{[x_i + y_k]_{\mu_i}}
= \sum_{|\nu| = r} \frac{\Delta(y + \nu\delta)}{\Delta(y)}
  \prod_{k, l} \frac{[y_k - y_l + b_l]_{\nu_k}}{[y_k - y_l + \delta]_{\nu_k}}
  \prod_{k, i} \frac{[y_k + x_i - a_i]_{\nu_k}}{[y_k + x_i]_{\nu_k}}.
$$ -/
theorem kajiharaNoumi_duality {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} (r : ℕ) {x a : Fin m → ℂ} {y b : Fin n → ℂ} {δ : ℂ}
    (hbal : ∑ i, a i = ∑ k, b k)
    (hx : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin m, ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin n, ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin m, ∏ j : Fin m,
          thetaShiftFac f (x i - x j + a j) δ (μ i) /
            thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin m, ∏ k : Fin n,
          thetaShiftFac f (x i + y k - b k) δ (μ i) /
            thetaShiftFac f (x i + y k) δ (μ i)) =
    ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r,
      (diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) / diffProd f y) *
        (∏ k : Fin n, ∏ l : Fin n,
          thetaShiftFac f (y k - y l + b l) δ (ν k) /
            thetaShiftFac f (y k - y l + δ) δ (ν k)) *
        (∏ k : Fin n, ∏ i : Fin m,
          thetaShiftFac f (y k + x i - a i) δ (ν k) /
            thetaShiftFac f (y k + x i) δ (ν k)) := by
  change kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ
  rcases m with _ | m' <;> rcases n with _ | n'
  · rcases r with _ | r'
    · simp only [kajiharaNoumiSum_def, Finset.piAntidiag_zero, Finset.sum_singleton]
      rw [kajiharaNoumiTerm_def, kajiharaNoumiTerm_def]
      simp [diffProd_zero]
    · have hemp : (Finset.univ : Finset (Fin 0)).piAntidiag (r' + 1) = ∅ := by
        ext μ
        simp only [Finset.mem_piAntidiag, Fin.sum_univ_zero, Finset.notMem_empty, iff_false]
        intro h; exact Nat.zero_ne_add_one r' h.1
      simp_rw [kajiharaNoumiSum_def, hemp, Finset.sum_empty]
  · exact kajiharaNoumi_duality_zero_left hf n' r hbal hy hyδ
  · exact (kajiharaNoumi_duality_zero_left hf m' r hbal.symm hx hxδ).symm
  · exact kajiharaNoumi_duality_succ hf r hbal hx hxδ hy hyδ hxy

/-- Specialization of `RuijsenaarsMacdonald.kajiharaNoumi_duality` at nonnegative integer multiples
of $\delta$,
$a_i = M_i \delta$ and $b_k = N_k \delta$ with $\sum_i M_i = \sum_k N_k$. -/
theorem kajiharaNoumi_duality_nat {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} (r : ℕ) (M : Fin m → ℕ) (N : Fin n → ℕ)
    (hMN : ∑ i, M i = ∑ k, N k) {x : Fin m → ℂ} {y : Fin n → ℂ} {δ : ℂ}
    (hx : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin m, ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin n, ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin m, ∏ j : Fin m,
          thetaShiftFac f (x i - x j + (M j : ℂ) * δ) δ (μ i) /
            thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin m, ∏ k : Fin n,
          thetaShiftFac f (x i + y k - (N k : ℂ) * δ) δ (μ i) /
            thetaShiftFac f (x i + y k) δ (μ i)) =
    ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r,
      (diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) / diffProd f y) *
        (∏ k : Fin n, ∏ l : Fin n,
          thetaShiftFac f (y k - y l + (N l : ℂ) * δ) δ (ν k) /
            thetaShiftFac f (y k - y l + δ) δ (ν k)) *
        (∏ k : Fin n, ∏ i : Fin m,
          thetaShiftFac f (y k + x i - (M i : ℂ) * δ) δ (ν k) /
            thetaShiftFac f (y k + x i) δ (ν k)) := by
  have hbal : (∑ i, (M i : ℂ) * δ) = ∑ k, (N k : ℂ) * δ := by
    simp_rw [← Finset.sum_mul, ← Nat.cast_sum, hMN]
  exact kajiharaNoumi_duality hf r hbal hx hxδ hy hyδ hxy

/-- Domain-authentic elliptic non-vacuity witness for `RuijsenaarsMacdonald.kajiharaNoumi_duality`:
at
$\tau = i$, $f = \vartheta(i, \cdot)$, $m = n = 2$, $r = 1$, $\delta = 1 / 10$,
$x = (1 / 10, 3 / 10)$, $y = (1 / 10, 4 / 10)$, $a = (1 / 4, 1 / 4)$, $b = (1 / 5, 3 / 10)$,
all nonvanishing and balancing hypotheses hold jointly and the elliptic duality identity holds. -/
theorem kajiharaNoumi_duality_elliptic_witness :
    let τ : ℍ := UpperHalfPlane.I
    let f : ℂ → ℂ := τ.jacobiOddTheta
    let x : Fin 2 → ℂ := ![1 / 10, 3 / 10]
    let y : Fin 2 → ℂ := ![1 / 10, 4 / 10]
    let a : Fin 2 → ℂ := ![1 / 4, 1 / 4]
    let b : Fin 2 → ℂ := ![1 / 5, 3 / 10]
    let δ : ℂ := 1 / 10
    ∑ μ ∈ (Finset.univ : Finset (Fin 2)).piAntidiag (1 : ℕ),
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin 2, ∏ j : Fin 2,
          thetaShiftFac f (x i - x j + a j) δ (μ i) /
            thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin 2, ∏ k : Fin 2,
          thetaShiftFac f (x i + y k - b k) δ (μ i) /
            thetaShiftFac f (x i + y k) δ (μ i)) =
    ∑ ν ∈ (Finset.univ : Finset (Fin 2)).piAntidiag (1 : ℕ),
      (diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) / diffProd f y) *
        (∏ k : Fin 2, ∏ l : Fin 2,
          thetaShiftFac f (y k - y l + b l) δ (ν k) /
            thetaShiftFac f (y k - y l + δ) δ (ν k)) *
        (∏ k : Fin 2, ∏ i : Fin 2,
          thetaShiftFac f (y k + x i - a i) δ (ν k) /
            thetaShiftFac f (y k + x i) δ (ν k)) := by
  have hreal_notMem : ∀ r : ℝ, r ≠ 0 → -1 < r → r < 1 →
      (r : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
    intro r hr0 hr1 hr2 h0
    rw [PeriodPair.mem_lattice] at h0
    obtain ⟨m, n, hmn⟩ := h0
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
      UpperHalfPlane.coe_I, mul_one] at hmn
    have him := congrArg Complex.im hmn
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.I_im, mul_one, Complex.intCast_im, Complex.I_re, mul_zero, add_zero] at him
    have hm0 : m = 0 := by exact_mod_cast him
    have hre := congrArg Complex.re hmn
    simp only [hm0, Int.cast_zero, zero_mul, zero_add, Complex.ofReal_re,
      Complex.intCast_re] at hre
    have hrn : r = (n : ℝ) := hre.symm
    rcases Int.lt_trichotomy n 0 with hn | rfl | hn
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      linarith
    · simp only [Int.cast_zero] at hrn; exact hr0 hrn
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
  have hk : ∀ (r : ℝ) {z : ℂ}, r ≠ 0 → -1 < r → r < 1 → z = (r : ℂ) →
      UpperHalfPlane.I.jacobiOddTheta z ≠ 0 := fun r _ h0 h1 h2 hz ↦ by
    rw [ne_eq, UpperHalfPlane.jacobiOddTheta_eq_zero_iff, hz]
    exact hreal_notMem r h0 h1 h2
  refine kajiharaNoumi_duality (Complex.isHirotaEntire_jacobiOddTheta UpperHalfPlane.I) 1
    (by norm_num [Fin.sum_univ_two]) ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hk (-2 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
    · exact hk (2 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Matrix.cons_val_zero]; norm_num)
    · exact (hij rfl).elim
  · intro i j s hs
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    fin_cases i <;> fin_cases j
    · exact hk (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, CharP.cast_eq_zero]; norm_num)
    · exact hk (-1 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, CharP.cast_eq_zero]; norm_num)
    · exact hk (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Matrix.cons_val_zero, CharP.cast_eq_zero]; norm_num)
    · exact hk (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          CharP.cast_eq_zero]; norm_num)
  · intro k l hkl
    fin_cases k <;> fin_cases l
    · exact (hkl rfl).elim
    · exact hk (-3 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
    · exact hk (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Matrix.cons_val_zero]; norm_num)
    · exact (hkl rfl).elim
  · intro k l s hs
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    fin_cases k <;> fin_cases l
    · exact hk (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, CharP.cast_eq_zero]; norm_num)
    · exact hk (-2 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, CharP.cast_eq_zero]; norm_num)
    · exact hk (4 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Matrix.cons_val_zero, CharP.cast_eq_zero]; norm_num)
    · exact hk (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          CharP.cast_eq_zero]; norm_num)
  · intro i k s hs
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    fin_cases i <;> fin_cases k
    · exact hk (2 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, CharP.cast_eq_zero]; norm_num)
    · exact hk (5 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, CharP.cast_eq_zero]; norm_num)
    · exact hk (4 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Matrix.cons_val_zero, CharP.cast_eq_zero]; norm_num)
    · exact hk (7 / 10) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          CharP.cast_eq_zero]; norm_num)

end MainTheorem

end RuijsenaarsMacdonald
