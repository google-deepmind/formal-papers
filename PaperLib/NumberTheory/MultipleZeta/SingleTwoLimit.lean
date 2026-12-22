/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicLimit

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Cyclotomic Limits for Single-Two-Rest-One Tuples

Convergence of cyclotomic multiple $q$-harmonic sums $z_n(\{1\}^a, 2, \{1\}^b; e^{2\pi i / n})$
as $n \to \infty$ over $\mathbb{C}$ for every $a, b \in \mathbb{N}$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* grouping the outer sum by the index carrying weight $2$ and expanding the prefix and suffix
  subsums via `MultipleZeta.seqHarmonicSum_shift` and `MultipleZeta.qInt_sub_refl_term` from
  `PaperLib.NumberTheory.MultipleZeta.QHarmonicLimit`;
* midpoint splitting at $\lfloor n / 2 \rfloor$ combined with the uniform all-ones bound
  `MultipleZeta.norm_cyclotomicQHarmonic_replicate_one_le`, the chordal sine bound
  `MultipleZeta.inv_norm_qInt_exp_le_of_le_half`, and the logarithmic harmonic-sum bound to obtain
  a summable majorant $(1 + \log m)^{a + b} / m^2$;
* Tannery dominated convergence yielding existence of the limit and agreement with
  `MultipleZeta.cyclotomicQHarmonicLimit`, together with evaluations for $[2]$ and $[1, 2]$.

## Main results

- `PaperLib.MultipleZeta.exists_tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one`:
  existence of the cyclotomic limit for $(\{1\}^a, 2, \{1\}^b)$ ($a, b \in \mathbb{N}$).
- `PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one`:
  convergence to `MultipleZeta.cyclotomicQHarmonicLimit`.
- `PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_zero_two_zero`: evaluation for
  $(a, b) = (0, 0)$ matching $\xi([2]) = \pi^2 / 3$.

## References

- H. Bachmann, Y. Takeyama, and K. Tasaka, *Cyclotomic analogues of finite multiple zeta values*,
  Compos. Math. **154** (2018), no. 12, 2701–2721, `doi:10.1112/s0010437x18007583`.
- J. Zhao, *Multiple q-zeta functions and multiple q-polylogarithms*, Ramanujan J. **14** (2007),
  no. 2, 189–221, `doi:10.1007/s11139-007-9025-9`.
- J. Zhao, *Wolstenholme type theorem for multiple harmonic sums*, Int. J. Number Theory **4**
  (2008), no. 1, 73–106, `doi:10.1142/s1793042108001146`.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications, World Scientific, 2015, `doi:10.1142/9634`.
- G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9781107325937`.
* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).

## Tags

multiple zeta values, cyclotomic q-harmonic sums, Tannery dominated convergence
-/

public section

open Filter Finset MultipleZeta
open scoped Topology

namespace PaperLib.MultipleZeta

section SingleTwoRestOne

private lemma norm_zetaRoot (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma seqHarmonicSum_replicate_neg {R : Type*} [CommRing R] (M c : ℕ) (f : ℕ → R) :
    seqHarmonicSum M (List.replicate c fun k ↦ -f k) =
      (-1 : R) ^ c * seqHarmonicSum M (List.replicate c f) := by
  induction c generalizing M with
  | zero => simp
  | succ c ih =>
    simp only [List.replicate_succ, seqHarmonicSum_cons, pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ih (m - 1)]; ring

private lemma seqHarmonicSum_tendsto_of_fixed (M c : ℕ) (F : ℕ → ℕ → ℂ) (G : ℕ → ℂ)
    (hF : ∀ k, 1 ≤ k → k ≤ M → Filter.Tendsto (fun n ↦ F n k) Filter.atTop (nhds (G k))) :
    Filter.Tendsto (fun n ↦ seqHarmonicSum M (List.replicate c (F n))) Filter.atTop
      (nhds (seqHarmonicSum M (List.replicate c G))) := by
  induction c generalizing M with
  | zero => simp
  | succ c ih =>
    simp_rw [List.replicate_succ, seqHarmonicSum_cons]
    refine tendsto_finsetSum (Finset.Icc 1 M) fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    exact (hF m hm1 hmM).mul (ih (m - 1) fun k hk1 hkm ↦ hF k hk1 (by omega))

private lemma seqHarmonicStarSum_tendsto_of_fixed (M c : ℕ) (F : ℕ → ℕ → ℂ) (G : ℕ → ℂ)
    (hF : ∀ k, 1 ≤ k → k ≤ M → Filter.Tendsto (fun n ↦ F n k) Filter.atTop (nhds (G k))) :
    Filter.Tendsto (fun n ↦ seqHarmonicStarSum M (List.replicate c (F n))) Filter.atTop
      (nhds (seqHarmonicStarSum M (List.replicate c G))) := by
  induction c generalizing M with
  | zero => simp
  | succ c ih =>
    simp_rw [List.replicate_succ, seqHarmonicStarSum_cons]
    refine tendsto_finsetSum (Finset.Icc 1 M) fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    exact (hF m hm1 hmM).mul (ih m fun k hk1 hkm ↦ hF k hk1 (by omega))

private lemma seqHarmonicSum_append_cons {R : Type*} [CommRing R] (N : ℕ)
    (xs : List (ℕ → R)) (g : ℕ → R) (ys : List (ℕ → R)) :
    seqHarmonicSum N (xs ++ g :: ys) =
      ∑ m ∈ Finset.Icc 1 N,
        g m * seqHarmonicSum (m - 1) ys *
          seqHarmonicSum (N - m) (xs.map fun f k ↦ f (k + m)) := by
  induction xs generalizing N with
  | nil => simp
  | cons f xs ih =>
    rw [List.cons_append, seqHarmonicSum_cons]
    simp_rw [ih]
    -- Step 1: Swap the nested outer sum over `1 ≤ m < l ≤ N` via `(l, m) ↦ (m, l - m)`.
    have hswap : (∑ l ∈ Finset.Icc 1 N, f l * ∑ m ∈ Finset.Icc 1 (l - 1),
          g m * seqHarmonicSum (m - 1) ys *
            seqHarmonicSum (l - 1 - m) (xs.map fun h k ↦ h (k + m))) =
        ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N - m),
          f (k + m) * (g m * seqHarmonicSum (m - 1) ys *
            seqHarmonicSum (k - 1) (xs.map fun h r ↦ h (r + m))) := by
      rw [Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _, Finset.sum_sigma',
        Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
        (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
          have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
          have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.snd h
          exact Sigma.ext (by omega) (heq_of_eq h1))
        (fun q hq ↦ ⟨⟨q.2 + q.1, q.1⟩,
          by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega,
          Sigma.ext rfl (by simp)⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
          rw [Nat.sub_add_cancel (by omega), show p.1 - p.2 - 1 = p.1 - 1 - p.2 by omega])
    -- Step 2: Reassemble the shifted `f (· + m)` factor into `seqHarmonicSum (N - m)`.
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [List.map_cons, seqHarmonicSum_cons, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma cyclotomicQHarmonic_replicate_one_two_replicate_one_eq_sum (n a b : ℕ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fInv : ℕ → ℂ := fun k ↦ 1 / QAnalogue.qInt ζ k
    cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1) ζ =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2) *
          seqHarmonicSum (m - 1) (List.replicate a fInv) *
          seqHarmonicSum (n - 1 - m) (List.replicate b fun k ↦ fInv (k + m)) := by
  intro ζ fInv
  rw [cyclotomicQHarmonic_def, qHarmonicSum_def]
  have hmap : ((List.replicate a 1 ++ [2] ++ List.replicate b 1).map fun si : ℕ ↦
        (si : ℤ) - 1) = List.replicate a (0 : ℤ) ++ [(1 : ℤ)] ++ List.replicate b (0 : ℤ) := by
    simp [List.map_append]
  have hzip : (List.zipWith (fun si ti (m : ℕ) ↦
        ζ ^ ((m : ℤ) * ti) / QAnalogue.qInt ζ m ^ si)
      (List.replicate a 1 ++ [2] ++ List.replicate b 1)
      ((List.replicate a 1 ++ [2] ++ List.replicate b 1).map
        fun si : ℕ ↦ (si : ℤ) - 1)).reverse =
      List.replicate b fInv ++ (fun m : ℕ ↦ ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2) ::
        List.replicate a fInv := by
    rw [hmap, List.append_assoc, List.append_assoc, List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.reverse_append, List.reverse_append]
    have hrep (d : ℕ) : List.zipWith (fun si ti (m : ℕ) ↦
          ζ ^ ((m : ℤ) * ti) / QAnalogue.qInt ζ m ^ si)
        (List.replicate d 1) (List.replicate d (0 : ℤ)) = List.replicate d fInv := by
      rw [List.zipWith_replicate]; simp [fInv]
    simp [hrep a, hrep b, List.reverse_replicate]
  rw [hzip, seqHarmonicSum_append_cons]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [List.map_replicate]

private lemma cyclotomicQHarmonic_replicate_one_eq_seqHarmonicSum (n c : ℕ) (ζ : ℂ) :
    cyclotomicQHarmonic n (List.replicate c 1) ζ =
      seqHarmonicSum (n - 1) (List.replicate c fun k ↦ 1 / QAnalogue.qInt ζ k) := by
  rw [cyclotomicQHarmonic_def, qHarmonicSum_def, List.map_replicate, List.zipWith_replicate,
    List.reverse_replicate]
  simp

private lemma seqHarmonicSum_shift_replicate {R : Type*} [CommRing R] (N l d : ℕ) (f : ℕ → R) :
    seqHarmonicSum N (List.replicate d fun k ↦ f (k + l)) =
      (-1 : R) ^ d * ∑ c ∈ Finset.range (d + 1),
        (-1 : R) ^ (d - c) * seqHarmonicSum (N + l) (List.replicate (d - c) f) *
          seqHarmonicStarSum l (List.replicate c f) := by
  have hsh := seqHarmonicSum_shift N l (List.replicate d f)
  rw [List.map_replicate, List.length_replicate, ← Finset.sum_range_reflect _ (d + 1)] at hsh
  rw [hsh]; congr 1
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_le : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have htake : (List.replicate d f).take (d - c) = List.replicate (d - c) f := by
    simp [List.take_replicate]
  have hdrop : ((List.replicate d f).drop (d - c)).reverse = List.replicate c f := by
    simp [List.drop_replicate, List.reverse_replicate, show d - (d - c) = c by omega]
  rw [Nat.add_sub_cancel, htake, hdrop]

private lemma rightSplit_eq_sum_shift (n m b : ℕ) (hm : m ≤ n - 1) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fInv : ℕ → ℂ := fun k ↦ 1 / QAnalogue.qInt ζ k
    seqHarmonicSum (n - 1 - m) (List.replicate b fun k ↦ fInv (k + m)) =
      ∑ c ∈ Finset.range (b + 1),
        (-1 : ℂ) ^ c * cyclotomicQHarmonic n (List.replicate (b - c) 1) ζ *
          seqHarmonicStarSum m (List.replicate c fInv) := by
  intro ζ fInv
  rw [seqHarmonicSum_shift_replicate, Nat.sub_add_cancel hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_le : c ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  rw [← cyclotomicQHarmonic_replicate_one_eq_seqHarmonicSum, ← mul_assoc, ← mul_assoc]
  have hsign : (-1 : ℂ) ^ b * (-1 : ℂ) ^ (b - c) = (-1 : ℂ) ^ c := by
    rw [← pow_add, show b + (b - c) = 2 * (b - c) + c by omega, pow_add,
      (even_two_mul (b - c)).neg_pow, one_pow, one_mul]
  rw [hsign]

private lemma leftSplit_eq_sum_shift {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1)
    (a : ℕ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fInv : ℕ → ℂ := fun k ↦ 1 / QAnalogue.qInt ζ k
    let g : ℕ → ℂ := fun r ↦ ζ ^ (r : ℤ) / QAnalogue.qInt ζ r
    seqHarmonicSum (m - 1) (List.replicate a fInv) =
      ∑ c ∈ Finset.range (a + 1),
        cyclotomicQHarmonic n (List.replicate (a - c) 1) ζ *
          seqHarmonicStarSum (n - m) (List.replicate c g) := by
  intro ζ fInv g
  -- Step 1: Apply cyclotomic reflection `1 / [r]_ζ = -ζ^{n-r} / [n - r]_ζ`.
  have hrefl_fInv : ∀ r, 1 ≤ r → r ≤ n - 1 → fInv r = -g (n - r) := fun r hr1 hrn ↦ by
    have hr := qInt_sub_refl_term (c := 1) hn (by omega : n - r ≤ n)
    simp only [Nat.cast_one, sub_self, mul_zero, zpow_zero, pow_one] at hr
    rw [show n - (n - r) = r by omega] at hr
    dsimp only [fInv, g]; rw [hr]; ring
  -- Step 2: Reverse-shift the prefix of length `m - 1` and expand via `seqHarmonicSum_shift`.
  have hstep1 : seqHarmonicSum (m - 1) (List.replicate a fInv) =
      seqHarmonicSum (m - 1) (List.replicate a fun r' ↦ -g (r' + (n - m))) := by
    rw [← List.reverse_replicate (n := a) (a := fInv)]
    refine seqHarmonicSum_eq_reverse_shift (m - 1) _ _ (by simp) fun i k hk1 hkM ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_replicate]
    rw [show m - 1 + 1 - k + (n - m) = n - k by omega]
    exact hrefl_fInv k hk1 (by omega)
  rw [hstep1, seqHarmonicSum_replicate_neg, seqHarmonicSum_shift_replicate,
    show m - 1 + (n - m) = n - 1 by omega, ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
  -- Step 3: Reflect the full `n - 1` harmonic sums back to `cyclotomicQHarmonic`.
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hanti_g : (-1 : ℂ) ^ (a - c) * seqHarmonicSum (n - 1) (List.replicate (a - c) g) =
      cyclotomicQHarmonic n (List.replicate (a - c) 1) ζ := by
    rw [← seqHarmonicSum_replicate_neg, cyclotomicQHarmonic_replicate_one_eq_seqHarmonicSum]
    symm; rw [← List.reverse_replicate (n := a - c) (a := fInv)]
    refine seqHarmonicSum_eq_reverse_shift (n - 1) _ _ (by simp) fun i k hk1 hkn ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_replicate]
    rw [show n - 1 + 1 - k = n - k by omega]
    exact hrefl_fInv k hk1 hkn
  rw [← hanti_g]

private lemma norm_seqHarmonicSum_replicate_le (M c : ℕ) (f : ℕ → ℂ) (B : ℕ → ℝ)
    (hB : ∀ k, 1 ≤ k → k ≤ M → ‖f k‖ ≤ B k) (hB0 : ∀ k, 0 ≤ B k) :
    ‖seqHarmonicSum M (List.replicate c f)‖ ≤ (∑ k ∈ Finset.Icc 1 M, B k) ^ c := by
  induction c generalizing M with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, seqHarmonicSum_cons, pow_succ', Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (a := 1) (by omega : m - 1 ≤ M)) (fun k _ _ ↦ hB0 k)
    rw [norm_mul]
    exact mul_le_mul (hB m hm1 hmM)
      ((ih (m - 1) (fun k h1 h2 ↦ hB k h1 (by omega))).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hB0 k) hsub c))
      (norm_nonneg _) (hB0 m)

private lemma norm_seqHarmonicStarSum_replicate_le (M c : ℕ) (f : ℕ → ℂ) (B : ℕ → ℝ)
    (hB : ∀ k, 1 ≤ k → k ≤ M → ‖f k‖ ≤ B k) (hB0 : ∀ k, 0 ≤ B k) :
    ‖seqHarmonicStarSum M (List.replicate c f)‖ ≤ (∑ k ∈ Finset.Icc 1 M, B k) ^ c := by
  induction c generalizing M with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, seqHarmonicStarSum_cons, pow_succ', Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (a := 1) hmM) (fun k _ _ ↦ hB0 k)
    rw [norm_mul]
    exact mul_le_mul (hB m hm1 hmM)
      ((ih m (fun k h1 h2 ↦ hB k h1 (by omega))).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hB0 k) hsub c))
      (norm_nonneg _) (hB0 m)

private lemma sum_Icc_pi_div_two_inv_le (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, Real.pi / (2 * (k : ℝ))) ≤
      (Real.pi / 2) * (1 + Real.log M) := by
  rcases eq_or_ne M 0 with rfl | _
  · simp only [Order.lt_one_iff, Icc_eq_empty_of_lt, sum_empty, Nat.cast_zero, Real.log_zero,
      add_zero, mul_one]
    positivity
  · have hharm : (∑ k ∈ Finset.Icc 1 M, Real.pi / (2 * (k : ℝ))) =
        (Real.pi / 2) * (harmonic M : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Rat.cast_inv, Rat.cast_natCast]; ring
    rw [hharm]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)

private lemma summable_one_add_log_pow_div_sq (d : ℕ) :
    Summable (fun k : ℕ ↦ (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ d / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  -- Step 1: Choose cutoff `N₀` past which `log x ≥ 1` and `(log x)^d ≤ x^(1/2)`.
  have ho := isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
    ((ho.bound zero_lt_one).and (eventually_ge_atTop 1)))
  let N₀ : ℕ := Nat.ceil (max X 1)
  have hp : Summable (fun k : ℕ ↦ (2 : ℝ) ^ d * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
      (add_left_injective 1)).congr fun k ↦ by simp).mul_left _
  -- Step 2: Compare shifted terms `k + N₀ + 1` against the summable `3/2`-series.
  refine (summable_nat_add_iff N₀).mp ?_
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) ((summable_nat_add_iff N₀).mpr hp)
  · have h1 : (1 : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N₀ + 1)
    exact div_nonneg (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg h1)) _) (by positivity)
  · have hxX : X ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by
      have hceil : max X 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
      have hle : (N₀ : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N₀ ≤ k + N₀ + 1)
      linarith [le_max_left X 1]
    obtain ⟨h1, hbd, hx1⟩ := hX ((k + N₀ + 1 : ℕ) : ℝ) hxX
    have hx_pos : (0 : ℝ) < ((k + N₀ + 1 : ℕ) : ℝ) := by linarith
    have hlog0 : 0 ≤ Real.log ((k + N₀ + 1 : ℕ) : ℝ) := Real.log_nonneg hx1
    have hlog_pow : (1 + Real.log ((k + N₀ + 1 : ℕ) : ℝ)) ^ d ≤
        (2 : ℝ) ^ d * ((k + N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), one_mul] at hbd
      calc (1 + Real.log ((k + N₀ + 1 : ℕ) : ℝ)) ^ d
        _ ≤ (2 * Real.log ((k + N₀ + 1 : ℕ) : ℝ)) ^ d :=
              pow_le_pow_left₀ (by linarith) (by linarith) d
        _ = (2 : ℝ) ^ d * Real.log ((k + N₀ + 1 : ℕ) : ℝ) ^ (d : ℝ) := by
              rw [mul_pow, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ d * ((k + N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    have hrpow : ((k + N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + N₀ + 1 : ℕ) : ℝ) ^ 2 =
        (((k + N₀ : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show ((k + N₀ + 1 : ℕ) : ℝ) = ((k + N₀ : ℕ) + 1 : ℝ) by push_cast; ring,
        ← Real.rpow_natCast ((k + N₀ : ℕ) + 1 : ℝ) 2,
        ← Real.rpow_sub (by positivity : (0 : ℝ) < (k + N₀ : ℕ) + 1),
        show (1 / 2 : ℝ) - (2 : ℕ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    calc (1 + Real.log ((k + N₀ + 1 : ℕ) : ℝ)) ^ d / ((k + N₀ + 1 : ℕ) : ℝ) ^ 2
      _ ≤ ((2 : ℝ) ^ d * ((k + N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) /
            ((k + N₀ + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ d * (((k + N₀ : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_div_assoc, hrpow]

private noncomputable def replicateOneHarmBound (d : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (d + 1),
    ((2 * Real.pi) ^ (d - c) / (((d - c + 1).factorial : ℕ) : ℝ)) * (Real.pi / 2) ^ c

private lemma replicateOneHarmBound_nonneg (d : ℕ) : 0 ≤ replicateOneHarmBound d :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma norm_zetaRoot_zpow_div_qInt_sq_le {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m)
    (hm2 : m ≤ n / 2) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    ‖ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2‖ ≤ (Real.pi / 2) ^ 2 / (m : ℝ) ^ 2 := by
  intro ζ
  rw [norm_div, norm_zpow, norm_zetaRoot, one_zpow, norm_pow, one_div, ← inv_pow]
  calc ((‖QAnalogue.qInt ζ m‖)⁻¹) ^ 2
    _ ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (inv_norm_qInt_exp_le_of_le_half hn hm1 hm2) 2
    _ = (Real.pi / 2) ^ 2 / (m : ℝ) ^ 2 := by ring

private lemma norm_seqHarmonicSum_replicate_log_le (k c : ℕ) (f : ℕ → ℂ)
    (hf : ∀ r, 1 ≤ r → r ≤ k → ‖f r‖ ≤ Real.pi / (2 * (r : ℝ))) :
    ‖seqHarmonicSum k (List.replicate c f)‖ ≤
      (Real.pi / 2) ^ c * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ c := by
  let B : ℕ → ℝ := fun r ↦ Real.pi / (2 * (r : ℝ))
  have hs1 := norm_seqHarmonicSum_replicate_le k c f B hf (fun _ ↦ by positivity)
  have hsub : ∑ r ∈ Finset.Icc 1 k, B r ≤ ∑ r ∈ Finset.Icc 1 (k + 1), B r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ k))
      fun _ _ _ ↦ by positivity
  have hsum_bd := hsub.trans (sum_Icc_pi_div_two_inv_le (k + 1))
  have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_bd c
  exact hs1.trans (hpow.trans_eq (mul_pow _ _ _))

private lemma norm_replicateOne_shift_sum_le {n k d : ℕ} (hn : 2 ≤ n)
    (σ : ℂ) (hσ : ‖σ‖ = 1) (f : ℕ → ℂ)
    (hf : ∀ r, 1 ≤ r → r ≤ k + 1 → ‖f r‖ ≤ Real.pi / (2 * (r : ℝ))) :
    ‖∑ c ∈ Finset.range (d + 1),
        σ ^ c * cyclotomicQHarmonic n (List.replicate (d - c) 1)
          (Complex.exp (2 * Real.pi * Complex.I / n)) *
        seqHarmonicStarSum (k + 1) (List.replicate c f)‖ ≤
      replicateOneHarmBound d * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ d := by
  let B : ℕ → ℝ := fun r ↦ Real.pi / (2 * (r : ℝ))
  have hlog_ge : 1 ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith [Real.log_nonneg h1]
  refine (norm_sum_le _ _).trans ?_
  rw [replicateOneHarmBound, Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hc_le : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  rw [norm_mul, norm_mul, norm_pow, hσ, one_pow, one_mul]
  have hz_le := norm_cyclotomicQHarmonic_replicate_one_le n (d - c) (by omega)
  have hstar_le := (norm_seqHarmonicStarSum_replicate_le (k + 1) c f B hf
    (fun _ ↦ by positivity)).trans
    ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_Icc_pi_div_two_inv_le (k + 1)) c).trans_eq (mul_pow _ _ _))
  have hpow_c := pow_le_pow_right₀ hlog_ge hc_le
  calc ‖cyclotomicQHarmonic n (List.replicate (d - c) 1) _‖ *
        ‖seqHarmonicStarSum (k + 1) (List.replicate c f)‖
    _ ≤ ((2 * Real.pi) ^ (d - c) / ((d - c + 1).factorial : ℝ)) *
          ((Real.pi / 2) ^ c * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ c) :=
          mul_le_mul hz_le hstar_le (norm_nonneg _) (by positivity)
    _ ≤ ((2 * Real.pi) ^ (d - c) / ((d - c + 1).factorial : ℝ)) *
          ((Real.pi / 2) ^ c * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ d) := by gcongr
    _ = ((2 * Real.pi) ^ (d - c) / ((d - c + 1).factorial : ℝ)) * (Real.pi / 2) ^ c *
          (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ d := by ring

private lemma singleTwo_ite_norm_le (k M a b : ℕ) (Z P₁ P₂ : ℂ) (c₂ : ℝ) (hc₂ : 0 ≤ c₂)
    (hp : k + 1 ≤ M → ‖Z‖ ≤ (Real.pi / 2) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 ∧
      ‖P₁‖ ≤ (Real.pi / 2) ^ a * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ a ∧
      ‖P₂‖ ≤ c₂ * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ b) :
    ‖if k + 1 ≤ M then Z * P₁ * P₂ else 0‖ ≤
      ((Real.pi / 2) ^ (2 + a) * c₂) *
        ((1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (a + b) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  split_ifs with hkm
  · obtain ⟨hz, hp₁, hp₂⟩ := hp hkm
    rw [norm_mul, norm_mul]
    calc ‖Z‖ * ‖P₁‖ * ‖P₂‖
      _ ≤ ((Real.pi / 2) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) *
            ((Real.pi / 2) ^ a * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ a) *
            (c₂ * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ b) :=
            mul_le_mul (mul_le_mul hz hp₁ (norm_nonneg _) (by positivity)) hp₂ (norm_nonneg _)
              (by positivity)
      _ = ((Real.pi / 2) ^ (2 + a) * c₂) *
            ((1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (a + b) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
            rw [pow_add (Real.pi / 2) 2 a, pow_add (1 + Real.log ((k + 1 : ℕ) : ℝ)) a b]; ring
  · rw [norm_zero]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact mul_nonneg (by positivity)
      (div_nonneg (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg h1)) _) (by positivity))

private noncomputable def singleTwoLeftPiece (a b n k : ℕ) : ℂ :=
  if k + 1 ≤ n / 2 then
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fInv : ℕ → ℂ := fun r ↦ 1 / QAnalogue.qInt ζ r
    (ζ ^ ((k + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ (k + 1) ^ 2) *
      seqHarmonicSum k (List.replicate a fInv) *
      seqHarmonicSum (n - 1 - (k + 1)) (List.replicate b fun r ↦ fInv (r + (k + 1)))
  else 0

private noncomputable def singleTwoRightPiece (a b n k : ℕ) : ℂ :=
  if k + 1 ≤ n - 1 - n / 2 then
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fInv : ℕ → ℂ := fun r ↦ 1 / QAnalogue.qInt ζ r
    let m := n - (k + 1)
    (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2) *
      seqHarmonicSum (m - 1) (List.replicate a fInv) *
      seqHarmonicSum (n - 1 - m) (List.replicate b fun r ↦ fInv (r + m))
  else 0

private lemma cyclotomicQHarmonic_singleTwo_split_tsum (a b n : ℕ) (hn : 2 ≤ n) :
    cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1)
        (Complex.exp (2 * Real.pi * Complex.I / n)) =
      (∑' k : ℕ, singleTwoLeftPiece a b n k) + (∑' k : ℕ, singleTwoRightPiece a b n k) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  let fInv : ℕ → ℂ := fun r ↦ 1 / QAnalogue.qInt ζ r
  rw [cyclotomicQHarmonic_replicate_one_two_replicate_one_eq_sum]
  have hIcc : Finset.Icc 1 (n - 1) =
      Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by simp only [Finset.mem_Icc] at hm1 hm2; omega
  rw [hIcc, Finset.sum_union hdisj]
  have hL : (∑ m ∈ Finset.Icc 1 (n / 2), (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2) *
        seqHarmonicSum (m - 1) (List.replicate a fInv) *
        seqHarmonicSum (n - 1 - m) (List.replicate b fun k ↦ fInv (k + m))) =
      ∑' k : ℕ, singleTwoLeftPiece a b n k := by
    rw [tsum_eq_sum (s := Finset.range (n / 2)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; exact ite_eq_right (by omega)]
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨k + 1,
        by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; dsimp only [singleTwoLeftPiece]
        rw [ite_eq_left (by omega), Nat.sub_add_cancel hm.1])
  have hR : (∑ m ∈ Finset.Icc (n / 2 + 1) (n - 1), (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2) *
        seqHarmonicSum (m - 1) (List.replicate a fInv) *
        seqHarmonicSum (n - 1 - m) (List.replicate b fun k ↦ fInv (k + m))) =
      ∑' k : ℕ, singleTwoRightPiece a b n k := by
    rw [tsum_eq_sum (s := Finset.range (n - 1 - n / 2)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; exact ite_eq_right (by omega)]
    refine Finset.sum_bij (fun m _ ↦ n - 1 - m)
      (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨n - (k + 1),
        by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_range] at hk; omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; dsimp only [singleTwoRightPiece]
        rw [ite_eq_left (by omega), show n - (n - 1 - m + 1) = m by omega])
  rw [hL, hR]

private lemma exists_tendsto_singleTwoLeftPiece (a b : ℕ) :
    ∃ L : ℂ, Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℕ, singleTwoLeftPiece a b n k)
      Filter.atTop (nhds L) := by
  let gLim : ℕ → ℂ := fun k ↦
    (1 / ((k + 1 : ℕ) : ℂ) ^ 2) * seqHarmonicSum k (List.replicate a fun r ↦ 1 / (r : ℂ)) *
      (∑ c ∈ Finset.range (b + 1), (-1 : ℂ) ^ c *
        ((-(2 * Real.pi * Complex.I)) ^ (b - c) / ((b - c + 1).factorial : ℂ)) *
        seqHarmonicStarSum (k + 1) (List.replicate c fun r ↦ 1 / (r : ℂ)))
  -- Step 1: Establish pointwise convergence of `singleTwoLeftPiece a b n k` for fixed `k`.
  have hpt : ∀ k : ℕ,
      Filter.Tendsto (fun n ↦ singleTwoLeftPiece a b n k) Filter.atTop (nhds (gLim k)) := by
    intro k
    have hm_pt := tendsto_zetaRoot_zpow_div_qInt_pow (k + 1) (Nat.succ_pos _) (k + 1 : ℕ) 2
    have hL_pt := seqHarmonicSum_tendsto_of_fixed k a _ _ fun r hr1 _ ↦ by
      simpa only [zpow_zero, pow_one] using tendsto_zetaRoot_zpow_div_qInt_pow r hr1 0 1
    have hR_pt := tendsto_finsetSum (Finset.range (b + 1)) fun c _ ↦
      ((tendsto_const_nhds (x := (-1 : ℂ) ^ c)).mul
        (tendsto_cyclotomicQHarmonic_replicate_one (b - c))).mul
        (seqHarmonicStarSum_tendsto_of_fixed (k + 1) c _ _ fun r hr1 _ ↦ by
          simpa only [zpow_zero, pow_one] using tendsto_zetaRoot_zpow_div_qInt_pow r hr1 0 1)
    refine ((hm_pt.mul hL_pt).mul hR_pt).congr' ?_
    filter_upwards [eventually_ge_atTop (2 * (k + 1) + 2)] with n hn
    dsimp only [singleTwoLeftPiece]
    rw [ite_eq_left (by omega), rightSplit_eq_sum_shift n (k + 1) b (by omega)]
  -- Step 2: Establish a uniform logarithmic-harmonic majorant for `n ≥ 2`.
  have hdom : ∀ᶠ n in Filter.atTop, ∀ k, ‖singleTwoLeftPiece a b n k‖ ≤
      ((Real.pi / 2) ^ (2 + a) * replicateOneHarmBound b) *
        ((1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (a + b) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn k
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let fInv : ℕ → ℂ := fun r ↦ 1 / QAnalogue.qInt ζ r
    refine singleTwo_ite_norm_le k (n / 2) a b _ _ _ (replicateOneHarmBound b)
      (replicateOneHarmBound_nonneg b) fun hkn ↦ ?_
    have hf : ∀ r, 1 ≤ r → r ≤ k + 1 → ‖fInv r‖ ≤ Real.pi / (2 * (r : ℝ)) := fun r hr1 hrk ↦ by
      dsimp only [fInv]; rw [norm_div, norm_one, one_div]
      exact inv_norm_qInt_exp_le_of_le_half hn hr1 (by omega)
    refine ⟨norm_zetaRoot_zpow_div_qInt_sq_le hn (Nat.succ_pos k) hkn,
      norm_seqHarmonicSum_replicate_log_le k a fInv (fun r hr1 hrk ↦ hf r hr1 (by omega)), ?_⟩
    rw [rightSplit_eq_sum_shift n (k + 1) b (by omega)]
    exact norm_replicateOne_shift_sum_le hn (-1 : ℂ) (by norm_num) fInv hf
  -- Step 3: Conclude convergence of the series by Tannery's dominated convergence theorem.
  exact ⟨∑' k, gLim k, tendsto_tsum_of_dominated_convergence
    ((summable_one_add_log_pow_div_sq (a + b)).mul_left _) hpt hdom⟩

private lemma exists_tendsto_singleTwoRightPiece (a b : ℕ) :
    ∃ L : ℂ, Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℕ, singleTwoRightPiece a b n k)
      Filter.atTop (nhds L) := by
  let gLim : ℕ → ℂ := fun k ↦
    (1 / ((k + 1 : ℕ) : ℂ) ^ 2) *
      ((-1 : ℂ) ^ b * seqHarmonicSum k (List.replicate b fun r ↦ 1 / (r : ℂ))) *
      (∑ c ∈ Finset.range (a + 1),
        ((-(2 * Real.pi * Complex.I)) ^ (a - c) / ((a - c + 1).factorial : ℂ)) *
          seqHarmonicStarSum (k + 1) (List.replicate c fun r ↦ 1 / (r : ℂ)))
  -- Step 1: Reflect and reindex `m = n - (k + 1)` into convergent all-ones factors.
  have hrewrite : ∀ n k : ℕ, 2 ≤ n → k + 1 ≤ n - 1 - n / 2 →
      let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
      let g : ℕ → ℂ := fun r ↦ ζ ^ (r : ℤ) / QAnalogue.qInt ζ r
      singleTwoRightPiece a b n k =
        (ζ ^ ((k + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ (k + 1) ^ 2) *
          ((-1 : ℂ) ^ b * seqHarmonicSum k (List.replicate b g)) *
          (∑ c ∈ Finset.range (a + 1),
            cyclotomicQHarmonic n (List.replicate (a - c) 1) ζ *
              seqHarmonicStarSum (k + 1) (List.replicate c g)) := by
    intro n k hn hkn ζ g
    let m := n - (k + 1)
    have hm_fac : ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ 2 =
        ζ ^ ((k + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ (k + 1) ^ 2 := by
      have href := qInt_sub_refl_term (c := 2) hn (by omega : k + 1 ≤ n)
      norm_num at href; exact href
    have hR_eq : seqHarmonicSum (n - 1 - m)
        (List.replicate b fun r ↦ 1 / QAnalogue.qInt ζ (r + m)) =
        (-1 : ℂ) ^ b * seqHarmonicSum k (List.replicate b g) := by
      rw [show n - 1 - m = k by omega, ← seqHarmonicSum_replicate_neg]
      symm; rw [← List.reverse_replicate (n := b)]
      refine seqHarmonicSum_eq_reverse_shift k _ _ (by simp) fun _ r _ hrk ↦ ?_
      simp only [Fin.getElem_fin, List.getElem_replicate]
      have href := qInt_sub_refl_term (c := 1) hn (by omega : r ≤ n)
      simp only [pow_one, Nat.cast_one, sub_self, mul_zero, zpow_zero] at href
      rw [show k + 1 - r + m = n - r by omega, href]; ring
    dsimp only [singleTwoRightPiece]
    rw [ite_eq_left hkn, hm_fac, leftSplit_eq_sum_shift hn (by omega : 1 ≤ m)
      (by omega : m ≤ n - 1) a, show n - m = k + 1 by omega, hR_eq]; ring
  -- Step 2: Establish pointwise convergence of `singleTwoRightPiece a b n k` for fixed `k`.
  have hpt : ∀ k : ℕ,
      Filter.Tendsto (fun n ↦ singleTwoRightPiece a b n k) Filter.atTop (nhds (gLim k)) := by
    intro k
    have hm_pt := tendsto_zetaRoot_zpow_div_qInt_pow (k + 1) (Nat.succ_pos _) (k + 1 : ℕ) 2
    have hR_pt := (tendsto_const_nhds (x := (-1 : ℂ) ^ b)).mul
      (seqHarmonicSum_tendsto_of_fixed k b _ _ fun r hr1 _ ↦ by
        simpa only [pow_one] using tendsto_zetaRoot_zpow_div_qInt_pow r hr1 r 1)
    have hL_pt := tendsto_finsetSum (Finset.range (a + 1)) fun c _ ↦
      (tendsto_cyclotomicQHarmonic_replicate_one (a - c)).mul
        (seqHarmonicStarSum_tendsto_of_fixed (k + 1) c _ _ fun r hr1 _ ↦ by
          simpa only [pow_one] using tendsto_zetaRoot_zpow_div_qInt_pow r hr1 r 1)
    refine ((hm_pt.mul hR_pt).mul hL_pt).congr' ?_
    filter_upwards [eventually_ge_atTop (2 * (k + 1) + 4)] with n hn
    exact (hrewrite n k (by omega) (by omega)).symm
  -- Step 3: Establish a uniform majorant for `n ≥ 2` and apply Tannery's theorem.
  have hdom : ∀ᶠ n in Filter.atTop, ∀ k, ‖singleTwoRightPiece a b n k‖ ≤
      ((Real.pi / 2) ^ (2 + b) * replicateOneHarmBound a) *
        ((1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (b + a) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn k
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    let g : ℕ → ℂ := fun r ↦ ζ ^ (r : ℤ) / QAnalogue.qInt ζ r
    have hite : singleTwoRightPiece a b n k = if k + 1 ≤ n - 1 - n / 2 then
        (ζ ^ ((k + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ (k + 1) ^ 2) *
          ((-1 : ℂ) ^ b * seqHarmonicSum k (List.replicate b g)) *
          (∑ c ∈ Finset.range (a + 1),
            cyclotomicQHarmonic n (List.replicate (a - c) 1) ζ *
              seqHarmonicStarSum (k + 1) (List.replicate c g)) else 0 := by
      split_ifs with hkn
      · exact hrewrite n k hn hkn
      · exact ite_eq_right hkn
    rw [hite]
    refine singleTwo_ite_norm_le k (n - 1 - n / 2) b a _ _ _ (replicateOneHarmBound a)
      (replicateOneHarmBound_nonneg a) fun hkn ↦ ?_
    have hg : ∀ r, 1 ≤ r → r ≤ k + 1 → ‖g r‖ ≤ Real.pi / (2 * (r : ℝ)) := fun r hr1 hrk ↦ by
      dsimp only [g]; rw [norm_div, norm_zpow, norm_zetaRoot, one_zpow, one_div]
      exact inv_norm_qInt_exp_le_of_le_half hn hr1 (by omega)
    have hR_le : ‖(-1 : ℂ) ^ b * seqHarmonicSum k (List.replicate b g)‖ ≤
        (Real.pi / 2) ^ b * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ b := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_seqHarmonicSum_replicate_log_le k b g (fun r hr1 hrk ↦ hg r hr1 (by omega))
    have hL_le := norm_replicateOne_shift_sum_le (d := a) hn (1 : ℂ) (by norm_num) g hg
    simp only [one_pow, one_mul] at hL_le
    exact ⟨norm_zetaRoot_zpow_div_qInt_sq_le hn (Nat.succ_pos k) (by omega), hR_le, hL_le⟩
  exact ⟨∑' k, gLim k, tendsto_tsum_of_dominated_convergence
    ((summable_one_add_log_pow_div_sq (b + a)).mul_left _) hpt hdom⟩

/-- Existence of the cyclotomic limit at $e^{2\pi i / n}$ for every single-$2$-rest-$1$ tuple
$(\{1\}^a, 2, \{1\}^b)$ ($a, b \in \mathbb{N}$). -/
theorem exists_tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one (a b : ℕ) :
    ∃ L : ℂ, Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1)
          (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds L) := by
  obtain ⟨L₁, hL₁⟩ := exists_tendsto_singleTwoLeftPiece a b
  obtain ⟨L₂, hL₂⟩ := exists_tendsto_singleTwoRightPiece a b
  refine ⟨L₁ + L₂, (hL₁.add hL₂).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (cyclotomicQHarmonic_singleTwo_split_tsum a b n hn).symm

/-- Convergence of $z_n(\{1\}^a, 2, \{1\}^b; e^{2\pi i / n})$ to
`MultipleZeta.cyclotomicQHarmonicLimit` as $n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one (a b : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1)
          (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop
      (nhds (cyclotomicQHarmonicLimit
        (List.replicate a 1 ++ [2] ++ List.replicate b 1))) := by
  obtain ⟨L, hL⟩ := exists_tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one a b
  rwa [cyclotomicQHarmonicLimit_eq_of_tendsto hL]

end SingleTwoRestOne

section Evaluations

/-- Concrete $(a, b) = (0, 0)$ evaluation: $z_n([2]; e^{2\pi i / n}) \to \pi^2 / 3 = \xi([2])$
as $n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_zero_two_zero :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n [2] (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds ((Real.pi : ℂ) ^ 2 / 3)) := by
  have h := tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one 0 0
  simpa only [List.replicate_zero, List.nil_append, List.append_nil,
    cyclotomicQHarmonicLimit_two_witness] using h

private theorem exists_tendsto_cyclotomicQHarmonic_one_two_witness :
    ∃ L : ℂ, Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n [1, 2] (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds L) := by
  simpa only [List.replicate_one, List.replicate_zero, List.append_nil,
    List.singleton_append] using
    exists_tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one 1 0

end Evaluations

end PaperLib.MultipleZeta
