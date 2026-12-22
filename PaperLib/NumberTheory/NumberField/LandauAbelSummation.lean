module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Orthogonality

/-!
# Ray-Class Character Orthogonality and Abel Summation Bounds

This module develops the ray-class Dirichlet-coefficient bridges and Abel partial-summation tools
used in Landau's Riesz-mean contour-shift proof under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Ray-class ideal-counting and character-orthogonality bridges** for the Dirichlet coefficients
   `normCoeff K (rayClassCoeff 𝔪 c)` via upstream `TauCeti` ideal summatory regrouping and Hecke
   character orthogonality.
2. **Ideal-count upper bounds and Abel partial summation** for nonnegative sequences with linear
   partial-sum growth $\sum_{1 \le n \le M} a_n \le C M$:
   - `PaperLib.NumberField.abel_sum_Icc_rpow_neg_lt_one` ($\gamma \in [0, 1)$),
   - `PaperLib.NumberField.abel_sum_Icc_inv_le` ($\gamma = 1$), and
   - `PaperLib.NumberField.abel_tsum_tail_rpow_neg_le` ($\gamma > 1$).

## Main results

* `PaperLib.NumberField.rayClassIdealCountingFunction_eq_sum_Icc_normCoeff`: expresses
  `rayClassIdealCountingFunction 𝔪 c x` as a finite sum of `normCoeff K (rayClassCoeff 𝔪 c)`.
* `PaperLib.NumberField.rayClassCharacter_normCoeff_orthog`: expresses
  `normCoeff K (rayClassCoeff 𝔪 c) n` as the ray-class character average when
  `𝔪.support = ∅`.
* `PaperLib.NumberField.exists_sum_dedekindZetaCoeff_Icc_le`: linear partial-sum bound for
  `dedekindZetaCoeff`.
* `PaperLib.NumberField.abel_sum_Ioc_le`, `PaperLib.NumberField.abel_sum_Icc_rpow_neg_lt_one`,
  `PaperLib.NumberField.abel_sum_Icc_inv_le`, and
  `PaperLib.NumberField.abel_tsum_tail_rpow_neg_le`: Abel partial-summation bounds.

## References

* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Complex MeasureTheory Real Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField

namespace PaperLib.NumberField

/-! ### Ideal-count bridge, character orthogonality, and Abel summation -/

section IdealCountAndAbel

/-- Express `rayClassIdealCountingFunction 𝔪 c x` (for $x \ge 0$) as the partial sum of the
norm-grouped ray-class ideal indicator `normCoeff K (rayClassCoeff 𝔪 c)`. -/
theorem rayClassIdealCountingFunction_eq_sum_Icc_normCoeff
    {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (c : RayClassGroup 𝔪)
    {x : ℝ} (_hx : 0 ≤ x) :
    (rayClassIdealCountingFunction 𝔪 c x : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (normCoeff K (rayClassCoeff 𝔪 c)) n :=
  (idealSummatory_rayClassCoeff 𝔪 c x).symm.trans (idealSummatory_eq_sum_Icc_normCoeff K _ x)

/-- When `𝔪.support = ∅`, the ray-class Dirichlet coefficient `normCoeff K (rayClassCoeff 𝔪 c) n`
equals the average over `χ : RayClassCharacter 𝔪` of
`(χ c)⁻¹ * (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n`. -/
theorem rayClassCharacter_normCoeff_orthog
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (_hsupp : 𝔪.support = ∅)
    (c : RayClassGroup 𝔪) (n : ℕ) :
    let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
    let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
    ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
        ∑ χ : RayClassCharacter 𝔪,
          ((χ c : ℂ)⁻¹ * (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n) =
      (normCoeff K (rayClassCoeff 𝔪 c)) n := by
  dsimp only
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
  have h := congrArg (fun f ↦ (normCoeff K f) n) (sum_inv_smul_toUnitaryIdealWeight c)
  simp only [normCoeff_eq_sum_absNormFiber, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Units.val_inv_eq_inv_val] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum, ← normCoeff_eq_sum_absNormFiber] at h
  rw [Nat.card_eq_fintype_card] at h
  have hsum : (∑ χ : RayClassCharacter 𝔪,
        ((χ c : ℂ)⁻¹ * (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n)) =
      (Fintype.card (RayClassGroup 𝔪) : ℂ) * (normCoeff K (rayClassCoeff 𝔪 c)) n :=
    (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans h
  have hcard_ne : (Fintype.card (RayClassGroup 𝔪) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hsum, inv_mul_cancel_left₀ hcard_ne]

/-- Linear upper bound on partial sums of `dedekindZetaCoeff K n`. -/
theorem exists_sum_dedekindZetaCoeff_Icc_le (K : Type*) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, (dedekindZetaCoeff K n : ℝ) ≤ C_K * (M : ℝ) := by
  obtain ⟨b⟩ := TauCeti.idealCount_linearBounds K
  refine ⟨b.upper, b.upper_pos, fun M ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsum : ∑ n ∈ Finset.Icc 1 M, (dedekindZetaCoeff K n : ℝ) =
        ∑ n ∈ Finset.Icc 1 M, ‖normCoeff K (1 : IdealArithmeticFunction K) n‖ := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [normCoeff_one_apply, ite_eq_right hn0, Complex.norm_natCast]
    rw [hsum, sum_norm_normCoeff_one]
    exact b.card_le (M : ℝ) (Nat.one_le_cast.mpr hM)

/-- General Abel partial-summation upper bound on `Finset.Ioc A B` against a nonincreasing,
nonnegative weight `f`. -/
theorem abel_sum_Ioc_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {f : ℝ → ℝ} (hf_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ f t) (hf_anti : AntitoneOn f (Set.Ici 1))
    {A B : ℕ} (hAB : A < B) :
    ∑ n ∈ Finset.Ioc A B, a n * f n ≤
      C * (((A + 1 : ℕ) : ℝ) * f (A + 1 : ℕ) + ∑ n ∈ Finset.Ioc (A + 1) B, f n) := by
  let S (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, a j
  have hS_step (k : ℕ) (hk : 1 ≤ k) : a k = S k - S (k - 1) := by
    dsimp only [S]
    have hIcc : Finset.Icc 1 k = Finset.Icc 1 ((k - 1) + 1) := by congr 1; omega
    rw [hIcc, Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
    have h1 : (k - 1) + 1 = k := by omega
    rw [h1]
    ring
  have hS_nn (k : ℕ) : 0 ≤ S k := Finset.sum_nonneg fun j _ ↦ ha_nn j
  have htele : ∑ n ∈ Finset.Ioc A B, a n * f n =
      S B * f B - S A * f ((A + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f ((n + 1 : ℕ) : ℝ)) := by
    have hsplit : ∀ k : ℕ, A + 1 ≤ k →
        ∑ n ∈ Finset.Ioc A k, a n * f n =
          S k * f k - S A * f ((A + 1 : ℕ) : ℝ) +
            ∑ n ∈ Finset.Ico (A + 1) k, S n * (f n - f ((n + 1 : ℕ) : ℝ)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
          rw [show Finset.Ioc A (A + 1) = {A + 1} by ext m; simp, Finset.sum_singleton,
            Finset.Ico_self, Finset.sum_empty, add_zero, hS_step (A + 1) (by omega),
            Nat.add_sub_cancel]
          ring
      | succ k hk ih =>
          have hIoc1 : Finset.Ioc A (k + 1) = Finset.Icc (A + 1) (k + 1) := by
            ext m; simp
          have hIoc0 : Finset.Ioc A k = Finset.Icc (A + 1) k := by
            ext m; simp
          rw [hIoc1, Finset.sum_Icc_succ_top (by omega : A + 1 ≤ k + 1), ← hIoc0, ih,
            Finset.sum_Ico_succ_top hk, hS_step (k + 1) (by omega), Nat.add_sub_cancel]
          push_cast; ring
    exact hsplit B hAB
  have hbound1 : ∑ n ∈ Finset.Ioc A B, a n * f n ≤
      C * (B : ℝ) * f B +
        ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) := by
    rw [htele]
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hA1 : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hSA_nn : 0 ≤ S A * f ((A + 1 : ℕ) : ℝ) := mul_nonneg (hS_nn A) (hf_nn _ hA1)
    have hterm_B : S B * f B ≤ C * (B : ℝ) * f B :=
      mul_le_mul_of_nonneg_right (hS_bd B) (hf_nn _ hB1)
    have hsum_le : ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hdiff_nn : 0 ≤ f n - f ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (hf_anti (Nat.one_le_cast.mpr hn1) (Nat.one_le_cast.mpr (by omega))
          (by exact_mod_cast Nat.le_succ n))
      exact mul_le_mul_of_nonneg_right (hS_bd n) hdiff_nn
    linarith only [hSA_nn, hterm_B, hsum_le]
  have hrhs_eq : C * (B : ℝ) * f B +
      ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) =
      C * (((A + 1 : ℕ) : ℝ) * f (A + 1 : ℕ) + ∑ n ∈ Finset.Ioc (A + 1) B, f n) := by
    have hsum_id : ∀ k : ℕ, A + 1 ≤ k →
        (k : ℝ) * f k + ∑ n ∈ Finset.Ico (A + 1) k, (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) =
          ((A + 1 : ℕ) : ℝ) * f (A + 1 : ℕ) + ∑ n ∈ Finset.Ioc (A + 1) k, f n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          have hIoc1 : Finset.Ioc (A + 1) (k + 1) = Finset.Icc (A + 2) (k + 1) := by
            ext m; simp; omega
          have hIoc0 : Finset.Ioc (A + 1) k = Finset.Icc (A + 2) k := by
            ext m; simp; omega
          rw [Finset.sum_Ico_succ_top hk, hIoc1,
            Finset.sum_Icc_succ_top (by omega : A + 2 ≤ k + 1), ← hIoc0]
          push_cast at ih ⊢
          linear_combination ih
    have hmul : C * (B : ℝ) * f B +
        ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) =
        C * ((B : ℝ) * f B +
          ∑ n ∈ Finset.Ico (A + 1) B, (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ))) := by
      rw [mul_add, Finset.mul_sum, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hsum_id B hAB]
  exact hbound1.trans_eq hrhs_eq

private lemma nonneg_of_sum_Icc_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ)) :
    0 ≤ C := by
  have h1 := hS_bd 1
  have h2 : 0 ≤ ∑ n ∈ Finset.Icc 1 1, a n := Finset.sum_nonneg fun n _ ↦ ha_nn n
  simp only [Nat.cast_one, mul_one] at h1
  exact h2.trans h1

/-- Abel summation bound for $\sum_{1 \le n \le N} a_n n^{-\gamma}$ with $0 \le \gamma < 1$. -/
theorem abel_sum_Icc_rpow_neg_lt_one {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ) ^ (-γ) ≤
      C * (1 + 1 / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by
  have hC : 0 ≤ C := nonneg_of_sum_Icc_le ha_nn hS_bd
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  have hf_anti : AntitoneOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Ici 1) := fun s hs t ht hst ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hs) hst (by linarith)
  have hab := abel_sum_Ioc_le ha_nn hS_bd (fun t ht ↦ Real.rpow_nonneg (by linarith) _) hf_anti
    (by omega : 0 < N)
  rw [hIoc, Nat.zero_add] at hab
  simp only [Nat.cast_one, Real.one_rpow, one_mul] at hab
  have hint_le : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-γ) ≤ (N : ℝ) ^ (1 - γ) / (1 - γ) := by
    have hanti_Icc : AntitoneOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) :=
      hf_anti.mono fun t ht ↦ by simpa using ht.1
    refine (hanti_Icc.sum_Ioc_le_integral hN).trans ?_
    rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rw [Nat.cast_one, Set.uIcc_of_le (Nat.one_le_cast.mpr hN)] at h0; linarith [h0.1]⟩)]
    have hsub : -γ + 1 = 1 - γ := by ring
    rw [hsub, Nat.cast_one, Real.one_rpow]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 - γ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by linarith)
  refine hab.trans ?_
  calc C * (1 + ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-γ))
      ≤ C * ((N : ℝ) ^ (1 - γ) + (N : ℝ) ^ (1 - γ) / (1 - γ)) := by gcongr
    _ = C * (1 + 1 / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by ring

/-- Abel summation bound for $\sum_{1 \le n \le N} a_n / n$. -/
theorem abel_sum_Icc_inv_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ)⁻¹ ≤ C * (1 + Real.log N) := by
  have hC : 0 ≤ C := nonneg_of_sum_Icc_le ha_nn hS_bd
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  have hf_anti : AntitoneOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ici 1) := fun s hs t ht hst ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hs) hst (by norm_num)
  have hab := abel_sum_Ioc_le ha_nn hS_bd (fun t ht ↦ Real.rpow_nonneg (by linarith) _) hf_anti
    (by omega : 0 < N)
  rw [hIoc, Nat.zero_add] at hab
  simp only [Nat.cast_one, Real.one_rpow, one_mul] at hab
  have heq : ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [Real.rpow_neg_one]
  rw [heq]
  have hint_le : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-1 : ℝ) ≤ Real.log N := by
    have hanti_Icc : AntitoneOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) :=
      hf_anti.mono fun t ht ↦ by simpa using ht.1
    refine (hanti_Icc.sum_Ioc_le_integral hN).trans ?_
    have hint_inv : ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-1 : ℝ) = Real.log ((N : ℝ) / 1) := by
      simpa [Real.rpow_neg_one] using integral_inv_of_pos zero_lt_one (Nat.cast_pos.mpr hN)
    rw [Nat.cast_one, hint_inv, div_one]
  exact hab.trans (mul_le_mul_of_nonneg_left (by linarith only [hint_le]) hC)

/-- Abel summation tail bound and summability for $\sum_{n > N} a_n n^{-\gamma}$ with $\gamma > 1$.
-/
theorem abel_tsum_tail_rpow_neg_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {γ : ℝ} (hγ : 1 < γ) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ ↦ if N < n then a n * (n : ℝ) ^ (-γ) else 0) ∧
      ∑' n : ℕ, (if N < n then a n * (n : ℝ) ^ (-γ) else 0) ≤
        C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := by
  have hC : 0 ≤ C := nonneg_of_sum_Icc_le ha_nn hS_bd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf_anti : AntitoneOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Ici 1) := fun s hs t ht hst ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hs) hst (by linarith)
  have hpartial : ∀ M : ℕ, N < M →
      ∑ n ∈ Finset.Ioc N M, a n * (n : ℝ) ^ (-γ) ≤
        C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := fun M hNM ↦ by
    have hab := abel_sum_Ioc_le ha_nn hS_bd (fun t ht ↦ Real.rpow_nonneg (by linarith) _) hf_anti
      hNM
    have hint_le : ∑ n ∈ Finset.Ioc (N + 1) M, (n : ℝ) ^ (-γ) ≤
        (N : ℝ) ^ (1 - γ) / (γ - 1) := by
      have hanti_Icc :
          AntitoneOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Icc ((N + 1 : ℕ) : ℝ) (M : ℝ)) :=
        hf_anti.mono fun t ht ↦ le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) ht.1
      refine (hanti_Icc.sum_Ioc_le_integral hNM).trans ?_
      rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
        rw [Set.uIcc_of_le (Nat.cast_le.mpr (by omega : N + 1 ≤ M))] at h0
        linarith [h0.1, show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) by positivity]⟩)]
      rw [show (-γ + 1 : ℝ) = -(γ - 1) by ring, show (1 - γ : ℝ) = -(γ - 1) by ring]
      have hM_nn : 0 ≤ (M : ℝ) ^ (-(γ - 1)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hdiv_le : ((M : ℝ) ^ (-(γ - 1)) - ((N + 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (-(γ - 1)) ≤
          ((N + 1 : ℕ) : ℝ) ^ (-(γ - 1)) / (γ - 1) := by
        rw [div_neg, ← neg_div, neg_sub]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        linarith only [hM_nn]
      have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-(γ - 1)) ≤ (N : ℝ) ^ (-(γ - 1)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) (by linarith)
      exact hdiv_le.trans (div_le_div_of_nonneg_right hN1_le (by linarith))
    have hN1_term : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) ≤ 2 * (N : ℝ) ^ (1 - γ) := by
      have hpow_eq : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) =
          ((N + 1 : ℕ) : ℝ) ^ (1 - γ) := by
        nth_rw 1 [← Real.rpow_one ((N + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
      rw [hpow_eq]
      have hle : ((N + 1 : ℕ) : ℝ) ^ (1 - γ) ≤ (N : ℝ) ^ (1 - γ) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) (by linarith)
      linarith only [hle, Real.rpow_nonneg hN_pos.le (1 - γ)]
    calc ∑ n ∈ Finset.Ioc N M, a n * (n : ℝ) ^ (-γ)
        ≤ C * (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) +
            ∑ n ∈ Finset.Ioc (N + 1) M, (n : ℝ) ^ (-γ)) := hab
      _ ≤ C * (2 * (N : ℝ) ^ (1 - γ) + (N : ℝ) ^ (1 - γ) / (γ - 1)) := by gcongr
      _ = C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := by ring
  let g (n : ℕ) : ℝ := if N < n then a n * (n : ℝ) ^ (-γ) else 0
  have hg_nn (n : ℕ) : 0 ≤ g n := by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (ha_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  have hfin_le : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := by
    intro s
    let M := max (N + 1) (s.sup id)
    have hNM : N < M := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
    have hs_sub : s.filter (fun n ↦ N < n) ⊆ Finset.Ioc N M := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      exact Finset.mem_Ioc.mpr ⟨hn.2, le_trans (Finset.le_sup (f := id) hn.1) (le_max_right _ _)⟩
    calc ∑ n ∈ s, g n = ∑ n ∈ s.filter (fun n ↦ N < n), a n * (n : ℝ) ^ (-γ) := by
          dsimp only [g]
          rw [← Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Ioc N M, a n * (n : ℝ) ^ (-γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ ↦
            mul_nonneg (ha_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := hpartial M hNM
  have hsum : Summable g := summable_of_sum_le hg_nn hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

end IdealCountAndAbel

end PaperLib.NumberField
