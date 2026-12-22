module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Sym.Card

/-!
# Metric Entropy of Convex Hulls in Inner Product Spaces

Van der Vaart--Wellner / van de Geer covering-number bounds for convex hulls of precompact sets
in real inner product spaces (not necessarily complete or finite-dimensional), together with
sharpness counterexamples for large scales $\gamma > A$ and in $\ell^1(\mathbb{N})$.

## Main declarations

- `Metric.exists_uniform_avg_norm_sub_le`: finite-space Maurey inner-product approximation lemma.
- `Metric.externalCoveringNumber_convexHull_ne_top`,
  `Metric.log_externalCoveringNumber_convexHull_le`,
  `Metric.externalCoveringNumber_convexHull_le_one`: finiteness, $O((A / \gamma)^{2/3})$ metric
  entropy bound, and unit-ball bound for `convexHull ℝ F` under `externalCoveringNumber`.
- `Metric.coveringNumber_convexHull_ne_top`, `Metric.log_coveringNumber_convexHull_le`,
  `Metric.coveringNumber_convexHull_le_one`: internal `coveringNumber` analogues.
- `Metric.exists_convexHull_coveringNumber_gt_of_large_gamma`: sharpness for $\gamma > A$.
- `Metric.lpOneHarmonicSet`, `Metric.lpOneHarmonicSet_def`, `Metric.mem_lpOneHarmonicSet_iff`,
  `Metric.coveringNumber_lpOneHarmonicSet_le`,
  `Metric.externalCoveringNumber_lpOneHarmonicSet_le`,
  `Metric.coveringNumber_convexHull_lpOneHarmonicSet_ne_top`,
  `Metric.externalCoveringNumber_convexHull_lpOneHarmonicSet_ne_top`,
  `Metric.not_log_coveringNumber_convexHull_le_lp_one`: $\ell^1(\mathbb{N})$ counterexample with
  $O(1/\gamma)$ covering number of $F$ whose convex hull has $\Omega(1/\gamma)$ metric entropy.

## References

* Yifei Xiong, Nianqiao Phyllis Ju, Vinayak Rao, *Statistical Properties of Nonparametric MLE
  under Laplace Noise*, arXiv:2608.25997 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Metric

/-! ### 1. Finite-Space Maurey Inner-Product Lemma -/

section Maurey

private def insertNthEquiv {n : ℕ} (j : Fin (n + 1)) (ι : Type*) :
    ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
  ⟨fun p ↦ j.insertNth p.1 p.2, fun f ↦ (f j, fun k ↦ f (j.succAbove k)),
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp⟩

private lemma sum_pi_prod_eq_one {ι : Type*} [Fintype ι] (n : ℕ) {w : ι → ℝ}
    (hw1 : ∑ i : ι, w i = 1) : ∑ f : Fin n → ι, ∏ k : Fin n, w (f k) = 1 := by
  classical rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ι) ↦ w i)]; simp [hw1]

private lemma sum_pi_prod_insertNth {ι : Type*} [Fintype ι] {n : ℕ} (j : Fin (n + 1))
    (w : ι → ℝ) (φ : ι → (Fin n → ι) → ℝ) :
    ∑ f : Fin (n + 1) → ι, (∏ k, w (f k)) * φ (f j) (fun k ↦ f (j.succAbove k)) =
      ∑ g : Fin n → ι, (∏ k, w (g k)) * ∑ a : ι, w a * φ a g := by
  rw [← Equiv.sum_comp (insertNthEquiv j ι), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Finite-space Maurey inner-product approximation**: every convex combination $\mu = \sum_i
w_i v_i$ of vectors in a real inner product space with $\|v_i\| \le R$ admits an $m$-point uniform
empirical average $(m^{-1}) \sum_{j=1}^m v(f(j))$ within $R / \sqrt{m}$ of $\mu$. -/
theorem exists_uniform_avg_norm_sub_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (v : ι → E) {R : ℝ} (hR : ∀ i, ‖v i‖ ≤ R)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {m : ℕ} (hm : 0 < m) :
    ∃ f : Fin m → ι,
      ‖(m : ℝ)⁻¹ • (∑ j : Fin m, v (f j)) - ∑ i : ι, w i • v i‖ ≤ R / Real.sqrt m := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨n, rfl⟩
  let μ : E := ∑ i : ι, w i • v i; let u : ι → E := fun i ↦ v i - μ
  have hmean : ∑ i : ι, w i • u i = 0 := by
    simp_rw [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, μ, sub_self]
  have hvar : ∑ i : ι, w i * ‖u i‖ ^ 2 ≤ R ^ 2 := by
    have hexp (i : ι) : w i * ‖u i‖ ^ 2 = w i * ‖v i‖ ^ 2 - 2 * ⟪w i • v i, μ⟫ + w i * ‖μ‖ ^ 2 := by
      rw [norm_sub_sq_real (v i) μ, real_inner_smul_left]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw1, one_mul, ← sum_inner, show ∑ i, w i • v i = μ from rfl,
      real_inner_self_eq_norm_sq]
    nlinarith [(Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hR i) 2) (hw0 i)).trans_eq
      (by rw [← Finset.sum_mul, hw1, one_mul] : ∑ i : ι, w i * R ^ 2 = R ^ 2), sq_nonneg ‖μ‖]
  have hsum_sq : ∑ f : Fin (n + 1) → ι, (∏ k, w (f k)) * ‖∑ j, u (f j)‖ ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * R ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ R ^ 2) fun j₁ _ ↦ ?_).trans_eq (by simp)
    rw [Finset.sum_eq_single_of_mem j₁ (Finset.mem_univ _) fun j₂ _ hne ↦ by
      obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [sum_pi_prod_insertNth j₁ w (fun a g ↦ ⟪u a, u (g k₂)⟫)]
      exact Finset.sum_eq_zero fun g _ ↦ by
        simp_rw [← real_inner_smul_left, ← sum_inner, hmean, inner_zero_left, mul_zero]]
    simp_rw [real_inner_self_eq_norm_sq]
    rwa [sum_pi_prod_insertNth j₁ w (fun a _ ↦ ‖u a‖ ^ 2), ← Finset.sum_mul,
      sum_pi_prod_eq_one n hw1, one_mul]
  obtain ⟨f, hf⟩ : ∃ f : Fin (n + 1) → ι, ‖∑ j, u (f j)‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * R ^ 2 := by
    by_contra! hgt
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin (n + 1) → ι, 0 < ∏ k, w (f₀ k) := by
      by_contra! hle
      linarith [Finset.sum_nonpos (s := Finset.univ) fun f _ ↦ hle f,
        sum_pi_prod_eq_one (n + 1) hw1]
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun f _ ↦ mul_le_mul_of_nonneg_left
      (hgt f).le (Finset.prod_nonneg fun k _ ↦ hw0 (f k)))
      ⟨f₀, Finset.mem_univ f₀, mul_lt_mul_of_pos_left (hgt f₀) hf₀⟩
    rw [← Finset.sum_mul, sum_pi_prod_eq_one (n + 1) hw1, one_mul] at hs; linarith
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR (f 0))
  refine ⟨f, ?_⟩
  rw [show ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ j, v (f j)) - μ = ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j, u (f j) by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (n + 1) μ, ← mul_smul, inv_mul_cancel₀ hn1.ne',
      one_smul], norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn1.le)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [mul_pow, div_pow, Real.sq_sqrt hn1.le, inv_pow]
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by field_simp [hn1.ne']))

end Maurey

/-! ### 2. Binomial Entropy and Dyadic Sum Estimates -/

section Helpers

private lemma log_add_choose_pow_le {a b t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : ((a + b : ℕ) : ℝ) / a ≤ (2 : ℝ) ^ t) :
    Real.log (((a + b).choose a : ℕ) : ℝ) ≤ (a : ℝ) * (t + 1) := by
  let p : ℝ := (a : ℝ) / (a + b : ℕ); let q : ℝ := (b : ℝ) / (a + b : ℕ)
  have hc : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ a + b)
  have hpq : p + q = 1 := by simp only [p, q]; push_cast; field_simp
  have hterm : p ^ a * q ^ b * ((a + b).choose a : ℝ) ≤ 1 := by
    simpa [Nat.add_sub_cancel_left] using (Finset.single_le_sum (f := fun k ↦
      p ^ k * q ^ (a + b - k) * ((a + b).choose k : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 (by omega : a < a + b + 1))).trans_eq
      ((add_pow p q (a + b)).symm.trans (by simp [hpq]))
  have hlog0 := (Real.log_le_log (by positivity) hterm).trans_eq Real.log_one
  rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog0
  have hp : -Real.log p ≤ t := by
    rw [← Real.log_inv, inv_div]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    exact ((Real.log_le_log (by positivity) ht).trans_eq (Real.log_pow _ _)).trans
      (mul_le_of_le_one_right (by positivity) h2)
  have hq : (b : ℝ) * (-Real.log q) ≤ a := by
    rw [← Real.log_inv, inv_div]
    exact (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq
      (by push_cast; field_simp; ring)) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity : (b : ℝ) ≠ 0))
  nlinarith [show (0 : ℝ) ≤ a by positivity]

private lemma sum_Icc_one_eq (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range (n + 1), f j - f 0 := by
  rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
    Finset.sum_insert (by simp), add_sub_cancel_left]

private lemma sum_Icc_split (K₀ K : ℕ) (h : K₀ ≤ K) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ k ∈ Finset.Icc 1 K₀, f k + ∑ k ∈ Finset.Icc (K₀ + 1) K, f k := by
  rw [show Finset.Icc 1 K = Finset.Icc 1 K₀ ∪ Finset.Icc (K₀ + 1) K by ext; simp; omega,
    Finset.sum_union (Finset.disjoint_left.2 fun k h1 h2 ↦ by simp at h1 h2; omega)]

private lemma sum_lin_dyadic_le (c₀ c₁ : ℝ) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (n : ℕ) :
    ∑ j ∈ Finset.range n, (c₀ * j + c₁) * (2 : ℝ) ^ (-(j : ℤ)) ≤ 2 * (c₀ + c₁) := by
  have hex (m : ℕ) : ∑ j ∈ Finset.range m, (c₀ * j + c₁) * (2 : ℝ) ^ (-(j : ℤ)) =
      2 * (c₀ + c₁) - (c₀ * (m + 1 : ℝ) + c₁) * (2 : ℝ) ^ (1 - (m : ℤ)) := by
    induction m with | zero => norm_num; ring | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 1 - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega,
        show 1 - (m : ℤ) = -(m : ℤ) + 1 by omega, zpow_add₀ two_ne_zero, zpow_one]; push_cast; ring
  linarith [hex n, show (0 : ℝ) ≤ (c₀ * (n + 1 : ℝ) + c₁) * (2 : ℝ) ^ (1 - (n : ℤ)) by positivity]

private lemma sum_half_dyadic_range_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) ^ (-(((j + 1) / 2 : ℕ) : ℤ)) ≤ 3 := by
  have hex (m : ℕ) : ∑ j ∈ Finset.range (2 * m + 1),
      (2 : ℝ) ^ (-(((j + 1) / 2 : ℕ) : ℤ)) = 3 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
    induction m with | zero => norm_num | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show 1 - (m : ℤ) = -((m + 1 : ℕ) : ℤ) + 2 by omega,
        show 1 - ((m + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) + 1 by omega,
        zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]; norm_num; ring
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ 2 * n + 1))
    fun _ _ _ ↦ by positivity).trans
    (by linarith [hex n, show (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (n : ℤ)) by positivity])

private lemma Icc_one_eq_image_range (K : ℕ) : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩

private lemma sum_fin_eq_sum_Icc (K : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin K, f (k.val + 1) = ∑ k ∈ Finset.Icc 1 K, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1)), Icc_one_eq_image_range,
    Finset.sum_image fun _ _ _ _ h ↦ by omega]

private lemma prod_fin_eq_prod_Icc (K : ℕ) (f : ℕ → ℕ) :
    ∏ k : Fin K, f (k.val + 1) = ∏ k ∈ Finset.Icc 1 K, f k := by
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ f (k + 1)), Icc_one_eq_image_range,
    Finset.prod_image fun _ _ _ _ h ↦ by omega]

private lemma sum_comp_le_sum_of_injOn (s t : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℝ)
    (himg : ∀ k ∈ s, g k ∈ t) (hinj : Set.InjOn g s) (hf : ∀ j ∈ t, 0 ≤ f j) :
    ∑ k ∈ s, f (g k) ≤ ∑ j ∈ t, f j :=
  (Finset.sum_image fun _ ha _ hb ↦ hinj ha hb).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 himg) fun j hj _ ↦ hf j hj)

private lemma sum_Icc_sub_le_range (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ k ∈ Finset.Icc 1 n, f (n - k) ≤ ∑ j ∈ Finset.range n, f j :=
  sum_comp_le_sum_of_injOn _ _ _ f
    (fun _ hk ↦ Finset.mem_range.2 (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ ha _ hb _ ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega) fun j _ ↦ hf j

private lemma sum_Icc_shift_le (K₀ K : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ k ∈ Finset.Icc (K₀ + 1) K, f (k - K₀) ≤ ∑ j ∈ Finset.Icc 1 (K - K₀), f j :=
  sum_comp_le_sum_of_injOn _ _ _ f
    (fun _ hk ↦ Finset.mem_Icc.2 (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ ha _ hb _ ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega) fun j _ ↦ hf j

end Helpers

/-! ### 3. Finite-Cover Extraction and Unit-Ball Convex-Hull Bound -/

section UnitBall

private lemma exists_finset_of_iInf_le {X : Type*} (P : Set X → Prop) {n : ℕ}
    (h : (⨅ (C : Set X) (_ : P C), C.encard) ≤ (n : ℕ∞)) :
    ∃ F : Finset X, P (F : Set X) ∧ F.card ≤ n := by
  obtain ⟨C, hP, hcard⟩ : ∃ C, P C ∧ C.encard < ((n + 1 : ℕ) : ℕ∞) := by
    simpa only [iInf_lt_iff, exists_prop] using h.trans_lt (Nat.cast_lt.2 n.lt_succ_self)
  have hle : C.encard ≤ n := Order.le_of_lt_add_one (by simpa using hcard)
  have hfin : C.Finite := Set.encard_lt_top_iff.1 (hle.trans_lt (ENat.natCast_lt_top n))
  exact ⟨hfin.toFinset, hfin.coe_toFinset.symm ▸ hP,
    ENat.natCast_le_natCast.1 (hfin.encard_eq_coe_toFinset_card ▸ hle)⟩

private lemma exists_finset_isCover_of_externalCoveringNumber_le {X : Type*} [PseudoMetricSpace X]
    {ε : ℝ≥0} {S : Set X} {n : ℕ} (h : externalCoveringNumber ε S ≤ (n : ℕ∞)) :
    ∃ C : Finset X, C.card ≤ n ∧ IsCover ε S (C : Set X) :=
  let ⟨C, hcov, hc⟩ := exists_finset_of_iInf_le (IsCover ε S) h; ⟨C, hc, hcov⟩

private lemma exists_finset_isCover_of_coveringNumber_le {X : Type*} [PseudoMetricSpace X]
    {ε : ℝ≥0} {S : Set X} {n : ℕ} (h : coveringNumber ε S ≤ (n : ℕ∞)) :
    ∃ C : Finset X, (C : Set X) ⊆ S ∧ C.card ≤ n ∧ IsCover ε S (C : Set X) :=
  let ⟨C, ⟨hCS, hcov⟩, hc⟩ := exists_finset_of_iInf_le (fun C ↦ C ⊆ S ∧ IsCover ε S C)
    (h.trans_eq' (congrArg iInf (funext fun C ↦ by
      by_cases h1 : C ⊆ S <;> by_cases h2 : IsCover ε S C <;> simp [h1, h2])))
  ⟨C, hCS, hc, hcov⟩

private lemma log_toNat_le_of_le_nat {a : ℕ∞} {n : ℕ} (ha0 : 0 < a) (han : a ≤ n) :
    Real.log (a.toNat : ℝ) ≤ Real.log n := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) han
  exact Real.log_le_log (Nat.cast_pos.2 (Nat.cast_lt.1 (ENat.natCast_toNat ha ▸ ha0)))
    (Nat.cast_le.2 (ENat.natCast_le_natCast.1 ((ENat.natCast_toNat ha).symm ▸ han)))

private def symAvg {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (m : ℕ) (s : Sym ι m) : E :=
  (m : ℝ)⁻¹ • ((s : Multiset ι).map v).sum

private lemma isCover_iff_forall_mem_dist {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} (hr : 0 ≤ r) {S N : Set X} :
    IsCover (Real.toNNReal r) S N ↔ ∀ x ∈ S, ∃ y ∈ N, dist x y ≤ r := by
  rw [isCover_iff_subset_iUnion_closedBall]
  simp [subset_def, mem_closedBall, Real.coe_toNNReal r hr]

private abbrev maureyH (K₀ : ℕ) : ℕ := (3 * K₀ + 4) / 2

private abbrev maureyK (K₀ : ℕ) : ℕ := maureyH K₀ + 5

private abbrev maureyExp (K₀ k : ℕ) : ℕ :=
  if k ≤ K₀ then (maureyH K₀ - K₀) + (K₀ - k) + (K₀ - k + 1) / 2 + 4
  else (maureyH K₀ - K₀) + 4 - (k - K₀) / 2

private lemma dyadic_maurey_error_le (K₀ : ℕ) :
    (2 : ℝ) ^ (-(maureyK K₀ : ℤ)) + ∑ k : Fin (maureyK K₀),
      (3 * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℤ))) / (2 : ℝ) ^ (maureyExp K₀ (k.val + 1)) ≤
      (31 / 32 : ℝ) * (2 : ℝ) ^ (-(maureyH K₀ : ℤ)) := by
  let H := maureyH K₀; let K := maureyK K₀; let e := maureyExp K₀
  have hterm (k j : ℕ) (hj : (k : ℤ) + (e k : ℤ) = (H : ℤ) + 4 + (j : ℤ)) :
      (3 * (2 : ℝ) ^ (-(k : ℤ))) / (2 : ℝ) ^ (e k) =
        (3 / 16 : ℝ) * (2 : ℝ) ^ (-(H : ℤ)) * (2 : ℝ) ^ (-(j : ℤ)) := by
    rw [mul_div_assoc, ← zpow_natCast (2 : ℝ) (e k), ← zpow_sub₀ two_ne_zero,
      show -(k : ℤ) - (e k : ℤ) = (-(H : ℤ) - 4) + (-(j : ℤ)) by omega,
      zpow_add₀ two_ne_zero, sub_eq_add_neg, zpow_add₀ two_ne_zero]; norm_num; ring
  have hsum1 : ∑ k ∈ Finset.Icc 1 K₀, (3 * (2 : ℝ) ^ (-(k : ℤ))) / (2 : ℝ) ^ (e k) ≤
      (9 / 16 : ℝ) * (2 : ℝ) ^ (-(H : ℤ)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k ((K₀ - k + 1) / 2) (by
      simp only [Finset.mem_Icc, H, e, maureyH, maureyExp] at hk ⊢; rw [ite_eq_left hk.2]; omega),
      ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ((sum_Icc_sub_le_range K₀ _ (fun _ ↦ by positivity)).trans
      (sum_half_dyadic_range_le K₀)) (by positivity)).trans_eq (by ring)
  have hsum2 : ∑ k ∈ Finset.Icc (K₀ + 1) K, (3 * (2 : ℝ) ^ (-(k : ℤ))) / (2 : ℝ) ^ (e k) ≤
      (6 / 16 : ℝ) * (2 : ℝ) ^ (-(H : ℤ)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k ((k - K₀ + 1) / 2) (by
      simp only [Finset.mem_Icc, H, K, e, maureyH, maureyK, maureyExp] at hk ⊢
      rw [ite_eq_right (by omega)]; omega), ← Finset.mul_sum]
    have hIcc : ∑ j ∈ Finset.Icc 1 (K - K₀), (2 : ℝ) ^ (-(((j + 1) / 2 : ℕ) : ℤ)) ≤ 2 := by
      rw [sum_Icc_one_eq]; linarith [sum_half_dyadic_range_le (K - K₀ + 1),
        show (2 : ℝ) ^ (-((((0 : ℕ) + 1) / 2 : ℕ) : ℤ)) = 1 by norm_num]
    exact (mul_le_mul_of_nonneg_left ((sum_Icc_shift_le K₀ K _ (fun _ ↦ by positivity)).trans
      hIcc) (by positivity)).trans_eq (by ring)
  have hδK : (2 : ℝ) ^ (-(K : ℤ)) = (1 / 32 : ℝ) * (2 : ℝ) ^ (-(H : ℤ)) := by
    rw [show -(K : ℤ) = -(H : ℤ) + (-5 : ℤ) by dsimp [K, H, maureyK]; omega,
      zpow_add₀ two_ne_zero]; norm_num; ring
  rw [sum_fin_eq_sum_Icc K (fun k ↦ (3 * (2 : ℝ) ^ (-(k : ℤ))) / (2 : ℝ) ^ (e k)),
    sum_Icc_split K₀ K (by dsimp [K, maureyK, maureyH]; omega)]; linarith

private lemma dyadic_maurey_entropy_le (K₀ : ℕ) :
    ∑ k ∈ Finset.Icc 1 (maureyK K₀),
      Real.log (((2 ^ k + 4 ^ (maureyExp K₀ k)).choose (4 ^ (maureyExp K₀ k)) : ℕ) : ℝ) ≤
      65536 * (2 : ℝ) ^ K₀ := by
  let K := maureyK K₀; let e := maureyExp K₀; let m_fn : ℕ → ℕ := fun k ↦ 4 ^ (e k)
  have hm_nat (k : ℕ) : m_fn k = 2 ^ (2 * e k) := by
    rw [show m_fn k = (2 ^ 2) ^ e k by rfl, ← pow_mul]
  have hm1 (k : ℕ) : 1 ≤ m_fn k := Nat.one_le_pow _ _ (by norm_num)
  have hsum_lo : ∑ k ∈ Finset.Icc 1 K₀,
      Real.log (((2 ^ k + m_fn k).choose (m_fn k) : ℕ) : ℝ) ≤ 38 * (2 : ℝ) ^ K₀ := by
    refine ((Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_sub_le_range K₀
      (fun j ↦ (2 : ℝ) ^ K₀ * ((4 * (j : ℝ) + 15) * (2 : ℝ) ^ (-(j : ℤ))))
      (fun _ ↦ by positivity))).trans ?_
    · have hk0 : k ≤ K₀ := (Finset.mem_Icc.1 hk).2
      have he : k ≤ 2 * e k ∧ 2 * e k + 1 ≤ k + (4 * (K₀ - k) + 14) := by
        simp only [e, maureyH, ite_eq_left hk0]; omega
      have hnat : 2 ^ k + m_fn k ≤ 2 ^ k * 2 ^ (4 * (K₀ - k) + 14) := by
        rw [hm_nat]; refine (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) he.1) _).trans
          (by rw [← two_mul, ← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he.2)
      rw [← Nat.choose_symm_add (a := 2 ^ k) (b := m_fn k)]
      refine (log_add_choose_pow_le (Nat.one_le_pow _ _ (by norm_num)) (hm1 k) (by
        rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat.trans_eq (mul_comm _ _))).trans_eq ?_
      rw [show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ K₀ * (2 : ℝ) ^ (-((K₀ - k : ℕ) : ℤ)) by
        push_cast; rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega]
      push_cast; ring
    · rw [← Finset.mul_sum]; nlinarith [sum_lin_dyadic_le 4 15 (by norm_num) (by norm_num) K₀,
        show (0 : ℝ) ≤ (2 : ℝ) ^ K₀ by positivity]
  have hsum_hi : ∑ k ∈ Finset.Icc (K₀ + 1) K,
      Real.log (((2 ^ k + m_fn k).choose (m_fn k) : ℕ) : ℝ) ≤ 49152 * (2 : ℝ) ^ K₀ := by
    refine ((Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_shift_le K₀ K
      (fun j ↦ (2 : ℝ) ^ 13 * (2 : ℝ) ^ K₀ * ((2 * (j : ℝ) + 2) * (2 : ℝ) ^ (-(j : ℤ))))
      (fun _ ↦ by positivity))).trans ?_
    · rw [Finset.mem_Icc] at hk; have hk0 : ¬ k ≤ K₀ := by omega
      have he : 2 * e k + (k - K₀) ≤ 13 + K₀ ∧ k ≤ 2 * e k + 2 * (k - K₀) := by
        simp only [K, e, maureyK, maureyH, ite_eq_right hk0] at hk ⊢; omega
      have hm2 : m_fn k * 2 ^ (k - K₀) ≤ 2 ^ 13 * 2 ^ K₀ := by
        rw [hm_nat, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he.1
      have hm_le : (m_fn k : ℝ) ≤
          (2 : ℝ) ^ 13 * (2 : ℝ) ^ K₀ * (2 : ℝ) ^ (-((k - K₀ : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, le_mul_inv_iff₀ (by positivity)]; exact_mod_cast hm2
      have hnat : m_fn k + 2 ^ k ≤ m_fn k * 2 ^ (2 * (k - K₀) + 1) := by
        have h1 : 2 ^ k ≤ m_fn k * 2 ^ (2 * (k - K₀)) := by
          rw [hm_nat, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he.2
        exact (Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by norm_num)))
          h1).trans_eq (by rw [← two_mul, mul_left_comm, pow_succ'])
      rw [Nat.add_comm (2 ^ k) (m_fn k)]
      have hlog := log_add_choose_pow_le (a := m_fn k) (b := 2 ^ k) (t := 2 * (k - K₀) + 1)
        (hm1 k) (Nat.one_le_pow _ _ (by norm_num))
        (by rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat.trans_eq (mul_comm _ _))
      push_cast at hlog
      exact hlog.trans ((mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq (by ring))
    · have htail : ∑ j ∈ Finset.Icc 1 (K - K₀), (2 * (j : ℝ) + 2) * (2 : ℝ) ^ (-(j : ℤ)) ≤ 6 := by
        rw [sum_Icc_one_eq]; linarith [sum_lin_dyadic_le 2 2 (by norm_num) (by norm_num)
          (K - K₀ + 1), show (2 * ((0 : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (-((0 : ℕ) : ℤ)) = 2 by norm_num]
      rw [← Finset.mul_sum]; nlinarith [htail, show (0 : ℝ) ≤ (2 : ℝ) ^ K₀ by positivity]
  rw [sum_Icc_split K₀ K (by dsimp [K, maureyK, maureyH]; omega)]
  linarith [hsum_lo, hsum_hi, show (0 : ℝ) ≤ (2 : ℝ) ^ K₀ by positivity]

private lemma externalCoveringNumber_convexHull_unitBall_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} (hFne : F.Nonempty) (hFball : F ⊆ closedBall (0 : E) 1)
    (hFcov : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      externalCoveringNumber (Real.toNNReal δ) F ≤ (Nat.floor (1 / δ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ ∧
      Real.log ((externalCoveringNumber (Real.toNNReal γ)
        (convexHull ℝ F)).toNat : ℝ) ≤ (65536 : ℝ) * γ ^ (-2 / 3 : ℝ) := by
  classical
  have hγ_pos : 0 < γ := hγ.1; let N_fl : ℕ := Nat.floor (γ⁻¹ ^ 2)
  have hN_pos : 1 ≤ N_fl := (Nat.one_le_floor_iff _).2 (one_le_pow₀ ((one_le_inv₀ hγ_pos).2 hγ.2))
  let b : ℕ := Nat.log 2 N_fl; let K₀ : ℕ := b / 3; let H : ℕ := maureyH K₀; let K : ℕ := maureyK K₀
  have hpowK₀_le : (2 : ℝ) ^ K₀ ≤ γ ^ (-2 / 3 : ℝ) := by
    have hnat : (2 : ℝ) ^ (3 * K₀) ≤ (N_fl : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 3 * K₀ ≤ b)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have h2 := Real.rpow_le_rpow (by positivity) (hnat.trans (Nat.floor_le (by positivity)))
      (show (0 : ℝ) ≤ 1 / 3 by positivity)
    rwa [← Real.rpow_natCast (2 : ℝ) (3 * K₀), ← Real.rpow_mul (by positivity),
      show ((3 * K₀ : ℕ) : ℝ) * (1 / 3 : ℝ) = K₀ by push_cast; ring, Real.rpow_natCast,
      ← Real.rpow_natCast γ⁻¹ 2, ← Real.rpow_mul (by positivity), Real.inv_rpow hγ_pos.le,
      ← Real.rpow_neg hγ_pos.le, show -((2 : ℕ) * (1 / 3 : ℝ)) = (-2 / 3 : ℝ) by norm_num] at h2
  have hH_gamma : (2 : ℝ) ^ (-(H : ℤ)) < γ := by
    have h2H : (N_fl : ℝ) + 1 ≤ ((2 : ℝ) ^ H) ^ 2 := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N_fl).trans_le
        ((Nat.pow_le_pow_right (by norm_num)
          (by dsimp [H, maureyH]; omega : b + 1 ≤ 2 * H)).trans_eq (by rw [← pow_mul, mul_comm]))
    rw [zpow_neg, zpow_natCast]; exact inv_lt_of_inv_lt₀ hγ_pos (lt_of_pow_lt_pow_left₀ 2
      (by positivity) ((Nat.lt_floor_add_one (γ⁻¹ ^ 2)).trans_le h2H))
  let δ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
  have hnet_exists (k : ℕ) : ∃ N : Finset E, (k = 0 → N = {0}) ∧ N.card ≤ 2 ^ k ∧
      (∀ x ∈ F, ∃ y ∈ N, dist x y ≤ δ k) ∧ (∀ y ∈ N, ∃ x ∈ F, dist x y ≤ δ k) := by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨{0}, fun _ ↦ rfl, by simp, fun x hx ↦ ⟨0, by simp, by
        simpa [δ, mem_closedBall] using hFball hx⟩, fun y hy ↦ ⟨hFne.some, hFne.some_mem, by
        rcases Finset.mem_singleton.1 hy with rfl
        simpa [δ, mem_closedBall] using hFball hFne.some_mem⟩⟩
    · have hδk : δ k ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [δ]; positivity, by
        simpa [δ, zpow_neg] using inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))⟩
      have hcov_k := hFcov (δ k) hδk
      rw [show Nat.floor (1 / δ k) = 2 ^ k by
        rw [show 1 / δ k = ((2 ^ k : ℕ) : ℝ) by simp [δ, zpow_neg, zpow_natCast],
          Nat.floor_natCast]] at hcov_k
      obtain ⟨M, hMcard, hMcov⟩ := exists_finset_isCover_of_externalCoveringNumber_le hcov_k
      rw [isCover_iff_forall_mem_dist hδk.1.le] at hMcov
      exact ⟨M.filter (fun y ↦ ∃ x ∈ F, dist x y ≤ δ k), fun h ↦ absurd h hk,
        (Finset.card_filter_le _ _).trans hMcard, fun x hx ↦ let ⟨y, hyM, hxy⟩ := hMcov x hx
          ⟨y, Finset.mem_filter.2 ⟨hyM, x, hx, hxy⟩, hxy⟩, fun y hy ↦ (Finset.mem_filter.1 hy).2⟩
  choose N_net hN_zero hN_card hN_cov hN_near using hnet_exists
  have hparent (k : ℕ) (y : E) :
      ∃ z : E, y ∈ N_net (k + 1) → z ∈ N_net k ∧ ‖y - z‖ ≤ 3 * δ (k + 1) := by
    by_cases hy : y ∈ N_net (k + 1)
    · obtain ⟨x, hxF, hxy⟩ := hN_near (k + 1) y hy; obtain ⟨z, hz, hxz⟩ := hN_cov k x hxF
      exact ⟨z, fun _ ↦ ⟨hz, (dist_eq_norm y z ▸ dist_triangle y x z).trans ((add_le_add
        (dist_comm y x ▸ hxy) hxz).trans_eq (by
          simp only [δ, zpow_neg, zpow_natCast, pow_succ]; ring))⟩⟩
    · exact ⟨0, fun hy' ↦ absurd hy' hy⟩
  choose π hπ using hparent
  let e := maureyExp K₀; let m_fn : ℕ → ℕ := fun k ↦ 4 ^ (e k)
  have hsqrt_m (k : ℕ) : Real.sqrt (m_fn k : ℝ) = (2 : ℝ) ^ (e k) := by
    rw [show (m_fn k : ℝ) = ((2 : ℝ) ^ (e k)) ^ 2 by
      simp only [m_fn]; push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]
    exact Real.sqrt_sq (by positivity)
  let diff (k : ℕ) (u : N_net (k + 1)) : E := u.val - π k u.val
  let TupleType := ∀ k : Fin K, Sym (N_net (k.val + 1)) (m_fn (k.val + 1))
  let evalTuple (t : TupleType) : E := ∑ k : Fin K, symAvg (diff k.val) (m_fn (k.val + 1)) (t k)
  let C_cov : Finset E := Finset.univ.image evalTuple
  have hC_cov_isCover : IsCover (Real.toNNReal γ) (convexHull ℝ F) (C_cov : Set E) := by
    rw [isCover_iff_forall_mem_dist hγ_pos.le]; intro g hg
    rw [convexHull_eq_union_convexHull_finite_subsets] at hg
    simp only [Set.mem_iUnion, exists_prop] at hg
    obtain ⟨S, hSF, hgS⟩ := hg; obtain ⟨w, hw0, hw1, hgw⟩ := Finset.mem_convexHull'.1 hgS
    let pK (f : E) : E := if hf : f ∈ F then (hN_cov K f hf).choose else 0
    have hpK {f : E} (hf : f ∈ F) : pK f ∈ N_net K ∧ dist f (pK f) ≤ δ K := by
      simpa [pK, hf] using (hN_cov K f hf).choose_spec
    let chainDown : ℕ → E → E := Nat.rec pK (fun d prev f ↦ π (K - (d + 1)) (prev f))
    let ynode (k : ℕ) (f : E) : E := chainDown (K - k) f
    have hynode_step {k : ℕ} (hk : k < K) (f : E) : ynode k f = π k (ynode (k + 1) f) := by
      dsimp only [ynode]; rw [show K - k = (K - (k + 1)) + 1 by omega]
      exact congrArg (fun j ↦ π j (chainDown (K - (k + 1)) f)) (by omega)
    have hynode_mem {k : ℕ} (hk : k ≤ K) {f : E} (hfS : f ∈ S) : ynode k f ∈ N_net k := by
      have h : ∀ d ≤ K, chainDown d f ∈ N_net (K - d) := fun d ↦ Nat.rec
        (fun _ ↦ (hpK (hSF hfS)).1) (fun d ih _ ↦ (hπ (K - (d + 1)) _ (by
          have h' := ih (by omega); rwa [show K - d = (K - (d + 1)) + 1 by omega] at h')).1) d
      simpa [ynode, show K - (K - k) = k by omega] using h (K - k) (by omega)
    let tgt (k : Fin K) : E := ∑ f ∈ S, w f • (ynode (k.val + 1) f - π k.val (ynode (k.val + 1) f))
    have hg_decomp : g = (∑ f ∈ S, w f • (f - ynode K f)) + ∑ k : Fin K, tgt k := by
      have htele {f : E} (hfS : f ∈ S) : f = (f - ynode K f) +
          ∑ k ∈ Finset.range K, (ynode (k + 1) f - π k (ynode (k + 1) f)) := by
        rw [Finset.sum_congr rfl fun k hk ↦ by rw [← hynode_step (Finset.mem_range.1 hk) f],
          Finset.sum_range_sub (fun k ↦ ynode k f) K, show ynode 0 f = 0 by
            simpa [hN_zero 0 rfl] using hynode_mem (Nat.zero_le K) hfS, sub_zero]; abel
      rw [← hgw, Finset.sum_congr rfl fun f hfS ↦ congrArg (w f • ·) (htele hfS)]
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]; congr 1
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    have hmaurey_lvl (k : Fin K) : ∃ s : Sym (N_net (k.val + 1)) (m_fn (k.val + 1)),
        ‖symAvg (diff k.val) (m_fn (k.val + 1)) s - tgt k‖ ≤
          (3 * δ (k.val + 1)) / Real.sqrt (m_fn (k.val + 1) : ℝ) := by
      let nd (r : S) : N_net (k.val + 1) := ⟨ynode (k.val + 1) r.val, hynode_mem k.isLt r.property⟩
      obtain ⟨φ, hφ⟩ := exists_uniform_avg_norm_sub_le (ι := S) (fun r ↦ diff k.val (nd r))
        (fun r ↦ (hπ k.val _ (nd r).property).2) (fun r ↦ hw0 r.val r.property)
        (by rw [Finset.sum_coe_sort S w]; exact hw1)
        (m := m_fn (k.val + 1)) (Nat.pow_pos (by norm_num))
      refine ⟨Sym.mk (Multiset.ofList (List.ofFn fun j ↦ nd (φ j))) (by simp), ?_⟩
      have heq : symAvg (diff k.val) (m_fn (k.val + 1))
          ⟨Multiset.ofList (List.ofFn fun j ↦ nd (φ j)), by simp⟩ =
          ((m_fn (k.val + 1) : ℝ))⁻¹ • ∑ j : Fin (m_fn (k.val + 1)), diff k.val (nd (φ j)) := by
        simp [symAvg, List.map_ofFn, List.sum_ofFn]
      have htgt : tgt k = ∑ r : S, w r.val • diff k.val (nd r) := by
        dsimp only [tgt, diff, nd]; exact (Finset.sum_coe_sort S _).symm
      rw [heq, htgt]; exact hφ
    choose tuple htuple using hmaurey_lvl
    refine ⟨evalTuple tuple, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hrem : ‖∑ f ∈ S, w f • (f - ynode K f)‖ ≤ δ K :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun f ↦ w f * δ K) fun f hfS ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw0 f hfS), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (by simpa [ynode, chainDown] using (hpK (hSF hfS)).2) (hw0 f hfS)).trans_eq
        (by rw [← Finset.sum_mul, hw1, one_mul]))
    have hsum_err : ‖g - evalTuple tuple‖ ≤
        δ K + ∑ k : Fin K, (3 * δ (k.val + 1)) / (2 : ℝ) ^ (e (k.val + 1)) := by
      rw [show g - evalTuple tuple = (∑ f ∈ S, w f • (f - ynode K f)) +
          ∑ k : Fin K, (tgt k - symAvg (diff k.val) (m_fn (k.val + 1)) (tuple k)) by
        rw [hg_decomp]; simp only [evalTuple, Finset.sum_sub_distrib]; abel]
      refine (norm_add_le _ _).trans (add_le_add hrem ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ by rw [norm_sub_rev, ← hsqrt_m (k.val + 1)]; exact htuple k)))
    rw [dist_eq_norm]; linarith [hsum_err, dyadic_maurey_error_le K₀, hH_gamma,
      show (0 : ℝ) ≤ (2 : ℝ) ^ (-(H : ℤ)) by positivity]
  have hcov_card : externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≤ C_cov.card :=
    hC_cov_isCover.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard _)
  have hcard_le : C_cov.card ≤ ∏ k ∈ Finset.Icc 1 K, (2 ^ k + m_fn k).choose (m_fn k) := by
    refine (Finset.card_image_le.trans_eq Finset.card_univ).trans ?_
    dsimp only [TupleType]; rw [Fintype.card_pi, ← prod_fin_eq_prod_Icc]
    exact Finset.prod_le_prod fun k _ ↦ by
      rw [Sym.card_sym_eq_choose, Fintype.card_coe]
      exact Nat.choose_le_choose _ (by have := hN_card (k.val + 1); omega)
  have hlog_prod : Real.log ((externalCoveringNumber (Real.toNNReal γ)
      (convexHull ℝ F)).toNat : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, Real.log (((2 ^ k + m_fn k).choose (m_fn k) : ℕ) : ℝ) :=
    (log_toNat_le_of_le_nat (externalCoveringNumber_pos_iff.2 hFne.convexHull)
      (hcov_card.trans (ENat.natCast_le_natCast.2 hcard_le))).trans_eq (by
      push_cast; exact Real.log_prod fun k _ ↦ by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_left (m_fn k) (2 ^ k))).ne')
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top C_cov.card) hcov_card,
    hlog_prod.trans ((dyadic_maurey_entropy_le K₀).trans (by gcongr))⟩

end UnitBall

/-! ### 4. Convex-Hull Metric Entropy Bounds in Real Inner Product Spaces -/

section InnerProductConvexHull

private lemma subset_closedBall_of_isCover_card_le_one {E : Type*} [PseudoMetricSpace E]
    {F : Set E} (hFne : F.Nonempty) {A : ℝ} (hA : 0 < A) {C₀ : Finset E} (hc : C₀.card ≤ 1)
    (hcov : IsCover (Real.toNNReal A) F (C₀ : Set E)) : ∃ x₀ ∈ C₀, F ⊆ closedBall x₀ A := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1
    (le_antisymm hc (Finset.card_pos.2 (Finset.coe_nonempty.1 (hcov.nonempty hFne))))
  rw [hx₀, Finset.coe_singleton, isCover_iff_forall_mem_dist hA.le] at hcov
  exact ⟨x₀, by simp [hx₀], fun x hx ↦ let ⟨_, hy, h⟩ := hcov x hx; Set.mem_singleton_iff.1 hy ▸ h⟩

private lemma isCover_convexHull_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} {x₀ : E} {A γ : ℝ} (hA : 0 < A) (hγ : A ≤ γ) (hsub : F ⊆ closedBall x₀ A) :
    IsCover (Real.toNNReal γ) (convexHull ℝ F) ({x₀} : Set E) :=
  (isCover_iff_forall_mem_dist (hA.le.trans hγ)).2 fun _ hx ↦
    ⟨x₀, rfl, (mem_closedBall.1 (convexHull_min hsub (convex_closedBall x₀ A) hx)).trans hγ⟩

private lemma externalCoveringNumber_image_le {E : Type*} [PseudoMetricSpace E]
    {f : E → E} {c r r' : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hdist : ∀ x y, dist (f x) (f y) ≤ c * dist x y) (hcr : c * r ≤ r') {S : Set E} {n : ℕ}
    (hS : externalCoveringNumber (Real.toNNReal r) S ≤ (n : ℕ∞)) :
    externalCoveringNumber (Real.toNNReal r') (f '' S) ≤ (n : ℕ∞) := by
  classical
  obtain ⟨M, hMcard, hMcov⟩ := exists_finset_isCover_of_externalCoveringNumber_le hS
  have hcov : IsCover (Real.toNNReal r') (f '' S) ((M.image f : Finset E) : Set E) :=
    (isCover_iff_forall_mem_dist hr').2 fun _ ⟨x, hx, hfx⟩ ↦
      let ⟨y, hyM, hxy⟩ := (isCover_iff_forall_mem_dist hr).1 hMcov x hx
      ⟨f y, Finset.mem_coe.2 (Finset.mem_image_of_mem f hyM),
        hfx ▸ (hdist x y).trans ((mul_le_mul_of_nonneg_left hxy hc).trans hcr)⟩
  exact hcov.externalCoveringNumber_le_encard.trans ((Set.encard_coe_eq_coe_finsetCard _).symm ▸
    ENat.natCast_le_natCast.2 (Finset.card_image_le.trans hMcard))

private lemma externalCoveringNumber_convexHull_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      externalCoveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 A) :
    externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ ∧
      Real.log ((externalCoveringNumber (Real.toNNReal γ)
        (convexHull ℝ F)).toNat : ℝ) ≤ (65536 : ℝ) * (A / γ) ^ (2 / 3 : ℝ) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [Real.rpow_nonneg (div_pos hA hγ.1).le]
  obtain ⟨C₀, hC₀_card, hC₀_cov⟩ := exists_finset_isCover_of_externalCoveringNumber_le (n := 1)
    (by simpa [div_self hA.ne'] using hF A ⟨hA, le_rfl⟩)
  obtain ⟨x₀, -, hF_ball0⟩ := subset_closedBall_of_isCover_card_le_one hFne hA hC₀_card hC₀_cov
  let T : E →ᵃ[ℝ] E :=
    ⟨fun x ↦ A⁻¹ • (x - x₀), A⁻¹ • LinearMap.id, fun _ _ ↦ by simp [add_sub_assoc, smul_add]⟩
  let S_inv : E →ᵃ[ℝ] E :=
    ⟨fun y ↦ A • y + x₀, A • LinearMap.id, fun _ _ ↦ by simp [smul_add]; abel⟩
  have hF'ball : T '' F ⊆ closedBall (0 : E) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [T, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA.le),
      ← dist_eq_norm, inv_mul_cancel₀ hA.ne'] using
      mul_le_mul_of_nonneg_left (mem_closedBall.1 (hF_ball0 hx)) (inv_nonneg.2 hA.le)
  have hF'cov : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      externalCoveringNumber (Real.toNNReal δ) (T '' F) ≤ (Nat.floor (1 / δ) : ℕ∞) := fun δ hδ ↦
    externalCoveringNumber_image_le (inv_nonneg.2 hA.le) (mul_pos hA hδ.1).le hδ.1.le (fun x y ↦ by
      change dist (A⁻¹ • (x - x₀)) (A⁻¹ • (y - x₀)) ≤ A⁻¹ * dist x y
      rw [smul_sub, smul_sub, dist_sub_right, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hA.le)])
      (by field_simp [hA.ne']; rfl) (by
      simpa [show A / (A * δ) = 1 / δ by field_simp [hA.ne']] using
        hF (A * δ) ⟨mul_pos hA hδ.1, mul_le_of_le_one_right hA.le hδ.2⟩)
  let η : ℝ := γ / A
  have hη : η ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hγ.1 hA, (div_le_one hA).2 hγ.2⟩
  obtain ⟨hunit_ne, hunit_log⟩ :=
    externalCoveringNumber_convexHull_unitBall_aux (hFne.image T) hF'ball hF'cov hη
  have hST (x : E) : S_inv (T x) = x := by
    dsimp [S_inv, T]; rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul, sub_add_cancel]
  have hS_inv_conv : S_inv '' convexHull ℝ (T '' F) = convexHull ℝ F := by
    rw [S_inv.image_convexHull]; congr 1; ext z
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [hST], fun hz ↦ ⟨T z, ⟨z, hz, rfl⟩, hST z⟩⟩
  have hfin_bound : externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≤
      ((externalCoveringNumber (Real.toNNReal η) (convexHull ℝ (T '' F))).toNat : ℕ∞) := by
    rw [← hS_inv_conv]
    exact externalCoveringNumber_image_le hA.le hη.1.le hγ.1.le (fun x y ↦ by
      change dist (A • x + x₀) (A • y + x₀) ≤ A * dist x y
      rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg hA.le])
      (mul_div_cancel₀ γ hA.ne').le (ENat.natCast_toNat hunit_ne).ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hfin_bound,
    (log_toNat_le_of_le_nat (externalCoveringNumber_pos_iff.2 hFne.convexHull) hfin_bound).trans
      (hunit_log.trans_eq (by
        rw [show (-2 / 3 : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg hη.1.le,
          ← Real.inv_rpow hη.1.le]; simp [η]))⟩

/-- **Finiteness of external covering numbers of convex hulls**: if $F$ in a real inner product
space satisfies $N^{\mathrm{ext}}(\gamma, F) \le \lfloor A / \gamma \rfloor$ for all
$\gamma \in (0, A]$, then `convexHull ℝ F` has finite external covering numbers at every
$\gamma \in (0, A]$. -/
theorem externalCoveringNumber_convexHull_ne_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      externalCoveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 A) :
    externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ :=
  (externalCoveringNumber_convexHull_pair hA hF hγ).1

/-- **Van der Vaart--Wellner / van de Geer convex-hull metric entropy theorem (external covering)**:
if $F$ in a real inner product space satisfies $N^{\mathrm{ext}}(\gamma, F) \le \lfloor A / \gamma
\rfloor$ for all $\gamma \in (0, A]$, then $\log N^{\mathrm{ext}}(\gamma, \mathrm{conv}(F)) \le
65536 \, (A / \gamma)^{2/3}$ for all $\gamma \in (0, A]$. -/
theorem log_externalCoveringNumber_convexHull_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      externalCoveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 A) :
    Real.log ((externalCoveringNumber (Real.toNNReal γ)
      (convexHull ℝ F)).toNat : ℝ) ≤ (65536 : ℝ) * (A / γ) ^ (2 / 3 : ℝ) :=
  (externalCoveringNumber_convexHull_pair hA hF hγ).2

/-- At any scale $\gamma \ge A$, the external covering number of `convexHull ℝ F` is at most $1$
whenever $N^{\mathrm{ext}}(\gamma_0, F) \le \lfloor A / \gamma_0 \rfloor$ for $\gamma_0 \in
(0, A]$. -/
theorem externalCoveringNumber_convexHull_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      externalCoveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : A ≤ γ) :
    externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≤ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hFne; · simp
  obtain ⟨C₀, hc, hcov⟩ := exists_finset_isCover_of_externalCoveringNumber_le (n := 1)
    (by simpa [div_self hA.ne'] using hF A ⟨hA, le_rfl⟩)
  obtain ⟨_, -, hsub⟩ := subset_closedBall_of_isCover_card_le_one hFne hA hc hcov
  simpa using (isCover_convexHull_singleton hA hγ hsub).externalCoveringNumber_le_encard

private lemma coveringNumber_le_externalCoveringNumber_half {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {γ : ℝ} (hγ : 0 < γ) :
    coveringNumber (Real.toNNReal γ) S ≤ externalCoveringNumber (Real.toNNReal (γ / 2)) S := by
  rw [show Real.toNNReal γ = 2 * Real.toNNReal (γ / 2) by
    ext; rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (half_pos hγ).le,
      Real.coe_toNNReal _ hγ.le]; ring]
  exact coveringNumber_two_mul_le_externalCoveringNumber _ _

/-- **Finiteness of internal covering numbers of convex hulls**: if $F$ in a real inner product
space satisfies $N(\gamma, F) \le \lfloor A / \gamma \rfloor$ for all $\gamma \in (0, A]$, then
`convexHull ℝ F` has finite internal covering numbers at every $\gamma \in (0, A]$. -/
theorem coveringNumber_convexHull_ne_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      coveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 A) :
    coveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ :=
  ne_top_of_le_ne_top (externalCoveringNumber_convexHull_ne_top hA
    (fun δ hδ ↦ (externalCoveringNumber_le_coveringNumber _ _).trans (hF δ hδ))
    ⟨half_pos hγ.1, (half_le_self hγ.1.le).trans hγ.2⟩)
    (coveringNumber_le_externalCoveringNumber_half hγ.1)

/-- **Van der Vaart--Wellner / van de Geer convex-hull metric entropy theorem (internal covering)**:
if $F$ in a real inner product space satisfies $N(\gamma, F) \le \lfloor A / \gamma \rfloor$ for
all $\gamma \in (0, A]$, then $\log N(\gamma, \mathrm{conv}(F)) \le 131072 \, (A / \gamma)^{2/3}$
for all $\gamma \in (0, A]$. -/
theorem log_coveringNumber_convexHull_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      coveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 A) :
    Real.log ((coveringNumber (Real.toNNReal γ)
      (convexHull ℝ F)).toNat : ℝ) ≤ (131072 : ℝ) * (A / γ) ^ (2 / 3 : ℝ) := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [Real.rpow_nonneg (div_pos hA hγ.1).le]
  let hFext := fun δ hδ ↦ (externalCoveringNumber_le_coveringNumber _ _).trans (hF δ hδ)
  have hhalf : γ / 2 ∈ Set.Ioc 0 A := ⟨half_pos hγ.1, (half_le_self hγ.1.le).trans hγ.2⟩
  have hlog := (log_toNat_le_of_le_nat (coveringNumber_pos_iff.2 hFne.convexHull)
    ((coveringNumber_le_externalCoveringNumber_half hγ.1).trans
      (ENat.natCast_toNat (externalCoveringNumber_convexHull_ne_top hA hFext hhalf)).ge)).trans
    ((log_externalCoveringNumber_convexHull_le hA hFext hhalf).trans_eq (by
      rw [show A / (γ / 2) = 2 * (A / γ) by ring,
        Real.mul_rpow (by norm_num) (div_pos hA hγ.1).le]))
  have h2' : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq
      (Real.rpow_one 2)
  nlinarith [hlog, Real.rpow_nonneg (div_pos hA hγ.1).le (2 / 3 : ℝ)]

/-- At any scale $\gamma \ge A$, the internal covering number of `convexHull ℝ F` is at most $1$
whenever $N(\gamma_0, F) \le \lfloor A / \gamma_0 \rfloor$ for $\gamma_0 \in (0, A]$. -/
theorem coveringNumber_convexHull_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      coveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : A ≤ γ) :
    coveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≤ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hFne; · simp
  obtain ⟨_, hC₀_sub, hc, hcov⟩ := exists_finset_isCover_of_coveringNumber_le (n := 1)
    (by simpa [div_self hA.ne'] using hF A ⟨hA, le_rfl⟩)
  obtain ⟨_, hx₀, hsub⟩ := subset_closedBall_of_isCover_card_le_one hFne hA hc hcov
  simpa using (isCover_convexHull_singleton hA hγ hsub).coveringNumber_le_encard
    (Set.singleton_subset_iff.2 (subset_convexHull ℝ F (hC₀_sub hx₀)))

end InnerProductConvexHull

/-! ### 5. Large-Scale and $\ell^1(\mathbb{N})$ Counterexamples -/

section Counterexamples

/-- For $\gamma > A$, the linear covering bound $N(\gamma, \mathrm{conv}(F)) \le \lfloor A /
\gamma \rfloor$ fails even for a singleton $F = \{0\} \subset \mathbb{R}$ with $A = 1/2$ and
$\gamma = 1$. -/
theorem exists_convexHull_coveringNumber_gt_of_large_gamma :
    ∃ (F : Set ℝ) (A γ : ℝ), 0 < A ∧ A < γ ∧
      (∀ δ ∈ Set.Ioc 0 A, coveringNumber (Real.toNNReal δ) F ≤ (Nat.floor (A / δ) : ℕ∞)) ∧
      (Nat.floor (A / γ) : ℕ∞) < coveringNumber (Real.toNNReal γ) (convexHull ℝ F) ∧
      A / γ < ((coveringNumber (Real.toNNReal γ) (convexHull ℝ F)).toNat : ℝ) := by
  refine ⟨{0}, 1 / 2, 1, by norm_num, by norm_num, fun δ hδ ↦ ?_, ?_, by simp; norm_num⟩
  · simpa [coveringNumber_singleton] using
      (Nat.one_le_floor_iff _).2 ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  · rw [Nat.floor_eq_zero.2 (by norm_num)]; simp

/-- The harmonic spike sequence $\{0\} \cup \{(k + 1)^{-1} e_k : k \in \mathbb{N}\}$ in
$\ell^1(\mathbb{N})$. -/
def lpOneHarmonicSet : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {(0 : lp (fun _ : ℕ ↦ ℝ) 1)} ∪
    Set.range (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • lp.single 1 k (1 : ℝ))

/-- Definitional expansion of `lpOneHarmonicSet`. -/
lemma lpOneHarmonicSet_def :
    lpOneHarmonicSet = {(0 : lp (fun _ : ℕ ↦ ℝ) 1)} ∪
      Set.range (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • lp.single 1 k (1 : ℝ)) := by
  unfold lpOneHarmonicSet; rfl

/-- Membership characterization for `lpOneHarmonicSet`. -/
@[simp] theorem mem_lpOneHarmonicSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 1} :
    x ∈ lpOneHarmonicSet ↔
      x = 0 ∨ ∃ k : ℕ, ((k + 1 : ℝ)⁻¹) • lp.single 1 k (1 : ℝ) = x := by
  simp [lpOneHarmonicSet_def]

private abbrev lp1Spike (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ((k + 1 : ℝ)⁻¹) • lp.single 1 k (1 : ℝ)

private lemma norm_lpOne_spike (k : ℕ) : ‖lp1Spike k‖ = (k + 1 : ℝ)⁻¹ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_one k 1, norm_one, mul_one]

private lemma lp1Spike_inj : Function.Injective lp1Spike := fun a b hab ↦ by_contra fun hne ↦ by
  have h1 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z a) hab
  simp only [lp1Spike, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, mul_one] at h1
  linarith [show (0 : ℝ) < (a + 1 : ℝ)⁻¹ by positivity]

/-- On $(0, 2]$, the internal covering number of `lpOneHarmonicSet` satisfies
$N(\gamma, F_{\mathrm{harm}}) \le \lfloor 2 / \gamma \rfloor$. -/
theorem coveringNumber_lpOneHarmonicSet_le {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 2) :
    coveringNumber (Real.toNNReal γ) lpOneHarmonicSet ≤ (Nat.floor (2 / γ) : ℕ∞) := by
  classical
  let N : ℕ := Nat.floor (2 / γ)
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff _).2 ((one_le_div hγ.1).2 hγ.2)
  have hinv : (N : ℝ)⁻¹ < γ := inv_lt_of_inv_lt₀ hγ.1 (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith [Nat.lt_floor_add_one (2 / γ), show 2 / γ = 2 * γ⁻¹ by ring])
  let C : Finset (lp (fun _ : ℕ ↦ ℝ) 1) := insert 0 ((Finset.range (N - 1)).image lp1Spike)
  have hsub : (C : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ⊆ lpOneHarmonicSet := by
    rintro y hy; simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨k, _, rfl⟩ <;> [simp; exact mem_lpOneHarmonicSet_iff.2 (Or.inr ⟨k, rfl⟩)]
  have hcov : IsCover (Real.toNNReal γ) lpOneHarmonicSet (C : Set (lp (fun _ : ℕ ↦ ℝ) 1)) := by
    rw [isCover_iff_forall_mem_dist hγ.1.le]; rintro y hy
    rcases mem_lpOneHarmonicSet_iff.1 hy with rfl | ⟨k, rfl⟩
    · exact ⟨0, by simp [C], by simp [hγ.1.le]⟩
    · by_cases hk : k < N - 1
      · exact ⟨lp1Spike k, Finset.mem_coe.2 (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)), by simp [hγ.1.le]⟩
      · exact ⟨0, by simp [C], by rw [dist_zero_right, norm_lpOne_spike]; exact (inv_anti₀
          (by exact_mod_cast hN1) (by exact_mod_cast (by omega : N ≤ k + 1))).trans hinv.le⟩
  refine (hcov.coveringNumber_le_encard hsub).trans ((Set.encard_coe_eq_coe_finsetCard _).symm ▸
    ENat.natCast_le_natCast.2 ((Finset.card_insert_le _ _).trans ?_))
  rw [Finset.card_image_of_injective _ lp1Spike_inj, Finset.card_range]; omega

/-- On $(0, 2]$, the external covering number of `lpOneHarmonicSet` satisfies
$N^{\mathrm{ext}}(\gamma, F_{\mathrm{harm}}) \le \lfloor 2 / \gamma \rfloor$. -/
theorem externalCoveringNumber_lpOneHarmonicSet_le {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 2) :
    externalCoveringNumber (Real.toNNReal γ) lpOneHarmonicSet ≤ (Nat.floor (2 / γ) : ℕ∞) :=
  (externalCoveringNumber_le_coveringNumber _ _).trans (coveringNumber_lpOneHarmonicSet_le hγ)

private lemma lpOne_single_smul_mem_convexHull {ι : Type*} (S : Finset ι) (idx : ι → ℕ)
    (α : ι → ℝ) (hα0 : ∀ i ∈ S, 0 ≤ α i) (hα1 : ∑ i ∈ S, α i ≤ 1) :
    (∑ i ∈ S, α i • lp1Spike (idx i)) ∈ convexHull ℝ lpOneHarmonicSet := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hα0) with hs0 | hspos
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hα0).1 hs0.symm i hi, zero_smul]]
    exact subset_convexHull ℝ _ (mem_lpOneHarmonicSet_iff.2 (Or.inl rfl))
  · let s := ∑ i ∈ S, α i
    have hu : (∑ i ∈ S, (s⁻¹ * α i) • lp1Spike (idx i)) ∈ convexHull ℝ lpOneHarmonicSet :=
      (convex_convexHull ℝ _).sum_mem (fun i hi ↦ mul_nonneg (inv_nonneg.2 hspos.le) (hα0 i hi))
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hspos.ne'])
        (fun i _ ↦ subset_convexHull ℝ _ (mem_lpOneHarmonicSet_iff.2 (Or.inr ⟨idx i, rfl⟩)))
    rw [show (∑ i ∈ S, α i • lp1Spike (idx i)) = (1 - s) • (0 : lp (fun _ : ℕ ↦ ℝ) 1) +
        s • ∑ i ∈ S, (s⁻¹ * α i) • lp1Spike (idx i) by
      simp [s, Finset.smul_sum, smul_smul, ← mul_assoc, mul_inv_cancel₀ hspos.ne']]
    exact (convex_convexHull ℝ lpOneHarmonicSet)
      (subset_convexHull ℝ _ (mem_lpOneHarmonicSet_iff.2 (Or.inl rfl))) hu
      (sub_nonneg.2 hα1) hspos.le (sub_add_cancel 1 s)

/-- At every positive scale $\gamma > 0$, the internal covering number of
`convexHull ℝ lpOneHarmonicSet` is finite. -/
theorem coveringNumber_convexHull_lpOneHarmonicSet_ne_top {γ : ℝ} (hγ : 0 < γ) :
    coveringNumber (Real.toNNReal γ) (convexHull ℝ lpOneHarmonicSet) ≠ ⊤ := by
  have htb : TotallyBounded lpOneHarmonicSet := Metric.totallyBounded_iff.2 fun ε hε ↦ by
    let δ : ℝ := min (ε / 2) 2
    have hδ : δ ∈ Set.Ioc (0 : ℝ) 2 := ⟨lt_min (half_pos hε) zero_lt_two, min_le_right _ _⟩
    obtain ⟨C, _, _, hcov⟩ := exists_finset_isCover_of_coveringNumber_le
      (coveringNumber_lpOneHarmonicSet_le hδ)
    refine ⟨C, C.finite_toSet, fun x hx ↦ ?_⟩
    obtain ⟨y, hyC, hxy⟩ := (isCover_iff_forall_mem_dist hδ.1.le).1 hcov x hx
    exact Set.mem_iUnion₂.2 ⟨y, hyC, hxy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))⟩
  obtain ⟨N, hNsub, hNfin, hNcov⟩ := exists_finite_isCover_of_totallyBounded
    (Real.toNNReal_pos.2 hγ).ne' htb.convexHull
  exact ne_top_of_le_ne_top hNfin.encard_lt_top.ne (hNcov.coveringNumber_le_encard hNsub)

/-- At every positive scale $\gamma > 0$, the external covering number of
`convexHull ℝ lpOneHarmonicSet` is finite. -/
theorem externalCoveringNumber_convexHull_lpOneHarmonicSet_ne_top {γ : ℝ} (hγ : 0 < γ) :
    externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ lpOneHarmonicSet) ≠ ⊤ :=
  ne_top_of_le_ne_top (coveringNumber_convexHull_lpOneHarmonicSet_ne_top hγ)
    (externalCoveringNumber_le_coveringNumber _ _)

/-- **Failure of the Hilbert-space convex-hull entropy bound in $\ell^1(\mathbb{N})$**: while
`lpOneHarmonicSet` satisfies $N^{\mathrm{ext}}(\gamma, F_{\mathrm{harm}}) \le N(\gamma,
F_{\mathrm{harm}}) \le \lfloor 2 / \gamma \rfloor$ for all $\gamma \in (0, 2]$, the convex hull
has linear metric entropy $\Omega(1/\gamma)$, violating $C (2/\gamma)^{2/3}$ for every $C \in
\mathbb{R}$. -/
theorem not_log_coveringNumber_convexHull_le_lp_one :
    ∀ C : ℝ, ∃ γ ∈ Set.Ioc (0 : ℝ) 2,
      C * (2 / γ) ^ (2 / 3 : ℝ) <
        Real.log ((externalCoveringNumber (Real.toNNReal γ)
          (convexHull ℝ lpOneHarmonicSet)).toNat : ℝ) ∧
      C * (2 / γ) ^ (2 / 3 : ℝ) <
        Real.log ((coveringNumber (Real.toNNReal γ)
          (convexHull ℝ lpOneHarmonicSet)).toNat : ℝ) := by
  classical
  intro C; have hc0 : 0 < Real.log (27 / 16 : ℝ) := Real.log_pos (by norm_num)
  let B : ℝ := max 1 ((max C 0 * (128 : ℝ) ^ (2 / 3 : ℝ) + 1) / Real.log (27 / 16 : ℝ))
  let r : ℕ := Nat.ceil (B ^ 3) + 1; let m : ℕ := 4 * r; let γ : ℝ := 1 / (16 * (m : ℝ))
  have hr_pos : (0 : ℝ) < r := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hγ_pos : 0 < γ := by positivity
  have hγ_mem : γ ∈ Set.Ioc (0 : ℝ) 2 := ⟨hγ_pos, (div_le_iff₀ (by positivity)).2 (by
    have : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
    linarith)⟩
  let ncov : ℕ := (externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ lpOneHarmonicSet)).toNat
  obtain ⟨N_cov, hN_card, hN_cov⟩ := exists_finset_isCover_of_externalCoveringNumber_le (n := ncov)
    (ENat.natCast_toNat (externalCoveringNumber_convexHull_lpOneHarmonicSet_ne_top hγ_pos)).ge
  rw [isCover_iff_forall_mem_dist hγ_pos.le] at hN_cov
  let I : Finset ℕ := Finset.Ico m (2 * m); have hI_card : I.card = m := by simp [I]; omega
  let v (T : Finset ℕ) := (m : ℝ)⁻¹ • ∑ k ∈ T, lp1Spike k
  have hv_mem : ∀ T ∈ I.powerset, v T ∈ convexHull ℝ lpOneHarmonicSet := fun T hT ↦ by
    simpa only [v, Finset.smul_sum, id_eq] using lpOne_single_smul_mem_convexHull T id _
      (fun _ _ ↦ by positivity) (by
        simp only [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hm_pos]
        exact_mod_cast (Finset.card_le_card (Finset.mem_powerset.1 hT)).trans_eq hI_card)
  have hv_coord (T : Finset ℕ) (i : ℕ) :
      (v T) i = if i ∈ T then (m : ℝ)⁻¹ * (i + 1 : ℝ)⁻¹ else 0 := by
    simp only [v, lp1Spike, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, lp.single_apply, Pi.single_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq T i (fun k ↦ (m : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹)
  have hdist_lower : ∀ T ∈ I.powerset, ∀ T' ∈ I.powerset,
      ((symmDiff T T').card : ℝ) / (2 * (m : ℝ) ^ 2) ≤ dist (v T) (v T') := fun T hT T' hT' ↦ by
    rw [Finset.mem_powerset] at hT hT'
    refine (by simp [div_eq_mul_inv] : ((symmDiff T T').card : ℝ) / (2 * (m : ℝ) ^ 2) =
      ∑ _i ∈ symmDiff T T', (1 : ℝ) / (2 * (m : ℝ) ^ 2)).trans_le ((Finset.sum_le_sum
      fun i hi ↦ ?_).trans (by
      simpa [dist_eq_norm] using lp.sum_rpow_le_norm_rpow (by simp) (v T - v T') (symmDiff T T')))
    have hpos : (i + 1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by
      rcases Finset.mem_symmDiff.1 hi with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        [exact (Finset.mem_Ico.1 (hT h1)).2; exact (Finset.mem_Ico.1 (hT' h1)).2] : i + 1 ≤ 2 * m)
    rw [hv_coord, hv_coord]; rcases Finset.mem_symmDiff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [rw [ite_eq_left h1, ite_eq_right h2, sub_zero, abs_of_nonneg (by positivity)];
       rw [ite_eq_right h2, ite_eq_left h1, zero_sub, abs_neg, abs_of_nonneg (by positivity)]] <;>
      exact (show (1 : ℝ) / (2 * (m : ℝ) ^ 2) = (m : ℝ)⁻¹ * (2 * (m : ℝ))⁻¹ by ring).trans_le
        (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpos) (by positivity))
  have hball_card (c : lp (fun _ : ℕ ↦ ℝ) 1) :
      (I.powerset.filter (fun T ↦ dist (v T) c ≤ γ)).card ≤
        ∑ j ∈ Finset.range (r + 1), m.choose j := by
    let Bc := I.powerset.filter (fun T ↦ dist (v T) c ≤ γ)
    rcases Bc.eq_empty_or_nonempty with hemp | ⟨T₀, hT₀⟩; · simp [Bc, hemp]
    obtain ⟨hT₀_mem, hT₀_dist⟩ := Finset.mem_filter.1 hT₀
    have hmap : ∀ T ∈ Bc, symmDiff T T₀ ∈ (Finset.range (r + 1)).biUnion (I.powersetCard ·) :=
      fun T hT ↦ by
        obtain ⟨hT_mem, hT_dist⟩ := Finset.mem_filter.1 hT
        have h1 := (hdist_lower T hT_mem T₀ hT₀_mem).trans ((dist_triangle (v T) c (v T₀)).trans
          ((add_le_add hT_dist ((dist_comm c (v T₀)).symm ▸ hT₀_dist)).trans_eq (two_mul γ).symm))
        have hcard_r : (symmDiff T T₀).card ≤ r := Nat.cast_le.1 (((div_le_iff₀
          (by positivity : (0 : ℝ) < 2 * (m : ℝ) ^ 2)).1 h1).trans_eq (by
          dsimp [γ, m]; push_cast; field_simp; ring))
        exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2
          ⟨fun x hx ↦ by rcases Finset.mem_symmDiff.1 hx with ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact Finset.mem_powerset.1 (by first | exact hT_mem | exact hT₀_mem) h, rfl⟩⟩
    exact (Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
      simpa [symmDiff_assoc] using congrArg (symmDiff · T₀) h).symm.trans_le ((Finset.card_le_card
      (Finset.image_subset_iff.2 hmap)).trans (Finset.card_biUnion_le.trans_eq
        (Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_powersetCard, hI_card])))
  have hN_lower : (27 / 16 : ℝ) ^ r ≤ (N_cov.card : ℝ) := by
    have hp : (2 : ℝ) ^ m ≤ (N_cov.card : ℝ) * ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) := by
      exact_mod_cast (by rw [← hI_card, ← Finset.card_powerset] : 2 ^ m ≤ I.powerset.card).trans
        ((Finset.card_le_card fun T hT ↦ let ⟨c, hcN, hTc⟩ := hN_cov (v T) (hv_mem T hT)
          Finset.mem_biUnion.2 ⟨c, hcN, Finset.mem_filter.2 ⟨hT, hTc⟩⟩).trans
          (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun c _ ↦ hball_card c).trans_eq
            (by simp))))
    have hbinom : (∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)) ≤
        (3 : ℝ) ^ r * (4 / 3 : ℝ) ^ m := by
      have h1 : ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) ≤
          (3 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ r * (1 / 3 : ℝ) ^ j :=
          (by rw [← mul_pow]; norm_num : (1 : ℝ) = (3 : ℝ) ^ j * (1 / 3 : ℝ) ^ j).trans_le
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
              (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (by positivity))
        exact (mul_one _).symm.trans_le
          ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (m.choose j))).trans_eq (by ring))
      refine h1.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : r + 1 ≤ m + 1)) fun _ _ _ ↦ by positivity).trans_eq (by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, add_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring)) (by positivity))
    have hp' := hp.trans (mul_le_mul_of_nonneg_left hbinom (by positivity))
    rw [show (2 : ℝ) ^ m = (16 : ℝ) ^ r by simp [m, pow_mul]; norm_num,
      show (3 : ℝ) ^ r * (4 / 3 : ℝ) ^ m = (256 / 27 : ℝ) ^ r by
        simp only [m, pow_mul, ← mul_pow]; norm_num,
      show (16 : ℝ) ^ r = (27 / 16 : ℝ) ^ r * (256 / 27 : ℝ) ^ r by rw [← mul_pow]; norm_num] at hp'
    exact le_of_mul_le_mul_right hp' (by positivity)
  have hlog_ext : C * (2 / γ) ^ (2 / 3 : ℝ) < Real.log (ncov : ℝ) := by
    have hB_r : B ≤ (r : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (by dsimp [r]; push_cast; linarith) : B ^ 3 ≤ (r : ℝ))
        (show (0 : ℝ) ≤ 1 / 3 by positivity)
      rwa [← Real.rpow_natCast B 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have h1 : C * (128 : ℝ) ^ (2 / 3 : ℝ) < (r : ℝ) ^ (1 / 3 : ℝ) * Real.log (27 / 16 : ℝ) := by
      have := (div_le_iff₀ hc0).1 ((le_max_right _ _).trans hB_r)
      nlinarith [le_max_left C 0, show (0 : ℝ) < (128 : ℝ) ^ (2 / 3 : ℝ) by positivity]
    have h2 : C * (2 / γ) ^ (2 / 3 : ℝ) < (r : ℝ) * Real.log (27 / 16 : ℝ) := by
      rw [show 2 / γ = 128 * (r : ℝ) by dsimp [γ, m]; push_cast; field_simp; ring,
        Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc]
      exact (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hr_pos _)).trans_eq
        (by rw [mul_right_comm, ← Real.rpow_add hr_pos]; norm_num)
    exact h2.trans_le ((Real.log_pow _ _).symm.trans_le
      (Real.log_le_log (by positivity) (hN_lower.trans (by exact_mod_cast hN_card))))
  exact ⟨γ, hγ_mem, hlog_ext, hlog_ext.trans_le (log_toNat_le_of_le_nat
    (externalCoveringNumber_pos_iff.2 ⟨0, subset_convexHull ℝ _ (by simp)⟩)
    ((externalCoveringNumber_le_coveringNumber _ _).trans
      (ENat.natCast_toNat (coveringNumber_convexHull_lpOneHarmonicSet_ne_top hγ_pos)).ge))⟩

end Counterexamples

end Metric
