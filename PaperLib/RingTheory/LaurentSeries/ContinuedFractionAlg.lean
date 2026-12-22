module

public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Continued Fraction Expansion Algorithm in $K((z^{-1}))$

This module develops the continued-fraction expansion algorithm on formal Laurent series
$K((z^{-1}))$ over an arbitrary field $K$, extracting remainders $r_n(\theta)$, polynomial partial
quotients $a_n(\theta) \in K[z]$, and cumulative denominator degree sums
$\sum_{n=1}^k \deg a_n(\theta)$:

1. **Remainder and partial-quotient recursion**: `cfRem θ n` and `cfPartialQuot θ n`, defined
   via `tailCutoffProj K 1` and `polyPartAtInf`, together with tail-invariance lemmas.
2. **Cumulative denominator degree sums**: `cfDenDegSum θ k`, matching
   `(cfDen (cfPartialQuot θ) k).natDegree` and strictly increasing for irrational
   $\theta \notin K(z)$.
3. **Order, irrationality, and convergence**: positive order of nonzero tails, degree and
   splitting of `polyPartAtInf r⁻¹`, nonvanishing and positivity of orders along the expansion of
   any irrational $\theta \notin K(z)$, and reconstruction `cfLimit (cfPartialQuot θ) = θ` (as well
   as the converse `cfPartialQuot (cfLimit a) = a`).
4. **Non-vacuity concrete witness**: over `ZMod 2`, $\xi = [0; z, z, \dots]$ is irrational,
   recovers `cfPartialQuot ξ = cfSeqZModTwoX`, and has `cfDenDegSum ξ k = k`.

## Main declarations

- `LaurentSeries.cfRem`, `LaurentSeries.cfRem_zero`, `LaurentSeries.cfRem_succ`,
  `LaurentSeries.cfRem_eq_sub_polyAtInf`, `LaurentSeries.cfRem_eq_of_eq_tailCutoffProj`
- `LaurentSeries.cfPartialQuot`, `LaurentSeries.cfPartialQuot_zero`,
  `LaurentSeries.cfPartialQuot_succ`, `LaurentSeries.cfPartialQuot_succ_eq_of_eq_tailCutoffProj`
- `LaurentSeries.cfDenDegSum`, `LaurentSeries.cfDenDegSum_def`, `LaurentSeries.cfDenDegSum_zero`,
  `LaurentSeries.cfDenDegSum_succ`, `LaurentSeries.cfDenDegSum_eq_of_eq_tailCutoffProj`
- `LaurentSeries.order_tailCutoffProj_pos`, `LaurentSeries.order_polyPartAtInf_inv`,
  `LaurentSeries.cfRem_ne_zero_of_irrational`, `LaurentSeries.order_cfRem_pos_of_irrational`,
  `LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational`,
  `LaurentSeries.cfLimit_cfPartialQuot_eq_of_irrational`,
  `LaurentSeries.natDegree_cfDen_cfPartialQuot`, `LaurentSeries.cfDenDegSum_strictMono`
- `LaurentSeries.cfPartialQuot_cfLimit`
- `LaurentSeries.cfPartialQuot_zmodTwo_X`, `LaurentSeries.cfDenDegSum_zmodTwo_X`

## References

* Yining Hu, Alain Lasjaunias, *Period-doubling Continued Fractions are Algebraic in
  Characteristic $2$*, arXiv:2204.01068 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries Polynomial

namespace LaurentSeries

section ContinuedFractionAlgorithm

variable {K : Type*} [Field K]

/-- The $n$-th continued-fraction remainder $r_n(\theta) \in K((z^{-1}))$ of $\theta$, defined
recursively by $r_0(\theta) = \pi_{\ge 1}(\theta)$ and
$r_{n+1}(\theta) = \pi_{\ge 1}(r_n(\theta)^{-1})$. -/
noncomputable def cfRem (θ : LaurentSeries K) : ℕ → LaurentSeries K
  | 0 => tailCutoffProj K 1 θ
  | n + 1 => tailCutoffProj K 1 (cfRem θ n)⁻¹

/-- Base case of the remainder sequence: $r_0(\theta) = \pi_{\ge 1}(\theta)$. -/
@[simp, grind =] theorem cfRem_zero (θ : LaurentSeries K) :
    cfRem θ 0 = tailCutoffProj K 1 θ := rfl

/-- Recursive step of the remainder sequence: $r_{n+1}(\theta) = \pi_{\ge 1}(r_n(\theta)^{-1})$. -/
@[simp, grind =] theorem cfRem_succ (θ : LaurentSeries K) (n : ℕ) :
    cfRem θ (n + 1) = tailCutoffProj K 1 (cfRem θ n)⁻¹ := rfl

private theorem tailCutoffProj_one_eq_sub_polyAtInf (f : LaurentSeries K) :
    tailCutoffProj K 1 f = f - polyAtInf (polyPartAtInf f) := by
  rw [polyAtInf_polyPartAtInf]
  exact (sub_eq_of_eq_add' (polarCutoffProj_add_tailCutoffProj_apply K 1 f).symm).symm

/-- Remainder extraction identity $r_0(\theta) = \theta - \lfloor \theta \rfloor_\infty$. -/
theorem cfRem_eq_sub_polyAtInf (θ : LaurentSeries K) :
    cfRem θ 0 = θ - polyAtInf (polyPartAtInf θ) :=
  tailCutoffProj_one_eq_sub_polyAtInf θ

/-- Recursive remainder extraction identity
$r_{n+1}(\theta) = r_n(\theta)^{-1} - \lfloor r_n(\theta)^{-1} \rfloor_\infty$. -/
theorem cfRem_succ_eq_sub_polyAtInf (θ : LaurentSeries K) (n : ℕ) :
    cfRem θ (n + 1) = (cfRem θ n)⁻¹ - polyAtInf (polyPartAtInf (cfRem θ n)⁻¹) :=
  tailCutoffProj_one_eq_sub_polyAtInf (cfRem θ n)⁻¹

/-- Remainders depend only on the tail $\pi_{\ge 1}(\theta)$:
$r_n(\pi_{\ge 1}(\theta)) = r_n(\theta)$. -/
@[simp, grind =] theorem cfRem_tailCutoffProj (θ : LaurentSeries K) (n : ℕ) :
    cfRem (tailCutoffProj K 1 θ) n = cfRem θ n := by
  induction n with
  | zero => rw [cfRem_zero, cfRem_zero, tailCutoffProj_tailCutoffProj]
  | succ n ih => rw [cfRem_succ, cfRem_succ, ih]

/-- Two formal Laurent series with the same tail $\pi_{\ge 1}$ have identical remainders
$r_n(\theta_1) = r_n(\theta_2)$ for all $n \in \mathbb{N}$. -/
theorem cfRem_eq_of_eq_tailCutoffProj {θ₁ θ₂ : LaurentSeries K}
    (h : tailCutoffProj K 1 θ₁ = tailCutoffProj K 1 θ₂) (n : ℕ) :
    cfRem θ₁ n = cfRem θ₂ n := by
  rw [← cfRem_tailCutoffProj θ₁ n, ← cfRem_tailCutoffProj θ₂ n, h]

/-- The $n$-th partial quotient $a_n(\theta) \in K[z]$ produced by the continued-fraction expansion
algorithm: $a_0(\theta) = \lfloor \theta \rfloor_\infty$ and
$a_{n+1}(\theta) = \lfloor r_n(\theta)^{-1} \rfloor_\infty$. -/
noncomputable def cfPartialQuot (θ : LaurentSeries K) : ℕ → Polynomial K
  | 0 => polyPartAtInf θ
  | n + 1 => polyPartAtInf (cfRem θ n)⁻¹

/-- Zeroth partial quotient $a_0(\theta) = \lfloor \theta \rfloor_\infty$. -/
@[simp, grind =] theorem cfPartialQuot_zero (θ : LaurentSeries K) :
    cfPartialQuot θ 0 = polyPartAtInf θ := rfl

/-- Positive-index partial quotient $a_{n+1}(\theta) = \lfloor r_n(\theta)^{-1} \rfloor_\infty$. -/
@[simp, grind =] theorem cfPartialQuot_succ (θ : LaurentSeries K) (n : ℕ) :
    cfPartialQuot θ (n + 1) = polyPartAtInf (cfRem θ n)⁻¹ := rfl

/-- All partial quotients $a_n(\theta)$ for $n \ge 1$ depend only on the tail
$\pi_{\ge 1}(\theta)$. -/
theorem cfPartialQuot_succ_eq_of_eq_tailCutoffProj {θ₁ θ₂ : LaurentSeries K}
    (h : tailCutoffProj K 1 θ₁ = tailCutoffProj K 1 θ₂) (n : ℕ) (hn : n ≥ 1) :
    cfPartialQuot θ₁ n = cfPartialQuot θ₂ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfPartialQuot_succ, cfPartialQuot_succ, cfRem_eq_of_eq_tailCutoffProj h m]

/-- Cumulative partial-quotient degree sum $\sum_{n=1}^k \deg a_n(\theta)$, matching $\deg q_k$
for irrational series $\theta$. -/
noncomputable def cfDenDegSum (θ : LaurentSeries K) (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 k, (cfPartialQuot θ n).natDegree

/-- Definitional formula for `cfDenDegSum`. -/
lemma cfDenDegSum_def (θ : LaurentSeries K) (k : ℕ) :
    cfDenDegSum θ k = ∑ n ∈ Finset.Icc 1 k, (cfPartialQuot θ n).natDegree := rfl

/-- Empty degree sum at $k = 0$. -/
@[simp, grind =] theorem cfDenDegSum_zero (θ : LaurentSeries K) :
    cfDenDegSum θ 0 = 0 := by
  simp [cfDenDegSum_def]

/-- Step recursion for the cumulative partial-quotient degree sum. -/
theorem cfDenDegSum_succ (θ : LaurentSeries K) (k : ℕ) :
    cfDenDegSum θ (k + 1) = cfDenDegSum θ k + (cfPartialQuot θ (k + 1)).natDegree := by
  rw [cfDenDegSum_def, cfDenDegSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

/-- The cumulative degree sums `cfDenDegSum θ k` depend only on $\pi_{\ge 1}(\theta)$. -/
theorem cfDenDegSum_eq_of_eq_tailCutoffProj {θ₁ θ₂ : LaurentSeries K}
    (h : tailCutoffProj K 1 θ₁ = tailCutoffProj K 1 θ₂) (k : ℕ) :
    cfDenDegSum θ₁ k = cfDenDegSum θ₂ k := by
  simp only [cfDenDegSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [cfPartialQuot_succ_eq_of_eq_tailCutoffProj h n (Finset.mem_Icc.mp hn).1]

/-- Any nonzero tail series $\pi_{\ge 1}(f) \neq 0$ has strictly positive order. -/
theorem order_tailCutoffProj_pos {f : LaurentSeries K} (hf : tailCutoffProj K 1 f ≠ 0) :
    0 < (tailCutoffProj K 1 f).order := by
  have hc : (tailCutoffProj K 1 f).coeff (tailCutoffProj K 1 f).order ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr hf
  by_contra hle
  rw [coeff_tailCutoffProj_of_lt (by omega)] at hc
  exact hc rfl

/-- For any nonzero $r \in K((z^{-1}))$ with $\mathrm{ord}(r) > 0$, the polynomial part
$\lfloor r^{-1} \rfloor_\infty$ is nonzero of degree $\mathrm{ord}(r) \ge 1$, and
$r^{-1} = \iota_\infty(\lfloor r^{-1} \rfloor_\infty) + \pi_{\ge 1}(r^{-1})$. -/
theorem order_polyPartAtInf_inv {r : LaurentSeries K} (hr : r ≠ 0) (hord : 0 < r.order) :
    polyPartAtInf r⁻¹ ≠ 0 ∧ 1 ≤ (polyPartAtInf r⁻¹).natDegree ∧
      (polyPartAtInf r⁻¹).natDegree = r.order.toNat ∧
      r⁻¹ = polyAtInf (polyPartAtInf r⁻¹) + tailCutoffProj K 1 r⁻¹ := by
  have hrinv : r⁻¹ ≠ 0 := inv_ne_zero hr
  have hmul_ord : (r * r⁻¹).order = r.order + (r⁻¹).order :=
    HahnSeries.order_mul_of_ne_zero
      (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hr)
        (HahnSeries.leadingCoeff_ne_zero.mpr hrinv))
  rw [mul_inv_cancel₀ hr, HahnSeries.order_one] at hmul_ord
  have hinv_ord : (r⁻¹).order = -r.order := by omega
  have hne_coeff : (polyPartAtInf r⁻¹).coeff r.order.toNat ≠ 0 := by
    rw [coeff_polyPartAtInf, show -(r.order.toNat : ℤ) = (r⁻¹).order by omega]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hrinv
  have hne : polyPartAtInf r⁻¹ ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hne_coeff; exact hne_coeff rfl
  have hge : r.order.toNat ≤ (polyPartAtInf r⁻¹).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne_coeff
  have hle : (polyPartAtInf r⁻¹).natDegree ≤ r.order.toNat := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_polyPartAtInf]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hdeg : (polyPartAtInf r⁻¹).natDegree = r.order.toNat := le_antisymm hle hge
  have h1 : 1 ≤ (polyPartAtInf r⁻¹).natDegree := by omega
  have hsplit : r⁻¹ = polyAtInf (polyPartAtInf r⁻¹) + tailCutoffProj K 1 r⁻¹ := by
    rw [polyAtInf_polyPartAtInf]
    exact (polarCutoffProj_add_tailCutoffProj_apply K 1 r⁻¹).symm
  exact ⟨hne, h1, hdeg, hsplit⟩

private theorem not_mem_range_ratFuncAtInf_sub_polyAtInf {f : LaurentSeries K}
    (hf : f ∉ Set.range (ratFuncAtInf (K := K))) (P : Polynomial K) :
    f - polyAtInf P ∉ Set.range (ratFuncAtInf (K := K)) := by
  rintro ⟨q, hq⟩
  apply hf
  refine ⟨q + algebraMap (Polynomial K) (RatFunc K) P, ?_⟩
  rw [map_add, ratFuncAtInf_algebraMap, hq, sub_add_cancel]

private theorem not_mem_range_ratFuncAtInf_inv {f : LaurentSeries K}
    (hf : f ∉ Set.range (ratFuncAtInf (K := K))) :
    f⁻¹ ∉ Set.range (ratFuncAtInf (K := K)) := by
  rintro ⟨q, hq⟩
  have hf0 : f ≠ 0 := fun h0 ↦ hf ⟨0, by rw [map_zero, h0]⟩
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hq
    exact hf0 (inv_eq_zero.mp hq.symm)
  apply hf
  refine ⟨q⁻¹, ?_⟩
  rw [map_inv₀, hq, inv_inv]

private theorem cfRem_not_mem_range_ratFuncAtInf {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) (n : ℕ) :
    cfRem θ n ∉ Set.range (ratFuncAtInf (K := K)) := by
  induction n with
  | zero =>
    rw [cfRem_eq_sub_polyAtInf]
    exact not_mem_range_ratFuncAtInf_sub_polyAtInf hθ _
  | succ n ih =>
    rw [cfRem_succ_eq_sub_polyAtInf]
    exact not_mem_range_ratFuncAtInf_sub_polyAtInf (not_mem_range_ratFuncAtInf_inv ih) _

/-- For any irrational series $\theta \notin K(z)$, every remainder $r_n(\theta)$ is nonzero. -/
theorem cfRem_ne_zero_of_irrational {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) (n : ℕ) :
    cfRem θ n ≠ 0 := fun h0 ↦
  cfRem_not_mem_range_ratFuncAtInf hθ n ⟨0, by rw [map_zero, h0]⟩

/-- For any irrational series $\theta \notin K(z)$, every remainder $r_n(\theta)$ has strictly
positive order. -/
theorem order_cfRem_pos_of_irrational {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) (n : ℕ) :
    0 < (cfRem θ n).order := by
  have hne := cfRem_ne_zero_of_irrational hθ n
  cases n with
  | zero => rw [cfRem_zero] at hne ⊢; exact order_tailCutoffProj_pos hne
  | succ n => rw [cfRem_succ] at hne ⊢; exact order_tailCutoffProj_pos hne

/-- For any irrational series $\theta \notin K(z)$, every partial quotient $a_n(\theta)$ for
$n \ge 1$ has degree at least $1$. -/
theorem one_le_natDegree_cfPartialQuot_of_irrational {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) (n : ℕ) (hn : n ≥ 1) :
    1 ≤ (cfPartialQuot θ n).natDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfPartialQuot_succ]
  exact (order_polyPartAtInf_inv (cfRem_ne_zero_of_irrational hθ m)
    (order_cfRem_pos_of_irrational hθ m)).2.1

private theorem cfRem_inv_cfRem_zero (θ : LaurentSeries K) (k : ℕ) :
    cfRem (cfRem θ 0)⁻¹ k = cfRem θ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cfRem_succ, cfRem_succ, ih]

private theorem cfPartialQuot_inv_cfRem_zero (θ : LaurentSeries K) (k : ℕ) :
    cfPartialQuot (cfRem θ 0)⁻¹ k = cfPartialQuot θ (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => rw [cfPartialQuot_succ, cfPartialQuot_succ, cfRem_inv_cfRem_zero]

private theorem infAbs_cfLimit_ge_two {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (ha0 : 1 ≤ (a 0).natDegree) :
    (2 : ℝ) ≤ infAbs (2 : ℝ) (cfLimit a) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have ha0_ne : a 0 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at ha0; omega
  have ha1_pos : 1 ≤ (a 1).natDegree := ha 1 le_rfl
  have ha1_ne : a 1 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at ha1_pos; omega
  have hdiff_lt : infAbs (2 : ℝ) (cfLimit a - polyAtInf (a 0)) < 1 := by
    rw [← cfConv_zero a, infAbs_cfLimit_sub_cfConv h2 ha 0, cfDen_zero, map_one, infAbs_one,
      one_mul, cfDen_one, infAbs_polyAtInf ha1_ne]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 (by omega))
  have hge2 : (2 : ℝ) ≤ infAbs (2 : ℝ) (polyAtInf (a 0)) := by
    rw [infAbs_polyAtInf ha0_ne]
    exact le_trans (by norm_num) (pow_le_pow_right₀ h2.le ha0)
  have hsum : cfLimit a = (cfLimit a - polyAtInf (a 0)) + polyAtInf (a 0) := by ring
  rw [hsum, infAbs_add_eq_max_of_ne h2 (by linarith), max_eq_right (by linarith)]
  exact hge2

private theorem infAbs_cfLimit_cfPartialQuot_sub_lt (k : ℕ) {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) :
    infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ) - θ) < (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  induction k generalizing θ with
  | zero =>
    have ha := one_le_natDegree_cfPartialQuot_of_irrational hθ
    have ha1_pos : 1 ≤ (cfPartialQuot θ 1).natDegree := ha 1 le_rfl
    have ha1_ne : cfPartialQuot θ 1 ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at ha1_pos; omega
    have h1 : infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ) - polyAtInf (cfPartialQuot θ 0)) < 1 := by
      rw [← cfConv_zero (cfPartialQuot θ), infAbs_cfLimit_sub_cfConv h2 ha 0, cfDen_zero, map_one,
        infAbs_one, one_mul, cfDen_one, infAbs_polyAtInf ha1_ne]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 (by omega))
    have hrem : infAbs (2 : ℝ) (θ - polyAtInf (cfPartialQuot θ 0)) < 1 := by
      rw [cfPartialQuot_zero, ← cfRem_eq_sub_polyAtInf, cfRem_zero]
      exact infFracAbs_lt_one h2 θ
    have hrew : cfLimit (cfPartialQuot θ) - θ =
        (cfLimit (cfPartialQuot θ) - polyAtInf (cfPartialQuot θ 0)) -
          (θ - polyAtInf (cfPartialQuot θ 0)) := by ring
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    rw [hrew]
    exact (infAbs_sub_le_max h2 _ _).trans_lt (max_lt h1 hrem)
  | succ k ih =>
    set θ' := (cfRem θ 0)⁻¹
    have hθ' : θ' ∉ Set.range (ratFuncAtInf (K := K)) :=
      not_mem_range_ratFuncAtInf_inv (cfRem_not_mem_range_ratFuncAtInf hθ 0)
    have ha := one_le_natDegree_cfPartialQuot_of_irrational hθ
    have ha' := one_le_natDegree_cfPartialQuot_of_irrational hθ'
    have hshift : (fun n ↦ cfPartialQuot θ (n + 1)) = cfPartialQuot θ' :=
      funext fun n ↦ (cfPartialQuot_inv_cfRem_zero θ n).symm
    have hlim : cfLimit (cfPartialQuot θ) =
        polyAtInf (cfPartialQuot θ 0) + (cfLimit (cfPartialQuot θ'))⁻¹ := by
      rw [cfLimit_eq_add_inv_shift ha, hshift]
    have hθ_eq : θ = polyAtInf (cfPartialQuot θ 0) + θ'⁻¹ := by
      have hsub := cfRem_eq_sub_polyAtInf θ
      rw [← cfPartialQuot_zero] at hsub
      have hinv : θ'⁻¹ = cfRem θ 0 := inv_inv _
      rw [hinv, hsub]; ring
    have hξ'_ge : (2 : ℝ) ≤ infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ')) := by
      refine infAbs_cfLimit_ge_two ha' ?_
      rw [cfPartialQuot_inv_cfRem_zero]; exact ha 1 le_rfl
    have hξ'_ne : cfLimit (cfPartialQuot θ') ≠ 0 :=
      (infAbs_pos_iff h2).mp (by linarith)
    have hθ'_ne : θ' ≠ 0 := inv_ne_zero (cfRem_ne_zero_of_irrational hθ 0)
    have hθ'_ge : (2 : ℝ) ≤ infAbs (2 : ℝ) θ' := by
      have hord := order_cfRem_pos_of_irrational hθ 0
      rw [show θ' = (cfRem θ 0)⁻¹ from rfl, infAbs_inv h2,
        infAbs_of_ne_zero (cfRem_ne_zero_of_irrational hθ 0), ← zpow_neg, neg_neg]
      exact le_trans (by norm_num) ((zpow_le_zpow_iff_right₀ h2).mpr hord)
    have hdiff_eq : cfLimit (cfPartialQuot θ) - θ =
        -(cfLimit (cfPartialQuot θ') - θ') / (cfLimit (cfPartialQuot θ') * θ') := by
      conv_lhs => rw [hlim]; rhs; rw [hθ_eq]
      field_simp [hξ'_ne, hθ'_ne]; ring
    have hih := ih hθ'
    have hprod_ge : (2 : ℝ) ≤ infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ')) * infAbs (2 : ℝ) θ' := by
      nlinarith
    have hquot_le : infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ') - θ') /
        (infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ')) * infAbs (2 : ℝ) θ') ≤
        infAbs (2 : ℝ) (cfLimit (cfPartialQuot θ') - θ') / 2 :=
      div_le_div_of_nonneg_left (infAbs_nonneg h2 _) (by norm_num) hprod_ge
    rw [hdiff_eq, infAbs_div h2, infAbs_neg, infAbs_mul h2]
    refine hquot_le.trans_lt ?_
    have hexp : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one,
        div_eq_mul_inv]
    rw [hexp]
    exact div_lt_div_of_pos_right hih (by norm_num)

/-- Every irrational formal Laurent series $\theta \notin K(z)$ equals the continued-fraction
limit of its partial quotients: $[a_0(\theta); a_1(\theta), a_2(\theta), \dots] = \theta$. -/
theorem cfLimit_cfPartialQuot_eq_of_irrational {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) :
    cfLimit (cfPartialQuot θ) = θ := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine sub_eq_zero.mp ?_
  ext m
  have hlt := infAbs_cfLimit_cfPartialQuot_sub_lt m.toNat hθ
  have hcoeff := (infAbs_lt_zpow_iff h2).mp hlt m (by omega)
  simpa only [coeff_zero] using hcoeff

/-- For an irrational series $\theta \notin K(z)$, the $k$-th convergent denominator degree
equals `cfDenDegSum θ k`. -/
theorem natDegree_cfDen_cfPartialQuot {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) (k : ℕ) :
    (cfDen (cfPartialQuot θ) k).natDegree = cfDenDegSum θ k := by
  have ha := one_le_natDegree_cfPartialQuot_of_irrational hθ
  induction k with
  | zero => simp
  | succ k ih => rw [natDegree_cfDen_succ ha k, cfDenDegSum_succ, ih]

/-- For an irrational series $\theta \notin K(z)$, the cumulative denominator degree sum
`cfDenDegSum θ` is strictly increasing. -/
theorem cfDenDegSum_strictMono {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (ratFuncAtInf (K := K))) :
    StrictMono (cfDenDegSum θ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hk := one_le_natDegree_cfPartialQuot_of_irrational hθ (k + 1) (by omega)
    rw [cfDenDegSum_succ]
    omega

private theorem cfPartialQuot_zero_and_cfRem_zero_cfLimit {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) :
    cfPartialQuot (cfLimit a) 0 = a 0 ∧
      (cfRem (cfLimit a) 0)⁻¹ = cfLimit (fun n ↦ a (n + 1)) := by
  set b : ℕ → Polynomial K := fun n ↦ a (n + 1)
  have hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree := fun n hn ↦ ha (n + 1) (by omega)
  have hb0_pos : 1 ≤ (b 0).natDegree := ha 1 le_rfl
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hge2 : (2 : ℝ) ≤ infAbs (2 : ℝ) (cfLimit b) := infAbs_cfLimit_ge_two hb hb0_pos
  have hinv_lt : infAbs (2 : ℝ) (cfLimit b)⁻¹ < (2 : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero, infAbs_inv h2]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hcoeff : ∀ k ≤ (0 : ℤ), ((cfLimit b)⁻¹).coeff k = 0 :=
    (infAbs_lt_zpow_iff h2).mp hinv_lt
  have hpoly : polyPartAtInf (cfLimit b)⁻¹ = 0 := by
    ext n; rw [coeff_polyPartAtInf, Polynomial.coeff_zero]; exact hcoeff (-(n : ℤ)) (by omega)
  have htail : tailCutoffProj K 1 (cfLimit b)⁻¹ = (cfLimit b)⁻¹ := by
    ext k; rw [coeff_tailCutoffProj]
    split_ifs with hk
    · rfl
    · exact (hcoeff k (by omega)).symm
  have hsplit := cfLimit_eq_add_inv_shift ha
  change cfLimit a = polyAtInf (a 0) + (cfLimit b)⁻¹ at hsplit
  refine ⟨?_, ?_⟩
  · rw [cfPartialQuot_zero, hsplit, polyPartAtInf_add, polyPartAtInf_polyAtInf, hpoly, add_zero]
  · rw [cfRem_zero, hsplit, map_add, tailCutoffProj_polyAtInf, zero_add, htail, inv_inv]

/-- Recovering partial quotients from a regular continued fraction limit: if $\deg a_n \ge 1$
for all $n \ge 1$, then `cfPartialQuot (cfLimit a) = a`. -/
theorem cfPartialQuot_cfLimit {a : ℕ → Polynomial K} (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) :
    cfPartialQuot (cfLimit a) = a := by
  funext n
  induction n generalizing a with
  | zero => exact (cfPartialQuot_zero_and_cfRem_zero_cfLimit ha).1
  | succ n ih =>
    rw [← cfPartialQuot_inv_cfRem_zero, (cfPartialQuot_zero_and_cfRem_zero_cfLimit ha).2]
    exact ih (fun k hk ↦ ha (k + 1) (by omega))

end ContinuedFractionAlgorithm

section NonVacuityWitness

private theorem cfSeqZModTwoX_succ (m : ℕ) : cfSeqZModTwoX (m + 1) = Polynomial.X := rfl

private theorem cfSeqZModTwoX_deg : ∀ n ≥ 1, 1 ≤ (cfSeqZModTwoX n).natDegree := by
  rintro (_ | m) hn
  · omega
  · rw [cfSeqZModTwoX_succ, Polynomial.natDegree_X]

/-- Non-vacuity witness over $\mathbb{F}_2$: $\xi = [0; z, z, \dots]$ is irrational and its
algorithmic partial-quotient sequence equals `cfSeqZModTwoX`. -/
theorem cfPartialQuot_zmodTwo_X :
    cfLimit cfSeqZModTwoX ∉ Set.range (ratFuncAtInf (K := ZMod 2)) ∧
      cfPartialQuot (cfLimit cfSeqZModTwoX) = cfSeqZModTwoX :=
  ⟨cfLimit_not_mem_range_ratFuncAtInf cfSeqZModTwoX_deg,
    cfPartialQuot_cfLimit cfSeqZModTwoX_deg⟩

/-- Non-vacuity witness over $\mathbb{F}_2$: the cumulative denominator degree sum of
$\xi = [0; z, z, \dots]$ satisfies `cfDenDegSum ξ k = k`. -/
theorem cfDenDegSum_zmodTwo_X (k : ℕ) :
    cfDenDegSum (cfLimit cfSeqZModTwoX) k = k := by
  have hpq := cfPartialQuot_zmodTwo_X.2
  rw [cfDenDegSum_def, hpq]
  have hsum : ∑ n ∈ Finset.Icc 1 k, (cfSeqZModTwoX n).natDegree = ∑ _ ∈ Finset.Icc 1 k, 1 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hn).1
    rw [cfSeqZModTwoX_succ, Polynomial.natDegree_X]
  rw [hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

end NonVacuityWitness

end LaurentSeries
