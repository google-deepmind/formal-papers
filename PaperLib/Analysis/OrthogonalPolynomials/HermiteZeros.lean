module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Hermite Zero Interlacing and Probabilists' Hermite Zeros

This module establishes explicit binomial–double-factorial sum expansions for the probabilists'
Hermite polynomials (`Polynomial.hermite` and `TauCeti.hermiteℝ`), symmetry and strict zero
interlacing for physicists' Hermite zeros (`Polynomial.hermiteZero`), and the complete real-zero
API for probabilists' Hermite polynomials (`Polynomial.probabilistsHermiteZero`,
`Polynomial.probabilistsHermiteLargestZero`), including non-real root exclusion, symmetry,
positivity of upper-half zeros, strict interlacing, strict monotonicity of the largest zero, and
exact low-degree witnesses (`n = 0, 1, 2, 3`).

## Main declarations

* `Polynomial.hermite_eq_sum`, `Polynomial.hermiteℝ_eq_sum`: explicit binomial–double-factorial
  power expansions of `Polynomial.hermite` and `TauCeti.hermiteℝ`.
* `Polynomial.hermiteZero_rev`, `Polynomial.hermiteZero_mid_odd`,
  `Polynomial.hermiteZero_interlace`: reflection symmetry, vanishing middle zero at odd degree,
  and strict interlacing of physicists' Hermite zeros.
* `Polynomial.natDegree_hermiteℝ`, `Polynomial.hermiteℝ_ne_zero`,
  `Polynomial.eval_physicistsHermiteR_eq_eval_hermiteℝ`,
  `Polynomial.eval_hermiteℝ_eq_eval_physicistsHermiteR`, `Polynomial.splits_hermiteℝ`,
  `Polynomial.nodup_roots_hermiteℝ`, `Polynomial.separable_hermiteℝ`,
  `Polynomial.card_roots_toFinset_hermiteℝ`, `Polynomial.im_eq_zero_of_eval_map_hermiteℝ_eq_zero`:
  splitting, simplicity, separability, and reality of all complex roots of `TauCeti.hermiteℝ`.
* `Polynomial.probabilistsHermiteZero`, `Polynomial.probabilistsHermiteZero_def`,
  `Polynomial.probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero`,
  `Polynomial.strictMono_probabilistsHermiteZero`, `Polynomial.eval_probabilistsHermiteZero`,
  `Polynomial.mem_roots_hermiteℝ_iff_exists_probabilistsHermiteZero`,
  `Polynomial.probabilistsHermiteZero_rev`, `Polynomial.probabilistsHermiteZero_mid_odd`,
  `Polynomial.probabilistsHermiteZero_pos_of_two_mul`,
  `Polynomial.probabilistsHermiteZero_pos_of_two_mul_add_one`,
  `Polynomial.probabilistsHermiteZero_interlace`: canonical ascending zero enumeration for
  `TauCeti.hermiteℝ` and its transferred symmetry, sign, and interlacing properties.
* `Polynomial.probabilistsHermiteLargestZero`, `Polynomial.probabilistsHermiteLargestZero_def`,
  `Polynomial.eval_probabilistsHermiteLargestZero`,
  `Polynomial.probabilistsHermiteLargestZero_lt_succ`,
  `Polynomial.probabilistsHermiteZero_le_largest`,
  `Polynomial.abs_probabilistsHermiteZero_le_largest`: largest probabilists' Hermite zero, its
  strict increase in degree, and uniform magnitude bound.
* `Polynomial.roots_hermiteℝ_zero`, `Polynomial.probabilistsHermiteZero_one`,
  `Polynomial.probabilistsHermiteZero_two`, `Polynomial.probabilistsHermiteZero_three`: exact
  boundary (`n = 0`) and low-degree (`n = 1, 2, 3`) witnesses.

## References

* Ruo Li, Yixiao Lu, Yanli Wang, *A highly efficient asymptotic preserving IMEX method for the
  quantum BGK equation*, arXiv:2312.16585 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Explicit Binomial–Double-Factorial Sums for `hermite` and `hermiteℝ` -/

/-- Explicit binomial–double-factorial polynomial sum for the probabilists' Hermite polynomial
`Polynomial.hermite n` in `ℤ[X]`:
`Heₙ = ∑ j ∈ range (n / 2 + 1), C ((-1)ʲ · n.choose (2j) · (2j - 1)‼) · X^{n - 2j}`. -/
theorem hermite_eq_sum (n : ℕ) :
    hermite n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℤ) ^ j * (n.choose (2 * j) : ℤ) * ((2 * j - 1)‼ : ℤ)) * X ^ (n - 2 * j) := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rcases Nat.even_or_odd (n + k) with hev | hodd
    · have hjk : (n - k) / 2 ∈ Finset.range (n / 2 + 1) := by rw [Finset.mem_range]; omega
      have huniq : ∀ j ∈ Finset.range (n / 2 + 1), j ≠ (n - k) / 2 →
          (if k = n - 2 * j then
            (-1 : ℤ) ^ j * (n.choose (2 * j) : ℤ) * ((2 * j - 1)‼ : ℤ) else 0) = 0 := by
        intro j hj hne
        rw [Finset.mem_range] at hj
        exact ite_eq_right (fun hk ↦ hne (by omega))
      rw [Finset.sum_eq_single ((n - k) / 2) huniq (fun h ↦ absurd hjk h)]
      have h2j : 2 * ((n - k) / 2) = n - k := by
        obtain ⟨t, ht⟩ := (Nat.even_sub hkn).mpr (Nat.even_add.mp hev)
        omega
      rw [ite_eq_left (by omega), coeff_hermite_of_even_add hev, h2j, ← Nat.choose_symm hkn]
      ring
    · rw [coeff_hermite_of_odd_add hodd, Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      exact ite_eq_right (fun hk ↦ Nat.not_even_iff_odd.mpr hodd ⟨n - j, by omega⟩)
  · rw [coeff_hermite_of_lt (Nat.lt_of_not_ge hkn), Finset.sum_eq_zero]
    exact fun j _ ↦ ite_eq_right (fun hk ↦ by omega)

/-- Explicit binomial–double-factorial polynomial sum for the real probabilists' Hermite
polynomial `TauCeti.hermiteℝ n` in `ℝ[X]`. -/
theorem hermiteℝ_eq_sum (n : ℕ) :
    TauCeti.hermiteℝ n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℝ) ^ j * (n.choose (2 * j) : ℝ) * ((2 * j - 1)‼ : ℝ)) * X ^ (n - 2 * j) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [TauCeti.eval_hermiteℝ, hermite_eq_sum n, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, eval_mul, eval_C, eval_pow, eval_X]
  simp

/-! ### Section 2: Symmetry and Strict Interlacing of Physicists' Hermite Zeros -/

/-- Reflection symmetry of ordered physicists' Hermite zeros:
`hermiteZero n (Fin.rev k) = -hermiteZero n k`. -/
theorem hermiteZero_rev (n : ℕ) (k : Fin n) :
    hermiteZero n (Fin.rev k) = -hermiteZero n k := by
  have hf_mem :
      ∀ j : Fin n, -hermiteZero n (Fin.rev j) ∈ (physicistsHermiteR n).roots.toFinset := by
    intro j
    rw [Multiset.mem_toFinset, mem_roots (physicistsHermiteR_ne_zero n), IsRoot.def,
      eval_physicistsHermiteR, physicistsHermite_aeval_neg, ← eval_physicistsHermiteR,
      eval_hermiteZero, mul_zero]
  have hf_mono : StrictMono (fun j : Fin n ↦ -hermiteZero n (Fin.rev j)) := fun i j hij ↦
    neg_lt_neg (strictMono_hermiteZero n (Fin.rev_lt_rev.mpr hij))
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_physicistsHermiteR n)
    hf_mem hf_mono
  have hk := congrFun huniq (Fin.rev k)
  simpa [hermiteZero_def, Fin.rev_rev] using hk.symm

/-- For every odd degree `2 * k + 1`, the middle physicists' Hermite zero vanishes:
`hermiteZero (2 * k + 1) ⟨k, _⟩ = 0`. -/
theorem hermiteZero_mid_odd (k : ℕ) :
    hermiteZero (2 * k + 1) ⟨k, by omega⟩ = 0 := by
  have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  have h := hermiteZero_rev (2 * k + 1) ⟨k, by omega⟩
  rw [hrev] at h
  linarith

private lemma hasDerivAt_hermite_rodrigues' (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t)
      (-Real.exp (-x ^ 2) * (physicistsHermiteR (n + 1)).eval x) x := by
  refine ((by simpa using (hasDerivAt_pow 2 x).fun_neg : HasDerivAt (fun t : ℝ ↦ -t ^ 2)
    (-(2 * x)) x).exp.mul ((physicistsHermiteR n).hasDerivAt x)).congr_deriv ?_
  have hs := congrArg (eval x ∘ Polynomial.map (Int.castRingHom ℝ))
    (physicistsHermite_succ_eq_two_mul_X_sub_derivative n)
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
    map_X, ← derivative_map, eval_sub, eval_mul, eval_ofNat, eval_X,
    ← physicistsHermiteR_def] at hs
  linear_combination Real.exp (-x ^ 2) * hs

private lemma tendsto_hermite_rodrigues_atTop' (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) atTop (𝓝 0) := by
  have hpow : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-t ^ 2)) atTop (𝓝 0) := fun k ↦
    squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ (k : ℝ) * Real.exp (-(1 : ℝ) * t)) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) k),
        abs_of_pos (Real.exp_pos _), Real.rpow_natCast, neg_one_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (pow_nonneg (by linarith) k))
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 zero_lt_one)
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) = fun t : ℝ ↦
        ∑ k ∈ range (n + 1), (physicistsHermiteR n).coeff k * (t ^ k * Real.exp (-t ^ 2)) by
      ext t; rw [eval_eq_sum_range' (n := n + 1) (by simp), mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring,
    show (0 : ℝ) = ∑ _k ∈ range (n + 1), (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun k _ ↦ by simpa using (hpow k).const_mul _

private lemma tendsto_hermite_rodrigues_atBot' (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) atBot (𝓝 0) := by
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) =
      fun t : ℝ ↦ (-1 : ℝ) ^ n * (Real.exp (-(-t) ^ 2) * (physicistsHermiteR n).eval (-t)) by
    ext t; rw [neg_sq, eval_physicistsHermiteR, eval_physicistsHermiteR,
      physicistsHermite_aeval_neg, ← mul_assoc, mul_comm ((-1 : ℝ) ^ n), mul_assoc,
      ← mul_assoc ((-1 : ℝ) ^ n), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]]
  simpa using ((tendsto_hermite_rodrigues_atTop' n).comp tendsto_neg_atBot_atTop).const_mul _

private lemma exists_hasDerivAt_eq_zero_Ioi_of_continuous' {f f' : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (ha0 : f a = 0) (htop : Tendsto f atTop (𝓝 0))
    (hdiff : ∀ x > a, HasDerivAt f (f' x) x) : ∃ c > a, f' c = 0 := by
  have hpos : ∀ (g g' : ℝ → ℝ) (x₀ : ℝ), Continuous g → g a = 0 → Tendsto g atTop (𝓝 0) →
      (∀ x > a, HasDerivAt g (g' x) x) → a < x₀ → 0 < g x₀ → ∃ c > a, g' c = 0 :=
    fun g g' x₀ hg hga hgtop hgdiff hx₀a hgt ↦ by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hgtop.eventually (gt_mem_nhds hgt))
      set b := max M (x₀ + 1); have hxb : x₀ < b := by linarith [le_max_right M (x₀ + 1)]
      obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hx₀a.trans hxb).le) hg.continuousOn
      have hcge : g x₀ ≤ g c := hcmax ⟨hx₀a.le, hxb.le⟩
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 (fun h ↦ by linarith [h ▸ hcge]),
         lt_of_le_of_ne hcIcc.2 (fun h ↦ by linarith [h ▸ hcge, hM b (le_max_left M (x₀ + 1))])⟩
      exact ⟨c, hcIoo.1,
        (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hgdiff c hcIoo.1)⟩
  by_cases hzero : ∀ x > a, f x = 0
  · exact ⟨a + 1, by linarith, (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun x hx ↦ hzero x hx))⟩
  · push Not at hzero; obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hc, hfc⟩ := hpos (fun x ↦ -f x) (fun x ↦ -f' x) x₀ hf.neg (by simp [ha0])
        (by simpa using htop.neg) (fun x hx ↦ (hdiff x hx).fun_neg) hx₀a (neg_pos.mpr hneg)
      exact ⟨c, hc, neg_eq_zero.mp hfc⟩
    · exact hpos f f' x₀ hf ha0 htop hdiff hx₀a hgt

/-- **Strict interlacing of physicists' Hermite zeros**: for every `n : ℕ` and `k : Fin n`,
`hermiteZero (n + 1) k.castSucc < hermiteZero n k < hermiteZero (n + 1) k.succ`. -/
theorem hermiteZero_interlace (n : ℕ) (k : Fin n) :
    hermiteZero (n + 1) k.castSucc < hermiteZero n k ∧
      hermiteZero n k < hermiteZero (n + 1) k.succ := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let r : Fin (m + 1) → ℝ := hermiteZero (m + 1)
    let F : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) * (physicistsHermiteR (m + 1)).eval t
    let F' : ℝ → ℝ := fun t ↦ -Real.exp (-t ^ 2) * (physicistsHermiteR (m + 2)).eval t
    have hF_diff : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_hermite_rodrigues' (m + 1)
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun t ↦ (hF_diff t).continuousAt
    have hF_root : ∀ i, F (r i) = 0 := fun i ↦ by simp only [F, r, eval_hermiteZero, mul_zero]
    have hroot' : ∀ {c}, F' c = 0 → (physicistsHermiteR (m + 2)).eval c = 0 :=
      fun hc ↦ (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
    obtain ⟨dl, hdl_gt, hdl_F⟩ := exists_hasDerivAt_eq_zero_Ioi_of_continuous' (a := -r 0)
      (hF_cont.comp continuous_neg) (by simpa using hF_root 0)
      ((tendsto_hermite_rodrigues_atBot' (m + 1)).comp tendsto_neg_atTop_atBot) (fun t _ ↦ by
        simpa [Function.comp_def] using (hF_diff (-t)).comp t (hasDerivAt_id t).fun_neg)
    have hmid : ∀ i : Fin m, ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ),
        (physicistsHermiteR (m + 2)).eval c = 0 := fun i ↦ by
      obtain ⟨c, hcIoo, hFc⟩ := exists_hasDerivAt_eq_zero
        (strictMono_hermiteZero (m + 1) i.castSucc_lt_succ)
        hF_cont.continuousOn ((hF_root i.castSucc).trans (hF_root i.succ).symm)
        (fun t _ ↦ hF_diff t)
      exact ⟨c, hcIoo, hroot' hFc⟩
    choose cm hcm_Ioo hcm_root using hmid
    obtain ⟨cr, hcr_gt, hcr_F⟩ := exists_hasDerivAt_eq_zero_Ioi_of_continuous' hF_cont
      (hF_root (Fin.last m)) (tendsto_hermite_rodrigues_atTop' (m + 1)) (fun t _ ↦ hF_diff t)
    let s : Fin (m + 2) → ℝ := Fin.cons (-dl) (Fin.snoc cm cr)
    have hs_left : ∀ j : Fin (m + 1), s j.castSucc < r j := fun j ↦
      Fin.cases (by simpa [s] using neg_lt.mp hdl_gt)
        (fun i ↦ by rw [← Fin.succ_castSucc]; simpa [s] using (hcm_Ioo i).2) j
    have hs_right : ∀ j : Fin (m + 1), r j < s j.succ := fun j ↦
      Fin.lastCases (by simpa [s] using hcr_gt)
        (fun i ↦ by simpa [s] using (hcm_Ioo i).1) j
    have hs_mono : StrictMono s :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ lt_trans (hs_left j) (hs_right j)
    have hs_mem : ∀ j : Fin (m + 2), s j ∈ (physicistsHermiteR (m + 2)).roots.toFinset := fun j ↦ by
      rw [Multiset.mem_toFinset, mem_roots (physicistsHermiteR_ne_zero (m + 2)), IsRoot.def]
      exact Fin.cases (by simpa [s] using hroot' (neg_eq_zero.mp hdl_F))
        (Fin.lastCases (by simpa [s] using hroot' hcr_F) (fun i ↦ by simpa [s] using hcm_root i)) j
    have hs_eq : ∀ j : Fin (m + 2), s j = hermiteZero (m + 2) j := fun j ↦ by
      rw [hermiteZero_def]
      exact congrFun
        (Finset.orderEmbOfFin_unique (card_roots_toFinset_physicistsHermiteR (m + 2))
          hs_mem hs_mono) j
    exact ⟨hs_eq k.castSucc ▸ hs_left k, hs_eq k.succ ▸ hs_right k⟩

/-! ### Section 3: Real Splitting, Separability, and Ordered Probabilists' Hermite Zeros -/

/-- Exact natural degree of the real probabilists' Hermite polynomial `TauCeti.hermiteℝ n`. -/
@[simp]
theorem natDegree_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteℝ n)

/-- Every real probabilists' Hermite polynomial `TauCeti.hermiteℝ n` is nonzero. -/
theorem hermiteℝ_ne_zero (n : ℕ) : TauCeti.hermiteℝ n ≠ 0 :=
  (TauCeti.hermiteℝ n).degree_ne_bot.mp (by simp)

/-- Pointwise rescaling bridge from physicists' to probabilists' real Hermite polynomials:
`Hₙ(x) = (√2)ⁿ · Heₙ(√2 · x)`. -/
theorem eval_physicistsHermiteR_eq_eval_hermiteℝ (n : ℕ) (x : ℝ) :
    (physicistsHermiteR n).eval x =
      (Real.sqrt 2) ^ n * (TauCeti.hermiteℝ n).eval (Real.sqrt 2 * x) := by
  rw [eval_physicistsHermiteR, aeval_physicistsHermite_eq_hermite_real, TauCeti.eval_hermiteℝ]

/-- Inverse pointwise rescaling bridge from probabilists' to physicists' real Hermite polynomials:
`Heₙ(x) = (√2)⁻ⁿ · Hₙ(x / √2)`. -/
theorem eval_hermiteℝ_eq_eval_physicistsHermiteR (n : ℕ) (x : ℝ) :
    (TauCeti.hermiteℝ n).eval x =
      (Real.sqrt 2)⁻¹ ^ n * (physicistsHermiteR n).eval (x / Real.sqrt 2) := by
  rw [TauCeti.eval_hermiteℝ, aeval_hermite_eq_physicistsHermite_real, eval_physicistsHermiteR]

private lemma hermiteℝ_splits_data (n : ℕ) :
    (TauCeti.hermiteℝ n).Splits ∧ (TauCeti.hermiteℝ n).roots.Nodup ∧
      (TauCeti.hermiteℝ n).roots.toFinset.card = n := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let r : Fin n → ℝ := fun k ↦ Real.sqrt 2 * hermiteZero n k
  have hr_inj : Function.Injective r :=
    ((strictMono_hermiteZero n).const_mul hs2).injective
  have hr_root : ∀ k : Fin n, (TauCeti.hermiteℝ n).eval (r k) = 0 := fun k ↦ by
    have h := eval_physicistsHermiteR_eq_eval_hermiteℝ n (hermiteZero n k)
    rw [eval_hermiteZero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n hs2.ne')
  have hsub : univ.image r ⊆ (TauCeti.hermiteℝ n).roots.toFinset := fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots (hermiteℝ_ne_zero n), IsRoot.def]
    exact hr_root k
  have hcard_img : (univ.image r).card = n := by rw [card_image_of_injective _ hr_inj, card_fin]
  have hle1 : n ≤ (TauCeti.hermiteℝ n).roots.toFinset.card :=
    hcard_img.symm.trans_le (card_le_card hsub)
  have hle3 : (TauCeti.hermiteℝ n).roots.card ≤ n := by
    simpa [natDegree_hermiteℝ n] using card_roots' (TauCeti.hermiteℝ n)
  have hcard_fin : (TauCeti.hermiteℝ n).roots.toFinset.card = n :=
    le_antisymm ((Multiset.toFinset_card_le _).trans hle3) hle1
  have hcard_roots : (TauCeti.hermiteℝ n).roots.card = n :=
    le_antisymm hle3 (hle1.trans (Multiset.toFinset_card_le _))
  exact ⟨splits_iff_card_roots.mpr (by rw [hcard_roots, natDegree_hermiteℝ]),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm), hcard_fin⟩

/-- Every real probabilists' Hermite polynomial `TauCeti.hermiteℝ n` splits over `ℝ`. -/
theorem splits_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).Splits :=
  (hermiteℝ_splits_data n).1

/-- All real roots of `TauCeti.hermiteℝ n` are simple (no duplicates). -/
theorem nodup_roots_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).roots.Nodup :=
  (hermiteℝ_splits_data n).2.1

/-- Every real probabilists' Hermite polynomial `TauCeti.hermiteℝ n` is separable over `ℝ`. -/
theorem separable_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).Separable :=
  (nodup_roots_iff_of_splits (hermiteℝ_ne_zero n) (splits_hermiteℝ n)).mp
    (nodup_roots_hermiteℝ n)

/-- The distinct real root set of `TauCeti.hermiteℝ n` has cardinality `n`. -/
theorem card_roots_toFinset_hermiteℝ (n : ℕ) :
    (TauCeti.hermiteℝ n).roots.toFinset.card = n :=
  (hermiteℝ_splits_data n).2.2

/-- Every complex root of `(TauCeti.hermiteℝ n).map Complex.ofRealHom` is real (`z.im = 0`). -/
theorem im_eq_zero_of_eval_map_hermiteℝ_eq_zero (n : ℕ) {z : ℂ}
    (hz : ((TauCeti.hermiteℝ n).map Complex.ofRealHom).eval z = 0) : z.im = 0 := by
  have hfac := congrArg (eval z ∘ Polynomial.map Complex.ofRealHom)
    (splits_hermiteℝ n).eq_prod_roots
  simp only [Function.comp_apply, hz, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_multiset_prod, Multiset.map_map, eval_mul, eval_C, eval_multiset_prod] at hfac
  have hlc : (Complex.ofRealHom (TauCeti.hermiteℝ n).leadingCoeff : ℂ) ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr (hermiteℝ_ne_zero n)
  have hprod0 := (mul_eq_zero.mp hfac.symm).resolve_left hlc
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
    Complex.ofRealHom_eq_coe] at ha
  rw [sub_eq_zero.mp ha, Complex.ofReal_im]

/-- The `k`-th smallest real zero of the probabilists' Hermite polynomial `TauCeti.hermiteℝ n`,
ordered strictly increasingly. -/
def probabilistsHermiteZero (n : ℕ) (k : Fin n) : ℝ :=
  (TauCeti.hermiteℝ n).roots.toFinset.orderEmbOfFin (card_roots_toFinset_hermiteℝ n) k

/-- Definitional characterization of `probabilistsHermiteZero`. -/
theorem probabilistsHermiteZero_def (n : ℕ) (k : Fin n) :
    probabilistsHermiteZero n k =
      (TauCeti.hermiteℝ n).roots.toFinset.orderEmbOfFin (card_roots_toFinset_hermiteℝ n) k := rfl

/-- Exact rescaling identity relating probabilists' and physicists' Hermite zeros:
`probabilistsHermiteZero n k = √2 * hermiteZero n k`. -/
theorem probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero (n : ℕ) (k : Fin n) :
    probabilistsHermiteZero n k = Real.sqrt 2 * hermiteZero n k := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hf_mem : ∀ j : Fin n,
      Real.sqrt 2 * hermiteZero n j ∈ (TauCeti.hermiteℝ n).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (hermiteℝ_ne_zero n), IsRoot.def]
    have h := eval_physicistsHermiteR_eq_eval_hermiteℝ n (hermiteZero n j)
    rw [eval_hermiteZero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n hs2.ne')
  have hf_mono : StrictMono (fun j : Fin n ↦ Real.sqrt 2 * hermiteZero n j) :=
    (strictMono_hermiteZero n).const_mul hs2
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_hermiteℝ n) hf_mem hf_mono
  rw [probabilistsHermiteZero_def]
  exact (congrFun huniq k).symm

/-- The probabilists' Hermite zeros `probabilistsHermiteZero n` are strictly increasing in
`k : Fin n`. -/
theorem strictMono_probabilistsHermiteZero (n : ℕ) :
    StrictMono (probabilistsHermiteZero n) :=
  ((TauCeti.hermiteℝ n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_hermiteℝ n)).strictMono

/-- Every `probabilistsHermiteZero n k` is a root of `TauCeti.hermiteℝ n`. -/
theorem eval_probabilistsHermiteZero (n : ℕ) (k : Fin n) :
    (TauCeti.hermiteℝ n).eval (probabilistsHermiteZero n k) = 0 :=
  (mem_roots (hermiteℝ_ne_zero n)).mp
    (Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ (card_roots_toFinset_hermiteℝ n) k))

/-- Every `probabilistsHermiteZero n k` is a root of `Polynomial.hermite n` in `ℝ`. -/
@[simp]
theorem aeval_probabilistsHermiteZero (n : ℕ) (k : Fin n) :
    aeval (probabilistsHermiteZero n k) (hermite n) = 0 := by
  simpa only [TauCeti.eval_hermiteℝ] using eval_probabilistsHermiteZero n k

/-- Membership in `(TauCeti.hermiteℝ n).roots` is equivalent to being `probabilistsHermiteZero n k`
for some `k : Fin n`. -/
theorem mem_roots_hermiteℝ_iff_exists_probabilistsHermiteZero (n : ℕ) {x : ℝ} :
    x ∈ (TauCeti.hermiteℝ n).roots ↔ ∃ k : Fin n, probabilistsHermiteZero n k = x :=
  ⟨fun hx ↦ by
      have h : x ∈ (↑(TauCeti.hermiteℝ n).roots.toFinset : Set ℝ) :=
        mem_coe.mpr (Multiset.mem_toFinset.mpr hx)
      rwa [← range_orderEmbOfFin _ (card_roots_toFinset_hermiteℝ n)] at h,
    fun ⟨k, hk⟩ ↦ hk ▸ Multiset.mem_toFinset.mp
      (orderEmbOfFin_mem _ (card_roots_toFinset_hermiteℝ n) k)⟩

/-- Reflection symmetry of ordered probabilists' Hermite zeros:
`probabilistsHermiteZero n (Fin.rev k) = -probabilistsHermiteZero n k`. -/
theorem probabilistsHermiteZero_rev (n : ℕ) (k : Fin n) :
    probabilistsHermiteZero n (Fin.rev k) = -probabilistsHermiteZero n k := by
  rw [probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero,
    probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero, hermiteZero_rev, mul_neg]

/-- For every odd degree `2 * k + 1`, the middle probabilists' Hermite zero vanishes:
`probabilistsHermiteZero (2 * k + 1) ⟨k, _⟩ = 0`. -/
theorem probabilistsHermiteZero_mid_odd (k : ℕ) :
    probabilistsHermiteZero (2 * k + 1) ⟨k, by omega⟩ = 0 := by
  rw [probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero, hermiteZero_mid_odd, mul_zero]

/-- For even degree `2 * k`, every upper-half zero (`k ≤ j.val`) is strictly positive. -/
theorem probabilistsHermiteZero_pos_of_two_mul (k : ℕ) (j : Fin (2 * k)) (hj : k ≤ j.val) :
    0 < probabilistsHermiteZero (2 * k) j := by
  have hlt : Fin.rev j < j := by
    change (Fin.rev j).val < j.val
    simp only [Fin.val_rev]
    omega
  have hsym := strictMono_probabilistsHermiteZero (2 * k) hlt
  rw [probabilistsHermiteZero_rev] at hsym
  linarith

/-- For odd degree `2 * k + 1`, every strictly upper-half zero (`k < j.val`) is strictly
positive. -/
theorem probabilistsHermiteZero_pos_of_two_mul_add_one (k : ℕ) (j : Fin (2 * k + 1))
    (hj : k < j.val) : 0 < probabilistsHermiteZero (2 * k + 1) j := by
  have hlt : (⟨k, by omega⟩ : Fin (2 * k + 1)) < j := hj
  simpa [probabilistsHermiteZero_mid_odd k] using
    strictMono_probabilistsHermiteZero (2 * k + 1) hlt

/-- **Strict interlacing of probabilists' Hermite zeros**: for every `n : ℕ` and `k : Fin n`,
`probabilistsHermiteZero (n + 1) k.castSucc < probabilistsHermiteZero n k <
  probabilistsHermiteZero (n + 1) k.succ`. -/
theorem probabilistsHermiteZero_interlace (n : ℕ) (k : Fin n) :
    probabilistsHermiteZero (n + 1) k.castSucc < probabilistsHermiteZero n k ∧
      probabilistsHermiteZero n k < probabilistsHermiteZero (n + 1) k.succ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  simp_rw [probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero]
  exact ⟨mul_lt_mul_of_pos_left (hermiteZero_interlace n k).1 hs2,
    mul_lt_mul_of_pos_left (hermiteZero_interlace n k).2 hs2⟩

/-! ### Section 4: Largest Probabilists' Hermite Zero and Exact Low-Degree Witnesses -/

/-- The largest real zero of the probabilists' Hermite polynomial `TauCeti.hermiteℝ n` for
`0 < n`. -/
def probabilistsHermiteLargestZero (n : ℕ) (hn : 0 < n) : ℝ :=
  probabilistsHermiteZero n ⟨n - 1, Nat.sub_lt hn one_pos⟩

/-- Definitional characterization of `probabilistsHermiteLargestZero`. -/
theorem probabilistsHermiteLargestZero_def (n : ℕ) (hn : 0 < n) :
    probabilistsHermiteLargestZero n hn =
      probabilistsHermiteZero n ⟨n - 1, Nat.sub_lt hn one_pos⟩ := rfl

/-- `probabilistsHermiteLargestZero n hn` is a root of `TauCeti.hermiteℝ n`. -/
theorem eval_probabilistsHermiteLargestZero {n : ℕ} (hn : 0 < n) :
    (TauCeti.hermiteℝ n).eval (probabilistsHermiteLargestZero n hn) = 0 :=
  eval_probabilistsHermiteZero n ⟨n - 1, Nat.sub_lt hn one_pos⟩

/-- `probabilistsHermiteLargestZero n hn` is a root of `Polynomial.hermite n` in `ℝ`. -/
@[simp]
theorem aeval_probabilistsHermiteLargestZero {n : ℕ} (hn : 0 < n) :
    aeval (probabilistsHermiteLargestZero n hn) (hermite n) = 0 :=
  aeval_probabilistsHermiteZero n ⟨n - 1, Nat.sub_lt hn one_pos⟩

/-- Strict monotonicity of the largest probabilists' Hermite zero with respect to degree:
`probabilistsHermiteLargestZero n hn < probabilistsHermiteLargestZero (n + 1) (Nat.succ_pos n)`. -/
theorem probabilistsHermiteLargestZero_lt_succ {n : ℕ} (hn : 0 < n) :
    probabilistsHermiteLargestZero n hn <
      probabilistsHermiteLargestZero (n + 1) (Nat.succ_pos n) := by
  have hinter := (probabilistsHermiteZero_interlace n ⟨n - 1, Nat.sub_lt hn one_pos⟩).2
  have hidx : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n).succ =
      ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) one_pos⟩ := by
    ext; simp; omega
  simpa [probabilistsHermiteLargestZero_def, hidx] using hinter

/-- Upper extremity: every zero of `TauCeti.hermiteℝ n` is bounded above by
`probabilistsHermiteLargestZero n hn`. -/
theorem probabilistsHermiteZero_le_largest {n : ℕ} (hn : 0 < n) (k : Fin n) :
    probabilistsHermiteZero n k ≤ probabilistsHermiteLargestZero n hn := by
  rw [probabilistsHermiteLargestZero_def]
  exact (strictMono_probabilistsHermiteZero n).monotone (show k.val ≤ n - 1 by omega)

/-- Uniform magnitude bound: every zero of `TauCeti.hermiteℝ n` satisfies
`|probabilistsHermiteZero n k| ≤ probabilistsHermiteLargestZero n hn`. -/
theorem abs_probabilistsHermiteZero_le_largest {n : ℕ} (hn : 0 < n) (k : Fin n) :
    |probabilistsHermiteZero n k| ≤ probabilistsHermiteLargestZero n hn := by
  refine abs_le.mpr ⟨?_, probabilistsHermiteZero_le_largest hn k⟩
  have hrev := probabilistsHermiteZero_le_largest hn (Fin.rev k)
  rw [probabilistsHermiteZero_rev] at hrev
  linarith

/-- Boundary witness at `n = 0`: `TauCeti.hermiteℝ 0` has empty root multiset. -/
theorem roots_hermiteℝ_zero : (TauCeti.hermiteℝ 0).roots = 0 := by
  have hcard : (TauCeti.hermiteℝ 0).roots.card = 0 := by
    have hle := card_roots' (TauCeti.hermiteℝ 0)
    rw [natDegree_hermiteℝ] at hle
    exact Nat.eq_zero_of_le_zero hle
  exact Multiset.card_eq_zero.mp hcard

/-- Low-degree witness at `n = 1`: the unique zero of `He₁(X) = X` is `0`. -/
theorem probabilistsHermiteZero_one : probabilistsHermiteZero 1 0 = 0 :=
  probabilistsHermiteZero_mid_odd 0

/-- Low-degree witness at `n = 2`: the ordered zeros of `He₂(X) = X² - 1` are `-1` and `1`. -/
theorem probabilistsHermiteZero_two :
    probabilistsHermiteZero 2 0 = -1 ∧ probabilistsHermiteZero 2 1 = 1 := by
  have hev : ∀ x : ℝ, (TauCeti.hermiteℝ 2).eval x = x ^ 2 - 1 := fun x ↦ by
    rw [hermiteℝ_eq_sum 2]
    simp [Finset.sum_range_succ, Nat.doubleFactorial]
    ring
  let f : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -1 else 1
  have hf_mem : ∀ i : Fin 2, f i ∈ (TauCeti.hermiteℝ 2).roots.toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, mem_roots (hermiteℝ_ne_zero 2), IsRoot.def, hev]
    fin_cases i <;> norm_num [f]
  have hf_mono : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_hermiteℝ 2) hf_mem hf_mono
  exact ⟨by simpa [probabilistsHermiteZero_def, f] using (congrFun huniq 0).symm,
    by simpa [probabilistsHermiteZero_def, f] using (congrFun huniq 1).symm⟩

/-- Low-degree witness at `n = 3`: the ordered zeros of `He₃(X) = X³ - 3X` are `-√3`, `0`,
and `√3`. -/
theorem probabilistsHermiteZero_three :
    probabilistsHermiteZero 3 0 = -Real.sqrt 3 ∧
      probabilistsHermiteZero 3 1 = 0 ∧
      probabilistsHermiteZero 3 2 = Real.sqrt 3 := by
  have hev : ∀ x : ℝ, (TauCeti.hermiteℝ 3).eval x = x ^ 3 - 3 * x := fun x ↦ by
    rw [hermiteℝ_eq_sum 3]
    simp [Finset.sum_range_succ, Nat.doubleFactorial]
    ring
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let f : Fin 3 → ℝ :=
    fun i ↦ if i.val = 0 then -Real.sqrt 3 else if i.val = 1 then 0 else Real.sqrt 3
  have hf_mem : ∀ i : Fin 3, f i ∈ (TauCeti.hermiteℝ 3).roots.toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, mem_roots (hermiteℝ_ne_zero 3), IsRoot.def, hev]
    fin_cases i <;> simp only [f, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    · nlinarith [hsq3]
    · norm_num
    · nlinarith [hsq3]
  have hf_mono : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_hermiteℝ 3) hf_mem hf_mono
  exact ⟨by simpa [probabilistsHermiteZero_def, f] using (congrFun huniq 0).symm,
    by simpa [probabilistsHermiteZero_def, f] using (congrFun huniq 1).symm,
    by simpa [probabilistsHermiteZero_def, f] using (congrFun huniq 2).symm⟩

end Polynomial
