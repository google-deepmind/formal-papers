module

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Schweighofer's Logarithmic Linear Functional and Pullback Law

This module defines Schweighofer's logarithmic linear functional `MvPolynomial.schweighoferLForm`
on multivariate real polynomials and establishes its fundamental algebraic properties over standard
Lean axioms:

1. **Logarithmic $L$-form (`MvPolynomial.schweighoferLForm`)**: linear functional on
   `MvPolynomial σ ℝ` defined via the formal power series logarithm `-MvPowerSeries.formalLog` of
   the normalized reflected polynomial `p(0)⁻¹ p(-X)` weighted by `|α| / multinomial(α)` on
   nonconstant monomials and `p.totalDegree` at `1`, together with scaling invariance
   (`schweighoferLForm_C_mul`).
2. **Closed-form degree-`≤ 3` evaluations**: explicit coefficient formulas for
   `schweighoferLForm p` on `X i`, `X i ^ 2`, `X i ^ 3`, `X i * X j`, `X i ^ 2 * X j`, and
   `X i * X j * X k` when `eval 0 p = 1`.
3. **Adjoint linear pullback law (`schweighoferLForm_aeval_linear`)**: compatibility of
   `schweighoferLForm` with arbitrary linear coordinate pullbacks `X i ↦ ∑ j, M i j * X j` and
   their transpose maps `X j ↦ ∑ i, M i j * X i`, proved via univariate slices of
   `MvPowerSeries.subst_formalLog`, the multinomial theorem, and `MvPolynomial.funext`.

## Main declarations

* `MvPolynomial.schweighoferLForm`, `MvPolynomial.coeff_neg_formalLog_eq_schweighoferLForm`,
  `MvPolynomial.schweighoferLForm_C_mul`.
* `MvPolynomial.schweighoferLForm_X`, `MvPolynomial.schweighoferLForm_X_sq`,
  `MvPolynomial.schweighoferLForm_X_cube`, `MvPolynomial.schweighoferLForm_X_mul_X`,
  `MvPolynomial.schweighoferLForm_X_sq_mul_X`, `MvPolynomial.schweighoferLForm_X_mul_X_mul_X`.
* `MvPolynomial.schweighoferLForm_aeval_linear_monomial`,
  `MvPolynomial.schweighoferLForm_aeval_linear`.

## References

* Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining spectrahedral
  relaxations of Eulerian rigidly convex sets*, arXiv:2507.18434 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Logarithmic $L$-Form via Formal Power Series Logarithm -/

section LForm

variable {σ : Type*}

private noncomputable def normalizedReflectedPoly (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  1 + C (eval 0 p)⁻¹ * (aeval (fun i ↦ -X i) p - C (eval 0 p))

private noncomputable def normalizedReflectedSeries (p : MvPolynomial σ ℝ) :
    MvPowerSeries σ ℝ :=
  ((normalizedReflectedPoly p : MvPolynomial σ ℝ) : MvPowerSeries σ ℝ)

private lemma normalizedReflectedPoly_of_eval_zero_ne_zero {p : MvPolynomial σ ℝ}
    (hp0 : eval 0 p ≠ 0) :
    normalizedReflectedPoly p = C (eval 0 p)⁻¹ * aeval (fun i ↦ -X i) p := by
  dsimp [normalizedReflectedPoly]
  rw [mul_sub, ← map_mul, inv_mul_cancel₀ hp0, map_one]
  ring

private noncomputable def schweighoferMonomialWeight (p : MvPolynomial σ ℝ)
    (α : σ →₀ ℕ) : ℝ :=
  if (α.sum fun _ k ↦ k) = 0 then (p.totalDegree : ℝ)
  else
    ((α.sum fun _ k ↦ k : ℕ) : ℝ) / (Nat.multinomial α.support α : ℝ) *
      MvPowerSeries.coeff α (-MvPowerSeries.formalLog (normalizedReflectedSeries p))

/-- Schweighofer's logarithmic linear functional `L_p : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` associated with
`p : MvPolynomial σ ℝ`, sending `1` to `p.totalDegree` and each nonconstant monomial `X^α`
(`α ≠ 0`) to `(|α| / multinomial(α)) * [X^α](-Log(p(0)⁻¹ p(-X)))` when `eval 0 p ≠ 0` (and `0`
when `eval 0 p = 0`). -/
noncomputable def schweighoferLForm (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun f :=
    ∑ α ∈ f.support,
      f.coeff α *
        if (α.sum fun _ k ↦ k) = 0 then (p.totalDegree : ℝ)
        else
          ((α.sum fun _ k ↦ k : ℕ) : ℝ) / (Nat.multinomial α.support α : ℝ) *
            MvPowerSeries.coeff α
              (-MvPowerSeries.formalLog
                (((1 + C (eval 0 p)⁻¹ * (aeval (fun i ↦ -X i) p - C (eval 0 p)) :
                  MvPolynomial σ ℝ) : MvPowerSeries σ ℝ)))
  map_add' f g := by
    classical
    change ∑ α ∈ (f + g).support, (f + g).coeff α * schweighoferMonomialWeight p α =
      (∑ α ∈ f.support, f.coeff α * schweighoferMonomialWeight p α) +
        ∑ α ∈ g.support, g.coeff α * schweighoferMonomialWeight p α
    let S := f.support ∪ g.support
    rw [Finset.sum_subset support_add fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul],
      Finset.sum_subset (Finset.subset_union_left : f.support ⊆ S)
        fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul],
      Finset.sum_subset (Finset.subset_union_right : g.support ⊆ S)
        fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hc : (f + g).coeff α = f.coeff α + g.coeff α := by simp
    rw [hc, add_mul]
  map_smul' r f := by
    classical
    change ∑ α ∈ (r • f).support, (r • f).coeff α * schweighoferMonomialWeight p α =
      r * ∑ α ∈ f.support, f.coeff α * schweighoferMonomialWeight p α
    rw [Finset.sum_subset support_smul fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- Definitional expansion of `MvPolynomial.schweighoferLForm` over monomial support. -/
theorem schweighoferLForm_def (p f : MvPolynomial σ ℝ) :
    schweighoferLForm p f =
      ∑ α ∈ f.support,
        f.coeff α *
          if (α.sum fun _ k ↦ k) = 0 then (p.totalDegree : ℝ)
          else
            ((α.sum fun _ k ↦ k : ℕ) : ℝ) / (Nat.multinomial α.support α : ℝ) *
              MvPowerSeries.coeff α
                (-MvPowerSeries.formalLog
                  (((1 + C (eval 0 p)⁻¹ * (aeval (fun i ↦ -X i) p - C (eval 0 p)) :
                    MvPolynomial σ ℝ) : MvPowerSeries σ ℝ))) := by rfl

private lemma finsupp_sum_pos_of_ne_zero {α : σ →₀ ℕ} (hα : α ≠ 0) :
    0 < (α.sum fun _ k ↦ k) := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hi)

/-- Evaluation of `MvPolynomial.schweighoferLForm` on a monomial `monomial α r`. -/
theorem schweighoferLForm_monomial (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) (r : ℝ) :
    schweighoferLForm p (monomial α r) =
      r *
        if (α.sum fun _ k ↦ k) = 0 then (p.totalDegree : ℝ)
        else
          ((α.sum fun _ k ↦ k : ℕ) : ℝ) / (Nat.multinomial α.support α : ℝ) *
            MvPowerSeries.coeff α
              (-MvPowerSeries.formalLog
                (((1 + C (eval 0 p)⁻¹ * (aeval (fun i ↦ -X i) p - C (eval 0 p)) :
                  MvPolynomial σ ℝ) : MvPowerSeries σ ℝ))) := by
  classical
  rw [schweighoferLForm_def]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [support_monomial, ite_eq_right hr, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

/-- Evaluating `schweighoferLForm p` at `1` recovers `(p.totalDegree : ℝ)`. -/
@[simp]
theorem schweighoferLForm_one (p : MvPolynomial σ ℝ) :
    schweighoferLForm p 1 = (p.totalDegree : ℝ) := by
  change schweighoferLForm p (monomial 0 1) = (p.totalDegree : ℝ)
  rw [schweighoferLForm_monomial, Finsupp.sum_zero_index, ite_eq_left rfl, one_mul]

/-- Evaluating `schweighoferLForm p` at a constant polynomial `C r` gives `r * p.totalDegree`. -/
@[simp]
theorem schweighoferLForm_C (p : MvPolynomial σ ℝ) (r : ℝ) :
    schweighoferLForm p (C r) = r * (p.totalDegree : ℝ) := by
  rw [C_eq_smul_one, map_smul, schweighoferLForm_one, smul_eq_mul]

/-- **Defining formal-logarithm identity**: for `eval 0 p ≠ 0` and any nonzero multi-index `α ≠ 0`,
the `α`-th coefficient of `-Log(p(0)⁻¹ p(-X))` equals
`(1 / |α|) * multinomial(α) * schweighoferLForm p (monomial α 1)`. -/
theorem coeff_neg_formalLog_eq_schweighoferLForm {p : MvPolynomial σ ℝ} (hp0 : eval 0 p ≠ 0)
    {α : σ →₀ ℕ} (hα : α ≠ 0) :
    MvPowerSeries.coeff α
        (-MvPowerSeries.formalLog
          (((C (eval 0 p)⁻¹ * aeval (fun i ↦ -X i) p : MvPolynomial σ ℝ) :
            MvPowerSeries σ ℝ))) =
      (1 / ((α.sum fun _ k ↦ k : ℕ) : ℝ)) * (Nat.multinomial α.support α : ℝ) *
        schweighoferLForm p (monomial α 1) := by
  have hsum_ne : (α.sum fun _ k ↦ k) ≠ 0 := (finsupp_sum_pos_of_ne_zero hα).ne'
  rw [schweighoferLForm_monomial, one_mul, ite_eq_right hsum_ne,
    ← normalizedReflectedPoly_of_eval_zero_ne_zero hp0]
  dsimp [normalizedReflectedPoly]
  have hdeg : (((α.sum fun _ k ↦ k : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hsum_ne
  have hmult : (Nat.multinomial α.support α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos α.support α).ne'
  field_simp [hdeg, hmult]

private lemma totalDegree_C_mul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) :
    (C c * p).totalDegree = p.totalDegree := by
  have hsup : (C c * p).support = p.support := by ext m; simp [mem_support_iff, coeff_C_mul, hc]
  simp [totalDegree, hsup]

/-- Scaling `p` by any nonzero constant `c ≠ 0` leaves `schweighoferLForm` unchanged. -/
theorem schweighoferLForm_C_mul {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) :
    schweighoferLForm (C c * p) = schweighoferLForm p := by
  ext α
  change schweighoferLForm (C c * p) (monomial α 1) = schweighoferLForm p (monomial α 1)
  rw [schweighoferLForm_monomial, schweighoferLForm_monomial, totalDegree_C_mul_of_ne_zero hc]
  congr 1; split_ifs with hα
  · rfl
  · congr 4
    by_cases hp0 : eval 0 p = 0
    · have hcp0 : eval 0 (C c * p) = 0 := by rw [map_mul, eval_C, hp0, mul_zero]
      rw [hp0, hcp0, inv_zero, map_zero, zero_mul, zero_mul]
    · have hcp0 : eval 0 (C c * p) ≠ 0 := by rw [map_mul, eval_C]; exact mul_ne_zero hc hp0
      have h1 := normalizedReflectedPoly_of_eval_zero_ne_zero hcp0
      have h2 := normalizedReflectedPoly_of_eval_zero_ne_zero hp0
      dsimp [normalizedReflectedPoly] at h1 h2
      rw [h1, h2, map_mul, eval_C, map_mul, aeval_C, algebraMap_eq, ← mul_assoc, ← map_mul]
      congr 2; field_simp [hc, hp0]

end LForm

/-! ### 2. Closed-Form Degree-`≤ 3` Evaluations -/

section LowDegree

variable {σ : Type*}

private lemma coeff_aeval_neg_X (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (aeval (fun i : σ ↦ -X i) p).coeff α = (-1 : ℝ) ^ (α.sum fun _ k ↦ k) * p.coeff α := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, coeff_sum]
  have hmon : ∀ β ∈ p.support,
      (aeval (fun i : σ ↦ -X i) (monomial β (p.coeff β))).coeff α =
        if β = α then (-1 : ℝ) ^ (α.sum fun _ k ↦ k) * p.coeff α else 0 := fun β _ ↦ by
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    have hprod : (∏ i ∈ β.support, (-X i : MvPolynomial σ ℝ) ^ β i) =
        C ((-1 : ℝ) ^ (β.sum fun _ k ↦ k)) * monomial β 1 := by
      have h1 : (∏ i ∈ β.support, (-X i : MvPolynomial σ ℝ) ^ β i) =
          (∏ i ∈ β.support, C ((-1 : ℝ) ^ β i)) * ∏ i ∈ β.support, X i ^ β i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [show (-X i : MvPolynomial σ ℝ) = C (-1 : ℝ) * X i by simp, mul_pow, map_pow]
      rw [h1, ← map_prod, Finset.prod_pow_eq_pow_sum, monomial_eq, map_one, one_mul]; rfl
    rw [hprod, ← mul_assoc, ← map_mul, mul_comm (p.coeff β), C_mul_monomial, mul_one,
      coeff_monomial]
    by_cases hβα : β = α
    · subst hβα; simp
    · simp [hβα, Ne.symm hβα]
  rw [Finset.sum_congr rfl hmon, Finset.sum_ite_eq']
  split_ifs with hα <;> [rfl; rw [notMem_support_iff.mp hα, mul_zero]]

private lemma coeff_pow_eq_zero_of_sum_lt {v : MvPowerSeries σ ℝ}
    (hv0 : MvPowerSeries.constantCoeff v = 0) :
    ∀ {d : ℕ} {α : σ →₀ ℕ}, (α.sum fun _ k ↦ k) < d → MvPowerSeries.coeff α (v ^ d) = 0
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | d + 1, α, hlt => by
    classical
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0, mul_zero]
    · have hpos := finsupp_sum_pos_of_ne_zero hx2
      have hsum : (x.1.sum fun _ k ↦ k) + (x.2.sum fun _ k ↦ k) = (α.sum fun _ k ↦ k) := by
        rw [← hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [coeff_pow_eq_zero_of_sum_lt hv0 (by omega), zero_mul]

private lemma coeff_neg_formalLog_of_sum_le_three {u : MvPowerSeries σ ℝ}
    (hu : MvPowerSeries.constantCoeff u = 1) {α : σ →₀ ℕ}
    (hdeg : (α.sum fun _ k ↦ k) ≤ 3) :
    MvPowerSeries.coeff α (-MvPowerSeries.formalLog u) =
      -MvPowerSeries.coeff α (u - 1) +
        (1 / 2 : ℝ) * MvPowerSeries.coeff α ((u - 1) ^ 2) -
        (1 / 3 : ℝ) * MvPowerSeries.coeff α ((u - 1) ^ 3) := by
  set v : MvPowerSeries σ ℝ := u - 1
  have hv0 : MvPowerSeries.constantCoeff v = 0 := by rw [map_sub, map_one, hu, sub_self]
  have hv_sub : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero hv0
  rw [map_neg, MvPowerSeries.formalLog_def, PowerSeries.coeff_subst hv_sub]
  have hsupp : Function.support
      (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.log ℝ) • MvPowerSeries.coeff α (v ^ d)) ⊆
      (Finset.range 4 : Set ℕ) := fun d hd ↦ by
    simp only [Function.mem_support, smul_eq_mul] at hd
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hd (by rw [coeff_pow_eq_zero_of_sum_lt hv0 (by omega), mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, PowerSeries.coeff_log,
    ↓reduceIte, Nat.succ_ne_zero, smul_eq_mul, zero_add, zero_mul, pow_one,
    Algebra.algebraMap_eq_smul_one]
  norm_num; ring

private lemma eq_single_one_of_sum_eq_one {x : σ →₀ ℕ} (hx : (x.sum fun _ k ↦ k) = 1) :
    ∃ i : σ, x = Finsupp.single i 1 := by
  classical
  have hne : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hxi_pos : 0 < x i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hxi_le : x i ≤ 1 := by
    have hle := Finset.single_le_sum (f := fun j ↦ x j) (fun _ _ ↦ Nat.zero_le _) hi
    change x i ≤ x.sum fun _ k ↦ k at hle; omega
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [show x j = 1 by omega]
  · rw [Finsupp.single_eq_of_ne hji]; by_contra hj0
    have hj_pos : 0 < x j := Nat.pos_of_ne_zero hj0
    have hpair : x i + x j ≤ (x.sum fun _ k ↦ k) := by
      rw [← Finset.sum_pair (Ne.symm hji)]
      exact Finset.sum_le_sum_of_subset (f := fun m ↦ x m)
        (Finset.insert_subset_iff.mpr
          ⟨hi, Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hj0)⟩)
    omega

private lemma coeff_deg2_sq {v : MvPowerSeries σ ℝ} (hv0 : MvPowerSeries.constantCoeff v = 0)
    {α : σ →₀ ℕ} (hdeg : (α.sum fun _ k ↦ k) = 2) :
    MvPowerSeries.coeff α (v ^ 2) =
      ∑ m ∈ α.support,
        MvPowerSeries.coeff (Finsupp.single m 1) v *
          MvPowerSeries.coeff (α - Finsupp.single m 1) v := by
  classical
  rw [sq, MvPowerSeries.coeff_mul]
  let emb : σ → (σ →₀ ℕ) × (σ →₀ ℕ) := fun m ↦ (Finsupp.single m 1, α - Finsupp.single m 1)
  have hmem : ∀ m ∈ α.support, emb m ∈ Finset.antidiagonal α := fun m hm ↦ by
    rw [Finset.mem_antidiagonal]; ext j; by_cases hjm : j = m
    · subst hjm; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      simp only [emb, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [emb, Finsupp.single_eq_of_ne hjm]
  have hinj : Set.InjOn emb α.support := fun m₁ _ m₂ _ heq ↦ by
    by_contra hne
    have hv := DFunLike.congr_fun (congrArg Prod.fst heq) m₁
    simp [emb, Finsupp.single_eq_of_ne hne] at hv
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hmem), Finset.sum_image hinj]
  intro x hx hnot; rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 = 0
  · rw [hx1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0, zero_mul]
  by_cases hx2 : x.2 = 0
  · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0, mul_zero]
  exfalso; apply hnot
  have h1 := finsupp_sum_pos_of_ne_zero hx1
  have h2 := finsupp_sum_pos_of_ne_zero hx2
  have hsum : (x.1.sum fun _ k ↦ k) + (x.2.sum fun _ k ↦ k) = 2 := by
    rw [← hdeg, ← hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  obtain ⟨m, hm⟩ := eq_single_one_of_sum_eq_one (x := x.1) (by omega)
  refine Finset.mem_image.mpr ⟨m, by rw [Finsupp.mem_support_iff, ← hx, hm]; simp,
    Prod.ext hm.symm (Finsupp.ext fun j ↦ ?_)⟩
  have hj := DFunLike.congr_fun hx j; rw [hm, add_apply] at hj; dsimp [emb]; omega

private lemma coeff_deg3_sq {v : MvPowerSeries σ ℝ} (hv0 : MvPowerSeries.constantCoeff v = 0)
    {α : σ →₀ ℕ} (hdeg : (α.sum fun _ k ↦ k) = 3) :
    MvPowerSeries.coeff α (v ^ 2) =
      2 * ∑ m ∈ α.support,
        MvPowerSeries.coeff (Finsupp.single m 1) v *
          MvPowerSeries.coeff (α - Finsupp.single m 1) v := by
  classical
  rw [sq, MvPowerSeries.coeff_mul]
  let eL : σ → (σ →₀ ℕ) × (σ →₀ ℕ) := fun m ↦ (Finsupp.single m 1, α - Finsupp.single m 1)
  let eR : σ → (σ →₀ ℕ) × (σ →₀ ℕ) := fun m ↦ (α - Finsupp.single m 1, Finsupp.single m 1)
  have hmemL : ∀ m ∈ α.support, eL m ∈ Finset.antidiagonal α := fun m hm ↦ by
    rw [Finset.mem_antidiagonal]; ext j; by_cases hjm : j = m
    · subst hjm; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      simp only [eL, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [eL, Finsupp.single_eq_of_ne hjm]
  have hmemR : ∀ m ∈ α.support, eR m ∈ Finset.antidiagonal α := fun m hm ↦ by
    rw [Finset.mem_antidiagonal, add_comm]; exact Finset.mem_antidiagonal.mp (hmemL m hm)
  have hinjL : Set.InjOn eL α.support := fun m₁ _ m₂ _ heq ↦ by
    by_contra hne; have hv := DFunLike.congr_fun (congrArg Prod.fst heq) m₁
    simp [eL, Finsupp.single_eq_of_ne hne] at hv
  have hinjR : Set.InjOn eR α.support := fun m₁ _ m₂ _ heq ↦ by
    by_contra hne; have hv := DFunLike.congr_fun (congrArg Prod.snd heq) m₁
    simp [eR, Finsupp.single_eq_of_ne hne] at hv
  have hdisj : Disjoint (α.support.image eL) (α.support.image eR) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp h2
    have h2_eq : α - Finsupp.single m₂ 1 = Finsupp.single m₁ 1 := congrArg Prod.fst heq
    have hsum2 := congrArg (fun z : σ →₀ ℕ ↦ z.sum fun _ k ↦ k)
      (Finset.mem_antidiagonal.mp (hmemR m₂ hm₂))
    dsimp [eR] at hsum2
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hdeg, h2_eq,
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum2
    omega
  rw [← Finset.sum_subset (Finset.union_subset (Finset.image_subset_iff.mpr hmemL)
    (Finset.image_subset_iff.mpr hmemR))]
  · rw [Finset.sum_union hdisj, Finset.sum_image hinjL, Finset.sum_image hinjR, two_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)
  · intro x hx hnot; rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 = 0
    · rw [hx1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0, zero_mul]
    by_cases hx2 : x.2 = 0
    · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0, mul_zero]
    exfalso; apply hnot
    have h1 := finsupp_sum_pos_of_ne_zero hx1
    have h2 := finsupp_sum_pos_of_ne_zero hx2
    have hsum : (x.1.sum fun _ k ↦ k) + (x.2.sum fun _ k ↦ k) = 3 := by
      rw [← hdeg, ← hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rcases (by omega : (x.1.sum fun _ k ↦ k) = 1 ∨ (x.2.sum fun _ k ↦ k) = 1) with hd1 | hd2
    · obtain ⟨m, hm⟩ := eq_single_one_of_sum_eq_one hd1
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,
        by rw [Finsupp.mem_support_iff, ← hx, hm]; simp, Prod.ext hm.symm (Finsupp.ext fun j ↦ ?_)⟩)
      have hj := DFunLike.congr_fun hx j; rw [hm, add_apply] at hj; dsimp [eL]; omega
    · obtain ⟨m, hm⟩ := eq_single_one_of_sum_eq_one hd2
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,
        by rw [Finsupp.mem_support_iff, ← hx, hm]; simp, Prod.ext (Finsupp.ext fun j ↦ ?_) hm.symm⟩)
      have hj := DFunLike.congr_fun hx j; rw [hm, add_apply] at hj; dsimp [eR]; omega

private lemma coeff_deg3_cube {v : MvPowerSeries σ ℝ} (hv0 : MvPowerSeries.constantCoeff v = 0)
    {α : σ →₀ ℕ} (hdeg : (α.sum fun _ k ↦ k) = 3) :
    MvPowerSeries.coeff α (v ^ 3) =
      ∑ m ∈ α.support,
        MvPowerSeries.coeff (α - Finsupp.single m 1) (v ^ 2) *
          MvPowerSeries.coeff (Finsupp.single m 1) v := by
  classical
  rw [show v ^ 3 = v ^ 2 * v by ring, MvPowerSeries.coeff_mul]
  let eR : σ → (σ →₀ ℕ) × (σ →₀ ℕ) := fun m ↦ (α - Finsupp.single m 1, Finsupp.single m 1)
  have hmemR : ∀ m ∈ α.support, eR m ∈ Finset.antidiagonal α := fun m hm ↦ by
    rw [Finset.mem_antidiagonal]; ext j; by_cases hjm : j = m
    · subst hjm; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      simp only [eR, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [eR, Finsupp.single_eq_of_ne hjm]
  have hinjR : Set.InjOn eR α.support := fun m₁ _ m₂ _ heq ↦ by
    by_contra hne; have hv := DFunLike.congr_fun (congrArg Prod.snd heq) m₁
    simp [eR, Finsupp.single_eq_of_ne hne] at hv
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hmemR), Finset.sum_image hinjR]
  intro x hx hnot; rw [Finset.mem_antidiagonal] at hx
  by_cases hx2 : x.2 = 0
  · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0, mul_zero]
  have h2 := finsupp_sum_pos_of_ne_zero hx2
  have hsum : (x.1.sum fun _ k ↦ k) + (x.2.sum fun _ k ↦ k) = 3 := by
    rw [← hdeg, ← hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  by_cases hx1_lt : (x.1.sum fun _ k ↦ k) < 2
  · rw [coeff_pow_eq_zero_of_sum_lt hv0 hx1_lt, zero_mul]
  exfalso; apply hnot
  obtain ⟨m, hm⟩ := eq_single_one_of_sum_eq_one (x := x.2) (by omega)
  refine Finset.mem_image.mpr ⟨m, by rw [Finsupp.mem_support_iff, ← hx, hm]; simp,
    Prod.ext (Finsupp.ext fun j ↦ ?_) hm.symm⟩
  have hj := DFunLike.congr_fun hx j; rw [hm, add_apply] at hj; dsimp [eR]; omega

private lemma normalizedReflected_eval_one {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1) :
    MvPowerSeries.constantCoeff (normalizedReflectedSeries p) = 1 ∧
      ∀ α : σ →₀ ℕ, α ≠ 0 →
        MvPowerSeries.coeff α (normalizedReflectedSeries p - 1) =
          (-1 : ℝ) ^ (α.sum fun _ k ↦ k) * p.coeff α := by
  classical
  have hnorm : normalizedReflectedSeries p =
      ((aeval (fun i : σ ↦ -X i) p : MvPolynomial σ ℝ) : MvPowerSeries σ ℝ) := by
    rw [normalizedReflectedSeries,
      normalizedReflectedPoly_of_eval_zero_ne_zero (hp0 ▸ one_ne_zero), hp0, inv_one, map_one,
      one_mul]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [hnorm, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      coeff_aeval_neg_X, Finsupp.sum_zero_index, pow_zero, one_mul, ← constantCoeff_eq,
      ← eval_zero, hp0]
  · rw [hnorm, map_sub, MvPolynomial.coeff_coe, coeff_aeval_neg_X,
      show MvPowerSeries.coeff α (1 : MvPowerSeries σ ℝ) = 0 by
        rw [MvPowerSeries.coeff_one, ite_eq_right hα], sub_zero]

private lemma schweighoferLForm_monomial_one_of_ne_zero {p : MvPolynomial σ ℝ} {α : σ →₀ ℕ}
    (hα : α ≠ 0) :
    schweighoferLForm p (monomial α 1) =
      ((α.sum fun _ k ↦ k : ℕ) : ℝ) / (Nat.multinomial α.support α : ℝ) *
        MvPowerSeries.coeff α (-MvPowerSeries.formalLog (normalizedReflectedSeries p)) := by
  rw [schweighoferLForm_monomial, one_mul,
    ite_eq_right (finsupp_sum_pos_of_ne_zero hα).ne']; rfl

private lemma support_pair_single [DecidableEq σ] {i j : σ} (hij : i ≠ j) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Finsupp.single i a + Finsupp.single j b).support = {i, j} := by
  ext m; simp only [Finsupp.mem_support_iff, add_apply, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hmi : m = i
  · subst hmi; simp [Finsupp.single_eq_of_ne hij, ha]
  · by_cases hmj : m = j
    · subst hmj; simp [Finsupp.single_eq_of_ne hij.symm, hb]
    · simp [hmi, hmj, Finsupp.single_eq_of_ne hmi, Finsupp.single_eq_of_ne hmj]

private lemma sum_pair_single {i j : σ} (hij : i ≠ j) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((Finsupp.single i a + Finsupp.single j b).sum fun _ k ↦ k) = a + b := by
  classical
  rw [Finsupp.sum, support_pair_single hij ha hb, Finset.sum_pair hij]
  simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm]

private lemma pair_single_ne_zero {i j : σ} (hij : i ≠ j) {a b : ℕ} (ha : a ≠ 0) :
    Finsupp.single i a + Finsupp.single j b ≠ 0 := fun h0 ↦ by
  have hval := DFunLike.congr_fun h0 i; simp [Finsupp.single_eq_of_ne hij, ha] at hval

private lemma sum_single_one (i : σ) : ((Finsupp.single i 1).sum fun _ k ↦ k) = 1 :=
  Finsupp.sum_single_index rfl

/-- Degree-`1` closed formula: when `eval 0 p = 1`, `schweighoferLForm p (X i)` equals the linear
coefficient `p.coeff (Finsupp.single i 1)`. -/
theorem schweighoferLForm_X {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1) (i : σ) :
    schweighoferLForm p (X i) = p.coeff (Finsupp.single i 1) := by
  classical
  obtain ⟨hu, hvc⟩ := normalizedReflected_eval_one hp0
  have hv0 : MvPowerSeries.constantCoeff (normalizedReflectedSeries p - 1) = 0 := by
    rw [map_sub, map_one, hu, sub_self]
  set α := Finsupp.single i 1
  have hα : α ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [X, schweighoferLForm_monomial_one_of_ne_zero hα, sum_single_one,
    Finsupp.support_single i one_ne_zero, Nat.multinomial_singleton,
    coeff_neg_formalLog_of_sum_le_three hu (by rw [sum_single_one]; omega), hvc α hα,
    sum_single_one, coeff_pow_eq_zero_of_sum_lt hv0 (d := 2) (by rw [sum_single_one]; omega),
    coeff_pow_eq_zero_of_sum_lt hv0 (d := 3) (by rw [sum_single_one]; omega)]
  norm_num

/-- Pure quadratic closed formula: when `eval 0 p = 1`,
`schweighoferLForm p (X i ^ 2) = -2 * p.coeff (single i 2) + p.coeff (single i 1) ^ 2`. -/
theorem schweighoferLForm_X_sq {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1) (i : σ) :
    schweighoferLForm p (X i ^ 2) =
      -2 * p.coeff (Finsupp.single i 2) + p.coeff (Finsupp.single i 1) ^ 2 := by
  classical
  obtain ⟨hu, hvc⟩ := normalizedReflected_eval_one hp0
  have hv0 : MvPowerSeries.constantCoeff (normalizedReflectedSeries p - 1) = 0 := by
    rw [map_sub, map_one, hu, sub_self]
  set α := Finsupp.single i 2
  have hα : α ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
  have hd : (α.sum fun _ k ↦ k) = 2 := Finsupp.sum_single_index rfl
  have hs : α.support = {i} := Finsupp.support_single i (by decide)
  have hsub : α - Finsupp.single i 1 = Finsupp.single i 1 := by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [α, Finsupp.single_eq_of_ne, *]
  rw [X_pow_eq_monomial, schweighoferLForm_monomial_one_of_ne_zero hα, hd, hs,
    Nat.multinomial_singleton, coeff_neg_formalLog_of_sum_le_three hu (by omega),
    coeff_deg2_sq hv0 hd, hs, Finset.sum_singleton, hsub,
    coeff_pow_eq_zero_of_sum_lt hv0 (d := 3) (by omega),
    hvc α hα, hvc (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero), hd, sum_single_one]
  ring

/-- Pure cubic closed formula: when `eval 0 p = 1`, `schweighoferLForm p (X i ^ 3)` equals
`3 * p.coeff (single i 3) - 3 * p.coeff (single i 1) * p.coeff (single i 2) +
p.coeff (single i 1) ^ 3`. -/
theorem schweighoferLForm_X_cube {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1) (i : σ) :
    schweighoferLForm p (X i ^ 3) =
      3 * p.coeff (Finsupp.single i 3) -
        3 * p.coeff (Finsupp.single i 1) * p.coeff (Finsupp.single i 2) +
        p.coeff (Finsupp.single i 1) ^ 3 := by
  classical
  obtain ⟨hu, hvc⟩ := normalizedReflected_eval_one hp0
  set α := Finsupp.single i 3
  have hα : α ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
  have hd : (α.sum fun _ k ↦ k) = 3 := Finsupp.sum_single_index rfl
  have hd2 : ((Finsupp.single i 2).sum fun _ k ↦ k) = 2 := Finsupp.sum_single_index rfl
  have hs : α.support = {i} := Finsupp.support_single i (by decide)
  have hsub2 : α - Finsupp.single i 1 = Finsupp.single i 2 := by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [α, Finsupp.single_eq_of_ne, *]
  have hsub1 : Finsupp.single i 2 - Finsupp.single i 1 = Finsupp.single i 1 := by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [Finsupp.single_eq_of_ne, *]
  rw [X_pow_eq_monomial, schweighoferLForm_monomial_one_of_ne_zero hα, hd, hs,
    Nat.multinomial_singleton, coeff_neg_formalLog_of_sum_le_three hu (by omega),
    coeff_deg3_sq (by rw [map_sub, map_one, hu, sub_self]) hd,
    coeff_deg3_cube (by rw [map_sub, map_one, hu, sub_self]) hd, hs, Finset.sum_singleton,
    Finset.sum_singleton, hsub2, coeff_deg2_sq (by rw [map_sub, map_one, hu, sub_self]) hd2,
    Finsupp.support_single i (by decide), Finset.sum_singleton, hsub1, hvc α hα,
    hvc (Finsupp.single i 2) (Finsupp.single_ne_zero.mpr (by decide)),
    hvc (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero), hd, hd2, sum_single_one]
  ring

/-- Mixed quadratic closed formula: for `i ≠ j` and `eval 0 p = 1`,
`schweighoferLForm p (X i * X j) = -p.coeff (single i 1 + single j 1) +
p.coeff (single i 1) * p.coeff (single j 1)`. -/
theorem schweighoferLForm_X_mul_X {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1) {i j : σ}
    (hij : i ≠ j) :
    schweighoferLForm p (X i * X j) =
      -p.coeff (Finsupp.single i 1 + Finsupp.single j 1) +
        p.coeff (Finsupp.single i 1) * p.coeff (Finsupp.single j 1) := by
  classical
  obtain ⟨hu, hvc⟩ := normalizedReflected_eval_one hp0
  have hv0 : MvPowerSeries.constantCoeff (normalizedReflectedSeries p - 1) = 0 := by
    rw [map_sub, map_one, hu, sub_self]
  set α := Finsupp.single i 1 + Finsupp.single j 1
  have hs : α.support = {i, j} := support_pair_single hij one_ne_zero one_ne_zero
  have hα : α ≠ 0 := pair_single_ne_zero hij one_ne_zero
  have hd : (α.sum fun _ k ↦ k) = 2 := sum_pair_single hij one_ne_zero one_ne_zero
  have hmult : Nat.multinomial α.support α = 2 := by
    rw [hs, Nat.binomial_one hij (by simp [α, Finsupp.single_eq_of_ne hij])]
    simp [α, Finsupp.single_eq_of_ne hij.symm]
  rw [show (X i * X j : MvPolynomial σ ℝ) = monomial α 1 by
      rw [X, X, monomial_mul_monomial, one_mul],
    schweighoferLForm_monomial_one_of_ne_zero hα, hd, hmult,
    coeff_neg_formalLog_of_sum_le_three hu (by omega), coeff_deg2_sq hv0 hd, hs,
    Finset.sum_pair hij, add_tsub_cancel_left, add_tsub_cancel_right,
    coeff_pow_eq_zero_of_sum_lt hv0 (d := 3) (by omega),
    hvc α hα, hvc (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hvc (Finsupp.single j 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hd, sum_single_one, sum_single_one]
  ring

/-- Mixed `(2, 1)` cubic closed formula: for `i ≠ j` and `eval 0 p = 1`,
`schweighoferLForm p (X i ^ 2 * X j)` equals
`p.coeff (2 e_i + e_j) - p.coeff e_i * p.coeff (e_i + e_j) - p.coeff e_j * p.coeff (2 e_i) +
p.coeff e_i ^ 2 * p.coeff e_j`. -/
theorem schweighoferLForm_X_sq_mul_X {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1) {i j : σ}
    (hij : i ≠ j) :
    schweighoferLForm p (X i ^ 2 * X j) =
      p.coeff (Finsupp.single i 2 + Finsupp.single j 1) -
        p.coeff (Finsupp.single i 1) * p.coeff (Finsupp.single i 1 + Finsupp.single j 1) -
        p.coeff (Finsupp.single j 1) * p.coeff (Finsupp.single i 2) +
        p.coeff (Finsupp.single i 1) ^ 2 * p.coeff (Finsupp.single j 1) := by
  classical
  obtain ⟨hu, hvc⟩ := normalizedReflected_eval_one hp0
  have hv0 : MvPowerSeries.constantCoeff (normalizedReflectedSeries p - 1) = 0 := by
    rw [map_sub, map_one, hu, sub_self]
  set α := Finsupp.single i 2 + Finsupp.single j 1
  set β := Finsupp.single i 1 + Finsupp.single j 1
  have hsα : α.support = {i, j} := support_pair_single hij (by decide) one_ne_zero
  have hsβ : β.support = {i, j} := support_pair_single hij one_ne_zero one_ne_zero
  have hα : α ≠ 0 := pair_single_ne_zero hij (by decide)
  have hβ : β ≠ 0 := pair_single_ne_zero hij one_ne_zero
  have hdα : (α.sum fun _ k ↦ k) = 3 := sum_pair_single hij (by decide) one_ne_zero
  have hdβ : (β.sum fun _ k ↦ k) = 2 := sum_pair_single hij one_ne_zero one_ne_zero
  have hd2 : ((Finsupp.single i 2).sum fun _ k ↦ k) = 2 := Finsupp.sum_single_index rfl
  have hsub_i : α - Finsupp.single i 1 = β := by
    ext m; by_cases hmi : m = i <;> [subst hmi; skip] <;> simp [α, β, Finsupp.single_eq_of_ne, *]
  have hsub_ii : Finsupp.single i 2 - Finsupp.single i 1 = Finsupp.single i 1 := by
    ext m; by_cases hmi : m = i <;> [subst hmi; skip] <;> simp [Finsupp.single_eq_of_ne, *]
  have hmult : Nat.multinomial α.support α = 3 := by
    rw [hsα, Finset.pair_comm, Nat.binomial_one hij.symm
      (by simp [α, Finsupp.single_eq_of_ne hij.symm])]
    simp [α, Finsupp.single_eq_of_ne hij]
  rw [show (X i ^ 2 * X j : MvPolynomial σ ℝ) = monomial α 1 by
      rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul],
    schweighoferLForm_monomial_one_of_ne_zero hα, hdα, hmult,
    coeff_neg_formalLog_of_sum_le_three hu (by omega), coeff_deg3_sq hv0 hdα,
    coeff_deg3_cube hv0 hdα, hsα, Finset.sum_pair hij, Finset.sum_pair hij, hsub_i,
    add_tsub_cancel_right, coeff_deg2_sq hv0 hdβ, hsβ, Finset.sum_pair hij, add_tsub_cancel_left,
    add_tsub_cancel_right, coeff_deg2_sq hv0 hd2, Finsupp.support_single i (by decide),
    Finset.sum_singleton, hsub_ii, hvc α hα, hvc β hβ,
    hvc (Finsupp.single i 2) (Finsupp.single_ne_zero.mpr (by decide)),
    hvc (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hvc (Finsupp.single j 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hdα, hdβ, hd2, sum_single_one, sum_single_one]
  ring

/-- Multi-affine `(1, 1, 1)` cubic closed formula: for pairwise distinct `i, j, k : σ` and
`eval 0 p = 1`, `schweighoferLForm p (X i * X j * X k)` equals
`(1 / 2) * (a_{ijk} - a_i a_{jk} - a_j a_{ik} - a_k a_{ij} + 2 a_i a_j a_k)`. -/
theorem schweighoferLForm_X_mul_X_mul_X {p : MvPolynomial σ ℝ} (hp0 : eval 0 p = 1)
    {i j k : σ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    schweighoferLForm p (X i * X j * X k) =
      (1 / 2 : ℝ) *
        (p.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) -
          p.coeff (Finsupp.single i 1) * p.coeff (Finsupp.single j 1 + Finsupp.single k 1) -
          p.coeff (Finsupp.single j 1) * p.coeff (Finsupp.single i 1 + Finsupp.single k 1) -
          p.coeff (Finsupp.single k 1) * p.coeff (Finsupp.single i 1 + Finsupp.single j 1) +
          2 * p.coeff (Finsupp.single i 1) * p.coeff (Finsupp.single j 1) *
            p.coeff (Finsupp.single k 1)) := by
  classical
  obtain ⟨hu, hvc⟩ := normalizedReflected_eval_one hp0
  have hv0 : MvPowerSeries.constantCoeff (normalizedReflectedSeries p - 1) = 0 := by
    rw [map_sub, map_one, hu, sub_self]
  set α := Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1
  set βjk := Finsupp.single j 1 + Finsupp.single k 1
  set βik := Finsupp.single i 1 + Finsupp.single k 1
  set βij := Finsupp.single i 1 + Finsupp.single j 1
  have hi_not : i ∉ ({j, k} : Finset σ) := by simp [hij, hik]
  have hsα : α.support = insert i {j, k} := by
    ext m; simp only [α, Finsupp.mem_support_iff, add_apply, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hmi : m = i
    · subst hmi; simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hik]
    · by_cases hmj : m = j
      · subst hmj; simp [Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_of_ne hjk]
      · by_cases hmk : m = k
        · subst hmk; simp [Finsupp.single_eq_of_ne hik.symm, Finsupp.single_eq_of_ne hjk.symm]
        · simp [hmi, hmj, hmk, Finsupp.single_eq_of_ne hmi, Finsupp.single_eq_of_ne hmj,
            Finsupp.single_eq_of_ne hmk]
  have hα : α ≠ 0 := fun h0 ↦ by
    have hv := DFunLike.congr_fun h0 i
    simp [α, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hik] at hv
  have hdα : (α.sum fun _ m ↦ m) = 3 := by
    rw [Finsupp.sum, hsα, Finset.sum_insert hi_not, Finset.sum_pair hjk]
    simp [α, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm,
      Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne hik.symm,
      Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hjk.symm]
  have hmult : Nat.multinomial α.support α = 6 := by
    rw [hsα, Nat.multinomial_insert_one hi_not
      (by simp [α, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hik]), Finset.sum_pair hjk,
      Nat.binomial_one hjk
        (by simp [α, Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_of_ne hjk])]
    simp [α, Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_of_ne hik.symm,
      Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hjk.symm]
  rw [show (X i * X j * X k : MvPolynomial σ ℝ) = monomial α 1 by
      rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul],
    schweighoferLForm_monomial_one_of_ne_zero hα, hdα, hmult,
    coeff_neg_formalLog_of_sum_le_three hu (by omega), coeff_deg3_sq hv0 hdα,
    coeff_deg3_cube hv0 hdα, hsα, Finset.sum_insert hi_not, Finset.sum_pair hjk,
    Finset.sum_insert hi_not, Finset.sum_pair hjk,
    show α - Finsupp.single i 1 = βjk by dsimp [α, βjk]; rw [add_assoc, add_tsub_cancel_left],
    show α - Finsupp.single j 1 = βik by
      dsimp [α, βik]; rw [add_right_comm (Finsupp.single i 1), add_tsub_cancel_right],
    show α - Finsupp.single k 1 = βij from add_tsub_cancel_right _ _,
    coeff_deg2_sq hv0 (sum_pair_single hjk one_ne_zero one_ne_zero),
    support_pair_single hjk one_ne_zero one_ne_zero, Finset.sum_pair hjk,
    coeff_deg2_sq hv0 (sum_pair_single hik one_ne_zero one_ne_zero),
    support_pair_single hik one_ne_zero one_ne_zero, Finset.sum_pair hik,
    coeff_deg2_sq hv0 (sum_pair_single hij one_ne_zero one_ne_zero),
    support_pair_single hij one_ne_zero one_ne_zero, Finset.sum_pair hij,
    add_tsub_cancel_left, add_tsub_cancel_right, add_tsub_cancel_left, add_tsub_cancel_right,
    add_tsub_cancel_left, add_tsub_cancel_right,
    hvc α hα, hvc βjk (pair_single_ne_zero hjk one_ne_zero),
    hvc βik (pair_single_ne_zero hik one_ne_zero), hvc βij (pair_single_ne_zero hij one_ne_zero),
    hvc (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hvc (Finsupp.single j 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hvc (Finsupp.single k 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
    hdα, sum_pair_single hjk one_ne_zero one_ne_zero,
    sum_pair_single hik one_ne_zero one_ne_zero, sum_pair_single hij one_ne_zero one_ne_zero,
    sum_single_one, sum_single_one, sum_single_one]
  ring

end LowDegree

/-! ### 3. Adjoint Linear Pullback Law -/

section LinearPullback

private lemma aeval_comp_aeval_real {σ τ κ : Type*} (g : σ → MvPolynomial τ ℝ)
    (h : τ → MvPolynomial κ ℝ) (p : MvPolynomial σ ℝ) :
    aeval h (aeval g p) = aeval (fun i ↦ aeval h (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X f i hf => simp [hf]

private lemma eval_aeval_real {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (x : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    eval x (aeval g p) = eval (fun i ↦ eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X f i hf => simp [hf]

private lemma prod_C_mul_pow_eq_C_mul_aeval_monomial {τ σ : Type*} [Fintype τ]
    (t : τ → ℝ) (g : τ → MvPolynomial σ ℝ) (d : τ → ℕ) :
    (∏ j : τ, (C (t j) * g j : MvPolynomial σ ℝ) ^ d j) =
      C (∏ j : τ, t j ^ d j) *
        aeval g (monomial (Finsupp.equivFunOnFinite.symm d) (1 : ℝ)) := by
  classical
  have h1 : (∏ j : τ, (C (t j) * g j : MvPolynomial σ ℝ) ^ d j) =
      (∏ j : τ, C (t j ^ d j)) * ∏ j : τ, g j ^ d j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, map_pow]
  have h2 : aeval g (monomial (Finsupp.equivFunOnFinite.symm d) (1 : ℝ)) =
      ∏ j : τ, g j ^ d j := by
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  rw [h1, ← map_prod, h2]

private lemma coeff_single_neg_formalLog_subst_eq {ι : Type*} [Fintype ι]
    {r : MvPolynomial ι ℝ} (hr0 : eval 0 r ≠ 0) (u : ι → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
        (-MvPowerSeries.formalLog
          (((C (eval 0 r)⁻¹ * aeval (fun i ↦ -(C (u i) * X (0 : Fin 1))) r :
            MvPolynomial (Fin 1) ℝ) : MvPowerSeries (Fin 1) ℝ))) =
      (1 / (k : ℝ)) * schweighoferLForm r ((∑ i : ι, C (u i) * X i) ^ k) := by
  classical
  let b : ι → MvPowerSeries (Fin 1) ℝ :=
    fun i ↦ ((C (u i) * X 0 : MvPolynomial (Fin 1) ℝ) : MvPowerSeries (Fin 1) ℝ)
  have hb : MvPowerSeries.HasSubst b :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp [b]
  have hnorm_r : normalizedReflectedSeries r =
      ((C (eval 0 r)⁻¹ * aeval (fun i ↦ -X i) r : MvPolynomial ι ℝ) : MvPowerSeries ι ℝ) := by
    rw [normalizedReflectedSeries, normalizedReflectedPoly_of_eval_zero_ne_zero hr0]
  have hu_const : MvPowerSeries.constantCoeff (normalizedReflectedSeries r - 1) = 0 := by
    rw [map_sub, map_one, hnorm_r, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, coeff_C_mul, coeff_aeval_neg_X, Finsupp.sum_zero_index, pow_zero,
      one_mul, ← constantCoeff_eq, ← eval_zero, inv_mul_cancel₀ hr0, sub_self]
  have hsubst_eq : MvPowerSeries.subst b (normalizedReflectedSeries r) =
      ((C (eval 0 r)⁻¹ * aeval (fun i ↦ -(C (u i) * X (0 : Fin 1))) r :
        MvPolynomial (Fin 1) ℝ) : MvPowerSeries (Fin 1) ℝ) := by
    rw [hnorm_r, MvPowerSeries.subst_coe_eq_coe_aeval]
    congr 1; rw [map_mul, aeval_C, algebraMap_eq, aeval_comp_aeval_real]
    congr 1; exact congrArg (fun g ↦ aeval g r) (_root_.funext fun i ↦ by simp)
  have hsubst_neg : MvPowerSeries.subst b
      (-MvPowerSeries.formalLog (normalizedReflectedSeries r)) =
      -MvPowerSeries.formalLog (MvPowerSeries.subst b (normalizedReflectedSeries r)) := by
    rw [← MvPowerSeries.coe_substAlgHom hb, map_neg, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.subst_formalLog hb (hu_const ▸ IsNilpotent.zero)]
  rw [← hsubst_eq, ← hsubst_neg, MvPowerSeries.coeff_subst hb]
  have hmon_prod : ∀ α : ι →₀ ℕ,
      (α.prod fun i e ↦ b i ^ e) =
        ((C (∏ i : ι, u i ^ α i) * X (0 : Fin 1) ^ (α.sum fun _ e ↦ e) :
          MvPolynomial (Fin 1) ℝ) : MvPowerSeries (Fin 1) ℝ) := fun α ↦ by
    have h1 : (α.prod fun i e ↦ b i ^ e) =
        (((∏ i ∈ α.support, (C (u i) * X (0 : Fin 1)) ^ α i : MvPolynomial (Fin 1) ℝ)) :
          MvPowerSeries (Fin 1) ℝ) := by
      rw [Finsupp.prod]
      have hm := (_root_.map_prod (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 1) (R := ℝ))
        (fun i : ι ↦ (C (u i) * X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ α i) α.support).symm
      simpa only [b, MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_pow] using hm
    rw [h1]; congr 1
    have h2 : (∏ i ∈ α.support, (C (u i) * X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ α i) =
        (∏ i ∈ α.support, C (u i ^ α i)) * ∏ i ∈ α.support, X (0 : Fin 1) ^ α i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, map_pow]
    rw [h2, ← map_prod, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
    congr 2
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  let emb : (ι → ℕ) ↪ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  let S : Finset (ι →₀ ℕ) := (Finset.piAntidiag Finset.univ k).map emb
  have hsupp_sub : Function.support
      (fun α : ι →₀ ℕ ↦
        MvPowerSeries.coeff α (-MvPowerSeries.formalLog (normalizedReflectedSeries r)) •
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (α.prod fun i e ↦ b i ^ e)) ⊆
      (S : Set (ι →₀ ℕ)) := fun α hα_supp ↦ by
    simp only [Function.mem_support, smul_eq_mul] at hα_supp
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨α, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩,
      Finsupp.equivFunOnFinite.symm_apply_apply α⟩
    rw [← Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi]
    by_contra hsum_ne; apply hα_supp
    rw [hmon_prod α, MvPolynomial.coeff_coe, C_mul_X_pow_eq_monomial, coeff_monomial]
    rw [ite_eq_right fun heq ↦ hsum_ne (by
      have h0 := DFunLike.congr_fun heq 0
      simp only [Finsupp.single_eq_same] at h0
      exact h0.symm), mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp_sub, Finset.sum_map,
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : ι ↦ C (u i) * X i) k,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_sum : ∑ i : ι, d i = k := (Finset.mem_piAntidiag.mp hd).1
  set α : ι →₀ ℕ := emb d
  have hα_deg : (α.sum fun _ e ↦ e) = k := by
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]; exact hd_sum
  have hα_ne : α ≠ 0 := by intro h0; rw [h0, Finsupp.sum_zero_index] at hα_deg; omega
  have hmult_eq : Nat.multinomial α.support α = Nat.multinomial Finset.univ d := by
    rw [← Finsupp.multinomial_eq, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    rfl
  have hpoly_term : ((Nat.multinomial Finset.univ d : MvPolynomial ι ℝ) *
      ∏ i : ι, (C (u i) * X i) ^ d i) =
      ((Nat.multinomial Finset.univ d : ℝ) * ∏ i : ι, u i ^ d i) • monomial α 1 := by
    rw [prod_C_mul_pow_eq_C_mul_aeval_monomial u X d, aeval_X_left_apply,
      show (Nat.multinomial Finset.univ d : MvPolynomial ι ℝ) =
        C (Nat.multinomial Finset.univ d : ℝ) by simp,
      ← mul_assoc, ← map_mul, C_eq_smul_one, smul_mul_assoc, one_mul]; rfl
  rw [hmon_prod α, hnorm_r, MvPolynomial.coeff_coe, C_mul_X_pow_eq_monomial, hα_deg,
    coeff_monomial, ite_eq_left rfl, coeff_neg_formalLog_eq_schweighoferLForm hr0 hα_ne,
    hα_deg, hmult_eq, hpoly_term, map_smul, smul_eq_mul, smul_eq_mul]
  change _ * (∏ i : ι, u i ^ d i) = _; ring

/-- **Monomial adjoint linear pullback law**: for finite variable sets `[Fintype σ] [Fintype τ]`,
a matrix `M : σ → τ → ℝ`, and `p : MvPolynomial σ ℝ` with `eval 0 p ≠ 0`, setting
`q = aeval (fun i ↦ ∑ j, C (M i j) * X j) p` and `ψ = aeval (fun j ↦ ∑ i, C (M i j) * X i)` gives
`schweighoferLForm q (monomial β 1) = schweighoferLForm p (ψ (monomial β 1))` for every
nonconstant multi-index `β ≠ 0`. -/
theorem schweighoferLForm_aeval_linear_monomial {σ τ : Type*} [Fintype σ] [Fintype τ]
    (M : σ → τ → ℝ) {p : MvPolynomial σ ℝ} (hp0 : eval 0 p ≠ 0) {β : τ →₀ ℕ} (hβ : β ≠ 0) :
    schweighoferLForm (aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p) (monomial β (1 : ℝ)) =
      schweighoferLForm p
        (aeval (fun j ↦ ∑ i : σ, C (M i j) * X i) (monomial β (1 : ℝ))) := by
  classical
  set q : MvPolynomial τ ℝ := aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p
  set ψ : MvPolynomial τ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := aeval (fun j ↦ ∑ i : σ, C (M i j) * X i)
  have hq0_eq : eval 0 q = eval 0 p := by
    dsimp [q]; rw [eval_aeval_real, show (fun i : σ ↦ eval 0 (∑ j : τ, C (M i j) * X j)) = 0 from
      _root_.funext fun _ ↦ by simp]
  have hq0 : eval 0 q ≠ 0 := hq0_eq ▸ hp0
  set k : ℕ := β.sum fun _ e ↦ e
  have hk : 1 ≤ k := finsupp_sum_pos_of_ne_zero hβ
  let emb : (τ → ℕ) ↪ (τ →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  let P₁ : MvPolynomial τ ℝ := ∑ d ∈ Finset.piAntidiag Finset.univ k,
    monomial (emb d)
      ((Nat.multinomial Finset.univ d : ℝ) * schweighoferLForm q (monomial (emb d) 1))
  let P₂ : MvPolynomial τ ℝ := ∑ d ∈ Finset.piAntidiag Finset.univ k,
    monomial (emb d) ((Nat.multinomial Finset.univ d : ℝ) *
      schweighoferLForm p (ψ (monomial (emb d) 1)))
  have hP_eq : P₁ = P₂ := by
    refine MvPolynomial.funext fun t : τ → ℝ ↦ ?_
    let u : σ → ℝ := fun i ↦ ∑ j : τ, M i j * t j
    have hslice_eq :
        ((C (eval 0 q)⁻¹ * aeval (fun j ↦ -(C (t j) * X (0 : Fin 1))) q :
          MvPolynomial (Fin 1) ℝ) : MvPowerSeries (Fin 1) ℝ) =
        ((C (eval 0 p)⁻¹ * aeval (fun i ↦ -(C (u i) * X (0 : Fin 1))) p :
          MvPolynomial (Fin 1) ℝ) : MvPowerSeries (Fin 1) ℝ) := by
      congr 1; rw [hq0_eq]; congr 1; dsimp [q]; rw [aeval_comp_aeval_real]
      refine congrArg (fun g ↦ aeval g p) (_root_.funext fun i ↦ ?_)
      rw [map_sum]; dsimp [u]; rw [map_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_mul, aeval_C, algebraMap_eq, aeval_X]; ring
    have hpow_eq : schweighoferLForm q ((∑ j : τ, C (t j) * X j) ^ k) =
        schweighoferLForm p ((∑ i : σ, C (u i) * X i) ^ k) :=
      mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))) <| by
        rw [← coeff_single_neg_formalLog_subst_eq hq0 t hk, hslice_eq,
          coeff_single_neg_formalLog_subst_eq hp0 u hk]
    have hsum_swap : (∑ i : σ, C (u i) * X i : MvPolynomial σ ℝ) =
        ∑ j : τ, C (t j) * ψ (X j) := by
      rw [show (∑ i : σ, C (u i) * X i : MvPolynomial σ ℝ) =
          ∑ i : σ, ∑ j : τ, C (M i j * t j) * X i from
          Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; rw [map_sum, Finset.sum_mul],
        show (∑ j : τ, C (t j) * ψ (X j) : MvPolynomial σ ℝ) =
          ∑ j : τ, ∑ i : σ, C (M i j * t j) * X i from Finset.sum_congr rfl fun j _ ↦ by
          dsimp [ψ]; rw [aeval_X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [C_mul]; ring,
        Finset.sum_comm]
    rw [hsum_swap] at hpow_eq
    have hev_mon : ∀ (d : τ → ℕ) (c : ℝ),
        eval t (monomial (emb d) c) = c * ∏ j : τ, t j ^ d j := fun d c ↦ by
      rw [eval_monomial, Finsupp.prod]; congr 1
      exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    have heval_P₁ : eval t P₁ = schweighoferLForm q ((∑ j : τ, C (t j) * X j) ^ k) := by
      rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j : τ ↦ C (t j) * X j) k,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hev_mon, prod_C_mul_pow_eq_C_mul_aeval_monomial t X d, aeval_X_left_apply,
        show (Nat.multinomial Finset.univ d : MvPolynomial τ ℝ) =
          C (Nat.multinomial Finset.univ d : ℝ) by simp, ← mul_assoc, ← map_mul,
        show C ((Nat.multinomial Finset.univ d : ℝ) * ∏ j : τ, t j ^ d j) *
            monomial (Finsupp.equivFunOnFinite.symm d) 1 =
          ((Nat.multinomial Finset.univ d : ℝ) * ∏ j : τ, t j ^ d j) • monomial (emb d) 1 by
            rw [C_eq_smul_one, smul_mul_assoc, one_mul]; rfl, map_smul, smul_eq_mul]; ring
    have heval_P₂ : eval t P₂ = schweighoferLForm p ((∑ j : τ, C (t j) * ψ (X j)) ^ k) := by
      rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j : τ ↦ C (t j) * ψ (X j)) k,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hψ_eq : aeval (fun j : τ ↦ ψ (X j))
          (monomial (Finsupp.equivFunOnFinite.symm d) (1 : ℝ)) = ψ (monomial (emb d) 1) := by
        rw [show (fun j : τ ↦ ψ (X j)) = fun j : τ ↦ ∑ i : σ, C (M i j) * X i from
          _root_.funext fun j ↦ by simp [ψ]]; rfl
      rw [hev_mon, prod_C_mul_pow_eq_C_mul_aeval_monomial t (fun j ↦ ψ (X j)) d, hψ_eq,
        show (Nat.multinomial Finset.univ d : MvPolynomial σ ℝ) =
          C (Nat.multinomial Finset.univ d : ℝ) by simp, ← mul_assoc, ← map_mul,
        show C ((Nat.multinomial Finset.univ d : ℝ) * ∏ j : τ, t j ^ d j) *
            ψ (monomial (emb d) 1) =
          ((Nat.multinomial Finset.univ d : ℝ) * ∏ j : τ, t j ^ d j) • ψ (monomial (emb d) 1) by
            rw [C_eq_smul_one, smul_mul_assoc, one_mul], map_smul, smul_eq_mul]; ring
    rw [heval_P₁, heval_P₂, hpow_eq]
  have hβ_mem : (β : τ → ℕ) ∈ Finset.piAntidiag Finset.univ k := by
    refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj)]
    rfl
  have hcoeff := congrArg (fun P : MvPolynomial τ ℝ ↦ P.coeff β) hP_eq
  have hcoeff_sum : ∀ f : (τ → ℕ) → ℝ,
      (∑ d ∈ Finset.piAntidiag Finset.univ k, monomial (emb d) (f d)).coeff β = f β := fun f ↦ by
    rw [coeff_sum, Finset.sum_eq_single (β : τ → ℕ)]
    · rw [show emb (β : τ → ℕ) = β from Finsupp.equivFunOnFinite.symm_apply_apply β,
        coeff_monomial, ite_eq_left rfl]
    · exact fun d _ hd_ne ↦ by
        rw [coeff_monomial, ite_eq_right fun heq ↦
          hd_ne (_root_.funext fun j ↦ (DFunLike.congr_fun heq j).symm)]
    · exact fun hnot ↦ absurd hβ_mem hnot
  dsimp [P₁, P₂] at hcoeff
  rw [hcoeff_sum, hcoeff_sum, show emb (β : τ → ℕ) = β from
    Finsupp.equivFunOnFinite.symm_apply_apply β] at hcoeff
  exact mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ (β : τ → ℕ)).ne') hcoeff

/-- **Adjoint linear pullback law for `schweighoferLForm`**: for finite index types
`[Fintype σ] [Fintype τ]`, `M : σ → τ → ℝ`, `p : MvPolynomial σ ℝ` with `eval 0 p ≠ 0`,
`q = aeval (fun i ↦ ∑ j, C (M i j) * X j) p`, and `ψ = aeval (fun j ↦ ∑ i, C (M i j) * X i)`,
every `f : MvPolynomial τ ℝ` satisfies
`schweighoferLForm p (ψ f) = (p.totalDegree - q.totalDegree) * eval 0 f + schweighoferLForm q f`. -/
theorem schweighoferLForm_aeval_linear {σ τ : Type*} [Fintype σ] [Fintype τ]
    (M : σ → τ → ℝ) {p : MvPolynomial σ ℝ} (hp0 : eval 0 p ≠ 0) (f : MvPolynomial τ ℝ) :
    let q : MvPolynomial τ ℝ := aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p
    let ψ : MvPolynomial τ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := aeval (fun j ↦ ∑ i : σ, C (M i j) * X i)
    schweighoferLForm p (ψ f) =
      ((p.totalDegree : ℝ) - (q.totalDegree : ℝ)) * eval 0 f + schweighoferLForm q f := by
  classical
  intro q ψ
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hβ : β = 0
  · subst hβ
    rw [monomial_zero', aeval_C, algebraMap_eq, eval_C, schweighoferLForm_C, schweighoferLForm_C]
    ring
  · have hev0 : eval 0 (monomial β (f.coeff β)) = 0 := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ
      have hj_pos : 0 < β j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      rw [eval_monomial, Finsupp.prod,
        Finset.prod_eq_zero hj (by simp [zero_pow hj_pos.ne']), mul_zero]
    rw [hev0, mul_zero, zero_add,
      show monomial β (f.coeff β) = f.coeff β • monomial β (1 : ℝ) by
        rw [smul_monomial, smul_eq_mul, mul_one],
      AlgHom.map_smul_of_tower, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact congrArg (f.coeff β * ·) (schweighoferLForm_aeval_linear_monomial M hp0 hβ).symm

end LinearPullback

end MvPolynomial
