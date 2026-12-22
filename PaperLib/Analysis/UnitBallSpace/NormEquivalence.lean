module

public import PaperLib.Analysis.UnitBallSpace.BesovDirichlet
public import PaperLib.Analysis.UnitBallSpace.DruryArveson

/-!
# Norm Equivalence Between Drury–Arveson and Besov–Dirichlet Spaces

Establishes the continuous linear equivalence and exact two-sided norm inequalities between
`Complex.DruryArvesonSpace n` ($H^2_n$) and `Complex.BesovDirichletSpace n m₀ (k₀ : ℝ)`
($\mathcal{H}_{m_0, k_0}(\mathbb{B}_n)$) whenever $2m_0 = n + k_0$.

## Main declarations

* `Complex.mul_factorial_div_factorial_add_le_one`,
  `Complex.inv_factorial_succ_le_pow_mul_factorial_div`: factorial ratio bounds.
* `Complex.besovDirichletWeight`, `Complex.besovDirichletWeight_def`,
  `Complex.besovDirichletWeight_pos`, `Complex.besovDirichletWeight_zero`,
  `Complex.besovDirichletWeight_ne_zero`, `Complex.besovDirichletWeight_of_ne_zero`,
  `Complex.besovDirichletSpace_norm_sq_eq_tsum`, `Complex.besovDirichletWeight_zero_dim`,
  `Complex.div_factorial_mul_druryArvesonWeight_le_besovDirichletWeight`,
  `Complex.besovDirichletWeight_le_mul_druryArvesonWeight`: Besov–Dirichlet sequence weight,
  Parseval identity, and weight comparisons.
* `Complex.UnitBallSpace.instFactNegOneLtNatCast`, `Complex.daLowerConst`,
  `Complex.daLowerConst_def`, `Complex.daUpperConst`, `Complex.daUpperConst_def`,
  `Complex.daLowerConst_pos`, `Complex.daUpperConst_pos`,
  `Complex.daLowerConst_le_daUpperConst`: equivalence constants.
* `Complex.druryArvesonToBesovDirichlet`, `Complex.druryArvesonToBesovDirichlet_apply_eval`,
  `Complex.besovDirichletToDruryArveson`, `Complex.besovDirichletToDruryArveson_apply_eval`,
  `Complex.druryArvesonEquivBesovDirichlet`, `Complex.druryArvesonEquivBesovDirichlet_apply`,
  `Complex.druryArvesonEquivBesovDirichlet_symm_apply`,
  `Complex.druryArvesonEquivBesovDirichlet_apply_eval`,
  `Complex.druryArvesonEquivBesovDirichlet_symm_apply_eval`,
  `Complex.representative_druryArvesonEquivBesovDirichlet`,
  `Complex.evalFun_druryArvesonEquivBesovDirichlet_symm`,
  `Complex.norm_druryArvesonToBesovDirichlet_le`, `Complex.norm_besovDirichletToDruryArveson_le`,
  `Complex.norm_besovDirichlet_le_norm_druryArveson`,
  `Complex.norm_druryArveson_le_besovDirichlet`,
  `Complex.exists_norm_druryArveson_equiv_besovDirichlet`: continuous linear equivalence and
  two-sided norm inequalities.
* `Complex.exists_besovParams_of_dim`, `Complex.mem_druryArvesonSpace_iff_besovDirichlet`,
  `Complex.isMultiplier_druryArveson_iff_besovDirichlet`,
  `Complex.druryArveson_equiv_besovDirichlet_fin2_witness`: parameter existence, function-space
  and multiplier equivalence, and a concrete strict non-vacuity witness on $\mathbb{C}^2$.

## References

* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

open PaperLib.Complex

/-! ### Factorial Ratio Bounds -/

section FactorialRatio

private lemma pow_mul_factorial_le_factorial_add (p d : ℕ) :
    d ^ p * d.factorial ≤ (d + p).factorial := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Upper factorial ratio bound: for all `p d : ℕ`,
`(d : ℝ) ^ p * (d.factorial : ℝ) / ((d + p).factorial : ℝ) ≤ 1` (generalizing the `1 ≤ d` upper
bound of the factorial-ratio lemma). -/
theorem mul_factorial_div_factorial_add_le_one (p d : ℕ) :
    (d : ℝ) ^ p * (d.factorial : ℝ) / ((d + p).factorial : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos (d + p)))]
  exact_mod_cast pow_mul_factorial_le_factorial_add p d

private lemma factorial_add_le_pow_mul_factorial_succ (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (d + p).factorial ≤ d ^ p * d.factorial * (p + 1).factorial := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ (p + 1), pow_succ']
    calc (d + p + 1) * (d + p).factorial
        ≤ (d * (p + 2)) * (d ^ p * d.factorial * (p + 1).factorial) :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = d * d ^ p * d.factorial * ((p + 2) * (p + 1).factorial) := by ring

/-- Lower factorial ratio bound: for every `p : ℕ` and `d : ℕ` with `1 ≤ d`,
`((p + 1).factorial : ℝ)⁻¹ ≤ (d : ℝ) ^ p * (d.factorial : ℝ) / ((d + p).factorial : ℝ)`. -/
theorem inv_factorial_succ_le_pow_mul_factorial_div (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((p + 1).factorial : ℝ)⁻¹ ≤ (d : ℝ) ^ p * (d.factorial : ℝ) / ((d + p).factorial : ℝ) := by
  have hp : (0 : ℝ) < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdp : (0 : ℝ) < ((d + p).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [inv_eq_one_div, div_le_div_iff₀ hp hdp, one_mul]
  exact_mod_cast factorial_add_le_pow_mul_factorial_succ p hd

end FactorialRatio

/-! ### Besov–Dirichlet Sequence Weight and Pointwise Comparison -/

section Weights

/-- Sequence weight `w_{m,s}^{(n)}(α) = 1_{α = 0} + |α|^{2m} * monomialWeight n s α`. -/
noncomputable def besovDirichletWeight (n m : ℕ) (s : ℝ) (α : Fin n → ℕ) : ℝ :=
  (if α = 0 then 1 else 0) + ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * monomialWeight n s α

/-- Definitional unfolding of `Complex.besovDirichletWeight`. -/
theorem besovDirichletWeight_def (n m : ℕ) (s : ℝ) (α : Fin n → ℕ) :
    besovDirichletWeight n m s α =
      (if α = 0 then 1 else 0) + ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * monomialWeight n s α := by
  rw [besovDirichletWeight]

/-- For `-1 < s`, every Besov–Dirichlet sequence weight is strictly positive. -/
theorem besovDirichletWeight_pos {n m : ℕ} {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    0 < besovDirichletWeight n m s α := by
  rw [besovDirichletWeight_def]
  have hw := monomialWeight_pos hs α
  by_cases hα : α = 0
  · subst hα; simp only [↓reduceIte]; positivity
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
    have hsum : 1 ≤ ∑ j, α j :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
    have hpow : (0 : ℝ) < ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) := by exact_mod_cast Nat.pow_pos hsum
    simp only [hα, ↓reduceIte, zero_add]; exact mul_pos hpow hw

/-- Value of `Complex.besovDirichletWeight` at multi-index `0`. -/
@[simp, grind =]
theorem besovDirichletWeight_zero (n m : ℕ) (s : ℝ) :
    besovDirichletWeight n m s 0 = 1 + if m = 0 then monomialWeight n s 0 else 0 := by
  rw [besovDirichletWeight_def]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, zero_pow (show 2 * m ≠ 0 by omega)]

/-- For `-1 < s`, every Besov–Dirichlet sequence weight is nonzero. -/
theorem besovDirichletWeight_ne_zero {n m : ℕ} {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    besovDirichletWeight n m s α ≠ 0 :=
  (besovDirichletWeight_pos hs α).ne'

/-- Value of `Complex.besovDirichletWeight` at a nonzero multi-index `α ≠ 0`. -/
theorem besovDirichletWeight_of_ne_zero {n m : ℕ} (s : ℝ) {α : Fin n → ℕ} (hα : α ≠ 0) :
    besovDirichletWeight n m s α = ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * monomialWeight n s α := by
  rw [besovDirichletWeight_def]; simp [hα]

private lemma summable_ite_zero_sq {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    Summable (fun α : Fin n → ℕ ↦ (if α = 0 then (1 : ℝ) else 0) * ‖ballTaylorCoeff f α‖ ^ 2) :=
  (hasSum_ite_eq (0 : Fin n → ℕ) (‖ballTaylorCoeff f 0‖ ^ 2)).summable.congr fun α ↦ by
    by_cases hα : α = 0 <;> simp [hα]

private lemma summable_radialDeriv_weight_sq {n m : ℕ} {s : ℝ} (hs : -1 < s)
    (h : BesovDirichletSpace n m s) :
    Summable (fun α : Fin n → ℕ ↦ ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * monomialWeight n s α *
      ‖ballTaylorCoeff (BesovDirichletSpace.representative h) α‖ ^ 2) := by
  let u := BesovDirichletSpace.toRadialDerivBergman n m s h
  have hd_u : DifferentiableOn ℂ (WeightedBallBergmanSpace.representative u) (ball 0 1) := by
    rw [← unitBall_def]; exact WeightedBallBergmanSpace.differentiableOn_representative u
  refine ((memLp_weightedBallMeasure_iff_summable hs hd_u).mp
    (WeightedBallBergmanSpace.memLp_representative u)).congr fun α ↦ ?_
  have hcongr : EqOn (WeightedBallBergmanSpace.representative u)
      (radialDeriv^[m] (BesovDirichletSpace.representative h)) (ball 0 1) := fun z hz ↦
    BesovDirichletSpace.representative_toRadialDerivBergman h (by rwa [unitBall_def])
  rw [ballTaylorCoeff_congr hcongr α,
    ballTaylorCoeff_iterate_radialDeriv (BesovDirichletSpace.differentiableOn_representative h) m α,
    norm_mul, mul_pow, norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm m 2]; ring

private lemma summable_besovDirichletWeight_sq {n m : ℕ} {s : ℝ} (hs : -1 < s)
    (h : BesovDirichletSpace n m s) :
    Summable (fun α : Fin n → ℕ ↦ besovDirichletWeight n m s α *
      ‖ballTaylorCoeff (BesovDirichletSpace.representative h) α‖ ^ 2) :=
  ((summable_ite_zero_sq (BesovDirichletSpace.representative h)).add
    (summable_radialDeriv_weight_sq hs h)).congr fun α ↦ by rw [besovDirichletWeight_def, add_mul]

/-- Exact weighted Taylor-series Parseval identity for `BesovDirichletSpace n m s` (`-1 < s`). -/
theorem besovDirichletSpace_norm_sq_eq_tsum {n m : ℕ} {s : ℝ} (hs : -1 < s)
    (h : BesovDirichletSpace n m s) :
    ‖h‖ ^ 2 = ∑' α : Fin n → ℕ, besovDirichletWeight n m s α *
      ‖ballTaylorCoeff (BesovDirichletSpace.representative h) α‖ ^ 2 := by
  have h0 := summable_ite_zero_sq (BesovDirichletSpace.representative h)
  have hR := summable_radialDeriv_weight_sq hs h
  have htsum_0 : ‖ballTaylorCoeff (BesovDirichletSpace.representative h) 0‖ ^ 2 =
      ∑' α : Fin n → ℕ, (if α = 0 then (1 : ℝ) else 0) *
        ‖ballTaylorCoeff (BesovDirichletSpace.representative h) α‖ ^ 2 := by
    rw [(hasSum_ite_eq (0 : Fin n → ℕ)
      (‖ballTaylorCoeff (BesovDirichletSpace.representative h) 0‖ ^ 2)).tsum_eq.symm]
    exact tsum_congr fun α ↦ by by_cases hα : α = 0 <;> simp [hα]
  have htsum_R :
      (∑' α : Fin n → ℕ, ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) *
        ‖ballTaylorCoeff (BesovDirichletSpace.representative h) α‖ ^ 2 * monomialWeight n s α) =
      ∑' α : Fin n → ℕ, ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * monomialWeight n s α *
        ‖ballTaylorCoeff (BesovDirichletSpace.representative h) α‖ ^ 2 := tsum_congr fun _ ↦ by ring
  rw [BesovDirichletSpace.norm_sq_eq_tsum hs h, htsum_0, htsum_R, ← h0.tsum_add hR]
  exact tsum_congr fun α ↦ by rw [besovDirichletWeight_def, add_mul]

/-- Zero-dimensional identity: `besovDirichletWeight 0 0 0 α = 2 * druryArvesonWeight 0 α`. -/
theorem besovDirichletWeight_zero_dim (α : Fin 0 → ℕ) :
    besovDirichletWeight 0 0 0 α = 2 * druryArvesonWeight 0 α := by
  rw [Subsingleton.elim α 0, besovDirichletWeight_zero, monomialWeight_zero_alpha,
    druryArvesonWeight_zero]; norm_num

private lemma besovDirichletWeight_eq_factorial_ratio_mul {n m₀ k₀ : ℕ}
    (hparam : 2 * m₀ = n + k₀) {α : Fin n → ℕ} (hα : α ≠ 0) :
    besovDirichletWeight n m₀ (k₀ : ℝ) α = ((n.factorial * k₀.factorial : ℕ) : ℝ) *
      (((∑ j, α j : ℕ) : ℝ) ^ (2 * m₀) * (((∑ j, α j).factorial : ℕ) : ℝ) /
        (((∑ j, α j + 2 * m₀).factorial : ℕ) : ℝ)) * druryArvesonWeight n α := by
  set d : ℕ := ∑ j, α j with hd_def
  have hGsum : Real.Gamma ((n : ℝ) + (d : ℝ) + (k₀ : ℝ) + 1) =
      (((d + 2 * m₀).factorial : ℕ) : ℝ) := by
    have hcast : (n : ℝ) + (d : ℝ) + (k₀ : ℝ) + 1 = ((d + 2 * m₀ : ℕ) : ℝ) + 1 := by
      exact_mod_cast show n + d + k₀ + 1 = d + 2 * m₀ + 1 by omega
    rw [hcast, Real.Gamma_nat_eq_factorial]
  rw [besovDirichletWeight_of_ne_zero (k₀ : ℝ) hα, monomialWeight_def, druryArvesonWeight_def,
    ← hd_def, Real.Gamma_nat_eq_factorial k₀, hGsum]
  have hd_ne : ((d.factorial : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos d)).ne'
  have hdp_ne : (((d + 2 * m₀).factorial : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (d + 2 * m₀))).ne'
  push_cast; field_simp [hd_ne, hdp_ne]

/-- Lower pointwise weight comparison for `1 ≤ m₀` and `2 * m₀ = n + k₀`:
`(n! * k₀!) / (2 * m₀ + 1)! * druryArvesonWeight n α ≤ besovDirichletWeight n m₀ (k₀ : ℝ) α`. -/
theorem div_factorial_mul_druryArvesonWeight_le_besovDirichletWeight {n m₀ k₀ : ℕ}
    (hm : 1 ≤ m₀) (hparam : 2 * m₀ = n + k₀) (α : Fin n → ℕ) :
    ((n.factorial * k₀.factorial : ℕ) : ℝ) / (((2 * m₀ + 1).factorial : ℕ) : ℝ) *
        druryArvesonWeight n α ≤ besovDirichletWeight n m₀ (k₀ : ℝ) α := by
  by_cases hα : α = 0
  · subst hα; have hm0 : m₀ ≠ 0 := by omega
    rw [druryArvesonWeight_zero, besovDirichletWeight_zero]
    simp only [hm0, ↓reduceIte, add_zero, mul_one]
    rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hmul := Nat.choose_mul_factorial_mul_factorial (n := n + k₀) (k := n) (by omega)
    rw [Nat.add_sub_cancel_left] at hmul
    have hch : n.factorial * k₀.factorial ≤ (n + k₀).factorial := by
      calc n.factorial * k₀.factorial
          ≤ (n + k₀).choose n * (n.factorial * k₀.factorial) :=
            Nat.le_mul_of_pos_left (n.factorial * k₀.factorial) (Nat.choose_pos (by omega))
        _ = (n + k₀).factorial := by rw [← hmul]; ring
    exact_mod_cast (hparam ▸ hch).trans (Nat.factorial_le (by omega))
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
    have hd : 1 ≤ ∑ j, α j :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
    have hnn : 0 ≤ ((n.factorial * k₀.factorial : ℕ) : ℝ) * druryArvesonWeight n α :=
      mul_nonneg (Nat.cast_nonneg _) (druryArvesonWeight_pos n α).le
    have hmul := mul_le_mul_of_nonneg_right
      (inv_factorial_succ_le_pow_mul_factorial_div (2 * m₀) hd) hnn
    rw [besovDirichletWeight_eq_factorial_ratio_mul hparam hα]
    calc
      ((n.factorial * k₀.factorial : ℕ) : ℝ) / (((2 * m₀ + 1).factorial : ℕ) : ℝ) *
          druryArvesonWeight n α
          = ((2 * m₀ + 1).factorial : ℝ)⁻¹ *
              (((n.factorial * k₀.factorial : ℕ) : ℝ) * druryArvesonWeight n α) := by ring
      _ ≤ _ := hmul.trans_eq (by ring)

/-- Upper pointwise weight comparison for `1 ≤ m₀` and `2 * m₀ = n + k₀`:
`besovDirichletWeight n m₀ (k₀ : ℝ) α ≤ (n! * k₀!) * druryArvesonWeight n α`. -/
theorem besovDirichletWeight_le_mul_druryArvesonWeight {n m₀ k₀ : ℕ}
    (hm : 1 ≤ m₀) (hparam : 2 * m₀ = n + k₀) (α : Fin n → ℕ) :
    besovDirichletWeight n m₀ (k₀ : ℝ) α ≤
      ((n.factorial * k₀.factorial : ℕ) : ℝ) * druryArvesonWeight n α := by
  by_cases hα : α = 0
  · subst hα; have hm0 : m₀ ≠ 0 := by omega
    rw [druryArvesonWeight_zero, besovDirichletWeight_zero]
    simp only [hm0, ↓reduceIte, add_zero, mul_one]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos k₀)
  · have hnn : 0 ≤ ((n.factorial * k₀.factorial : ℕ) : ℝ) * druryArvesonWeight n α :=
      mul_nonneg (Nat.cast_nonneg _) (druryArvesonWeight_pos n α).le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_factorial_div_factorial_add_le_one (2 * m₀) (∑ j, α j)) hnn
    rw [besovDirichletWeight_eq_factorial_ratio_mul hparam hα]
    calc _ = (((∑ j, α j : ℕ) : ℝ) ^ (2 * m₀) * (((∑ j, α j).factorial : ℕ) : ℝ) /
              (((∑ j, α j + 2 * m₀).factorial : ℕ) : ℝ)) *
            (((n.factorial * k₀.factorial : ℕ) : ℝ) * druryArvesonWeight n α) := by ring
      _ ≤ 1 * (((n.factorial * k₀.factorial : ℕ) : ℝ) * druryArvesonWeight n α) := hmul
      _ = _ := one_mul _

end Weights

/-! ### Admissible Constants, Continuous Linear Equivalence, and Norm Equivalence -/

section Equivalence

namespace UnitBallSpace

/-- Every natural number `k : ℕ` satisfies `-1 < (k : ℝ)`. -/
scoped instance instFactNegOneLtNatCast (k : ℕ) : Fact (-1 < (k : ℝ)) :=
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

end UnitBallSpace

open scoped UnitBallSpace

/-- Lower norm-equivalence constant (`1 / √2` when `m₀ = 0`, `1 / √(n! * k₀!)` when `1 ≤ m₀`). -/
noncomputable def daLowerConst (n m₀ k₀ : ℕ) : ℝ :=
  if m₀ = 0 then (Real.sqrt 2)⁻¹ else (Real.sqrt ((n.factorial * k₀.factorial : ℕ) : ℝ))⁻¹

/-- Definitional unfolding of `Complex.daLowerConst`. -/
theorem daLowerConst_def (n m₀ k₀ : ℕ) :
    daLowerConst n m₀ k₀ =
      if m₀ = 0 then (Real.sqrt 2)⁻¹ else (Real.sqrt ((n.factorial * k₀.factorial : ℕ) : ℝ))⁻¹ := by
  rw [daLowerConst]

/-- Upper norm-equivalence constant (`1` when `m₀ = 0`, `√((2 * m₀ + 1)! / (n! * k₀!))` when
`1 ≤ m₀`). -/
noncomputable def daUpperConst (n m₀ k₀ : ℕ) : ℝ :=
  if m₀ = 0 then 1
  else Real.sqrt ((((2 * m₀ + 1).factorial : ℕ) : ℝ) / ((n.factorial * k₀.factorial : ℕ) : ℝ))

/-- Definitional unfolding of `Complex.daUpperConst`. -/
theorem daUpperConst_def (n m₀ k₀ : ℕ) :
    daUpperConst n m₀ k₀ =
      if m₀ = 0 then 1
      else Real.sqrt
        ((((2 * m₀ + 1).factorial : ℕ) : ℝ) / ((n.factorial * k₀.factorial : ℕ) : ℝ)) := by
  rw [daUpperConst]

/-- `Complex.daLowerConst n m₀ k₀` is strictly positive for all `n m₀ k₀ : ℕ`. -/
theorem daLowerConst_pos (n m₀ k₀ : ℕ) : 0 < daLowerConst n m₀ k₀ := by
  rw [daLowerConst_def]; split_ifs
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos k₀))))

/-- Ordering `daLowerConst n m₀ k₀ ≤ daUpperConst n m₀ k₀` for all `n m₀ k₀ : ℕ`. -/
theorem daLowerConst_le_daUpperConst (n m₀ k₀ : ℕ) :
    daLowerConst n m₀ k₀ ≤ daUpperConst n m₀ k₀ := by
  rw [daLowerConst_def, daUpperConst_def]; split_ifs
  · exact inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  · have hnum_ge : (1 : ℝ) ≤ (((2 * m₀ + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * m₀ + 1)
    rw [Real.sqrt_div (Nat.cast_nonneg _), inv_eq_one_div]
    exact div_le_div_of_nonneg_right
      (by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hnum_ge) (Real.sqrt_nonneg _)

/-- `Complex.daUpperConst n m₀ k₀` is strictly positive for all `n m₀ k₀ : ℕ`. -/
theorem daUpperConst_pos (n m₀ k₀ : ℕ) : 0 < daUpperConst n m₀ k₀ :=
  (daLowerConst_pos n m₀ k₀).trans_le (daLowerConst_le_daUpperConst n m₀ k₀)

private lemma inv_daUpperConst_sq_mul_druryArvesonWeight_le {n m₀ k₀ : ℕ}
    (hparam : 2 * m₀ = n + k₀) (α : Fin n → ℕ) :
    (daUpperConst n m₀ k₀)⁻¹ ^ 2 * druryArvesonWeight n α ≤
      besovDirichletWeight n m₀ (k₀ : ℝ) α := by
  rw [daUpperConst_def]; split_ifs with hm0
  · subst hm0; obtain ⟨rfl, rfl⟩ : n = 0 ∧ k₀ = 0 := ⟨by omega, by omega⟩
    rw [inv_one, one_pow, one_mul, Nat.cast_zero, besovDirichletWeight_zero_dim α]
    linarith [(druryArvesonWeight_pos 0 α).le]
  · rw [inv_pow, Real.sq_sqrt (by positivity), inv_div]
    exact div_factorial_mul_druryArvesonWeight_le_besovDirichletWeight
      (Nat.one_le_iff_ne_zero.mpr hm0) hparam α

private lemma besovDirichletWeight_le_inv_daLowerConst_sq_mul {n m₀ k₀ : ℕ}
    (hparam : 2 * m₀ = n + k₀) (α : Fin n → ℕ) :
    besovDirichletWeight n m₀ (k₀ : ℝ) α ≤
      (daLowerConst n m₀ k₀)⁻¹ ^ 2 * druryArvesonWeight n α := by
  rw [daLowerConst_def]; split_ifs with hm0
  · subst hm0; obtain ⟨rfl, rfl⟩ : n = 0 ∧ k₀ = 0 := ⟨by omega, by omega⟩
    rw [inv_inv, Real.sq_sqrt (by norm_num), Nat.cast_zero, besovDirichletWeight_zero_dim α]
  · rw [inv_inv, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact besovDirichletWeight_le_mul_druryArvesonWeight (Nat.one_le_iff_ne_zero.mpr hm0) hparam α

private lemma summable_druryArvesonWeight_sq {n : ℕ} (h : DruryArvesonSpace n) :
    Summable (fun α : Fin n → ℕ ↦
      druryArvesonWeight n α * ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2) := by
  have hmem : Summable (fun α : Fin n → ℕ ↦ ‖h.toLp α‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff (by norm_num)).mp (lp.memℓp h.toLp)
  refine hmem.congr fun α ↦ ?_
  have hw := druryArvesonWeight_pos n α
  rw [DruryArvesonSpace.ballTaylorCoeff_evalFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hw.le, mul_div_cancel₀ _ hw.ne']

private lemma besov_le_inv_daLower_sq_mul_drury {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) (α : Fin n → ℕ) :
    besovDirichletWeight n m₀ (k₀ : ℝ) α * ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2 ≤
      (daLowerConst n m₀ k₀)⁻¹ ^ 2 *
        (druryArvesonWeight n α * ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2) := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (besovDirichletWeight_le_inv_daLowerConst_sq_mul hparam α)
    (sq_nonneg _)

private lemma drury_le_daUpper_sq_mul_besov {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) (α : Fin n → ℕ) :
    druryArvesonWeight n α * ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖ ^ 2 ≤
      daUpperConst n m₀ k₀ ^ 2 * (besovDirichletWeight n m₀ (k₀ : ℝ) α *
        ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖ ^ 2) := by
  have hne : daUpperConst n m₀ k₀ ≠ 0 := (daUpperConst_pos n m₀ k₀).ne'
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (inv_daUpperConst_sq_mul_druryArvesonWeight_le hparam α)
    (sq_nonneg ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖))
    (sq_nonneg (daUpperConst n m₀ k₀))
  have hcan : daUpperConst n m₀ k₀ ^ 2 * ((daUpperConst n m₀ k₀)⁻¹ ^ 2 * druryArvesonWeight n α *
      ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖ ^ 2) =
      druryArvesonWeight n α * ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖ ^ 2 := by
    field_simp [hne]
  rwa [hcan] at hle

private lemma radialDeriv_evalFun_memLp {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) :
    MemLp (radialDeriv^[m₀] (DruryArvesonSpace.evalFun h)) 2 (weightedBallMeasure n (k₀ : ℝ)) := by
  have hs : -1 < (k₀ : ℝ) := (UnitBallSpace.instFactNegOneLtNatCast k₀).out
  have hf := DruryArvesonSpace.differentiableOn_evalFun h
  have hdR : DifferentiableOn ℂ (radialDeriv^[m₀] (DruryArvesonSpace.evalFun h)) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hf m₀
  refine (memLp_weightedBallMeasure_iff_summable hs hdR).mpr (Summable.of_nonneg_of_le
    (fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le) (fun α ↦ ?_)
    ((summable_druryArvesonWeight_sq h).mul_left ((daLowerConst n m₀ k₀)⁻¹ ^ 2)))
  rw [ballTaylorCoeff_iterate_radialDeriv hf m₀ α, norm_mul, mul_pow, norm_pow,
    Complex.norm_natCast, ← pow_mul, mul_comm m₀ 2]
  have hnn : 0 ≤ (if α = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hle : ((∑ j, α j : ℕ) ^ (2 * m₀) : ℝ) *
      ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2 * monomialWeight n (k₀ : ℝ) α ≤
      besovDirichletWeight n m₀ (k₀ : ℝ) α *
        ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2 := by
    rw [besovDirichletWeight_def, add_mul]
    linarith [mul_nonneg hnn (sq_nonneg ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖)]
  exact hle.trans (besov_le_inv_daLower_sq_mul_drury hparam h α)

private lemma norm_toBesovFun_le {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) :
    ‖BesovDirichletSpace.of (DruryArvesonSpace.evalFun h)
        (DruryArvesonSpace.differentiableOn_evalFun h) (radialDeriv_evalFun_memLp hparam h)‖ ≤
      (daLowerConst n m₀ k₀)⁻¹ * ‖h‖ := by
  let u := BesovDirichletSpace.of (DruryArvesonSpace.evalFun h)
    (DruryArvesonSpace.differentiableOn_evalFun h) (radialDeriv_evalFun_memLp hparam h)
  have hs : -1 < (k₀ : ℝ) := (UnitBallSpace.instFactNegOneLtNatCast k₀).out
  have hcongr : EqOn (BesovDirichletSpace.representative u)
      (DruryArvesonSpace.evalFun h) (ball 0 1) := fun z hz ↦
    BesovDirichletSpace.representative_of _ _ _ (by rwa [unitBall_def])
  have hsum_bd : Summable (fun α : Fin n → ℕ ↦ besovDirichletWeight n m₀ (k₀ : ℝ) α *
      ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (besovDirichletWeight_pos hs α).le (sq_nonneg _))
      (besov_le_inv_daLower_sq_mul_drury hparam h) ((summable_druryArvesonWeight_sq h).mul_left _)
  have hsq : ‖u‖ ^ 2 ≤ ((daLowerConst n m₀ k₀)⁻¹ * ‖h‖) ^ 2 := by
    rw [besovDirichletSpace_norm_sq_eq_tsum hs u, mul_pow, DruryArvesonSpace.norm_sq_eq_tsum h,
      ← tsum_mul_left, tsum_congr fun α ↦ by rw [ballTaylorCoeff_congr hcongr α]]
    exact hsum_bd.tsum_le_tsum (besov_le_inv_daLower_sq_mul_drury hparam h)
      ((summable_druryArvesonWeight_sq h).mul_left _)
  exact (sq_le_sq₀ (norm_nonneg u)
    (mul_nonneg (inv_nonneg.mpr (daLowerConst_pos n m₀ k₀).le) (norm_nonneg h))).mp hsq

private lemma summable_drury_representative {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) :
    Summable (fun α : Fin n → ℕ ↦
      druryArvesonWeight n α * ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (druryArvesonWeight_pos n α).le (sq_nonneg _))
    (drury_le_daUpper_sq_mul_besov hparam u)
    ((summable_besovDirichletWeight_sq (UnitBallSpace.instFactNegOneLtNatCast k₀).out u).mul_left _)

private lemma norm_toDruryFun_le {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) :
    ‖DruryArvesonSpace.mkOfDifferentiableOn (BesovDirichletSpace.differentiableOn_representative u)
        (summable_drury_representative hparam u)‖ ≤ daUpperConst n m₀ k₀ * ‖u‖ := by
  have hs : -1 < (k₀ : ℝ) := (UnitBallSpace.instFactNegOneLtNatCast k₀).out
  have hsum_da := summable_drury_representative hparam u
  have hsq : ‖DruryArvesonSpace.mkOfDifferentiableOn
      (BesovDirichletSpace.differentiableOn_representative u) hsum_da‖ ^ 2 ≤
      (daUpperConst n m₀ k₀ * ‖u‖) ^ 2 := by
    rw [DruryArvesonSpace.norm_sq_mkOfDifferentiableOn _ hsum_da, mul_pow,
      besovDirichletSpace_norm_sq_eq_tsum hs u, ← tsum_mul_left]
    exact hsum_da.tsum_le_tsum (drury_le_daUpper_sq_mul_besov hparam u)
      ((summable_besovDirichletWeight_sq hs u).mul_left _)
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (daUpperConst_pos n m₀ k₀).le (norm_nonneg u))).mp hsq

/-- Bounded linear inclusion `DruryArvesonSpace n →L[ℂ] BesovDirichletSpace n m₀ (k₀ : ℝ)`
preserving pointwise evaluation on `unitBall n` when `2 * m₀ = n + k₀`. -/
noncomputable def druryArvesonToBesovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀) :
    DruryArvesonSpace n →L[ℂ] BesovDirichletSpace n m₀ (k₀ : ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ BesovDirichletSpace.of (DruryArvesonSpace.evalFun h)
        (DruryArvesonSpace.differentiableOn_evalFun h) (radialDeriv_evalFun_memLp hparam h)
      map_add' := fun h₁ h₂ ↦ BesovDirichletSpace.ext fun z hz ↦ by
        simp [BesovDirichletSpace.representative_of, DruryArvesonSpace.evalFun_add, hz]
      map_smul' := fun c h ↦ BesovDirichletSpace.ext fun z hz ↦ by
        simp [BesovDirichletSpace.representative_of, DruryArvesonSpace.evalFun_smul, hz] }
    (daLowerConst n m₀ k₀)⁻¹ (norm_toBesovFun_le hparam)

/-- Pointwise evaluation preservation for `Complex.druryArvesonToBesovDirichlet`. -/
@[grind =]
theorem druryArvesonToBesovDirichlet_apply_eval {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) (z : unitBall n) :
    (druryArvesonToBesovDirichlet hparam h) z = h z := by
  rw [druryArvesonToBesovDirichlet]
  change (BesovDirichletSpace.of (DruryArvesonSpace.evalFun h)
    (DruryArvesonSpace.differentiableOn_evalFun h) (radialDeriv_evalFun_memLp hparam h)) z = h z
  rw [BesovDirichletSpace.coe_apply, BesovDirichletSpace.representative_of _ _ _ z.property,
    DruryArvesonSpace.coe_apply]

/-- Bounded linear inclusion `BesovDirichletSpace n m₀ (k₀ : ℝ) →L[ℂ] DruryArvesonSpace n`
preserving pointwise evaluation on `unitBall n` when `2 * m₀ = n + k₀`. -/
noncomputable def besovDirichletToDruryArveson {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀) :
    BesovDirichletSpace n m₀ (k₀ : ℝ) →L[ℂ] DruryArvesonSpace n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ DruryArvesonSpace.mkOfDifferentiableOn
        (BesovDirichletSpace.differentiableOn_representative u)
        (summable_drury_representative hparam u)
      map_add' := fun u₁ u₂ ↦ DruryArvesonSpace.ext_unitBall fun z hz ↦ by
        rw [DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn _ _ hz,
          DruryArvesonSpace.evalFun_add,
          DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn _ _ hz,
          DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn _ _ hz,
          BesovDirichletSpace.representative_add u₁ u₂ hz]
      map_smul' := fun c u ↦ DruryArvesonSpace.ext_unitBall fun z hz ↦ by
        simp only [RingHom.id_apply]
        rw [DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn _ _ hz,
          DruryArvesonSpace.evalFun_smul,
          DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn _ _ hz,
          BesovDirichletSpace.representative_smul c u hz] }
    (daUpperConst n m₀ k₀) (norm_toDruryFun_le hparam)

/-- Pointwise evaluation preservation for `Complex.besovDirichletToDruryArveson`. -/
@[grind =]
theorem besovDirichletToDruryArveson_apply_eval {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) (z : unitBall n) :
    (besovDirichletToDruryArveson hparam u) z = u z := by
  rw [besovDirichletToDruryArveson]
  change (DruryArvesonSpace.mkOfDifferentiableOn
    (BesovDirichletSpace.differentiableOn_representative u)
    (summable_drury_representative hparam u)) z = u z
  rw [DruryArvesonSpace.coe_apply,
    DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn _ _ z.property,
        BesovDirichletSpace.coe_apply]

/-- Continuous `ℂ`-linear equivalence `DruryArvesonSpace n ≃L[ℂ] BesovDirichletSpace n m₀ (k₀ : ℝ)`
preserving pointwise evaluation on `unitBall n` whenever `2 * m₀ = n + k₀`. -/
noncomputable def druryArvesonEquivBesovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀) :
    DruryArvesonSpace n ≃L[ℂ] BesovDirichletSpace n m₀ (k₀ : ℝ) where
  toLinearMap := druryArvesonToBesovDirichlet hparam
  invFun := besovDirichletToDruryArveson hparam
  left_inv h := RKHS.ext fun z ↦ by
    change (besovDirichletToDruryArveson hparam (druryArvesonToBesovDirichlet hparam h)) z = h z
    rw [besovDirichletToDruryArveson_apply_eval, druryArvesonToBesovDirichlet_apply_eval]
  right_inv u := RKHS.ext fun z ↦ by
    change (druryArvesonToBesovDirichlet hparam (besovDirichletToDruryArveson hparam u)) z = u z
    rw [druryArvesonToBesovDirichlet_apply_eval, besovDirichletToDruryArveson_apply_eval]
  continuous_toFun := (druryArvesonToBesovDirichlet hparam).continuous
  continuous_invFun := (besovDirichletToDruryArveson hparam).continuous

/-- Definitional application formula for `Complex.druryArvesonEquivBesovDirichlet`. -/
theorem druryArvesonEquivBesovDirichlet_apply {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) :
    druryArvesonEquivBesovDirichlet hparam h = druryArvesonToBesovDirichlet hparam h := by
  rw [druryArvesonEquivBesovDirichlet]; rfl

/-- Definitional inverse application formula for `Complex.druryArvesonEquivBesovDirichlet`. -/
theorem druryArvesonEquivBesovDirichlet_symm_apply {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) :
    (druryArvesonEquivBesovDirichlet hparam).symm u = besovDirichletToDruryArveson hparam u := by
  rw [druryArvesonEquivBesovDirichlet]; rfl

/-- Pointwise evaluation preservation for `Complex.druryArvesonEquivBesovDirichlet`. -/
@[grind =]
theorem druryArvesonEquivBesovDirichlet_apply_eval {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) (z : unitBall n) :
    (druryArvesonEquivBesovDirichlet hparam h) z = h z := by
  rw [druryArvesonEquivBesovDirichlet_apply, druryArvesonToBesovDirichlet_apply_eval]

/-- Pointwise evaluation preservation for
`(Complex.druryArvesonEquivBesovDirichlet hparam).symm`. -/
@[grind =]
theorem druryArvesonEquivBesovDirichlet_symm_apply_eval {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) (z : unitBall n) :
    ((druryArvesonEquivBesovDirichlet hparam).symm u) z = u z := by
  rw [druryArvesonEquivBesovDirichlet_symm_apply, besovDirichletToDruryArveson_apply_eval]

/-- Representative identity for `Complex.druryArvesonEquivBesovDirichlet` on `unitBall n`. -/
@[simp, grind =]
theorem representative_druryArvesonEquivBesovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    BesovDirichletSpace.representative (druryArvesonEquivBesovDirichlet hparam h) z =
      DruryArvesonSpace.evalFun h z := by
  have hev := druryArvesonEquivBesovDirichlet_apply_eval hparam h ⟨z, hz⟩
  rwa [BesovDirichletSpace.coe_apply, DruryArvesonSpace.coe_apply] at hev

/-- Evaluation identity for `(Complex.druryArvesonEquivBesovDirichlet hparam).symm` on
`unitBall n`. -/
@[simp, grind =]
theorem evalFun_druryArvesonEquivBesovDirichlet_symm {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    DruryArvesonSpace.evalFun ((druryArvesonEquivBesovDirichlet hparam).symm u) z =
      BesovDirichletSpace.representative u z := by
  have hev := druryArvesonEquivBesovDirichlet_symm_apply_eval hparam u ⟨z, hz⟩
  rwa [DruryArvesonSpace.coe_apply, BesovDirichletSpace.coe_apply] at hev

/-- Operator norm bound for `Complex.druryArvesonToBesovDirichlet`. -/
theorem norm_druryArvesonToBesovDirichlet_le {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) :
    ‖druryArvesonToBesovDirichlet hparam h‖ ≤ (daLowerConst n m₀ k₀)⁻¹ * ‖h‖ := by
  rw [druryArvesonToBesovDirichlet]; exact norm_toBesovFun_le hparam h

/-- Operator norm bound for `Complex.besovDirichletToDruryArveson`. -/
theorem norm_besovDirichletToDruryArveson_le {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (u : BesovDirichletSpace n m₀ (k₀ : ℝ)) :
    ‖besovDirichletToDruryArveson hparam u‖ ≤ daUpperConst n m₀ k₀ * ‖u‖ := by
  rw [besovDirichletToDruryArveson]; exact norm_toDruryFun_le hparam u

/-- Direct lower two-sided norm bound:
`daLowerConst n m₀ k₀ * ‖druryArvesonEquivBesovDirichlet hparam h‖ ≤ ‖h‖`. -/
theorem norm_besovDirichlet_le_norm_druryArveson {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) :
    daLowerConst n m₀ k₀ * ‖druryArvesonEquivBesovDirichlet hparam h‖ ≤ ‖h‖ := by
  have hc := daLowerConst_pos n m₀ k₀
  have hle := norm_druryArvesonToBesovDirichlet_le hparam h
  rw [← druryArvesonEquivBesovDirichlet_apply hparam h] at hle
  exact (mul_le_mul_of_nonneg_left hle hc.le).trans_eq (by field_simp [hc.ne'])

/-- Direct upper two-sided norm bound:
`‖h‖ ≤ daUpperConst n m₀ k₀ * ‖druryArvesonEquivBesovDirichlet hparam h‖`. -/
theorem norm_druryArveson_le_besovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (h : DruryArvesonSpace n) :
    ‖h‖ ≤ daUpperConst n m₀ k₀ * ‖druryArvesonEquivBesovDirichlet hparam h‖ := by
  have hle := norm_besovDirichletToDruryArveson_le hparam (druryArvesonEquivBesovDirichlet hparam h)
  have hsymm :
      besovDirichletToDruryArveson hparam (druryArvesonEquivBesovDirichlet hparam h) = h := by
    rw [← druryArvesonEquivBesovDirichlet_symm_apply hparam]
    exact (druryArvesonEquivBesovDirichlet hparam).symm_apply_apply h
  rwa [hsymm] at hle

/-- Existential two-sided norm equivalence between `DruryArvesonSpace n` and
`BesovDirichletSpace n m₀ (k₀ : ℝ)` whenever `2 * m₀ = n + k₀`. -/
theorem exists_norm_druryArveson_equiv_besovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ h : DruryArvesonSpace n,
      c * ‖druryArvesonEquivBesovDirichlet hparam h‖ ≤ ‖h‖ ∧
        ‖h‖ ≤ C * ‖druryArvesonEquivBesovDirichlet hparam h‖ :=
  ⟨daLowerConst n m₀ k₀, daUpperConst n m₀ k₀, daLowerConst_pos n m₀ k₀,
    daLowerConst_le_daUpperConst n m₀ k₀, fun h ↦
      ⟨norm_besovDirichlet_le_norm_druryArveson hparam h,
        norm_druryArveson_le_besovDirichlet hparam h⟩⟩

/-- Existence of admissible parameters `m₀ k₀ : ℕ` with `1 ≤ m₀` and `2 * m₀ = n + k₀` for every
dimension `n : ℕ`. -/
theorem exists_besovParams_of_dim (n : ℕ) : ∃ m₀ k₀ : ℕ, 1 ≤ m₀ ∧ 2 * m₀ = n + k₀ :=
  ⟨n + 1, n + 2, by omega, by omega⟩

/-- Function-space equality on `unitBall n`: a function agrees on `unitBall n` with an element of
`DruryArvesonSpace n` iff it agrees on `unitBall n` with an element of
`BesovDirichletSpace n m₀ (k₀ : ℝ)` whenever `2 * m₀ = n + k₀`. -/
theorem mem_druryArvesonSpace_iff_besovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    (∃ h : DruryArvesonSpace n, Set.EqOn (DruryArvesonSpace.evalFun h) f (unitBall n)) ↔
      ∃ u : BesovDirichletSpace n m₀ (k₀ : ℝ),
        Set.EqOn (BesovDirichletSpace.representative u) f (unitBall n) := by
  constructor
  · rintro ⟨h, heq⟩; refine ⟨druryArvesonToBesovDirichlet hparam h, fun z hz ↦ ?_⟩
    have hev := druryArvesonToBesovDirichlet_apply_eval hparam h ⟨z, hz⟩
    rw [BesovDirichletSpace.coe_apply, DruryArvesonSpace.coe_apply] at hev
    exact hev.trans (heq hz)
  · rintro ⟨u, heq⟩; refine ⟨besovDirichletToDruryArveson hparam u, fun z hz ↦ ?_⟩
    have hev := besovDirichletToDruryArveson_apply_eval hparam u ⟨z, hz⟩
    rw [DruryArvesonSpace.coe_apply, BesovDirichletSpace.coe_apply] at hev
    exact hev.trans (heq hz)

/-- Multiplier equivalence: for `2 * m₀ = n + k₀`, a function `f : unitBall n → ℂ` is a multiplier
of `DruryArvesonSpace n` iff it is a multiplier of `BesovDirichletSpace n m₀ (k₀ : ℝ)`. -/
theorem isMultiplier_druryArveson_iff_besovDirichlet {n m₀ k₀ : ℕ} (hparam : 2 * m₀ = n + k₀)
    (f : unitBall n → ℂ) :
    RKHS.IsMultiplier (DruryArvesonSpace n) f ↔
      RKHS.IsMultiplier (BesovDirichletSpace n m₀ (k₀ : ℝ)) f := by
  rw [RKHS.isMultiplier_iff, RKHS.isMultiplier_iff]
  constructor
  · intro hf u; obtain ⟨g, hg⟩ := hf (besovDirichletToDruryArveson hparam u)
    refine ⟨druryArvesonToBesovDirichlet hparam g, fun z ↦ ?_⟩
    rw [druryArvesonToBesovDirichlet_apply_eval, hg z, besovDirichletToDruryArveson_apply_eval]
  · intro hf h; obtain ⟨v, hv⟩ := hf (druryArvesonToBesovDirichlet hparam h)
    refine ⟨besovDirichletToDruryArveson hparam v, fun z ↦ ?_⟩
    rw [besovDirichletToDruryArveson_apply_eval, hv z, druryArvesonToBesovDirichlet_apply_eval]

end Equivalence

/-! ### Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

open scoped UnitBallSpace

/-- Concrete strict non-vacuity witness for the norm equivalence on `EuclideanSpace ℂ (Fin 2)`
with `m₀ = 2, k₀ = 2`: on `h(z) = 2 + z₀`, one has `‖h‖_{H^2_2}^2 = 5`,
`‖u‖_{2,2}^2 = 121 / 30`, `daLowerConst 2 2 2 = 1 / 2`, `daUpperConst 2 2 2 = √30`,
strict two-sided bounds `daLowerConst 2 2 2 * ‖u‖ < ‖h‖` and `‖h‖ < daUpperConst 2 2 2 * ‖u‖`,
and multiplier membership in `BesovDirichletSpace 2 2 ((2 : ℕ) : ℝ)`. -/
theorem druryArveson_equiv_besovDirichlet_fin2_witness :
    let hparam : 2 * 2 = 2 + 2 := by norm_num
    let h : DruryArvesonSpace 2 :=
      (2 : ℂ) • DruryArvesonSpace.constOne + DruryArvesonSpace.monomial (Pi.single 0 1)
    let u : BesovDirichletSpace 2 2 ((2 : ℕ) : ℝ) := druryArvesonEquivBesovDirichlet hparam h
    (∀ z : unitBall 2, h z = 2 + z.val 0 ∧ u z = 2 + z.val 0) ∧
      ‖h‖ ^ 2 = 5 ∧ ‖u‖ ^ 2 = 121 / 30 ∧
      daLowerConst 2 2 2 = 1 / 2 ∧ daUpperConst 2 2 2 = Real.sqrt 30 ∧
      daLowerConst 2 2 2 * ‖u‖ < ‖h‖ ∧ ‖h‖ < daUpperConst 2 2 2 * ‖u‖ ∧
      RKHS.IsMultiplier (BesovDirichletSpace 2 2 ((2 : ℕ) : ℝ))
        (fun z : unitBall 2 ↦ 2 + z.val 0) := by
  intro hparam h u
  let e0 : Fin 2 → ℕ := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [e0] at this
  have heval_h : ∀ z : unitBall 2, h z = 2 + z.val 0 := fun z ↦ by
    have hh : h = (2 : ℂ) • (DruryArvesonSpace.constOne : DruryArvesonSpace 2) +
        DruryArvesonSpace.monomial e0 := rfl
    rw [hh, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, Pi.smul_apply,
      DruryArvesonSpace.constOne_apply, DruryArvesonSpace.monomial_apply, smul_eq_mul]
    simp [e0, Fin.prod_univ_two]
  have heval_u : ∀ z : unitBall 2, u z = 2 + z.val 0 := fun z ↦ by
    dsimp [u]; rw [druryArvesonEquivBesovDirichlet_apply_eval, heval_h]
  have h_coeff : ∀ α : Fin 2 → ℕ, ballTaylorCoeff (DruryArvesonSpace.evalFun h) α =
      (if α = 0 then (2 : ℂ) else 0) + (if α = e0 then (1 : ℂ) else 0) := fun α ↦ by
    have hcongr : EqOn (DruryArvesonSpace.evalFun h)
        ((2 : ℂ) • (fun _ : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℂ)) +
          (fun z : EuclideanSpace ℂ (Fin 2) ↦ ∏ j, z j ^ e0 j)) (ball 0 1) := fun z hz ↦ by
      have hz' : z ∈ unitBall 2 := by rwa [unitBall_def]
      rw [← DruryArvesonSpace.coe_apply h ⟨z, hz'⟩, heval_h ⟨z, hz'⟩]; simp [e0, Fin.prod_univ_two]
    have h1 : DifferentiableOn ℂ (fun _ : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℂ)) (ball 0 1) :=
      differentiableOn_const 1
    have h2 : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ ∏ j, z j ^ e0 j)
        (ball 0 1) := by
      have hm : (fun z : EuclideanSpace ℂ (Fin 2) ↦ ∏ j, z j ^ e0 j) = fun z ↦ z 0 := by
        ext z; simp [e0, Fin.prod_univ_two]
      rw [hm]; exact (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.differentiableOn
    rw [ballTaylorCoeff_congr hcongr α, ballTaylorCoeff_add (h1.const_smul 2) h2 α,
      ballTaylorCoeff_const_smul h1 2 α,
      show ballTaylorCoeff (fun _ : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℂ)) α =
        if α = 0 then 1 else 0 by simpa using ballTaylorCoeff_monomial (n := 2) α 0,
      ballTaylorCoeff_monomial]
    split_ifs <;> simp
  have hu_coeff : ∀ α : Fin 2 → ℕ, ballTaylorCoeff (BesovDirichletSpace.representative u) α =
      (if α = 0 then (2 : ℂ) else 0) + (if α = e0 then (1 : ℂ) else 0) := fun α ↦ by
    have hcongr : EqOn (BesovDirichletSpace.representative u)
        (DruryArvesonSpace.evalFun h) (ball 0 1) := fun z hz ↦ by
      have hz' : z ∈ unitBall 2 := by rwa [unitBall_def]
      rw [← BesovDirichletSpace.coe_apply u ⟨z, hz'⟩, ← DruryArvesonSpace.coe_apply h ⟨z, hz'⟩,
        heval_u ⟨z, hz'⟩, heval_h ⟨z, hz'⟩]
    rw [ballTaylorCoeff_congr hcongr α, h_coeff α]
  have hnorm_h : ‖h‖ ^ 2 = 5 := by
    rw [DruryArvesonSpace.norm_sq_eq_tsum h]
    have hsum_fin : (fun α : Fin 2 → ℕ ↦
        druryArvesonWeight 2 α * ‖ballTaylorCoeff (DruryArvesonSpace.evalFun h) α‖ ^ 2) =
        fun α ↦ (if α = 0 then (4 : ℝ) else 0) + (if α = e0 then (1 : ℝ) else 0) := by
      ext α; rw [h_coeff α]
      by_cases h0 : α = 0
      · subst h0; simp [he0_ne.symm]; norm_num
      · by_cases h1 : α = e0
        · subst h1; simp [h0, e0, druryArvesonWeight_single 2 0]
        · simp [h0, h1]
    rw [hsum_fin,
      (hasSum_ite_eq 0 (4 : ℝ)).summable.tsum_add (hasSum_ite_eq e0 (1 : ℝ)).summable,
      (hasSum_ite_eq 0 (4 : ℝ)).tsum_eq, (hasSum_ite_eq e0 (1 : ℝ)).tsum_eq]; norm_num
  have hw_e0 : besovDirichletWeight 2 2 (2 : ℝ) e0 = 1 / 30 := by
    rw [besovDirichletWeight_of_ne_zero _ he0_ne, monomialWeight_def]
    have hG3 : Real.Gamma ((2 : ℝ) + 1) = (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hG6 : Real.Gamma (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + (2 : ℝ) + 1) = (120 : ℝ) := by
      rw [show ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [show ∑ j : Fin 2, e0 j = 1 by simp [e0],
      show (∏ j : Fin 2, (e0 j).factorial : ℝ) = 1 by simp [e0, Fin.prod_univ_two], hG3, hG6]
    norm_num [Nat.factorial]
  have hnorm_u : ‖u‖ ^ 2 = 121 / 30 := by
    rw [besovDirichletSpace_norm_sq_eq_tsum (UnitBallSpace.instFactNegOneLtNatCast 2).out u]
    have hsum_fin : (fun α : Fin 2 → ℕ ↦ besovDirichletWeight 2 2 ((2 : ℕ) : ℝ) α *
        ‖ballTaylorCoeff (BesovDirichletSpace.representative u) α‖ ^ 2) =
        fun α ↦ (if α = 0 then (4 : ℝ) else 0) + (if α = e0 then (1 / 30 : ℝ) else 0) := by
      ext α; rw [hu_coeff α]
      by_cases h0 : α = 0
      · subst h0; simp [he0_ne.symm]; norm_num
      · by_cases h1 : α = e0
        · subst h1; simp [h0, hw_e0]
        · simp [h0, h1]
    rw [hsum_fin,
      (hasSum_ite_eq 0 (4 : ℝ)).summable.tsum_add (hasSum_ite_eq e0 (1 / 30 : ℝ)).summable,
      (hasSum_ite_eq 0 (4 : ℝ)).tsum_eq, (hasSum_ite_eq e0 (1 / 30 : ℝ)).tsum_eq]; norm_num
  have hfac2 : ((Nat.factorial 2 * Nat.factorial 2 : ℕ) : ℝ) = 4 := by norm_num [Nat.factorial]
  have hfac5 : ((Nat.factorial (2 * 2 + 1) : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  have hc_eq : daLowerConst 2 2 2 = 1 / 2 := by
    rw [daLowerConst_def]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hfac2]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hC_eq : daUpperConst 2 2 2 = Real.sqrt 30 := by
    rw [daUpperConst_def]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hfac5, hfac2]; norm_num
  have h_sq : ‖h‖ = Real.sqrt 5 := by rw [← Real.sqrt_sq (norm_nonneg h), hnorm_h]
  have hu_sq : ‖u‖ = Real.sqrt (121 / 30) := by rw [← Real.sqrt_sq (norm_nonneg u), hnorm_u]
  have hlt1 : daLowerConst 2 2 2 * ‖u‖ < ‖h‖ := by
    rw [hc_eq, hu_sq, h_sq, show (1 / 2 : ℝ) * Real.sqrt (121 / 30) = Real.sqrt (121 / 120) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by norm_num)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : ‖h‖ < daUpperConst 2 2 2 * ‖u‖ := by
    rw [hC_eq, hu_sq, h_sq, show Real.sqrt 30 * Real.sqrt (121 / 30) = Real.sqrt 121 by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmult : RKHS.IsMultiplier (BesovDirichletSpace 2 2 ((2 : ℕ) : ℝ))
      (fun z : unitBall 2 ↦ 2 + z.val 0) := by
    rw [← isMultiplier_druryArveson_iff_besovDirichlet hparam]
    exact (RKHS.isMultiplier_const (DruryArvesonSpace 2) 2).add
      (DruryArvesonSpace.isMultiplier_coord 2 0)
  exact ⟨fun z ↦ ⟨heval_h z, heval_u z⟩, hnorm_h, hnorm_u, hc_eq, hC_eq, hlt1, hlt2, hmult⟩

end Witnesses

end Complex
