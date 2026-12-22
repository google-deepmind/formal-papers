module

public import PaperLib.NumberTheory.Denumerant.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quasipolynomiality and Schur's Asymptotic Theorem for Linear Denumerants

Residue-class quasipolynomiality, Schur's asymptotic formula, power-saving error bounds, eventual
positivity, and low-dimensional examples for `Nat.linearDenumerant`.

## Main declarations

- `Nat.binomPoly`, `Nat.binomPoly_def`, `Nat.binomPoly_natDegree`, `Nat.binomPoly_leadingCoeff`,
  `Nat.binomPoly_eval_nat`: rational binomial polynomials and natural-number evaluations.
- `Nat.linearDenumerant_smul_left`, `Nat.linearDenumerant_mul_lcm_add`: uniform positive scaling
  and LCM block decomposition for `Nat.linearDenumerant`.
- `Nat.denumerantQuasiPoly`, `Nat.denumerantQuasiPoly_def`, `Nat.denumerantQuasiPoly_eval_nat`,
  `Nat.denumerantQuasiPoly_unique`, `Nat.denumerantQuasiPoly_natDegree_le`,
  `Nat.denumerantQuasiPoly_eval_zero`, `Nat.denumerantQuasiPoly_coeff_top`,
  `Nat.denumerantQuasiPoly_natDegree_eq_of_gcd_eq_one`,
  `Nat.denumerantQuasiPoly_leadingCoeff_of_gcd_eq_one`: residue-class quasipolynomials
  modulo `M = Finset.univ.lcm a`, uniqueness, constant term, top coefficient, and coprime degree.
- `Nat.tendsto_linearDenumerant_div_pow`, `Nat.exists_abs_linearDenumerant_sub_le`,
  `Nat.eventually_linearDenumerant_pos`: Schur's asymptotic theorem, $O(b^{n-2})$ remainder bound
  (`2 ≤ n`), and eventual positivity `0 < linearDenumerant a b` (`1 ≤ n`).
- `Nat.denumerantQuasiPoly_two_three`, `Nat.linearDenumerant_two_three_six_mul_add_one`,
  `Nat.denumerantQuasiPoly_one_two_three`, `Nat.linearDenumerant_one_two_three_six_mul`: concrete
  evaluations for `(2, 3)` and `(1, 2, 3)`.

## References

* Eteri Samsonadze, *On the number of integer non-negative solutions of a linear Diophantine
  equation*, arXiv:2108.04756 (2021) (source licensed under CC BY 4.0).
-/

namespace Nat

private lemma lcm_univ_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    0 < Finset.univ.lcm a :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (ha i))

/-! ### Binomial polynomials -/

section BinomPoly

/-- The `m`-th binomial polynomial `(m ! : ℚ)⁻¹ * ∏ j ∈ Finset.range m, (X - C (j : ℚ))` in
`Polynomial ℚ`. -/
@[expose] public noncomputable def binomPoly (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℚ))

/-- Definitional expansion of `Nat.binomPoly`. -/
public theorem binomPoly_def (m : ℕ) :
    binomPoly m =
      Polynomial.C ((m.factorial : ℚ)⁻¹) *
        ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℚ)) := rfl

private lemma monic_prod_X_sub_C (m : ℕ) :
    (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℚ))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (j : ℚ)

/-- The binomial polynomial `Nat.binomPoly m` has degree `m`. -/
@[simp]
public theorem binomPoly_natDegree (m : ℕ) : (binomPoly m).natDegree = m := by
  have hc : ((m.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m)
  have hdeg : (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℚ))).natDegree =
      ∑ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℚ)).natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (j : ℚ)
  rw [binomPoly_def, Polynomial.natDegree_C_mul hc, hdeg]
  simp_rw [Polynomial.natDegree_X_sub_C]; simp

/-- The binomial polynomial `Nat.binomPoly m` has leading coefficient `(m ! : ℚ)⁻¹`. -/
@[simp]
public theorem binomPoly_leadingCoeff (m : ℕ) :
    (binomPoly m).leadingCoeff = (m.factorial : ℚ)⁻¹ := by
  rw [binomPoly_def, (monic_prod_X_sub_C m).leadingCoeff_C_mul]

private lemma prod_range_sub_natCast_eq_descFactorial (k : ℕ) :
    ∀ m ≤ k, ∏ j ∈ Finset.range m, ((k : ℚ) - (j : ℚ)) = ((k.descFactorial m : ℕ) : ℚ)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Finset.prod_range_succ, prod_range_sub_natCast_eq_descFactorial k m (Nat.le_of_succ_le hm),
      Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (Nat.lt_of_succ_le hm).le, mul_comm]

/-- At any natural number `k : ℕ`, `(binomPoly m).eval (k : ℚ)` agrees with
`(truncChoose (k : ℤ) m : ℚ)`. -/
public theorem binomPoly_eval_nat (m k : ℕ) :
    (binomPoly m).eval (k : ℚ) = (truncChoose (k : ℤ) m : ℚ) := by
  rw [binomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rcases lt_or_ge k m with hk | hk
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk) (sub_self _), mul_zero,
      truncChoose_of_lt (by exact_mod_cast hk), Nat.cast_zero]
  · rw [prod_range_sub_natCast_eq_descFactorial k m hk, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial : ℚ) ≠ 0),
      one_mul, truncChoose_of_le (by exact_mod_cast hk), Int.toNat_natCast]

end BinomPoly

/-! ### Uniform scaling and LCM block formula -/

section ScalingAndBlock

/-- Uniform positive scaling law for `Nat.linearDenumerant`: for `0 < m` and positive `a`,
`linearDenumerant (fun i ↦ m * a i) c` equals `linearDenumerant a (c / m)` if `(m : ℤ) ∣ c` and `0`
otherwise. -/
public theorem linearDenumerant_smul_left {n m : ℕ} (hm : 0 < m) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (c : ℤ) :
    linearDenumerant (fun i ↦ m * a i) c =
      if (m : ℤ) ∣ c then linearDenumerant a (c / m) else 0 := by
  have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    rcases lt_or_ge c 0 with hc | hc
    · rw [linearDenumerant_of_neg _ hc, linearDenumerant_of_neg _ (by
        rw [hq, mul_comm, Int.mul_ediv_cancel _ hm_ne]; nlinarith)]
    · let k := q.toNat
      have hck : c = (m : ℤ) * (k : ℤ) := by rw [hq, Int.toNat_of_nonneg (by nlinarith)]
      have hcm : c / m = (k : ℤ) := by rw [hck, mul_comm, Int.mul_ediv_cancel _ hm_ne]
      have hc_nat : c.toNat = m * k := by
        exact_mod_cast (by rw [Int.toNat_of_nonneg hc, hck, Nat.cast_mul] :
          ((c.toNat : ℕ) : ℤ) = ((m * k : ℕ) : ℤ))
      rw [linearDenumerant_eq_card_filter (fun i ↦ Nat.mul_pos hm (ha i)) hc,
        linearDenumerant_eq_card_filter ha (by omega)]
      congr 1; ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, hc_nat, hcm,
        Int.toNat_natCast, Nat.mul_div_mul_left _ _ hm]
      refine and_congr Iff.rfl ?_
      have hsum : ∑ i, ((m * a i : ℕ) : ℤ) * (x i : ℤ) = (m : ℤ) * ∑ i, (a i : ℤ) * (x i : ℤ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, mul_assoc]
      rw [hsum, hck]; exact ⟨fun h ↦ mul_left_cancel₀ hm_ne h, fun h ↦ by rw [h]⟩
  · have hset : linearDenumerantSet (fun i ↦ m * a i) c = ∅ := by
      ext x; simp only [mem_linearDenumerantSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hx; apply hdvd; rw [← hx]
      exact Finset.dvd_sum fun i _ ↦ by rw [Nat.cast_mul, mul_assoc]; exact dvd_mul_right _ _
    rw [linearDenumerant_def, hset, Set.ncard_empty]

/-- Exact block-sum decomposition of `linearDenumerant a (q * M + r)` (`M = Finset.univ.lcm a`,
`r < M`) over `k ∈ Finset.range n` in terms of box-bounded denumerants and `Nat.truncChoose`. -/
public theorem linearDenumerant_mul_lcm_add {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {r : ℕ} (hr : r < Finset.univ.lcm a) (q : ℕ) :
    linearDenumerant a (q * Finset.univ.lcm a + r) =
      ∑ k ∈ Finset.range n,
        boundedDenumerant a (fun i ↦ Finset.univ.lcm a / a i)
          ((r : ℤ) + k * Finset.univ.lcm a) *
          truncChoose ((q : ℤ) + n - 1 - k) (n - 1) := by
  let M : ℕ := Finset.univ.lcm a
  let d : Fin n → ℕ := fun i ↦ M / a i
  have hM_pos : 0 < M := lcm_univ_pos ha
  have hdvd_M (i : Fin n) : a i ∣ M := Finset.dvd_lcm (Finset.mem_univ i)
  have hd_pos (i : Fin n) : 0 < d i := Nat.div_pos (Nat.le_of_dvd hM_pos (hdvd_M i)) (ha i)
  have hda : (fun i ↦ d i * a i) = (fun _ : Fin n ↦ M * 1) :=
    funext fun i ↦ by rw [mul_one]; exact Nat.div_mul_cancel (hdvd_M i)
  let T : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (d i)
  let s : (Fin n → ℕ) → ℕ := fun t ↦ ∑ i, a i * t i
  have hs_lt : ∀ t ∈ T, s t < n * M := fun t ht ↦ by
    have hsum_lt : ∑ i : Fin n, a i * t i < ∑ _i : Fin n, M :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦
        (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ((Fintype.mem_piFinset.mp ht) i))
          (ha i)).trans_eq (Nat.mul_div_cancel' (hdvd_M i))
    simpa [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum_lt
  have hterm (t : Fin n → ℕ) :
      linearDenumerant (fun _ : Fin n ↦ M * 1)
          (((q * M + r : ℕ) : ℤ) - ∑ i, (a i : ℤ) * (t i : ℤ)) =
        if s t % M = r then truncChoose ((q : ℤ) + n - 1 - ((s t / M : ℕ) : ℤ)) (n - 1)
        else 0 := by
    rw [show ∑ i, (a i : ℤ) * (t i : ℤ) = (s t : ℤ) by simp [s, Nat.cast_sum, Nat.cast_mul],
      linearDenumerant_smul_left hM_pos (fun _ ↦ Nat.zero_lt_one)]
    by_cases hmod : s t % M = r
    · have hst : (s t : ℤ) = (r : ℤ) + ((s t / M : ℕ) : ℤ) * (M : ℤ) := by
        have hdm := Nat.div_add_mod (s t) M
        exact_mod_cast (by linarith [mul_comm (s t / M) M] : s t = r + s t / M * M)
      have hsub : ((q * M + r : ℕ) : ℤ) - (s t : ℤ) = (M : ℤ) * ((q : ℤ) - (s t / M : ℕ)) := by
        rw [hst]; push_cast; ring
      have hdiv : (((q * M + r : ℕ) : ℤ) - (s t : ℤ)) / M = (q : ℤ) - (s t / M : ℕ) := by
        rw [hsub, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hM_pos.ne')]
      rw [ite_eq_left ⟨_, hsub⟩, ite_eq_left hmod, hdiv, linearDenumerant_const_one hn]
      congr 1; omega
    · have hndvd : ¬ (M : ℤ) ∣ ((q * M + r : ℕ) : ℤ) - (s t : ℤ) := by
        rintro ⟨w, hw⟩; apply hmod
        have hmod_int : ((s t : ℤ) - (r : ℤ)) % (M : ℤ) = 0 := by
          rw [show (s t : ℤ) - (r : ℤ) = (M : ℤ) * ((q : ℤ) - w) from by
            push_cast at hw; linarith, Int.mul_emod_right]
        exact (by exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod_int :
          s t % M = r % M).trans (Nat.mod_eq_of_lt hr)
      rw [ite_eq_right hndvd, ite_eq_right hmod]
  let kMap : (Fin n → ℕ) → ℕ := fun t ↦ s t / M
  have hk_maps : ∀ t ∈ T, kMap t ∈ Finset.range n := fun t ht ↦
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hM_pos).mpr (mul_comm n M ▸ hs_lt t ht))
  rw [show ((q : ℤ) * ((Finset.univ.lcm a : ℕ) : ℤ) + (r : ℤ)) = ((q * M + r : ℕ) : ℤ) by
    push_cast; rfl, linearDenumerant_eq_sum_bounded ha hd_pos ((q * M + r : ℕ) : ℤ)]
  simp_rw [hda, hterm]
  rw [← Finset.sum_fiberwise_of_maps_to hk_maps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hflt :
      (T.filter fun t ↦ kMap t = k).filter (fun t ↦ s t % M = r) =
        T.filter (fun t ↦ ∑ i, (a i : ℤ) * (t i : ℤ) = (r : ℤ) + k * M) := by
    ext t; simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ ↦ ⟨?_, fun hsum ↦ ?_⟩
    · rintro ⟨hk_eq, hr_eq⟩
      have h1 := Nat.div_add_mod (s t) M; change M * kMap t + s t % M = s t at h1
      rw [hk_eq, hr_eq] at h1
      exact_mod_cast (show ∑ i, a i * t i = r + k * M by change s t = _; linarith)
    · have hsum_nat : s t = r + k * M := by
        exact_mod_cast (by simpa [s, Nat.cast_sum, Nat.cast_mul] using hsum :
          ((s t : ℕ) : ℤ) = ((r + k * M : ℕ) : ℤ))
      exact ⟨by change s t / M = k; rw [hsum_nat, Nat.add_mul_div_right _ _ hM_pos,
        Nat.div_eq_of_lt hr, zero_add],
        by rw [hsum_nat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  have hcongr :
      ∑ t ∈ T with kMap t = k,
          (if s t % M = r then truncChoose ((q : ℤ) + n - 1 - ((kMap t : ℕ) : ℤ)) (n - 1)
          else 0) =
        ∑ t ∈ T with kMap t = k,
          if s t % M = r then truncChoose ((q : ℤ) + n - 1 - (k : ℤ)) (n - 1) else 0 :=
    Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, Finset.sum_const,
    smul_eq_mul, boundedDenumerant_eq_card_filter]

end ScalingAndBlock

/-! ### Residue-class quasipolynomials -/

section QuasiPolynomial

/-- The residue-class quasipolynomial `Q_{a, r}(X) ∈ ℚ[X]` agreeing with
`linearDenumerant a (q * Finset.univ.lcm a + r)` for all `q : ℕ`. -/
@[expose] public noncomputable def denumerantQuasiPoly {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    Polynomial ℚ :=
  ∑ k ∈ Finset.range n,
    Polynomial.C
      (boundedDenumerant a (fun i ↦ Finset.univ.lcm a / a i)
        ((r : ℤ) + k * Finset.univ.lcm a) : ℚ) *
      (binomPoly (n - 1)).comp (Polynomial.X + Polynomial.C (((n - 1 : ℤ) - k : ℤ) : ℚ))

/-- Definitional expansion of `Nat.denumerantQuasiPoly`. -/
public theorem denumerantQuasiPoly_def {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    denumerantQuasiPoly a r =
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (boundedDenumerant a (fun i ↦ Finset.univ.lcm a / a i)
            ((r : ℤ) + k * Finset.univ.lcm a) : ℚ) *
          (binomPoly (n - 1)).comp (Polynomial.X + Polynomial.C (((n - 1 : ℤ) - k : ℤ) : ℚ)) :=
  rfl

/-- At every `q : ℕ`, `denumerantQuasiPoly a r` evaluates to `(linearDenumerant a (q * M + r) : ℚ)`
where `M = Finset.univ.lcm a`. -/
public theorem denumerantQuasiPoly_eval_nat {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {r : ℕ} (hr : r < Finset.univ.lcm a) (q : ℕ) :
    (linearDenumerant a (q * Finset.univ.lcm a + r) : ℚ) =
      (denumerantQuasiPoly a r).eval (q : ℚ) := by
  rw [linearDenumerant_mul_lcm_add hn ha hr q, denumerantQuasiPoly_def, Polynomial.eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  let m : ℕ := q + n - 1 - k
  have hm_rat : (m : ℚ) = (q : ℚ) + ((n : ℚ) - 1 - (k : ℚ)) := by
    simp only [m]; push_cast [show 1 ≤ q + n by omega, show k ≤ q + n - 1 by omega, hn]; ring
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X]
  rw [← hm_rat, binomPoly_eval_nat, show (m : ℤ) = (q : ℤ) + n - 1 - k by simp only [m]; omega]

/-- Uniqueness of the residue-class quasipolynomial: any `P : Polynomial ℚ` agreeing with
`linearDenumerant a (q * Finset.univ.lcm a + r)` at all `q : ℕ` equals `denumerantQuasiPoly a r`. -/
public theorem denumerantQuasiPoly_unique {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {r : ℕ} (hr : r < Finset.univ.lcm a) {P : Polynomial ℚ}
    (hP : ∀ q : ℕ, (linearDenumerant a (q * Finset.univ.lcm a + r) : ℚ) = P.eval (q : ℚ)) :
    P = denumerantQuasiPoly a r := by
  refine Polynomial.eq_of_infinite_eval_eq P (denumerantQuasiPoly a r) ?_
  have hsub : Set.range (Nat.cast : ℕ → ℚ) ⊆
      {x : ℚ | P.eval x = (denumerantQuasiPoly a r).eval x} := by
    rintro _ ⟨q, rfl⟩; exact (hP q).symm.trans (denumerantQuasiPoly_eval_nat hn ha hr q)
  exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub

/-- Upper degree bound `(denumerantQuasiPoly a r).natDegree ≤ n - 1`. -/
public theorem denumerantQuasiPoly_natDegree_le {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    (denumerantQuasiPoly a r).natDegree ≤ n - 1 := by
  rw [denumerantQuasiPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
  rw [binomPoly_natDegree, Polynomial.natDegree_X_add_C, mul_one]

/-- Constant term evaluation `(denumerantQuasiPoly a r).eval 0 = (linearDenumerant a r : ℚ)` for
`1 ≤ n`, positive `a`, and `r < Finset.univ.lcm a`. -/
public theorem denumerantQuasiPoly_eval_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {r : ℕ} (hr : r < Finset.univ.lcm a) :
    (denumerantQuasiPoly a r).eval 0 = (linearDenumerant a r : ℚ) := by
  simpa using (denumerantQuasiPoly_eval_nat hn ha hr 0).symm

/-- Degree-`(n - 1)` coefficient of `Nat.denumerantQuasiPoly a r`. -/
public theorem denumerantQuasiPoly_coeff_top {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    (denumerantQuasiPoly a r).coeff (n - 1) =
      (∑ k ∈ Finset.range n,
        boundedDenumerant a (fun i ↦ Finset.univ.lcm a / a i)
          ((r : ℤ) + k * Finset.univ.lcm a) : ℚ) / ((n - 1).factorial : ℚ) := by
  rw [denumerantQuasiPoly_def, Polynomial.finsetSum_coeff, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let c : ℚ := (((n - 1 : ℤ) - k : ℤ) : ℚ)
  let p : Polynomial ℚ := (binomPoly (n - 1)).comp (Polynomial.X + Polynomial.C c)
  have hdeg_lin : (Polynomial.X + Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
  have hdeg_p : p.natDegree = n - 1 := by
    change ((binomPoly (n - 1)).comp (Polynomial.X + Polynomial.C c)).natDegree = n - 1
    rw [Polynomial.natDegree_comp, binomPoly_natDegree, hdeg_lin, mul_one]
  have hlc_p : p.leadingCoeff = ((n - 1).factorial : ℚ)⁻¹ := by
    change ((binomPoly (n - 1)).comp (Polynomial.X + Polynomial.C c)).leadingCoeff = _
    rw [Polynomial.leadingCoeff_comp (by rw [hdeg_lin]; decide), binomPoly_leadingCoeff,
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  rw [Polynomial.coeff_C_mul]
  conv_lhs => change _ * p.coeff (n - 1); rw [← hdeg_p, Polynomial.coeff_natDegree, hlc_p]

/-- In the coprime case `Finset.univ.gcd a = 1`, `denumerantQuasiPoly a r` has exact degree `n - 1`.
-/
public theorem denumerantQuasiPoly_natDegree_eq_of_gcd_eq_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : Finset.univ.gcd a = 1) {r : ℕ} (hr : r < Finset.univ.lcm a) :
    (denumerantQuasiPoly a r).natDegree = n - 1 := by
  refine le_antisymm (denumerantQuasiPoly_natDegree_le a r) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [denumerantQuasiPoly_coeff_top, ← Nat.cast_sum, sum_boundedDenumerant_lcm_eq hn ha hcop hr]
  have hdiv_pos : 0 < Finset.univ.lcm a ^ (n - 1) / ∏ i, a i :=
    Nat.div_pos (Nat.le_of_dvd (pow_pos (lcm_univ_pos ha) _) (prod_dvd_lcm_pow hn ha hcop))
      (Finset.prod_pos fun i _ ↦ ha i)
  exact div_ne_zero (by exact_mod_cast hdiv_pos.ne')
    (by exact_mod_cast Nat.factorial_ne_zero (n - 1))

/-- In the coprime case `Finset.univ.gcd a = 1`, the leading coefficient of
`denumerantQuasiPoly a r` equals
`((Finset.univ.lcm a : ℕ) : ℚ) ^ (n - 1) / ((∏ i, (a i : ℚ)) * ((n - 1).factorial : ℚ))`. -/
public theorem denumerantQuasiPoly_leadingCoeff_of_gcd_eq_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : Finset.univ.gcd a = 1) {r : ℕ} (hr : r < Finset.univ.lcm a) :
    (denumerantQuasiPoly a r).leadingCoeff =
      ((Finset.univ.lcm a : ℕ) : ℚ) ^ (n - 1) / ((∏ i, (a i : ℚ)) * ((n - 1).factorial : ℚ)) := by
  rw [Polynomial.leadingCoeff, denumerantQuasiPoly_natDegree_eq_of_gcd_eq_one hn ha hcop hr,
    denumerantQuasiPoly_coeff_top, ← Nat.cast_sum, sum_boundedDenumerant_lcm_eq hn ha hcop hr]
  have hprod_ne : ((∏ i, a i : ℕ) : ℚ) ≠ 0 :=
    by exact_mod_cast Nat.ne_of_gt (Finset.prod_pos fun i _ ↦ ha i)
  rw [Nat.cast_div (prod_dvd_lcm_pow hn ha hcop) hprod_ne, div_div]; push_cast; rfl

end QuasiPolynomial

/-! ### Schur's asymptotic theorem and error estimate -/

section Asymptotics

private lemma denumerant_eq_lead_add_lower {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : Finset.univ.gcd a = 1) (b : ℕ) :
    let M := Finset.univ.lcm a
    let L : ℝ := ((∏ i, (a i : ℝ)) * ((n - 1).factorial : ℝ))⁻¹
    (linearDenumerant a b : ℝ) =
      L * ((b - b % M : ℕ) : ℝ) ^ (n - 1) +
        ∑ j ∈ Finset.range (n - 1),
          ((denumerantQuasiPoly a (b % M)).coeff j : ℝ) * ((b / M : ℕ) : ℝ) ^ j := by
  intro M L
  have hr : b % M < M := Nat.mod_lt b (lcm_univ_pos ha)
  have hdm := Nat.div_add_mod b M
  have heval_rat :
      (linearDenumerant a b : ℚ) = (denumerantQuasiPoly a (b % M)).eval ((b / M : ℕ) : ℚ) := by
    have hbq : ((b / M : ℕ) : ℤ) * ((M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) = (b : ℤ) := by
      exact_mod_cast (by linarith [mul_comm M (b / M)] : b / M * M + b % M = b)
    conv_lhs => rw [← hbq]; exact denumerantQuasiPoly_eval_nat hn ha hr (b / M)
  have heval_sum : (denumerantQuasiPoly a (b % M)).eval ((b / M : ℕ) : ℚ) =
      (denumerantQuasiPoly a (b % M)).coeff (n - 1) * ((b / M : ℕ) : ℚ) ^ (n - 1) +
        ∑ j ∈ Finset.range (n - 1),
          (denumerantQuasiPoly a (b % M)).coeff j * ((b / M : ℕ) : ℚ) ^ j := by
    have hdeg_lt :=
      (denumerantQuasiPoly_natDegree_le a (b % M)).trans_lt (Nat.sub_lt hn Nat.zero_lt_one)
    have hr1 : ∑ j ∈ Finset.range n,
          (denumerantQuasiPoly a (b % M)).coeff j * ((b / M : ℕ) : ℚ) ^ j =
        ∑ j ∈ Finset.range (n - 1 + 1),
          (denumerantQuasiPoly a (b % M)).coeff j * ((b / M : ℕ) : ℚ) ^ j := by
      rw [Nat.sub_add_cancel hn]
    conv_lhs =>
      rw [Polynomial.as_sum_range' (denumerantQuasiPoly a (b % M)) n hdeg_lt,
        Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]; rw [hr1, Finset.sum_range_succ, add_comm]
  have htop_real : ((denumerantQuasiPoly a (b % M)).coeff (n - 1) : ℝ) = L * (M : ℝ) ^ (n - 1) := by
    have hlc := denumerantQuasiPoly_leadingCoeff_of_gcd_eq_one hn ha hcop hr
    rw [Polynomial.leadingCoeff, denumerantQuasiPoly_natDegree_eq_of_gcd_eq_one hn ha hcop hr]
      at hlc
    have hq := congrArg (Rat.cast : ℚ → ℝ) hlc; push_cast at hq; rw [hq, div_eq_mul_inv, mul_comm]
  have hbr : ((b - b % M : ℕ) : ℝ) = (M : ℝ) * ((b / M : ℕ) : ℝ) :=
    by exact_mod_cast (show b - b % M = M * (b / M) by omega)
  have hreal := congrArg (Rat.cast : ℚ → ℝ) (heval_rat.trans heval_sum)
  push_cast at hreal; rw [hreal, htop_real, hbr, mul_pow, mul_assoc]

private lemma abs_sum_coeff_mul_pow_le {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {b : ℕ} (hb : Finset.univ.lcm a ≤ b) :
    |∑ j ∈ Finset.range (n - 1),
        ((denumerantQuasiPoly a (b % Finset.univ.lcm a)).coeff j : ℝ) *
          ((b / Finset.univ.lcm a : ℕ) : ℝ) ^ j| ≤
      (∑ r ∈ Finset.range (Finset.univ.lcm a),
        ∑ j ∈ Finset.range (n - 1), |((denumerantQuasiPoly a r).coeff j : ℝ)|) *
        (b : ℝ) ^ (n - 2) := by
  let M := Finset.univ.lcm a
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) :=
    by exact_mod_cast Nat.one_le_of_lt (Nat.lt_of_lt_of_le (lcm_univ_pos ha) hb)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm :
      ∑ j ∈ Finset.range (n - 1),
          |((denumerantQuasiPoly a (b % M)).coeff j : ℝ) * ((b / M : ℕ) : ℝ) ^ j| ≤
        (∑ j ∈ Finset.range (n - 1),
          |((denumerantQuasiPoly a (b % M)).coeff j : ℝ)|) * (b : ℝ) ^ (n - 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((b / M : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.div_le_self b M) j).trans
      (pow_le_pow_right₀ hb_ge1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))) (abs_nonneg _)
  have hCr : ∑ j ∈ Finset.range (n - 1), |((denumerantQuasiPoly a (b % M)).coeff j : ℝ)| ≤
      ∑ r ∈ Finset.range M,
        ∑ j ∈ Finset.range (n - 1), |((denumerantQuasiPoly a r).coeff j : ℝ)| :=
    Finset.single_le_sum
      (f := fun r' ↦ ∑ j ∈ Finset.range (n - 1), |((denumerantQuasiPoly a r').coeff j : ℝ)|)
      (fun r' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt b (lcm_univ_pos ha)))
  exact hterm.trans (mul_le_mul_of_nonneg_right hCr (by positivity))

/-- **Schur's asymptotic theorem for linear denumerants**: for `1 ≤ n`, positive weights `a` with
`Finset.univ.gcd a = 1`, `linearDenumerant a b / b ^ (n - 1)` converges to
`((∏ i, a i) * (n - 1)!)⁻¹` as `b → ∞`. -/
public theorem tendsto_linearDenumerant_div_pow {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : Finset.univ.gcd a = 1) :
    Filter.Tendsto (fun b : ℕ ↦ (linearDenumerant a b : ℝ) / (b : ℝ) ^ (n - 1))
      Filter.atTop (nhds (((∏ i, (a i : ℝ)) * ((n - 1).factorial : ℝ))⁻¹)) := by
  let M : ℕ := Finset.univ.lcm a
  let L : ℝ := ((∏ i, (a i : ℝ)) * ((n - 1).factorial : ℝ))⁻¹
  let C : ℝ := ∑ r ∈ Finset.range M,
    ∑ j ∈ Finset.range (n - 1), |((denumerantQuasiPoly a r).coeff j : ℝ)|
  have hM_pos : 0 < M := lcm_univ_pos ha
  have hL_nn : 0 ≤ L := by positivity
  have hbounds : ∀ᶠ b : ℕ in Filter.atTop,
      L * (1 - (M : ℝ) / (b : ℝ)) ^ (n - 1) - C / (b : ℝ) ≤
        (linearDenumerant a b : ℝ) / (b : ℝ) ^ (n - 1) ∧
      (linearDenumerant a b : ℝ) / (b : ℝ) ^ (n - 1) ≤ L + C / (b : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨M, fun b hb ↦ ?_⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hM_pos hb
    have hbpow_pos : (0 : ℝ) < (b : ℝ) ^ (n - 1) := pow_pos hb_pos _
    let r := b % M
    have hr : r < M := Nat.mod_lt b hM_pos
    have hbr_ge : 1 - (M : ℝ) / (b : ℝ) ≤ ((b - r : ℕ) : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub (hr.le.trans hb), sub_div, div_self hb_pos.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hr.le) hb_pos.le) 1
    have hmain_ge : L * (1 - (M : ℝ) / (b : ℝ)) ^ (n - 1) ≤
        L * ((b - r : ℕ) : ℝ) ^ (n - 1) / (b : ℝ) ^ (n - 1) := by
      rw [mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sub_nonneg.mpr ((div_le_one hb_pos).mpr (by exact_mod_cast hb))) hbr_ge _) hL_nn
    have hmain_le : L * ((b - r : ℕ) : ℝ) ^ (n - 1) / (b : ℝ) ^ (n - 1) ≤ L := by
      rw [mul_div_assoc, ← div_pow]
      exact mul_le_of_le_one_right hL_nn (pow_le_one₀ (by positivity)
        ((div_le_one hb_pos).mpr (by exact_mod_cast Nat.sub_le b r)))
    have hCmul : C * (b : ℝ) ^ (n - 2) * (b : ℝ) = C * (b : ℝ) ^ (n - 1) := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp [C]
      · rw [mul_assoc, ← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have herr_div :
        |(∑ j ∈ Finset.range (n - 1),
            ((denumerantQuasiPoly a r).coeff j : ℝ) * ((b / M : ℕ) : ℝ) ^ j) /
            (b : ℝ) ^ (n - 1)| ≤ C / (b : ℝ) := by
      rw [abs_div, abs_of_pos hbpow_pos, div_le_div_iff₀ hbpow_pos hb_pos]
      exact (mul_le_mul_of_nonneg_right (abs_sum_coeff_mul_pow_le ha hb) hb_pos.le).trans_eq hCmul
    rw [denumerant_eq_lead_add_lower hn ha hcop b, add_div]
    exact ⟨by linarith [(abs_le.mp herr_div).1], by linarith [(abs_le.mp herr_div).2]⟩
  have hlower :
      Filter.Tendsto (fun b : ℕ ↦ L * (1 - (M : ℝ) / (b : ℝ)) ^ (n - 1) - C / (b : ℝ))
        Filter.atTop (nhds L) := by
    have hpow := (Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
      (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))).pow (n - 1)
    simpa using (tendsto_const_nhds.mul hpow).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  have hupper : Filter.Tendsto (fun b : ℕ ↦ L + C / (b : ℝ)) Filter.atTop (nhds L) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

private lemma pow_succ_sub_pow_succ_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    ∀ k : ℕ, x ^ (k + 1) - y ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (x - y) * x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_succ_sub_pow_succ_le hy hyx k
    have h1 : y * (x ^ (k + 1) - y ^ (k + 1)) ≤
        x * (((k + 1 : ℕ) : ℝ) * (x - y) * x ^ k) :=
      mul_le_mul hyx ih (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _)) (hy.trans hyx)
    have hsplit : x ^ (k + 2) - y ^ (k + 2) =
        (x - y) * x ^ (k + 1) + y * (x ^ (k + 1) - y ^ (k + 1)) := by ring
    have hrhs : (x - y) * x ^ (k + 1) + x * (((k + 1 : ℕ) : ℝ) * (x - y) * x ^ k) =
        ((k + 2 : ℕ) : ℝ) * (x - y) * x ^ (k + 1) := by push_cast; ring
    linarith

/-- **Power-saving error estimate** for `2 ≤ n` and positive coprime weights `a`:
`linearDenumerant a b = ((∏ i, a i) * (n - 1)!)⁻¹ * b ^ (n - 1) + O_a(b ^ (n - 2))` for `b ≥ 1`.
-/
public theorem exists_abs_linearDenumerant_sub_le {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : Finset.univ.gcd a = 1) :
    ∃ C > 0, ∀ b : ℕ, 1 ≤ b →
      |(linearDenumerant a b : ℝ) -
          ((∏ i, (a i : ℝ)) * ((n - 1).factorial : ℝ))⁻¹ * (b : ℝ) ^ (n - 1)| ≤
        C * (b : ℝ) ^ (n - 2) := by
  let M : ℕ := Finset.univ.lcm a
  let L : ℝ := ((∏ i, (a i : ℝ)) * ((n - 1).factorial : ℝ))⁻¹
  let C₁ : ℝ := ∑ r ∈ Finset.range M,
    ∑ j ∈ Finset.range (n - 1), |((denumerantQuasiPoly a r).coeff j : ℝ)|
  let C_hi : ℝ := L * ((n - 1 : ℕ) : ℝ) * (M : ℝ) + C₁
  let C_lo : ℝ :=
    ∑ b' ∈ Finset.range M, |(linearDenumerant a (b' : ℕ) : ℝ) - L * (b' : ℝ) ^ (n - 1)|
  let C : ℝ := C_hi + C_lo + 1
  have hM_pos : 0 < M := lcm_univ_pos ha
  have hL_nn : 0 ≤ L := by positivity
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hChi_nn : 0 ≤ C_hi := by positivity
  have hClo_nn : 0 ≤ C_lo := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C, by positivity, fun b hb1 ↦ ?_⟩
  have hb_pow_ge1 : 1 ≤ (b : ℝ) ^ (n - 2) := one_le_pow₀ (by exact_mod_cast hb1)
  by_cases hbM : M ≤ b
  · rw [denumerant_eq_lead_add_lower (by omega) ha hcop b]
    let r := b % M
    have hr : r < M := Nat.mod_lt b hM_pos
    have hbr_le : ((b - r : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b r
    have hdiff : (b : ℝ) ^ (n - 1) - ((b - r : ℕ) : ℝ) ^ (n - 1) ≤
        ((n - 1 : ℕ) : ℝ) * (M : ℝ) * (b : ℝ) ^ (n - 2) := by
      have hstep := pow_succ_sub_pow_succ_le (Nat.cast_nonneg _) hbr_le (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega,
        show (b : ℝ) - ((b - r : ℕ) : ℝ) = (r : ℝ) from by
          rw [Nat.cast_sub (hr.le.trans hbM)]; ring] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.le) (Nat.cast_nonneg _)) (by positivity))
    have hmain_abs : |L * ((b - r : ℕ) : ℝ) ^ (n - 1) - L * (b : ℝ) ^ (n - 1)| ≤
        L * ((n - 1 : ℕ) : ℝ) * (M : ℝ) * (b : ℝ) ^ (n - 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hL_nn, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hbr_le _))]
      exact (mul_le_mul_of_nonneg_left hdiff hL_nn).trans_eq (by ring)
    have herr := abs_sum_coeff_mul_pow_le ha hbM
    have habs := abs_add_le (L * ((b - r : ℕ) : ℝ) ^ (n - 1) - L * (b : ℝ) ^ (n - 1))
      (∑ j ∈ Finset.range (n - 1),
        ((denumerantQuasiPoly a r).coeff j : ℝ) * ((b / M : ℕ) : ℝ) ^ j)
    have htri : |L * ((b - r : ℕ) : ℝ) ^ (n - 1) +
          (∑ j ∈ Finset.range (n - 1),
            ((denumerantQuasiPoly a r).coeff j : ℝ) * ((b / M : ℕ) : ℝ) ^ j) -
          L * (b : ℝ) ^ (n - 1)| ≤ C_hi * (b : ℝ) ^ (n - 2) := by
      rw [add_sub_right_comm]
      have hchi : (L * ((n - 1 : ℕ) : ℝ) * (M : ℝ) + C₁) * (b : ℝ) ^ (n - 2) =
          C_hi * (b : ℝ) ^ (n - 2) := rfl
      linarith
    exact htri.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · push Not at hbM
    have hle_Clo : |(linearDenumerant a (b : ℕ) : ℝ) - L * (b : ℝ) ^ (n - 1)| ≤ C_lo :=
      Finset.single_le_sum (s := Finset.range M)
        (f := fun b' : ℕ ↦ |(linearDenumerant a (b' : ℕ) : ℝ) - L * (b' : ℝ) ^ (n - 1)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hbM)
    exact (show |(linearDenumerant a (b : ℕ) : ℝ) - L * (b : ℝ) ^ (n - 1)| ≤ C by linarith).trans
      (le_mul_of_one_le_right (by positivity) hb_pow_ge1)

/-- **Eventual representability**: for `1 ≤ n` and positive coprime weights `a`
(`Finset.univ.gcd a = 1`), `0 < linearDenumerant a b` holds for all sufficiently large `b : ℕ`.
-/
public theorem eventually_linearDenumerant_pos {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : Finset.univ.gcd a = 1) :
    ∀ᶠ b : ℕ in Filter.atTop, 0 < linearDenumerant a b := by
  let L : ℝ := ((∏ i, (a i : ℝ)) * ((n - 1).factorial : ℝ))⁻¹
  have hprod_pos : 0 < ∏ i, (a i : ℝ) := Finset.prod_pos fun i _ ↦ by exact_mod_cast ha i
  have hL_pos : 0 < L := by positivity
  have hpos_div : ∀ᶠ b : ℕ in Filter.atTop, 0 < (linearDenumerant a b : ℝ) / (b : ℝ) ^ (n - 1) :=
    (tendsto_linearDenumerant_div_pow hn ha hcop).eventually (lt_mem_nhds hL_pos)
  filter_upwards [hpos_div, Filter.eventually_ge_atTop 1] with b hdiv hb1
  have hbpow_pos : (0 : ℝ) < (b : ℝ) ^ (n - 1) := pow_pos (by exact_mod_cast hb1) _
  exact_mod_cast (div_pos_iff_of_pos_right hbpow_pos).mp hdiv

end Asymptotics

/-! ### Concrete low-dimensional examples -/

section Examples

private lemma lcm_fin_two (a : Fin 2 → ℕ) : Finset.univ.lcm a = Nat.lcm (a 0) (a 1) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide,
    Finset.lcm_insert, Finset.lcm_singleton, normalize_eq]; rfl

private lemma lcm_fin_three (a : Fin 3 → ℕ) :
    Finset.univ.lcm a = Nat.lcm (a 0) (Nat.lcm (a 1) (a 2)) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide,
    Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton, normalize_eq]; rfl

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  Fin.forall_fin_succ.trans (and_congr_right fun _ ↦ Fin.forall_fin_two)

private lemma box23_eq_one {b : ℤ} (u v : ℕ) (hu : u < 3) (hv : v < 2)
    (hsum : (2 : ℤ) * u + 3 * v = b)
    (huniq : ∀ x0 x1 : ℕ, x0 < 3 → x1 < 2 → (2 : ℤ) * x0 + 3 * x1 = b → x0 = u ∧ x1 = v) :
    boundedDenumerant ![2, 3]
      (fun i ↦ Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) / ![2, 3] i) b = 1 := by
  have hlcm : Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) = 6 := by rw [lcm_fin_two]; decide
  have hset : boundedDenumerantSet ![2, 3]
      (fun i ↦ Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) / ![2, 3] i) b = {![u, v]} := by
    ext x
    simp only [mem_boundedDenumerantSet_iff, hlcm, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hs⟩
      obtain ⟨rfl, rfl⟩ := huniq (x 0) (x 1) (by omega) (by omega) (by exact_mod_cast hs)
      ext i; fin_cases i <;> rfl
    · rintro rfl; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hsum⟩
  rw [boundedDenumerant_def, hset, Set.ncard_singleton]

private lemma box23_eq_zero {b : ℤ}
    (hno : ∀ x0 x1 : ℕ, x0 < 3 → x1 < 2 → (2 : ℤ) * x0 + 3 * x1 ≠ b) :
    boundedDenumerant ![2, 3]
      (fun i ↦ Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) / ![2, 3] i) b = 0 := by
  have hlcm : Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) = 6 := by rw [lcm_fin_two]; decide
  have hset : boundedDenumerantSet ![2, 3]
      (fun i ↦ Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) / ![2, 3] i) b = ∅ := by
    ext x
    simp only [mem_boundedDenumerantSet_iff, hlcm, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx0, hx1⟩, hs⟩; exact hno (x 0) (x 1) (by omega) (by omega) (by exact_mod_cast hs)
  rw [boundedDenumerant_def, hset, Set.ncard_empty]

/-- Explicit quasipolynomials for weight vector `![2, 3]` modulo `6`: `Polynomial.X` for residue
`1` and `Polynomial.X + 1` for residues `0, 2, 3, 4, 5`. -/
public theorem denumerantQuasiPoly_two_three :
    denumerantQuasiPoly ![2, 3] 1 = Polynomial.X ∧
      ∀ r ∈ ({0, 2, 3, 4, 5} : Finset ℕ),
        denumerantQuasiPoly ![2, 3] r = Polynomial.X + 1 := by
  have hlcm : Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) = 6 := by rw [lcm_fin_two]; decide
  have hexp (r : ℕ) :
      denumerantQuasiPoly ![2, 3] r =
        Polynomial.C ((boundedDenumerant ![2, 3]
            (fun i ↦ Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) / ![2, 3] i) (r : ℤ) : ℚ)) *
            (Polynomial.X + 1) +
          Polynomial.C ((boundedDenumerant ![2, 3]
            (fun i ↦ Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) / ![2, 3] i)
            ((r : ℤ) + 6) : ℚ)) * Polynomial.X := by
    rw [denumerantQuasiPoly_def, Finset.sum_range_succ, Finset.sum_range_one, hlcm]
    have hb1 : binomPoly 1 = Polynomial.X := by rw [binomPoly_def, Finset.prod_range_one]; simp
    simp only [Nat.add_one_sub_one, hb1, Polynomial.X_comp]; norm_num
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [hexp 1, box23_eq_zero (by omega),
      box23_eq_one 2 1 (by omega) (by omega) (by norm_num) (by omega)]; simp
  · fin_cases hr <;> [
      rw [hexp, box23_eq_one 0 0 (by omega) (by omega) (by norm_num) (by omega),
        box23_eq_zero (by omega)];
      rw [hexp, box23_eq_one 1 0 (by omega) (by omega) (by norm_num) (by omega),
        box23_eq_zero (by omega)];
      rw [hexp, box23_eq_one 0 1 (by omega) (by omega) (by norm_num) (by omega),
        box23_eq_zero (by omega)];
      rw [hexp, box23_eq_one 2 0 (by omega) (by omega) (by norm_num) (by omega),
        box23_eq_zero (by omega)];
      rw [hexp, box23_eq_one 1 1 (by omega) (by omega) (by norm_num) (by omega),
        box23_eq_zero (by omega)]] <;> simp

/-- Explicit evaluation `linearDenumerant ![2, 3] (6 * q + 1) = q` for every `q : ℕ`. -/
public theorem linearDenumerant_two_three_six_mul_add_one (q : ℕ) :
    linearDenumerant ![2, 3] (6 * q + 1) = q := by
  have ha : ∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) i := by decide
  have hlcm : Finset.univ.lcm (![2, 3] : Fin 2 → ℕ) = 6 := by rw [lcm_fin_two]; decide
  have hrat : (linearDenumerant ![2, 3] (6 * q + 1) : ℚ) = (q : ℚ) := by
    have h := denumerantQuasiPoly_eval_nat (n := 2) (by decide) ha (r := 1)
      (by rw [hlcm]; decide) q
    rw [hlcm] at h
    rw [show (6 : ℤ) * (q : ℤ) + 1 = (q : ℤ) * ((6 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) by push_cast; ring,
      h, denumerantQuasiPoly_two_three.1, Polynomial.eval_X]
  exact_mod_cast hrat

private lemma box123_mem_iff (x : Fin 3 → ℕ) (b : ℤ) :
    x ∈ boundedDenumerantSet ![1, 2, 3]
        (fun i ↦ Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) / ![1, 2, 3] i) b ↔
      (x 0 < 6 ∧ x 1 < 3 ∧ x 2 < 2) ∧ (x 0 : ℤ) + 2 * x 1 + 3 * x 2 = b := by
  have hlcm : Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) = 6 := by rw [lcm_fin_three]; decide
  rw [mem_boundedDenumerantSet_iff, hlcm, forall_fin_three, Fin.sum_univ_three]
  have ha0 : ((![1, 2, 3] : Fin 3 → ℕ) 0 : ℤ) = 1 := rfl
  have ha1 : ((![1, 2, 3] : Fin 3 → ℕ) 1 : ℤ) = 2 := rfl
  have ha2 : ((![1, 2, 3] : Fin 3 → ℕ) 2 : ℤ) = 3 := rfl
  have hd0 : 6 / (![1, 2, 3] : Fin 3 → ℕ) 0 = 6 := rfl
  have hd1 : 6 / (![1, 2, 3] : Fin 3 → ℕ) 1 = 3 := rfl
  have hd2 : 6 / (![1, 2, 3] : Fin 3 → ℕ) 2 = 2 := rfl
  rw [ha0, ha1, ha2, hd0, hd1, hd2, one_mul]

private lemma box123_eq_one {b : ℤ} (u v w : ℕ) (hu : u < 6) (hv : v < 3) (hw : w < 2)
    (hsum : (u : ℤ) + 2 * v + 3 * w = b)
    (huniq : ∀ x0 x1 x2 : ℕ, x0 < 6 → x1 < 3 → x2 < 2 →
      (x0 : ℤ) + 2 * x1 + 3 * x2 = b → x0 = u ∧ x1 = v ∧ x2 = w) :
    boundedDenumerant ![1, 2, 3]
      (fun i ↦ Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) / ![1, 2, 3] i) b = 1 := by
  have hset : boundedDenumerantSet ![1, 2, 3]
      (fun i ↦ Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) / ![1, 2, 3] i) b = {![u, v, w]} := by
    ext x; rw [box123_mem_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1, hx2⟩, hs⟩
      obtain ⟨rfl, rfl, rfl⟩ := huniq (x 0) (x 1) (x 2) hx0 hx1 hx2 hs
      ext i; fin_cases i <;> rfl
    · rintro rfl; exact ⟨⟨hu, hv, hw⟩, hsum⟩
  rw [boundedDenumerant_def, hset, Set.ncard_singleton]

/-- Explicit quasipolynomial `denumerantQuasiPoly ![1, 2, 3] 0 = 3 * X ^ 2 + 3 * X + 1`. -/
public theorem denumerantQuasiPoly_one_two_three :
    denumerantQuasiPoly ![1, 2, 3] 0 = 3 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1 := by
  have hlcm : Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) = 6 := by rw [lcm_fin_three]; decide
  have hb0 := box123_eq_one (b := 0) 0 0 0 (by omega) (by omega) (by omega) (by norm_num) (by omega)
  have hb12 :=
    box123_eq_one (b := 12) 5 2 1 (by omega) (by omega) (by omega) (by norm_num) (by omega)
  have hb6 : boundedDenumerant ![1, 2, 3]
      (fun i ↦ Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) / ![1, 2, 3] i) 6 = 4 := by
    have hset : boundedDenumerantSet ![1, 2, 3]
        (fun i ↦ Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) / ![1, 2, 3] i) 6 =
        {![4, 1, 0], ![2, 2, 0], ![3, 0, 1], ![1, 1, 1]} := by
      ext x
      rw [box123_mem_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hx0, hx1, hx2⟩, hs⟩
        have hcases : (x 0 = 4 ∧ x 1 = 1 ∧ x 2 = 0) ∨ (x 0 = 2 ∧ x 1 = 2 ∧ x 2 = 0) ∨
            (x 0 = 3 ∧ x 1 = 0 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) := by omega
        rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
      · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨⟨by decide, by decide, by decide⟩, by decide⟩
    rw [boundedDenumerant_def, hset,
      Set.ncard_insert_of_notMem (by simp [funext_iff, forall_fin_three]),
      Set.ncard_insert_of_notMem (by simp [funext_iff, forall_fin_three]),
      Set.ncard_insert_of_notMem (by simp [funext_iff, forall_fin_three]),
      Set.ncard_singleton]
  have hb2 : binomPoly 2 = Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X * (Polynomial.X - 1)) := by
    rw [binomPoly_def, Finset.prod_range_succ, Finset.prod_range_one]; norm_num [Nat.factorial]
  rw [hlcm] at hb0 hb6 hb12
  rw [denumerantQuasiPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hlcm]
  simp only [Nat.cast_zero, zero_add, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [show (2 : ℤ) * 6 = 12 by norm_num, hb0, hb6, hb12, hb2]
  have h1 : (((((0 : ℕ).succ.succ.succ : ℕ) : ℤ) - 1 - 0 : ℤ) : ℚ) = 2 := by norm_num
  have h2 : (((((0 : ℕ).succ.succ.succ : ℕ) : ℤ) - 1 - 1 : ℤ) : ℚ) = 1 := by norm_num
  have h3 : (((((0 : ℕ).succ.succ.succ : ℕ) : ℤ) - 1 - 2 : ℤ) : ℚ) = 0 := by norm_num
  have hC1 : Polynomial.C (1 : ℚ) = 1 := map_one _
  have hC2 : Polynomial.C (2 : ℚ) = 2 := map_ofNat _ 2
  have hC4 : Polynomial.C (4 : ℚ) = 4 := map_ofNat _ 4
  have hC0 : Polynomial.C (0 : ℚ) = 0 := map_zero _
  have hhalf : Polynomial.C (2⁻¹ : ℚ) * 2 = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
  rw [h1, h2, h3]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Nat.cast_one, Nat.cast_ofNat, hC1, hC2, hC4, hC0]
  apply mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0)
  calc (2 : Polynomial ℚ) *
          (1 * (Polynomial.C (2⁻¹ : ℚ) * ((Polynomial.X + 2) * (Polynomial.X + 2 - 1))) +
            4 * (Polynomial.C (2⁻¹ : ℚ) * ((Polynomial.X + 1) * (Polynomial.X + 1 - 1))) +
            1 * (Polynomial.C (2⁻¹ : ℚ) * ((Polynomial.X + 0) * (Polynomial.X + 0 - 1))))
      = (Polynomial.C (2⁻¹ : ℚ) * 2) * ((Polynomial.X + 2) * (Polynomial.X + 1) +
          4 * ((Polynomial.X + 1) * Polynomial.X) + Polynomial.X * (Polynomial.X - 1)) := by
          ring
    _ = 2 * (3 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) := by rw [hhalf]; ring

/-- Explicit evaluation `linearDenumerant ![1, 2, 3] (6 * q) = 3 * q ^ 2 + 3 * q + 1` for every
`q : ℕ`. -/
public theorem linearDenumerant_one_two_three_six_mul (q : ℕ) :
    linearDenumerant ![1, 2, 3] (6 * q) = 3 * q ^ 2 + 3 * q + 1 := by
  have ha : ∀ i : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℕ) i := by decide
  have hlcm : Finset.univ.lcm (![1, 2, 3] : Fin 3 → ℕ) = 6 := by rw [lcm_fin_three]; decide
  have hrat : (linearDenumerant ![1, 2, 3] (6 * q) : ℚ) = ((3 * q ^ 2 + 3 * q + 1 : ℕ) : ℚ) := by
    have h := denumerantQuasiPoly_eval_nat (n := 3) (by decide) ha (r := 0)
      (by rw [hlcm]; decide) q
    rw [hlcm] at h
    rw [show (6 : ℤ) * (q : ℤ) = (q : ℤ) * ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) by push_cast; ring,
      h, denumerantQuasiPoly_one_two_three]
    simp
  exact_mod_cast hrat

end Examples

end Nat
