module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.StridePolynomial
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Radix-$p$ Weight Factors and Massey–Costello–Justesen Polynomial Weight Bounds

This module formalizes the radix-$p$ weight factor $P_t = \prod_i (t_i + 1)$ attached to the
base-$p$ expansion $t = \sum_i t_i p^i$ and proves the exact Hamming weight of $(X - 1)^t$, the
Massey–Costello–Justesen lower bound for multiples of $(X - 1)^t$ not divisible by $(X - 1)^{t+1}$,
and the stride-$l$ lower bound $P_t \cdot w_H(v \bmod (X^l - 1)) \le w_H((X^l - 1)^t v)$ over an
arbitrary field $F$ of prime characteristic $p$.

## Main declarations

* `InformationTheory.radixWeightFactor`, `InformationTheory.radixWeightFactor_def`,
  `InformationTheory.radixWeightFactor_zero`, `InformationTheory.radixWeightFactor_pos`,
  `InformationTheory.radixWeightFactor_eq_mod_add_one_mul_div`,
  `InformationTheory.radixWeightFactor_of_lt`,
  `InformationTheory.two_le_radixWeightFactor_of_pos`: definition, positivity, base-$p$ recurrence,
  and lower bound $P_t \ge 2$ for $t \ge 1$.
* `InformationTheory.card_support_X_sub_one_pow_eq_radixWeightFactor`,
  `InformationTheory.hammingNorm_polyToCodeword_eq_card_support`,
  `InformationTheory.hammingNorm_polyToCodeword_X_sub_one_pow`: exact support cardinality and
  codeword Hamming weight of $(X - 1)^t$ in prime characteristic $p$.
* `InformationTheory.add_one_le_card_support_of_X_sub_one_pow_dvd`,
  `InformationTheory.radixWeightFactor_le_card_support_of_X_sub_one_pow_mul`,
  `InformationTheory.radixWeightFactor_le_card_support_of_X_sub_one_pow_dvd_of_not_dvd`,
  `InformationTheory.radixWeightFactor_le_card_support_of_X_sub_one_pow_dvd`: the
  Massey–Costello–Justesen lower bound on polynomial support sizes.
* `InformationTheory.radixWeightFactor_mul_le_card_support_of_X_pow_sub_one_pow_mul`,
  `InformationTheory.radixWeightFactor_mul_le_hammingNorm_of_X_pow_sub_one_pow_mul`: stride-$l$
  product lower bounds on support cardinality and codeword Hamming weight.
* `InformationTheory.radixWeightFactor_witness_zmod_three_four`,
  `InformationTheory.radixWeightFactor_witness_stride_zmod_five`: concrete non-vacuity and
  sharpness witnesses over `ZMod 3` and `ZMod 5`.

## References

* Junru Ma, Jinquan Luo, *MDS Symbol-Pair Codes from Repeated-Root Cyclic Codes*,
  arXiv:2012.05050 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace InformationTheory

section RadixWeightFactor

/-- The radix-`p` weight factor `P_t = ∏_i (t_i + 1)` from the base-`p` digits of `t`. -/
def radixWeightFactor (p t : ℕ) : ℕ := ((Nat.digits p t).map (· + 1)).prod

/-- Definitional expansion of `radixWeightFactor`. -/
theorem radixWeightFactor_def (p t : ℕ) :
    radixWeightFactor p t = ((Nat.digits p t).map (· + 1)).prod := by rfl

/-- At `t = 0`, `radixWeightFactor p 0 = 1`. -/
@[simp, grind =] theorem radixWeightFactor_zero (p : ℕ) : radixWeightFactor p 0 = 1 := by
  simp [radixWeightFactor_def]

/-- `radixWeightFactor p t` is always strictly positive. -/
theorem radixWeightFactor_pos (p t : ℕ) : 0 < radixWeightFactor p t := by
  rw [radixWeightFactor_def]
  refine List.prod_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    exact Nat.succ_pos d

/-- Digit recurrence (`2 ≤ p`):
`radixWeightFactor p t = (t % p + 1) * radixWeightFactor p (t / p)`. -/
theorem radixWeightFactor_eq_mod_add_one_mul_div {p t : ℕ} (hp : 2 ≤ p) :
    radixWeightFactor p t = (t % p + 1) * radixWeightFactor p (t / p) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [radixWeightFactor_def, Nat.digits_def' hp ht, List.map_cons, List.prod_cons,
      ← radixWeightFactor_def]

/-- For `t < p` (`2 ≤ p`), `radixWeightFactor p t = t + 1`. -/
theorem radixWeightFactor_of_lt {p t : ℕ} (hp : 2 ≤ p) (ht : t < p) :
    radixWeightFactor p t = t + 1 := by
  rw [radixWeightFactor_eq_mod_add_one_mul_div hp, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht,
    radixWeightFactor_zero, mul_one]

/-- For `t ≥ 1` and `2 ≤ p`, `2 ≤ radixWeightFactor p t`. -/
theorem two_le_radixWeightFactor_of_pos {p t : ℕ} (hp : 2 ≤ p) (ht : 0 < t) :
    2 ≤ radixWeightFactor p t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [radixWeightFactor_eq_mod_add_one_mul_div hp]
    by_cases hmod : t % p = 0
    · have hdiv_pos : 0 < t / p := by
        rcases Nat.eq_zero_or_pos (t / p) with h0 | hpos
        · have hdiv := Nat.div_add_mod t p
          rw [h0, mul_zero, hmod, add_zero] at hdiv
          omega
        · exact hpos
      have h2 := ih (t / p) (Nat.div_lt_self ht hp) hdiv_pos
      exact Nat.mul_le_mul (Nat.le_add_left 1 (t % p)) h2
    · have hmod2 : 2 ≤ t % p + 1 := by omega
      exact Nat.mul_le_mul hmod2 (radixWeightFactor_pos p (t / p))

private lemma X_sub_one_pow_char_mul {R : Type*} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    (q : ℕ) : (X - 1 : R[X]) ^ (p * q) = (X ^ p - 1) ^ q := by
  rw [pow_mul, sub_pow_char, one_pow]

private lemma prime_le_of_dvd_factorial {p r : ℕ} (hp : p.Prime) (hdvd : p ∣ r.factorial) :
    p ≤ r := by
  induction r with
  | zero =>
    have h1 := Nat.le_of_dvd Nat.one_pos hdvd
    have h2 := hp.two_le
    omega
  | succ r ih =>
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos r) h1
    · exact Nat.le_succ_of_le (ih h2)

private lemma coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma coeff_X_sub_one_pow_ne_zero_of_le {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [hp : Fact p.Prime] {r j : ℕ} (hr : r < p) (hjr : j ≤ r) :
    ((X - 1 : F[X]) ^ r).coeff j ≠ 0 := by
  have hexp : (X - 1 : F[X]) ^ r =
      ∑ m ∈ Finset.range (r + 1), X ^ m * (-1 : F[X]) ^ (r - m) * (r.choose m : F[X]) := by
    simpa only [sub_eq_add_neg] using (Commute.all (X : F[X]) (-1 : F[X])).add_pow r
  have hcoeff : ((X - 1 : F[X]) ^ r).coeff j = (-1 : F) ^ (r - j) * (r.choose j : F) := by
    have hterm : ∀ m,
        X ^ m * (-1 : F[X]) ^ (r - m) * (r.choose m : F[X]) =
          C ((-1 : F) ^ (r - m) * (r.choose m : F)) * X ^ m := fun m ↦ by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [hexp, coeff_sum, Finset.sum_eq_single j
      (fun m _ hmj ↦ by
        rw [hterm m, coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmj)
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr)) hmem),
      hterm j, coeff_C_mul_X_pow]
    simp only [↓reduceIte]
  rw [hcoeff]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [ne_eq, CharP.cast_eq_zero_iff F p]
  intro hdvd
  have hfac := Nat.choose_mul_factorial_mul_factorial hjr
  have hdvd_fac : p ∣ r.factorial := by
    rw [← hfac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact not_le_of_gt hr (prime_le_of_dvd_factorial hp.out hdvd_fac)

private lemma stridePoly_of_natDegree_lt {R : Type*} [Semiring R] {l j : ℕ} (hl : 0 < l)
    {f : R[X]} (hf : f.natDegree < l) : stridePoly l j f = C (f.coeff j) := by
  ext k
  rw [coeff_stridePoly hl, coeff_C]
  split_ifs with hk
  · subst hk; simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have : 1 * l ≤ k * l := Nat.mul_le_mul_right l (Nat.pos_of_ne_zero hk)
    omega

private lemma support_C_mul_eq {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (f : F[X]) :
    (C c * f).support = f.support := by
  ext k; simp [mem_support_iff, coeff_C_mul, hc]

/-- In prime characteristic `p`, `((X - 1 : F[X]) ^ t).support.card = radixWeightFactor p t`. -/
theorem card_support_X_sub_one_pow_eq_radixWeightFactor {F : Type*} [Field F] (p : ℕ) [CharP F p]
    [hp : Fact p.Prime] (t : ℕ) :
    ((X - 1 : F[X]) ^ t).support.card = radixWeightFactor p t := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_two : 2 ≤ p := hp.out.two_le
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have h1 : (1 : F[X]).support = {0} := by
        ext k; rw [mem_support_iff, Finset.mem_singleton, coeff_one]
        by_cases hk : k = 0 <;> simp [hk]
      simp [h1]
    · set q := t / p
      set r := t % p
      have hr_lt : r < p := Nat.mod_lt t hp_pos
      have hq_lt : q < t := Nat.div_lt_self ht_pos hp_two
      have ht_eq : t = p * q + r := (Nat.div_add_mod t p).symm
      have hpow_eq : (X - 1 : F[X]) ^ t = (X ^ p - 1) ^ q * (X - 1) ^ r := by
        conv_lhs => rw [ht_eq, pow_add, X_sub_one_pow_char_mul p q]
      have hr_deg_eq : ((X - 1 : F[X]) ^ r).natDegree = r := by
        have hmon : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
        have hdeg1 : (X - 1 : F[X]).natDegree = 1 := by
          simpa only [C_1] using natDegree_X_sub_C (1 : F)
        rw [hmon.natDegree_pow, hdeg1, mul_one]
      have hr_deg : ((X - 1 : F[X]) ^ r).natDegree < p := hr_deg_eq.trans_lt hr_lt
      rw [card_support_eq_sum_card_support_stridePoly hp_pos ((X - 1 : F[X]) ^ t),
        radixWeightFactor_eq_mod_add_one_mul_div hp_two, ← ih q hq_lt]
      have hsplit : Finset.range p = Finset.range (r + 1) ∪ Finset.Ico (r + 1) p := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) p) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have := Finset.mem_range.mp hj1
        have := (Finset.mem_Ico.mp hj2).1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsum1 :
          ∑ j ∈ Finset.range (r + 1), (stridePoly p j ((X - 1 : F[X]) ^ t)).support.card =
            (r + 1) * ((X - 1 : F[X]) ^ q).support.card := by
        have hconst : ∀ j ∈ Finset.range (r + 1),
            (stridePoly p j ((X - 1 : F[X]) ^ t)).support.card =
              ((X - 1 : F[X]) ^ q).support.card := by
          intro j hj
          have hj_le : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hj_lt : j < p := lt_of_le_of_lt hj_le hr_lt
          rw [hpow_eq, stridePoly_X_pow_sub_one_pow_mul hp_pos hj_lt,
            stridePoly_of_natDegree_lt hp_pos hr_deg, mul_comm,
            support_C_mul_eq (coeff_X_sub_one_pow_ne_zero_of_le hr_lt hj_le)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hsum2 :
          ∑ j ∈ Finset.Ico (r + 1) p, (stridePoly p j ((X - 1 : F[X]) ^ t)).support.card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_bounds := Finset.mem_Ico.mp hj
        have hcoeff0 : ((X - 1 : F[X]) ^ r).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hr_deg_eq.trans_lt hj_bounds.1)
        rw [hpow_eq, stridePoly_X_pow_sub_one_pow_mul hp_pos hj_bounds.2,
          stridePoly_of_natDegree_lt hp_pos hr_deg, hcoeff0, map_zero, mul_zero,
          support_zero, Finset.card_empty]
      rw [hsum1, hsum2, add_zero]

/-- For `f.degree < n`, `hammingNorm (TauCeti.polyToCodeword n f) = f.support.card`. -/
theorem hammingNorm_polyToCodeword_eq_card_support {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    {f : R[X]} (hf : f.degree < (n : WithBot ℕ)) :
    hammingNorm (TauCeti.polyToCodeword n f) = f.support.card := by
  rw [hammingNorm]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      TauCeti.polyToCodeword_apply, mem_support_iff] using hi
  · intro k hk
    have hk_ne : f.coeff k ≠ 0 := mem_support_iff.mp hk
    have hk_lt : k < n := by
      by_contra hge
      exact hk_ne (Polynomial.coeff_eq_zero_of_degree_lt
        (hf.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hge))))
    refine ⟨⟨k, hk_lt⟩, ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.polyToCodeword_apply]
      using hk_ne

/-- For `r < p`, `A ≠ 0`, `A.natDegree < p`, and `(X - 1) ^ r ∣ A`, `r + 1 ≤ A.support.card`. -/
theorem add_one_le_card_support_of_X_sub_one_pow_dvd {F : Type*} [Field F] {p : ℕ} [CharP F p]
    {r : ℕ} (hr : r < p) {A : F[X]} (hA0 : A ≠ 0) (hAdeg : A.natDegree < p)
    (hdvd : (X - 1) ^ r ∣ A) : r + 1 ≤ A.support.card := by
  induction r generalizing A with
  | zero => exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hA0)
  | succ r ih =>
    set m := A.natTrailingDegree
    obtain ⟨B, hAB⟩ : (X : F[X]) ^ m ∣ A :=
      Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    have hB0 : B ≠ 0 := fun h ↦ hA0 (by simp [hAB, h])
    have hB_coeff0 : B.coeff 0 ≠ 0 := by
      have htrail : A.coeff (0 + m) ≠ 0 := by
        rw [zero_add]; exact Polynomial.trailingCoeff_ne_zero.mpr hA0
      rwa [hAB, coeff_X_pow_mul] at htrail
    have hB_card : B.support.card = A.support.card := by
      rw [hAB]
      refine Finset.card_bij (fun k _ ↦ k + m)
        (fun k hk ↦ by rw [mem_support_iff, coeff_X_pow_mul]; exact mem_support_iff.mp hk)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun j hj ↦ ?_)
      rw [mem_support_iff, coeff_X_pow_mul'] at hj
      exact if hmj : m ≤ j then
        ⟨j - m, mem_support_iff.mpr (by rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hmj h)] at hj),
          Nat.sub_add_cancel hmj⟩
      else absurd (ite_eq_right_iff.mpr (fun h ↦ absurd h hmj)) hj
    have hB_deg : B.natDegree < p := by
      have hle : B.natDegree ≤ A.natDegree := by
        rw [hAB, natDegree_mul (pow_ne_zero m X_ne_zero) hB0]; omega
      exact lt_of_le_of_lt hle hAdeg
    have hcop_base : IsCoprime (X : F[X]) (X - 1) := ⟨1, -1, by ring⟩
    have hcop : IsCoprime (X ^ m : F[X]) ((X - 1) ^ (r + 1)) := hcop_base.pow_left.pow_right
    have hdvd_B : (X - 1) ^ (r + 1) ∣ B := by
      rw [hAB] at hdvd; exact hcop.symm.dvd_of_dvd_mul_left hdvd
    have hB_pos_deg : 1 ≤ B.natDegree := by
      have hmon_X1 : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
      have hdeg_X1 : (X - 1 : F[X]).natDegree = 1 := by
        simpa only [C_1] using natDegree_X_sub_C (1 : F)
      have h1 : ((X - 1 : F[X]) ^ (r + 1)).natDegree = r + 1 := by
        rw [hmon_X1.natDegree_pow, hdeg_X1, mul_one]
      have hle := Polynomial.natDegree_le_of_dvd hdvd_B hB0
      omega
    have hderiv_ne : B.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun P : F[X] ↦ P.coeff (B.natDegree - 1)) h0
      rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hB_pos_deg] at hc
      have hcast_ne : ((B.natDegree - 1 : ℕ) + 1 : F) ≠ 0 := by
        have hcast_eq : ((B.natDegree - 1 : ℕ) + 1 : F) = (B.natDegree : F) := by
          nth_rw 2 [← Nat.sub_add_cancel hB_pos_deg]; push_cast; rfl
        rw [hcast_eq, ne_eq, CharP.cast_eq_zero_iff F p]
        exact Nat.not_dvd_of_pos_of_lt hB_pos_deg hB_deg
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB0) hcast_ne hc
    have hderiv_deg : B.derivative.natDegree < p := by
      have := Polynomial.natDegree_derivative_le B; omega
    have hderiv_dvd : (X - 1) ^ r ∣ B.derivative := by
      obtain ⟨Q, rfl⟩ := hdvd_B
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero,
        mul_one, Nat.add_sub_cancel, pow_succ (X - 1) r]
      exact dvd_add ⟨C ((r + 1 : ℕ) : F) * Q, by ring⟩ ⟨(X - 1) * Q.derivative, by ring⟩
    have hderiv_card : B.derivative.support.card + 1 ≤ B.support.card := by
      have h0_mem : 0 ∈ B.support := mem_support_iff.mpr hB_coeff0
      have hsub : B.derivative.support.image (· + 1) ⊆ B.support.erase 0 := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        rw [mem_support_iff, coeff_derivative] at hk
        exact Finset.mem_erase.mpr
          ⟨Nat.succ_ne_zero k, mem_support_iff.mpr (left_ne_zero_of_mul hk)⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h),
        Finset.card_erase_of_mem h0_mem] at hcard_le
      have hpos : 1 ≤ B.support.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      omega
    have hih := ih (Nat.lt_of_succ_lt hr) hderiv_ne hderiv_deg hderiv_dvd
    omega

/-- **Massey–Costello–Justesen bound**: if `¬ (X - 1 ∣ v)`, then
`radixWeightFactor p t ≤ ((X - 1) ^ t * v).support.card`. -/
theorem radixWeightFactor_le_card_support_of_X_sub_one_pow_mul {F : Type*} [Field F] (p : ℕ)
    [CharP F p] [hp : Fact p.Prime] (t : ℕ) {v : F[X]} (hv : ¬ (X - 1 ∣ v)) :
    radixWeightFactor p t ≤ ((X - 1) ^ t * v).support.card := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_two : 2 ≤ p := hp.out.two_le
  induction t using Nat.strong_induction_on generalizing v with
  | ind t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [radixWeightFactor_zero, pow_zero, one_mul]
      exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr fun h ↦ hv (h ▸ dvd_zero _))
    · set q := t / p
      set r := t % p
      have hr_lt : r < p := Nat.mod_lt t hp_pos
      have hq_lt : q < t := Nat.div_lt_self ht_pos hp_two
      have ht_eq : t = p * q + r := (Nat.div_add_mod t p).symm
      set G : F[X] := (X - 1) ^ r * v
      have hf_eq : (X - 1) ^ t * v = (X ^ p - 1) ^ q * G := by
        rw [ht_eq, pow_add, X_sub_one_pow_char_mul p q, mul_assoc]
      set R : F[X] := G %ₘ (X ^ p - 1)
      have hmon_Xp : (X ^ p - 1 : F[X]).Monic := by
        have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
        simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne p)
      have hXp_pow : (X ^ p - 1 : F[X]) = (X - 1) ^ p := by
        simpa only [mul_one, pow_one] using (X_sub_one_pow_char_mul (R := F) p 1).symm
      have hR_ne : R ≠ 0 := by
        intro hR0
        have hdvd_G : (X - 1) ^ p ∣ G := by
          rwa [← hXp_pow, ← Polynomial.modByMonic_eq_zero_iff_dvd hmon_Xp]
        rw [show p = r + (p - r) by omega, pow_add] at hdvd_G
        have hX1_ne : (X - 1 : F[X]) ^ r ≠ 0 :=
          pow_ne_zero r (by simpa only [C_1] using (monic_X_sub_C (1 : F)).ne_zero)
        have hdvd_v : (X - 1) ^ (p - r) ∣ v := (mul_dvd_mul_iff_left hX1_ne).mp hdvd_G
        exact hv (dvd_trans (dvd_pow_self _ (by omega)) hdvd_v)
      have hR_deg_lt : R.degree < (p : WithBot ℕ) := by
        have hdeg_Xp : (X ^ p - 1 : F[X]).degree = (p : WithBot ℕ) := by
          simpa only [C_1] using degree_X_pow_sub_C hp_pos (1 : F)
        rw [← hdeg_Xp]
        exact Polynomial.degree_modByMonic_lt G hmon_Xp
      have hR_natDeg : R.natDegree < p :=
        (Polynomial.natDegree_lt_iff_degree_lt hR_ne).mpr hR_deg_lt
      have hR_dvd : (X - 1) ^ r ∣ R := by
        have hR_eq : R = G - (X ^ p - 1) * (G /ₘ (X ^ p - 1)) :=
          eq_sub_of_add_eq (Polynomial.modByMonic_add_div G (X ^ p - 1))
        have hdvd_Xp : (X - 1) ^ r ∣ (X ^ p - 1 : F[X]) := by
          rw [hXp_pow]; exact pow_dvd_pow (X - 1) hr_lt.le
        rw [hR_eq]
        exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd_Xp _)
      have hR_card : r + 1 ≤ R.support.card :=
        add_one_le_card_support_of_X_sub_one_pow_dvd hr_lt hR_ne hR_natDeg hR_dvd
      have hR_sub : R.support ⊆ Finset.range p := by
        intro j hj; rw [Finset.mem_range]
        by_contra hge
        exact (mem_support_iff.mp hj)
          (Polynomial.coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_le (Nat.not_lt.mp hge)))
      have hterm_bound : ∀ j ∈ R.support,
          radixWeightFactor p q ≤ (stridePoly p j ((X - 1) ^ t * v)).support.card := by
        intro j hj
        have hj_lt : j < p := Finset.mem_range.mp (hR_sub hj)
        have hnot_dvd : ¬ (X - 1 ∣ stridePoly p j G) := by
          rw [← C_1, dvd_iff_isRoot, IsRoot.def,
            eval_one_stridePoly_eq_coeff_modByMonic hp_pos hj_lt]
          exact mem_support_iff.mp hj
        rw [hf_eq, stridePoly_X_pow_sub_one_pow_mul hp_pos hj_lt]
        exact ih q hq_lt hnot_dvd
      rw [radixWeightFactor_eq_mod_add_one_mul_div hp_two,
        card_support_eq_sum_card_support_stridePoly hp_pos]
      calc
        (r + 1) * radixWeightFactor p q
          ≤ R.support.card * radixWeightFactor p q := Nat.mul_le_mul_right _ hR_card
        _ = ∑ _j ∈ R.support, radixWeightFactor p q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ R.support, (stridePoly p j ((X - 1) ^ t * v)).support.card :=
          Finset.sum_le_sum hterm_bound
        _ ≤ ∑ j ∈ Finset.range p, (stridePoly p j ((X - 1) ^ t * v)).support.card :=
          Finset.sum_le_sum_of_subset hR_sub

/-- If `(X - 1) ^ t ∣ f` and `¬ ((X - 1) ^ (t + 1) ∣ f)`, then
`radixWeightFactor p t ≤ f.support.card`. -/
theorem radixWeightFactor_le_card_support_of_X_sub_one_pow_dvd_of_not_dvd {F : Type*} [Field F]
    (p : ℕ) [CharP F p] [Fact p.Prime] (t : ℕ) {f : F[X]} (hdvd : (X - 1) ^ t ∣ f)
    (hndvd : ¬ ((X - 1) ^ (t + 1) ∣ f)) : radixWeightFactor p t ≤ f.support.card := by
  obtain ⟨v, rfl⟩ := hdvd
  refine radixWeightFactor_le_card_support_of_X_sub_one_pow_mul p t fun hv ↦
    hndvd (by rw [pow_succ]; exact mul_dvd_mul_left ((X - 1) ^ t) hv)

/-- For `t < p`, `f ≠ 0`, `f.natDegree < p`, and `(X - 1) ^ t ∣ f`,
`radixWeightFactor p t ≤ f.support.card`. -/
theorem radixWeightFactor_le_card_support_of_X_sub_one_pow_dvd {F : Type*} [Field F] {p t : ℕ}
    [CharP F p] [hp : Fact p.Prime] (ht : t < p) {f : F[X]} (hf0 : f ≠ 0) (hfdeg : f.natDegree < p)
    (hdvd : (X - 1) ^ t ∣ f) : radixWeightFactor p t ≤ f.support.card := by
  rw [radixWeightFactor_of_lt hp.out.two_le ht]
  exact add_one_le_card_support_of_X_sub_one_pow_dvd ht hf0 hfdeg hdvd

/-- For `t < n`, `hammingNorm (TauCeti.polyToCodeword n ((X - 1) ^ t)) = radixWeightFactor p t`.
-/
theorem hammingNorm_polyToCodeword_X_sub_one_pow {F : Type*} [Field F] [DecidableEq F] (p : ℕ)
    [CharP F p] [Fact p.Prime] {n t : ℕ} (ht : t < n) :
    hammingNorm (TauCeti.polyToCodeword n ((X - 1 : F[X]) ^ t)) = radixWeightFactor p t := by
  have hdeg : ((X - 1 : F[X]) ^ t).degree < (n : WithBot ℕ) := by
    have hmon : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
    have hdeg1 : (X - 1 : F[X]).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : F)
    rw [Polynomial.degree_eq_natDegree (hmon.pow t).ne_zero, hmon.natDegree_pow, hdeg1, mul_one]
    exact WithBot.coe_lt_coe.mpr ht
  rw [hammingNorm_polyToCodeword_eq_card_support hdeg,
    card_support_X_sub_one_pow_eq_radixWeightFactor p t]

/-- Stride-`l` polynomial weight bound:
`P_t * w_H(v %ₘ (X^l - 1)) ≤ ((X^l - 1)^t * v).support.card`. -/
theorem radixWeightFactor_mul_le_card_support_of_X_pow_sub_one_pow_mul {F : Type*} [Field F]
    [DecidableEq F] (p : ℕ) [CharP F p] [Fact p.Prime] {l : ℕ} (hl : 0 < l) (t : ℕ) (v : F[X]) :
    radixWeightFactor p t * hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))) ≤
      ((X ^ l - 1) ^ t * v).support.card := by
  set R : F[X] := v %ₘ (X ^ l - 1)
  have hmon_Xl : (X ^ l - 1 : F[X]).Monic := by
    have : NeZero l := ⟨Nat.ne_of_gt hl⟩
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne l)
  have hdeg_Xl : (X ^ l - 1 : F[X]).degree = (l : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C hl (1 : F)
  have hR_deg : R.degree < (l : WithBot ℕ) := by
    rw [← hdeg_Xl]; exact Polynomial.degree_modByMonic_lt v hmon_Xl
  have hR_sub : R.support ⊆ Finset.range l := by
    intro j hj; rw [Finset.mem_range]
    by_contra hge
    exact (mem_support_iff.mp hj)
      (Polynomial.coeff_eq_zero_of_degree_lt
        (hR_deg.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hge))))
  rw [hammingNorm_polyToCodeword_eq_card_support hR_deg,
    card_support_eq_sum_card_support_stridePoly hl ((X ^ l - 1) ^ t * v),
    mul_comm (radixWeightFactor p t)]
  calc
    R.support.card * radixWeightFactor p t
      = ∑ _j ∈ R.support, radixWeightFactor p t := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ R.support, (stridePoly l j ((X ^ l - 1) ^ t * v)).support.card := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < l := Finset.mem_range.mp (hR_sub hj)
      rw [stridePoly_X_pow_sub_one_pow_mul hl hj_lt]
      refine radixWeightFactor_le_card_support_of_X_sub_one_pow_mul p t ?_
      rw [← C_1, dvd_iff_isRoot, IsRoot.def, eval_one_stridePoly_eq_coeff_modByMonic hl hj_lt]
      exact mem_support_iff.mp hj
    _ ≤ ∑ j ∈ Finset.range l, (stridePoly l j ((X ^ l - 1) ^ t * v)).support.card :=
      Finset.sum_le_sum_of_subset hR_sub

/-- Stride-`l` codeword weight bound (`c = (X^l - 1)^t * v`):
`P_t * w_H(v %ₘ (X^l - 1)) ≤ w_H(c)`. -/
theorem radixWeightFactor_mul_le_hammingNorm_of_X_pow_sub_one_pow_mul {F : Type*} [Field F]
    [DecidableEq F] (p : ℕ) [CharP F p] [Fact p.Prime] {l n t : ℕ} (hl : 0 < l) {c : Fin n → F}
    {v : F[X]} (hc : TauCeti.codewordToPoly c = (X ^ l - 1) ^ t * v) :
    radixWeightFactor p t * hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))) ≤
      hammingNorm c := by
  have hc_eq : c = TauCeti.polyToCodeword n ((X ^ l - 1) ^ t * v) := by
    rw [← hc, TauCeti.polyToCodeword_codewordToPoly]
  have hdeg : ((X ^ l - 1) ^ t * v).degree < (n : WithBot ℕ) := by
    rw [← hc]; exact TauCeti.degree_codewordToPoly_lt c
  rw [hc_eq, hammingNorm_polyToCodeword_eq_card_support hdeg]
  exact radixWeightFactor_mul_le_card_support_of_X_pow_sub_one_pow_mul p hl t v

end RadixWeightFactor

section Witnesses

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity and sharpness witness over `ZMod 3`: for `t = 4`, `radixWeightFactor 3 4 = 4`,
the polynomial `(X - 1)^4` over `ZMod 3` has exact support cardinality `4`, and the codeword
`polyToCodeword 9 ((X - 1)^4)` attains Hamming weight `4`. -/
theorem radixWeightFactor_witness_zmod_three_four :
    radixWeightFactor 3 4 = 4 ∧
      ((X - 1 : (ZMod 3)[X]) ^ 4).support.card = 4 ∧
      hammingNorm (TauCeti.polyToCodeword 9 ((X - 1 : (ZMod 3)[X]) ^ 4)) = 4 := by
  have hp4 : radixWeightFactor 3 4 = 4 := by
    rw [radixWeightFactor_eq_mod_add_one_mul_div (by decide : 2 ≤ 3),
      radixWeightFactor_of_lt (by decide : 2 ≤ 3) (by decide : 4 / 3 < 3)]
  have hsupp : ((X - 1 : (ZMod 3)[X]) ^ 4).support.card = 4 := by
    rw [card_support_X_sub_one_pow_eq_radixWeightFactor 3 4, hp4]
  have hnorm : hammingNorm (TauCeti.polyToCodeword 9 ((X - 1 : (ZMod 3)[X]) ^ 4)) = 4 := by
    rw [hammingNorm_polyToCodeword_X_sub_one_pow 3 (by decide : 4 < 9), hp4]
  exact ⟨hp4, hsupp, hnorm⟩

/-- Non-vacuity and sharpness witness over `ZMod 5`: for `l = 2`, `t = 2`, and `v = X + C 2`,
the stride-`2` bound yields `6 = radixWeightFactor 5 2 * 2 ≤ ((X ^ 2 - 1) ^ 2 * v).support.card`,
and equality holds (`support.card = 6`). -/
theorem radixWeightFactor_witness_stride_zmod_five :
    let v : (ZMod 5)[X] := X + C 2
    radixWeightFactor 5 2 = 3 ∧
      hammingNorm (TauCeti.polyToCodeword 2 (v %ₘ (X ^ 2 - 1))) = 2 ∧
      6 ≤ ((X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * v).support.card ∧
      ((X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * v).support.card = 6 := by
  intro v
  have hp2 : radixWeightFactor 5 2 = 3 := by
    rw [radixWeightFactor_of_lt (by decide : 2 ≤ 5) (by decide : 2 < 5)]
  have hmon : (X ^ 2 - 1 : (ZMod 5)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 5) (by decide : 2 ≠ 0)
  have hdeg_v : v.degree < (X ^ 2 - 1 : (ZMod 5)[X]).degree := by
    have hdeg2 : (X ^ 2 - 1 : (ZMod 5)[X]).degree = ((2 : ℕ) : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (by decide : 0 < 2) (1 : ZMod 5)
    rw [hdeg2]
    have hnat : v.natDegree = 1 := by
      dsimp [v]
      simpa only [← map_neg] using natDegree_X_add_C (2 : ZMod 5)
    have hv0 : v ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 1) h0
      simp [v] at hc
    rw [Polynomial.degree_eq_natDegree hv0, hnat]
    exact_mod_cast (by decide : 1 < 2)
  have hrem : v %ₘ (X ^ 2 - 1) = v := (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg_v
  have hv_deg2 : v.degree < ((2 : ℕ) : WithBot ℕ) := by
    have hdeg2 : (X ^ 2 - 1 : (ZMod 5)[X]).degree = ((2 : ℕ) : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (by decide : 0 < 2) (1 : ZMod 5)
    rwa [← hdeg2]
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have hv_supp : v.support = {0, 1} := by
    ext k; rcases k with _ | _ | k <;> simp [v, coeff_X, h2]
  have hnorm : hammingNorm (TauCeti.polyToCodeword 2 (v %ₘ (X ^ 2 - 1))) = 2 := by
    rw [hrem, hammingNorm_polyToCodeword_eq_card_support hv_deg2, hv_supp,
      Finset.card_pair (by decide)]
  have hle : 6 ≤ ((X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * v).support.card := by
    have hbound := radixWeightFactor_mul_le_card_support_of_X_pow_sub_one_pow_mul
      (F := ZMod 5) 5 (l := 2) (by decide) 2 v
    rwa [hp2, hnorm] at hbound
  have hexp : (X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * v =
      C 2 + X + X ^ 2 + C 3 * X ^ 3 + C 2 * X ^ 4 + X ^ 5 := by
    dsimp [v]
    have h32 : (-2 : ZMod 5) = 3 := by decide
    have h41 : (-4 : ZMod 5) = 1 := by decide
    calc
      (X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * (X + C 2)
        = C 2 + X + C (-4 : ZMod 5) * X ^ 2 + C (-2 : ZMod 5) * X ^ 3 + C 2 * X ^ 4 + X ^ 5 := by
        simp only [map_neg, map_ofNat]; ring
      _ = C 2 + X + X ^ 2 + C 3 * X ^ 3 + C 2 * X ^ 4 + X ^ 5 := by
        rw [h32, h41, map_one, one_mul]
  have hsupp_prod : ((X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * v).support = {0, 1, 2, 3, 4, 5} := by
    rw [hexp]
    ext k
    rcases k with _ | _ | _ | _ | _ | _ | k <;>
      simp [coeff_X, h1, h2, h3]
  have hcard : ((X ^ 2 - 1 : (ZMod 5)[X]) ^ 2 * v).support.card = 6 := by
    rw [hsupp_prod]
    decide
  exact ⟨hp2, hnorm, hle, hcard⟩

end Witnesses

end InformationTheory
