module

public import PaperLib.NumberTheory.QSeries.ThetaDissections
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Prime Dissections of Euler Products

Arithmetic-progression extractions at arbitrary shifts, Cui--Gu odd-prime non-congruences and
extractions for $f_1$ and $f_1 f_2$, and the Ahmed--Baruah odd-$p$ dissection and prime-slice
extraction for $f_1^3$ over arbitrary commutative rings:

1. **Shifted `PowerSeries.dissect` projection laws (`m ≠ 0`, arbitrary `s : ℕ`)**:
   `PowerSeries.dissect_X_pow_mul_expand_eq_zero`, `PowerSeries.dissect_X_pow_mul_expand_self`,
   `PowerSeries.dissect_smul_X_pow_mul_expand_eq_zero`, and
   `PowerSeries.dissect_smul_X_pow_mul_expand_self`.
2. **Cui--Gu pivot, non-congruences, and prime-slice extractions for $f_1$ and $f_1 f_2$**:
   `PowerSeries.cuiGuPivot`, `PowerSeries.eight_dvd_sq_sub_one_of_odd`,
   `PowerSeries.twentyfour_dvd_sq_sub_one_of_prime_gt_three`,
   `PowerSeries.pentagonal_neg_not_modEq_of_ne_pivot`,
   `PowerSeries.pentagonal_neg_modEq_exceptional_iff`, `PowerSeries.cuiGuParamA_dvd_left`,
   `PowerSeries.cuiGuParamB_dvd_left`, `PowerSeries.dissect_cuiGu_pentagonalSeries`,
   `PowerSeries.cuiGu_pair_modEq_iff`,
   `PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two`, and
   `PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two_of_legendreSym`.
3. **Ahmed--Baruah odd-$p$ dissection and prime-slice extraction for $f_1^3$**:
   `PowerSeries.ahmedBaruahSliceSeries`, `PowerSeries.pentagonalSeries_cube_dissect_odd`,
   `PowerSeries.ahmedBaruah_tri_not_modEq`,
   `PowerSeries.dissect_ahmedBaruah_expand_pentagonalSeries_cube`,
   `PowerSeries.dissect_ahmedBaruah_pentagonalSeries_cube`, and concrete prime-$5$ and prime-$7$
   specializations.

## Main declarations

* `PowerSeries.dissect_X_pow_mul_expand_eq_zero`, `PowerSeries.dissect_X_pow_mul_expand_self`,
  `PowerSeries.dissect_smul_X_pow_mul_expand_eq_zero`,
  `PowerSeries.dissect_smul_X_pow_mul_expand_self`.
* `PowerSeries.eight_dvd_sq_sub_one_of_odd`, `PowerSeries.cuiGuPivot`,
  `PowerSeries.cuiGuPivot_mem_Icc`, `PowerSeries.six_mul_cuiGuPivot_add_one`,
  `PowerSeries.cuiGu_pentagonal_neg_exceptional`,
  `PowerSeries.twentyfour_dvd_sq_sub_one_of_prime_gt_three`,
  `PowerSeries.pentagonal_neg_cuiGuPivot_eq`,
  `PowerSeries.pentagonal_neg_not_modEq_of_ne_pivot`,
  `PowerSeries.pentagonal_neg_modEq_exceptional_iff`,
  `PowerSeries.cuiGuParamA_dvd_left`, `PowerSeries.cuiGuParamB_dvd_left`,
  `PowerSeries.ramanujanTheta_cuiGuParam_eq_expand`,
  `PowerSeries.dissect_cuiGu_pentagonalSeries`, `PowerSeries.cuiGu_pair_modEq_iff`,
  `PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two`,
  `PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two_of_legendreSym`.
* `PowerSeries.ahmedBaruahSliceSeries`, `PowerSeries.hasSum_ahmedBaruahSliceSeries`,
  `PowerSeries.ahmedBaruahSliceSeries_eq_tsum`, `PowerSeries.ahmedBaruahSliceSeries_map`,
  `PowerSeries.pentagonalSeries_cube_dissect_odd`, `PowerSeries.ahmedBaruah_tri_not_modEq`,
  `PowerSeries.dissect_ahmedBaruah_expand_pentagonalSeries_cube`,
  `PowerSeries.dissect_ahmedBaruah_pentagonalSeries_cube`,
  `PowerSeries.dissect_five_pentagonalSeries`,
  `PowerSeries.dissect_five_pentagonalSeries_mul_expand_two`,
  `PowerSeries.dissect_five_pentagonalSeries_cube`.

## Formalization Notes

None.

## References

* Manjil P. Saikia, Abhishek Sarma, James A. Sellers, *Arithmetic properties modulo powers of
  $2$ for overpartition $k$-tuples with odd parts*, arXiv:2312.12011 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri_nat' (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma expand_congr_arg {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m = n) (f : R⟦X⟧) : expand m hm f = expand n hn f := by
  subst h; rfl

private lemma expand_comp_expand' {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [← expand_mul]; exact expand_congr_arg _ _ (mul_comm p q) f

private lemma dissect_sum {R ι : Type*} [Semiring R] (m s : ℕ) (I : Finset ι) (f : ι → R⟦X⟧) :
    dissect m s (∑ i ∈ I, f i) = ∑ i ∈ I, dissect m s (f i) := by
  ext n; simp only [coeff_dissect, map_sum]

private lemma dissect_units_zsmul {R : Type*} [CommRing R] (m s : ℕ) (u : ℤˣ) (f : R⟦X⟧) :
    dissect m s (u • f) = u • dissect m s f := by
  ext n; simp only [coeff_dissect, Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* R⟦X⟧),
    coeff_C_mul]

/-! ### 1. Shifted `PowerSeries.dissect` Projection Laws -/

section DissectShift
variable {R : Type*} [CommRing R]

/-- Orthogonality of `(m, s)`-dissection on `X ^ a * expand m hm g` at arbitrary shift `s : ℕ`
whenever `a % m ≠ s % m`. -/
theorem dissect_X_pow_mul_expand_eq_zero {m s a : ℕ} (hm : m ≠ 0) (has : a % m ≠ s % m)
    (g : R⟦X⟧) : dissect m s (X ^ a * expand m hm g) = 0 := by
  ext n; rw [coeff_dissect, map_zero, coeff_X_pow_mul']
  split_ifs with hle
  · refine coeff_expand_of_not_dvd m hm g fun ⟨q, hq⟩ ↦ has ?_
    have heq : m * n + s = m * q + a := by omega
    have hmod := congrArg (· % m) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod] at hmod
    exact hmod.symm
  · rfl

/-- Exact recovery of `g` under `(m, s)`-dissection of `X ^ s * expand m hm g` at arbitrary shift
`s : ℕ`. -/
@[simp, grind =]
theorem dissect_X_pow_mul_expand_self {m s : ℕ} (hm : m ≠ 0) (g : R⟦X⟧) :
    dissect m s (X ^ s * expand m hm g) = g := by
  rw [dissect_X_pow_mul, dissect_expand_zero]

/-- Scalar-multiplied orthogonality for `PowerSeries.dissect` on `c • (X ^ a * expand m hm g)`
when `a % m ≠ s % m`. -/
theorem dissect_smul_X_pow_mul_expand_eq_zero {m s a : ℕ} (hm : m ≠ 0) (has : a % m ≠ s % m)
    (c : R) (g : R⟦X⟧) : dissect m s (c • (X ^ a * expand m hm g)) = 0 := by
  rw [dissect_smul, dissect_X_pow_mul_expand_eq_zero hm has, smul_zero]

/-- Scalar-multiplied recovery of `c • g` under `PowerSeries.dissect` on
`c • (X ^ s * expand m hm g)` at arbitrary shift `s : ℕ`. -/
theorem dissect_smul_X_pow_mul_expand_self {m s : ℕ} (hm : m ≠ 0) (c : R) (g : R⟦X⟧) :
    dissect m s (c • (X ^ s * expand m hm g)) = c • g := by
  rw [dissect_smul, dissect_X_pow_mul_expand_self]

end DissectShift

/-! ### 2. Cui--Gu Pivot, Non-Congruences, and $f_1$, $f_1 f_2$ Extractions -/

section CuiGuExtraction

/-- For every odd natural number `p`, `8` divides `p ^ 2 - 1`. -/
theorem eight_dvd_sq_sub_one_of_odd {p : ℕ} (hp_odd : p % 2 = 1) : 8 ∣ p ^ 2 - 1 := by
  set k : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  refine ⟨k * (k + 1) / 2, ?_⟩
  have htri := two_mul_tri_nat' k
  rw [hp_eq, hsq]
  omega

/-- Exceptional residue index $r_0(p) \in [-(p - 1)/2, (p - 1)/2]$ in Cui--Gu's odd-$p$
dissection: $(p - 1)/6$ when $p \equiv 1 \pmod{6}$, and $(-p - 1)/6$ otherwise. -/
def cuiGuPivot (p : ℕ) : ℤ :=
  if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6

lemma cuiGuPivot_def (p : ℕ) :
    cuiGuPivot p = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6 := rfl

@[simp, grind =] lemma cuiGuPivot_five : cuiGuPivot 5 = -1 := rfl

@[simp, grind =] lemma cuiGuPivot_seven : cuiGuPivot 7 = 1 := rfl

private lemma prime_gt_three_mod_six {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp3' : ¬ 3 ∣ p := fun hd ↦ by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  omega

/-- For every prime `p > 3`, `6 * cuiGuPivot p + 1` equals either `p` or `-p`. -/
theorem six_mul_cuiGuPivot_add_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    6 * cuiGuPivot p + 1 = p ∨ 6 * cuiGuPivot p + 1 = -(p : ℤ) := by
  rw [cuiGuPivot_def]
  rcases prime_gt_three_mod_six hp hp3 with h1 | h5
  · left; simp only [h1, ↓reduceIte]; omega
  · right; have hne : p % 6 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; omega

/-- For every prime `p > 3`, `cuiGuPivot p` lies in the symmetric residue interval
`[-(p - 1) / 2, (p - 1) / 2]`. -/
theorem cuiGuPivot_mem_Icc {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cuiGuPivot p ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ) := by
  rw [Finset.mem_Icc, cuiGuPivot_def]
  rcases prime_gt_three_mod_six hp hp3 with h1 | h5
  · simp only [h1, ↓reduceIte]; constructor <;> omega
  · have hne : p % 6 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; constructor <;> omega

/-- At the Cui--Gu pivot of a prime `p > 3`, `24 * pentagonal (-cuiGuPivot p) = p ^ 2 - 1`. -/
theorem cuiGu_pentagonal_neg_exceptional {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    24 * pentagonal (-cuiGuPivot p) = p ^ 2 - 1 := by
  have hint := pentagonal_neg_exceptional (six_mul_cuiGuPivot_add_one hp hp3)
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp1]
  exact hint

/-- For every prime `p > 3`, `24` divides `p ^ 2 - 1`. -/
theorem twentyfour_dvd_sq_sub_one_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    24 ∣ p ^ 2 - 1 :=
  ⟨pentagonal (-cuiGuPivot p), (cuiGu_pentagonal_neg_exceptional hp hp3).symm⟩

/-- Explicit value `pentagonal (-cuiGuPivot p) = (p ^ 2 - 1) / 24` for primes `p > 3`. -/
theorem pentagonal_neg_cuiGuPivot_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    pentagonal (-cuiGuPivot p) = (p ^ 2 - 1) / 24 := by
  have h := cuiGu_pentagonal_neg_exceptional hp hp3
  omega

private lemma eq_cuiGuPivot_of_dvd_six_mul_add_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ))
    (hdvd : (p : ℤ) ∣ 6 * r + 1) : r = cuiGuPivot p := by
  rw [Finset.mem_Icc] at hr
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨k, hk⟩ := hdvd
  have hlo : -3 * (p : ℤ) < (p : ℤ) * k := by
    have : -((p : ℤ) - 1) ≤ 2 * r := by omega
    linarith
  have hhi : (p : ℤ) * k < 3 * (p : ℤ) := by
    have : 2 * r ≤ (p : ℤ) - 1 := by omega
    linarith
  have hk_gt : -3 < k := by nlinarith
  have hk_lt : k < 3 := by nlinarith
  have hk_pm : k = 1 ∨ k = -1 := by
    rcases (by omega : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl | rfl | rfl
    · exfalso; omega
    · exact Or.inr rfl
    · exfalso; omega
    · exact Or.inl rfl
    · exfalso; omega
  rw [cuiGuPivot_def]
  rcases hk_pm with rfl | rfl
  · have hmod : p % 6 = 1 := by omega
    simp only [hmod, ↓reduceIte]; omega
  · have hmod : p % 6 ≠ 1 := by omega
    simp only [hmod, ↓reduceIte]; omega

/-- Characterization of the exceptional pentagonal congruence modulo a prime `p > 3` on the
symmetric interval `[-(p - 1) / 2, (p - 1) / 2]`. -/
theorem pentagonal_neg_modEq_exceptional_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    pentagonal (-r) ≡ (p ^ 2 - 1) / 24 [MOD p] ↔ r = cuiGuPivot p := by
  refine ⟨fun hmod ↦ ?_, fun h ↦ by rw [h, pentagonal_neg_cuiGuPivot_eq hp hp3]⟩
  let : Fact p.Prime := ⟨hp⟩
  have h24 : 24 * pentagonal (-r) ≡ p ^ 2 - 1 [MOD p] := by
    have hm := hmod.mul_left 24
    rwa [← pentagonal_neg_cuiGuPivot_eq hp hp3, cuiGu_pentagonal_neg_exceptional hp hp3] at hm
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hz : ((6 * r + 1) ^ 2 : ℤ) ≡ 0 [ZMOD p] := by
    have h1 := (Int.natCast_modEq_iff.mpr h24).add_right 1
    have h2 := two_mul_natCast_pentagonal_neg r
    have hlhs : ((24 * pentagonal (-r) : ℕ) : ℤ) + 1 = (6 * r + 1) ^ 2 := by
      push_cast; linarith
    have hrhs : ((p ^ 2 - 1 : ℕ) : ℤ) + 1 = (p : ℤ) * p := by zify [hp1]; ring
    rw [hlhs, hrhs] at h1
    exact h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (p : ℤ) p))
  have hdvd_sq : (p : ℤ) ∣ (6 * r + 1) ^ 2 := Int.modEq_zero_iff_dvd.mp hz
  have hdvd : (p : ℤ) ∣ 6 * r + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd_sq ⊢
    push_cast at hdvd_sq ⊢
    exact sq_eq_zero_iff.mp hdvd_sq
  exact eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp3 hr hdvd

/-- Cui--Gu single-index non-congruence: for any prime `p > 3` and any residue
`r ∈ [-(p - 1) / 2, (p - 1) / 2]` distinct from `cuiGuPivot p`,
`pentagonal (-r)` is not congruent to `(p ^ 2 - 1) / 24` modulo `p`. -/
theorem pentagonal_neg_not_modEq_of_ne_pivot {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ))
    (hne : r ≠ cuiGuPivot p) :
    ¬ pentagonal (-r) ≡ (p ^ 2 - 1) / 24 [MOD p] :=
  mt (pentagonal_neg_modEq_exceptional_iff hp hp3 hr).mp hne

private lemma cuiGuParamA_eq_mul {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    cuiGuParamA p r = p * (3 * (((p - 1) / 2 : ℕ) : ℤ) + 1 - 3 * r).toNat := by
  rw [Finset.mem_Icc] at hr
  set h : ℕ := (p - 1) / 2
  have hp_eq : (p : ℤ) = 2 * h + 1 := by omega
  set c : ℕ := (3 * (h : ℤ) + 1 - 3 * r).toNat
  have hc : (c : ℤ) = 3 * (h : ℤ) + 1 - 3 * r := Int.toNat_of_nonneg (by omega)
  have hnum : 3 * (p : ℤ) ^ 2 - (6 * r + 1) * p = 2 * ((p : ℤ) * c) := by
    rw [hc, hp_eq]; ring
  rw [cuiGuParamA_def, hnum, Int.mul_ediv_cancel_left _ (by decide)]
  exact_mod_cast rfl

private lemma cuiGuParamB_eq_mul {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    cuiGuParamB p r = p * (3 * (((p - 1) / 2 : ℕ) : ℤ) + 2 + 3 * r).toNat := by
  rw [Finset.mem_Icc] at hr
  set h : ℕ := (p - 1) / 2
  have hp_eq : (p : ℤ) = 2 * h + 1 := by omega
  set c : ℕ := (3 * (h : ℤ) + 2 + 3 * r).toNat
  have hc : (c : ℤ) = 3 * (h : ℤ) + 2 + 3 * r := Int.toNat_of_nonneg (by omega)
  have hnum : 3 * (p : ℤ) ^ 2 + (6 * r + 1) * p = 2 * ((p : ℤ) * c) := by
    rw [hc, hp_eq]; ring
  rw [cuiGuParamB_def, hnum, Int.mul_ediv_cancel_left _ (by decide)]
  exact_mod_cast rfl

/-- For every odd `p ≥ 5` and `r ∈ [-(p - 1) / 2, (p - 1) / 2]`, `p` divides `cuiGuParamA p r`. -/
theorem cuiGuParamA_dvd_left {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    p ∣ cuiGuParamA p r :=
  ⟨_, cuiGuParamA_eq_mul hp_odd hp5 hr⟩

/-- For every odd `p ≥ 5` and `r ∈ [-(p - 1) / 2, (p - 1) / 2]`, `p` divides `cuiGuParamB p r`. -/
theorem cuiGuParamB_dvd_left {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    p ∣ cuiGuParamB p r :=
  ⟨_, cuiGuParamB_eq_mul hp_odd hp5 hr⟩

private lemma cuiGuParam_div_pos {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    0 < cuiGuParamA p r / p ∧ 0 < cuiGuParamB p r / p := by
  rw [cuiGuParamA_eq_mul hp_odd hp5 hr, Nat.mul_div_cancel_left _ (by omega),
    cuiGuParamB_eq_mul hp_odd hp5 hr, Nat.mul_div_cancel_left _ (by omega)]
  rw [Finset.mem_Icc] at hr
  exact ⟨by omega, by omega⟩

/-- For every odd `p ≥ 5` and `r ∈ [-(p - 1) / 2, (p - 1) / 2]`, the Cui--Gu theta factor at
residue `r` is a `p`-expansion. -/
theorem ramanujanTheta_cuiGuParam_eq_expand {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ))
    (R : Type*) [CommRing R] :
    ramanujanTheta (-(X : R⟦X⟧) ^ cuiGuParamA p r) (-(X : R⟦X⟧) ^ cuiGuParamB p r) =
      expand p (by omega)
        (ramanujanTheta (-(X : R⟦X⟧) ^ (cuiGuParamA p r / p))
          (-(X : R⟦X⟧) ^ (cuiGuParamB p r / p))) := by
  obtain ⟨hqA, hqB⟩ := cuiGuParam_div_pos hp_odd hp5 hr
  have hA := Nat.mul_div_cancel' (cuiGuParamA_dvd_left hp_odd hp5 hr)
  have hB := Nat.mul_div_cancel' (cuiGuParamB_dvd_left hp_odd hp5 hr)
  conv_lhs => rw [← hA, ← hB]
  exact ramanujanTheta_neg_expand (by omega) hqA.ne' hqB.ne'

private noncomputable def cuiGuSliceInner (p : ℕ) (hp : p.Prime) (r : ℤ)
    (R : Type*) [CommRing R] : R⟦X⟧ :=
  if r = cuiGuPivot p then expand p hp.ne_zero (pentagonalSeries R)
  else ramanujanTheta (-(X : R⟦X⟧) ^ (cuiGuParamA p r / p))
    (-(X : R⟦X⟧) ^ (cuiGuParamB p r / p))

private lemma ramanujanTheta_cuiGuParam_eq_expand_inner {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {r : ℤ} (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ))
    (R : Type*) [CommRing R] :
    ramanujanTheta (-(X : R⟦X⟧) ^ cuiGuParamA p r) (-(X : R⟦X⟧) ^ cuiGuParamB p r) =
      expand p hp.ne_zero (cuiGuSliceInner p hp r R) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp5 : 5 ≤ p := by omega
  by_cases h : r = cuiGuPivot p
  · subst h
    simp only [cuiGuSliceInner, ↓reduceIte]
    rw [cuiGu_ramanujanTheta_exceptional hp5 (six_mul_cuiGuPivot_add_one hp hp3) R,
      expand_comp_expand']
    exact expand_congr_arg _ _ (sq p) _
  · simp only [cuiGuSliceInner, h, ↓reduceIte]
    exact ramanujanTheta_cuiGuParam_eq_expand hp_odd hp5 hr R

/-- **Cui--Gu prime-slice extraction for $f_1$**: for every prime `p > 3` and commutative ring `R`,
extracting the `(p, (p ^ 2 - 1) / 24)`-dissection of `pentagonalSeries R` yields
`(cuiGuPivot p).negOnePow • expand p hp.ne_zero (pentagonalSeries R)`. -/
theorem dissect_cuiGu_pentagonalSeries {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (R : Type*) [CommRing R] :
    dissect p ((p ^ 2 - 1) / 24) (pentagonalSeries R) =
      (cuiGuPivot p).negOnePow • expand p hp.ne_zero (pentagonalSeries R) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp5 : 5 ≤ p := by omega
  set I := Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)
  nth_rw 1 [pentagonalSeries_dissect_odd hp_odd hp5 R]
  rw [dissect_sum, Finset.sum_eq_single (cuiGuPivot p)]
  · rw [ramanujanTheta_cuiGuParam_eq_expand_inner hp hp3 (cuiGuPivot_mem_Icc hp hp3) R,
      dissect_units_zsmul, pentagonal_neg_cuiGuPivot_eq hp hp3,
      dissect_X_pow_mul_expand_self hp.ne_zero]
    simp only [cuiGuSliceInner, ↓reduceIte]
  · intro r hr hne
    rw [ramanujanTheta_cuiGuParam_eq_expand_inner hp hp3 hr R, dissect_units_zsmul,
      dissect_X_pow_mul_expand_eq_zero hp.ne_zero
        (pentagonal_neg_not_modEq_of_ne_pivot hp hp3 hr hne),
      smul_zero]
  · intro hnot
    exact absurd (cuiGuPivot_mem_Icc hp hp3) hnot

private lemma cuiGu_pair_exceptional_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    pentagonal (-cuiGuPivot p) + 2 * pentagonal (-cuiGuPivot p) = (p ^ 2 - 1) / 8 := by
  have h := cuiGu_pentagonal_neg_exceptional hp hp3
  omega

/-- **Cui--Gu pair non-congruence**: for any prime `p > 3` such that `-2` is not a square in
`ZMod p` and any `r₁, r₂ ∈ [-(p - 1) / 2, (p - 1) / 2]`,
`pentagonal (-r₁) + 2 * pentagonal (-r₂) ≡ (p ^ 2 - 1) / 8 [MOD p]` holds if and only if
`r₁ = cuiGuPivot p` and `r₂ = cuiGuPivot p`. -/
theorem cuiGu_pair_modEq_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p)) {r₁ r₂ : ℤ}
    (hr₁ : r₁ ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ))
    (hr₂ : r₂ ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    pentagonal (-r₁) + 2 * pentagonal (-r₂) ≡ (p ^ 2 - 1) / 8 [MOD p] ↔
      r₁ = cuiGuPivot p ∧ r₂ = cuiGuPivot p := by
  refine ⟨fun hmod ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, cuiGu_pair_exceptional_eq hp hp3]⟩
  let : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h8 : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 :=
    Nat.mul_div_cancel' (eight_dvd_sq_sub_one_of_odd hp_odd)
  have h24 : 24 * (pentagonal (-r₁) + 2 * pentagonal (-r₂)) ≡ 3 * (p ^ 2 - 1) [MOD p] := by
    have hm := hmod.mul_left 24
    rwa [show 24 * ((p ^ 2 - 1) / 8) = 3 * (8 * ((p ^ 2 - 1) / 8)) by omega, h8] at hm
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hz : (6 * r₁ + 1) ^ 2 - (-2 : ℤ) * (6 * r₂ + 1) ^ 2 ≡ 0 [ZMOD p] := by
    have h1 := (Int.natCast_modEq_iff.mpr h24).add_right 3
    have hpA := two_mul_natCast_pentagonal_neg r₁
    have hpB := two_mul_natCast_pentagonal_neg r₂
    have hlhs : ((24 * (pentagonal (-r₁) + 2 * pentagonal (-r₂)) : ℕ) : ℤ) + 3 =
        (6 * r₁ + 1) ^ 2 - (-2 : ℤ) * (6 * r₂ + 1) ^ 2 := by
      push_cast; linarith
    have hrhs : ((3 * (p ^ 2 - 1) : ℕ) : ℤ) + 3 = (p : ℤ) * (3 * p) := by
      zify [hp1]; ring
    rw [hlhs, hrhs] at h1
    exact h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (p : ℤ) (3 * p)))
  have hleg : legendreSym p (-2) = -1 := (legendreSym.eq_neg_one_iff (p := p)).mpr hnsq
  obtain ⟨hd1, hd2⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg
    (Int.modEq_zero_iff_dvd.mp hz)
  exact ⟨eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp3 hr₁ hd1,
    eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp3 hr₂ hd2⟩

/-- **Cui--Gu prime-slice extraction for $f_1 f_2$**: for every prime `p > 3` such that `-2` is
not a square in `ZMod p` and every commutative ring `R`, the `(p, (p ^ 2 - 1) / 8)`-dissection of
`f_1 f_2` equals `f_p f_{2p}`. -/
theorem dissect_cuiGu_pentagonalSeries_mul_expand_two {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p)) (R : Type*) [CommRing R] :
    dissect p ((p ^ 2 - 1) / 8)
        (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand p hp.ne_zero (pentagonalSeries R) *
        expand (2 * p) (mul_ne_zero (NeZero.ne 2) hp.ne_zero) (pentagonalSeries R) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp5 : 5 ≤ p := by omega
  set I := Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)
  have hf1 : pentagonalSeries R = ∑ r₁ ∈ I,
      r₁.negOnePow • ((X : R⟦X⟧) ^ pentagonal (-r₁) *
        expand p hp.ne_zero (cuiGuSliceInner p hp r₁ R)) := by
    rw [pentagonalSeries_dissect_odd hp_odd hp5 R]
    exact Finset.sum_congr rfl fun r₁ hr₁ ↦ by
      rw [ramanujanTheta_cuiGuParam_eq_expand_inner hp hp3 hr₁ R]
  have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) = ∑ r₂ ∈ I,
      r₂.negOnePow • ((X : R⟦X⟧) ^ (2 * pentagonal (-r₂)) *
        expand p hp.ne_zero (expand 2 (NeZero.ne 2) (cuiGuSliceInner p hp r₂ R))) := by
    nth_rw 1 [hf1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_mul, map_pow, expand_X, ← pow_mul,
      expand_comp_expand',
      expand_congr_arg _ (mul_ne_zero (NeZero.ne 2) hp.ne_zero) (mul_comm p 2) _,
      ← expand_comp_expand' hp.ne_zero (NeZero.ne 2)]
  have hprod : pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      ∑ q ∈ I ×ˢ I, (q.1.negOnePow * q.2.negOnePow) •
        ((X : R⟦X⟧) ^ (pentagonal (-q.1) + 2 * pentagonal (-q.2)) *
          expand p hp.ne_zero
            (cuiGuSliceInner p hp q.1 R *
              expand 2 (NeZero.ne 2) (cuiGuSliceInner p hp q.2 R))) := by
    nth_rw 1 [hf1, hf2]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mul, zsmul_eq_mul,
      zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, pow_add, map_mul]
    ring
  rw [hprod, dissect_sum, Finset.sum_eq_single (cuiGuPivot p, cuiGuPivot p)]
  · rw [dissect_units_zsmul, Int.units_mul_self, one_smul, cuiGu_pair_exceptional_eq hp hp3,
      dissect_X_pow_mul_expand_self hp.ne_zero]
    simp only [cuiGuSliceInner, ↓reduceIte]
    rw [expand_comp_expand', expand_congr_arg _ _ (mul_comm p 2) _]
  · rintro ⟨r₁, r₂⟩ hmem hne
    rw [Finset.mem_product] at hmem
    have hnot : ¬ pentagonal (-r₁) + 2 * pentagonal (-r₂) ≡ (p ^ 2 - 1) / 8 [MOD p] := by
      rw [cuiGu_pair_modEq_iff hp hp3 hnsq hmem.1 hmem.2]
      exact fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    rw [dissect_units_zsmul, dissect_X_pow_mul_expand_eq_zero hp.ne_zero hnot, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_product.mpr ⟨cuiGuPivot_mem_Icc hp hp3, cuiGuPivot_mem_Icc hp hp3⟩)
      hnot

/-- Legendre-symbol formulation of `PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two` when
`legendreSym p (-2) = -1` for a prime `p > 3`. -/
theorem dissect_cuiGu_pentagonalSeries_mul_expand_two_of_legendreSym {p : ℕ}
    [Fact p.Prime] (hp3 : 3 < p) (hleg : legendreSym p (-2) = -1)
    (R : Type*) [CommRing R] :
    dissect p ((p ^ 2 - 1) / 8)
        (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand p (Fact.out : p.Prime).ne_zero (pentagonalSeries R) *
        expand (2 * p)
          (mul_ne_zero (NeZero.ne 2) (Fact.out : p.Prime).ne_zero)
          (pentagonalSeries R) :=
  dissect_cuiGu_pentagonalSeries_mul_expand_two Fact.out hp3
    ((legendreSym.eq_neg_one_iff (p := p)).mp hleg) R

end CuiGuExtraction

/-! ### 3. Ahmed--Baruah Odd-$p$ Dissection of $f_1^3$ -/

section AhmedBaruah

/-- The $k$-th Ahmed--Baruah slice series
$\sum_{n = 0}^{\infty} (-1)^n (2 p n + 2 k + 1) X^{n(p n + 2 k + 1)/2}$ in `R⟦X⟧`, defined via
finite cutoff truncation `n ∈ Finset.range (m + 1)` at degree `m`. -/
noncomputable def ahmedBaruahSliceSeries (p k : ℕ) (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun m ↦ coeff m (∑ n ∈ Finset.range (m + 1),
    ((-1 : R) ^ n * (2 * p * n + 2 * k + 1 : R)) •
      (X : R⟦X⟧) ^ (n * (p * n + 2 * k + 1) / 2))

lemma ahmedBaruahSliceSeries_def (p k : ℕ) (R : Type*) [CommRing R] :
    ahmedBaruahSliceSeries p k R = mk fun m ↦ coeff m (∑ n ∈ Finset.range (m + 1),
      ((-1 : R) ^ n * (2 * p * n + 2 * k + 1 : R)) •
        (X : R⟦X⟧) ^ (n * (p * n + 2 * k + 1) / 2)) := rfl

lemma coeff_ahmedBaruahSliceSeries (p k : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    coeff m (ahmedBaruahSliceSeries p k R) =
      coeff m (∑ n ∈ Finset.range (m + 1),
        ((-1 : R) ^ n * (2 * p * n + 2 * k + 1 : R)) •
          (X : R⟦X⟧) ^ (n * (p * n + 2 * k + 1) / 2)) := coeff_mk m _

private lemma self_le_ahmedBaruahExp {p : ℕ} (hp3 : 3 ≤ p) (k n : ℕ) :
    n ≤ n * (p * n + 2 * k + 1) / 2 := by
  rcases n with _ | n'
  · simp
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact Nat.mul_le_mul_left (n' + 1) (by nlinarith)

/-- Unconditional series convergence of `PowerSeries.ahmedBaruahSliceSeries` in
`PowerSeries.WithPiTopology` whenever `3 ≤ p`. -/
theorem hasSum_ahmedBaruahSliceSeries {p : ℕ} (hp3 : 3 ≤ p) (k : ℕ)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ ((-1 : R) ^ n * (2 * p * n + 2 * k + 1 : R)) •
        (X : R⟦X⟧) ^ (n * (p * n + 2 * k + 1) / 2))
      (ahmedBaruahSliceSeries p k R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  rw [coeff_ahmedBaruahSliceSeries, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  have hgt : m < n * (p * n + 2 * k + 1) / 2 :=
    lt_of_lt_of_le (by omega : m < n) (self_le_ahmedBaruahExp hp3 k n)
  rw [coeff_smul, coeff_X_pow]
  simp only [hgt.ne, ↓reduceIte, smul_zero]

/-- `tsum` representation of `PowerSeries.ahmedBaruahSliceSeries` in a Hausdorff topological
commutative ring when `3 ≤ p`. -/
theorem ahmedBaruahSliceSeries_eq_tsum {p : ℕ} (hp3 : 3 ≤ p) (k : ℕ)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ahmedBaruahSliceSeries p k R =
      ∑' n : ℕ, ((-1 : R) ^ n * (2 * p * n + 2 * k + 1 : R)) •
        (X : R⟦X⟧) ^ (n * (p * n + 2 * k + 1) / 2) :=
  (hasSum_ahmedBaruahSliceSeries hp3 k R).tsum_eq.symm

/-- Compatibility of `PowerSeries.ahmedBaruahSliceSeries` with coefficient ring homomorphisms
`PowerSeries.map φ`. -/
theorem ahmedBaruahSliceSeries_map (p k : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    map φ (ahmedBaruahSliceSeries p k R) = ahmedBaruahSliceSeries p k S := by
  ext m
  rw [coeff_map, coeff_ahmedBaruahSliceSeries, coeff_ahmedBaruahSliceSeries,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← coeff_map, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_pow, map_X]
  congr 2
  simp [map_ofNat]

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (p m : ℕ) (f : ℕ → M) :
    ∑ N ∈ Finset.range (p * m), f N =
      ∑ k ∈ Finset.range p, ∑ n ∈ Finset.range m, f (p * n + k) := by
  rw [Finset.sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma odd_tri_mul_add_eq {p : ℕ} (hp_odd : p % 2 = 1) (k n : ℕ) :
    (p * n + k) * (p * n + k + 1) / 2 =
      k * (k + 1) / 2 + p * (n * (p * n + 2 * k + 1) / 2) := by
  have heven : 2 ∣ n * (p * n + 2 * k + 1) := by
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · exact ⟨q * (p * (2 * q) + 2 * k + 1), by ring⟩
    · obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
      exact ⟨(2 * q + 1) * (2 * t * q + t + q + k + 1), by rw [ht]; ring⟩
  have h1 := two_mul_tri_nat' (p * n + k)
  have h2 := two_mul_tri_nat' k
  have h3 := Nat.mul_div_cancel' heven
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [Nat.mul_add 2, mul_left_comm 2 p, h1, h2, h3]
  ring

private lemma jacobiCubeSeries_eq_sum_range {p : ℕ} (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    jacobiCubeSeries R = ∑ k ∈ Finset.range p,
      ((-1 : R) ^ k) • ((X : R⟦X⟧) ^ (k * (k + 1) / 2) *
        expand p (by omega) (ahmedBaruahSliceSeries p k R)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hp0 : p ≠ 0 := by omega
  let t : ℕ → R⟦X⟧ := fun N ↦
    ((-1 : R) ^ N * (2 * N + 1 : R)) • (X : R⟦X⟧) ^ (N * (N + 1) / 2)
  have hterm : ∀ k n : ℕ, t (p * n + k) =
      ((-1 : R) ^ k) • ((X : R⟦X⟧) ^ (k * (k + 1) / 2) *
        expand p hp0 (((-1 : R) ^ n * (2 * p * n + 2 * k + 1 : R)) •
          (X : R⟦X⟧) ^ (n * (p * n + 2 * k + 1) / 2))) := fun k n ↦ by
    have hsign : (-1 : R) ^ (p * n + k) = (-1 : R) ^ k * (-1 : R) ^ n := by
      rw [pow_add, pow_mul, Odd.neg_one_pow ⟨p / 2, by omega⟩, mul_comm]
    change ((-1 : R) ^ (p * n + k) * (2 * (p * n + k : ℕ) + 1 : R)) •
        (X : R⟦X⟧) ^ ((p * n + k) * (p * n + k + 1) / 2) = _
    rw [hsign, odd_tri_mul_add_eq hp_odd k n, pow_add, pow_mul, map_smul, map_pow, expand_X,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
    push_cast
    simp only [map_mul, map_add, map_ofNat, map_one]
    ring
  ext d
  have hle_tri : ∀ N : ℕ, N ≤ N * (N + 1) / 2 := fun N ↦ by
    have := two_mul_tri_nat' N
    rcases N with _ | N' <;> [simp; nlinarith]
  have hLHS : coeff d (jacobiCubeSeries R) =
      ∑ N ∈ Finset.range (p * (d + 1)), coeff d (t N) :=
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp (hasSum_jacobiCubeSeries R) d).unique
      (hasSum_sum_of_ne_finset_zero fun N hN ↦ by
        rw [Finset.mem_range] at hN
        have hgt : d < N * (N + 1) / 2 := by
          have : d + 1 ≤ p * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
          have := hle_tri N; omega
        change coeff d (((-1 : R) ^ N * (2 * N + 1 : R)) • (X : R⟦X⟧) ^ (N * (N + 1) / 2)) = 0
        rw [coeff_smul, coeff_X_pow]
        simp only [hgt.ne, ↓reduceIte, smul_zero])
  rw [hLHS, sum_range_mul_eq p (d + 1), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_sum : HasSum (fun n : ℕ ↦ t (p * n + k))
      (((-1 : R) ^ k) • ((X : R⟦X⟧) ^ (k * (k + 1) / 2) *
        expand p hp0 (ahmedBaruahSliceSeries p k R))) := by
    refine ((((hasSum_ahmedBaruahSliceSeries hp3 k R).map (expand p hp0).toAddMonoidHom
      (WithPiTopology.continuous_expand (R := R) p hp0)).mul_left
      ((X : R⟦X⟧) ^ (k * (k + 1) / 2))).const_smul ((-1 : R) ^ k)).congr_fun fun n ↦ ?_
    exact hterm k n
  symm
  exact ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hk_sum d).unique
    (hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Finset.mem_range] at hn
      have hgt : d < (p * n + k) * (p * n + k + 1) / 2 := by
        have : d + 1 ≤ p * n := by nlinarith
        have := hle_tri (p * n + k); omega
      change coeff d (((-1 : R) ^ (p * n + k) * (2 * (p * n + k : ℕ) + 1 : R)) •
        (X : R⟦X⟧) ^ ((p * n + k) * (p * n + k + 1) / 2)) = 0
      rw [coeff_smul, coeff_X_pow]
      simp only [hgt.ne, ↓reduceIte, smul_zero])

private lemma ahmedBaruahSliceSeries_mid_eq {p : ℕ} (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    ahmedBaruahSliceSeries p ((p - 1) / 2) R =
      (p : R) • expand p (by omega) (pentagonalSeries R ^ 3) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hp0 : p ≠ 0 := by omega
  set k₀ : ℕ := (p - 1) / 2
  have hk₀ : 2 * k₀ + 1 = p := by omega
  have hk₀R : (2 * (k₀ : R) + 1 : R) = p := by
    simpa using congrArg (Nat.cast (R := R)) hk₀
  rw [pentagonalSeries_cube_eq_jacobiCubeSeries R]
  refine (hasSum_ahmedBaruahSliceSeries hp3 k₀ R).unique ?_
  refine (((hasSum_jacobiCubeSeries R).map (expand p hp0).toAddMonoidHom
    (WithPiTopology.continuous_expand (R := R) p hp0)).const_smul (p : R)).congr_fun fun n ↦ ?_
  have hexp : n * (p * n + 2 * k₀ + 1) / 2 = p * (n * (n + 1) / 2) := by
    rw [Nat.add_assoc, hk₀]
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
    have h1 := two_mul_tri_nat' n
    have hev : 2 ∣ n * (p * n + p) := by
      rw [show n * (p * n + p) = p * (n * (n + 1)) by ring, ← h1]
      exact ⟨p * (n * (n + 1) / 2), by ring⟩
    rw [Nat.mul_div_cancel' hev, mul_left_comm 2 p, h1]
    ring
  change ((-1 : R) ^ n * (2 * p * n + 2 * k₀ + 1 : R)) •
      (X : R⟦X⟧) ^ (n * (p * n + 2 * k₀ + 1) / 2) =
    (p : R) • expand p hp0
      (((-1 : R) ^ n * (2 * n + 1 : R)) • (X : R⟦X⟧) ^ (n * (n + 1) / 2))
  rw [hexp, map_smul, map_pow, expand_X, ← pow_mul, smul_smul]
  congr 1
  linear_combination ((-1 : R) ^ n) * hk₀R

/-- **Ahmed--Baruah odd-$p$ dissection of $f_1^3$**: for every odd integer `p ≥ 3` and commutative
ring `R`, `pentagonalSeries R ^ 3` decomposes into `p - 1` residue slices together with the
exceptional `(p - 1) / 2` slice `((p : R) * (-1 : R) ^ ((p - 1) / 2)) • X ^ ((p ^ 2 - 1) / 8) *
expand (p ^ 2) _ (pentagonalSeries R) ^ 3`. -/
theorem pentagonalSeries_cube_dissect_odd {p : ℕ} (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      (∑ k ∈ (Finset.range p).erase ((p - 1) / 2),
        ((-1 : R) ^ k) • ((X : R⟦X⟧) ^ (k * (k + 1) / 2) *
          expand p (by omega) (ahmedBaruahSliceSeries p k R))) +
      ((p : R) * (-1 : R) ^ ((p - 1) / 2)) •
        ((X : R⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
          expand (p ^ 2) (pow_ne_zero 2 (by omega)) (pentagonalSeries R) ^ 3) := by
  have hp0 : p ≠ 0 := by omega
  set k₀ : ℕ := (p - 1) / 2
  have hk₀_mem : k₀ ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hk₀_tri : k₀ * (k₀ + 1) / 2 = (p ^ 2 - 1) / 8 := by
    have htri := two_mul_tri_nat' k₀
    have hp_eq : p = 2 * k₀ + 1 := by omega
    have hsq : (2 * k₀ + 1) ^ 2 = 4 * (k₀ * (k₀ + 1)) + 1 := by ring
    rw [hp_eq, hsq]
    omega
  rw [pentagonalSeries_cube_eq_jacobiCubeSeries R, jacobiCubeSeries_eq_sum_range hp_odd hp3 R,
    ← Finset.sum_erase_add _ _ hk₀_mem]
  congr 1
  rw [hk₀_tri, ahmedBaruahSliceSeries_mid_eq hp_odd hp3 R, map_smul, expand_comp_expand',
    expand_congr_arg _ _ (sq p).symm _, map_pow, mul_smul_comm, smul_smul, mul_comm ((-1 : R) ^ k₀)]

/-- **Ahmed--Baruah triangular non-congruence**: for every prime `p ≥ 3` and every residue
`k ∈ (Finset.range p).erase ((p - 1) / 2)`, `k * (k + 1) / 2` is not congruent to
`(p ^ 2 - 1) / 8` modulo `p`. -/
theorem ahmedBaruah_tri_not_modEq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : k ∈ (Finset.range p).erase ((p - 1) / 2)) :
    ¬ k * (k + 1) / 2 ≡ (p ^ 2 - 1) / 8 [MOD p] := by
  rw [Finset.mem_erase, Finset.mem_range] at hk
  rcases hk with ⟨hne, hlt⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  intro hmod
  have h8 : 8 * (k * (k + 1) / 2) + 1 ≡ p ^ 2 [MOD p] := by
    have hm := (hmod.mul_left 8).add_right 1
    have hd := Nat.mul_div_cancel' (eight_dvd_sq_sub_one_of_odd hp_odd)
    rwa [hd, Nat.sub_add_cancel (by nlinarith : 1 ≤ p ^ 2)] at hm
  have hsq : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) ^ 2 := by
    have htri := two_mul_tri_nat' k; nlinarith
  rw [hsq] at h8
  have hdvd_sq : p ∣ (2 * k + 1) ^ 2 :=
    Nat.modEq_zero_iff_dvd.mp (h8.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p (by decide))))
  obtain ⟨q, hq⟩ := hp.dvd_of_dvd_pow hdvd_sq
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  exact hne (by omega)

/-- **Ahmed--Baruah prime-slice extraction for $f_c^3$**: for every prime `p ≥ 3`, `c ≠ 0` coprime
to `p`, and commutative ring `R`, extracting the `(p, c * ((p ^ 2 - 1) / 8))`-dissection of
`expand c hc (pentagonalSeries R ^ 3)` yields
`((p : R) * (-1 : R) ^ ((p - 1) / 2)) • expand (c * p) _ (pentagonalSeries R ^ 3)`. -/
theorem dissect_ahmedBaruah_expand_pentagonalSeries_cube {p c : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hc : c ≠ 0) (hcp : Nat.Coprime c p) (R : Type*) [CommRing R] :
    dissect p (c * ((p ^ 2 - 1) / 8))
        (expand c hc (pentagonalSeries R ^ 3)) =
      ((p : R) * (-1 : R) ^ ((p - 1) / 2)) •
        expand (c * p) (mul_ne_zero hc hp.ne_zero) (pentagonalSeries R ^ 3) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  nth_rw 1 [pentagonalSeries_cube_dissect_odd hp_odd hp3 R]
  rw [map_add, map_sum, dissect_add, dissect_sum]
  have hzero : ∑ x ∈ (Finset.range p).erase ((p - 1) / 2),
      dissect p (c * ((p ^ 2 - 1) / 8))
        (expand c hc (((-1 : R) ^ x) • ((X : R⟦X⟧) ^ (x * (x + 1) / 2) *
          expand p hp.ne_zero (ahmedBaruahSliceSeries p x R)))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : (c * (k * (k + 1) / 2)) % p ≠ (c * ((p ^ 2 - 1) / 8)) % p := fun heq ↦
      ahmedBaruah_tri_not_modEq hp hp3 hk
        (Nat.ModEq.cancel_left_of_coprime hcp.symm heq)
    rw [map_smul, map_mul, map_pow, expand_X, ← pow_mul, expand_comp_expand',
      expand_congr_arg _ (mul_ne_zero hc hp.ne_zero) (mul_comm p c) _,
      ← expand_comp_expand' hp.ne_zero hc,
      dissect_smul_X_pow_mul_expand_eq_zero hp.ne_zero hnot]
  rw [hzero, zero_add, map_smul, map_mul, map_pow, expand_X, ← pow_mul, ← map_pow,
    expand_comp_expand',
    expand_congr_arg _ (mul_ne_zero (mul_ne_zero hc hp.ne_zero) hp.ne_zero)
      (show p ^ 2 * c = c * p * p by ring) _,
    ← expand_comp_expand' hp.ne_zero (mul_ne_zero hc hp.ne_zero),
    dissect_smul_X_pow_mul_expand_self hp.ne_zero]

/-- **Ahmed--Baruah prime-slice extraction for $f_1^3$**: for every prime `p ≥ 3` and commutative
ring `R`, the `(p, (p ^ 2 - 1) / 8)`-dissection of `pentagonalSeries R ^ 3` equals
`((p : R) * (-1 : R) ^ ((p - 1) / 2)) • expand p hp.ne_zero (pentagonalSeries R ^ 3)`. -/
theorem dissect_ahmedBaruah_pentagonalSeries_cube {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    dissect p ((p ^ 2 - 1) / 8) (pentagonalSeries R ^ 3) =
      ((p : R) * (-1 : R) ^ ((p - 1) / 2)) •
        expand p hp.ne_zero (pentagonalSeries R ^ 3) := by
  have h := dissect_ahmedBaruah_expand_pentagonalSeries_cube hp hp3 one_ne_zero
    (Nat.coprime_one_left p) R
  have hexp1 : expand 1 one_ne_zero (pentagonalSeries R ^ 3) = pentagonalSeries R ^ 3 := by
    ext n; simp
  rw [one_mul, hexp1] at h
  rw [h]
  congr 1
  exact expand_congr_arg _ _ (one_mul p) _

/-! ### 4. Concrete Prime-$5$ Specializations -/

/-- Prime-`5` Ramanujan slice of the Euler pentagonal series:
`dissect 5 1 (pentagonalSeries R) = -expand 5 _ (pentagonalSeries R)`. -/
theorem dissect_five_pentagonalSeries (R : Type*) [CommRing R] :
    dissect 5 1 (pentagonalSeries R) = -expand 5 (NeZero.ne 5) (pentagonalSeries R) := by
  have h := dissect_cuiGu_pentagonalSeries (by decide : Nat.Prime 5) (by decide) R
  simpa [cuiGuPivot_five] using h

/-- Prime-`5` Cui--Gu slice of $f_1 f_2$ (witnessing `¬ IsSquare ((-2 : ℤ) : ZMod 5)`):
`dissect 5 3 (f_1 f_2) = f_5 f_{10}`. -/
theorem dissect_five_pentagonalSeries_mul_expand_two (R : Type*) [CommRing R] :
    dissect 5 3 (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 5 (NeZero.ne 5) (pentagonalSeries R) *
        expand 10 (NeZero.ne 10) (pentagonalSeries R) := by
  have hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod 5) := by decide
  have h := dissect_cuiGu_pentagonalSeries_mul_expand_two (by decide : Nat.Prime 5)
    (by decide) hnsq R
  simpa using h

/-- Prime-`5` Ahmed--Baruah slice of $f_1^3$:
`dissect 5 3 (pentagonalSeries R ^ 3) = (5 : R) • expand 5 _ (pentagonalSeries R ^ 3)`. -/
theorem dissect_five_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 5 3 (pentagonalSeries R ^ 3) =
      (5 : R) • expand 5 (NeZero.ne 5) (pentagonalSeries R ^ 3) := by
  have h := dissect_ahmedBaruah_pentagonalSeries_cube (by decide : Nat.Prime 5) (by decide) R
  simpa using h

end AhmedBaruah

end PowerSeries
