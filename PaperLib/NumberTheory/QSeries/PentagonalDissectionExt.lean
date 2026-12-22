module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Five-Dissection of Euler's Pentagonal Product and Hirschhorn's Identity

Formal $q$-series theory over arbitrary commutative rings `R` developing arithmetic-progression
$q$-Pochhammer products `PowerSeries.qPochhammerMod`, the Rogers--Ramanujan continued fraction
`PowerSeries.rogersRamanujan`, its $5$-expansion `PowerSeries.rogersRamanujanFive`, the Jacobi
product factors `PowerSeries.jacobiProd1` and `PowerSeries.jacobiProd2`, the $5$-dissection of
`PowerSeries.pentagonalSeries R` via `PowerSeries.jacobi_triple_product` and six quadratic
bijections, the cyclotomic fifth-root Euler product identity and `CyclotomicField 5 ℚ` descent,
Hirschhorn's $5$-dissection of `Nat.Partition.partitionSeries R`, and Ramanujan's partition
congruence $p(5 n + 4) \equiv 0 \pmod{5}$.

## Main declarations

* `PowerSeries.qPochhammerMod`, `PowerSeries.coeff_qPochhammerMod_eq_prod`,
  `PowerSeries.isUnit_qPochhammerMod`, `PowerSeries.expand_qPochhammerMod`,
  `PowerSeries.hasProd_qPochhammerMod`, `PowerSeries.qPochhammerMod_eq_tprod`,
  `PowerSeries.qPochhammerMod_one_one`, `PowerSeries.qPochhammerMod_self_eq_expand`,
  `PowerSeries.ringInverse_pentagonalSeries_eq_partitionSeries`,
  `PowerSeries.pentagonalSeries_mul_ringInverse`, `PowerSeries.rogersRamanujan`,
  `PowerSeries.ringInverse_mul_pentagonalSeries`, `PowerSeries.rogersRamanujanFive`,
  `PowerSeries.isUnit_ringInverse_pentagonalSeries`, `PowerSeries.jacobiProd1`,
  `PowerSeries.constantCoeff_ringInverse_pentagonalSeries`, `PowerSeries.jacobiProd2`,
  `PowerSeries.rogersRamanujan_mul_jacobiProd2`,
  `PowerSeries.rogersRamanujan_eq_jacobiProd1_mul_ringInverse`,
  `PowerSeries.ringInverse_rogersRamanujan_eq_jacobiProd2_mul_ringInverse`,
  `PowerSeries.expand_ringInverse_rogersRamanujan`,
  `PowerSeries.rogersRamanujanFive_eq_qPochhammerMod`.
* `PowerSeries.jacobiExp`, `PowerSeries.coeff_jacobiProd_eq_sum`, `PowerSeries.hasSum_jacobiProd1`,
  `PowerSeries.jacobiProd1_eq_tsum`, `PowerSeries.hasSum_jacobiProd2`,
  `PowerSeries.jacobiProd2_eq_tsum`, `PowerSeries.coeff_jacobiProd1_eq_sum`,
  `PowerSeries.coeff_jacobiProd2_eq_sum`, `PowerSeries.coeff_jacobiProd1_jacobiExp`,
  `PowerSeries.coeff_jacobiProd1_eq_zero`, `PowerSeries.coeff_jacobiProd2_jacobiExp`,
  `PowerSeries.coeff_jacobiProd2_eq_zero`.
* `PowerSeries.dissect_five_three_pentagonalSeries`,
  `PowerSeries.dissect_five_four_pentagonalSeries`,
  `PowerSeries.dissect_five_one_pentagonalSeries`, `PowerSeries.dissect_five_zero_pentagonalSeries`,
  `PowerSeries.dissect_five_two_pentagonalSeries`,
  `PowerSeries.pentagonalSeries_eq_expand_twentyFive_mul`.
* `PowerSeries.prod_range_five_one_sub_pow_mul`, `PowerSeries.prod_range_five_sub_sub_sq_mul`,
  `PowerSeries.mul_hirschhornPoly`, `PowerSeries.rescale_expand_five`,
  `PowerSeries.prod_rescale_pentagonalSeries_mul_expand_twentyFive`,
  `PowerSeries.exists_ringHom_int_primitive_fifth_root`,
  `PowerSeries.expand_five_pentagonalSeries_pow_six`, `PowerSeries.hirschhornDissectionFactor`,
  `PowerSeries.pentagonalSeries_mul_expand_twentyFive_pow_five_mul_hirschhorn`,
  `PowerSeries.partitionSeries_eq_hirschhorn`, `PowerSeries.dissect_five_four_partitionSeries`,
  `Nat.Partition.five_dvd_card_partition_five_mul_add_four_of_hirschhorn`,
  `PowerSeries.coeff_four_partitionSeries`, `PowerSeries.card_partition_four_of_hirschhorn`,
  `PowerSeries.coeff_one_rogersRamanujan`, `PowerSeries.rogersRamanujan_ne_one`.

## References

* Yen-Chi Roger Lin, Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers*,
  arXiv:2406.14851 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Arithmetic-Progression $q$-Pochhammer Products and Pentagonal Reciprocity -/

section QPochhammerMod
private lemma isUnit_of_cc_one {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    IsUnit f := isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)
private lemma cc_ringInverse_of_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : constantCoeff (Ring.inverse f) = 1 := by
  have h := (isUnit_of_cc_one hf).map_ringInverse constantCoeff; rwa [hf, Ring.inverse_one] at h
private lemma two_mul_tri_local (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
private lemma two_mul_tri_pred_local (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_local m

/-- Arithmetic-progression infinite $q$-Pochhammer product
`(X^a; X^m)_∞ = ∏' i, (1 - X^(m * i + a))` in `R⟦X⟧`, defined via stabilized finite prefixes. -/
noncomputable def qPochhammerMod (R : Type*) [CommRing R] (a m : ℕ) : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 - (X : R⟦X⟧) ^ (m * i + a)))
lemma qPochhammerMod_def (R : Type*) [CommRing R] (a m : ℕ) :
    qPochhammerMod R a m =
      mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 - (X : R⟦X⟧) ^ (m * i + a))) := rfl
lemma coeff_qPochhammerMod (R : Type*) [CommRing R] (a m n : ℕ) :
    coeff n (qPochhammerMod R a m) =
      coeff n (∏ i ∈ Finset.range (n + 1), (1 - (X : R⟦X⟧) ^ (m * i + a))) := coeff_mk n _

/-- For `1 ≤ m` and `n + 1 ≤ M`, the `n`-th coefficient of `qPochhammerMod R a m` equals that of
the finite prefix product over `Finset.range M`. -/
theorem coeff_qPochhammerMod_eq_prod (R : Type*) [CommRing R] (a : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (n M : ℕ) (hM : n + 1 ≤ M) :
    coeff n (qPochhammerMod R a m) =
      coeff n (∏ i ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (m * i + a))) := by
  rw [coeff_qPochhammerMod]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hM) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))
@[simp, grind =] lemma constantCoeff_qPochhammerMod (R : Type*) [CommRing R] {a m : ℕ}
    (ha : 1 ≤ a) : constantCoeff (qPochhammerMod R a m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qPochhammerMod, Finset.prod_range_one, mul_zero,
    zero_add, coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_pow, constantCoeff_X,
    zero_pow (by omega), sub_zero]

/-- For `1 ≤ a`, `qPochhammerMod R a m` is a unit in `R⟦X⟧`. -/
theorem isUnit_qPochhammerMod (R : Type*) [CommRing R] {a m : ℕ} (ha : 1 ≤ a) :
    IsUnit (qPochhammerMod R a m) := isUnit_of_cc_one (constantCoeff_qPochhammerMod R ha)
@[simp, grind =] theorem map_qPochhammerMod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a m : ℕ) : map f (qPochhammerMod R a m) = qPochhammerMod S a m := by
  ext n; rw [coeff_map, coeff_qPochhammerMod, coeff_qPochhammerMod, ← coeff_map]; simp [map_prod]

/-- Expanding `qPochhammerMod R a m` by `X ↦ X ^ k` yields `qPochhammerMod R (k * a) (k * m)`
whenever `1 ≤ m` and `k ≠ 0`. -/
theorem expand_qPochhammerMod (R : Type*) [CommRing R] (a : ℕ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (hk : k ≠ 0) : expand k hk (qPochhammerMod R a m) = qPochhammerMod R (k * a) (k * m) := by
  have hexp : ∀ M : ℕ, expand k hk (∏ i ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (m * i + a))) =
      ∏ i ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (k * m * i + k * a)) := fun M ↦ by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; ring
  ext n; by_cases hkd : k ∣ n
  · rcases hkd with ⟨j, rfl⟩
    have hle : j + 1 ≤ k * j + 1 := Nat.add_le_add_right
      (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hk)) 1
    rw [coeff_expand_mul, coeff_qPochhammerMod_eq_prod R a hm j (k * j + 1) hle,
      ← coeff_expand_mul k hk, hexp, coeff_qPochhammerMod]
  · rw [coeff_expand_of_not_dvd k hk _ hkd, coeff_qPochhammerMod, ← hexp,
      coeff_expand_of_not_dvd k hk _ hkd]

/-- Convergence of `∏ i, (1 - X ^ (m * i + a))` to `qPochhammerMod R a m` for `1 ≤ m`. -/
theorem hasProd_qPochhammerMod (R : Type*) [CommRing R] [TopologicalSpace R] (a : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : HasProd (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (m * i + a)) (qPochhammerMod R a m) := by
  have h := hasProd_one_sub_mul_pow ((X : R⟦X⟧) ^ a)
    (by rw [map_pow, constantCoeff_X, zero_pow (Nat.ne_zero_of_lt hm)])
  have hprod : (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ m) ^ i) =
      fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (m * i + a) := funext fun i ↦ by
    rw [← pow_mul, ← pow_add, add_comm a]
  rw [hprod] at h; simpa only [qPochhammerMod_def] using h

/-- Infinite product identity `qPochhammerMod R a m = ∏' i, (1 - X ^ (m * i + a))` for `1 ≤ m`. -/
theorem qPochhammerMod_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (a : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    qPochhammerMod R a m = ∏' i : ℕ, (1 - (X : R⟦X⟧) ^ (m * i + a)) :=
  (hasProd_qPochhammerMod R a hm).tprod_eq.symm

/-- `qPochhammerMod R 1 1` coincides with Euler's pentagonal series `pentagonalSeries R`. -/
theorem qPochhammerMod_one_one (R : Type*) [CommRing R] :
    qPochhammerMod R 1 1 = pentagonalSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have h := hasProd_qPochhammerMod R 1 le_rfl
  rw [show (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (1 * i + 1)) = fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1) from
    funext fun i ↦ by rw [one_mul]] at h
  exact h.unique (WithPiTopology.hasProd_one_sub_X_pow R)

/-- For `1 ≤ m`, `qPochhammerMod R m m` equals `expand m _ (pentagonalSeries R)`. -/
theorem qPochhammerMod_self_eq_expand (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    qPochhammerMod R m m = expand m (Nat.ne_zero_of_lt hm) (pentagonalSeries R) := by
  rw [← qPochhammerMod_one_one, expand_qPochhammerMod R 1 le_rfl m (Nat.ne_zero_of_lt hm), mul_one]
private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  rw [← qPochhammerMod_one_one, map_qPochhammerMod, qPochhammerMod_one_one]

/-- Over any commutative ring `R`, `Ring.inverse (pentagonalSeries R)` coincides with
`Nat.Partition.partitionSeries R`. -/
theorem ringInverse_pentagonalSeries_eq_partitionSeries (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) = Nat.Partition.partitionSeries R := by
  have h := (Ring.inverse_mul_eq_iff_eq_mul (pentagonalSeries R) 1
    (Nat.Partition.partitionSeries R) (isUnit_pentagonalSeries R)).mpr
    (Nat.Partition.pentagonalSeries_mul_partitionSeries R).symm
  rwa [mul_one] at h
/-- `pentagonalSeries R` is right-inverse to `Ring.inverse (pentagonalSeries R)`. -/
theorem pentagonalSeries_mul_ringInverse (R : Type*) [CommRing R] :
    pentagonalSeries R * Ring.inverse (pentagonalSeries R) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_pentagonalSeries R)

/-- `Ring.inverse (pentagonalSeries R)` is left-inverse to `pentagonalSeries R`. -/
theorem ringInverse_mul_pentagonalSeries (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) * pentagonalSeries R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries R)

/-- `Ring.inverse (pentagonalSeries R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_ringInverse_pentagonalSeries (R : Type*) [CommRing R] :
    IsUnit (Ring.inverse (pentagonalSeries R)) :=
  isUnit_ringInverse.mpr (isUnit_pentagonalSeries R)

/-- Constant coefficient of `Ring.inverse (pentagonalSeries R)` equals `1`. -/
theorem constantCoeff_ringInverse_pentagonalSeries (R : Type*) [CommRing R] :
    constantCoeff (Ring.inverse (pentagonalSeries R)) = 1 :=
  cc_ringInverse_of_one (constantCoeff_pentagonalSeries R)
end QPochhammerMod

/-! ### Rogers--Ramanujan Continued Fraction and Jacobi Product Factors -/

section RogersRamanujan

/-- Rogers--Ramanujan continued fraction
`R(X) = (X; X^5)_∞ (X^4; X^5)_∞ ((X^2; X^5)_∞ (X^3; X^5)_∞)⁻¹` in `R⟦X⟧`. -/
noncomputable def rogersRamanujan (R : Type*) [CommRing R] : R⟦X⟧ :=
  qPochhammerMod R 1 5 * qPochhammerMod R 4 5 *
    Ring.inverse (qPochhammerMod R 2 5 * qPochhammerMod R 3 5)
lemma rogersRamanujan_def (R : Type*) [CommRing R] :
    rogersRamanujan R = qPochhammerMod R 1 5 * qPochhammerMod R 4 5 *
      Ring.inverse (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) := rfl

/-- The $5$-expanded Rogers--Ramanujan continued fraction `R(X^5)` in `R⟦X⟧`. -/
noncomputable def rogersRamanujanFive (R : Type*) [CommRing R] : R⟦X⟧ :=
  (rogersRamanujan R).expand 5 (by decide)
lemma rogersRamanujanFive_def (R : Type*) [CommRing R] :
    rogersRamanujanFive R = (rogersRamanujan R).expand 5 (by decide) := rfl

/-- First Jacobi triple-product factor `(X; X^5)_∞ (X^4; X^5)_∞ (X^5; X^5)_∞` in `R⟦X⟧`. -/
noncomputable def jacobiProd1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  qPochhammerMod R 1 5 * qPochhammerMod R 4 5 * expand 5 (by decide) (pentagonalSeries R)
lemma jacobiProd1_def (R : Type*) [CommRing R] :
    jacobiProd1 R =
      qPochhammerMod R 1 5 * qPochhammerMod R 4 5 * expand 5 (by decide) (pentagonalSeries R) := rfl

/-- Second Jacobi triple-product factor `(X^2; X^5)_∞ (X^3; X^5)_∞ (X^5; X^5)_∞` in `R⟦X⟧`. -/
noncomputable def jacobiProd2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  qPochhammerMod R 2 5 * qPochhammerMod R 3 5 * expand 5 (by decide) (pentagonalSeries R)
lemma jacobiProd2_def (R : Type*) [CommRing R] :
    jacobiProd2 R =
      qPochhammerMod R 2 5 * qPochhammerMod R 3 5 * expand 5 (by decide) (pentagonalSeries R) := rfl
private lemma isUnit_qPochhammerMod_two_mul_three (R : Type*) [CommRing R] :
    IsUnit (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) :=
  (isUnit_qPochhammerMod R (by decide)).mul (isUnit_qPochhammerMod R (by decide))
@[simp, grind =] lemma constantCoeff_jacobiProd1 (R : Type*) [CommRing R] :
    constantCoeff (jacobiProd1 R) = 1 := by simp [jacobiProd1_def]
/-- `jacobiProd1 R` is a unit in `R⟦X⟧`. -/
theorem isUnit_jacobiProd1 (R : Type*) [CommRing R] : IsUnit (jacobiProd1 R) :=
  isUnit_of_cc_one (constantCoeff_jacobiProd1 R)
@[simp] theorem jacobiProd1_mul_ringInverse (R : Type*) [CommRing R] :
    jacobiProd1 R * Ring.inverse (jacobiProd1 R) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_jacobiProd1 R)
@[simp] theorem ringInverse_mul_jacobiProd1 (R : Type*) [CommRing R] :
    Ring.inverse (jacobiProd1 R) * jacobiProd1 R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_jacobiProd1 R)
@[simp, grind =] theorem map_jacobiProd1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (jacobiProd1 R) = jacobiProd1 S := by simp [jacobiProd1_def, map_pentagonalSeries]
@[simp, grind =] lemma constantCoeff_jacobiProd2 (R : Type*) [CommRing R] :
    constantCoeff (jacobiProd2 R) = 1 := by simp [jacobiProd2_def]
/-- `jacobiProd2 R` is a unit in `R⟦X⟧`. -/
theorem isUnit_jacobiProd2 (R : Type*) [CommRing R] : IsUnit (jacobiProd2 R) :=
  isUnit_of_cc_one (constantCoeff_jacobiProd2 R)
@[simp] theorem jacobiProd2_mul_ringInverse (R : Type*) [CommRing R] :
    jacobiProd2 R * Ring.inverse (jacobiProd2 R) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_jacobiProd2 R)
@[simp] theorem ringInverse_mul_jacobiProd2 (R : Type*) [CommRing R] :
    Ring.inverse (jacobiProd2 R) * jacobiProd2 R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_jacobiProd2 R)
@[simp, grind =] theorem map_jacobiProd2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (jacobiProd2 R) = jacobiProd2 S := by simp [jacobiProd2_def, map_pentagonalSeries]
@[simp, grind =] lemma constantCoeff_rogersRamanujan (R : Type*) [CommRing R] :
    constantCoeff (rogersRamanujan R) = 1 := by
  rw [rogersRamanujan_def, map_mul, map_mul, constantCoeff_qPochhammerMod R (by decide),
    constantCoeff_qPochhammerMod R (by decide), cc_ringInverse_of_one (by simp), mul_one, mul_one]
/-- `rogersRamanujan R` is a unit in `R⟦X⟧`. -/
theorem isUnit_rogersRamanujan (R : Type*) [CommRing R] : IsUnit (rogersRamanujan R) :=
  isUnit_of_cc_one (constantCoeff_rogersRamanujan R)
@[simp] theorem rogersRamanujan_mul_ringInverse (R : Type*) [CommRing R] :
    rogersRamanujan R * Ring.inverse (rogersRamanujan R) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_rogersRamanujan R)
@[simp] theorem ringInverse_mul_rogersRamanujan (R : Type*) [CommRing R] :
    Ring.inverse (rogersRamanujan R) * rogersRamanujan R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_rogersRamanujan R)
/-- `Ring.inverse (rogersRamanujan R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_ringInverse_rogersRamanujan (R : Type*) [CommRing R] :
    IsUnit (Ring.inverse (rogersRamanujan R)) := isUnit_ringInverse.mpr (isUnit_rogersRamanujan R)
@[simp, grind =] lemma constantCoeff_ringInverse_rogersRamanujan (R : Type*) [CommRing R] :
    constantCoeff (Ring.inverse (rogersRamanujan R)) = 1 :=
  cc_ringInverse_of_one (constantCoeff_rogersRamanujan R)
@[simp, grind =] theorem map_rogersRamanujan {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : map f (rogersRamanujan R) = rogersRamanujan S := by
  rw [rogersRamanujan_def, map_mul, map_mul, map_qPochhammerMod, map_qPochhammerMod,
    (isUnit_qPochhammerMod_two_mul_three R).map_ringInverse (map f), map_mul, map_qPochhammerMod,
    map_qPochhammerMod, rogersRamanujan_def]
@[simp, grind =] lemma constantCoeff_rogersRamanujanFive (R : Type*) [CommRing R] :
    constantCoeff (rogersRamanujanFive R) = 1 := by
  rw [rogersRamanujanFive_def, constantCoeff_expand, constantCoeff_rogersRamanujan]
/-- `rogersRamanujanFive R` is a unit in `R⟦X⟧`. -/
theorem isUnit_rogersRamanujanFive (R : Type*) [CommRing R] : IsUnit (rogersRamanujanFive R) :=
  isUnit_of_cc_one (constantCoeff_rogersRamanujanFive R)
@[simp] theorem rogersRamanujanFive_mul_ringInverse (R : Type*) [CommRing R] :
    rogersRamanujanFive R * Ring.inverse (rogersRamanujanFive R) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_rogersRamanujanFive R)
@[simp] theorem ringInverse_mul_rogersRamanujanFive (R : Type*) [CommRing R] :
    Ring.inverse (rogersRamanujanFive R) * rogersRamanujanFive R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_rogersRamanujanFive R)
/-- `Ring.inverse (rogersRamanujanFive R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_ringInverse_rogersRamanujanFive (R : Type*) [CommRing R] :
    IsUnit (Ring.inverse (rogersRamanujanFive R)) :=
  isUnit_ringInverse.mpr (isUnit_rogersRamanujanFive R)
@[simp, grind =] lemma constantCoeff_ringInverse_rogersRamanujanFive (R : Type*) [CommRing R] :
    constantCoeff (Ring.inverse (rogersRamanujanFive R)) = 1 :=
  cc_ringInverse_of_one (constantCoeff_rogersRamanujanFive R)
@[simp, grind =] theorem map_rogersRamanujanFive {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : map f (rogersRamanujanFive R) = rogersRamanujanFive S := by
  rw [rogersRamanujanFive_def, map_expand, map_rogersRamanujan, rogersRamanujanFive_def]

/-- Multiplying `rogersRamanujan R` by `jacobiProd2 R` gives `jacobiProd1 R`. -/
theorem rogersRamanujan_mul_jacobiProd2 (R : Type*) [CommRing R] :
    rogersRamanujan R * jacobiProd2 R = jacobiProd1 R := by
  have hcancel : Ring.inverse (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) *
      (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_qPochhammerMod_two_mul_three R)
  calc rogersRamanujan R * jacobiProd2 R
      = qPochhammerMod R 1 5 * qPochhammerMod R 4 5 *
          (Ring.inverse (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) *
            (qPochhammerMod R 2 5 * qPochhammerMod R 3 5)) *
          expand 5 (by decide) (pentagonalSeries R) := by
        rw [rogersRamanujan_def, jacobiProd2_def]; ring
    _ = jacobiProd1 R := by rw [hcancel, mul_one, jacobiProd1_def]

/-- `rogersRamanujan R = jacobiProd1 R * Ring.inverse (jacobiProd2 R)`. -/
theorem rogersRamanujan_eq_jacobiProd1_mul_ringInverse (R : Type*) [CommRing R] :
    rogersRamanujan R = jacobiProd1 R * Ring.inverse (jacobiProd2 R) := by
  rw [← rogersRamanujan_mul_jacobiProd2, mul_assoc, jacobiProd2_mul_ringInverse, mul_one]

/-- `Ring.inverse (rogersRamanujan R) = jacobiProd2 R * Ring.inverse (jacobiProd1 R)`. -/
theorem ringInverse_rogersRamanujan_eq_jacobiProd2_mul_ringInverse (R : Type*) [CommRing R] :
    Ring.inverse (rogersRamanujan R) = jacobiProd2 R * Ring.inverse (jacobiProd1 R) := by
  have h := congrArg (Ring.inverse (rogersRamanujan R) * · * Ring.inverse (jacobiProd1 R))
    (rogersRamanujan_mul_jacobiProd2 R)
  rw [← mul_assoc (Ring.inverse (rogersRamanujan R)), ringInverse_mul_rogersRamanujan, one_mul,
    mul_assoc, jacobiProd1_mul_ringInverse, mul_one] at h
  exact h.symm

/-- Expanding `Ring.inverse (rogersRamanujan R)` by `X ↦ X ^ 5` gives
`Ring.inverse (rogersRamanujanFive R)`. -/
theorem expand_ringInverse_rogersRamanujan (R : Type*) [CommRing R] :
    (Ring.inverse (rogersRamanujan R)).expand 5 (by decide) =
      Ring.inverse (rogersRamanujanFive R) :=
  (isUnit_rogersRamanujan R).map_ringInverse (expand 5 (by decide))

/-- Representation of `rogersRamanujanFive R` as a quotient of `qPochhammerMod` products of
modulus `25`. -/
theorem rogersRamanujanFive_eq_qPochhammerMod (R : Type*) [CommRing R] :
    rogersRamanujanFive R = qPochhammerMod R 5 25 * qPochhammerMod R 20 25 *
      Ring.inverse (qPochhammerMod R 10 25 * qPochhammerMod R 15 25) := by
  rw [rogersRamanujanFive_def, rogersRamanujan_def, map_mul, map_mul,
    (isUnit_qPochhammerMod_two_mul_three R).map_ringInverse (expand 5 (by decide)), map_mul,
    expand_qPochhammerMod R 1 (by decide) 5 (by decide),
    expand_qPochhammerMod R 4 (by decide) 5 (by decide),
    expand_qPochhammerMod R 2 (by decide) 5 (by decide),
    expand_qPochhammerMod R 3 (by decide) 5 (by decide)]
end RogersRamanujan

/-! ### Bilateral Series Expansions via `PowerSeries.jacobi_triple_product` -/

section JacobiExpansions

/-- The quadratic exponent `((5 * m ^ 2 - (5 - 2 * c) * m) / 2).toNat` in the Jacobi triple
product expansion of `(X^c; X^5)_∞ (X^(5-c); X^5)_∞ (X^5; X^5)_∞`. -/
def jacobiExp (c : ℕ) (m : ℤ) : ℕ := ((5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m) / 2).toNat
lemma jacobiExp_def (c : ℕ) (m : ℤ) :
    jacobiExp c m = ((5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m) / 2).toNat := rfl
@[simp, grind =] lemma jacobiExp_zero (c : ℕ) : jacobiExp c 0 = 0 := by simp [jacobiExp_def]

/-- Twice `jacobiExp c m` equals `5 * m ^ 2 - (5 - 2 * c) * m` in `ℤ` for `1 ≤ c ≤ 4`. -/
theorem two_mul_natCast_jacobiExp {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ) :
    2 * (jacobiExp c m : ℤ) = 5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m := by
  have hnonneg : 0 ≤ 5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m := by
    rcases lt_trichotomy m 0 with hm | rfl | hm <;> nlinarith
  have heven : 2 ∣ 5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m := by
    rw [show 5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m = 5 * (m * (m - 1)) + 2 * (c : ℤ) * m by ring]
    refine dvd_add (dvd_mul_of_dvd_right ?_ 5) ⟨(c : ℤ) * m, by ring⟩
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  rw [jacobiExp_def, Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by decide))]
  exact Int.mul_ediv_cancel' heven

/-- Bound `|m| ≤ jacobiExp c m` for `1 ≤ c ≤ 4`. -/
theorem abs_le_jacobiExp {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ) :
    |m| ≤ (jacobiExp c m : ℤ) := by
  have h2 := two_mul_natCast_jacobiExp hc1 hc4 m
  rcases lt_trichotomy m 0 with hm | rfl | hm <;> [rw [abs_of_neg hm]; simp; rw [abs_of_pos hm]]
  · nlinarith
  · nlinarith

/-- Injectivity of `jacobiExp c` on `ℤ` for `1 ≤ c ≤ 4`. -/
theorem jacobiExp_injective {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    Function.Injective (jacobiExp c) := fun x y hxy ↦ by
  have hx := two_mul_natCast_jacobiExp hc1 hc4 x; have hy := two_mul_natCast_jacobiExp hc1 hc4 y
  rw [hxy] at hx
  have hfac : (x - y) * (5 * (x + y) - (5 - 2 * (c : ℤ))) = 0 := by linear_combination hy - hx
  rcases mul_eq_zero.mp hfac with h | h <;> omega
private lemma jacobiTerm_neg_X_pow {R : Type*} [CommRing R] {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    (m : ℤ) :
    jacobiTerm (-(X : R⟦X⟧) ^ c) (-(X : R⟦X⟧) ^ (5 - c)) m =
      m.negOnePow • (X : R⟦X⟧) ^ jacobiExp c m := by
  rw [jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  congr 1; have hsub : ((5 - c : ℕ) : ℤ) = 5 - (c : ℤ) := by omega
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    suffices h : (2 : ℤ) * ((c * (n * (n + 1) / 2) + (5 - c) * (n * (n - 1) / 2) : ℕ) : ℤ) =
        2 * (jacobiExp c (n : ℤ) : ℤ) by congr 1; omega
    have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_local n
    have h3 : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      rcases n with _ | k
      · simp
      · have hk : ((2 * ((k + 1) * k / 2) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) :=
          congrArg Nat.cast (by simpa [Nat.add_sub_cancel] using two_mul_tri_pred_local (k + 1))
        simpa [Nat.add_sub_cancel] using hk
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, two_mul_natCast_jacobiExp hc1 hc4 (n : ℤ)]
    linear_combination (c : ℤ) * h2 + ((5 - c : ℕ) : ℤ) * h3 + (n : ℤ) * ((n : ℤ) - 1) * hsub
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    suffices h :
        (2 : ℤ) * ((c * (n * (n + 1) / 2) + (5 - c) * ((n + 1) * (n + 2) / 2) : ℕ) : ℤ) =
          2 * (jacobiExp c (Int.negSucc n) : ℤ) by congr 1; omega
    have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_local n
    have h3 : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * ((n : ℤ) + 2) := by exact_mod_cast two_mul_tri_local (n + 1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      two_mul_natCast_jacobiExp hc1 hc4 (Int.negSucc n), Int.negSucc_eq]
    linear_combination (c : ℤ) * h2 + ((5 - c : ℕ) : ℤ) * h3 +
      ((n : ℤ) + 1) * ((n : ℤ) + 2) * hsub
private lemma tprod_jacobiProd_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    qPochhammerMod R c 5 * qPochhammerMod R (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries R) =
      ∑' m : ℤ, jacobiTerm (-(X : R⟦X⟧) ^ c) (-(X : R⟦X⟧) ^ (5 - c)) m := by
  have ha : constantCoeff (-(X : R⟦X⟧) ^ c) = 0 := by simp [show c ≠ 0 by omega]
  have hb : constantCoeff (-(X : R⟦X⟧) ^ (5 - c)) = 0 := by simp [show 5 - c ≠ 0 by omega]
  have h := jacobi_triple_product ha hb
  have hab : (-(X : R⟦X⟧) ^ c) * (-(X : R⟦X⟧) ^ (5 - c)) = X ^ 5 := by
    rw [neg_mul_neg, ← pow_add, show c + (5 - c) = 5 by omega]
  have hc_prod : ∀ k, 1 ≤ k →
      (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ 5) ^ n)) = qPochhammerMod R k 5 :=
    fun k _ ↦ by
      rw [qPochhammerMod_eq_tprod R k (by decide)]
      congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, add_comm k, sub_eq_add_neg]
  rw [hab, show (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 5) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * (n + 1))) by congr 1; funext n; rw [← pow_mul],
    ← expand_pentagonalSeries_eq_tprod (by decide : 5 ≠ 0), hc_prod c hc1,
    hc_prod (5 - c) (by omega)] at h
  rw [← h]; ring

/-- Coefficient formula for `(X^c; X^5)_∞ (X^(5-c); X^5)_∞ (X^5; X^5)_∞` (`1 ≤ c ≤ 4`, `d ≤ B`). -/
theorem coeff_jacobiProd_eq_sum (R : Type*) [CommRing R] {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    {d B : ℕ} (hB : d ≤ B) :
    coeff d (qPochhammerMod R c 5 * qPochhammerMod R (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries R)) =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        if jacobiExp c m = d then (m.negOnePow : R) else 0 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have ha : constantCoeff (-(X : R⟦X⟧) ^ c) = 0 := by simp [show c ≠ 0 by omega]
  have hb : constantCoeff (-(X : R⟦X⟧) ^ (5 - c)) = 0 := by simp [show 5 - c ≠ 0 by omega]
  rw [tprod_jacobiProd_eq_tsum hc1 hc4, coeff_tsum_jacobiTerm ha hb, map_sum]
  simp_rw [jacobiTerm_neg_X_pow hc1 hc4, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (C (R := R)), coeff_C_mul, coeff_X_pow]
  have hsub : ∀ m : ℤ,
      ((m.negOnePow : ℤ) : R) * (if d = jacobiExp c m then 1 else 0) =
        if jacobiExp c m = d then (m.negOnePow : R) else 0 := fun m ↦ by
    by_cases h : jacobiExp c m = d
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hsub]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm ↦ ?_
  rw [ite_eq_right]; intro hmd
  have := abs_le.mp (abs_le_jacobiExp hc1 hc4 m)
  exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
private lemma hasSum_jacobiProd_aux (R : Type*) [CommRing R] [TopologicalSpace R] {c : ℕ}
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    HasSum (fun m : ℤ ↦ m.negOnePow • (X : R⟦X⟧) ^ jacobiExp c m)
      (qPochhammerMod R c 5 * qPochhammerMod R (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  have hsum : ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
      coeff d (m.negOnePow • (X : R⟦X⟧) ^ jacobiExp c m) =
      coeff d (qPochhammerMod R c 5 * qPochhammerMod R (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries R)) := by
    rw [coeff_jacobiProd_eq_sum R hc1 hc4 le_rfl]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C (R := R)), coeff_C_mul, coeff_X_pow]
    by_cases h : jacobiExp c m = d
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C (R := R)), coeff_C_mul, coeff_X_pow]
  have hne : d ≠ jacobiExp c m := fun h ↦ by
    have := abs_le.mp (abs_le_jacobiExp hc1 hc4 m)
    exact hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  simp [hne]

/-- Bilateral series expansion `HasSum` for `jacobiProd1 R`. -/
theorem hasSum_jacobiProd1 (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ m.negOnePow • (X : R⟦X⟧) ^ jacobiExp 1 m) (jacobiProd1 R) := by
  simpa only [jacobiProd1_def] using hasSum_jacobiProd_aux R le_rfl (by decide)

/-- Bilateral `tsum` expansion `jacobiProd1 R = ∑' m : ℤ, m.negOnePow • X ^ jacobiExp 1 m`. -/
theorem jacobiProd1_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    jacobiProd1 R = ∑' m : ℤ, m.negOnePow • (X : R⟦X⟧) ^ jacobiExp 1 m :=
  (hasSum_jacobiProd1 R).tsum_eq.symm

/-- Bilateral series expansion `HasSum` for `jacobiProd2 R`. -/
theorem hasSum_jacobiProd2 (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ m.negOnePow • (X : R⟦X⟧) ^ jacobiExp 2 m) (jacobiProd2 R) := by
  simpa only [jacobiProd2_def] using hasSum_jacobiProd_aux R (by decide) (by decide)

/-- Bilateral `tsum` expansion `jacobiProd2 R = ∑' m : ℤ, m.negOnePow • X ^ jacobiExp 2 m`. -/
theorem jacobiProd2_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    jacobiProd2 R = ∑' m : ℤ, m.negOnePow • (X : R⟦X⟧) ^ jacobiExp 2 m :=
  (hasSum_jacobiProd2 R).tsum_eq.symm

/-- Coefficient formula for `jacobiProd1 R` at degree `d ≤ B`. -/
theorem coeff_jacobiProd1_eq_sum (R : Type*) [CommRing R] {d B : ℕ} (hB : d ≤ B) :
    coeff d (jacobiProd1 R) = ∑ m ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      if jacobiExp 1 m = d then (m.negOnePow : R) else 0 := by
  rw [jacobiProd1_def]; exact coeff_jacobiProd_eq_sum R le_rfl (by decide) hB

/-- Coefficient formula for `jacobiProd2 R` at degree `d ≤ B`. -/
theorem coeff_jacobiProd2_eq_sum (R : Type*) [CommRing R] {d B : ℕ} (hB : d ≤ B) :
    coeff d (jacobiProd2 R) = ∑ m ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      if jacobiExp 2 m = d then (m.negOnePow : R) else 0 := by
  rw [jacobiProd2_def]; exact coeff_jacobiProd_eq_sum R (by decide) (by decide) hB
private lemma coeff_jacobiProd_jacobiExp_aux (R : Type*) [CommRing R] {c : ℕ} (hc1 : 1 ≤ c)
    (hc4 : c ≤ 4) (m : ℤ) :
    coeff (jacobiExp c m) (qPochhammerMod R c 5 * qPochhammerMod R (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries R)) = m.negOnePow := by
  rw [coeff_jacobiProd_eq_sum R hc1 hc4 le_rfl, Finset.sum_eq_single m]
  · simp
  · intro x _ hxm; simp [mt (fun h ↦ jacobiExp_injective hc1 hc4 h) hxm]
  · intro hm; exact absurd (Finset.mem_Icc.mpr (abs_le.mp (abs_le_jacobiExp hc1 hc4 m))) hm
private lemma coeff_jacobiProd_eq_zero_aux (R : Type*) [CommRing R] {c : ℕ} (hc1 : 1 ≤ c)
    (hc4 : c ≤ 4) {d : ℕ} (hd : ∀ m : ℤ, jacobiExp c m ≠ d) :
    coeff d (qPochhammerMod R c 5 * qPochhammerMod R (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries R)) = 0 := by
  rw [coeff_jacobiProd_eq_sum R hc1 hc4 le_rfl]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hd m]
@[simp, grind =] theorem coeff_jacobiProd1_jacobiExp (R : Type*) [CommRing R] (m : ℤ) :
    coeff (jacobiExp 1 m) (jacobiProd1 R) = m.negOnePow := by
  simpa only [jacobiProd1_def] using coeff_jacobiProd_jacobiExp_aux R le_rfl (by decide) m

/-- Vanishing of `coeff d (jacobiProd1 R)` when `d` is not of the form `jacobiExp 1 m`. -/
theorem coeff_jacobiProd1_eq_zero (R : Type*) [CommRing R] {d : ℕ}
    (hd : ∀ m : ℤ, jacobiExp 1 m ≠ d) : coeff d (jacobiProd1 R) = 0 := by
  simpa only [jacobiProd1_def] using coeff_jacobiProd_eq_zero_aux R le_rfl (by decide) hd
@[simp, grind =] theorem coeff_jacobiProd2_jacobiExp (R : Type*) [CommRing R] (m : ℤ) :
    coeff (jacobiExp 2 m) (jacobiProd2 R) = m.negOnePow := by
  simpa only [jacobiProd2_def] using coeff_jacobiProd_jacobiExp_aux R (by decide) (by decide) m

/-- Vanishing of `coeff d (jacobiProd2 R)` when `d` is not of the form `jacobiExp 2 m`. -/
theorem coeff_jacobiProd2_eq_zero (R : Type*) [CommRing R] {d : ℕ}
    (hd : ∀ m : ℤ, jacobiExp 2 m ≠ d) : coeff d (jacobiProd2 R) = 0 := by
  simpa only [jacobiProd2_def] using coeff_jacobiProd_eq_zero_aux R (by decide) (by decide) hd
end JacobiExpansions

/-! ### Five-Dissection of Euler's Pentagonal Series -/

section PentagonalFiveDissection
private lemma abs_le_pentagonal_local (k : ℤ) : |k| ≤ (pentagonal k : ℤ) := by
  have h2 := two_mul_natCast_pentagonal k
  rcases lt_trichotomy k 0 with hk | rfl | hk <;>
    [rw [abs_of_neg hk]; rw [abs_zero]; rw [abs_of_pos hk]] <;> nlinarith
private lemma pentagonal_mod_five_eq (n : ℤ) :
    (pentagonal n : ℤ) % 5 =
      if n % 5 = 0 ∨ n % 5 = 2 then 0 else if n % 5 = 1 then 1 else 2 := by
  set P : ℤ := (pentagonal n : ℤ)
  have h2 : 2 * P = n * (3 * n - 1) := two_mul_natCast_pentagonal n
  obtain ⟨q, r, hdiv, hr0, hr5⟩ : ∃ q r : ℤ, n = 5 * q + r ∧ 0 ≤ r ∧ r < 5 :=
    ⟨n / 5, n % 5, by omega, by omega, by omega⟩
  have hring : (5 * q + r) * (3 * (5 * q + r) - 1) =
      5 * (15 * q ^ 2 + 6 * q * r - q) + r * (3 * r - 1) := by ring
  rw [hdiv, hring] at h2
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega
private lemma pentagonal_one_sub_five_mul (k : ℤ) :
    pentagonal (1 - 5 * k) = 25 * pentagonal k + 1 := by
  suffices h : 2 * (pentagonal (1 - 5 * k) : ℤ) = 2 * ((25 * pentagonal k + 1 : ℕ) : ℤ) by omega
  push_cast
  linear_combination two_mul_natCast_pentagonal (1 - 5 * k) - 25 * two_mul_natCast_pentagonal k
private lemma negOnePow_five_mul_add (k r : ℤ) :
    (Int.negOnePow (5 * k + r) : ℤ) = (Int.negOnePow k : ℤ) * (Int.negOnePow r : ℤ) := by
  rw [show 5 * k + r = 4 * k + (k + r) by ring, Int.negOnePow_add, Units.val_mul,
    Int.negOnePow_even _ ⟨2 * k, by ring⟩, Units.val_one, one_mul, Int.negOnePow_add,
    Units.val_mul]

/-- The `(5, 3)`-dissection of `pentagonalSeries R` vanishes over every commutative ring `R`. -/
theorem dissect_five_three_pentagonalSeries (R : Type*) [CommRing R] :
    dissect 5 3 (pentagonalSeries R) = 0 := by
  ext n; rw [coeff_dissect, map_zero, coeff_pentagonalSeries_eq_zero]
  rintro ⟨k, hk⟩; have := pentagonal_mod_five_eq k; omega

/-- The `(5, 4)`-dissection of `pentagonalSeries R` vanishes over every commutative ring `R`. -/
theorem dissect_five_four_pentagonalSeries (R : Type*) [CommRing R] :
    dissect 5 4 (pentagonalSeries R) = 0 := by
  ext n; rw [coeff_dissect, map_zero, coeff_pentagonalSeries_eq_zero]
  rintro ⟨k, hk⟩; have := pentagonal_mod_five_eq k; omega
private lemma dissect_five_one_pentagonalSeries_int :
    dissect 5 1 (pentagonalSeries ℤ) = -expand 5 (by decide) (pentagonalSeries ℤ) := by
  ext d; rw [coeff_dissect, map_neg]
  have hfrom : ∀ n : ℤ, pentagonal n = 5 * d + 1 → ∃ k : ℤ, 5 * pentagonal k = d := fun n hn ↦ by
    have := pentagonal_mod_five_eq n; have hn1 : n % 5 = 1 := by omega
    refine ⟨-(n / 5), ?_⟩
    rw [show n = 1 - 5 * -(n / 5) by omega, pentagonal_one_sub_five_mul] at hn; omega
  by_cases h5 : 5 ∣ d
  · rcases h5 with ⟨j, rfl⟩; rw [coeff_expand_mul]
    by_cases hj : j ∈ Set.range pentagonal
    · rcases hj with ⟨k, rfl⟩
      rw [show 5 * (5 * pentagonal k) + 1 = pentagonal (1 - 5 * k) by
          rw [pentagonal_one_sub_five_mul]; ring,
        coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
      have hsign := negOnePow_five_mul_add (-k) 1
      rw [show 5 * (-k) + 1 = 1 - 5 * k by ring, Int.negOnePow_neg, Int.negOnePow_one,
        Units.val_neg, Units.val_one, mul_neg, mul_one] at hsign
      exact hsign
    · rw [coeff_pentagonalSeries_eq_zero ℤ hj, neg_zero, coeff_pentagonalSeries_eq_zero ℤ]
      rintro ⟨n, hn⟩; rcases hfrom n hn with ⟨k, hk⟩; exact hj ⟨k, by omega⟩
  · rw [coeff_expand_of_not_dvd 5 (by decide) _ h5, neg_zero, coeff_pentagonalSeries_eq_zero ℤ]
    rintro ⟨n, hn⟩; rcases hfrom n hn with ⟨k, hk⟩; exact h5 ⟨pentagonal k, hk.symm⟩

/-- The `(5, 1)`-dissection of `pentagonalSeries R` equals `-expand 5 _ (pentagonalSeries R)`. -/
theorem dissect_five_one_pentagonalSeries (R : Type*) [CommRing R] :
    dissect 5 1 (pentagonalSeries R) = -expand 5 (by decide) (pentagonalSeries R) := by
  have h := congrArg (map (Int.castRingHom R)) dissect_five_one_pentagonalSeries_int
  rwa [← dissect_map, map_neg, map_expand, map_pentagonalSeries] at h
private def pentDiv5 (r k : ℤ) : ℕ := pentagonal (5 * k + r) / 5
private def pentExpFive (u : ℤ) : ℕ := 5 * pentagonal u
private lemma five_mul_pentDiv5_add {r c : ℤ}
    (hmod : ∀ k, (pentagonal (5 * k + r) : ℤ) % 5 = c) (k : ℤ) :
    5 * (pentDiv5 r k : ℤ) + c = (pentagonal (5 * k + r) : ℤ) := by
  have := hmod k; change 5 * ((pentagonal (5 * k + r) / 5 : ℕ) : ℤ) + c = _; omega
private lemma five_mul_pentDiv5_zero {r : ℤ} (hr : r = 0 ∨ r = 2) (k : ℤ) :
    5 * pentDiv5 r k = pentagonal (5 * k + r) := by
  have h := five_mul_pentDiv5_add (r := r) (c := 0) (fun m ↦ by
    have := pentagonal_mod_five_eq (5 * m + r); rcases hr with rfl | rfl <;> omega) k
  omega
private lemma five_mul_pentDiv5_two {r : ℤ} (hr : r = 3 ∨ r = 4) (k : ℤ) :
    5 * pentDiv5 r k + 2 = pentagonal (5 * k + r) := by
  have h := five_mul_pentDiv5_add (r := r) (c := 2) (fun m ↦ by
    have := pentagonal_mod_five_eq (5 * m + r); rcases hr with rfl | rfl <;> omega) k
  omega
private lemma ten_mul_natCast_pentDiv5_zero {r : ℤ} (hr : r = 0 ∨ r = 2) (k : ℤ) :
    10 * (pentDiv5 r k : ℤ) = (5 * k + r) * (3 * (5 * k + r) - 1) := by
  have h5 : 5 * (pentDiv5 r k : ℤ) = (pentagonal (5 * k + r) : ℤ) := by
    exact_mod_cast five_mul_pentDiv5_zero hr k
  linear_combination 2 * h5 + two_mul_natCast_pentagonal (5 * k + r)
private lemma ten_mul_natCast_pentDiv5_two {r : ℤ} (hr : r = 3 ∨ r = 4) (k : ℤ) :
    10 * (pentDiv5 r k : ℤ) = (5 * k + r) * (3 * (5 * k + r) - 1) - 4 := by
  have h5 : 5 * (pentDiv5 r k : ℤ) + 2 = (pentagonal (5 * k + r) : ℤ) := by
    exact_mod_cast five_mul_pentDiv5_two hr k
  linear_combination 2 * h5 + two_mul_natCast_pentagonal (5 * k + r)
private lemma ten_mul_natCast_pentExpFive (u : ℤ) :
    10 * (pentExpFive u : ℤ) = 25 * u * (3 * u - 1) := by
  change 10 * ((5 * pentagonal u : ℕ) : ℤ) = _; push_cast
  linear_combination 25 * two_mul_natCast_pentagonal u
private lemma ten_mul_natCast_jacobiExp {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ) :
    10 * (jacobiExp c m : ℤ) = 5 * (5 * m ^ 2 - (5 - 2 * (c : ℤ)) * m) := by
  linear_combination 5 * two_mul_natCast_jacobiExp hc1 hc4 m
private lemma abs_le_pentDiv5_add_one {r : ℤ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (k : ℤ) :
    |k| ≤ (pentDiv5 r k : ℤ) + 1 := by
  have h := abs_le.mp (abs_le_pentagonal_local (5 * k + r))
  change |k| ≤ ((pentagonal (5 * k + r) / 5 : ℕ) : ℤ) + 1; rw [abs_le]; omega
private lemma abs_le_pentExpFive_add_one (u : ℤ) : |u| ≤ (pentExpFive u : ℤ) + 1 := by
  have h := abs_le.mp (abs_le_pentagonal_local u)
  change |u| ≤ ((5 * pentagonal u : ℕ) : ℤ) + 1; rw [abs_le]; omega
private lemma abs_le_jacobiExp_add_one {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ) :
    |m| ≤ (jacobiExp c m : ℤ) + 1 := by have := abs_le_jacobiExp hc1 hc4 m; omega
private lemma pentDiv5_pair_inj {r₁ r₂ c : ℤ}
    (h1 : ∀ k, 5 * pentDiv5 r₁ k + c.toNat = pentagonal (5 * k + r₁))
    (h2 : ∀ k, 5 * pentDiv5 r₂ k + c.toNat = pentagonal (5 * k + r₂))
    {k₁ k₂ : ℤ} (heq : pentDiv5 r₁ k₁ = pentDiv5 r₂ k₂) : 5 * k₁ + r₁ = 5 * k₂ + r₂ :=
  pentagonal_injective (by have := h1 k₁; have := h2 k₂; omega)
private lemma pentExpFive_injective : Function.Injective pentExpFive := fun u₁ u₂ h ↦
  pentagonal_injective (by change 5 * pentagonal u₁ = 5 * pentagonal u₂ at h; omega)
private def sparseSum (f : ℤ → ℕ) (B d : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) ((B + 1 : ℕ) : ℤ),
    if f k = d then (Int.negOnePow k : ℤ) else 0
private lemma sparseSum_apply_of_le {f : ℤ → ℕ} (hf_inj : Function.Injective f)
    (hf_bound : ∀ m, |m| ≤ (f m : ℤ) + 1) {B : ℕ} (k : ℤ) (hk : f k ≤ B) :
    sparseSum f B (f k) = (Int.negOnePow k : ℤ) := by
  rw [sparseSum, Finset.sum_eq_single k]
  · simp
  · intro m _ hmk; simp [mt (fun h ↦ hf_inj h) hmk]
  · intro hk_mem; have hb := abs_le.mp (hf_bound k)
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hk_mem
private lemma sparseSum_eq_zero {f : ℤ → ℕ} {B d : ℕ} (h : ∀ k, f k ≠ d) :
    sparseSum f B d = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [h k]
private lemma coeff_expand_five_pentagonal_eq_sparseSum (B : ℕ) {d : ℕ} (hd : d ≤ B) :
    coeff d (expand 5 (by decide) (pentagonalSeries ℤ)) = sparseSum pentExpFive B d := by
  by_cases hrange : ∃ u, pentExpFive u = d
  · rcases hrange with ⟨u, rfl⟩
    rw [sparseSum_apply_of_le pentExpFive_injective abs_le_pentExpFive_add_one u hd]
    change coeff (5 * pentagonal u) _ = _
    rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal]; rfl
  · rw [sparseSum_eq_zero fun u hu ↦ hrange ⟨u, hu⟩]
    by_cases h5 : 5 ∣ d
    · rcases h5 with ⟨j, rfl⟩; rw [coeff_expand_mul, coeff_pentagonalSeries_eq_zero ℤ]
      rintro ⟨u, rfl⟩; exact hrange ⟨u, rfl⟩
    · exact coeff_expand_of_not_dvd 5 (by decide) _ h5
private lemma coeff_dissect_pair_eq_sparseSum {r₁ r₂ : ℤ} {rem : ℕ} (hrem : rem < 5)
    (hmod : ∀ n : ℤ, (pentagonal n : ℤ) % 5 = (rem : ℤ) ↔ n % 5 = r₁ ∨ n % 5 = r₂)
    (hr1 : 0 ≤ r₁ ∧ r₁ < 5) (hr2 : 0 ≤ r₂ ∧ r₂ < 5) (hne : r₁ ≠ r₂)
    (h5_1 : ∀ k, 5 * pentDiv5 r₁ k + rem = pentagonal (5 * k + r₁))
    (h5_2 : ∀ k, 5 * pentDiv5 r₂ k + rem = pentagonal (5 * k + r₂))
    (B : ℕ) {d : ℕ} (hd : d ≤ B) :
    coeff d (dissect 5 rem (pentagonalSeries ℤ)) =
      (Int.negOnePow r₁ : ℤ) * sparseSum (pentDiv5 r₁) B d +
        (Int.negOnePow r₂ : ℤ) * sparseSum (pentDiv5 r₂) B d := by
  have hinj1 : Function.Injective (pentDiv5 r₁) := fun k₁ k₂ h ↦ by
    have := pentDiv5_pair_inj (c := rem) h5_1 h5_1 h; omega
  have hinj2 : Function.Injective (pentDiv5 r₂) := fun k₁ k₂ h ↦ by
    have := pentDiv5_pair_inj (c := rem) h5_2 h5_2 h; omega
  have hdisj : ∀ m k, pentDiv5 r₁ m ≠ pentDiv5 r₂ k := fun m k h ↦ by
    have := pentDiv5_pair_inj (c := rem) h5_1 h5_2 h; omega
  rw [coeff_dissect]
  by_cases hrange : 5 * d + rem ∈ Set.range pentagonal
  · rcases hrange with ⟨n, hn⟩
    have hn_mod : n % 5 = r₁ ∨ n % 5 = r₂ := (hmod n).mp (by rw [hn]; omega)
    obtain ⟨k, hk⟩ : ∃ k, n = 5 * k + n % 5 := ⟨n / 5, by omega⟩
    rw [← hn, coeff_pentagonalSeries_pentagonal, Int.cast_id]
    rcases hn_mod with hr | hr
    · rw [hr] at hk; subst hk; have := h5_1 k; have hd_eq : pentDiv5 r₁ k = d := by omega
      subst hd_eq; rw [sparseSum_apply_of_le hinj1 (abs_le_pentDiv5_add_one hr1.1 (by omega)) k hd,
        sparseSum_eq_zero fun m ↦ (hdisj k m).symm, mul_zero, add_zero, negOnePow_five_mul_add]
      ring
    · rw [hr] at hk; subst hk; have := h5_2 k; have hd_eq : pentDiv5 r₂ k = d := by omega
      subst hd_eq; rw [sparseSum_apply_of_le hinj2 (abs_le_pentDiv5_add_one hr2.1 (by omega)) k hd,
        sparseSum_eq_zero fun m ↦ hdisj m k, mul_zero, zero_add, negOnePow_five_mul_add]; ring
  · rw [coeff_pentagonalSeries_eq_zero ℤ hrange, sparseSum_eq_zero, sparseSum_eq_zero, mul_zero,
      mul_zero, add_zero]
    · intro k _; have := h5_2 k; exact hrange ⟨5 * k + r₂, by omega⟩
    · intro k _; have := h5_1 k; exact hrange ⟨5 * k + r₁, by omega⟩
private def quadCount (f g : ℤ → ℕ) (n : ℕ) (r : ℤ) : ℕ :=
  ((Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)).filter
    fun x ↦ f x.1 + g x.2 = n ∧ (x.1 + x.2) % 2 = r).card
private lemma sum_antidiagonal_sparseSum_mul_sparseSum (f g : ℤ → ℕ) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, sparseSum f n p.1 * sparseSum g n p.2) =
      (quadCount f g n 0 : ℤ) - (quadCount f g n 1 : ℤ) := by
  set I := Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
  have hprod :
      (∑ p ∈ Finset.antidiagonal n, sparseSum f n p.1 * sparseSum g n p.2) =
        ∑ x ∈ I ×ˢ I,
          if f x.1 + g x.2 = n then (Int.negOnePow x.1 : ℤ) * (Int.negOnePow x.2 : ℤ) else 0 := by
    have hexp :
        (∑ p ∈ Finset.antidiagonal n, sparseSum f n p.1 * sparseSum g n p.2) =
          ∑ p ∈ Finset.antidiagonal n, ∑ x ∈ I ×ˢ I,
            (if f x.1 = p.1 then (Int.negOnePow x.1 : ℤ) else 0) *
              if g x.2 = p.2 then (Int.negOnePow x.2 : ℤ) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [sparseSum, sparseSum, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : f x.1 + g x.2 = n
    · simp only [h, ↓reduceIte]; rw [Finset.sum_eq_single (f x.1, g x.2)]
      · simp
      · intro p _ hp; by_cases h1 : f x.1 = p.1
        · simp [h1, show g x.2 ≠ p.2 from fun h2 ↦ hp (Prod.ext h1.symm h2.symm)]
        · simp [h1]
      · exact fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr h) hmem
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases (show f x.1 ≠ p.1 ∨ g x.2 ≠ p.2 by omega) with hne | hne <;> simp [hne]
  rw [hprod, quadCount, quadCount, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsign : (Int.negOnePow x.1 : ℤ) * (Int.negOnePow x.2 : ℤ) =
      if (x.1 + x.2) % 2 = 0 then 1 else -1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add]; split_ifs with h
    · rw [Int.negOnePow_even _ ⟨(x.1 + x.2) / 2, by omega⟩, Units.val_one]
    · rw [Int.negOnePow_odd _ ⟨(x.1 + x.2) / 2, by omega⟩, Units.val_neg, Units.val_one]
  rw [hsign]; by_cases h1 : f x.1 + g x.2 = n
  · by_cases h2 : (x.1 + x.2) % 2 = 0
    · simp [h1, h2]
    · simp [h1, (by omega : (x.1 + x.2) % 2 = 1)]
  · simp [h1]
private lemma quadCount_pent_bij {f₁ g₁ f₂ g₂ : ℤ → ℕ} (n : ℕ) (r₁ r₂ : ℤ)
    (hf₁ : ∀ k, |k| ≤ (f₁ k : ℤ) + 1) (hg₁ : ∀ m, |m| ≤ (g₁ m : ℤ) + 1)
    (hf₂ : ∀ u, |u| ≤ (f₂ u : ℤ) + 1) (hg₂ : ∀ v, |v| ≤ (g₂ v : ℤ) + 1)
    (φ₁ φ₂ ψ₁ ψ₂ : ℤ → ℤ → ℤ)
    (hlin : ∀ k m, (k + m) % 2 = r₁ →
      (φ₁ k m + φ₂ k m) % 2 = r₂ ∧ ψ₁ (φ₁ k m) (φ₂ k m) = k ∧ ψ₂ (φ₁ k m) (φ₂ k m) = m)
    (hlin' : ∀ u v, (u + v) % 2 = r₂ →
      (ψ₁ u v + ψ₂ u v) % 2 = r₁ ∧ φ₁ (ψ₁ u v) (ψ₂ u v) = u ∧ φ₂ (ψ₁ u v) (ψ₂ u v) = v)
    (hq : ∀ k m, (k + m) % 2 = r₁ →
      10 * (f₂ (φ₁ k m) : ℤ) + 10 * (g₂ (φ₂ k m) : ℤ) = 10 * (f₁ k : ℤ) + 10 * (g₁ m : ℤ)) :
    quadCount f₁ g₁ n r₁ = quadCount f₂ g₂ n r₂ := by
  have hmem : ∀ {f g : ℤ → ℕ} (_ : ∀ k, |k| ≤ (f k : ℤ) + 1) (_ : ∀ m, |m| ≤ (g m : ℤ) + 1)
      {x : ℤ × ℤ}, f x.1 + g x.2 = n →
      x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := fun hf hg x _ ↦ by
    have h1 := abs_le.mp (hf x.1); have h2 := abs_le.mp (hg x.2)
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [quadCount, quadCount]
  refine Finset.card_nbij' (fun x ↦ (φ₁ x.1 x.2, φ₂ x.1 x.2)) (fun y ↦ (ψ₁ y.1 y.2, ψ₂ y.1 y.2))
    (fun ⟨k, m⟩ hx ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      have hkm : f₁ k + g₁ m = n := hx.2.1; have h1 := hq k m hx.2.2
      have hadd : f₂ (φ₁ k m) + g₂ (φ₂ k m) = n := by omega
      exact ⟨hmem hf₂ hg₂ hadd, hadd, (hlin k m hx.2.2).1⟩)
    (fun ⟨u, v⟩ hy ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      have huv : f₂ u + g₂ v = n := hy.2.1; rcases hlin' u v hy.2.2 with ⟨hpar, hu, hv⟩
      have h1 := hq (ψ₁ u v) (ψ₂ u v) hpar; rw [hu, hv] at h1
      have hadd : f₁ (ψ₁ u v) + g₁ (ψ₂ u v) = n := by omega
      exact ⟨hmem hf₁ hg₁ hadd, hadd, hpar⟩)
    (fun ⟨k, m⟩ hx ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rcases (hlin k m hx.2.2).2 with ⟨h1, h2⟩; exact Prod.ext h1 h2)
    (fun ⟨u, v⟩ hy ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      rcases (hlin' u v hy.2.2).2 with ⟨h1, h2⟩; exact Prod.ext h1 h2)
private lemma quadCount_pent0_zero_eq (n : ℕ) :
    quadCount (pentDiv5 0) (jacobiExp 1) n 0 = quadCount pentExpFive (jacobiExp 2) n 0 := by
  refine quadCount_pent_bij n 0 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
    (abs_le_jacobiExp_add_one (by decide) (by decide)) (fun k m ↦ (k + m) / 2)
    (fun k m ↦ (m - 3 * k) / 2) (fun u v ↦ (u - v) / 2) (fun u v ↦ (3 * u + v) / 2)
    (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
    fun k m h ↦ ?_
  set t := (k + m) / 2
  rw [show (m - 3 * k) / 2 = t - 2 * k by omega, show m = 2 * t - k by omega,
    ten_mul_natCast_pentExpFive, ten_mul_natCast_jacobiExp (by decide) (by decide),
    ten_mul_natCast_pentDiv5_zero (by decide), ten_mul_natCast_jacobiExp (by decide) (by decide)]
  norm_num; ring
private lemma quadCount_pent2_one_eq (n : ℕ) :
    quadCount (pentDiv5 2) (jacobiExp 1) n 1 = quadCount pentExpFive (jacobiExp 2) n 1 := by
  refine quadCount_pent_bij n 1 1 (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
    (abs_le_jacobiExp_add_one (by decide) (by decide)) (fun k m ↦ (k - m + 1) / 2)
    (fun k m ↦ (3 * k + m + 1) / 2) (fun u v ↦ (u + v - 1) / 2) (fun u v ↦ (v - 3 * u + 1) / 2)
    (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
    fun k m h ↦ ?_
  set t := (k + m) / 2
  rw [show (k - m + 1) / 2 = k - t by omega, show (3 * k + m + 1) / 2 = k + t + 1 by omega,
    show m = 2 * t + 1 - k by omega, ten_mul_natCast_pentExpFive,
    ten_mul_natCast_jacobiExp (by decide) (by decide), ten_mul_natCast_pentDiv5_zero (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide)]; norm_num; ring
private lemma quadCount_pent0_one_eq_pent2_zero (n : ℕ) :
    quadCount (pentDiv5 0) (jacobiExp 1) n 1 = quadCount (pentDiv5 2) (jacobiExp 1) n 0 := by
  refine quadCount_pent_bij n 1 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide))
    (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide)) (fun k m ↦ (m - k - 1) / 2)
    (fun k m ↦ (-3 * k - m + 1) / 2) (fun u v ↦ (-u - v) / 2) (fun u v ↦ (3 * u - v + 2) / 2)
    (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
    fun k m h ↦ ?_
  set t := (k + m) / 2
  rw [show (m - k - 1) / 2 = t - k by omega, show (-3 * k - m + 1) / 2 = -k - t by omega,
    show m = 2 * t + 1 - k by omega, ten_mul_natCast_pentDiv5_zero (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide), ten_mul_natCast_pentDiv5_zero (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide)]; norm_num; ring
private lemma quadCount_pent3_one_eq (n : ℕ) :
    quadCount (pentDiv5 3) (jacobiExp 2) n 1 = quadCount pentExpFive (jacobiExp 1) n 1 := by
  refine quadCount_pent_bij n 1 1 (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
    (abs_le_jacobiExp_add_one (by decide) (by decide)) (fun k m ↦ (k - m + 1) / 2)
    (fun k m ↦ (-3 * k - m - 1) / 2) (fun u v ↦ (u - v - 1) / 2) (fun u v ↦ (-3 * u - v + 1) / 2)
    (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
    fun k m h ↦ ?_
  set t := (k + m) / 2
  rw [show (k - m + 1) / 2 = k - t by omega, show (-3 * k - m - 1) / 2 = -k - t - 1 by omega,
    show m = 2 * t + 1 - k by omega, ten_mul_natCast_pentExpFive,
    ten_mul_natCast_jacobiExp (by decide) (by decide), ten_mul_natCast_pentDiv5_two (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide)]; norm_num; ring
private lemma quadCount_pent4_one_eq (n : ℕ) :
    quadCount (pentDiv5 4) (jacobiExp 2) n 1 = quadCount pentExpFive (jacobiExp 1) n 0 := by
  refine quadCount_pent_bij n 1 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide)) abs_le_pentExpFive_add_one
    (abs_le_jacobiExp_add_one (by decide) (by decide)) (fun k m ↦ (k + m + 1) / 2)
    (fun k m ↦ (3 * k - m + 3) / 2) (fun u v ↦ (u + v - 2) / 2) (fun u v ↦ (3 * u - v) / 2)
    (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
    fun k m h ↦ ?_
  set t := (k + m) / 2
  rw [show (k + m + 1) / 2 = t + 1 by omega, show (3 * k - m + 3) / 2 = 2 * k - t + 1 by omega,
    show m = 2 * t + 1 - k by omega, ten_mul_natCast_pentExpFive,
    ten_mul_natCast_jacobiExp (by decide) (by decide), ten_mul_natCast_pentDiv5_two (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide)]; norm_num; ring
private lemma quadCount_pent3_zero_eq_pent4_zero (n : ℕ) :
    quadCount (pentDiv5 3) (jacobiExp 2) n 0 = quadCount (pentDiv5 4) (jacobiExp 2) n 0 := by
  refine quadCount_pent_bij n 0 0 (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide))
    (abs_le_pentDiv5_add_one (by decide) (by decide))
    (abs_le_jacobiExp_add_one (by decide) (by decide)) (fun k m ↦ (-k - m - 2) / 2)
    (fun k m ↦ (3 * k - m + 2) / 2) (fun u v ↦ (v - u - 2) / 2) (fun u v ↦ (-3 * u - v - 2) / 2)
    (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩) (fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩)
    fun k m h ↦ ?_
  set t := (k + m) / 2
  rw [show (-k - m - 2) / 2 = -t - 1 by omega, show (3 * k - m + 2) / 2 = 2 * k - t + 1 by omega,
    show m = 2 * t - k by omega, ten_mul_natCast_pentDiv5_two (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide), ten_mul_natCast_pentDiv5_two (by decide),
    ten_mul_natCast_jacobiExp (by decide) (by decide)]; norm_num; ring
private lemma coeff_jacobiProd_eq_sparseSum {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (B : ℕ)
    {d : ℕ} (hd : d ≤ B) :
    coeff d (qPochhammerMod ℤ c 5 * qPochhammerMod ℤ (5 - c) 5 *
        expand 5 (by decide) (pentagonalSeries ℤ)) = sparseSum (jacobiExp c) B d := by
  rw [coeff_jacobiProd_eq_sum ℤ hc1 hc4 hd, sparseSum]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm ↦ ?_
  rw [ite_eq_right]; intro hmd; have := abs_le.mp (abs_le_jacobiExp hc1 hc4 m)
  exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
private lemma coeff_mul_sparseSum {A B : ℤ⟦X⟧} {f g : ℤ → ℕ} {n : ℕ}
    (hA : ∀ p ≤ n, coeff p A = sparseSum f n p) (hB : ∀ q ≤ n, coeff q B = sparseSum g n q) :
    coeff n (A * B) = (quadCount f g n 0 : ℤ) - (quadCount f g n 1 : ℤ) := by
  rw [← sum_antidiagonal_sparseSum_mul_sparseSum, coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; rw [hA p.1 (by omega), hB p.2 (by omega)]
private lemma coeff_mul_sparseSum_pm {A B : ℤ⟦X⟧} {f₁ f₂ g : ℤ → ℕ} {n : ℕ} (s : ℤ)
    (hA : ∀ p ≤ n, coeff p A = sparseSum f₁ n p + s * sparseSum f₂ n p)
    (hB : ∀ q ≤ n, coeff q B = sparseSum g n q) :
    coeff n (A * B) = ((quadCount f₁ g n 0 : ℤ) - (quadCount f₁ g n 1 : ℤ)) +
      s * ((quadCount f₂ g n 0 : ℤ) - (quadCount f₂ g n 1 : ℤ)) := by
  rw [← sum_antidiagonal_sparseSum_mul_sparseSum, ← sum_antidiagonal_sparseSum_mul_sparseSum,
    Finset.mul_sum, ← Finset.sum_add_distrib, coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; rw [hA p.1 (by omega), hB p.2 (by omega)]; ring
private lemma dissect_five_zero_pentagonalSeries_mul_jacobiProd1 :
    dissect 5 0 (pentagonalSeries ℤ) * jacobiProd1 ℤ =
      expand 5 (by decide) (pentagonalSeries ℤ) * jacobiProd2 ℤ := by
  ext n
  have hdisj : ∀ {p}, p ≤ n → coeff p (dissect 5 0 (pentagonalSeries ℤ)) =
      (Int.negOnePow 0 : ℤ) * sparseSum (pentDiv5 0) n p +
        (Int.negOnePow 2 : ℤ) * sparseSum (pentDiv5 2) n p := fun {p} hp ↦
    coeff_dissect_pair_eq_sparseSum (r₁ := 0) (r₂ := 2) (rem := 0) (by decide)
      (fun k ↦ by have := pentagonal_mod_five_eq k; omega) (by decide) (by decide) (by decide)
      (fun k ↦ by simpa using five_mul_pentDiv5_zero (r := 0) (by decide) k)
      (fun k ↦ by simpa using five_mul_pentDiv5_zero (r := 2) (by decide) k) n hp
  have hL := coeff_mul_sparseSum_pm (A := dissect 5 0 (pentagonalSeries ℤ)) (B := jacobiProd1 ℤ)
    (f₁ := pentDiv5 0) (f₂ := pentDiv5 2) (g := jacobiExp 1) (n := n) 1
    (fun p hp ↦ by
      rw [hdisj hp, show (Int.negOnePow 0 : ℤ) = 1 by decide,
        show (Int.negOnePow 2 : ℤ) = 1 by decide, one_mul])
    (fun q hq ↦ by
      simpa only [jacobiProd1_def] using coeff_jacobiProd_eq_sparseSum le_rfl (by decide) n hq)
  have hR := coeff_mul_sparseSum (A := expand 5 (by decide) (pentagonalSeries ℤ))
    (B := jacobiProd2 ℤ) (f := pentExpFive) (g := jacobiExp 2) (n := n)
    (fun p hp ↦ coeff_expand_five_pentagonal_eq_sparseSum n hp)
    (fun q hq ↦ by
      simpa only [jacobiProd2_def] using coeff_jacobiProd_eq_sparseSum (by decide) (by decide) n hq)
  rw [hL, hR, quadCount_pent0_zero_eq, quadCount_pent2_one_eq, quadCount_pent0_one_eq_pent2_zero]
  ring
private lemma neg_dissect_five_two_pentagonalSeries_mul_jacobiProd2 :
    (-dissect 5 2 (pentagonalSeries ℤ)) * jacobiProd2 ℤ =
      expand 5 (by decide) (pentagonalSeries ℤ) * jacobiProd1 ℤ := by
  ext n
  have hdisj : ∀ {p}, p ≤ n → coeff p (dissect 5 2 (pentagonalSeries ℤ)) =
      (Int.negOnePow 3 : ℤ) * sparseSum (pentDiv5 3) n p +
        (Int.negOnePow 4 : ℤ) * sparseSum (pentDiv5 4) n p := fun {p} hp ↦
    coeff_dissect_pair_eq_sparseSum (r₁ := 3) (r₂ := 4) (rem := 2) (by decide)
      (fun k ↦ by have := pentagonal_mod_five_eq k; omega) (by decide) (by decide) (by decide)
      (fun k ↦ five_mul_pentDiv5_two (r := 3) (by decide) k)
      (fun k ↦ five_mul_pentDiv5_two (r := 4) (by decide) k) n hp
  have hL := coeff_mul_sparseSum_pm (A := -dissect 5 2 (pentagonalSeries ℤ)) (B := jacobiProd2 ℤ)
    (f₁ := pentDiv5 3) (f₂ := pentDiv5 4) (g := jacobiExp 2) (n := n) (-1)
    (fun p hp ↦ by
      rw [map_neg, hdisj hp, show (Int.negOnePow 3 : ℤ) = -1 by decide,
        show (Int.negOnePow 4 : ℤ) = 1 by decide]; ring)
    (fun q hq ↦ by
      simpa only [jacobiProd2_def] using coeff_jacobiProd_eq_sparseSum (by decide) (by decide) n hq)
  have hR := coeff_mul_sparseSum (A := expand 5 (by decide) (pentagonalSeries ℤ))
    (B := jacobiProd1 ℤ) (f := pentExpFive) (g := jacobiExp 1) (n := n)
    (fun p hp ↦ coeff_expand_five_pentagonal_eq_sparseSum n hp)
    (fun q hq ↦ by
      simpa only [jacobiProd1_def] using coeff_jacobiProd_eq_sparseSum le_rfl (by decide) n hq)
  rw [hL, hR, quadCount_pent3_one_eq, quadCount_pent4_one_eq, quadCount_pent3_zero_eq_pent4_zero]
  ring

/-- The `(5, 0)`-dissection of `pentagonalSeries R` equals
`expand 5 _ (pentagonalSeries R) * Ring.inverse (rogersRamanujan R)`. -/
theorem dissect_five_zero_pentagonalSeries (R : Type*) [CommRing R] :
    dissect 5 0 (pentagonalSeries R) =
      expand 5 (by decide) (pentagonalSeries R) * Ring.inverse (rogersRamanujan R) := by
  have hint : dissect 5 0 (pentagonalSeries ℤ) =
      expand 5 (by decide) (pentagonalSeries ℤ) * Ring.inverse (rogersRamanujan ℤ) := by
    rw [ringInverse_rogersRamanujan_eq_jacobiProd2_mul_ringInverse, ← mul_assoc,
      ← dissect_five_zero_pentagonalSeries_mul_jacobiProd1, mul_assoc,
      jacobiProd1_mul_ringInverse, mul_one]
  have h := congrArg (map (Int.castRingHom R)) hint
  rwa [← dissect_map, map_mul, map_expand, map_pentagonalSeries,
    (isUnit_rogersRamanujan ℤ).map_ringInverse (map (Int.castRingHom R)),
    map_rogersRamanujan] at h

/-- The `(5, 2)`-dissection of `pentagonalSeries R` equals
`-(expand 5 _ (pentagonalSeries R) * rogersRamanujan R)`. -/
theorem dissect_five_two_pentagonalSeries (R : Type*) [CommRing R] :
    dissect 5 2 (pentagonalSeries R) =
      -(expand 5 (by decide) (pentagonalSeries R) * rogersRamanujan R) := by
  have hint : dissect 5 2 (pentagonalSeries ℤ) =
      -(expand 5 (by decide) (pentagonalSeries ℤ) * rogersRamanujan ℤ) := by
    have h0 : -dissect 5 2 (pentagonalSeries ℤ) =
        expand 5 (by decide) (pentagonalSeries ℤ) * rogersRamanujan ℤ := by
      rw [rogersRamanujan_eq_jacobiProd1_mul_ringInverse, ← mul_assoc,
        ← neg_dissect_five_two_pentagonalSeries_mul_jacobiProd2, mul_assoc,
        jacobiProd2_mul_ringInverse, mul_one]
    exact neg_eq_iff_eq_neg.mp h0
  have h := congrArg (map (Int.castRingHom R)) hint
  rwa [← dissect_map, map_neg, map_mul, map_expand, map_pentagonalSeries,
    map_rogersRamanujan] at h

/-- Ramanujan's $5$-dissection of Euler's pentagonal product:
`pentagonalSeries R = expand 25 _ (pentagonalSeries R) *
(Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R)`. -/
theorem pentagonalSeries_eq_expand_twentyFive_mul (R : Type*) [CommRing R] :
    pentagonalSeries R = expand 25 (by decide) (pentagonalSeries R) *
      (Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R) := by
  have h := eq_sum_expand_dissect (by decide : 5 ≠ 0) (pentagonalSeries R)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, one_mul, dissect_five_zero_pentagonalSeries, dissect_five_one_pentagonalSeries,
    dissect_five_two_pentagonalSeries, dissect_five_three_pentagonalSeries,
    dissect_five_four_pentagonalSeries, map_neg, map_mul, map_zero, mul_zero, add_zero,
    ← expand_mul, expand_ringInverse_rogersRamanujan, ← rogersRamanujanFive_def] at h
  conv_lhs => rw [h]
  have h25 : expand (5 * 5) (Nat.mul_ne_zero (by decide) (by decide)) (pentagonalSeries R) =
      expand 25 (by decide) (pentagonalSeries R) := rfl
  rw [h25]; ring
end PentagonalFiveDissection

/-! ### Cyclotomic Fifth-Root Identity, Descent, and Hirschhorn's 5-Dissection -/

section CyclotomicAndHirschhorn

/-- Fifth-root factorization `∏ k ∈ range 5, (1 - w ^ k * y) = 1 - y ^ 5` when
`w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0`. -/
theorem prod_range_five_one_sub_pow_mul {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (y : R) :
    (∏ k ∈ Finset.range 5, (1 - w ^ k * y)) = 1 - y ^ 5 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
    pow_one]
  linear_combination (-y + (w + w ^ 3) * y ^ 2 - (w ^ 3 + w ^ 5) * y ^ 3 + w ^ 6 * y ^ 4 -
    (w ^ 6 - w ^ 5 + w - 1) * y ^ 5) * hw
private lemma prod_range_five_one_sub_sub_sq {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (u : R) :
    (∏ k ∈ Finset.range 5, (1 - w ^ k * u - (w ^ k * u) ^ 2)) = 1 - 11 * u ^ 5 - u ^ 10 := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  set α := w + w ^ 4; set β := w ^ 2 + w ^ 3
  have hβ : β = -1 - α := by change w ^ 2 + w ^ 3 = -1 - (w + w ^ 4); linear_combination hw
  have hα : α ^ 2 + α - 1 = 0 := by
    change (w + w ^ 4) ^ 2 + (w + w ^ 4) - 1 = 0; linear_combination (w ^ 3 + 2) * hw5 + hw
  have hp1 : (1 - w * u - (w * u) ^ 2) * (1 - w ^ 4 * u - (w ^ 4 * u) ^ 2) =
      1 - α * u + (1 - β) * u ^ 2 + α * u ^ 3 + u ^ 4 := by
    change (1 - w * u - (w * u) ^ 2) * (1 - w ^ 4 * u - (w ^ 4 * u) ^ 2) =
      1 - (w + w ^ 4) * u + (1 - (w ^ 2 + w ^ 3)) * u ^ 2 + (w + w ^ 4) * u ^ 3 + u ^ 4
    linear_combination ((1 - w ^ 3) * u ^ 2 + (w + w ^ 4) * u ^ 3 + (w ^ 5 + 1) * u ^ 4) * hw5
  have hp2 : (1 - w ^ 2 * u - (w ^ 2 * u) ^ 2) * (1 - w ^ 3 * u - (w ^ 3 * u) ^ 2) =
      1 - β * u + (1 - α) * u ^ 2 + β * u ^ 3 + u ^ 4 := by
    change (1 - w ^ 2 * u - (w ^ 2 * u) ^ 2) * (1 - w ^ 3 * u - (w ^ 3 * u) ^ 2) =
      1 - (w ^ 2 + w ^ 3) * u + (1 - (w + w ^ 4)) * u ^ 2 + (w ^ 2 + w ^ 3) * u ^ 3 + u ^ 4
    linear_combination ((1 - w) * u ^ 2 + (w ^ 2 + w ^ 3) * u ^ 3 + (w ^ 5 + 1) * u ^ 4) * hw5
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
    pow_one]
  calc (1 - u - u ^ 2) * (1 - w * u - (w * u) ^ 2) * (1 - w ^ 2 * u - (w ^ 2 * u) ^ 2) *
        (1 - w ^ 3 * u - (w ^ 3 * u) ^ 2) * (1 - w ^ 4 * u - (w ^ 4 * u) ^ 2)
      = (1 - u - u ^ 2) * ((1 - w * u - (w * u) ^ 2) * (1 - w ^ 4 * u - (w ^ 4 * u) ^ 2)) *
          ((1 - w ^ 2 * u - (w ^ 2 * u) ^ 2) * (1 - w ^ 3 * u - (w ^ 3 * u) ^ 2)) := by ring
    _ = (1 - u - u ^ 2) * (1 - α * u + (1 - β) * u ^ 2 + α * u ^ 3 + u ^ 4) *
          (1 - β * u + (1 - α) * u ^ 2 + β * u ^ 3 + u ^ 4) := by rw [hp1, hp2]
    _ = 1 - 11 * u ^ 5 - u ^ 10 := by
          rw [hβ]; linear_combination -(1 - u - u ^ 2) * (u - u ^ 2 - u ^ 3) ^ 2 * hα

/-- Homogenized fifth-root product identity
`∏ k ∈ range 5, (a - w ^ k * x - (w ^ k * x) ^ 2 * b) = a ^ 5 - 11 * x ^ 5 - x ^ 10 * b ^ 5`
for `w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0` and `a * b = 1`. -/
theorem prod_range_five_sub_sub_sq_mul {R : Type*} [CommRing R] {w a b : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (hab : a * b = 1) (x : R) :
    (∏ k ∈ Finset.range 5, (a - w ^ k * x - (w ^ k * x) ^ 2 * b)) =
      a ^ 5 - 11 * x ^ 5 - x ^ 10 * b ^ 5 := by
  have hfac : ∀ k : ℕ,
      a - w ^ k * x - (w ^ k * x) ^ 2 * b = a * (1 - w ^ k * (x * b) - (w ^ k * (x * b)) ^ 2) :=
    fun k ↦ by linear_combination (w ^ k * x + (w ^ k * x) ^ 2 * b) * hab
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_five_one_sub_sub_sq hw (x * b)]
  linear_combination (-11 * x ^ 5 * (a ^ 4 * b ^ 4 + a ^ 3 * b ^ 3 + a ^ 2 * b ^ 2 + a * b + 1) -
    x ^ 10 * b ^ 5 * (a ^ 4 * b ^ 4 + a ^ 3 * b ^ 3 + a ^ 2 * b ^ 2 + a * b + 1)) * hab

/-- Universal polynomial identity underlying Hirschhorn's $5$-dissection when `r * ri = 1`. -/
theorem mul_hirschhornPoly {R : Type*} [CommRing R] {r ri : R} (hr : r * ri = 1) (x : R) :
    (ri - x - x ^ 2 * r) *
      (ri ^ 4 + x * ri ^ 3 + 2 * x ^ 2 * ri ^ 2 + 3 * x ^ 3 * ri + 5 * x ^ 4 -
        3 * x ^ 5 * r + 2 * x ^ 6 * r ^ 2 - x ^ 7 * r ^ 3 + x ^ 8 * r ^ 4) =
      ri ^ 5 - 11 * x ^ 5 - x ^ 10 * r ^ 5 := by
  set u := x * r
  have hx : x = u * ri := by change x = x * r * ri; linear_combination -x * hr
  have h1 : ri - x - x ^ 2 * r = ri * (1 - u - u ^ 2) := by
    change _ = ri * (1 - x * r - (x * r) ^ 2); linear_combination (x + x ^ 2 * r) * hr
  have h5 : 3 * x ^ 5 * r = 3 * x ^ 4 * u := by change _ = 3 * x ^ 4 * (x * r); ring
  have h6 : 2 * x ^ 6 * r ^ 2 = 2 * x ^ 4 * u ^ 2 := by change _ = 2 * x ^ 4 * (x * r) ^ 2; ring
  have h7 : x ^ 7 * r ^ 3 = x ^ 4 * u ^ 3 := by change _ = x ^ 4 * (x * r) ^ 3; ring
  have h8 : x ^ 8 * r ^ 4 = x ^ 4 * u ^ 4 := by change _ = x ^ 4 * (x * r) ^ 4; ring
  have h2 : ri ^ 4 + x * ri ^ 3 + 2 * x ^ 2 * ri ^ 2 + 3 * x ^ 3 * ri + 5 * x ^ 4 -
      3 * x ^ 5 * r + 2 * x ^ 6 * r ^ 2 - x ^ 7 * r ^ 3 + x ^ 8 * r ^ 4 =
      ri ^ 4 * (1 + u + 2 * u ^ 2 + 3 * u ^ 3 + 5 * u ^ 4 - 3 * u ^ 5 + 2 * u ^ 6 - u ^ 7 +
        u ^ 8) := by rw [h5, h6, h7, h8, hx]; ring
  rw [h1, h2, show x ^ 10 * r ^ 5 = x ^ 5 * u ^ 5 from by change _ = x ^ 5 * (x * r) ^ 5; ring, hx]
  ring

/-- Rescaling a $5$-expanded power series by any fifth root of unity leaves it invariant. -/
theorem rescale_expand_five {R : Type*} [CommRing R] {w : R} (hw : w ^ 5 = 1) (φ : R⟦X⟧) :
    rescale w (φ.expand 5 (by decide)) = φ.expand 5 (by decide) := by
  ext n; rw [coeff_rescale]; by_cases h5 : 5 ∣ n
  · rcases h5 with ⟨d, rfl⟩; rw [pow_mul, hw, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd 5 (by decide) _ h5, mul_zero]
private lemma root_pow_cyclotomic {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) {n : ℕ} (hn : ¬ 5 ∣ n) :
    (w ^ n) ^ 4 + (w ^ n) ^ 3 + (w ^ n) ^ 2 + w ^ n + 1 = 0 := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  have hmod : w ^ n = w ^ (n % 5) := by
    calc w ^ n = w ^ (5 * (n / 5) + n % 5) := by rw [Nat.div_add_mod]
      _ = w ^ (n % 5) := by rw [pow_add, pow_mul, hw5, one_pow, one_mul]
  rw [hmod]; rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
    h | h | h | h <;> rw [h]
  · simpa using hw
  · linear_combination (w ^ 3 + w) * hw5 + hw
  · linear_combination (w ^ 7 + w ^ 4 + w ^ 2 + w) * hw5 + hw
  · linear_combination (w ^ 11 + w ^ 7 + w ^ 6 + w ^ 3 + w ^ 2 + w) * hw5 + hw
private lemma prod_range_five_one_sub_C_pow_X_pow {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (n : ℕ) :
    (∏ k ∈ Finset.range 5, (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ n)) =
      if 5 ∣ n then (1 - (X : R⟦X⟧) ^ n) ^ 5 else 1 - (X : R⟦X⟧) ^ (5 * n) := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  have hrew : ∀ k : ℕ, 1 - (C (w ^ k) * (X : R⟦X⟧)) ^ n =
      1 - C (w ^ n) ^ k * (X : R⟦X⟧) ^ n := fun k ↦ by
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k n, pow_mul, map_pow]
  simp_rw [hrew]; split_ifs with h5
  · rcases h5 with ⟨m, rfl⟩; rw [pow_mul, hw5, one_pow]; simp [Finset.prod_const]
  · have hcyc : C (w ^ n) ^ 4 + C (w ^ n) ^ 3 + C (w ^ n) ^ 2 + C (w ^ n) + (1 : R⟦X⟧) = 0 := by
      simpa using congrArg (C : R →+* R⟦X⟧) (root_pow_cyclotomic hw h5)
    rw [prod_range_five_one_sub_pow_mul hcyc ((X : R⟦X⟧) ^ n), ← pow_mul, mul_comm]
private lemma prod_range_prod_range_aux {M : Type*} [CommMonoid M] (g : ℕ → M) (m N : ℕ) :
    (∏ r ∈ Finset.range m, ∏ n ∈ Finset.range N, g (m * n + r)) =
      ∏ k ∈ Finset.range (m * N), g k := by
  rw [Finset.prod_comm]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.prod_range_add]
private lemma prod_five_block {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (m : ℕ) :
    (∏ r ∈ Finset.range 5,
      ∏ k ∈ Finset.range 5, (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ (5 * m + r + 1))) *
        (1 - (X : R⟦X⟧) ^ (25 * (m + 1))) =
      (∏ r ∈ Finset.range 5, (1 - (X : R⟦X⟧) ^ (5 * (5 * m + r + 1)))) *
        (1 - (X : R⟦X⟧) ^ (5 * (m + 1))) ^ 5 := by
  simp_rw [prod_range_five_one_sub_C_pow_X_pow hw]
  have h0 : ¬ 5 ∣ (5 * m + 0 + 1) := by omega
  have h1 : ¬ 5 ∣ (5 * m + 1 + 1) := by omega
  have h2 : ¬ 5 ∣ (5 * m + 2 + 1) := by omega
  have h3 : ¬ 5 ∣ (5 * m + 3 + 1) := by omega
  have h4 : 5 ∣ (5 * m + 4 + 1) := ⟨m + 1, by ring⟩
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, h0, h1, h2, h3,
    h4, ↓reduceIte]
  rw [show 5 * m + 4 + 1 = 5 * (m + 1) by ring, show 25 * (m + 1) = 5 * (5 * (m + 1)) by ring]
  ring
private lemma prod_range_five_mul_factors {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (N : ℕ) :
    (∏ k ∈ Finset.range 5,
      ∏ n ∈ Finset.range (5 * N), (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ (n + 1))) *
        (∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (25 * (m + 1)))) =
      (∏ n ∈ Finset.range (5 * N), (1 - (X : R⟦X⟧) ^ (5 * (n + 1)))) *
        (∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (m + 1)))) ^ 5 := by
  have hswap :
      (∏ k ∈ Finset.range 5,
        ∏ n ∈ Finset.range (5 * N), (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ (n + 1))) =
      ∏ m ∈ Finset.range N, ∏ r ∈ Finset.range 5, ∏ k ∈ Finset.range 5,
        (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ (5 * m + r + 1)) := by
    rw [Finset.prod_comm, ← prod_range_prod_range_aux
      (fun n ↦ ∏ k ∈ Finset.range 5, (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ (n + 1))) 5 N,
      Finset.prod_comm]
  rw [hswap, ← Finset.prod_mul_distrib]
  simp_rw [prod_five_block hw, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [Finset.prod_comm (s := Finset.range N) (t := Finset.range 5),
    prod_range_prod_range_aux (fun n ↦ (1 - (X : R⟦X⟧) ^ (5 * (n + 1)))) 5 N]
private lemma coeff_prod_congr_of_le {R ι : Type*} [CommRing R] (s : Finset ι)
    (F G : ι → R⟦X⟧) (d : ℕ) (h : ∀ r ∈ s, ∀ k ≤ d, coeff k (F r) = coeff k (G r)) :
    coeff d (∏ r ∈ s, F r) = coeff d (∏ r ∈ s, G r) := by
  classical
  rw [coeff_prod, coeff_prod]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun r hr ↦ h r hr _ ?_
  rw [← (Finset.mem_finsuppAntidiag.mp hl).1]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
private lemma coeff_rescale_pentagonalSeries_eq_prod {R : Type*} [CommRing R] (a : R) (j M : ℕ)
    (hj : j + 1 ≤ M) :
    coeff j (rescale a (pentagonalSeries R)) =
      coeff j (∏ n ∈ Finset.range M, (1 - (C a * (X : R⟦X⟧)) ^ (n + 1))) := by
  have htr := coeff_qPochhammerMod_eq_prod R 1 le_rfl j M hj
  simp only [one_mul, qPochhammerMod_one_one] at htr
  have hres : rescale a (∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      ∏ n ∈ Finset.range M, (1 - (C a * (X : R⟦X⟧)) ^ (n + 1)) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [map_sub, map_one, map_pow, rescale_X, C_eq_algebraMap]
  rw [← hres, coeff_rescale, coeff_rescale, htr]
private lemma coeff_expand_pentagonalSeries_eq_prod {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (hm0 : m ≠ 0) (j M : ℕ) (hj : j + 1 ≤ M) :
    coeff j (expand m hm0 (pentagonalSeries R)) =
      coeff j (∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (m * (n + 1)))) := by
  have h0 : expand m hm0 (pentagonalSeries R) =
      expand m (Nat.ne_zero_of_lt hm) (pentagonalSeries R) := rfl
  rw [h0, ← qPochhammerMod_self_eq_expand R hm, coeff_qPochhammerMod_eq_prod R m hm j M hj]
  exact congrArg (coeff j) (Finset.prod_congr rfl fun n _ ↦ by ring_nf)

/-- Fifth-root Euler product identity
`(∏ k ∈ range 5, rescale (w ^ k) (pentagonalSeries R)) * expand 25 _ (pentagonalSeries R) =
expand 5 _ (pentagonalSeries R) ^ 6` for any root `w` of `w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0`. -/
theorem prod_rescale_pentagonalSeries_mul_expand_twentyFive {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (∏ k ∈ Finset.range 5, rescale (w ^ k) (pentagonalSeries R)) *
        expand 25 (by decide) (pentagonalSeries R) =
      expand 5 (by decide) (pentagonalSeries R) ^ 6 := by
  ext d; set N := d + 1
  have hL : coeff d ((∏ k ∈ Finset.range 5, rescale (w ^ k) (pentagonalSeries R)) *
        expand 25 (by decide) (pentagonalSeries R)) =
      coeff d ((∏ k ∈ Finset.range 5,
        ∏ n ∈ Finset.range (5 * N), (1 - (C (w ^ k) * (X : R⟦X⟧)) ^ (n + 1))) *
          ∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (25 * (m + 1)))) := by
    rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_prod_congr_of_le (Finset.range 5) _ _ p.1
      (fun k _ j hjp ↦ coeff_rescale_pentagonalSeries_eq_prod (w ^ k) j (5 * N) (by omega)),
      coeff_expand_pentagonalSeries_eq_prod (by decide : 1 ≤ 25) (by decide) p.2 N (by omega)]
  have hpow5 : ∀ φ : R⟦X⟧, φ ^ 5 = ∏ _ ∈ Finset.range 5, φ := fun φ ↦ by
    rw [Finset.prod_const, Finset.card_range]
  have hR : coeff d (expand 5 (by decide) (pentagonalSeries R) ^ 6) =
      coeff d ((∏ n ∈ Finset.range (5 * N), (1 - (X : R⟦X⟧) ^ (5 * (n + 1)))) *
        (∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (m + 1)))) ^ 5) := by
    rw [show expand 5 (by decide) (pentagonalSeries R) ^ 6 =
        expand 5 (by decide) (pentagonalSeries R) *
          expand 5 (by decide) (pentagonalSeries R) ^ 5 by ring,
      hpow5 (expand 5 (by decide) (pentagonalSeries R)),
      hpow5 (∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (m + 1)))), coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_expand_pentagonalSeries_eq_prod (by decide : 1 ≤ 5) (by decide) p.1 (5 * N)
      (by omega)]
    congr 1
    exact coeff_prod_congr_of_le (Finset.range 5)
      (fun _ ↦ expand 5 (by decide) (pentagonalSeries R))
      (fun _ ↦ ∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (m + 1)))) p.2
      fun _ _ j hjp ↦ coeff_expand_pentagonalSeries_eq_prod (by decide : 1 ≤ 5) (by decide) j N
        (by omega)
  rw [hL, hR, prod_range_five_mul_factors hw]

private noncomputable def zeta5 : CyclotomicField 5 ℚ :=
  @IsCyclotomicExtension.zeta 5 _ ℚ (CyclotomicField 5 ℚ) _ _
    (CyclotomicField.algebra 5 ℚ) (CyclotomicField.isCyclotomicExtension 5 ℚ)
private lemma zeta5_spec : IsPrimitiveRoot zeta5 5 :=
  @IsCyclotomicExtension.zeta_spec 5 _ ℚ (CyclotomicField 5 ℚ) _ _
    (CyclotomicField.algebra 5 ℚ) (CyclotomicField.isCyclotomicExtension 5 ℚ)
private lemma zeta5_cyclotomic : zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1 = 0 := by
  have h := zeta5_spec.geom_sum_eq_zero (by decide : 1 < 5)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] at h; linear_combination h
private lemma map_intCast_cyclotomic5_injective :
    Function.Injective (map (Int.castRingHom (CyclotomicField 5 ℚ))) := fun _ _ h ↦ by
  ext n; apply Int.cast_injective (α := CyclotomicField 5 ℚ)
  simpa [coeff_map] using congrArg (coeff n) h

/-- Existence of a commutative ring `K`, an injective ring homomorphism `ℤ →+* K`, and a root
`w ∈ K` of `w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0`, witnessed by `CyclotomicField 5 ℚ`. -/
theorem exists_ringHom_int_primitive_fifth_root :
    ∃ (K : Type) (_ : CommRing K) (f : ℤ →+* K) (w : K),
      Function.Injective f ∧ w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 :=
  ⟨CyclotomicField 5 ℚ, inferInstance, Int.castRingHom (CyclotomicField 5 ℚ), zeta5,
    Int.cast_injective, zeta5_cyclotomic⟩
private lemma expand_five_pentagonalSeries_pow_six_of_root {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    expand 5 (by decide) (pentagonalSeries R) ^ 6 =
      expand 25 (by decide) (pentagonalSeries R) ^ 6 *
        (Ring.inverse (rogersRamanujanFive R) ^ 5 - 11 * X ^ 5 -
          X ^ 10 * rogersRamanujanFive R ^ 5) := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  have hwk : ∀ k : ℕ, (w ^ k) ^ 5 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hw5, one_pow]
  have h25 : ∀ k : ℕ, rescale (w ^ k) (expand 25 (by decide) (pentagonalSeries R)) =
      expand 25 (by decide) (pentagonalSeries R) := fun k ↦ by
    rw [show expand 25 (by decide) (pentagonalSeries R) =
        (expand 5 (by decide) (pentagonalSeries R)).expand 5 (by decide) by rw [← expand_mul]]
    exact rescale_expand_five (hwk k) _
  have hres5 : ∀ k : ℕ, rescale (w ^ k) (rogersRamanujanFive R) = rogersRamanujanFive R :=
    fun k ↦ by rw [rogersRamanujanFive_def]; exact rescale_expand_five (hwk k) _
  have hterm : ∀ k : ℕ, rescale (w ^ k) (pentagonalSeries R) =
      expand 25 (by decide) (pentagonalSeries R) *
        (Ring.inverse (rogersRamanujanFive R) - C w ^ k * X -
          (C w ^ k * X) ^ 2 * rogersRamanujanFive R) := fun k ↦ by
    nth_rw 1 [pentagonalSeries_eq_expand_twentyFive_mul R]
    rw [map_mul, h25 k, map_sub, map_sub, map_mul, map_pow, rescale_X,
      (isUnit_rogersRamanujanFive R).map_ringInverse (rescale (w ^ k)), hres5 k, map_pow]
  rw [← prod_rescale_pentagonalSeries_mul_expand_twentyFive hw]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hcyc : (C w : R⟦X⟧) ^ 4 + C w ^ 3 + C w ^ 2 + C w + 1 = 0 := by
    simpa using congrArg (C : R →+* R⟦X⟧) hw
  rw [prod_range_five_sub_sub_sq_mul hcyc (ringInverse_mul_rogersRamanujanFive R) X]; ring

/-- Sixth-power $5$-dissection identity over any commutative ring `R`. -/
theorem expand_five_pentagonalSeries_pow_six (R : Type*) [CommRing R] :
    expand 5 (by decide) (pentagonalSeries R) ^ 6 =
      expand 25 (by decide) (pentagonalSeries R) ^ 6 *
        (Ring.inverse (rogersRamanujanFive R) ^ 5 - 11 * X ^ 5 -
          X ^ 10 * rogersRamanujanFive R ^ 5) := by
  have hint : expand 5 (by decide) (pentagonalSeries ℤ) ^ 6 =
      expand 25 (by decide) (pentagonalSeries ℤ) ^ 6 *
        (Ring.inverse (rogersRamanujanFive ℤ) ^ 5 - 11 * X ^ 5 -
          X ^ 10 * rogersRamanujanFive ℤ ^ 5) := by
    apply map_intCast_cyclotomic5_injective
    have hroot := expand_five_pentagonalSeries_pow_six_of_root zeta5_cyclotomic
    simp only [map_pow, map_mul, map_sub, map_ofNat, map_X, map_expand, map_pentagonalSeries,
      (isUnit_rogersRamanujanFive ℤ).map_ringInverse (map (Int.castRingHom (CyclotomicField 5 ℚ))),
      map_rogersRamanujanFive]
    exact hroot
  have h := congrArg (map (Int.castRingHom R)) hint
  simpa only [map_pow, map_mul, map_sub, map_ofNat, map_X, map_expand, map_pentagonalSeries,
    (isUnit_rogersRamanujanFive ℤ).map_ringInverse (map (Int.castRingHom R)),
    map_rogersRamanujanFive] using h

/-- Degree-$8$ Hirschhorn $5$-dissection factor in `X`, `rogersRamanujanFive R`, and
`Ring.inverse (rogersRamanujanFive R)`. -/
noncomputable def hirschhornDissectionFactor (R : Type*) [CommRing R] : R⟦X⟧ :=
  Ring.inverse (rogersRamanujanFive R) ^ 4 + X * Ring.inverse (rogersRamanujanFive R) ^ 3 +
    2 * X ^ 2 * Ring.inverse (rogersRamanujanFive R) ^ 2 +
    3 * X ^ 3 * Ring.inverse (rogersRamanujanFive R) + 5 * X ^ 4 -
    3 * X ^ 5 * rogersRamanujanFive R + 2 * X ^ 6 * rogersRamanujanFive R ^ 2 -
    X ^ 7 * rogersRamanujanFive R ^ 3 + X ^ 8 * rogersRamanujanFive R ^ 4
lemma hirschhornDissectionFactor_def (R : Type*) [CommRing R] :
    hirschhornDissectionFactor R =
      Ring.inverse (rogersRamanujanFive R) ^ 4 + X * Ring.inverse (rogersRamanujanFive R) ^ 3 +
        2 * X ^ 2 * Ring.inverse (rogersRamanujanFive R) ^ 2 +
        3 * X ^ 3 * Ring.inverse (rogersRamanujanFive R) + 5 * X ^ 4 -
        3 * X ^ 5 * rogersRamanujanFive R + 2 * X ^ 6 * rogersRamanujanFive R ^ 2 -
        X ^ 7 * rogersRamanujanFive R ^ 3 + X ^ 8 * rogersRamanujanFive R ^ 4 := rfl
@[simp, grind =] lemma constantCoeff_hirschhornDissectionFactor (R : Type*) [CommRing R] :
    constantCoeff (hirschhornDissectionFactor R) = 1 := by simp [hirschhornDissectionFactor_def]
@[simp, grind =] theorem map_hirschhornDissectionFactor {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : map f (hirschhornDissectionFactor R) = hirschhornDissectionFactor S := by
  simp only [hirschhornDissectionFactor_def, map_add, map_sub, map_mul, map_pow, map_ofNat, map_X,
    (isUnit_rogersRamanujanFive R).map_ringInverse (map f), map_rogersRamanujanFive]

/-- Product form of Hirschhorn's $5$-dissection:
`pentagonalSeries R * expand 25 _ (pentagonalSeries R) ^ 5 * hirschhornDissectionFactor R =
expand 5 _ (pentagonalSeries R) ^ 6`. -/
theorem pentagonalSeries_mul_expand_twentyFive_pow_five_mul_hirschhorn (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 25 (by decide) (pentagonalSeries R) ^ 5 *
        hirschhornDissectionFactor R =
      expand 5 (by decide) (pentagonalSeries R) ^ 6 := by
  calc pentagonalSeries R * expand 25 (by decide) (pentagonalSeries R) ^ 5 *
        hirschhornDissectionFactor R
      = expand 25 (by decide) (pentagonalSeries R) ^ 6 *
          ((Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R) *
            hirschhornDissectionFactor R) := by
        nth_rw 1 [pentagonalSeries_eq_expand_twentyFive_mul R]; ring
    _ = expand 5 (by decide) (pentagonalSeries R) ^ 6 := by
        rw [hirschhornDissectionFactor_def,
          mul_hirschhornPoly (rogersRamanujanFive_mul_ringInverse R) X,
          ← expand_five_pentagonalSeries_pow_six R]

/-- **Hirschhorn's $5$-dissection** of the partition generating series over any commutative ring
`R`. -/
theorem partitionSeries_eq_hirschhorn (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R =
      expand 25 (by decide) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 5 (by decide) (pentagonalSeries R)) ^ 6 *
        hirschhornDissectionFactor R := by
  have h5 : Ring.inverse (expand 5 (by decide) (pentagonalSeries R)) ^ 6 *
      expand 5 (by decide) (pentagonalSeries R) ^ 6 = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (by decide)),
      one_pow]
  have hmul := congrArg (Ring.inverse (pentagonalSeries R) *
    Ring.inverse (expand 5 (by decide) (pentagonalSeries R)) ^ 6 * ·)
    (pentagonalSeries_mul_expand_twentyFive_pow_five_mul_hirschhorn R)
  rw [← ringInverse_pentagonalSeries_eq_partitionSeries R]
  linear_combination -hmul +
    Ring.inverse (expand 5 (by decide) (pentagonalSeries R)) ^ 6 *
      expand 25 (by decide) (pentagonalSeries R) ^ 5 * hirschhornDissectionFactor R *
      ringInverse_mul_pentagonalSeries R - Ring.inverse (pentagonalSeries R) * h5
private lemma dissect_five_four_hirschhornDissectionFactor (R : Type*) [CommRing R] :
    dissect 5 4 (hirschhornDissectionFactor R) = 5 := by
  have hlt : ∀ {k : ℕ}, k < 4 → ∀ g : R⟦X⟧,
      dissect 5 4 ((X : R⟦X⟧) ^ k * g.expand 5 (by decide)) = 0 := fun {k} hk g ↦ by
    rw [dissect_mul_expand (by decide) (by decide)]
    have hx : dissect 5 4 (X ^ k : R⟦X⟧) = 0 := by
      ext n; rw [coeff_dissect, map_zero, coeff_X_pow]; split_ifs <;> first | rfl | omega
    rw [hx, zero_mul]
  have h4 : dissect 5 4 (X ^ 4 : R⟦X⟧) = 1 := by
    ext n; rw [coeff_dissect, coeff_X_pow, coeff_one]; split_ifs <;> first | rfl | omega
  set r := rogersRamanujan R; set ri := Ring.inverse r
  have hrew : hirschhornDissectionFactor R =
      (X ^ 0 * (ri ^ 4 - 3 * X * r).expand 5 (by decide)) +
      (X ^ 1 * (ri ^ 3 + 2 * X * r ^ 2).expand 5 (by decide)) +
      (X ^ 2 * (2 * ri ^ 2 - X * r ^ 3).expand 5 (by decide)) +
      (X ^ 3 * (3 * ri + X * r ^ 4).expand 5 (by decide)) + ((5 : R⟦X⟧) * X ^ 4) := by
    rw [hirschhornDissectionFactor_def, ← expand_ringInverse_rogersRamanujan R,
      rogersRamanujanFive_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X]; ring
  rw [hrew]; simp only [dissect_add, hlt (by decide : 0 < 4), hlt (by decide : 1 < 4),
    hlt (by decide : 2 < 4), hlt (by decide : 3 < 4), zero_add]
  rw [show (5 : R⟦X⟧) = C (5 : R) by rfl, dissect_C_mul, h4, mul_one]

/-- The `(5, 4)`-dissection of the partition generating series over any commutative ring `R`:
`dissect 5 4 (Nat.Partition.partitionSeries R) =
5 * expand 5 _ (pentagonalSeries R) ^ 5 * Nat.Partition.partitionSeries R ^ 6`. -/
theorem dissect_five_four_partitionSeries (R : Type*) [CommRing R] :
    dissect 5 4 (Nat.Partition.partitionSeries R) =
      5 * expand 5 (by decide) (pentagonalSeries R) ^ 5 * Nat.Partition.partitionSeries R ^ 6 := by
  have hexp : expand 25 (by decide) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 5 (by decide) (pentagonalSeries R)) ^ 6 =
      (expand 5 (by decide) (pentagonalSeries R) ^ 5 *
        Nat.Partition.partitionSeries R ^ 6).expand 5 (by decide) := by
    rw [map_mul, map_pow, map_pow, ← expand_mul,
      ← ringInverse_pentagonalSeries_eq_partitionSeries R,
      (isUnit_pentagonalSeries R).map_ringInverse (expand 5 (by decide))]
  conv_lhs => rw [partitionSeries_eq_hirschhorn R, hexp, dissect_expand_mul (by decide) (by decide),
    dissect_five_four_hirschhornDissectionFactor R]
  ring

/-- Low-coefficient sanity witness: `coeff 4 (Nat.Partition.partitionSeries ℤ) = 5`. -/
theorem coeff_four_partitionSeries : coeff 4 (Nat.Partition.partitionSeries ℤ) = 5 := by
  have h := congrArg (coeff 0) (dissect_five_four_partitionSeries ℤ)
  rw [coeff_dissect, mul_zero, zero_add] at h
  rw [h]; simp [coeff_zero_eq_constantCoeff_apply, map_ofNat]
private lemma coeff_qPochhammerMod_one (a m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    coeff 1 (qPochhammerMod ℤ a m) = if a = 1 then -1 else 0 := by
  have hma : m + a ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  rw [coeff_qPochhammerMod_eq_prod ℤ a hm 1 2 le_rfl, Finset.prod_range_succ, Finset.prod_range_one,
    mul_zero, zero_add, mul_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h00 : coeff 0 (1 - (X : ℤ⟦X⟧) ^ a) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_pow, constantCoeff_X,
      zero_pow ha0, sub_zero]
  have h01 : coeff 0 (1 - (X : ℤ⟦X⟧) ^ (m + a)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_pow, constantCoeff_X,
      zero_pow hma, sub_zero]
  have h11 : coeff 1 (1 - (X : ℤ⟦X⟧) ^ (m + a)) = 0 := by
    simp [coeff_X_pow, show 1 ≠ m + a by omega]
  have h10 : coeff 1 (1 - (X : ℤ⟦X⟧) ^ a) = if a = 1 then -1 else 0 := by
    simp [coeff_X_pow]; by_cases ha1 : a = 1 <;> simp [ha1, Ne.symm]
  rw [Nat.sub_zero, Nat.sub_self, h00, h01, h11, h10]; ring

/-- Low-coefficient sanity witness: `coeff 1 (rogersRamanujan ℤ) = -1`. -/
theorem coeff_one_rogersRamanujan : coeff 1 (rogersRamanujan ℤ) = -1 := by
  have hcc : constantCoeff (qPochhammerMod ℤ 2 5 * qPochhammerMod ℤ 3 5) = 1 := by simp
  have hmul : coeff 1 (qPochhammerMod ℤ 2 5 * qPochhammerMod ℤ 3 5) = 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [coeff_qPochhammerMod_one]
  have hinv_mul := congrArg (coeff 1)
    (Ring.mul_inverse_cancel _ (isUnit_qPochhammerMod_two_mul_three ℤ))
  rw [coeff_one, ite_eq_right one_ne_zero, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at hinv_mul
  simp only [coeff_zero_eq_constantCoeff_apply, hcc, hmul, one_mul, Nat.sub_self,
    Nat.sub_zero] at hinv_mul
  have hinv1 : coeff 1 (Ring.inverse (qPochhammerMod ℤ 2 5 * qPochhammerMod ℤ 3 5)) = 0 := by
    linear_combination hinv_mul
  rw [rogersRamanujan_def, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_zero_eq_constantCoeff_apply, hinv1, mul_zero, Nat.sub_self, Nat.sub_zero,
    cc_ringInverse_of_one hcc, mul_one]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [coeff_qPochhammerMod_one]

/-- Non-triviality witness: `rogersRamanujan ℤ ≠ 1`. -/
theorem rogersRamanujan_ne_one : rogersRamanujan ℤ ≠ 1 := fun h ↦ by
  have hc := congrArg (coeff 1) h
  rw [coeff_one_rogersRamanujan, coeff_one, ite_eq_right one_ne_zero] at hc
  omega
end CyclotomicAndHirschhorn
end PowerSeries

namespace Nat.Partition
/-- **Ramanujan's congruence modulo `5`** via Hirschhorn's $5$-dissection: for every `n : ℕ`,
`5 ∣ Fintype.card (5 * n + 4).Partition`. -/
theorem five_dvd_card_partition_five_mul_add_four_of_hirschhorn (n : ℕ) :
    5 ∣ Fintype.card (5 * n + 4).Partition := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.dissect_five_four_partitionSeries ℤ)
  rw [PowerSeries.coeff_dissect, coeff_partitionSeries] at h
  have hdvd : (5 : ℤ) ∣ (Fintype.card (5 * n + 4).Partition : ℤ) := by
    rw [h, mul_assoc, show (5 : PowerSeries ℤ) = PowerSeries.C (5 : ℤ) by rfl,
      PowerSeries.coeff_C_mul]; exact dvd_mul_right 5 _
  exact Int.natCast_dvd_natCast.mp hdvd
end Nat.Partition

namespace PowerSeries
/-- Low-coefficient sanity witness: `Fintype.card (4 : ℕ).Partition = 5`. -/
theorem card_partition_four_of_hirschhorn : Fintype.card (4 : ℕ).Partition = 5 := by
  have h := coeff_four_partitionSeries; rw [Nat.Partition.coeff_partitionSeries] at h
  exact Int.ofNat.inj h
end PowerSeries
