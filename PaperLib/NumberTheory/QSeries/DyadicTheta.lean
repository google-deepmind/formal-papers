module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Reciprocal Identities and Dyadic Tower Factorizations of $\varphi(-X)$

Formal $q$-series identities developing the positive-square decomposition of Ramanujan's theta
series $\varphi(X)$, Gauss's pentagonal quotient identity for $\varphi(-X)$, the duplication law
$\varphi(-X)\varphi(X) = \varphi(-X^2)^2$, finite dyadic telescoping products, and the infinite
dyadic tower factorization
\[
  \varphi(-X)^{-1} = \prod_{i = 0}^{\infty} \varphi\bigl(X^{2^i}\bigr)^{2^i}
\]
over arbitrary commutative rings and fields.

## Main declarations

* `PowerSeries.positiveSquareSeries`, `PowerSeries.hasSum_positiveSquareSeries`,
  `PowerSeries.positiveSquareSeries_eq_tsum`,
  `PowerSeries.ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries`: the positive-square series
  $\sum_{k \ge 0} X^{(k + 1)^2}$ and the decomposition
  $\varphi(X) = 1 + 2 \sum_{m \ge 1} X^{m^2}$.
* `PowerSeries.isUnit_rescale_ramanujanPhi`, `PowerSeries.isUnit_rescale_neg_one_ramanujanPhi`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_eq_mul_ringInverse`,
  `PowerSeries.ringInverse_rescale_neg_one_ramanujanPhi_eq`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_eq_mul_inv`,
  `PowerSeries.inv_rescale_neg_one_ramanujanPhi_eq`: Gauss's pentagonal quotient identity
  $\varphi(-X) = (X; X)_\infty^2 / (X^2; X^2)_\infty$ and its reciprocal over commutative rings and
  fields.
* `PowerSeries.expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_mul_ramanujanPhi`,
  `PowerSeries.dyadicRamanujanPhiFactor`, `PowerSeries.dyadicRamanujanPhiFactor_add`,
  `PowerSeries.dyadicRamanujanPhiFactor_succ`, `PowerSeries.isUnit_dyadicRamanujanPhiFactor`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_mul_prod_dyadicRamanujanPhiFactor`: the duplication law
  $\varphi(-X)\varphi(X) = \varphi(-X^2)^2$, the dyadic factors $\varphi(X^{2^i})^{2^i}$, and
  finite telescoping $\varphi(-X) \prod_{i < k} \varphi(X^{2^i})^{2^i} = \varphi(-X^{2^k})^{2^k}$.
* `PowerSeries.X_pow_dvd_dyadicRamanujanPhiFactor_sub_one`,
  `PowerSeries.X_pow_dvd_expand_rescale_neg_one_ramanujanPhi_pow_sub_one`,
  `PowerSeries.hasProd_dyadicRamanujanPhiFactor`,
  `PowerSeries.hasProd_dyadicRamanujanPhiFactor_add`,
  `PowerSeries.multipliable_dyadicRamanujanPhiFactor`,
  `PowerSeries.multipliable_dyadicRamanujanPhiFactor_add`,
  `PowerSeries.tprod_dyadicRamanujanPhiFactor_eq_ringInverse`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_mul_tprod_dyadicRamanujanPhiFactor`,
  `PowerSeries.tprod_dyadicRamanujanPhiFactor_add_eq_expand_pow`,
  `PowerSeries.tprod_dyadicRamanujanPhiFactor_eq_prod_range_mul`,
  `PowerSeries.pentagonalSeries_sq_mul_tprod_dyadicRamanujanPhiFactor`,
  `PowerSeries.tprod_dyadicRamanujanPhiFactor_eq_expand_two_mul_ringInverse`,
  `PowerSeries.inv_rescale_neg_one_ramanujanPhi_eq_tprod`,
  `PowerSeries.tprod_dyadicRamanujanPhiFactor_eq_expand_two_mul_inv`: convergence, infinite
  product evaluation, tail splitting, and pentagonal quotient bridges in
  `PowerSeries.WithPiTopology`.

## References

* James A. Sellers, *An Elementary Proof of a Conjecture of Saikia on Congruences for
  $t$--Colored Overpartitions*, arXiv:2307.01272 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

/-! ### Positive-Square Series and Parity Decomposition of $\varphi(X)$ -/

section PositiveSquareDefs
variable (R : Type*) [Semiring R]

private lemma isSquare_nat_iff_sqrt_sq (n : ℕ) : IsSquare n ↔ Nat.sqrt n ^ 2 = n :=
  ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Nat.sqrt_eq, sq], fun h ↦ ⟨Nat.sqrt n, by rw [← sq]; exact h.symm⟩⟩

/-- Generating series $\sum_{m = 1}^{\infty} X^{m^2} \in R[\![X]\!]$ of positive squares. -/
noncomputable def positiveSquareSeries : R⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else if Nat.sqrt n ^ 2 = n then 1 else 0

lemma positiveSquareSeries_def :
    positiveSquareSeries R =
      mk fun n ↦ if n = 0 then 0 else if Nat.sqrt n ^ 2 = n then 1 else 0 := rfl

lemma coeff_positiveSquareSeries (n : ℕ) :
    coeff n (positiveSquareSeries R) =
      if n = 0 then 0 else if Nat.sqrt n ^ 2 = n then 1 else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_positiveSquareSeries_zero :
    coeff 0 (positiveSquareSeries R) = 0 := by
  rw [coeff_positiveSquareSeries]; simp

@[simp, grind =] lemma constantCoeff_positiveSquareSeries :
    constantCoeff (positiveSquareSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_positiveSquareSeries_zero]

lemma coeff_positiveSquareSeries_sq {m : ℕ} (hm : m ≠ 0) :
    coeff (m ^ 2) (positiveSquareSeries R) = 1 := by
  rw [coeff_positiveSquareSeries, show Nat.sqrt (m ^ 2) ^ 2 = m ^ 2 by
    rw [show m ^ 2 = m * m from sq m, Nat.sqrt_eq, sq]]
  simp only [pow_ne_zero 2 hm, ↓reduceIte]

lemma coeff_positiveSquareSeries_eq_zero {n : ℕ} (hn : ¬ IsSquare n) :
    coeff n (positiveSquareSeries R) = 0 := by
  rw [coeff_positiveSquareSeries]
  simp only [show n ≠ 0 from fun h ↦ hn (h ▸ ⟨0, rfl⟩),
    show Nat.sqrt n ^ 2 ≠ n from fun h ↦ hn ((isSquare_nat_iff_sqrt_sq n).mpr h), ↓reduceIte]

/-- Decomposition of Ramanujan's theta series into its constant term and positive squares:
$\varphi(X) = 1 + 2 \sum_{m = 1}^{\infty} X^{m^2}$ in $R[\![X]\!]$. -/
theorem ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries :
    ramanujanPhi R = 1 + 2 * positiveSquareSeries R := by
  ext n
  rw [map_add, coeff_one, coeff_ofNat_mul]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp only [hn0, ↓reduceIte, zero_add]
    by_cases hsq : IsSquare n
    · obtain ⟨m, rfl⟩ := hsq
      have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
      rw [← sq, coeff_ramanujanPhi_sq R hm0, coeff_positiveSquareSeries_sq R hm0, mul_one]
    · rw [coeff_ramanujanPhi_eq_zero R hsq, coeff_positiveSquareSeries_eq_zero R hsq, mul_zero]

end PositiveSquareDefs

section PositiveSquareSeriesMapsAndSums

@[simp] lemma map_positiveSquareSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (positiveSquareSeries R) = positiveSquareSeries S := by
  ext n
  rw [coeff_map, coeff_positiveSquareSeries, coeff_positiveSquareSeries]
  split_ifs <;> simp

private lemma map_ramanujanPhi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (ramanujanPhi R) = ramanujanPhi S := by
  ext n
  rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]
  split_ifs <;> simp [map_ofNat]

/-- Coefficientwise series expansion
`HasSum (fun k : ℕ ↦ X ^ (k + 1) ^ 2) (positiveSquareSeries R)` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_positiveSquareSeries {R : Type*} [Semiring R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k + 1) ^ 2) (positiveSquareSeries R) := by
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) ^ 2) :=
    fun a b hab ↦ Nat.succ_injective (Nat.pow_left_injective (by decide : 2 ≠ 0) hab)
  have hsum : HasSum ((fun n : ℕ ↦ C (coeff n (positiveSquareSeries R)) * (X : R⟦X⟧) ^ n) ∘
      fun k : ℕ ↦ (k + 1) ^ 2) (positiveSquareSeries R) := by
    rw [hinj.hasSum_iff]
    · simpa [monomial_eq_C_mul_X_pow] using (positiveSquareSeries R).hasSum_of_monomials_self
    · intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m - 1, by
          dsimp only
          have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [hm, h])
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), sq, ← hm]⟩
        simp [coeff_positiveSquareSeries_eq_zero R hnsq]
  refine hsum.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_positiveSquareSeries_sq R (Nat.succ_ne_zero k), map_one, one_mul]

/-- `tsum` representation `positiveSquareSeries R = ∑' k : ℕ, X ^ (k + 1) ^ 2` over a Hausdorff
topological semiring `R`. -/
theorem positiveSquareSeries_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R] :
    positiveSquareSeries R = ∑' k : ℕ, (X : R⟦X⟧) ^ (k + 1) ^ 2 :=
  (hasSum_positiveSquareSeries (R := R)).tsum_eq.symm

end PositiveSquareSeriesMapsAndSums

/-! ### Gauss's Pentagonal Quotient Identity for $\varphi(-X)$ -/

section GaussPentagonalQuotient
variable (R : Type*) [CommRing R]

@[simp, grind =] lemma constantCoeff_rescale_ramanujanPhi (a : R) :
    constantCoeff (rescale a (ramanujanPhi R)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_ramanujanPhi_zero]

/-- For every `a : R`, `rescale a (ramanujanPhi R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_rescale_ramanujanPhi (a : R) : IsUnit (rescale a (ramanujanPhi R)) :=
  (rescale a).isUnit_map (isUnit_ramanujanPhi R)

/-- `rescale (-1) (ramanujanPhi R)` ($\varphi(-X)$) is a unit in `R⟦X⟧`. -/
theorem isUnit_rescale_neg_one_ramanujanPhi : IsUnit (rescale (-1) (ramanujanPhi R)) :=
  isUnit_rescale_ramanujanPhi R (-1)

/-- Denominator-free Gauss pentagonal quotient identity for $\varphi(-X)$:
$\varphi(-X)\, (X^2; X^2)_\infty = (X; X)_\infty^2$ in $R[\![X]\!]$. -/
theorem rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries :
    rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hphi := rescale_neg_one_ramanujanPhi_eq_tprod (R := R)
  have hp := tprod_one_sub_odd_mul_expand_two (R := R)
  calc rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by rw [hphi]; ring
    _ = pentagonalSeries R ^ 2 := by rw [hp]

/-- Quotient form of Gauss's identity over a commutative ring `R`:
$\varphi(-X) = (X; X)_\infty^2 \cdot \mathrm{Ring.inverse}\bigl((X^2; X^2)_\infty\bigr)$. -/
theorem rescale_neg_one_ramanujanPhi_eq_mul_ringInverse :
    rescale (-1) (ramanujanPhi R) =
      pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
  have hE2 := isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  calc rescale (-1) (ramanujanPhi R)
      = rescale (-1) (ramanujanPhi R) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R))) := by
          rw [Ring.mul_inverse_cancel _ hE2, mul_one]
    _ = (rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := (mul_assoc _ _ _).symm
    _ = pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
          rw [rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries]

/-- Reciprocal pentagonal identity for $\varphi(-X)$ over a commutative ring `R`:
$\mathrm{Ring.inverse}(\varphi(-X)) = (X^2; X^2)_\infty \cdot
\mathrm{Ring.inverse}\bigl((X; X)_\infty^2\bigr)$. -/
theorem ringInverse_rescale_neg_one_ramanujanPhi_eq :
    Ring.inverse (rescale (-1) (ramanujanPhi R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R ^ 2) := by
  have hphi := isUnit_rescale_neg_one_ramanujanPhi R
  have hP2 : IsUnit (pentagonalSeries R ^ 2) := (isUnit_pentagonalSeries R).pow 2
  refine hphi.mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ hphi, ← mul_assoc,
    rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries, Ring.mul_inverse_cancel _ hP2]

end GaussPentagonalQuotient

section GaussPentagonalQuotientField
variable (K : Type*) [Field K]

/-- Over a field `K`, $\varphi(-X) = (X; X)_\infty^2 \cdot (X^2; X^2)_\infty^{-1}$ in $K[\![X]\!]$.
-/
theorem rescale_neg_one_ramanujanPhi_eq_mul_inv :
    rescale (-1) (ramanujanPhi K) =
      pentagonalSeries K ^ 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries K))⁻¹ :=
  (eq_mul_inv_iff_mul_eq (by simp)).mpr
    (rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries K)

/-- Over a field `K`, $\varphi(-X)^{-1} = (X^2; X^2)_\infty \cdot \bigl((X; X)_\infty^2\bigr)^{-1}$
in $K[\![X]\!]$. -/
theorem inv_rescale_neg_one_ramanujanPhi_eq :
    (rescale (-1) (ramanujanPhi K))⁻¹ =
      expand 2 (NeZero.ne 2) (pentagonalSeries K) * (pentagonalSeries K ^ 2)⁻¹ := by
  refine (inv_eq_iff_mul_eq_one (by simp)).mpr ?_
  calc expand 2 (NeZero.ne 2) (pentagonalSeries K) * (pentagonalSeries K ^ 2)⁻¹ *
        rescale (-1) (ramanujanPhi K)
      = (rescale (-1) (ramanujanPhi K) * expand 2 (NeZero.ne 2) (pentagonalSeries K)) *
          (pentagonalSeries K ^ 2)⁻¹ := by ring
    _ = pentagonalSeries K ^ 2 * (pentagonalSeries K ^ 2)⁻¹ := by
          rw [rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries]
    _ = 1 := PowerSeries.mul_inv_cancel _ (by simp)

end GaussPentagonalQuotientField

/-! ### Duplication Law $\varphi(-X) \varphi(X) = \varphi(-X^2)^2$ and Finite Dyadic Telescoping -/

section DyadicTelescoping

private lemma expand_congr_left {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (hp : p ≠ 0) (hq : q ≠ 0) (f : R⟦X⟧) : expand p hp f = expand q hq f := by
  subst h; rfl

section CommRingDuplication
variable (R : Type*) [CommRing R]

/-- Dilated Gauss pentagonal relation $\varphi(-X^2)\, (X^4; X^4)_\infty = (X^2; X^2)_\infty^2$
in $R[\![X]\!]$. -/
theorem expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four :
    expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
  have h := congrArg (expand 2 (NeZero.ne 2))
    (rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries R)
  rw [map_mul, map_pow, ← expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2),
    expand_congr_left (show 2 * 2 = 4 from rfl)] at h
  exact h

/-- Theta duplication law $\varphi(-X)\, \varphi(X) = \varphi(-X^2)^2$ in $R[\![X]\!]$. -/
theorem rescale_neg_one_ramanujanPhi_mul_ramanujanPhi :
    rescale (-1) (ramanujanPhi R) * ramanujanPhi R =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) ^ 2 := by
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hU : IsUnit (E2 * E4 ^ 2) :=
    (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)
  refine hU.mul_right_cancel ?_
  calc rescale (-1) (ramanujanPhi R) * ramanujanPhi R * (E2 * E4 ^ 2)
      = ramanujanPhi R * (rescale (-1) (ramanujanPhi R) * E2) * E4 ^ 2 := by ring
    _ = E2 ^ 5 := by
          rw [rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries,
            ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq]
    _ = E2 * (E2 ^ 2) ^ 2 := by ring
    _ = E2 * (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) * E4) ^ 2 := by
          rw [expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four]
    _ = expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) ^ 2 * (E2 * E4 ^ 2) := by ring

/-- The $i$-th dyadic Ramanujan theta factor $\varphi\bigl(X^{2^i}\bigr)^{2^i} \in R[\![X]\!]$. -/
noncomputable def dyadicRamanujanPhiFactor (i : ℕ) : R⟦X⟧ :=
  expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ i)

lemma dyadicRamanujanPhiFactor_def (i : ℕ) :
    dyadicRamanujanPhiFactor R i =
      expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ i) := rfl

@[simp, grind =] lemma dyadicRamanujanPhiFactor_zero :
    dyadicRamanujanPhiFactor R 0 = ramanujanPhi R := by
  simp [dyadicRamanujanPhiFactor_def]

/-- Tower shift identity
$\varphi\bigl(X^{2^{j + k}}\bigr)^{2^{j + k}} =
\bigl(\varphi(X^{2^j})^{2^j}\bigr)\!(X^{2^k})^{2^k}$ in $R[\![X]\!]$. -/
theorem dyadicRamanujanPhiFactor_add (j k : ℕ) :
    dyadicRamanujanPhiFactor R (j + k) =
      expand (2 ^ k) (pow_ne_zero k (NeZero.ne 2)) (dyadicRamanujanPhiFactor R j) ^ (2 ^ k) := by
  rw [dyadicRamanujanPhiFactor_def, dyadicRamanujanPhiFactor_def, map_pow, ← pow_mul,
    ← pow_add, ← expand_mul (2 ^ k) (pow_ne_zero k (NeZero.ne 2))
      (2 ^ j) (pow_ne_zero j (NeZero.ne 2)),
    expand_congr_left (show 2 ^ (j + k) = 2 ^ k * 2 ^ j by rw [add_comm, pow_add])]

/-- One-step dyadic shift $\varphi(X^{2^{i + 1}})^{2^{i + 1}} =
\bigl(\varphi(X^{2^i})^{2^i}\bigr)\!(X^2)^2$ in $R[\![X]\!]$. -/
theorem dyadicRamanujanPhiFactor_succ (i : ℕ) :
    dyadicRamanujanPhiFactor R (i + 1) =
      expand 2 (NeZero.ne 2) (dyadicRamanujanPhiFactor R i) ^ 2 := by
  simpa using dyadicRamanujanPhiFactor_add R i 1

@[simp, grind =] lemma constantCoeff_dyadicRamanujanPhiFactor (i : ℕ) :
    constantCoeff (dyadicRamanujanPhiFactor R i) = 1 := by
  rw [dyadicRamanujanPhiFactor_def, map_pow, constantCoeff_expand, constantCoeff_ramanujanPhi,
    one_pow]

/-- Every dyadic factor `dyadicRamanujanPhiFactor R i` is a unit in `R⟦X⟧`. -/
theorem isUnit_dyadicRamanujanPhiFactor (i : ℕ) : IsUnit (dyadicRamanujanPhiFactor R i) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_dyadicRamanujanPhiFactor]; exact isUnit_one

/-- Finite dyadic telescoping product:
$\varphi(-X) \prod_{i = 0}^{k - 1} \varphi\bigl(X^{2^i}\bigr)^{2^i} =
\varphi\bigl(-X^{2^k}\bigr)^{2^k}$ in $R[\![X]\!]$. -/
theorem rescale_neg_one_ramanujanPhi_mul_prod_dyadicRamanujanPhiFactor (k : ℕ) :
    rescale (-1) (ramanujanPhi R) * (∏ i ∈ Finset.range k, dyadicRamanujanPhiFactor R i) =
      expand (2 ^ k) (pow_ne_zero k (NeZero.ne 2)) (rescale (-1) (ramanujanPhi R)) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, dyadicRamanujanPhiFactor_def, ← mul_pow,
      ← map_mul, rescale_neg_one_ramanujanPhi_mul_ramanujanPhi, map_pow, ← pow_mul,
      ← expand_mul (2 ^ k) (pow_ne_zero k (NeZero.ne 2)) 2 (NeZero.ne 2),
      expand_congr_left (by rw [← pow_succ]), mul_comm 2 (2 ^ k), ← pow_succ]

end CommRingDuplication

@[simp] lemma map_dyadicRamanujanPhiFactor {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (i : ℕ) :
    map φ (dyadicRamanujanPhiFactor R i) = dyadicRamanujanPhiFactor S i := by
  rw [dyadicRamanujanPhiFactor_def, dyadicRamanujanPhiFactor_def, map_pow, map_expand,
    map_ramanujanPhi]

end DyadicTelescoping

/-! ### Infinite Dyadic Product Identity and Tail Splitting -/

section DyadicDvd
variable (R : Type*) [CommRing R]

private lemma X_pow_dvd_expand_pow_sub_one {p : ℕ} (hp : p ≠ 0) {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (m : ℕ) :
    (X : R⟦X⟧) ^ p ∣ expand p hp f ^ m - 1 := by
  have hdvd1 : (X : R⟦X⟧) ^ p ∣ expand p hp f - 1 := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [map_sub]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hf]
    · rw [coeff_expand_of_not_dvd p hp f (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hn),
        coeff_one, ite_eq_right hn0, sub_zero]
  simpa only [one_pow] using hdvd1.trans (sub_dvd_pow_sub_pow (expand p hp f) 1 m)

/-- Dyadic order bound $X^{2^i} \mid \varphi(X^{2^i})^{2^i} - 1$ in $R[\![X]\!]$. -/
theorem X_pow_dvd_dyadicRamanujanPhiFactor_sub_one (i : ℕ) :
    (X : R⟦X⟧) ^ (2 ^ i) ∣ dyadicRamanujanPhiFactor R i - 1 :=
  X_pow_dvd_expand_pow_sub_one R (pow_ne_zero i (NeZero.ne 2)) (constantCoeff_ramanujanPhi R)
    (2 ^ i)

/-- Dyadic order bound $X^{2^k} \mid \varphi(-X^{2^k})^{2^k} - 1$ in $R[\![X]\!]$. -/
theorem X_pow_dvd_expand_rescale_neg_one_ramanujanPhi_pow_sub_one (k : ℕ) :
    (X : R⟦X⟧) ^ (2 ^ k) ∣
      expand (2 ^ k) (pow_ne_zero k (NeZero.ne 2)) (rescale (-1) (ramanujanPhi R)) ^ (2 ^ k) -
        1 :=
  X_pow_dvd_expand_pow_sub_one R (pow_ne_zero k (NeZero.ne 2))
    (constantCoeff_rescale_ramanujanPhi R (-1)) (2 ^ k)

private lemma X_pow_dvd_prod_range_sub_ringInverse (d : ℕ) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      (∏ i ∈ Finset.range (d + 1), dyadicRamanujanPhiFactor R i) -
        Ring.inverse (rescale (-1) (ramanujanPhi R)) := by
  have hphi := isUnit_rescale_neg_one_ramanujanPhi R
  have heq : (∏ i ∈ Finset.range (d + 1), dyadicRamanujanPhiFactor R i) -
      Ring.inverse (rescale (-1) (ramanujanPhi R)) =
      Ring.inverse (rescale (-1) (ramanujanPhi R)) *
        (rescale (-1) (ramanujanPhi R) *
          (∏ i ∈ Finset.range (d + 1), dyadicRamanujanPhiFactor R i) - 1) := by
    rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel _ hphi, one_mul]
  rw [heq, rescale_neg_one_ramanujanPhi_mul_prod_dyadicRamanujanPhiFactor]
  exact dvd_mul_of_dvd_right
    ((pow_dvd_pow (X : R⟦X⟧) (Nat.lt_two_pow_self.le)).trans
      (X_pow_dvd_expand_rescale_neg_one_ramanujanPhi_pow_sub_one R (d + 1))) _

end DyadicDvd

section DyadicHasProd
variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- Coefficientwise convergence of the infinite dyadic product
$\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i}$ to $\mathrm{Ring.inverse}(\varphi(-X))$ in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_dyadicRamanujanPhiFactor :
    HasProd (dyadicRamanujanPhiFactor R) (Ring.inverse (rescale (-1) (ramanujanPhi R))) := by
  classical
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := Finset.range (d + 1)) fun s hs ↦ ?_
  rw [coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hs fun i hi ↦ by
    have hle : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    exact (pow_dvd_pow (X : R⟦X⟧) (hle.trans Nat.lt_two_pow_self.le)).trans
      (X_pow_dvd_dyadicRamanujanPhiFactor_sub_one R i)]
  have h0 := X_pow_dvd_iff.mp (X_pow_dvd_prod_range_sub_ringInverse R d) d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

/-- Coefficientwise convergence of the $k$-shifted dyadic tail product
$\prod_{j = 0}^{\infty} \varphi(X^{2^{j + k}})^{2^{j + k}}$ to
$\bigl(\mathrm{Ring.inverse}(\varphi(-X))\bigr)(X^{2^k})^{2^k}$. -/
theorem hasProd_dyadicRamanujanPhiFactor_add (k : ℕ) :
    HasProd (fun j : ℕ ↦ dyadicRamanujanPhiFactor R (j + k))
      (expand (2 ^ k) (pow_ne_zero k (NeZero.ne 2))
        (Ring.inverse (rescale (-1) (ramanujanPhi R))) ^ (2 ^ k)) := by
  classical
  set hk := pow_ne_zero k (NeZero.ne 2)
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := Finset.range (d + 1)) fun s hs ↦ ?_
  rw [coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hs fun j hj ↦ by
    have hle : d + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
    have hpow : d + 1 ≤ 2 ^ (j + k) :=
      (hle.trans (Nat.le_add_right j k)).trans Nat.lt_two_pow_self.le
    exact (pow_dvd_pow (X : R⟦X⟧) hpow).trans
      (X_pow_dvd_dyadicRamanujanPhiFactor_sub_one R (j + k))]
  have hprod : (∏ j ∈ Finset.range (d + 1), dyadicRamanujanPhiFactor R (j + k)) =
      expand (2 ^ k) hk (∏ j ∈ Finset.range (d + 1), dyadicRamanujanPhiFactor R j) ^ (2 ^ k) := by
    simp_rw [dyadicRamanujanPhiFactor_add R _ k]
    rw [Finset.prod_pow, ← map_prod]
  rw [hprod]
  have hdvd_base : (X : R⟦X⟧) ^ (d + 1) ∣
      expand (2 ^ k) hk (∏ j ∈ Finset.range (d + 1), dyadicRamanujanPhiFactor R j) -
        expand (2 ^ k) hk (Ring.inverse (rescale (-1) (ramanujanPhi R))) := by
    rw [← map_sub]
    have hmap := map_dvd (expand (2 ^ k) hk) (X_pow_dvd_prod_range_sub_ringInverse R d)
    rw [map_pow, expand_X, ← pow_mul] at hmap
    exact (pow_dvd_pow (X : R⟦X⟧)
      (Nat.le_mul_of_pos_left (d + 1) (Nat.pos_of_ne_zero hk))).trans hmap
  have hdvd_pow := hdvd_base.trans (sub_dvd_pow_sub_pow _ _ (2 ^ k))
  have h0 := X_pow_dvd_iff.mp hdvd_pow d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

/-- Multipliability of `dyadicRamanujanPhiFactor R` in `PowerSeries.WithPiTopology`. -/
theorem multipliable_dyadicRamanujanPhiFactor : Multipliable (dyadicRamanujanPhiFactor R) :=
  (hasProd_dyadicRamanujanPhiFactor R).multipliable

/-- Multipliability of the shifted dyadic tail `fun j ↦ dyadicRamanujanPhiFactor R (j + k)`. -/
theorem multipliable_dyadicRamanujanPhiFactor_add (k : ℕ) :
    Multipliable (fun j : ℕ ↦ dyadicRamanujanPhiFactor R (j + k)) :=
  (hasProd_dyadicRamanujanPhiFactor_add R k).multipliable

end DyadicHasProd

section DyadicTProdCommRing
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Infinite dyadic product evaluation
$\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i} = \mathrm{Ring.inverse}(\varphi(-X))$ over a
Hausdorff topological commutative ring `R`. -/
theorem tprod_dyadicRamanujanPhiFactor_eq_ringInverse :
    (∏' i : ℕ, dyadicRamanujanPhiFactor R i) = Ring.inverse (rescale (-1) (ramanujanPhi R)) :=
  (hasProd_dyadicRamanujanPhiFactor R).tprod_eq

/-- Denominator-free reciprocity
$\varphi(-X) \prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i} = 1$ over a Hausdorff topological
commutative ring `R`. -/
theorem rescale_neg_one_ramanujanPhi_mul_tprod_dyadicRamanujanPhiFactor :
    rescale (-1) (ramanujanPhi R) * (∏' i : ℕ, dyadicRamanujanPhiFactor R i) = 1 := by
  rw [tprod_dyadicRamanujanPhiFactor_eq_ringInverse,
    Ring.mul_inverse_cancel _ (isUnit_rescale_neg_one_ramanujanPhi R)]

/-- Constant coefficient of the infinite dyadic product `∏' i, dyadicRamanujanPhiFactor R i`. -/
@[simp] theorem constantCoeff_tprod_dyadicRamanujanPhiFactor :
    constantCoeff (∏' i : ℕ, dyadicRamanujanPhiFactor R i) = 1 := by
  have h := congrArg constantCoeff
    (rescale_neg_one_ramanujanPhi_mul_tprod_dyadicRamanujanPhiFactor R)
  simpa using h

/-- The infinite dyadic product `∏' i, dyadicRamanujanPhiFactor R i` is a unit in `R⟦X⟧`. -/
theorem isUnit_tprod_dyadicRamanujanPhiFactor :
    IsUnit (∏' i : ℕ, dyadicRamanujanPhiFactor R i) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_tprod_dyadicRamanujanPhiFactor]; exact isUnit_one

/-- Dilation law for the $k$-shifted dyadic tail product:
$\prod_{j = 0}^{\infty} \varphi(X^{2^{j + k}})^{2^{j + k}} =
\bigl(\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i}\bigr)(X^{2^k})^{2^k}$. -/
theorem tprod_dyadicRamanujanPhiFactor_add_eq_expand_pow (k : ℕ) :
    (∏' j : ℕ, dyadicRamanujanPhiFactor R (j + k)) =
      expand (2 ^ k) (pow_ne_zero k (NeZero.ne 2))
        (∏' i : ℕ, dyadicRamanujanPhiFactor R i) ^ (2 ^ k) := by
  rw [(hasProd_dyadicRamanujanPhiFactor_add R k).tprod_eq,
    tprod_dyadicRamanujanPhiFactor_eq_ringInverse]

/-- Prefix-tail factorization of the infinite dyadic product at cutoff `k`:
$\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i} =
\bigl(\prod_{i = 0}^{k - 1} \varphi(X^{2^i})^{2^i}\bigr)
\bigl(\prod_{j = 0}^{\infty} \varphi(X^{2^{j + k}})^{2^{j + k}}\bigr)$. -/
theorem tprod_dyadicRamanujanPhiFactor_eq_prod_range_mul (k : ℕ) :
    (∏' i : ℕ, dyadicRamanujanPhiFactor R i) =
      (∏ i ∈ Finset.range k, dyadicRamanujanPhiFactor R i) *
        (∏' j : ℕ, dyadicRamanujanPhiFactor R (j + k)) := by
  refine (isUnit_rescale_neg_one_ramanujanPhi R).mul_left_cancel ?_
  rw [rescale_neg_one_ramanujanPhi_mul_tprod_dyadicRamanujanPhiFactor, ← mul_assoc,
    rescale_neg_one_ramanujanPhi_mul_prod_dyadicRamanujanPhiFactor,
    (hasProd_dyadicRamanujanPhiFactor_add R k).tprod_eq, ← mul_pow, ← map_mul,
    Ring.mul_inverse_cancel _ (isUnit_rescale_neg_one_ramanujanPhi R), map_one, one_pow]

/-- Denominator-free pentagonal relation for the infinite dyadic product:
$(X; X)_\infty^2 \prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i} = (X^2; X^2)_\infty$. -/
theorem pentagonalSeries_sq_mul_tprod_dyadicRamanujanPhiFactor :
    pentagonalSeries R ^ 2 * (∏' i : ℕ, dyadicRamanujanPhiFactor R i) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  rw [← rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries, mul_right_comm,
    rescale_neg_one_ramanujanPhi_mul_tprod_dyadicRamanujanPhiFactor, one_mul]

/-- Pentagonal quotient evaluation of the infinite dyadic product over a Hausdorff ring `R`:
$\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i} =
(X^2; X^2)_\infty \cdot \mathrm{Ring.inverse}\bigl((X; X)_\infty^2\bigr)$. -/
theorem tprod_dyadicRamanujanPhiFactor_eq_expand_two_mul_ringInverse :
    (∏' i : ℕ, dyadicRamanujanPhiFactor R i) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R ^ 2) := by
  rw [tprod_dyadicRamanujanPhiFactor_eq_ringInverse, ringInverse_rescale_neg_one_ramanujanPhi_eq]

end DyadicTProdCommRing

section DyadicTProdField
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Over a Hausdorff topological field `K`,
$\varphi(-X)^{-1} = \prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i}$ in $K[\![X]\!]$. -/
theorem inv_rescale_neg_one_ramanujanPhi_eq_tprod :
    (rescale (-1) (ramanujanPhi K))⁻¹ = ∏' i : ℕ, dyadicRamanujanPhiFactor K i :=
  (inv_eq_iff_mul_eq_one (by simp)).mpr <| by
    rw [mul_comm, rescale_neg_one_ramanujanPhi_mul_tprod_dyadicRamanujanPhiFactor]

/-- Over a Hausdorff topological field `K`,
$\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i} =
(X^2; X^2)_\infty \cdot \bigl((X; X)_\infty^2\bigr)^{-1}$ in $K[\![X]\!]$. -/
theorem tprod_dyadicRamanujanPhiFactor_eq_expand_two_mul_inv :
    (∏' i : ℕ, dyadicRamanujanPhiFactor K i) =
      expand 2 (NeZero.ne 2) (pentagonalSeries K) * (pentagonalSeries K ^ 2)⁻¹ := by
  rw [← inv_rescale_neg_one_ramanujanPhi_eq_tprod, inv_rescale_neg_one_ramanujanPhi_eq]

end DyadicTProdField

end PowerSeries
