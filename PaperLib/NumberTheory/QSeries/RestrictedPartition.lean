module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Restricted-Multiplicity Partition Generating Series and Infinite Products

Classical formal-power-series infrastructure for finite geometric factors, infinite Euler-type
products $\prod_{m \ge 1} (1 - X^{f(m)})$, and generating series of integer partitions with
part-set predicates and part-dependent multiplicity bounds (Euler; Andrews, *The Theory of
Partitions*, Chapter 1):

- **Finite geometric factors (`PowerSeries.geomFactor`)**: the polynomial
  $G_{m, c}(X) = \sum_{j = 0}^{c - 1} X^{m j} \in R[\![X]\!]$, coefficient evaluation, algebraic
  identity $(1 - X^m) G_{m, c}(X) = 1 - X^{c m}$, and divisibility $X^m \mid G_{m, c}(X) - 1$.
- **Infinite Euler-type products (`PowerSeries.prodOneSubPow`)**: pure-ring definition of
  $\prod_{m = 1}^{\infty} (1 - X^{f(m)})$ via finite cutoffs, topological convergence in
  `PowerSeries.WithPiTopology` when $m \le f(m)$ for $m \ge 1$, and specialization
  `prodOneSubPow R id = pentagonalSeries R`.
- **Restricted-multiplicity partitions (`Nat.Partition.boundedRestrictedCount`,
  `Nat.Partition.boundedRestrictedSeries`)**: partition count $p_{P, b}(n)$ where every part $m$
  satisfies $P(m)$ and appears strictly fewer than $b(m)$ times, infinite-product identity
  $\sum_{n \ge 0} p_{P, b}(n) X^n = \prod_{m \ge 1 : P(m)} G_{m, b(m)}(X)$, finite-cutoff
  coefficient stabilization, Euler-quotient relation
  $\bigl(\sum_{n \ge 0} p_{\top, c}(n) X^n\bigr) (X; X)_\infty = \prod_{m \ge 1} (1 - X^{e(m)})$
  when $e(m) = c(m) m$, and elementary positivity/vanishing criteria.

## Main declarations

- `PowerSeries.geomFactor`, `PowerSeries.geomFactor_def`, `PowerSeries.geomFactor_zero`,
  `PowerSeries.geomFactor_one`, `PowerSeries.map_geomFactor`,
  `PowerSeries.coeff_geomFactor_of_pos`, `PowerSeries.constantCoeff_geomFactor`,
  `PowerSeries.one_sub_X_pow_mul_geomFactor`, `PowerSeries.X_pow_dvd_geomFactor_sub_one`.
- `PowerSeries.prodOneSubPow`, `PowerSeries.prodOneSubPow_def`,
  `PowerSeries.coeff_prodOneSubPow`, `PowerSeries.constantCoeff_prodOneSubPow`,
  `PowerSeries.isUnit_prodOneSubPow`, `PowerSeries.map_prodOneSubPow`,
  `PowerSeries.hasProd_prodOneSubPow`, `PowerSeries.tprod_one_sub_pow_eq_prodOneSubPow`,
  `PowerSeries.prodOneSubPow_id`.
- `Nat.Partition.boundedRestrictedCount`, `Nat.Partition.boundedRestrictedCount_def`,
  `Nat.Partition.boundedRestrictedSeries`, `Nat.Partition.boundedRestrictedSeries_def`,
  `Nat.Partition.hasProd_boundedRestrictedSeries`,
  `Nat.Partition.boundedRestrictedSeries_eq_tprod`,
  `Nat.Partition.coeff_boundedRestrictedSeries_eq_prod_of_range_subset`,
  `Nat.Partition.coeff_boundedRestrictedSeries_eq_prod_range`,
  `Nat.Partition.boundedRestrictedSeries_mul_pentagonalSeries`,
  `Nat.Partition.boundedRestrictedCount_zero`,
  `Nat.Partition.boundedRestrictedCount_pos_of_mem`,
  `Nat.Partition.boundedRestrictedCount_pos_of_add_of_ne`,
  `Nat.Partition.exists_part_of_boundedRestrictedCount_pos`,
  `Nat.Partition.boundedRestrictedCount_eq_zero_of_forall_not`,
  `Nat.Partition.boundedRestrictedCount_eq_zero_of_step`.

## References

* Manjil P. Saikia, Abhishek Sarma, *On the positivity of truncated pentagonal number series and
  some conjectures of Merca*, arXiv:2609.25739 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped Finset PowerSeries.WithPiTopology

namespace PowerSeries

/-! ### Finite Geometric Factors -/

section GeomFactor

/-- Finite geometric series polynomial `1 + X^m + X^(2m) + ... + X^((c - 1) m)` in `R⟦X⟧`. -/
noncomputable def geomFactor (R : Type*) [CommSemiring R] (m c : ℕ) : R⟦X⟧ :=
  ∑ j ∈ Finset.range c, (X : R⟦X⟧) ^ (m * j)

/-- Definitional unfolding of `PowerSeries.geomFactor`. -/
lemma geomFactor_def (R : Type*) [CommSemiring R] (m c : ℕ) :
    geomFactor R m c = ∑ j ∈ Finset.range c, (X : R⟦X⟧) ^ (m * j) := by rfl

@[simp, grind =]
lemma geomFactor_zero (R : Type*) [CommSemiring R] (m : ℕ) :
    geomFactor R m 0 = 0 := by
  simp [geomFactor_def]

@[simp, grind =]
lemma geomFactor_one (R : Type*) [CommSemiring R] (m : ℕ) :
    geomFactor R m 1 = 1 := by
  simp [geomFactor_def]

@[simp, grind =]
lemma map_geomFactor {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (m c : ℕ) :
    PowerSeries.map φ (geomFactor R m c) = geomFactor S m c := by
  simp [geomFactor_def]

/-- Coefficient of `geomFactor R m c` at degree `n` when `1 ≤ m`: `1` if `m ∣ n` and
`n / m < c`, and `0` otherwise. -/
lemma coeff_geomFactor_of_pos (R : Type*) [CommSemiring R] {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    (geomFactor R m c).coeff n = if m ∣ n ∧ n / m < c then 1 else 0 := by
  rw [geomFactor_def, map_sum]
  by_cases hcond : m ∣ n ∧ n / m < c
  · rw [ite_eq_left hcond]
    have hmem : n / m ∈ Finset.range c := Finset.mem_range.mpr hcond.2
    rw [Finset.sum_eq_single (n / m)]
    · rw [coeff_X_pow, ite_eq_left (Nat.mul_div_cancel' hcond.1).symm]
    · intro j _ hj
      rw [coeff_X_pow, ite_eq_right]
      intro hnj
      exact hj (by rw [hnj, Nat.mul_div_cancel_left j hm])
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [coeff_X_pow, ite_eq_right]
    intro hnj
    apply hcond
    refine ⟨⟨j, hnj⟩, ?_⟩
    rwa [hnj, Nat.mul_div_cancel_left j hm]

@[simp, grind =]
lemma constantCoeff_geomFactor (R : Type*) [CommSemiring R] {m c : ℕ} (hm : 1 ≤ m)
    (hc : 1 ≤ c) :
    constantCoeff (geomFactor R m c) = 1 := by
  rw [geomFactor_def, map_sum]
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, map_one]
  have hzero : ∑ x ∈ Finset.range c', constantCoeff ((X : R⟦X⟧) ^ (m * (x + 1))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_pow, constantCoeff_X, zero_pow (Nat.ne_of_gt (Nat.mul_pos hm (Nat.succ_pos j)))]
  rw [hzero, zero_add]

/-- Finite geometric-series identity `(1 - X^m) * geomFactor R m c = 1 - X^(c * m)` over any
commutative ring `R`. -/
theorem one_sub_X_pow_mul_geomFactor (R : Type*) [CommRing R] (m c : ℕ) :
    (1 - (X : R⟦X⟧) ^ m) * geomFactor R m c = 1 - (X : R⟦X⟧) ^ (c * m) := by
  rw [geomFactor_def]
  have hgeom : (∑ j ∈ Finset.range c, ((X : R⟦X⟧) ^ m) ^ j) * ((X : R⟦X⟧) ^ m - 1) =
      ((X : R⟦X⟧) ^ m) ^ c - 1 := geom_sum_mul ((X : R⟦X⟧) ^ m) c
  have hpow : ∀ j, ((X : R⟦X⟧) ^ m) ^ j = (X : R⟦X⟧) ^ (m * j) := fun j ↦ (pow_mul X m j).symm
  simp_rw [hpow] at hgeom
  have hcm : (X : R⟦X⟧) ^ (m * c) = (X : R⟦X⟧) ^ (c * m) := by rw [mul_comm]
  rw [hcm] at hgeom
  calc (1 - (X : R⟦X⟧) ^ m) * ∑ j ∈ Finset.range c, (X : R⟦X⟧) ^ (m * j)
      = -((∑ j ∈ Finset.range c, (X : R⟦X⟧) ^ (m * j)) * ((X : R⟦X⟧) ^ m - 1)) := by ring
    _ = -((X : R⟦X⟧) ^ (c * m) - 1) := by rw [hgeom]
    _ = 1 - (X : R⟦X⟧) ^ (c * m) := by ring

/-- When `1 ≤ c`, `geomFactor R m c - 1` is divisible by `X ^ m`. -/
lemma X_pow_dvd_geomFactor_sub_one (R : Type*) [CommRing R] {m c : ℕ} (hc : 1 ≤ c) :
    (X : R⟦X⟧) ^ m ∣ geomFactor R m c - 1 := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [geomFactor_def, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ ↦ ?_
  exact pow_dvd_pow (X : R⟦X⟧) (Nat.le_mul_of_pos_right m (Nat.succ_pos j))

end GeomFactor

/-! ### Pure-Ring Infinite Products `∏_{m ≥ 1} (1 - X ^ f m)` -/

section ProdOneSubPow

/-- Formal infinite product $\prod_{m=1}^{\infty} (1 - X^{f(m)}) \in R[\![X]\!]$ defined
purely algebraically via finite cutoffs whenever $m \le f(m)$ for $m \ge 1$. -/
noncomputable def prodOneSubPow (R : Type*) [CommRing R] (f : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ f (m + 1))).coeff n

/-- Definitional unfolding of `PowerSeries.prodOneSubPow`. -/
lemma prodOneSubPow_def (R : Type*) [CommRing R] (f : ℕ → ℕ) :
    prodOneSubPow R f =
      PowerSeries.mk fun n ↦ (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ f (m + 1))).coeff n := by
  rfl

@[simp, grind =]
lemma coeff_prodOneSubPow (R : Type*) [CommRing R] (f : ℕ → ℕ) (n : ℕ) :
    (prodOneSubPow R f).coeff n =
      (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ f (m + 1))).coeff n :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
lemma constantCoeff_prodOneSubPow (R : Type*) [CommRing R] (f : ℕ → ℕ) :
    (prodOneSubPow R f).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_prodOneSubPow]
  simp

/-- `prodOneSubPow R f` is always a unit in `R⟦X⟧`. -/
lemma isUnit_prodOneSubPow (R : Type*) [CommRing R] (f : ℕ → ℕ) :
    IsUnit (prodOneSubPow R f) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_prodOneSubPow]
  exact isUnit_one

@[simp, grind =]
lemma map_prodOneSubPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : ℕ → ℕ) :
    PowerSeries.map φ (prodOneSubPow R f) = prodOneSubPow S f := by
  ext n
  rw [coeff_map, coeff_prodOneSubPow, coeff_prodOneSubPow]
  have hprod : PowerSeries.map φ (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ f (m + 1))) =
      ∏ m ∈ Finset.range n, (1 - (X : S⟦X⟧) ^ f (m + 1)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp
  rw [← hprod, coeff_map]

/-- Convergence of `∏_{m ≥ 1} (1 - X^{f(m)})` to `prodOneSubPow R f` in `PowerSeries.WithPiTopology`
when `m ≤ f m` for all `m ≥ 1`. -/
theorem hasProd_prodOneSubPow (R : Type*) [CommRing R] [TopologicalSpace R] {f : ℕ → ℕ}
    (hf : ∀ m, 1 ≤ m → m ≤ f m) :
    HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ f (m + 1))) (prodOneSubPow R f) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range n) fun n i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [sub_sub_cancel_left]
  refine dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ?_)
  have hle : i + 1 ≤ f (i + 1) := hf (i + 1) (Nat.succ_pos i)
  omega

/-- Infinite-product equality `∏' m : ℕ, (1 - X^{f(m + 1)}) = prodOneSubPow R f` over any
Hausdorff commutative ring `R`. -/
theorem tprod_one_sub_pow_eq_prodOneSubPow (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ℕ → ℕ} (hf : ∀ m, 1 ≤ m → m ≤ f m) :
    (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ f (m + 1))) = prodOneSubPow R f :=
  (hasProd_prodOneSubPow R hf).tprod_eq

/-- For `f = id`, `prodOneSubPow R id` coincides with Euler's pentagonal series `(X; X)_∞`. -/
@[simp, grind =]
theorem prodOneSubPow_id (R : Type*) [CommRing R] :
    prodOneSubPow R id = pentagonalSeries R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact (hasProd_prodOneSubPow R fun _ _ ↦ le_rfl).unique
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)

end ProdOneSubPow

end PowerSeries

/-! ### Restricted-Multiplicity Integer Partitions -/

namespace Nat.Partition

open PowerSeries

/-- Number of integer partitions of `n` in which every part `m` satisfies `P m` and appears
strictly fewer than `bound m` times. -/
noncomputable def boundedRestrictedCount (P : ℕ → Prop) (bound : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {p : n.Partition // ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m}

/-- Definitional unfolding of `Nat.Partition.boundedRestrictedCount`. -/
lemma boundedRestrictedCount_def (P : ℕ → Prop) (bound : ℕ → ℕ) (n : ℕ) :
    boundedRestrictedCount P bound n =
      Nat.card {p : n.Partition // ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m} := by rfl

/-- Generating power series `∑_{n ≥ 0} boundedRestrictedCount P bound n * X^n ∈ R⟦X⟧`. -/
noncomputable def boundedRestrictedSeries (R : Type*) [Semiring R] (P : ℕ → Prop)
    (bound : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (boundedRestrictedCount P bound n : R)

/-- Definitional unfolding of `Nat.Partition.boundedRestrictedSeries`. -/
lemma boundedRestrictedSeries_def (R : Type*) [Semiring R] (P : ℕ → Prop) (bound : ℕ → ℕ) :
    boundedRestrictedSeries R P bound =
      PowerSeries.mk fun n ↦ (boundedRestrictedCount P bound n : R) := by rfl

@[simp, grind =]
lemma coeff_boundedRestrictedSeries (R : Type*) [Semiring R] (P : ℕ → Prop) (bound : ℕ → ℕ)
    (n : ℕ) :
    (boundedRestrictedSeries R P bound).coeff n = (boundedRestrictedCount P bound n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
lemma boundedRestrictedCount_zero (P : ℕ → Prop) (bound : ℕ → ℕ) :
    boundedRestrictedCount P bound 0 = 1 := by
  rw [boundedRestrictedCount_def]
  have _ : Unique {p : (0 : ℕ).Partition // ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m} :=
    ⟨⟨⟨default, by simp⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

@[simp, grind =]
lemma constantCoeff_boundedRestrictedSeries (R : Type*) [Semiring R] (P : ℕ → Prop)
    (bound : ℕ → ℕ) :
    (boundedRestrictedSeries R P bound).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_boundedRestrictedSeries,
    boundedRestrictedCount_zero, Nat.cast_one]

@[simp, grind =]
lemma map_boundedRestrictedSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (P : ℕ → Prop) (bound : ℕ → ℕ) :
    PowerSeries.map φ (boundedRestrictedSeries R P bound) =
      boundedRestrictedSeries S P bound := by
  ext n
  simp

/-- Positivity criterion via a single allowed part `n ≥ 1`. -/
lemma boundedRestrictedCount_pos_of_mem {P : ℕ → Prop} {bound : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hPn : P n) (hbn : 2 ≤ bound n) :
    0 < boundedRestrictedCount P bound n := by
  classical
  rw [boundedRestrictedCount_def, Nat.card_pos_iff]
  refine ⟨⟨Nat.Partition.indiscrete n, fun m hm ↦ ?_⟩, Finite.of_fintype _⟩
  rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hm
  subst hm
  refine ⟨hPn, ?_⟩
  rw [Nat.Partition.indiscrete_parts (by omega), Multiset.count_singleton]
  simp only [↓reduceIte]
  omega

/-- Positivity criterion via a sum `n = a + b` of two distinct allowed parts `a, b ≥ 1`. -/
lemma boundedRestrictedCount_pos_of_add_of_ne {P : ℕ → Prop} {bound : ℕ → ℕ} {n a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (hsum : a + b = n) (hPa : P a) (hPb : P b)
    (hba : 2 ≤ bound a) (hbb : 2 ≤ bound b) :
    0 < boundedRestrictedCount P bound n := by
  classical
  rw [boundedRestrictedCount_def, Nat.card_pos_iff]
  let l : Multiset ℕ := {a, b}
  have hl : l.sum = n := by simp [l, hsum]
  refine ⟨⟨Nat.Partition.ofSums n l hl, fun m hm ↦ ?_⟩, Finite.of_fintype _⟩
  rw [Nat.Partition.ofSums_parts] at hm
  have hm' := Multiset.mem_filter.mp hm
  have hmem : m = a ∨ m = b := by simpa [l] using hm'.1
  have hcount : (Nat.Partition.ofSums n l hl).parts.count m = 1 := by
    rw [Nat.Partition.count_ofSums_of_ne_zero hl hm'.2]
    rcases hmem with rfl | rfl
    · simp [l, Multiset.insert_eq_cons, hab]
    · simp [l, Multiset.insert_eq_cons, hab.symm]
  rcases hmem with rfl | rfl
  · exact ⟨hPa, by omega⟩
  · exact ⟨hPb, by omega⟩

/-- Every valid partition counted by `boundedRestrictedCount P bound n` for `n ≥ 1` must contain
at least one part `m ≤ n` satisfying `P m` and `2 ≤ bound m`. -/
lemma exists_part_of_boundedRestrictedCount_pos {P : ℕ → Prop} {bound : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hpos : 0 < boundedRestrictedCount P bound n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ P m ∧ 2 ≤ bound m := by
  classical
  rw [boundedRestrictedCount_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨p, hp⟩, _⟩ := hpos
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
  have hmpos : 1 ≤ m := p.parts_pos hm
  have hmle : m ≤ n := Nat.Partition.le_of_mem_parts hm
  have ⟨hPm, _⟩ := hp m hm
  have hc1 : 1 ≤ p.parts.count m := Multiset.one_le_count_iff_mem.mpr hm
  exact ⟨m, hmpos, hmle, hPm, by have := (hp m hm).2; omega⟩

/-- If a positive integer `n` has no allowed parts `m ≤ n` (with `P m` and `2 ≤ bound m`),
then `boundedRestrictedCount P bound n = 0`. -/
lemma boundedRestrictedCount_eq_zero_of_forall_not {P : ℕ → Prop} {bound : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hnone : ∀ m, 1 ≤ m → m ≤ n → P m → bound m ≤ 1) :
    boundedRestrictedCount P bound n = 0 := by
  by_contra hne
  obtain ⟨m, hm1, hmn, hPm, hbm⟩ :=
    exists_part_of_boundedRestrictedCount_pos hn (Nat.pos_of_ne_zero hne)
  have := hnone m hm1 hmn hPm
  omega

/-- If `n ≥ 1` is not itself allowed (or `bound n ≤ 1`) and every allowed part `m < n` leaves
`boundedRestrictedCount P bound (n - m) = 0`, then `boundedRestrictedCount P bound n = 0`. -/
lemma boundedRestrictedCount_eq_zero_of_step {P : ℕ → Prop} {bound : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hself : ¬ (P n ∧ 2 ≤ bound n))
    (hprev : ∀ m, 1 ≤ m → m < n → P m → 2 ≤ bound m →
      boundedRestrictedCount P bound (n - m) = 0) :
    boundedRestrictedCount P bound n = 0 := by
  classical
  by_contra hne
  rw [boundedRestrictedCount_def] at hne
  have hpos_card : 0 < Nat.card
      {p : n.Partition // ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m} :=
    Nat.pos_of_ne_zero hne
  rw [Nat.card_pos_iff] at hpos_card
  obtain ⟨⟨p, hp⟩, _⟩ := hpos_card
  have hne_parts : p.parts ≠ 0 := fun h0 ↦ by
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne_parts
  have hm1 : 1 ≤ m := p.parts_pos hm
  have hmn : m ≤ n := Nat.Partition.le_of_mem_parts hm
  have ⟨hPm, _⟩ := hp m hm
  have hc1 : 1 ≤ p.parts.count m := Multiset.one_le_count_iff_mem.mpr hm
  rcases hmn.eq_or_lt with rfl | hmlt
  · exact hself ⟨hPm, by have := (hp m hm).2; omega⟩
  · have hzero := hprev m hm1 hmlt hPm (by have := (hp m hm).2; omega)
    let q : (n - m).Partition := Nat.Partition.partitionWithPartEquiv hm1 hmlt.le ⟨p, hm⟩
    have hq : ∀ x ∈ q.parts, P x ∧ q.parts.count x < bound x := by
      intro x hx
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
      have hx_mem : x ∈ p.parts := p.parts.erase_subset m hx
      have hpx := hp x hx_mem
      refine ⟨hpx.1, lt_of_le_of_lt ?_ hpx.2⟩
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      exact Multiset.count_le_of_le x (Multiset.erase_le m p.parts)
    have hqpos : 0 < boundedRestrictedCount P bound (n - m) := by
      rw [boundedRestrictedCount_def, Nat.card_pos_iff]
      exact ⟨⟨q, hq⟩, Finite.of_fintype _⟩
    omega

private lemma eventually_coeff_boundedRestrictedSeries (R : Type*) [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (bound : ℕ → ℕ) (hb : ∀ m, 1 ≤ m → 1 ≤ bound m) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∏ m ∈ s, if P (m + 1) then geomFactor R (m + 1) (bound (m + 1)) else 1).coeff d =
        (boundedRestrictedSeries R P bound).coeff d := by
  classical
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ if P i ∧ c < bound i then 1 else 0
  have hgen := Nat.Partition.hasProd_genFun (R := R) w
  have hser : Nat.Partition.genFun w = boundedRestrictedSeries R P bound := by
    ext n
    rw [Nat.Partition.coeff_genFun, coeff_boundedRestrictedSeries, boundedRestrictedCount_def]
    have hcard :
        Nat.card {p : n.Partition // ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m} =
          #(Finset.univ.filter fun p : n.Partition ↦
            ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    by_cases hp : ∀ m ∈ p.parts, P m ∧ p.parts.count m < bound m
    · rw [ite_eq_left hp, Nat.cast_one]
      exact Finset.prod_eq_one fun m hm ↦ by
        have hpm := hp m (Multiset.mem_toFinset.mp hm)
        simp [w, hpm]
    · rw [ite_eq_right hp, Nat.cast_zero]
      push Not at hp
      obtain ⟨m, hm, hnot⟩ := hp
      refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hm) ?_
      have hfalse : ¬ (P m ∧ p.parts.count m < bound m) := fun h ↦
        Nat.not_lt.mpr (hnot h.1) h.2
      simp [w, hfalse]
  rw [hser] at hgen
  have hterm :
      (fun i : ℕ ↦ (1 : R⟦X⟧) + ∑' j, w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) =
        (fun i : ℕ ↦ if P (i + 1) then geomFactor R (i + 1) (bound (i + 1)) else 1) := by
    funext i
    have hb1 : 1 ≤ bound (i + 1) := hb (i + 1) (Nat.succ_pos i)
    by_cases hP : P (i + 1)
    · rw [ite_eq_left hP, geomFactor_def]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hb1
      rw [hk, Finset.sum_range_succ']
      simp only [mul_zero, pow_zero]
      rw [add_comm]
      congr 1
      rw [tsum_eq_sum (s := Finset.range k)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlt : j + 1 < bound (i + 1) := by omega
        simp [w, hP, hlt]
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        have hge : ¬ (j + 1 < bound (i + 1)) := by omega
        simp [w, hge]
    · rw [ite_eq_right hP]
      have htsum : (∑' j : ℕ, w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := by
        simp [w, hP]
      rw [htsum, add_zero]
  rw [hterm, HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hgen
  have hd := hgen d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

/-- Infinite product expansion of `boundedRestrictedSeries R P bound` in
`PowerSeries.WithPiTopology` whenever `1 ≤ bound m` for all `m ≥ 1`. -/
theorem hasProd_boundedRestrictedSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (P : ℕ → Prop) [DecidablePred P] (bound : ℕ → ℕ) (hb : ∀ m, 1 ≤ m → 1 ≤ bound m) :
    HasProd
      (fun m : ℕ ↦ if P (m + 1) then geomFactor R (m + 1) (bound (m + 1)) else 1)
      (boundedRestrictedSeries R P bound) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  exact tendsto_nhds_of_eventually_eq (eventually_coeff_boundedRestrictedSeries R P bound hb d)

/-- `tprod` form of `hasProd_boundedRestrictedSeries` over a Hausdorff ring `R`. -/
theorem boundedRestrictedSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (P : ℕ → Prop) [DecidablePred P] (bound : ℕ → ℕ)
    (hb : ∀ m, 1 ≤ m → 1 ≤ bound m) :
    boundedRestrictedSeries R P bound =
      ∏' m : ℕ, (if P (m + 1) then geomFactor R (m + 1) (bound (m + 1)) else 1) :=
  (hasProd_boundedRestrictedSeries R P bound hb).tprod_eq.symm

/-- Finite-cutoff stabilization: for any finite index set `K ⊇ Finset.range d` and any degree
`n ≤ d`, the `n`-th coefficient of `boundedRestrictedSeries R P bound` agrees with the `n`-th
coefficient of the finite product over `K`. -/
theorem coeff_boundedRestrictedSeries_eq_prod_of_range_subset (R : Type*) [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (bound : ℕ → ℕ) (hb : ∀ m, 1 ≤ m → 1 ≤ bound m)
    {d n : ℕ} (hn : n ≤ d) {K : Finset ℕ} (hK : Finset.range d ⊆ K) :
    (boundedRestrictedSeries R P bound).coeff n =
      (∏ m ∈ K, if P (m + 1) then geomFactor R (m + 1) (bound (m + 1)) else 1).coeff n := by
  have hev := eventually_coeff_boundedRestrictedSeries R P bound hb n
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s, hs⟩ := hev
  let Kbig := K ∪ s
  have hsub : ∀ m ∈ Kbig \ K,
      (X : R⟦X⟧) ^ (n + 1) ∣
        (if P (m + 1) then geomFactor R (m + 1) (bound (m + 1)) else 1) - 1 := by
    intro m hm
    rw [Finset.mem_sdiff] at hm
    have hm_ge : d ≤ m := by
      by_contra hlt
      exact hm.2 (hK (Finset.mem_range.mpr (by omega)))
    by_cases hP : P (m + 1)
    · rw [ite_eq_left hP]
      exact (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ m + 1)).trans
        (X_pow_dvd_geomFactor_sub_one R (hb _ (Nat.succ_pos m)))
    · rw [ite_eq_right hP, sub_self]
      exact dvd_zero _
  rw [← hs Kbig Finset.subset_union_right]
  exact coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.subset_union_left : K ⊆ Kbig) hsub

/-- Coefficients of degree `n ≤ N` in `boundedRestrictedSeries R P bound` depend only on parts
`m + 1` with `m ∈ Finset.range N`. -/
theorem coeff_boundedRestrictedSeries_eq_prod_range (R : Type*) [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (bound : ℕ → ℕ) (hb : ∀ m, 1 ≤ m → 1 ≤ bound m)
    {N n : ℕ} (hn : n ≤ N) :
    (boundedRestrictedSeries R P bound).coeff n =
      (∏ m ∈ Finset.range N,
        if P (m + 1) then geomFactor R (m + 1) (bound (m + 1)) else 1).coeff n :=
  coeff_boundedRestrictedSeries_eq_prod_of_range_subset R P bound hb hn Finset.Subset.rfl

/-- Euler-quotient product relation:
`boundedRestrictedSeries R (fun _ ↦ True) c * pentagonalSeries R = prodOneSubPow R e`
whenever `e m = c m * m` and `m ≤ e m` for all `m ≥ 1`. -/
theorem boundedRestrictedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] {e c : ℕ → ℕ}
    (he : ∀ m, 1 ≤ m → m ≤ e m) (hdiv : ∀ m, 1 ≤ m → e m = c m * m) :
    boundedRestrictedSeries R (fun _ ↦ True) c * PowerSeries.pentagonalSeries R =
      prodOneSubPow R e := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hb : ∀ m, 1 ≤ m → 1 ≤ c m := fun m hm ↦ by
    have hle := he m hm
    rw [hdiv m hm] at hle
    rcases Nat.eq_zero_or_pos (c m) with hc0 | hcpos
    · simp [hc0] at hle
      omega
    · exact hcpos
  have hmul := (hasProd_boundedRestrictedSeries R (fun _ ↦ True) c hb).mul
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hcongr :
      (fun m : ℕ ↦
        (if True then geomFactor R (m + 1) (c (m + 1)) else 1) *
          (1 - (X : R⟦X⟧) ^ (m + 1))) =
      fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ e (m + 1)) := by
    funext m
    simp only [↓reduceIte]
    rw [mul_comm, one_sub_X_pow_mul_geomFactor, ← hdiv (m + 1) (Nat.succ_pos m)]
  rw [hcongr] at hmul
  exact hmul.unique (hasProd_prodOneSubPow R he)

end Nat.Partition
