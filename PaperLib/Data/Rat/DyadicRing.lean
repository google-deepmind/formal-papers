/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Data.Dyadic.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Rat.NumDenDvd

/-!
# The Ring of Dyadic Rationals, Canonical Embeddings, Unit Group, and Odd Divisibility

This module equips Lean's `Dyadic` type $\mathbb{D} = \mathbb{Z}[1/2]$ with its full Mathlib
algebraic, order-theoretic, and arithmetic API. All results are proved unconditionally under
standard Lean axioms:

1. **Ordered integral domain structure and canonical embeddings**: injectivity of `Dyadic.toRat` and
   `Dyadic.toReal`, the `CommRing`, `IsStrictOrderedRing`, `IsDomain`, and `CharZero` instances on
   `Dyadic` (definitionally compatible with `AddCommGroup Dyadic` and `LinearOrder Dyadic` from
   `Mathlib.Data.Dyadic.Basic`), bundled ring homomorphisms `Dyadic.toRatRingHom` and
   `Dyadic.toRealRingHom`, faithful torsion-free `Dyadic`-algebra structures on `ℚ` and `ℝ`, and
   `Invertible (2 : Dyadic)` with inverse `Dyadic.step 1`.
2. **Range, generated subring, and order density**: characterizations of `Set.range Dyadic.toRat` as
   fractions $m / 2^k$, integer-scaled powers $m \cdot 2^p$, rationals with `q.den ∣ 2 ^ k` (or
   `q.den = 2 ^ k`), and `Subring.closure {(2⁻¹ : ℚ)}`, identification of `Set.range Dyadic.toReal`
   with `Subring.closure {(2⁻¹ : ℝ)}`, and strict order density of `Dyadic` in `ℚ` and `ℝ` together
   with topological density `Dyadic.denseRange_toReal`.
3. **Unique odd factorization, unit group, invertible matrices, and odd divisibility**: unique
   factorization $d = m \cdot 2^p$ (`Odd m`) of nonzero dyadic rationals, the signed power-of-two
   characterization of `IsUnit (d : Dyadic)` via `Dyadic.twoPow` and `|d.toRat| = 2 ^ p`, the
   determinant criterion for invertible matrices over `Dyadic`, equivalence of divisibility in
   `Dyadic` and `ℤ` by odd integers (`Dyadic.dvd_intCast_iff_of_odd`), and odd GCD invariance under
   powers of $2$ (`Dyadic.int_gcd_mul_two_pow_of_odd`, `Dyadic.odd_int_gcd_right`).

## Main definitions

- `Dyadic.toReal`, `Dyadic.toRatOrderEmbedding`, `Dyadic.toRatRingHom`, `Dyadic.toRealRingHom`:
  canonical real evaluation, order embedding into `ℚ`, and bundled ring homomorphisms.
- `Dyadic.instIsDomain`, `Dyadic.instCharZero`, `Dyadic.instAlgebraRat`, `Dyadic.instAlgebraReal`,
  `Dyadic.instFaithfulSMulRat`, `Dyadic.instFaithfulSMulReal`: integral domain, characteristic zero,
  and faithful torsion-free `Dyadic`-algebra structures on `ℚ` and `ℝ`.
- `Dyadic.step`, `Dyadic.instInvertibleTwo`, `Dyadic.twoPow`: dyadic grid units $2^{-p}$,
  invertibility of `2 : Dyadic`, and the canonical power-of-two unit family `ℤ → Dyadicˣ`.

## Main results

- `Dyadic.toRat_injective`, `Dyadic.toReal_injective`: injectivity of the canonical embeddings into
  `ℚ` and `ℝ`.
- `Dyadic.range_toRat_eq_div_two_pow`, `Dyadic.range_toRat_eq_mul_two_zpow`,
  `Dyadic.mem_range_toRat_iff_den_dvd_two_pow`, `Dyadic.mem_range_toRat_iff_exists_den_eq_two_pow`,
  `Dyadic.range_toRat_eq_closure`, `Dyadic.range_toReal_eq_closure`: image and generated-subring
  characterizations in `ℚ` and `ℝ`.
- `Dyadic.exists_toReal_btwn`, `Dyadic.exists_toRat_btwn`, `Dyadic.denseRange_toReal`: strict order
  density and topological density of dyadic rationals.
- `Dyadic.eq_and_eq_of_odd_mul_two_zpow`, `Dyadic.existsUnique_odd_mul_two_zpow`,
  `Dyadic.isUnit_iff_exists_toRat_abs_eq_two_zpow`, `Dyadic.isUnit_iff_exists_eq_twoPow_or_neg`,
  `Dyadic.isUnit_of_pos_iff`, `Dyadic.isUnit_matrix_iff_exists_toRat_abs_det_eq_two_zpow`: unique
  odd factorization and unit characterizations in `Dyadic` and matrix rings over `Dyadic`.
- `Dyadic.dvd_intCast_iff_of_odd`, `Dyadic.div_mem_range_toRat_iff_dvd_of_odd`,
  `Dyadic.exists_toRat_eq_div_iff_dvd_of_odd`, `Dyadic.odd_int_gcd_right`,
  `Dyadic.int_gcd_mul_two_pow_of_odd`: odd-denominator integrality, divisibility, and GCD
  invariance.

## References

- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002, Chapter II, Section 4,
  `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the Theory
  of Numbers*, 6th ed., Oxford University Press, 2008, Chapter IX,
  `doi:10.1093/oso/9780199219858.001.0001`, ISBN `978-0-19-921986-5`.
* A. Mućka, A. B. Romanowska, *Geometry of dyadic polygons II: isomorphisms of dyadic
  triangles*, arXiv:2510.07244 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dyadic

/-! ### 1. Injectivity, Order Embeddings, and Ordered Integral Domain Structure -/

/-- The canonical rational evaluation `Dyadic.toRat` is injective. -/
theorem toRat_injective : Function.Injective Dyadic.toRat :=
  fun _ _ ↦ toRat_inj.mp

/-- Two dyadic rationals are equal if their images under `Dyadic.toRat` are equal. -/
theorem ext {x y : Dyadic} (h : x.toRat = y.toRat) : x = y :=
  toRat_inj.mp h

/-- `Dyadic.toRat` preserves natural scalar multiplication. -/
theorem toRat_nsmul (n : ℕ) (x : Dyadic) : (n • x).toRat = n • x.toRat := by
  change ((n : Dyadic) * x).toRat = _
  rw [toRat_mul, toRat_natCast, nsmul_eq_mul]

/-- `Dyadic.toRat` preserves integer scalar multiplication. -/
theorem toRat_zsmul (z : ℤ) (x : Dyadic) : (z • x).toRat = z • x.toRat := by
  change ((z : Dyadic) * x).toRat = _
  rw [toRat_mul, toRat_intCast, zsmul_eq_mul]

/-- `Dyadic.toRat` bundled as an order embedding into `ℚ`. -/
@[expose] def toRatOrderEmbedding : Dyadic ↪o ℚ :=
  OrderEmbedding.ofStrictMono toRat fun _ _ h ↦ toRat_lt_toRat_iff.mpr h

/-- Coercion of `Dyadic.toRatOrderEmbedding` to a function is `Dyadic.toRat`. -/
theorem coe_toRatOrderEmbedding : ⇑toRatOrderEmbedding = toRat :=
  rfl

/-- Pointwise evaluation of `Dyadic.toRatOrderEmbedding`. -/
@[simp, grind =]
theorem toRatOrderEmbedding_apply (d : Dyadic) : toRatOrderEmbedding d = d.toRat :=
  rfl

/-- Canonical real evaluation of a dyadic rational via `(d.toRat : ℝ)`. -/
@[expose] def toReal (d : Dyadic) : ℝ :=
  d.toRat

/-- Explicit rational-cast unfolding of `Dyadic.toReal`. -/
theorem toReal_def (d : Dyadic) : d.toReal = (d.toRat : ℝ) :=
  rfl

/-- `Dyadic.toReal` preserves natural casts. -/
@[simp]
theorem toReal_natCast (n : ℕ) : (n : Dyadic).toReal = (n : ℝ) := by
  simp [toReal]

/-- `Dyadic.toReal` preserves numeric literals `ofNat(n)` for `n ≥ 2`. -/
@[simp]
theorem toReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Dyadic).toReal = (ofNat(n) : ℝ) := by
  rw [← Nat.cast_ofNat (R := Dyadic), ← Nat.cast_ofNat (R := ℝ)]
  exact toReal_natCast n

/-- `Dyadic.toReal` preserves integer casts. -/
@[simp]
theorem toReal_intCast (z : ℤ) : (z : Dyadic).toReal = (z : ℝ) := by
  simp [toReal]

/-- `Dyadic.toReal` commutes with addition. -/
@[simp]
theorem toReal_add (a b : Dyadic) : (a + b).toReal = a.toReal + b.toReal := by
  simp [toReal]

/-- `Dyadic.toReal` commutes with multiplication. -/
@[simp]
theorem toReal_mul (a b : Dyadic) : (a * b).toReal = a.toReal * b.toReal := by
  simp [toReal]

/-- `Dyadic.toReal` commutes with natural powers. -/
@[simp]
theorem toReal_pow (a : Dyadic) (n : ℕ) : (a ^ n).toReal = a.toReal ^ n := by
  simp [toReal]

/-- `Dyadic.toReal` reflects and preserves `≤`. -/
@[simp]
theorem toReal_le_toReal {a b : Dyadic} : a.toReal ≤ b.toReal ↔ a ≤ b := by
  simp [toReal]

/-- `Dyadic.toReal` reflects and preserves `<`. -/
@[simp]
theorem toReal_lt_toReal {a b : Dyadic} : a.toReal < b.toReal ↔ a < b := by
  simp [toReal]

/-- The canonical real evaluation `Dyadic.toReal` is injective. -/
theorem toReal_injective : Function.Injective Dyadic.toReal :=
  (Rat.cast_injective (α := ℝ)).comp toRat_injective

/-- Two dyadic rationals have equal `Dyadic.toReal` values if and only if they are equal. -/
theorem toReal_inj {x y : Dyadic} : x.toReal = y.toReal ↔ x = y :=
  toReal_injective.eq_iff

/-- `Dyadic.toReal` maps `0` to `0`. -/
theorem toReal_zero : (0 : Dyadic).toReal = 0 := by
  simp [toReal_def]

/-- `Dyadic.toReal` vanishes if and only if its input is `0`. -/
theorem toReal_eq_zero_iff {x : Dyadic} : x.toReal = 0 ↔ x = 0 := by
  rw [← toReal_zero, toReal_inj]

/-- `Dyadic.toReal` maps `1` to `1`. -/
theorem toReal_one : (1 : Dyadic).toReal = 1 := by
  simp [toReal_def]

/-- `Dyadic.toReal` commutes with negation. -/
theorem toReal_neg (x : Dyadic) : (-x).toReal = -x.toReal := by
  simp [toReal_def]

/-- `Dyadic.toReal` commutes with subtraction. -/
theorem toReal_sub (x y : Dyadic) : (x - y).toReal = x.toReal - y.toReal := by
  simp [toReal_def]

/-- `Dyadic` is an integral domain. -/
scoped instance instIsDomain : IsDomain Dyadic :=
  @NoZeroDivisors.to_isDomain Dyadic _ ⟨⟨0, 1, by decide⟩⟩
    (toRat_injective.noZeroDivisors toRat toRat_zero toRat_mul)

/-- `Dyadic` has characteristic zero. -/
scoped instance instCharZero : CharZero Dyadic :=
  ({ toFun := toRat, map_one' := toRat_one, map_mul' := toRat_mul,
     map_zero' := toRat_zero, map_add' := toRat_add } : Dyadic →+* ℚ).charZero

/-! ### 2. Canonical Ring Homomorphisms, Algebra Actions, and Invertibility of `2` -/

/-- `Dyadic.toRat` bundled as a ring homomorphism `Dyadic →+* ℚ`. -/
@[expose] def toRatRingHom : Dyadic →+* ℚ where
  toFun := toRat
  map_one' := toRat_one
  map_mul' := toRat_mul
  map_zero' := toRat_zero
  map_add' := toRat_add

/-- Coercion of `Dyadic.toRatRingHom` to a function is `Dyadic.toRat`. -/
theorem coe_toRatRingHom : ⇑toRatRingHom = toRat :=
  rfl

/-- Pointwise evaluation of `Dyadic.toRatRingHom`. -/
@[simp, grind =]
theorem toRatRingHom_apply (d : Dyadic) : toRatRingHom d = d.toRat :=
  rfl

/-- `Dyadic.toReal` bundled as a ring homomorphism `Dyadic →+* ℝ`. -/
@[expose] noncomputable def toRealRingHom : Dyadic →+* ℝ where
  toFun := toReal
  map_one' := toReal_one
  map_mul' := toReal_mul
  map_zero' := toReal_zero
  map_add' := toReal_add

/-- Coercion of `Dyadic.toRealRingHom` to a function is `Dyadic.toReal`. -/
theorem coe_toRealRingHom : ⇑toRealRingHom = toReal :=
  rfl

/-- Pointwise evaluation of `Dyadic.toRealRingHom`. -/
@[simp, grind =]
theorem toRealRingHom_apply (d : Dyadic) : toRealRingHom d = d.toReal :=
  rfl

/-- Canonical `Dyadic`-algebra structure on `ℚ` induced by `Dyadic.toRatRingHom`. -/
scoped instance instAlgebraRat : Algebra Dyadic ℚ :=
  toRatRingHom.toAlgebra

/-- The algebra map `algebraMap Dyadic ℚ` equals `Dyadic.toRatRingHom`. -/
theorem algebraMap_rat_eq : algebraMap Dyadic ℚ = toRatRingHom :=
  rfl

/-- `algebraMap Dyadic ℚ` evaluates on `d` to `d.toRat`. -/
theorem algebraMap_rat_apply (d : Dyadic) : algebraMap Dyadic ℚ d = d.toRat :=
  rfl

/-- Scalar multiplication of `Dyadic` on `ℚ` multiplies by `d.toRat`. -/
theorem smul_rat_def (d : Dyadic) (q : ℚ) : d • q = d.toRat * q :=
  rfl

/-- The `Dyadic`-action on `ℚ` is faithful. -/
scoped instance instFaithfulSMulRat : FaithfulSMul Dyadic ℚ where
  eq_of_smul_eq_smul h := toRat_injective (by simpa [smul_rat_def] using h 1)

/-- `ℚ` has no zero scalar divisors over `Dyadic` (and hence is a torsion-free `Dyadic`-module). -/
scoped instance instNoZeroSMulDivisorsRat : NoZeroSMulDivisors Dyadic ℚ where
  eq_zero_or_eq_zero_of_smul_eq_zero {d q} h := by
    rw [smul_rat_def, mul_eq_zero, toRat_eq_zero_iff] at h
    exact h

/-- Canonical `Dyadic`-algebra structure on `ℝ` induced by `Dyadic.toRealRingHom`. -/
noncomputable scoped instance instAlgebraReal : Algebra Dyadic ℝ :=
  toRealRingHom.toAlgebra

/-- The algebra map `algebraMap Dyadic ℝ` equals `Dyadic.toRealRingHom`. -/
theorem algebraMap_real_eq : algebraMap Dyadic ℝ = toRealRingHom :=
  rfl

/-- `algebraMap Dyadic ℝ` evaluates on `d` to `d.toReal`. -/
theorem algebraMap_real_apply (d : Dyadic) : algebraMap Dyadic ℝ d = d.toReal :=
  rfl

/-- Scalar multiplication of `Dyadic` on `ℝ` multiplies by `d.toReal`. -/
theorem smul_real_def (d : Dyadic) (x : ℝ) : d • x = d.toReal * x :=
  rfl

/-- The `Dyadic`-action on `ℝ` is faithful. -/
scoped instance instFaithfulSMulReal : FaithfulSMul Dyadic ℝ where
  eq_of_smul_eq_smul h := toReal_injective (by simpa [smul_real_def] using h 1)

/-- `ℝ` has no zero scalar divisors over `Dyadic` (and hence is a torsion-free `Dyadic`-module). -/
scoped instance instNoZeroSMulDivisorsReal : NoZeroSMulDivisors Dyadic ℝ where
  eq_zero_or_eq_zero_of_smul_eq_zero {d x} h := by
    rw [smul_real_def, mul_eq_zero, toReal_eq_zero_iff] at h
    exact h

/-- One unit $2^{-\mathrm{prec}}$ on the dyadic grid at precision `prec`. -/
@[expose] def step (prec : ℤ) : Dyadic :=
  .ofOdd 1 prec (by decide)

/-- Rational evaluation of the dyadic grid unit `Dyadic.step prec` is $2^{-\mathrm{prec}}$. -/
theorem toRat_step (prec : ℤ) : (step prec).toRat = (2 : ℚ) ^ (-prec) := by
  simp [step, toRat_ofOdd_eq_mul_two_pow]

/-- Real evaluation of the dyadic grid unit `Dyadic.step prec` is $2^{-\mathrm{prec}}$. -/
theorem toReal_step (prec : ℤ) : (step prec).toReal = (2 : ℝ) ^ (-prec) := by
  simp [toReal_def, toRat_step]

/-- At precision `0`, `Dyadic.step 0` equals `1`. -/
theorem step_zero : step 0 = 1 := by
  apply ext
  simp [toRat_step, toRat_one]

/-- Addition of precisions multiplies dyadic grid units: `step (p + q) = step p * step q`. -/
theorem step_add (p q : ℤ) : step (p + q) = step p * step q := by
  apply ext
  rw [toRat_step, toRat_mul, toRat_step, toRat_step, neg_add, zpow_add₀ (by norm_num)]

/-- Every dyadic grid unit `step prec` is strictly positive. -/
theorem step_pos (prec : ℤ) : 0 < step prec := by
  rw [← toRat_lt_toRat_iff, toRat_zero, toRat_step]
  exact zpow_pos (by norm_num) (-prec)

/-- The unit step `step 1` evaluates in `ℚ` to $2^{-1}$. -/
theorem toRat_step_one : (step 1).toRat = 2⁻¹ := by
  simp [toRat_step]

/-- The unit step `step 1` evaluates in `ℝ` to $2^{-1}$. -/
theorem toReal_step_one : (step 1).toReal = 2⁻¹ := by
  simp [toReal_step]

/-- Left-inverse identity `(1 / 2) * 2 = 1` in `Dyadic`. -/
theorem step_one_mul_two : step 1 * (2 : Dyadic) = 1 := by
  apply ext
  norm_num [toRat_one, toRat_ofNat, toRat_step_one]

/-- Right-inverse identity `2 * (1 / 2) = 1` in `Dyadic`. -/
theorem two_mul_step_one : (2 : Dyadic) * step 1 = 1 := by
  rw [mul_comm, step_one_mul_two]

/-- `2 : Dyadic` is invertible with canonical inverse `Dyadic.step 1`. -/
scoped instance instInvertibleTwo : Invertible (2 : Dyadic) where
  invOf := step 1
  invOf_mul_self := step_one_mul_two
  mul_invOf_self := two_mul_step_one

/-- The chosen inverse `⅟(2 : Dyadic)` equals `Dyadic.step 1`. -/
theorem invOf_two : ⅟(2 : Dyadic) = step 1 :=
  rfl

/-! ### 3. Rational and Real Images, Generated Subring, and Order Density -/

/-- The rational image of `Dyadic.toRat` consists of all fractions $m / 2^k$ ($m \in \mathbb{Z}$,
$k \in \mathbb{N}$). -/
theorem range_toRat_eq_div_two_pow :
    Set.range Dyadic.toRat = {q : ℚ | ∃ m : ℤ, ∃ k : ℕ, q = (m : ℚ) / (2 : ℚ) ^ k} := by
  ext q
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, rfl⟩
    cases d with
    | zero => exact ⟨0, 0, by simp⟩
    | ofOdd n p _ =>
      rw [toRat_ofOdd_eq_mul_two_pow]
      rcases le_or_gt 0 p with hp | hp
      · lift p to ℕ using hp
        exact ⟨n, p, by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]⟩
      · lift -p to ℕ using (by omega) with k hk
        refine ⟨n * (2 : ℤ) ^ k, 0, ?_⟩
        rw [zpow_natCast, pow_zero, div_one, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  · rintro ⟨m, k, rfl⟩
    refine ⟨ofIntWithPrec m k, ?_⟩
    rw [toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- The rational image of `Dyadic.toRat` consists of all products $m \cdot 2^p$
($m, p \in \mathbb{Z}$). -/
theorem range_toRat_eq_mul_two_zpow :
    Set.range Dyadic.toRat = {q : ℚ | ∃ m p : ℤ, q = (m : ℚ) * (2 : ℚ) ^ p} := by
  ext q
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, rfl⟩
    cases d with
    | zero => exact ⟨0, 0, by simp⟩
    | ofOdd n k _ => exact ⟨n, -k, toRat_ofOdd_eq_mul_two_pow⟩
  · rintro ⟨m, p, rfl⟩
    exact ⟨ofIntWithPrec m (-p), by simp [toRat_ofIntWithPrec_eq_mul_two_pow]⟩

/-- A rational number $q$ lies in `Set.range Dyadic.toRat` if and only if its reduced denominator
divides $2^k$ for some $k \in \mathbb{N}$. -/
theorem mem_range_toRat_iff_den_dvd_two_pow {q : ℚ} :
    q ∈ Set.range Dyadic.toRat ↔ ∃ k : ℕ, q.den ∣ 2 ^ k := by
  rw [range_toRat_eq_div_two_pow, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, k, hq⟩
    refine ⟨k, (Rat.den_dvd_iff_exists_eq_intCast_div (by positivity : 2 ^ k ≠ 0)).mpr ?_⟩
    exact ⟨m, by simpa using hq⟩
  · rintro ⟨k, hdvd⟩
    obtain ⟨m, hm⟩ := (Rat.den_dvd_iff_exists_eq_intCast_div (by positivity : 2 ^ k ≠ 0)).mp hdvd
    exact ⟨m, k, by simpa using hm⟩

/-- A rational number $q$ lies in `Set.range Dyadic.toRat` if and only if its reduced denominator
equals $2^k$ for some $k \in \mathbb{N}$. -/
theorem mem_range_toRat_iff_exists_den_eq_two_pow {q : ℚ} :
    q ∈ Set.range Dyadic.toRat ↔ ∃ k : ℕ, q.den = 2 ^ k := by
  rw [mem_range_toRat_iff_den_dvd_two_pow]
  constructor
  · rintro ⟨n, hdvd⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk ▸ dvd_rfl⟩

/-- The subring image of `Dyadic.toRatRingHom` in `ℚ` equals the subring generated by $2^{-1}$. -/
theorem toRatRingHom_range_eq_closure :
    toRatRingHom.range = Subring.closure {(2⁻¹ : ℚ)} := by
  refine le_antisymm ?_ (Subring.closure_le.mpr ?_)
  · intro q hq
    have hq' : q ∈ Set.range Dyadic.toRat := hq
    rw [range_toRat_eq_div_two_pow] at hq'
    rcases hq' with ⟨m, k, rfl⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact Subring.mul_mem _ (intCast_mem _ m)
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) k)
  · rw [Set.singleton_subset_iff]
    exact ⟨step 1, toRat_step_one⟩

/-- The set-theoretic image `Set.range Dyadic.toRat` equals the underlying set of
`Subring.closure {(2⁻¹ : ℚ)}`. -/
theorem range_toRat_eq_closure :
    Set.range Dyadic.toRat = (Subring.closure ({(2⁻¹ : ℚ)} : Set ℚ) : Set ℚ) := by
  simpa [RingHom.coe_range, coe_toRatRingHom] using
    congr_arg (SetLike.coe : Subring ℚ → Set ℚ) toRatRingHom_range_eq_closure

/-- The real image of `Dyadic.toReal` consists of all fractions $m / 2^k$ ($m \in \mathbb{Z}$,
$k \in \mathbb{N}$). -/
theorem range_toReal_eq_div_two_pow :
    Set.range Dyadic.toReal = {x : ℝ | ∃ m : ℤ, ∃ k : ℕ, x = (m : ℝ) / (2 : ℝ) ^ k} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, rfl⟩
    have hd : d.toRat ∈ Set.range Dyadic.toRat := ⟨d, rfl⟩
    rw [range_toRat_eq_div_two_pow] at hd
    rcases hd with ⟨m, k, hmk⟩
    exact ⟨m, k, by rw [toReal_def, hmk]; push_cast; rfl⟩
  · rintro ⟨m, k, rfl⟩
    refine ⟨ofIntWithPrec m k, ?_⟩
    rw [toReal_def, toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
    push_cast
    rfl

/-- The subring image of `Dyadic.toRealRingHom` in `ℝ` equals the subring generated by $2^{-1}$. -/
theorem toRealRingHom_range_eq_closure :
    toRealRingHom.range = Subring.closure {(2⁻¹ : ℝ)} := by
  refine le_antisymm ?_ (Subring.closure_le.mpr ?_)
  · intro x hx
    have hx' : x ∈ Set.range Dyadic.toReal := hx
    rw [range_toReal_eq_div_two_pow] at hx'
    rcases hx' with ⟨m, k, rfl⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact Subring.mul_mem _ (intCast_mem _ m)
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) k)
  · rw [Set.singleton_subset_iff]
    exact ⟨step 1, toReal_step_one⟩

/-- The set-theoretic image `Set.range Dyadic.toReal` equals the underlying set of
`Subring.closure {(2⁻¹ : ℝ)}`. -/
theorem range_toReal_eq_closure :
    Set.range Dyadic.toReal = (Subring.closure ({(2⁻¹ : ℝ)} : Set ℝ) : Set ℝ) := by
  simpa [RingHom.coe_range, coe_toRealRingHom] using
    congr_arg (SetLike.coe : Subring ℝ → Set ℝ) toRealRingHom_range_eq_closure

private lemma toReal_ofIntWithPrec_nat (m : ℤ) (k : ℕ) :
    (ofIntWithPrec m k).toReal = (m : ℝ) / (2 : ℝ) ^ k := by
  rw [toReal_def, toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  push_cast
  rfl

/-- Strict order density of `Dyadic` in `ℝ`: between any two real numbers $a < b$ there exists a
dyadic rational $d$ with $a < d.\mathrm{toReal} < b$. -/
theorem exists_toReal_btwn {a b : ℝ} (hab : a < b) :
    ∃ d : Dyadic, a < d.toReal ∧ d.toReal < b := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hgap : 1 < (b - a) * (2 : ℝ) ^ k := by
    have hk' := mul_lt_mul_of_pos_left hk h2k
    rw [← mul_pow] at hk'
    norm_num at hk'
    linarith
  let m : ℤ := ⌊a * (2 : ℝ) ^ k⌋ + 1
  refine ⟨ofIntWithPrec m k, ?_, ?_⟩
  · rw [toReal_ofIntWithPrec_nat, lt_div_iff₀ h2k]
    push_cast [m]
    exact Int.lt_floor_add_one _
  · rw [toReal_ofIntWithPrec_nat, div_lt_iff₀ h2k]
    push_cast [m]
    linarith [Int.floor_le (a * (2 : ℝ) ^ k)]

/-- Strict order density of `Dyadic` in `ℚ`: between any two rational numbers $a < b$ there exists
a dyadic rational $d$ with $a < d.\mathrm{toRat} < b$. -/
theorem exists_toRat_btwn {a b : ℚ} (hab : a < b) :
    ∃ d : Dyadic, a < d.toRat ∧ d.toRat < b := by
  obtain ⟨d, h1, h2⟩ := exists_toReal_btwn (Rat.cast_lt (K := ℝ).mpr hab)
  exact ⟨d, Rat.cast_lt (K := ℝ).mp h1, Rat.cast_lt (K := ℝ).mp h2⟩

/-- `Dyadic.toReal` has topologically dense range in `ℝ`. -/
theorem denseRange_toReal : DenseRange Dyadic.toReal :=
  dense_iff_exists_between.mpr fun _ _ h ↦
    let ⟨d, h1, h2⟩ := exists_toReal_btwn h
    ⟨d.toReal, ⟨d, rfl⟩, h1, h2⟩

/-! ### 4. Unique Odd Factorization, Group of Units, Invertible Matrices, and Odd Divisibility -/

/-- Uniqueness of odd-times-power-of-two representations in `ℚ`: if $m_1, m_2 \in \mathbb{Z}$ are
odd and $m_1 \cdot 2^{p_1} = m_2 \cdot 2^{p_2}$ in `ℚ`, then $m_1 = m_2$ and $p_1 = p_2$. -/
theorem eq_and_eq_of_odd_mul_two_zpow {m₁ m₂ p₁ p₂ : ℤ} (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    (heq : (m₁ : ℚ) * (2 : ℚ) ^ p₁ = (m₂ : ℚ) * (2 : ℚ) ^ p₂) :
    m₁ = m₂ ∧ p₁ = p₂ := by
  have hd : ofOdd m₁ (-p₁) (Int.odd_iff.mp hm₁) = ofOdd m₂ (-p₂) (Int.odd_iff.mp hm₂) :=
    toRat_injective (by simpa [toRat_ofOdd_eq_mul_two_pow] using heq)
  injection hd with hm hp
  exact ⟨hm, neg_inj.mp hp⟩

/-- Every nonzero dyadic rational $d$ admits a representation $d.\mathrm{toRat} = m \cdot 2^p$ with
$m \in \mathbb{Z}$ odd and $p \in \mathbb{Z}$. -/
theorem exists_odd_mul_two_zpow {d : Dyadic} (hd : d ≠ 0) :
    ∃ m p : ℤ, Odd m ∧ d.toRat = (m : ℚ) * (2 : ℚ) ^ p := by
  cases d with
  | zero => exact absurd rfl hd
  | ofOdd n k hn => exact ⟨n, -k, Int.odd_iff.mpr hn, toRat_ofOdd_eq_mul_two_pow⟩

/-- Every nonzero dyadic rational $d$ admits a unique pair $(m, p) \in \mathbb{Z} \times \mathbb{Z}$
such that $m$ is odd and $d.\mathrm{toRat} = m \cdot 2^p$. -/
theorem existsUnique_odd_mul_two_zpow {d : Dyadic} (hd : d ≠ 0) :
    ∃! mp : ℤ × ℤ, Odd mp.1 ∧ d.toRat = (mp.1 : ℚ) * (2 : ℚ) ^ mp.2 := by
  obtain ⟨m, p, hm, hmp⟩ := exists_odd_mul_two_zpow hd
  refine ⟨(m, p), ⟨hm, hmp⟩, ?_⟩
  rintro ⟨m', p'⟩ ⟨hm', hmp'⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_odd_mul_two_zpow hm' hm (hmp'.symm.trans hmp)
  rfl

/-- The canonical unit $2^p \in \mathbb{D}^\times$ for $p \in \mathbb{Z}$. -/
@[expose] def twoPow (p : ℤ) : Dyadicˣ where
  val := step (-p)
  inv := step p
  val_inv := by simp [← step_add, step_zero]
  inv_val := by simp [← step_add, step_zero]

/-- Explicit underlying value of `Dyadic.twoPow p` in terms of `Dyadic.step`. -/
theorem val_twoPow (p : ℤ) : (twoPow p : Dyadic) = step (-p) :=
  rfl

/-- `Dyadic.step p` coincides with the unit `Dyadic.twoPow (-p)`. -/
theorem step_eq_twoPow_neg (p : ℤ) : step p = twoPow (-p) := by
  simp [val_twoPow]

/-- Rational evaluation of `Dyadic.twoPow p` is $2^p \in \mathbb{Q}$. -/
@[simp, grind =]
theorem toRat_twoPow (p : ℤ) : (twoPow p : Dyadic).toRat = (2 : ℚ) ^ p := by
  simp [val_twoPow, toRat_step]

/-- Real evaluation of `Dyadic.twoPow p` is $2^p \in \mathbb{R}$. -/
@[simp, grind =]
theorem toReal_twoPow (p : ℤ) : (twoPow p : Dyadic).toReal = (2 : ℝ) ^ p := by
  simp [val_twoPow, toReal_step]

/-- At exponent `0`, `Dyadic.twoPow 0` is the identity unit `1`. -/
@[simp, grind =]
theorem twoPow_zero : twoPow 0 = 1 := by
  apply Units.ext
  simp [val_twoPow, step_zero]

/-- At exponent $1$, `Dyadic.twoPow 1` equals $2 \in \mathbb{D}$. -/
theorem coe_twoPow_one : (twoPow 1 : Dyadic) = 2 := by
  apply ext
  simp [toRat_ofNat]

/-- `Dyadic.twoPow` converts integer addition to unit multiplication:
`twoPow (p + q) = twoPow p * twoPow q`. -/
theorem twoPow_add (p q : ℤ) : twoPow (p + q) = twoPow p * twoPow q := by
  apply Units.ext
  apply ext
  simp [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- `Dyadic.twoPow` converts integer negation to unit inversion. -/
@[simp, grind =]
theorem twoPow_neg (p : ℤ) : twoPow (-p) = (twoPow p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← twoPow_add]
  simp

/-- `Dyadic.twoPow` converts integer subtraction to unit division. -/
@[simp, grind =]
theorem twoPow_sub (p q : ℤ) : twoPow (p - q) = twoPow p / twoPow q := by
  rw [sub_eq_add_neg, twoPow_add, twoPow_neg, div_eq_mul_inv]

/-- For $n \in \mathbb{N}$, `Dyadic.twoPow n` coerces to `(2 : Dyadic) ^ n`. -/
theorem twoPow_natCast (n : ℕ) : (twoPow n : Dyadic) = (2 : Dyadic) ^ n := by
  apply ext
  simp [toRat_ofNat]

/-- Every power-of-two unit `Dyadic.twoPow p` is strictly positive in `Dyadic`. -/
theorem twoPow_pos (p : ℤ) : (0 : Dyadic) < twoPow p :=
  step_pos (-p)

/-- The map `Dyadic.twoPow : ℤ → Dyadicˣ` is injective. -/
theorem twoPow_injective : Function.Injective twoPow := by
  intro p q hpq
  have hrat : (2 : ℚ) ^ p = (2 : ℚ) ^ q := by
    simpa using congr_arg (fun u : Dyadicˣ ↦ (u : Dyadic).toRat) hpq
  exact (eq_and_eq_of_odd_mul_two_zpow odd_one odd_one (by simpa using hrat)).2

/-- An element $d \in \mathbb{D}$ is a unit in `Dyadic` if and only if $d = \pm 2^p$, i.e.,
`d = twoPow p` or `d = -(twoPow p : Dyadic)` for some $p \in \mathbb{Z}$. -/
theorem isUnit_iff_exists_eq_twoPow_or_neg {d : Dyadic} :
    IsUnit d ↔ ∃ p : ℤ, d = twoPow p ∨ d = -(twoPow p : Dyadic) := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨m₁, p₁, hm₁, hu⟩ := exists_odd_mul_two_zpow u.ne_zero
    obtain ⟨m₂, p₂, hm₂, hinv⟩ := exists_odd_mul_two_zpow u⁻¹.ne_zero
    have hmul : ((m₁ * m₂ : ℤ) : ℚ) * (2 : ℚ) ^ (p₁ + p₂) = ((1 : ℤ) : ℚ) * (2 : ℚ) ^ (0 : ℤ) := by
      have h1 : (u : Dyadic).toRat * ((u⁻¹ : Dyadicˣ) : Dyadic).toRat = 1 := by
        rw [← toRat_mul, Units.mul_inv, toRat_one]
      rw [hu, hinv] at h1
      calc
        ((m₁ * m₂ : ℤ) : ℚ) * (2 : ℚ) ^ (p₁ + p₂)
            = ((m₁ : ℚ) * (2 : ℚ) ^ p₁) * ((m₂ : ℚ) * (2 : ℚ) ^ p₂) := by
          rw [Int.cast_mul, zpow_add₀ (by norm_num)]
          ring
        _ = 1 := h1
        _ = ((1 : ℤ) : ℚ) * (2 : ℚ) ^ (0 : ℤ) := by simp
    obtain ⟨hm_eq, _⟩ := eq_and_eq_of_odd_mul_two_zpow (hm₁.mul hm₂) odd_one hmul
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hm_eq with rfl | rfl
    · refine ⟨p₁, Or.inl (ext ?_)⟩
      simpa using hu
    · refine ⟨p₁, Or.inr (ext ?_)⟩
      simpa using hu
  · rintro ⟨p, rfl | rfl⟩
    · exact (twoPow p).isUnit
    · exact (twoPow p).isUnit.neg

/-- An element $d \in \mathbb{D}$ is a unit in `Dyadic` if and only if $|d.\mathrm{toRat}| = 2^p$
for some $p \in \mathbb{Z}$. -/
theorem isUnit_iff_exists_toRat_abs_eq_two_zpow {d : Dyadic} :
    IsUnit d ↔ ∃ p : ℤ, |d.toRat| = (2 : ℚ) ^ p := by
  rw [isUnit_iff_exists_eq_twoPow_or_neg]
  constructor
  · rintro ⟨p, rfl | rfl⟩
    · exact ⟨p, by rw [toRat_twoPow, abs_of_pos (zpow_pos (by norm_num) p)]⟩
    · exact ⟨p, by rw [toRat_neg, abs_neg, toRat_twoPow, abs_of_pos (zpow_pos (by norm_num) p)]⟩
  · rintro ⟨p, hp⟩
    rcases abs_cases d.toRat with ⟨habs, _⟩ | ⟨habs, _⟩
    · refine ⟨p, Or.inl (ext ?_)⟩
      rw [toRat_twoPow, ← hp, habs]
    · refine ⟨p, Or.inr (ext ?_)⟩
      rw [toRat_neg, toRat_twoPow, ← hp, habs, neg_neg]

/-- An element $d \in \mathbb{D}$ is a unit in `Dyadic` if and only if $|d.\mathrm{toReal}| = 2^p$
for some $p \in \mathbb{Z}$. -/
theorem isUnit_iff_exists_toReal_abs_eq_two_zpow {d : Dyadic} :
    IsUnit d ↔ ∃ p : ℤ, |d.toReal| = (2 : ℝ) ^ p := by
  rw [isUnit_iff_exists_toRat_abs_eq_two_zpow]
  refine exists_congr fun p ↦ ?_
  rw [toReal_def, ← Rat.cast_abs,
    show (2 : ℝ) ^ p = (((2 : ℚ) ^ p : ℚ) : ℝ) by push_cast; rfl, Rat.cast_inj]

/-- A strictly positive dyadic rational $d > 0$ is a unit in `Dyadic` if and only if
`d = twoPow p` for some $p \in \mathbb{Z}$. -/
theorem isUnit_of_pos_iff {d : Dyadic} (hd : 0 < d) :
    IsUnit d ↔ ∃ p : ℤ, d = twoPow p := by
  rw [isUnit_iff_exists_eq_twoPow_or_neg]
  refine exists_congr fun p ↦ ⟨?_, Or.inl⟩
  rintro (rfl | rfl)
  · rfl
  · exfalso
    have hpos : (0 : Dyadic) < twoPow p := twoPow_pos p
    linarith

/-- A strictly positive dyadic rational $d > 0$ is a unit in `Dyadic` if and only if
$d.\mathrm{toRat} = 2^p$ for some $p \in \mathbb{Z}$. -/
theorem isUnit_of_pos_iff_exists_toRat_eq_two_zpow {d : Dyadic} (hd : 0 < d) :
    IsUnit d ↔ ∃ p : ℤ, d.toRat = (2 : ℚ) ^ p := by
  rw [isUnit_of_pos_iff hd]
  refine exists_congr fun p ↦ ⟨fun h ↦ by simp [h], fun h ↦ ext (by rw [h, toRat_twoPow])⟩

/-- A square matrix over `Dyadic` is invertible in $M_\iota(\mathbb{D})$ if and only if
$|(\det M).\mathrm{toRat}| = 2^p$ for some $p \in \mathbb{Z}$. -/
theorem isUnit_matrix_iff_exists_toRat_abs_det_eq_two_zpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι Dyadic} :
    IsUnit M ↔ ∃ p : ℤ, |M.det.toRat| = (2 : ℚ) ^ p := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists_toRat_abs_eq_two_zpow]

/-- For integers $a, b \in \mathbb{Z}$ with $b$ odd, $(b : \mathbb{D}) \mid (a : \mathbb{D})$ in
`Dyadic` if and only if $b \mid a$ in $\mathbb{Z}$. -/
theorem dvd_intCast_iff_of_odd {a b : ℤ} (hb : Odd b) :
    ((b : Dyadic) ∣ (a : Dyadic)) ↔ b ∣ a := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨c, by push_cast [hc]; rfl⟩⟩
  rintro ⟨d, hd⟩
  obtain ⟨m, k, hmk⟩ := (range_toRat_eq_div_two_pow.subset ⟨d, rfl⟩ : _)
  have hint : a * (2 : ℤ) ^ k = b * m := by
    apply Int.cast_injective (α := ℚ)
    have hrat : (a : ℚ) = (b : ℚ) * ((m : ℚ) / (2 : ℚ) ^ k) := by
      simpa [hmk] using congr_arg toRat hd
    push_cast
    rw [hrat]
    field_simp [(by positivity : (2 : ℚ) ^ k ≠ 0)]
  refine Int.natAbs_dvd_natAbs.mp <|
    (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hb.natAbs.not_two_dvd_nat).dvd_of_dvd_mul_right
      (?_ : b.natAbs ∣ a.natAbs * 2 ^ k)
  simpa [Int.natAbs_mul, Int.natAbs_pow] using
    (Int.natAbs_dvd_natAbs.mpr (⟨m, hint⟩ : b ∣ a * (2 : ℤ) ^ k))

/-- For integers $a, b \in \mathbb{Z}$ with $b$ odd, $(a : \mathbb{Q}) / (b : \mathbb{Q})$ belongs
to `Set.range Dyadic.toRat` if and only if $b \mid a$ in $\mathbb{Z}$. -/
theorem div_mem_range_toRat_iff_dvd_of_odd {a b : ℤ} (hb : Odd b) :
    (a : ℚ) / (b : ℚ) ∈ Set.range Dyadic.toRat ↔ b ∣ a := by
  have hb_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hb)
  constructor
  · rintro ⟨d, hd⟩
    rw [← dvd_intCast_iff_of_odd hb]
    refine ⟨d, ext ?_⟩
    rw [toRat_intCast, toRat_mul, toRat_intCast, hd, mul_div_cancel₀ _ hb_ne]
  · rintro ⟨c, rfl⟩
    refine ⟨(c : Dyadic), ?_⟩
    rw [toRat_intCast, Int.cast_mul, mul_div_cancel_left₀ _ hb_ne]

/-- For integers $a, b \in \mathbb{Z}$ with $b$ odd, there exists $d \in \mathbb{D}$ with
$d.\mathrm{toRat} = (a : \mathbb{Q}) / (b : \mathbb{Q})$ if and only if $b \mid a$ in
$\mathbb{Z}$. -/
theorem exists_toRat_eq_div_iff_dvd_of_odd {a b : ℤ} (hb : Odd b) :
    (∃ d : Dyadic, d.toRat = (a : ℚ) / (b : ℚ)) ↔ b ∣ a :=
  div_mem_range_toRat_iff_dvd_of_odd hb

/-- For integers $a, b \in \mathbb{Z}$ with $b$ odd, the nonnegative greatest common divisor
`Int.gcd a b` is odd as an integer. -/
theorem odd_int_gcd_right {a b : ℤ} (hb : Odd b) :
    Odd (Int.gcd a b : ℤ) :=
  Odd.natCast (Odd.of_dvd_nat hb.natAbs (Int.ofNat_dvd_left.mp (Int.gcd_dvd_right a b)))

/-- Odd-part GCD invariance under powers of $2$: for $a, b \in \mathbb{Z}$ with $b$ odd and any
$k \in \mathbb{N}$, `Int.gcd (a * 2 ^ k) b = Int.gcd a b`. -/
theorem int_gcd_mul_two_pow_of_odd {a b : ℤ} (hb : Odd b) (k : ℕ) :
    Int.gcd (a * 2 ^ k) b = Int.gcd a b := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.gcd_eq_natAbs]
  exact Nat.Coprime.gcd_mul_right_cancel a.natAbs
    (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hb.natAbs.not_two_dvd_nat).symm

/-- Concrete benchmark: $2 \in \mathbb{D}$ is a unit in `Dyadic`. -/
theorem isUnit_two : IsUnit (2 : Dyadic) :=
  isUnit_of_invertible (2 : Dyadic)

/-- Every dyadic grid unit `Dyadic.step prec` is a unit in `Dyadic`. -/
theorem isUnit_step (prec : ℤ) : IsUnit (step prec) := by
  rw [step_eq_twoPow_neg]
  exact (twoPow (-prec)).isUnit

/-- Concrete benchmark: `Dyadic.step 3` ($1 / 8 \in \mathbb{D}$) is a unit in `Dyadic`. -/
theorem isUnit_step_three : IsUnit (step 3) :=
  isUnit_step 3

/-- Concrete negative benchmark: $3 \in \mathbb{D}$ is not a unit in `Dyadic`. -/
theorem not_isUnit_three : ¬ IsUnit (3 : Dyadic) := by
  intro h
  have hdvd : ((3 : ℤ) : Dyadic) ∣ ((1 : ℤ) : Dyadic) := by simpa using (h.dvd : (3 : Dyadic) ∣ 1)
  have hZ : (3 : ℤ) ∣ 1 := (dvd_intCast_iff_of_odd (by decide : Odd (3 : ℤ))).mp hdvd
  norm_num at hZ

/-- Concrete negative benchmark: $1 / 3 \in \mathbb{Q}$ does not lie in `Set.range Dyadic.toRat`. -/
theorem not_mem_range_toRat_one_div_three : (1 / 3 : ℚ) ∉ Set.range Dyadic.toRat := by
  intro hmem
  have hZ : (3 : ℤ) ∣ 1 :=
    (div_mem_range_toRat_iff_dvd_of_odd (a := 1) (b := 3) (by decide : Odd (3 : ℤ))).mp
      (by simpa using hmem)
  norm_num at hZ

end Dyadic
