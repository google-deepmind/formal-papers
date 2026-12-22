module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Intervals
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.NegOnePow
public import TauCeti.Algebra.Ring.Semireal

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Formally Real and Semireal Permanence, Lam's Level, and Graded Sign Characters

This module develops the structural hierarchy and permanence properties of formally real and
semireal rings across homomorphisms, products, opposite rings, subrings, polynomials, formal power
series, and matrix rings, introduces Lam's level invariant `Ring.level` (`Stufe`) with its exact
semireal and cyclic-ring evaluations, and establishes the universal `ℤ`-graded sign character into
central units together with noncommutative alternating telescoping sums.

## Main declarations

* `IsFormallyReal.instSubsingleton`, `not_isSemireal_of_subsingleton`, `isFormallyReal_punit`,
  `not_isSemireal_punit`, `isReduced_rat_prod_zmod_two`, `isSemireal_rat_prod_zmod_two`,
  `not_isFormallyReal_rat_prod_zmod_two`: hierarchy between `IsFormallyReal` and `IsSemireal`,
  trivial-ring sharpness, and the reduced commutative separation witness `ℚ × ZMod 2`.
* `RingEquiv.isSemireal_iff`, `RingEquiv.isFormallyReal_iff`, `Prod.instIsFormallyReal`,
  `Pi.instIsFormallyReal`, `isFormallyReal_mulOpposite_iff`, `MulOpposite.instIsFormallyReal`,
  `Subring.instIsFormallyReal`, `PowerSeries.instIsFormallyReal`, `Polynomial.instIsFormallyReal`,
  `Matrix.not_isFormallyReal`, `Matrix.eq_zero_of_sum_transpose_mul_self_eq_zero`: pullback and
  categorical/series permanence of semireality and formal reality, failure of `IsFormallyReal` on
  `Matrix I I R` for `|I| ≥ 2`, and trace positivity
  `∑ k ∈ s, (A k)ᵀ * A k = 0 → ∀ k ∈ s, A k = 0`.
* `Ring.level`, `Ring.level_def`, `Ring.one_le_level`, `Ring.level_ne_zero`,
  `Ring.level_eq_top_iff_isSemireal`, `Ring.level_le_iff`, `Ring.le_level_iff`,
  `Ring.level_le_of_ringHom`, `RingEquiv.level_eq`, `Ring.level_subsingleton`,
  `Ring.level_zmod_two`, `Ring.level_zmod_three`, `Ring.level_zmod_four`: Lam's level (`Stufe`)
  valued in `ℕ∞`, semireal characterization, antitone functoriality, and exact cyclic evaluations
  including `s(ℤ/4ℤ) = 3`.
* `TauCeti.commute_negOnePowCast`, `TauCeti.negOnePowCast_mem_center`, `map_negOnePowCast`,
  `Units.negOnePowHom`, `Subring.centerUnitsNegOnePowHom`, `Subring.centerNegOnePowCast`,
  `TauCeti.negOnePowCast_sum_of_ring`, `TauCeti.negOnePowCast_eq_prod_center`,
  `Int.negOnePow_mul_pred_div_two_eq_one_iff`, `TauCeti.sum_range_negOnePowCast_noncomm_telescope`,
  `Matrix.noncommTelescopeAlpha`, `Matrix.noncommTelescopeBeta`, `Matrix.noncommTelescopeGamma`,
  `Matrix.noncommTelescopeAlpha_mul_beta_ne`: universal `ℤ`-graded central unit sign homomorphisms,
  finite-sum multiplicativity over arbitrary associative rings, `4`-periodic triangular signs, and
  ordered noncommutative alternating telescoping sums with an explicit noncommuting `2 × 2` integer
  matrix witness.

## References

* Jakob Cimprič, *Semiprime and real submodules of arbitrary modules are intersections of prime
  and real prime submodules*, arXiv:2610.15869 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### Section 1: Hierarchy and strict separations of `IsFormallyReal` and `IsSemireal` -/

section HierarchyAndSeparations

namespace IsFormallyReal

/-- Every subsingleton additive commutative monoid with multiplication is vacuously formally real,
since it contains no nonzero elements. -/
instance instSubsingleton {R : Type*} [AddCommMonoid R] [Mul R] [Subsingleton R] :
    IsFormallyReal R where
  not_isSumNonzeroSq_zero h := by
    have hne : ∀ {x : R}, IsSumNonzeroSq x → False := by
      intro x hx
      induction hx with
      | sq ha => exact ha (Subsingleton.elim _ _)
      | sq_add ha _ _ => exact ha (Subsingleton.elim _ _)
    exact hne h

end IsFormallyReal

/-- No subsingleton structure with zero, one, addition, and multiplication is semireal, since
`1 + 0 = 0` expresses `0` as `1` plus the empty sum of squares `0`. -/
theorem not_isSemireal_of_subsingleton {R : Type*} [AddZeroClass R] [Mul R] [One R]
    [Subsingleton R] : ¬ IsSemireal R :=
  fun _ ↦ IsSumSq.one_add_ne_zero (R := R) IsSumSq.zero (Subsingleton.elim _ _)

/-- Trivial-ring sharpness witness on `PUnit`: `PUnit` is formally real, showing that `[Nontrivial]`
cannot be omitted in `instIsSemirealOfNontrivialOfIsFormallyReal`. -/
theorem isFormallyReal_punit : IsFormallyReal PUnit :=
  inferInstance

/-- Trivial-ring sharpness witness on `PUnit`: `PUnit` is not semireal. -/
theorem not_isSemireal_punit : ¬ IsSemireal PUnit :=
  not_isSemireal_of_subsingleton

/-- Semireality is invariant under ring equivalences. -/
theorem RingEquiv.isSemireal_iff {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (e : A ≃+* B) : IsSemireal A ↔ IsSemireal B :=
  ⟨fun _ ↦ IsSemireal.of_ringHom e.symm, fun _ ↦ IsSemireal.of_ringHom e⟩

/-- The nontrivial commutative product ring `ℚ × ZMod 2` is reduced. -/
theorem isReduced_rat_prod_zmod_two : IsReduced (ℚ × ZMod 2) :=
  inferInstance

/-- The nontrivial reduced commutative ring `ℚ × ZMod 2` is semireal, via projection onto `ℚ`. -/
theorem isSemireal_rat_prod_zmod_two : IsSemireal (ℚ × ZMod 2) :=
  IsSemireal.of_ringHom (RingHom.fst ℚ (ZMod 2))

/-- The nontrivial reduced semireal commutative ring `ℚ × ZMod 2` is not formally real, because
`(0, 1) ≠ 0` satisfies `(0, 1)^2 + (0, 1)^2 = (0, 0)`. -/
theorem not_isFormallyReal_rat_prod_zmod_two : ¬ IsFormallyReal (ℚ × ZMod 2) := by
  intro hfr
  let u : ℚ × ZMod 2 := (0, 1)
  have hu : u ≠ 0 := by
    intro h0
    have h2 : (1 : ZMod 2) = 0 := congrArg Prod.snd h0
    exact one_ne_zero h2
  have hsum : IsSumNonzeroSq (u * u + u * u) :=
    IsSumNonzeroSq.sq_add hu (IsSumNonzeroSq.sq hu)
  have hzero : u * u + u * u = 0 := by
    ext
    · simp [u]
    · decide
  rw [hzero] at hsum
  exact hfr.not_isSumNonzeroSq_zero hsum

/-- Combined separation witness: `ℚ × ZMod 2` is nontrivial, reduced, and semireal, yet not
formally real. -/
theorem exists_nontrivial_isReduced_isSemireal_not_isFormallyReal :
    Nontrivial (ℚ × ZMod 2) ∧ IsReduced (ℚ × ZMod 2) ∧
      IsSemireal (ℚ × ZMod 2) ∧ ¬ IsFormallyReal (ℚ × ZMod 2) :=
  ⟨inferInstance, isReduced_rat_prod_zmod_two, isSemireal_rat_prod_zmod_two,
    not_isFormallyReal_rat_prod_zmod_two⟩

end HierarchyAndSeparations

/-! ### Section 2: Categorical, polynomial, and power-series permanence & matrix positivity -/

section PermanenceAndMatrices

/-- Formal reality is invariant under ring equivalences. -/
theorem RingEquiv.isFormallyReal_iff {A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] (e : A ≃+* B) : IsFormallyReal A ↔ IsFormallyReal B :=
  ⟨fun _ ↦ IsFormallyReal.of_injective e.symm e.symm.injective,
    fun _ ↦ IsFormallyReal.of_injective e e.injective⟩

private lemma isSumSq_fst {R S : Type*} [AddZeroClass R] [Mul R] [AddZeroClass S] [Mul S]
    {x : R × S} (hx : IsSumSq x) : IsSumSq x.1 := by
  induction hx with
  | zero => exact IsSumSq.zero
  | sq_add a _ ih => exact IsSumSq.sq_add a.1 ih

private lemma isSumSq_snd {R S : Type*} [AddZeroClass R] [Mul R] [AddZeroClass S] [Mul S]
    {x : R × S} (hx : IsSumSq x) : IsSumSq x.2 := by
  induction hx with
  | zero => exact IsSumSq.zero
  | sq_add a _ ih => exact IsSumSq.sq_add a.2 ih

namespace Prod

/-- Binary products of formally real non-unital, non-associative semirings are formally real. -/
instance instIsFormallyReal {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] [IsFormallyReal R] [IsFormallyReal S] :
    IsFormallyReal (R × S) :=
  IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs has ↦ by
    ext
    · exact IsFormallyReal.eq_zero_of_mul_self_eq_zero
        (IsFormallyReal.eq_zero_of_add_right (.mul_self a.1) (isSumSq_fst hs)
          (congrArg Prod.fst has))
    · exact IsFormallyReal.eq_zero_of_mul_self_eq_zero
        (IsFormallyReal.eq_zero_of_add_right (.mul_self a.2) (isSumSq_snd hs)
          (congrArg Prod.snd has))

end Prod

private lemma isSumSq_pi_apply {ι : Type*} {R : ι → Type*} [∀ i, AddZeroClass (R i)]
    [∀ i, Mul (R i)] {s : ∀ i, R i} (hs : IsSumSq s) (i : ι) : IsSumSq (s i) := by
  induction hs with
  | zero => exact IsSumSq.zero
  | sq_add a _ ih => exact IsSumSq.sq_add (a i) ih

namespace Pi

/-- Arbitrary indexed products of formally real non-unital, non-associative semirings are formally
real. -/
instance instIsFormallyReal {ι : Type*} {R : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (R i)]
    [∀ i, IsFormallyReal (R i)] : IsFormallyReal (∀ i, R i) :=
  IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs has ↦ by
    funext i
    exact IsFormallyReal.eq_zero_of_mul_self_eq_zero
      (IsFormallyReal.eq_zero_of_add_right (.mul_self (a i)) (isSumSq_pi_apply hs i)
        (congrFun has i))

end Pi

/-- The opposite ring `Rᵐᵒᵖ` is formally real if and only if `R` is formally real, since `x * x` in
`Rᵐᵒᵖ` coincides with `MulOpposite.op (MulOpposite.unop x * MulOpposite.unop x)`. -/
@[simp]
theorem isFormallyReal_mulOpposite_iff {R : Type*} [AddCommMonoid R] [Mul R] :
    IsFormallyReal Rᵐᵒᵖ ↔ IsFormallyReal R := by
  have hop : ∀ {x : Rᵐᵒᵖ}, IsSumNonzeroSq x → IsSumNonzeroSq (MulOpposite.unop x) := by
    intro x hx
    induction hx with
    | @sq a ha =>
      exact IsSumNonzeroSq.sq fun h0 ↦ ha (MulOpposite.unop_injective h0)
    | @sq_add a _ ha _ ih =>
      exact IsSumNonzeroSq.sq_add (fun h0 ↦ ha (MulOpposite.unop_injective h0)) ih
  have hunop : ∀ {x : R}, IsSumNonzeroSq x → IsSumNonzeroSq (MulOpposite.op x) := by
    intro x hx
    induction hx with
    | @sq a ha =>
      exact IsSumNonzeroSq.sq fun h0 ↦ ha (MulOpposite.op_injective h0)
    | @sq_add a _ ha _ ih =>
      exact IsSumNonzeroSq.sq_add (fun h0 ↦ ha (MulOpposite.op_injective h0)) ih
  exact ⟨fun h ↦ ⟨fun h0 ↦ h.not_isSumNonzeroSq_zero (hunop h0)⟩,
    fun h ↦ ⟨fun h0 ↦ h.not_isSumNonzeroSq_zero (hop h0)⟩⟩

namespace MulOpposite

/-- If `R` is formally real, then its multiplicative opposite `Rᵐᵒᵖ` is formally real. -/
instance instIsFormallyReal {R : Type*} [AddCommMonoid R] [Mul R] [IsFormallyReal R] :
    IsFormallyReal Rᵐᵒᵖ :=
  isFormallyReal_mulOpposite_iff.mpr inferInstance

end MulOpposite

namespace Subring

/-- Every subring `S` of a formally real ring `R` is formally real. -/
instance instIsFormallyReal {R : Type*} [Ring R] [IsFormallyReal R] (S : Subring R) :
    IsFormallyReal S :=
  IsFormallyReal.of_injective S.subtype S.subtype_injective

end Subring

private lemma exists_fin_succ_of_isSumNonzeroSq {R : Type*} [NonUnitalNonAssocSemiring R] {s : R}
    (hs : IsSumNonzeroSq s) :
    ∃ (n : ℕ) (f : Fin (n + 1) → R), (∀ i, f i ≠ 0) ∧ ∑ i, f i * f i = s := by
  induction hs with
  | @sq a ha =>
    exact ⟨0, fun _ ↦ a, fun _ ↦ ha, by simp⟩
  | @sq_add a _ ha _ ih =>
    obtain ⟨n, f, hf_nz, rfl⟩ := ih
    refine ⟨n + 1, Fin.cons a f, Fin.cases ha hf_nz, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

namespace PowerSeries

/-- If `R` is a formally real semiring, then the formal power series semiring `PowerSeries R`
(`R⟦X⟧`) is formally real: extracting the coefficient of `X ^ (2 * d)` at the minimum order `d` of
a nonempty tuple of nonzero power series reduces vanishing of `∑ i, f i * f i` to `R`. -/
instance instIsFormallyReal {R : Type*} [Semiring R] [IsFormallyReal R] :
    IsFormallyReal (PowerSeries R) where
  not_isSumNonzeroSq_zero h0 := by
    obtain ⟨n, f, hf_nz, hf_sum⟩ := exists_fin_succ_of_isSumNonzeroSq h0
    let e : ℕ∞ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (f i).order
    have he_le : ∀ i, e ≤ (f i).order :=
      fun i ↦ Finset.inf'_le (fun j ↦ (f j).order) (Finset.mem_univ i)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ (f i).order
    have hi₀_e : e = (f i₀).order := hi₀
    have he_ne_top : e ≠ ⊤ := by
      rw [hi₀_e]
      exact PowerSeries.order_eq_top.not.mpr (hf_nz i₀)
    let d : ℕ := e.toNat
    have hd_coe : (d : ℕ∞) = e := ENat.natCast_toNat he_ne_top
    have hcoeff_sq : ∀ i, PowerSeries.coeff (2 * d) (f i * f i) =
        PowerSeries.coeff d (f i) * PowerSeries.coeff d (f i) := by
      intro i
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d, d)]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        by_cases h1 : p.1 < d
        · have hlt1 : (p.1 : ℕ∞) < (f i).order :=
            lt_of_lt_of_le (hd_coe ▸ Nat.cast_lt.mpr h1) (he_le i)
          rw [PowerSeries.coeff_of_lt_order p.1 hlt1, zero_mul]
        · have h2 : p.2 < d := by
            by_cases h1_eq : p.1 = d
            · exfalso
              apply hne
              ext
              · exact h1_eq
              · omega
            · omega
          have hlt2 : (p.2 : ℕ∞) < (f i).order :=
            lt_of_lt_of_le (hd_coe ▸ Nat.cast_lt.mpr h2) (he_le i)
          rw [PowerSeries.coeff_of_lt_order p.2 hlt2, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (two_mul d).symm) hnot
    have hsum_coeff : ∑ i, PowerSeries.coeff d (f i) * PowerSeries.coeff d (f i) = 0 := by
      have hmap := congrArg (PowerSeries.coeff (2 * d)) hf_sum
      simp only [map_sum, map_zero, hcoeff_sq] at hmap
      exact hmap
    have hci₀ : PowerSeries.coeff d (f i₀) ≠ 0 := by
      have hd_eq : d = (f i₀).order.toNat := congrArg ENat.toNat hi₀_e
      rw [hd_eq]
      exact PowerSeries.coeff_order (hf_nz i₀)
    have hsplit : PowerSeries.coeff d (f i₀) * PowerSeries.coeff d (f i₀) +
        ∑ i ∈ Finset.univ.erase i₀, PowerSeries.coeff d (f i) * PowerSeries.coeff d (f i) = 0 := by
      classical
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
        (fun i ↦ PowerSeries.coeff d (f i) * PowerSeries.coeff d (f i)) (Finset.mem_univ i₀)
      exact h1.trans hsum_coeff
    have hsq0 : PowerSeries.coeff d (f i₀) * PowerSeries.coeff d (f i₀) = 0 := by
      classical
      exact IsFormallyReal.eq_zero_of_add_right (.mul_self _) (IsSumSq.sum_mul_self _ _) hsplit
    exact hci₀ (IsFormallyReal.eq_zero_of_mul_self_eq_zero hsq0)

end PowerSeries

namespace Polynomial

/-- If `R` is a formally real semiring, then the polynomial semiring `R[X]` is formally real, via
the canonical injective ring homomorphism `R[X] →+* PowerSeries R`. -/
instance instIsFormallyReal {R : Type*} [Semiring R] [IsFormallyReal R] :
    IsFormallyReal R[X] :=
  IsFormallyReal.of_injective Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective R)

end Polynomial

/-- Over any nontrivial ring `R` and any finite index type `I` with `2 ≤ Fintype.card I`, the
matrix ring `Matrix I I R` is never formally real, because an off-diagonal elementary matrix
`E_{i j}` (`i ≠ j`) is nonzero with square zero. -/
theorem Matrix.not_isFormallyReal {I R : Type*} [Fintype I] (hI : 2 ≤ Fintype.card I)
    [NonAssocRing R] [Nontrivial R] : ¬ IsFormallyReal (Matrix I I R) := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by decide : 1 < 2) hI)
  intro hfr
  let E : Matrix I I R := Matrix.single i j 1
  have hE_ne : E ≠ 0 := by
    intro h0
    have h10 : E i j = 0 := congrFun (congrFun h0 i) j
    simp [E] at h10
  have hE_sq : E * E = 0 := by
    simp [E, hij.symm]
  exact hfr.not_isSumNonzeroSq_zero (hE_sq ▸ IsSumNonzeroSq.sq hE_ne)

/-- Trace positivity for matrices over a commutative formally real ring: if a finite sum of
Gram products `∑ k ∈ s, (A k)ᵀ * A k` vanishes in `Matrix I I R`, then `A k = 0` for every
`k ∈ s`. -/
theorem Matrix.eq_zero_of_sum_transpose_mul_self_eq_zero {I κ R : Type*} [Fintype I]
    [CommSemiring R] [IsFormallyReal R] {s : Finset κ} {A : κ → Matrix I I R}
    (h : ∑ k ∈ s, (A k)ᵀ * A k = 0) : ∀ k ∈ s, A k = 0 := by
  classical
  intro k hk
  ext r i
  have hdiag : (∑ m ∈ s, (A m)ᵀ * A m) i i = 0 := by rw [h]; rfl
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply] at hdiag
  have hsum_k : (∑ m : I, A k m i * A k m i) +
      ∑ m ∈ s.erase k, ∑ l : I, A m l i * A m l i = 0 := by
    have h1 := Finset.add_sum_erase s (fun m ↦ ∑ l : I, A m l i * A m l i) hk
    exact h1.trans hdiag
  have hk_sum_zero : ∑ m : I, A k m i * A k m i = 0 :=
    IsFormallyReal.eq_zero_of_add_right (IsSumSq.sum_mul_self _ _)
      (IsSumSq.sum fun _ _ ↦ IsSumSq.sum_mul_self _ _) hsum_k
  have hr_split : A k r i * A k r i +
      ∑ m ∈ (Finset.univ : Finset I).erase r, A k m i * A k m i = 0 := by
    have h2 := Finset.add_sum_erase (Finset.univ : Finset I) (fun m ↦ A k m i * A k m i)
      (Finset.mem_univ r)
    exact h2.trans hk_sum_zero
  have hsq0 : A k r i * A k r i = 0 :=
    IsFormallyReal.eq_zero_of_add_right (.mul_self _) (IsSumSq.sum_mul_self _ _) hr_split
  exact IsFormallyReal.eq_zero_of_mul_self_eq_zero hsq0

end PermanenceAndMatrices

/-! ### Section 3: Lam's level (`Ring.level`) and exact cyclic evaluations -/

section RingLevel

/-- **Lam's level** (or *Stufe*) `s(R) ∈ ℕ∞` of a unital (possibly non-associative) ring `R`: the
least positive integer `n ≥ 1` such that `-1` is a sum of `n` squares `∑ i : Fin n, f i * f i = -1`
in `R`, or `⊤` if no such `n ≥ 1` exists (since `sInf ∅ = ⊤` in `ℕ∞`). -/
noncomputable def Ring.level (R : Type*) [NonAssocRing R] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ ∃ f : Fin n → R, ∑ i, f i * f i = -1})

/-- Explicit definitional formula for `Ring.level R`. -/
theorem Ring.level_def (R : Type*) [NonAssocRing R] :
    Ring.level R =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ ∃ f : Fin n → R, ∑ i, f i * f i = -1}) :=
  rfl

/-- Lam's level satisfies `1 ≤ Ring.level R` unconditionally for every ring `R`. -/
theorem Ring.one_le_level (R : Type*) [NonAssocRing R] : 1 ≤ Ring.level R := by
  rw [Ring.level_def]
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn, -⟩, rfl⟩
  exact Nat.one_le_cast.mpr hn

/-- `Ring.level R` is never `0`. -/
@[simp]
theorem Ring.level_ne_zero (R : Type*) [NonAssocRing R] : Ring.level R ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (Ring.one_le_level R))

/-- Upper bound witness rule: if `1 ≤ n` and `∑ i : Fin n, f i * f i = -1`, then
`Ring.level R ≤ n`. -/
theorem Ring.level_le_of_sum_eq_neg_one {R : Type*} [NonAssocRing R] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → R) (hf : ∑ i, f i * f i = -1) : Ring.level R ≤ n :=
  sInf_le ⟨n, ⟨hn, f, hf⟩, rfl⟩

private lemma isSumSq_iff_exists_fin_sum {R : Type*} [NonAssocSemiring R] {s : R} :
    IsSumSq s ↔ ∃ (n : ℕ) (f : Fin n → R), ∑ i, f i * f i = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨n, f, hf⟩ ↦ hf ▸ IsSumSq.sum_mul_self Finset.univ f⟩
  induction hs with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a _ _ ih =>
    obtain ⟨n, f, rfl⟩ := ih
    refine ⟨n + 1, Fin.cons a f, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- `Ring.level R = ⊤` if and only if `R` is semireal (`IsSemireal R`). -/
@[simp, grind =]
theorem Ring.level_eq_top_iff_isSemireal {R : Type*} [NonAssocRing R] :
    Ring.level R = ⊤ ↔ IsSemireal R := by
  rw [Ring.level_def, sInf_eq_top, isSemireal_iff_not_isSumSq_neg_one, isSumSq_iff_exists_fin_sum]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun h ⟨n, f, hf⟩ ↦ ?_, fun h x n _ f hf _ ↦ False.elim (h ⟨n, f, hf⟩)⟩
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hf
    have h0 : ∑ _i : Fin 1, (0 : R) * 0 = -1 := by simp [← hf]
    exact ENat.natCast_ne_top 1 (h 1 1 le_rfl (fun _ ↦ 0) h0 rfl)
  | succ m =>
    exact ENat.natCast_ne_top (m + 1)
      (h (m + 1) (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) f hf rfl)

/-- For a natural number `m : ℕ`, `Ring.level R ≤ m` holds if and only if there exist `1 ≤ n ≤ m`
and `f : Fin n → R` with `∑ i, f i * f i = -1` (equivalently, when `1 ≤ m`, padding by zeros gives
`g : Fin m → R` with `∑ i, g i * g i = -1`). -/
theorem Ring.level_le_iff {R : Type*} [NonAssocRing R] {m : ℕ} :
    Ring.level R ≤ m ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∃ f : Fin n → R, ∑ i, f i * f i = -1 := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, hnm, f, hf⟩ ↦
    (Ring.level_le_of_sum_eq_neg_one hn f hf).trans (Nat.cast_le.mpr hnm)⟩
  have hne : ((Nat.cast : ℕ → ℕ∞) ''
      {n : ℕ | 1 ≤ n ∧ ∃ f : Fin n → R, ∑ i, f i * f i = -1}).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    rw [Ring.level_def, hemp, sInf_empty, top_le_iff] at h
    exact ENat.natCast_ne_top m h
  have hmem := csInf_mem hne
  rw [← Ring.level_def] at hmem
  rcases hmem with ⟨n, ⟨hn, f, hf⟩, hneq⟩
  rw [← hneq] at h
  exact ⟨n, hn, Nat.cast_le.mp h, f, hf⟩

/-- Lower bound characterization of `Ring.level`: `(m : ℕ∞) ≤ Ring.level R` iff `-1` is not a sum
of `n` squares in `R` for any `1 ≤ n < m`. -/
theorem Ring.le_level_iff {R : Type*} [NonAssocRing R] {m : ℕ} :
    (m : ℕ∞) ≤ Ring.level R ↔
      ∀ n : ℕ, 1 ≤ n → n < m → ∀ f : Fin n → R, ∑ i, f i * f i ≠ -1 := by
  rw [Ring.level_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun h n hn hnm f hf ↦ ?_, fun h x n hn f hf hx ↦ ?_⟩
  · have hle := h (n : ℕ∞) n hn f hf rfl
    exact absurd (Nat.cast_le.mp hle) (not_le.mpr hnm)
  · subst hx
    by_contra hlt
    rw [not_le, Nat.cast_lt] at hlt
    exact h n hn hlt f hf

/-- Antitone functoriality of `Ring.level`: every unital ring homomorphism `f : R → S` satisfies
`Ring.level S ≤ Ring.level R`. -/
theorem Ring.level_le_of_ringHom {R S F : Type*} [NonAssocRing R] [NonAssocRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) : Ring.level S ≤ Ring.level R := by
  rw [Ring.level_def]
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn, g, hg⟩, rfl⟩
  refine Ring.level_le_of_sum_eq_neg_one hn (fun i ↦ f (g i)) ?_
  have hmap := congrArg f hg
  simpa only [map_sum, map_mul, map_neg, map_one] using hmap

/-- Ring isomorphisms preserve Lam's level `Ring.level`. -/
theorem RingEquiv.level_eq {R S : Type*} [NonAssocRing R] [NonAssocRing S] (e : R ≃+* S) :
    Ring.level R = Ring.level S :=
  le_antisymm (Ring.level_le_of_ringHom e.symm) (Ring.level_le_of_ringHom e)

/-- On any subsingleton ring `R`, `Ring.level R = 1` since `(0 : R) * 0 = -1` expresses `-1` as a
sum of `1` square while Definition `Ring.level` restricts to `n ≥ 1`. -/
@[simp]
theorem Ring.level_subsingleton (R : Type*) [NonAssocRing R] [Subsingleton R] :
    Ring.level R = 1 :=
  le_antisymm
    (Ring.level_le_of_sum_eq_neg_one le_rfl (fun _ ↦ 0) (Subsingleton.elim _ _))
    (Ring.one_le_level R)

/-- Exact level of `ZMod 2`: `s(ℤ/2ℤ) = 1`, witnessed by `1^2 = 1 = -1`. -/
@[simp]
theorem Ring.level_zmod_two : Ring.level (ZMod 2) = 1 :=
  le_antisymm
    (Ring.level_le_of_sum_eq_neg_one le_rfl (fun _ ↦ 1) (by decide))
    (Ring.one_le_level (ZMod 2))

/-- Exact level of `ZMod 3`: `s(ℤ/3ℤ) = 2`, witnessed by `1^2 + 1^2 = 2 = -1` and exclusion of `-1`
from squares in `ℤ/3ℤ`. -/
@[simp]
theorem Ring.level_zmod_three : Ring.level (ZMod 3) = 2 := by
  refine le_antisymm ?_ ?_
  · exact Ring.level_le_of_sum_eq_neg_one (by decide) (fun _ ↦ 1) (by decide)
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.le_level_iff]
    intro n hn hlt f
    have hn1 : n = 1 := by omega
    subst hn1
    revert f
    decide

/-- Exact level of `ZMod 4`: `s(ℤ/4ℤ) = 3`, exhibiting a commutative ring whose level is finite and
not a power of `2` (contrasting with Pfister's theorem for fields). -/
@[simp]
theorem Ring.level_zmod_four : Ring.level (ZMod 4) = 3 := by
  refine le_antisymm ?_ ?_
  · exact Ring.level_le_of_sum_eq_neg_one (by decide) (fun _ ↦ 1) (by decide)
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.le_level_iff]
    intro n hn hlt f
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl <;> revert f <;> decide

end RingLevel

/-! ### Section 4: Universal `ℤ`-graded sign character & noncommutative alternating telescoping -/

section SignCharacterAndTelescope

/-- In any associative unital ring `R`, `TauCeti.negOnePowCast R e` commutes with every element of
`R`. -/
theorem TauCeti.commute_negOnePowCast (R : Type*) [Ring R] (e : ℤ) (r : R) :
    Commute (TauCeti.negOnePowCast R e) r := by
  rw [TauCeti.negOnePowCast_eq_intCast]
  exact Int.cast_commute (e.negOnePow : ℤ) r

/-- For every `e : ℤ`, `TauCeti.negOnePowCast R e` belongs to the center `Subring.center R` of any
unital associative ring `R`. -/
theorem TauCeti.negOnePowCast_mem_center (R : Type*) [Ring R] (e : ℤ) :
    TauCeti.negOnePowCast R e ∈ Subring.center R :=
  Subring.mem_center_iff.mpr fun r ↦ (TauCeti.commute_negOnePowCast R e r).symm.eq

/-- Every unital ring homomorphism preserves `TauCeti.negOnePowCast`. -/
@[simp, grind =]
theorem map_negOnePowCast {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (e : ℤ) :
    f (TauCeti.negOnePowCast R e) = TauCeti.negOnePowCast S e := by
  rw [TauCeti.negOnePowCast_eq_intCast, TauCeti.negOnePowCast_eq_intCast, map_intCast]

/-- The central sign element `((-1)^e, mem_center) ∈ Subring.center R` in a unital associative ring
`R`. -/
def Subring.centerNegOnePowCast (R : Type*) [Ring R] (e : ℤ) : Subring.center R :=
  ⟨TauCeti.negOnePowCast R e, TauCeti.negOnePowCast_mem_center R e⟩

/-- Explicit definitional formula for `Subring.centerNegOnePowCast`. -/
theorem Subring.centerNegOnePowCast_def (R : Type*) [Ring R] (e : ℤ) :
    Subring.centerNegOnePowCast R e =
      ⟨TauCeti.negOnePowCast R e, TauCeti.negOnePowCast_mem_center R e⟩ :=
  rfl

/-- Coercing `Subring.centerNegOnePowCast R e` to `R` yields `TauCeti.negOnePowCast R e`. -/
@[simp, grind =]
theorem Subring.coe_centerNegOnePowCast (R : Type*) [Ring R] (e : ℤ) :
    (Subring.centerNegOnePowCast R e : R) = TauCeti.negOnePowCast R e :=
  rfl

/-- `Subring.centerNegOnePowCast R e` coincides with `TauCeti.negOnePowCast (Subring.center R) e` in
the commutative ring `Subring.center R`. -/
theorem Subring.centerNegOnePowCast_eq_negOnePowCast (R : Type*) [Ring R] (e : ℤ) :
    Subring.centerNegOnePowCast R e = TauCeti.negOnePowCast (Subring.center R) e := by
  apply Subtype.ext
  rw [Subring.coe_centerNegOnePowCast]
  exact (map_negOnePowCast (Subring.center R).subtype e).symm

/-- Bundled group homomorphism `Multiplicative ℤ →* Rˣ` sending `Multiplicative.ofAdd e` to the
involutive central unit `TauCeti.negOnePowCast R e`. -/
def Units.negOnePowHom (R : Type*) [Ring R] : Multiplicative ℤ →* Rˣ where
  toFun e :=
    { val := TauCeti.negOnePowCast R e.toAdd
      inv := TauCeti.negOnePowCast R e.toAdd
      val_inv := TauCeti.negOnePowCast_mul_self e.toAdd
      inv_val := TauCeti.negOnePowCast_mul_self e.toAdd }
  map_one' := Units.ext TauCeti.negOnePowCast_zero
  map_mul' a b := Units.ext (TauCeti.negOnePowCast_add a.toAdd b.toAdd)

/-- Explicit definitional formula for `Units.negOnePowHom R e`. -/
theorem Units.negOnePowHom_def (R : Type*) [Ring R] (e : Multiplicative ℤ) :
    Units.negOnePowHom R e =
      ⟨TauCeti.negOnePowCast R e.toAdd, TauCeti.negOnePowCast R e.toAdd,
        TauCeti.negOnePowCast_mul_self e.toAdd, TauCeti.negOnePowCast_mul_self e.toAdd⟩ :=
  rfl

/-- Coercing `Units.negOnePowHom R e` to `R` yields `TauCeti.negOnePowCast R e.toAdd`. -/
@[simp, grind =]
theorem Units.val_negOnePowHom_apply (R : Type*) [Ring R] (e : Multiplicative ℤ) :
    ((Units.negOnePowHom R e : Rˣ) : R) = TauCeti.negOnePowCast R e.toAdd :=
  rfl

/-- Coercing the inverse `(Units.negOnePowHom R e)⁻¹` to `R` yields
`TauCeti.negOnePowCast R e.toAdd`. -/
@[simp, grind =]
theorem Units.val_inv_negOnePowHom_apply (R : Type*) [Ring R] (e : Multiplicative ℤ) :
    (((Units.negOnePowHom R e)⁻¹ : Rˣ) : R) = TauCeti.negOnePowCast R e.toAdd :=
  rfl

/-- Every value of `Units.negOnePowHom R` is involutive (`u * u = 1` in `Rˣ`). -/
@[simp]
theorem Units.negOnePowHom_mul_self (R : Type*) [Ring R] (e : Multiplicative ℤ) :
    Units.negOnePowHom R e * Units.negOnePowHom R e = 1 :=
  Units.ext (TauCeti.negOnePowCast_mul_self e.toAdd)

/-- Functoriality of `Units.negOnePowHom` along unital ring homomorphisms `f : R →+* S`. -/
@[simp]
theorem Units.map_negOnePowHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (e : Multiplicative ℤ) :
    Units.map (f : R →* S) (Units.negOnePowHom R e) = Units.negOnePowHom S e :=
  Units.ext (map_negOnePowCast f e.toAdd)

/-- Bundled group homomorphism `Multiplicative ℤ →* (Subring.center R)ˣ` landing in the unit group
of the center `Z(R)` of an arbitrary associative ring `R`. -/
def Subring.centerUnitsNegOnePowHom (R : Type*) [Ring R] :
    Multiplicative ℤ →* (Subring.center R)ˣ where
  toFun e :=
    { val := Subring.centerNegOnePowCast R e.toAdd
      inv := Subring.centerNegOnePowCast R e.toAdd
      val_inv := Subtype.ext (TauCeti.negOnePowCast_mul_self e.toAdd)
      inv_val := Subtype.ext (TauCeti.negOnePowCast_mul_self e.toAdd) }
  map_one' := Units.ext (Subtype.ext TauCeti.negOnePowCast_zero)
  map_mul' a b := Units.ext (Subtype.ext (TauCeti.negOnePowCast_add a.toAdd b.toAdd))

/-- Explicit definitional formula for `Subring.centerUnitsNegOnePowHom R e`. -/
theorem Subring.centerUnitsNegOnePowHom_def (R : Type*) [Ring R] (e : Multiplicative ℤ) :
    Subring.centerUnitsNegOnePowHom R e =
      ⟨Subring.centerNegOnePowCast R e.toAdd, Subring.centerNegOnePowCast R e.toAdd,
        Subtype.ext (TauCeti.negOnePowCast_mul_self e.toAdd),
        Subtype.ext (TauCeti.negOnePowCast_mul_self e.toAdd)⟩ :=
  rfl

/-- Coercing `Subring.centerUnitsNegOnePowHom R e` to `Z(R)` yields `centerNegOnePowCast`. -/
@[simp, grind =]
theorem Subring.val_centerUnitsNegOnePowHom_apply (R : Type*) [Ring R] (e : Multiplicative ℤ) :
    ((Subring.centerUnitsNegOnePowHom R e : (Subring.center R)ˣ) : Subring.center R) =
      Subring.centerNegOnePowCast R e.toAdd :=
  rfl

/-- Pushing `Subring.centerUnitsNegOnePowHom R` along the inclusion `Subring.center R →+* R`
recovers `Units.negOnePowHom R`. -/
@[simp]
theorem Subring.map_subtype_centerUnitsNegOnePowHom (R : Type*) [Ring R] :
    (Units.map ((Subring.center R).subtype : Subring.center R →* R)).comp
        (Subring.centerUnitsNegOnePowHom R) =
      Units.negOnePowHom R := by
  ext
  rfl

/-- Pairwise commutativity certificate for `fun i ↦ TauCeti.negOnePowCast R (f i)` over any
`Finset` in an arbitrary associative ring `R`. -/
theorem TauCeti.pairwise_commute_negOnePowCast {R ι : Type*} [Ring R] (s : Finset ι)
    (f : ι → ℤ) :
    (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ TauCeti.negOnePowCast R (f i)) :=
  fun i _ _ _ _ ↦ TauCeti.commute_negOnePowCast R (f i) _

/-- Finite-sum multiplicativity of `TauCeti.negOnePowCast` over an **arbitrary** associative unital
ring `R` (lifting `TauCeti.negOnePowCast_sum`'s `[CommRing R]` hypothesis via centrality and
`Finset.noncommProd`). -/
theorem TauCeti.negOnePowCast_sum_of_ring {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → ℤ) :
    TauCeti.negOnePowCast R (∑ i ∈ s, f i) =
      s.noncommProd (fun i ↦ TauCeti.negOnePowCast R (f i))
        (TauCeti.pairwise_commute_negOnePowCast s f) := by
  induction s using Finset.cons_induction with
  | empty => exact TauCeti.negOnePowCast_zero
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.noncommProd_cons, TauCeti.negOnePowCast_add, ih]

/-- Commutative-product form of finite-sum multiplicativity in `Subring.center R`: over any
associative ring `R`, `TauCeti.negOnePowCast R (∑ i ∈ s, f i)` equals the coercion of the ordinary
commutative `Finset.prod` of `Subring.centerNegOnePowCast R (f i)` in `Z(R)`. -/
theorem TauCeti.negOnePowCast_eq_prod_center {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → ℤ) :
    TauCeti.negOnePowCast R (∑ i ∈ s, f i) =
      ((∏ i ∈ s, Subring.centerNegOnePowCast R (f i) : Subring.center R) : R) := by
  simp only [Subring.centerNegOnePowCast_eq_negOnePowCast, ← TauCeti.negOnePowCast_sum]
  exact (map_negOnePowCast (Subring.center R).subtype (∑ i ∈ s, f i)).symm

/-- `4`-periodic triangular sign formula: for every integer `k ∈ ℤ` (positive, zero, or negative),
`(-1) ^ (k * (k - 1) / 2) = 1` in `ℤˣ` if and only if `k % 4 = 0 ∨ k % 4 = 1`. -/
theorem Int.negOnePow_mul_pred_div_two_eq_one_iff (k : ℤ) :
    (k * (k - 1) / 2).negOnePow = 1 ↔ k % 4 = 0 ∨ k % 4 = 1 := by
  rw [Int.negOnePow_eq_one_iff]
  have hdiv : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  have hr0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have hr4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have hrcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hrcases with hr | hr | hr | hr
  · have hmul : k * (k - 1) = (2 * (k / 4) * (4 * (k / 4) - 1)) * 2 := by
      calc k * (k - 1) = (4 * (k / 4) + k % 4) * ((4 * (k / 4) + k % 4) - 1) := by rw [← hdiv]
        _ = (4 * (k / 4) + 0) * ((4 * (k / 4) + 0) - 1) := by rw [hr]
        _ = (2 * (k / 4) * (4 * (k / 4) - 1)) * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide)]
    exact ⟨fun _ ↦ Or.inl hr, fun _ ↦ ⟨(k / 4) * (4 * (k / 4) - 1), by ring⟩⟩
  · have hmul : k * (k - 1) = (2 * (k / 4) * (4 * (k / 4) + 1)) * 2 := by
      calc k * (k - 1) = (4 * (k / 4) + k % 4) * ((4 * (k / 4) + k % 4) - 1) := by rw [← hdiv]
        _ = (4 * (k / 4) + 1) * ((4 * (k / 4) + 1) - 1) := by rw [hr]
        _ = (2 * (k / 4) * (4 * (k / 4) + 1)) * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide)]
    exact ⟨fun _ ↦ Or.inr hr, fun _ ↦ ⟨(k / 4) * (4 * (k / 4) + 1), by ring⟩⟩
  · have hmul : k * (k - 1) = (2 * ((k / 4) * (4 * (k / 4) + 3)) + 1) * 2 := by
      calc k * (k - 1) = (4 * (k / 4) + k % 4) * ((4 * (k / 4) + k % 4) - 1) := by rw [← hdiv]
        _ = (4 * (k / 4) + 2) * ((4 * (k / 4) + 2) - 1) := by rw [hr]
        _ = (2 * ((k / 4) * (4 * (k / 4) + 3)) + 1) * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide)]
    exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun h ↦ by omega⟩
  · have hmul : k * (k - 1) = (2 * ((k / 4) * (4 * (k / 4) + 5) + 1) + 1) * 2 := by
      calc k * (k - 1) = (4 * (k / 4) + k % 4) * ((4 * (k / 4) + k % 4) - 1) := by rw [← hdiv]
        _ = (4 * (k / 4) + 3) * ((4 * (k / 4) + 3) - 1) := by rw [hr]
        _ = (2 * ((k / 4) * (4 * (k / 4) + 5) + 1) + 1) * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide)]
    exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun h ↦ by omega⟩

/-- Ring-cast companion to `Int.negOnePow_mul_pred_div_two_eq_one_iff`: in any ring `R` where
`(2 : R) ≠ 0`, `TauCeti.negOnePowCast R (k * (k - 1) / 2) = 1` iff `k % 4 = 0 ∨ k % 4 = 1`. -/
theorem TauCeti.negOnePowCast_mul_pred_div_two_eq_one_iff {R : Type*} [Ring R]
    (h2 : (2 : R) ≠ 0) (k : ℤ) :
    TauCeti.negOnePowCast R (k * (k - 1) / 2) = 1 ↔ k % 4 = 0 ∨ k % 4 = 1 := by
  rw [← Int.negOnePow_mul_pred_div_two_eq_one_iff, TauCeti.negOnePowCast_eq_intCast]
  rcases Int.units_eq_one_or (k * (k - 1) / 2).negOnePow with h | h
  · simp [h]
  · rw [h]
    refine ⟨fun hneg ↦ False.elim ?_, fun h1 ↦ False.elim ?_⟩
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hneg
      have hadd : (-1 : R) + 1 = 1 + 1 := congrArg (· + 1) hneg
      rw [neg_add_cancel, one_add_one_eq_two] at hadd
      exact h2 hadd.symm
    · exact absurd h1 (by decide)

/-- **Noncommutative alternating telescoping theorem**: for arbitrary sequences `α β γ : ℕ → R` in
any (not necessarily commutative) associative unital ring `R` and any `n : ℕ`, writing ordered
left-to-right products via `List.prod`, the alternating sum of
`(-1)^p * (A_p * (γ p * β p + α p * γ (p + 1)) * B_{p + 1, n})` over `p < n` telescopes to
`γ 0 * B_{0, n} - (-1)^n * (A_n * γ n)`. -/
theorem TauCeti.sum_range_negOnePowCast_noncomm_telescope {R : Type*} [Ring R]
    (n : ℕ) (α β γ : ℕ → R) :
    ∑ p ∈ Finset.range n, TauCeti.negOnePowCast R (p : ℤ) *
        (((List.range p).map α).prod * (γ p * β p + α p * γ (p + 1)) *
          ((List.Ico (p + 1) n).map β).prod) =
      γ 0 * ((List.Ico 0 n).map β).prod -
        TauCeti.negOnePowCast R (n : ℤ) * (((List.range n).map α).prod * γ n) := by
  let u : ℕ → R := fun q ↦
    TauCeti.negOnePowCast R (q : ℤ) *
      (((List.range q).map α).prod * γ q * ((List.Ico q n).map β).prod)
  have hterm : ∀ p ∈ Finset.range n,
      TauCeti.negOnePowCast R (p : ℤ) *
        (((List.range p).map α).prod * (γ p * β p + α p * γ (p + 1)) *
          ((List.Ico (p + 1) n).map β).prod) = u p - u (p + 1) := by
    intro p hp
    have hp' : p < n := Finset.mem_range.mp hp
    have hIco : List.Ico p n = p :: List.Ico (p + 1) n := List.Ico.eq_cons hp'
    have hrange : ((List.range (p + 1)).map α).prod = ((List.range p).map α).prod * α p := by
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
    have hbeta : ((List.Ico p n).map β).prod = β p * ((List.Ico (p + 1) n).map β).prod := by
      rw [hIco, List.map_cons, List.prod_cons]
    have hsign : TauCeti.negOnePowCast R ((p + 1 : ℕ) : ℤ) = -TauCeti.negOnePowCast R (p : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, TauCeti.negOnePowCast_add, TauCeti.negOnePowCast_one,
        mul_neg_one]
    dsimp only [u]
    rw [hrange, hbeta, hsign]
    simp only [mul_add, add_mul, mul_assoc, neg_mul, sub_neg_eq_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  dsimp only [u]
  simp [List.Ico.self_empty]

/-- Upper-unitriangular `2 × 2` integer matrix sequence `α` for noncommutative telescoping. -/
def Matrix.noncommTelescopeAlpha : ℕ → Matrix (Fin 2) (Fin 2) ℤ :=
  fun _ ↦ Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0

/-- Lower-unitriangular `2 × 2` integer matrix sequence `β` for noncommutative telescoping. -/
def Matrix.noncommTelescopeBeta : ℕ → Matrix (Fin 2) (Fin 2) ℤ :=
  fun _ ↦ Matrix.of fun i j ↦ if i = j ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Off-diagonal swap `2 × 2` integer matrix sequence `γ` for noncommutative telescoping. -/
def Matrix.noncommTelescopeGamma : ℕ → Matrix (Fin 2) (Fin 2) ℤ :=
  fun _ ↦ Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- Explicit definitional formula for `Matrix.noncommTelescopeAlpha`. -/
theorem Matrix.noncommTelescopeAlpha_def (k : ℕ) :
    Matrix.noncommTelescopeAlpha k =
      Matrix.of fun i j : Fin 2 ↦ if i = j ∨ (i = 0 ∧ j = 1) then (1 : ℤ) else 0 :=
  rfl

/-- Explicit definitional formula for `Matrix.noncommTelescopeBeta`. -/
theorem Matrix.noncommTelescopeBeta_def (k : ℕ) :
    Matrix.noncommTelescopeBeta k =
      Matrix.of fun i j : Fin 2 ↦ if i = j ∨ (i = 1 ∧ j = 0) then (1 : ℤ) else 0 :=
  rfl

/-- Explicit definitional formula for `Matrix.noncommTelescopeGamma`. -/
theorem Matrix.noncommTelescopeGamma_def (k : ℕ) :
    Matrix.noncommTelescopeGamma k =
      Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℤ) else 0 :=
  rfl

/-- Entrywise formula for `Matrix.noncommTelescopeAlpha`. -/
@[simp, grind =]
theorem Matrix.noncommTelescopeAlpha_apply (k : ℕ) (i j : Fin 2) :
    Matrix.noncommTelescopeAlpha k i j = if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.noncommTelescopeBeta`. -/
@[simp, grind =]
theorem Matrix.noncommTelescopeBeta_apply (k : ℕ) (i j : Fin 2) :
    Matrix.noncommTelescopeBeta k i j = if i = j ∨ (i = 1 ∧ j = 0) then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.noncommTelescopeGamma`. -/
@[simp, grind =]
theorem Matrix.noncommTelescopeGamma_apply (k : ℕ) (i j : Fin 2) :
    Matrix.noncommTelescopeGamma k i j = if i ≠ j then 1 else 0 :=
  rfl

/-- Noncommutativity witness for `TauCeti.sum_range_negOnePowCast_noncomm_telescope`: the factors
`Matrix.noncommTelescopeAlpha 0` and `Matrix.noncommTelescopeBeta 0` do not commute in
`Matrix (Fin 2) (Fin 2) ℤ`, nor do `Matrix.noncommTelescopeAlpha 0` and
`Matrix.noncommTelescopeGamma 0`. -/
theorem Matrix.noncommTelescopeAlpha_mul_beta_ne :
    Matrix.noncommTelescopeAlpha 0 * Matrix.noncommTelescopeBeta 0 ≠
      Matrix.noncommTelescopeBeta 0 * Matrix.noncommTelescopeAlpha 0 ∧
    Matrix.noncommTelescopeAlpha 0 * Matrix.noncommTelescopeGamma 0 ≠
      Matrix.noncommTelescopeGamma 0 * Matrix.noncommTelescopeAlpha 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    revert h00
    decide
  · have h00 := congrFun (congrFun h 0) 0
    revert h00
    decide

/-- Concrete instantiation of `TauCeti.sum_range_negOnePowCast_noncomm_telescope` at `n = 2` on the
genuinely noncommuting `2 × 2` integer matrix sequences `noncommTelescopeAlpha`,
`noncommTelescopeBeta`, and `noncommTelescopeGamma`. -/
theorem Matrix.sum_range_noncommTelescope_two :
    ∑ p ∈ Finset.range 2, TauCeti.negOnePowCast (Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ) *
        (((List.range p).map Matrix.noncommTelescopeAlpha).prod *
          (Matrix.noncommTelescopeGamma p * Matrix.noncommTelescopeBeta p +
            Matrix.noncommTelescopeAlpha p * Matrix.noncommTelescopeGamma (p + 1)) *
          ((List.Ico (p + 1) 2).map Matrix.noncommTelescopeBeta).prod) =
      Matrix.noncommTelescopeGamma 0 * ((List.Ico 0 2).map Matrix.noncommTelescopeBeta).prod -
        TauCeti.negOnePowCast (Matrix (Fin 2) (Fin 2) ℤ) (2 : ℤ) *
          (((List.range 2).map Matrix.noncommTelescopeAlpha).prod *
            Matrix.noncommTelescopeGamma 2) :=
  TauCeti.sum_range_negOnePowCast_noncomm_telescope 2
    Matrix.noncommTelescopeAlpha Matrix.noncommTelescopeBeta Matrix.noncommTelescopeGamma

end SignCharacterAndTelescope
