module

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.RingTheory.HahnSeries.Henselian
public import PaperLib.RingTheory.HahnSeries.SlopeNormalization
public import Mathlib.RingTheory.HahnSeries.Lex
public import TauCeti.FieldTheory.RealClosure.Complexification
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic

import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
import TauCeti.Algebra.Polynomial.Depressed
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Power Extraction, Mac Lane's Algebraic Closure Theorem, and Real Closed Hahn Series Fields

Combining the Henselianity of `(nonnegSubring Γ K, posOrderIdeal Γ K)` (`Henselian.lean`), the
leading-monomial principal-unit factorization (`ValuationSubring.lean`), and Newton slope
normalization plus quadratic scalar extension (`SlopeNormalization.lean`), this module establishes
the `n`-th power and square characterizations in `K⟦Γ⟧`, Mac Lane's algebraic closure theorem in
characteristic zero, and the Artin--Schreier real-closedness characterization and quadratic
algebraic closure of `R⟦Γ⟧`:

1. **Exact `n`-th power, square, and rootability characterizations in `K⟦Γ⟧`
   (`HahnSeries.exists_pow_eq_iff`, `HahnSeries.isSquare_iff`,
   `HahnSeries.isSquare_ofLex_iff_nonneg`, `HahnSeries.forall_exists_pow_eq_iff`)**: away from
   `char(K)`, a nonzero Hahn series `x : K⟦Γ⟧` is an `n`-th power iff `x.order ∈ n • Γ` and
   `x.leadingCoeff` is an `n`-th power in `K`; specialization to squares and equivalence with
   lexicographic non-negativity on `Lex K⟦Γ⟧`; and equivalence of full multiplicative rootability in
   characteristic zero with `ℕ`-rootability of `K` and `IsDivisibleBy Γ ℕ`
   (`HahnSeries.instRootableByHahnSeries`, `HahnSeries.instRootableByUnitsHahnSeries`).
2. **Mac Lane's algebraic closure theorem (`HahnSeries.instIsAlgClosedHahnSeries`,
   `HahnSeries.isAlgClosed_hahnSeries_iff`)**: for a field `K` of characteristic zero and a linearly
   ordered additive commutative group `Γ`, `K⟦Γ⟧` is algebraically closed if and only if `K` is
   algebraically closed and `Γ` is divisible by `ℕ`.
3. **Real closed Hahn series fields and quadratic algebraic closure
   (`HahnSeries.instIsRealClosedHahnSeries`, `HahnSeries.isRealClosed_hahnSeries_iff`,
   `HahnSeries.linearOrder_hahnSeries_eq_lex`, `HahnSeries.linearOrder_hahnSeries_le_iff_lex`,
   `HahnSeries.instIsAlgClosureQuadraticAlgebraHahnSeries`)**: `R⟦Γ⟧` is real closed if and only if
   `R` is real closed and `Γ` is divisible by `ℕ`; its unique intrinsic ordering
   `IsRealClosed.linearOrder R⟦Γ⟧` agrees with the lexicographic linear order on `Lex R⟦Γ⟧`; and
   `(QuadraticAlgebra R (-1) 0)⟦Γ⟧ ≃ₐ[R⟦Γ⟧] QuadraticAlgebra R⟦Γ⟧ (-1) 0` is a degree-`2` algebraic
   closure of `R⟦Γ⟧`.
4. **Canonical witnesses (`HahnSeries.isAlgClosed_hahnSeries_rat_complex`,
   `HahnSeries.puiseuxField_complex_lt_top`, `HahnSeries.isRealClosed_hahnSeries_rat_real`,
   `HahnSeries.quadraticAlgebraRealHahnSeriesEquivComplex`)**: concrete algebraically closed and
   real closed Hahn series fields `ℂ⟦ℚ⟧` (strictly containing `TauCeti.puiseuxField ℂ`) and `ℝ⟦ℚ⟧`,
   with the explicit `ℝ⟦ℚ⟧`-algebra isomorphism `QuadraticAlgebra ℝ⟦ℚ⟧ (-1) 0 ≃ₐ[ℝ⟦ℚ⟧] ℂ⟦ℚ⟧`.

## Main declarations

* `HahnSeries.exists_pow_eq_iff`, `HahnSeries.isSquare_iff`,
  `HahnSeries.isSquare_ofLex_iff_nonneg`, `HahnSeries.forall_exists_pow_eq_iff`,
  `HahnSeries.instRootableByHahnSeries`, `HahnSeries.instRootableByUnitsHahnSeries`
* `HahnSeries.instIsAlgClosedHahnSeries`, `HahnSeries.isAlgClosed_hahnSeries_iff`
* `HahnSeries.instIsRealClosedHahnSeries`, `HahnSeries.isRealClosed_hahnSeries_iff`,
  `HahnSeries.linearOrder_hahnSeries_eq_lex`, `HahnSeries.linearOrder_hahnSeries_le_iff_lex`,
  `HahnSeries.instIsAlgClosureQuadraticAlgebraHahnSeries`
* `HahnSeries.instAlgebraRealComplexHahnSeries`,
  `HahnSeries.quadraticAlgebraRealHahnSeriesEquivComplex`,
  `HahnSeries.isAlgClosed_hahnSeries_rat_complex`, `HahnSeries.puiseuxField_complex_lt_top`,
  `HahnSeries.isRealClosed_hahnSeries_rat_real`,
  `HahnSeries.isAlgClosure_real_rat_complex_hahnSeries`

## References

* Labib Haddad, *A propos des nombres de Conway: Lettre à un ami*, arXiv:2101.11790 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace HahnSeries

/-! ### `n`-th powers, squares, and rootability in `K⟦Γ⟧` -/

section NthRoots

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- Exact `n`-th power criterion in `K⟦Γ⟧` away from `char(K)`: for `(n : K) ≠ 0` and nonzero
`x : K⟦Γ⟧`, `x` is an `n`-th power in `K⟦Γ⟧` if and only if `x.order` is an `n`-multiple in `Γ` and
`x.leadingCoeff` is an `n`-th power in `K`. -/
theorem exists_pow_eq_iff {n : ℕ} (hn : (n : K) ≠ 0) {x : K⟦Γ⟧} (hx : x ≠ 0) :
    (∃ y : K⟦Γ⟧, y ^ n = x) ↔
      (∃ h : Γ, n • h = x.order) ∧ ∃ c : K, c ^ n = x.leadingCoeff := by
  refine ⟨fun ⟨y, hy⟩ ↦ exists_nsmul_eq_and_pow_eq_of_pow_eq hy, ?_⟩
  rintro ⟨⟨h, hh⟩, ⟨c, hc⟩⟩
  obtain ⟨δ, ⟨hδ_mem, hx_eq⟩, -⟩ := existsUnique_mem_posOrderIdeal_principal_decomp hx
  have hpos : 0 < ((1 + (δ : K⟦Γ⟧)) - 1).orderTop := by
    rw [add_sub_cancel_left]
    exact mem_posOrderIdeal_iff_orderTop_pos.mp hδ_mem
  obtain ⟨v, ⟨hv_pow, -⟩, -⟩ := existsUnique_pow_eq_of_orderTop_sub_one_pos hn.isUnit hpos
  refine ⟨single h c * v, ?_⟩
  rw [mul_pow, single_pow, hh, hc, hv_pow, ← hx_eq]

/-- Square characterization in `K⟦Γ⟧` when `(2 : K) ≠ 0`: `x` is a square in `K⟦Γ⟧` if and only if
either `x = 0`, or `x ≠ 0`, `x.order ∈ 2 • Γ`, and `x.leadingCoeff` is a square in `K`. -/
theorem isSquare_iff (h2 : (2 : K) ≠ 0) (x : K⟦Γ⟧) :
    IsSquare x ↔ x = 0 ∨ (x ≠ 0 ∧ (∃ h : Γ, 2 • h = x.order) ∧ IsSquare x.leadingCoeff) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpow : IsSquare x ↔ ∃ y : K⟦Γ⟧, y ^ 2 = x :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [sq, ← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by rw [← sq, hy]⟩⟩
    have hpowK : IsSquare x.leadingCoeff ↔ ∃ c : K, c ^ 2 = x.leadingCoeff :=
      ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [sq, ← hc]⟩, fun ⟨c, hc⟩ ↦ ⟨c, by rw [← sq, hc]⟩⟩
    rw [hpow, hpowK, exists_pow_eq_iff (by exact_mod_cast h2) hx]
    exact ⟨fun h ↦ Or.inr ⟨hx, h⟩, fun h ↦ (h.resolve_left hx).2⟩

/-- Over a linearly ordered field `K` in which every non-negative element is a square and a
`2`-divisible ordered abelian group `Γ`, an element `x : Lex K⟦Γ⟧` is a square if and only if it is
lexicographically non-negative (`0 ≤ x`). -/
theorem isSquare_ofLex_iff_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (hK : ∀ {a : K}, 0 ≤ a → IsSquare a) (hΓ : ∀ g : Γ, ∃ h : Γ, 2 • h = g)
    (x : Lex K⟦Γ⟧) :
    IsSquare (ofLex x) ↔ 0 ≤ x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have h : x = toLex y * toLex y := by
      change ofLex x = y * y
      exact hy
    rw [h]
    exact mul_self_nonneg (toLex y)
  · rcases hx.eq_or_lt with rfl | hlt
    · exact .zero
    · have hne : ofLex x ≠ 0 := by simpa using hlt.ne'
      have hlc_pos : 0 < (ofLex x).leadingCoeff := leadingCoeff_pos_iff.mpr hlt
      rw [isSquare_iff (two_ne_zero : (2 : K) ≠ 0)]
      exact Or.inr ⟨hne, hΓ _, hK hlc_pos.le⟩

/-- In characteristic zero, every nonzero element of `K⟦Γ⟧` has an `n`-th root for every `n ≠ 0` if
and only if every element of `K` has an `n`-th root for every `n ≠ 0` and `Γ` is divisible by
`ℕ`. -/
theorem forall_exists_pow_eq_iff [CharZero K] :
    (∀ (n : ℕ), n ≠ 0 → ∀ x : K⟦Γ⟧, x ≠ 0 → ∃ y : K⟦Γ⟧, y ^ n = x) ↔
      (∀ (n : ℕ), n ≠ 0 → ∀ a : K, ∃ c : K, c ^ n = a) ∧ IsDivisibleBy Γ ℕ := by
  refine ⟨fun H ↦ ?_, fun ⟨hK, hΓ⟩ n hn x hx ↦ ?_⟩
  · obtain ⟨rK, hΓ⟩ := isRootableBy_and_isDivisibleBy_of_forall_exists_pow_eq fun {n} hn ↦ H n hn
    exact ⟨fun n hn a ↦ rK.exists_root a hn, hΓ⟩
  · rw [exists_pow_eq_iff (Nat.cast_ne_zero.mpr hn) hx]
    exact ⟨hΓ.exists_div x.order hn, hK n hn x.leadingCoeff⟩

/-- Over an algebraically closed field `K` of characteristic zero and a `ℕ`-divisible linearly
ordered abelian group `Γ`, the multiplicative monoid `K⟦Γ⟧` is `ℕ`-rootable. -/
instance instRootableByHahnSeries [CharZero K] [IsAlgClosed K] [IsDivisibleBy Γ ℕ] :
    IsRootableBy K⟦Γ⟧ ℕ :=
  (isRootableBy_iff_pow_surjective K⟦Γ⟧ ℕ).mpr fun {n} hn x ↦ by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx, zero_pow hn]⟩
    · exact (exists_pow_eq_iff (Nat.cast_ne_zero.mpr hn) hx).mpr
        ⟨IsDivisibleBy.surjective_smul Γ ℕ hn x.order,
         IsAlgClosed.exists_pow_nat_eq x.leadingCoeff (Nat.pos_of_ne_zero hn)⟩

/-- Over an algebraically closed field `K` of characteristic zero and a `ℕ`-divisible linearly
ordered abelian group `Γ`, the unit group `K⟦Γ⟧ˣ` is `ℕ`-rootable. -/
instance instRootableByUnitsHahnSeries [CharZero K] [IsAlgClosed K]
    [IsDivisibleBy Γ ℕ] : IsRootableBy K⟦Γ⟧ˣ ℕ :=
  (isRootableBy_iff_pow_surjective K⟦Γ⟧ˣ ℕ).mpr fun {n} hn u ↦ by
    obtain ⟨y, hy⟩ := IsRootableBy.surjective_pow K⟦Γ⟧ ℕ hn (u : K⟦Γ⟧)
    have hy_pow : y ^ n = (u : K⟦Γ⟧) := hy
    have hy0 : y ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hy_pow, h0, zero_pow hn])
    exact ⟨Units.mk0 y hy0, Units.ext hy_pow⟩

end NthRoots

/-! ### Mac Lane's algebraic closure theorem for Hahn series fields -/

section AlgClosed

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [CharZero K]

private lemma exists_isRoot_of_monic_natDegree [IsAlgClosed K] [IsDivisibleBy Γ ℕ] (m : ℕ) :
    ∀ {P : K⟦Γ⟧[X]}, P.Monic → P.natDegree = m → 0 < m → ∃ z : K⟦Γ⟧, P.IsRoot z := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hP hPm hm
    have : CharZero K⟦Γ⟧ := charZero_of_injective_algebraMap (algebraMap K K⟦Γ⟧).injective
    have hm_ne : (P.natDegree : K⟦Γ⟧) ≠ 0 := by
      rw [hPm]
      exact Nat.cast_ne_zero.mpr hm.ne'
    let shift : K⟦Γ⟧ := -P.nextCoeff / (P.natDegree * P.leadingCoeff)
    let P₁ : K⟦Γ⟧[X] := taylor shift P
    have hP₁_mon : P₁.Monic := by rw [Monic, leadingCoeff_taylor, hP.leadingCoeff]
    have hP₁_deg : P₁.natDegree = m := by rw [natDegree_taylor, hPm]
    have hP₁_pos : 0 < P₁.natDegree := hP₁_deg ▸ hm
    have hP₁_next : P₁.nextCoeff = 0 := nextCoeff_taylor_neg_div_eq_zero hm_ne
    suffices ∃ y : K⟦Γ⟧, P₁.IsRoot y by
      obtain ⟨y, hy⟩ := this
      refine ⟨y + shift, ?_⟩
      rwa [IsRoot.def, taylor_eval] at hy
    by_cases hX : P₁ = X ^ P₁.natDegree
    · exact ⟨0, by rw [IsRoot.def, hX, eval_pow, eval_X, zero_pow hP₁_pos.ne']⟩
    obtain ⟨s, Q, hQmon, hQdeg, hP₁_eq, hQnext, hQred⟩ :=
      exists_monic_nonnegSubring_scaleRoots_of_nextCoeff_eq_zero hP₁_mon hP₁_pos hP₁_next hX
    have hQm : Q.natDegree = m := hQdeg.trans hP₁_deg
    let Q₀ : K[X] := Q.map (constantCoeffRingHom Γ K)
    have hQ₀_mon : Q₀.Monic := hQmon.map (constantCoeffRingHom Γ K)
    have hQ₀_deg : Q₀.natDegree = m := (hQmon.natDegree_map (constantCoeffRingHom Γ K)).trans hQm
    have hQ₀_ne : (Q₀.natDegree : K) ≠ 0 := by
      rw [hQ₀_deg]
      exact Nat.cast_ne_zero.mpr hm.ne'
    have hQ₀_X : Q₀ ≠ X ^ Q₀.natDegree := by
      rwa [hQ₀_deg, ← hQm]
    obtain ⟨g₀, h₀, hg₀_mon, hh₀_mon, hcop, hmul₀, hg₀_pos, hh₀_pos⟩ :=
      hQ₀_mon.exists_isCoprime_mul_eq_of_nextCoeff_eq_zero (IsAlgClosed.splits Q₀) hQ₀_ne
        hQnext hQ₀_X
    obtain ⟨G, H, hG_mon, hH_mon, hGH, _, hG_map, hH_map⟩ :=
      exists_monic_mul_eq_of_map_constantCoeffRingHom hQmon hg₀_mon hh₀_mon hcop hmul₀.symm
    have hG_deg : G.natDegree = g₀.natDegree := by
      rw [← hG_map, hG_mon.natDegree_map]
    have hH_deg : H.natDegree = h₀.natDegree := by
      rw [← hH_map, hH_mon.natDegree_map]
    have hG_lt : G.natDegree < m := by
      have hsum : G.natDegree + H.natDegree = m := by
        rw [← hQm, ← hGH, hG_mon.natDegree_mul hH_mon]
      omega
    let G' : K⟦Γ⟧[X] := G.map (nonnegSubring Γ K).subtype
    have hG'_mon : G'.Monic := hG_mon.map _
    have hG'_deg : G'.natDegree = G.natDegree := hG_mon.natDegree_map _
    obtain ⟨z, hz⟩ := ih G.natDegree hG_lt hG'_mon hG'_deg (hG_deg ▸ hg₀_pos)
    have hQ_root : (Q.map (nonnegSubring Γ K).subtype).IsRoot z := by
      rw [← hGH, Polynomial.map_mul, IsRoot.def, eval_mul, hz.eq_zero, zero_mul]
    exact ⟨single s 1 * z, hP₁_eq ▸ isRoot_scaleRoots_single_mul hQ_root⟩

/-- **Mac Lane's Algebraic Closure Theorem (upward instance).** If `K` is an algebraically closed
field of characteristic zero and `Γ` is a `ℕ`-divisible linearly ordered additive commutative group,
then the Hahn series field `K⟦Γ⟧` is algebraically closed. -/
instance instIsAlgClosedHahnSeries [IsAlgClosed K] [IsDivisibleBy Γ ℕ] :
    IsAlgClosed K⟦Γ⟧ :=
  IsAlgClosed.of_exists_root K⟦Γ⟧ fun P hPmon hP_irr ↦
    exists_isRoot_of_monic_natDegree P.natDegree hPmon rfl
      (natDegree_pos_iff_degree_pos.mpr hP_irr.degree_pos)

/-- **Mac Lane's Algebraic Closure Theorem for Hahn Series Fields.** For any linearly ordered
additive commutative group `Γ` and any field `K` of characteristic zero, `K⟦Γ⟧` is algebraically
closed if and only if `K` is algebraically closed and `Γ` is divisible by `ℕ`. -/
theorem isAlgClosed_hahnSeries_iff :
    IsAlgClosed K⟦Γ⟧ ↔ IsAlgClosed K ∧ IsDivisibleBy Γ ℕ :=
  ⟨fun _ ↦ ⟨isAlgClosed_of_isAlgClosed_hahnSeries (Γ := Γ) (K := K),
      isDivisibleBy_of_isAlgClosed_hahnSeries (Γ := Γ) (K := K)⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

end AlgClosed

/-! ### Real closed Hahn series fields and quadratic algebraic closure -/

section RealClosed

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field R]

open scoped TauCeti.RealClosure in
/-- **Artin--Schreier Real Closure Theorem for Hahn Series Fields (upward instance).** If `R` is a
real closed field and `Γ` is a `ℕ`-divisible linearly ordered additive commutative group, then
`R⟦Γ⟧` is real closed. -/
instance instIsRealClosedHahnSeries [IsRealClosed R] [IsDivisibleBy Γ ℕ] :
    IsRealClosed R⟦Γ⟧ := by
  have : FiniteDimensional R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) :=
    Module.finite_of_finrank_eq_succ
      (Algebra.IsQuadraticExtension.finrank_eq_two R⟦Γ⟧
        (HahnSeries Γ (QuadraticAlgebra R (-1) 0)))
  have hne1 : Module.finrank R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) ≠ 1 := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]
    decide
  exact IsAlgClosed.isRealClosed_of_finrank_ne_one hne1

/-- **Real-Closedness Characterization of Hahn Series Fields.** For any linearly ordered additive
commutative group `Γ` and any field `R`, `R⟦Γ⟧` is real closed if and only if `R` is real closed
and `Γ` is divisible by `ℕ`. -/
theorem isRealClosed_hahnSeries_iff :
    IsRealClosed R⟦Γ⟧ ↔ IsRealClosed R ∧ IsDivisibleBy Γ ℕ :=
  ⟨fun _ ↦ ⟨isRealClosed_of_isRealClosed_hahnSeries (Γ := Γ) (R := R),
      isDivisibleBy_of_isRealClosed_hahnSeries (Γ := Γ) (R := R)⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

open scoped TauCeti.RealClosure in
/-- **Explicit Quadratic Algebraic Closure of `R⟦Γ⟧`.** When `R` is real closed and `Γ` is
`ℕ`-divisible, `(QuadraticAlgebra R (-1) 0)⟦Γ⟧` is an algebraic closure of `R⟦Γ⟧` of degree `2`
(isomorphic over `R⟦Γ⟧` to `QuadraticAlgebra R⟦Γ⟧ (-1) 0` via
`quadraticAlgebraNegOneZeroAlgEquiv Γ R`). -/
instance instIsAlgClosureQuadraticAlgebraHahnSeries [IsRealClosed R] [IsDivisibleBy Γ ℕ] :
    IsAlgClosure R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) :=
  have : FiniteDimensional R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) :=
    Module.finite_of_finrank_eq_succ
      (Algebra.IsQuadraticExtension.finrank_eq_two R⟦Γ⟧
        (HahnSeries Γ (QuadraticAlgebra R (-1) 0)))
  { isAlgClosed := inferInstance
    isAlgebraic := Algebra.IsAlgebraic.of_finite R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) }

private lemma isOrderedRing_lift_toLex [LinearOrder R] [IsStrictOrderedRing R] :
    @IsOrderedRing R⟦Γ⟧ _
      (LinearOrder.lift' (toLex : R⟦Γ⟧ → Lex R⟦Γ⟧) toLex.injective).toPartialOrder := by
  let oLex : LinearOrder R⟦Γ⟧ := LinearOrder.lift' toLex toLex.injective
  let := oLex
  have hadd : IsOrderedAddMonoid R⟦Γ⟧ :=
    { add_le_add_left := fun a b hab c ↦
        add_le_add_left (show toLex a ≤ toLex b from hab) (toLex c) }
  have h01 : ZeroLEOneClass R⟦Γ⟧ :=
    { zero_le_one := (zero_le_one : (0 : Lex R⟦Γ⟧) ≤ 1) }
  exact IsOrderedRing.of_mul_nonneg fun a b ha hb ↦
    show (0 : Lex R⟦Γ⟧) ≤ toLex (a * b) from
      mul_nonneg (show (0 : Lex R⟦Γ⟧) ≤ toLex a from ha) (show (0 : Lex R⟦Γ⟧) ≤ toLex b from hb)

/-- **Uniqueness of the Field Ordering on `R⟦Γ⟧`.** When `R` is an ordered real closed field and
`Γ` is `ℕ`-divisible, the unique intrinsic field ordering `IsRealClosed.linearOrder R⟦Γ⟧` coincides
with the lexicographic linear order pulled back along `toLex : R⟦Γ⟧ → Lex R⟦Γ⟧`. -/
theorem linearOrder_hahnSeries_eq_lex [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [IsDivisibleBy Γ ℕ] :
    IsRealClosed.linearOrder R⟦Γ⟧ =
      LinearOrder.lift' (toLex : R⟦Γ⟧ → Lex R⟦Γ⟧) toLex.injective :=
  (IsRealClosed.linearOrder_unique _ isOrderedRing_lift_toLex).symm

/-- Comparison equivalence between `IsRealClosed.linearOrder R⟦Γ⟧` and the lexicographic inequality
on `Lex R⟦Γ⟧`. -/
theorem linearOrder_hahnSeries_le_iff_lex [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [IsDivisibleBy Γ ℕ] (x y : Lex R⟦Γ⟧) :
    (IsRealClosed.linearOrder R⟦Γ⟧).le (ofLex x) (ofLex y) ↔ x ≤ y := by
  rw [linearOrder_hahnSeries_eq_lex]
  exact Iff.rfl

/-- Strict inequality equivalence between `IsRealClosed.linearOrder R⟦Γ⟧` and the lexicographic
strict inequality on `Lex R⟦Γ⟧`. -/
theorem linearOrder_hahnSeries_lt_iff_lex [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [IsDivisibleBy Γ ℕ] (x y : Lex R⟦Γ⟧) :
    (IsRealClosed.linearOrder R⟦Γ⟧).lt (ofLex x) (ofLex y) ↔ x < y := by
  rw [linearOrder_hahnSeries_eq_lex]
  exact Iff.rfl

/-- Strict positivity in `IsRealClosed.linearOrder R⟦Γ⟧` is equivalent to strict positivity of the
leading coefficient `0 < x.leadingCoeff` in `R`. -/
theorem linearOrder_hahnSeries_pos_iff_leadingCoeff_pos [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [IsDivisibleBy Γ ℕ] (x : R⟦Γ⟧) :
    (IsRealClosed.linearOrder R⟦Γ⟧).lt 0 x ↔ 0 < x.leadingCoeff := by
  rw [linearOrder_hahnSeries_eq_lex]
  change (0 : Lex R⟦Γ⟧) < toLex x ↔ 0 < (ofLex (toLex x)).leadingCoeff
  exact leadingCoeff_pos_iff.symm

/-- Explicit quadratic algebraic closure package: when `R` is real closed and `Γ` is `ℕ`-divisible,
`(QuadraticAlgebra R (-1) 0)⟦Γ⟧` is an algebraically closed quadratic extension of `R⟦Γ⟧` of degree
`2`, isomorphic over `R⟦Γ⟧` to `QuadraticAlgebra R⟦Γ⟧ (-1) 0`. -/
theorem isAlgClosure_and_finrank_quadraticAlgebra_hahnSeries
    [IsRealClosed R] [IsDivisibleBy Γ ℕ] :
    IsAlgClosure R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) ∧
      Module.finrank R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)) = 2 ∧
      Nonempty (QuadraticAlgebra R⟦Γ⟧ (-1) 0 ≃ₐ[R⟦Γ⟧]
        HahnSeries Γ (QuadraticAlgebra R (-1) 0)) :=
  ⟨inferInstance,
    Algebra.IsQuadraticExtension.finrank_eq_two R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R (-1) 0)),
    ⟨quadraticAlgebraNegOneZeroAlgEquiv Γ R⟩⟩

end RealClosed

/-! ### Real--complex scalar extension and canonical witnesses -/

section RealComplexAndWitnesses

section RealComplexEquiv

variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- Coefficientwise `ℝ⟦Γ⟧`-algebra structure on `ℂ⟦Γ⟧` induced by `mapRingHom (algebraMap ℝ ℂ)`. -/
noncomputable instance instAlgebraRealComplexHahnSeries :
    Algebra ℝ⟦Γ⟧ ℂ⟦Γ⟧ :=
  RingHom.toAlgebra (mapRingHom (algebraMap ℝ ℂ))

/-- Explicit formula for `algebraMap ℝ⟦Γ⟧ ℂ⟦Γ⟧`. -/
@[simp, grind =]
theorem algebraMap_realComplexHahnSeries_apply (x : ℝ⟦Γ⟧) :
    algebraMap ℝ⟦Γ⟧ ℂ⟦Γ⟧ x = mapRingHom (algebraMap ℝ ℂ) x :=
  rfl

variable (Γ) in
/-- Canonical `ℝ⟦Γ⟧`-algebra isomorphism identifying `QuadraticAlgebra ℝ⟦Γ⟧ (-1) 0` (`ℝ⟦Γ⟧[i]`) with
`ℂ⟦Γ⟧`. -/
noncomputable def quadraticAlgebraRealHahnSeriesEquivComplex :
    QuadraticAlgebra ℝ⟦Γ⟧ (-1) 0 ≃ₐ[ℝ⟦Γ⟧] ℂ⟦Γ⟧ :=
  (quadraticAlgebraNegOneZeroAlgEquiv Γ ℝ).trans
    (AlgEquiv.ofCommutes (mapRingEquiv QuadraticAlgebra.equivComplex.toRingEquiv) fun x ↦ by
      apply HahnSeries.ext
      funext g
      simp only [mapRingEquiv_apply, coeff_mapRingHom, RingHom.coe_coe,
        algebraMap_quadraticAlgebra_apply, algebraMap_realComplexHahnSeries_apply]
      exact QuadraticAlgebra.equivComplex.commutes (x.coeff g))

/-- Explicit coefficientwise formula for `quadraticAlgebraRealHahnSeriesEquivComplex`. -/
theorem quadraticAlgebraRealHahnSeriesEquivComplex_def
    (z : QuadraticAlgebra ℝ⟦Γ⟧ (-1) 0) :
    quadraticAlgebraRealHahnSeriesEquivComplex Γ z =
      mapRingHom (QuadraticAlgebra.equivComplex : QuadraticAlgebra ℝ (-1) 0 →+* ℂ)
        (quadraticAlgebraNegOneZeroAlgEquiv Γ ℝ z) := by
  ext g
  simp [quadraticAlgebraRealHahnSeriesEquivComplex, mapRingEquiv_apply]

/-- Real part of the `g`-th coefficient of `quadraticAlgebraRealHahnSeriesEquivComplex Γ z`. -/
@[simp, grind =]
theorem coeff_quadraticAlgebraRealHahnSeriesEquivComplex_re
    (z : QuadraticAlgebra ℝ⟦Γ⟧ (-1) 0) (g : Γ) :
    ((quadraticAlgebraRealHahnSeriesEquivComplex Γ z).coeff g).re = z.re.coeff g := by
  rw [quadraticAlgebraRealHahnSeriesEquivComplex_def, coeff_mapRingHom]
  simp

/-- Imaginary part of the `g`-th coefficient of `quadraticAlgebraRealHahnSeriesEquivComplex Γ z`. -/
@[simp, grind =]
theorem coeff_quadraticAlgebraRealHahnSeriesEquivComplex_im
    (z : QuadraticAlgebra ℝ⟦Γ⟧ (-1) 0) (g : Γ) :
    ((quadraticAlgebraRealHahnSeriesEquivComplex Γ z).coeff g).im = z.im.coeff g := by
  rw [quadraticAlgebraRealHahnSeriesEquivComplex_def, coeff_mapRingHom]
  simp

/-- `g`-th coefficient of the real part of `(quadraticAlgebraRealHahnSeriesEquivComplex Γ).symm w`.
-/
@[simp, grind =]
theorem re_quadraticAlgebraRealHahnSeriesEquivComplex_symm_coeff
    (w : ℂ⟦Γ⟧) (g : Γ) :
    ((quadraticAlgebraRealHahnSeriesEquivComplex Γ).symm w).re.coeff g = (w.coeff g).re := by
  have hre := coeff_quadraticAlgebraRealHahnSeriesEquivComplex_re (Γ := Γ)
    ((quadraticAlgebraRealHahnSeriesEquivComplex Γ).symm w) g
  rw [AlgEquiv.apply_symm_apply] at hre
  exact hre.symm

/-- `g`-th coefficient of the imaginary part of
`(quadraticAlgebraRealHahnSeriesEquivComplex Γ).symm w`. -/
@[simp, grind =]
theorem im_quadraticAlgebraRealHahnSeriesEquivComplex_symm_coeff
    (w : ℂ⟦Γ⟧) (g : Γ) :
    ((quadraticAlgebraRealHahnSeriesEquivComplex Γ).symm w).im.coeff g = (w.coeff g).im := by
  have him := coeff_quadraticAlgebraRealHahnSeriesEquivComplex_im (Γ := Γ)
    ((quadraticAlgebraRealHahnSeriesEquivComplex Γ).symm w) g
  rw [AlgEquiv.apply_symm_apply] at him
  exact him.symm

/-- `quadraticAlgebraRealHahnSeriesEquivComplex Γ` sends `QuadraticAlgebra.omega` to `C Complex.I`.
-/
@[simp, grind =]
theorem quadraticAlgebraRealHahnSeriesEquivComplex_omega :
    quadraticAlgebraRealHahnSeriesEquivComplex Γ QuadraticAlgebra.omega = C Complex.I := by
  ext g
  apply Complex.ext
  · by_cases hg : g = 0 <;> simp [hg]
  · by_cases hg : g = 0 <;> simp [hg]

end RealComplexEquiv

/-- Over the divisible value group `ℚ`, `ℂ⟦ℚ⟧` is algebraically closed. -/
theorem isAlgClosed_hahnSeries_rat_complex : IsAlgClosed ℂ⟦ℚ⟧ :=
  inferInstance

/-- Over `ℂ`, the Puiseux series field `TauCeti.puiseuxField ℂ` is strictly contained in the
algebraically closed Hahn series field `ℂ⟦ℚ⟧`. -/
theorem puiseuxField_complex_lt_top : TauCeti.puiseuxField ℂ < ⊤ :=
  TauCeti.puiseuxField_lt_top ℂ

/-- Over the divisible value group `ℚ`, `ℝ⟦ℚ⟧` is real closed. -/
theorem isRealClosed_hahnSeries_rat_real : IsRealClosed ℝ⟦ℚ⟧ :=
  inferInstance

/-- `ℂ⟦ℚ⟧` is an algebraic closure of `ℝ⟦ℚ⟧` of degree `2`. -/
theorem isAlgClosure_real_rat_complex_hahnSeries :
    IsAlgClosure ℝ⟦ℚ⟧ ℂ⟦ℚ⟧ ∧ Module.finrank ℝ⟦ℚ⟧ ℂ⟦ℚ⟧ = 2 := by
  let e : QuadraticAlgebra ℝ⟦ℚ⟧ (-1) 0 ≃ₐ[ℝ⟦ℚ⟧] ℂ⟦ℚ⟧ :=
    quadraticAlgebraRealHahnSeriesEquivComplex ℚ
  have hfin : FiniteDimensional ℝ⟦ℚ⟧ ℂ⟦ℚ⟧ := Module.Finite.equiv e.toLinearEquiv
  have hdim : Module.finrank ℝ⟦ℚ⟧ ℂ⟦ℚ⟧ = 2 := by
    rw [← e.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]
  have halg : IsAlgClosed ℂ⟦ℚ⟧ := isAlgClosed_hahnSeries_rat_complex
  exact ⟨{ isAlgClosed := halg, isAlgebraic := Algebra.IsAlgebraic.of_finite ℝ⟦ℚ⟧ ℂ⟦ℚ⟧ }, hdim⟩

end RealComplexAndWitnesses

end HahnSeries
