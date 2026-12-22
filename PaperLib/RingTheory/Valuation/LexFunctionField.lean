module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.GroupWithZero.Range
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lexicographic Monomial Valuation on `k(X, Y)` and the `t`-adic Valuation on `k(t)`

This module provides two canonical, universe-polymorphic function-field valuation constructions over
an arbitrary field `k`:

1. **The lexicographic monomial valuation on `k[X, Y]` and `k(X, Y)`**:
   on `MvPolynomial (Fin 2) k`, each nonzero polynomial `f` is assigned the maximum over its support
   of `WithZero.exp (toLex (-(m 0 : ℤ), -(m 1 : ℤ)))` in `WithZero (Multiplicative (Lex (ℤ × ℤ)))`
   (equivalently, the order-reversed lexicographic minimum exponent `(m 0, m 1)` in `f.support`),
   defining `mvLexPolyValuation k`. Because its support ideal is `⊥`, extending to the fraction
   field `FractionRing (MvPolynomial (Fin 2) k)` yields a surjective valuation `mvLexValuation k`
   into `WithZero (Multiplicative (Lex (ℤ × ℤ)))` that is trivial on `k`, maps
   `X 0 ↦ exp (toLex (-1, 0))` and `X 1 ↦ exp (toLex (0, -1))`, has value group order-isomorphic to
   `WithZero (Multiplicative (Lex (ℤ × ℤ)))`, and has residue field canonically isomorphic to `k`
   (`residueFieldMvLexEquiv k`), hence matching characteristic and exponential characteristic.
2. **The `t`-adic (`X`-adic) valuation on `RatFunc k`**:
   packaging Mathlib's `(Polynomial.idealX k).valuation (RatFunc k)` as `RatFunc.tAdicValuation k`
   with its full evaluation API on constants and `RatFunc.X`, surjectivity onto `ℤᵐ⁰`, and the
   canonical residue-field ring equivalence `RatFunc.residueFieldTAdicEquiv k :
   k ≃+* IsLocalRing.ResidueField (RatFunc.tAdicValuation k).valuationSubring`.

## Main declarations

* `mvLexPolyValuation`, `mvLexPolyValuation_def`, `mvLexPolyValuation_eq_of_isMin`,
  `mvLexPolyValuation_monomial`, `mvLexPolyValuation_C`, `mvLexPolyValuation_X_zero`,
  `mvLexPolyValuation_X_one`, `mvLexPolyValuation_eq_zero_iff`, `mvLexPolyValuation_supp`:
  lexicographic monomial valuation on `MvPolynomial (Fin 2) k`.
* `mvLexValuation`, `mvLexValuation_def`, `mvLexValuation_algebraMap`, `mvLexValuation_C`,
  `mvLexValuation_X_zero`, `mvLexValuation_X_one`, `mvLexValuation_surjective`,
  `mvLexValueGroup₀OrderIso`: extension to `FractionRing (MvPolynomial (Fin 2) k)`.
* `residueFieldMvLexEquiv`, `residueFieldMvLexEquiv_apply`, `charP_residueField_mvLexValuation`,
  `ringChar_residueField_mvLexValuation`, `ringExpChar_residueField_mvLexValuation`:
  residue-field isomorphism with `k` and characteristic preservation.
* `RatFunc.tAdicValuation`, `RatFunc.tAdicValuation_def`, `RatFunc.tAdicValuation_C`,
  `RatFunc.tAdicValuation_X`, `RatFunc.tAdicValuation_surjective`,
  `RatFunc.residueFieldTAdicEquiv`, `RatFunc.residueFieldTAdicEquiv_apply`,
  `RatFunc.charP_residueField_tAdicValuation`, `RatFunc.ringChar_residueField_tAdicValuation`,
  `RatFunc.ringExpChar_residueField_tAdicValuation`: the `t`-adic valuation on `RatFunc k`, its
  residue-field isomorphism with `k`, and characteristic preservation.
* `mvLexValuation_nontrivial_rat`, `mvLexValuation_nontrivial_zmod3`,
  `RatFunc.tAdicValuation_nontrivial_rat`, `RatFunc.tAdicValuation_nontrivial_zmod3`:
  domain-authentic nontrivial witnesses over `ℚ` and `ZMod 3`.
-/

public section

universe u

/-! ### 1. Lexicographic monomial valuation on `k[X, Y]` and `k(X, Y)` -/

section MvLexValuation

open MvPolynomial WithZero

/-- Exponent map sending a bivariate monomial exponent `m : Fin 2 →₀ ℕ` to the order-reversed
lexicographic weight `toLex (-(m 0 : ℤ), -(m 1 : ℤ))` in `Lex (ℤ × ℤ)`. -/
private def lexWeight (m : Fin 2 →₀ ℕ) : Lex (ℤ × ℤ) :=
  toLex (-(m 0 : ℤ), -(m 1 : ℤ))

private theorem lexWeight_zero : lexWeight 0 = 0 := by
  change toLex (-(0 : ℤ), -(0 : ℤ)) = toLex (0, 0); simp

private theorem lexWeight_add (m n : Fin 2 →₀ ℕ) :
    lexWeight (m + n) = lexWeight m + lexWeight n := by
  apply ofLex.injective
  change (-((m + n) 0 : ℤ), -((m + n) 1 : ℤ)) =
    (-(m 0 : ℤ) + -(n 0 : ℤ), -(m 1 : ℤ) + -(n 1 : ℤ))
  simp only [add_apply, Nat.cast_add, Prod.mk.injEq]; omega

private theorem lexWeight_injective : Function.Injective lexWeight := by
  intro m n h
  have hpair : m 0 = n 0 ∧ m 1 = n 1 := by simpa [lexWeight] using congr_arg ofLex h
  ext i; fin_cases i <;> [exact hpair.1; exact hpair.2]

private theorem lexWeight_le_iff (m n : Fin 2 →₀ ℕ) :
    lexWeight m ≤ lexWeight n ↔ toLex (n 0, n 1) ≤ toLex (m 0, m 1) := by
  simp only [lexWeight, Prod.Lex.toLex_le_toLex, neg_lt_neg_iff, neg_inj, Int.ofNat_lt,
    Int.ofNat_inj, neg_le_neg_iff, Int.ofNat_le, eq_comm]

private theorem lexWeight_lt_iff (m n : Fin 2 →₀ ℕ) :
    lexWeight m < lexWeight n ↔ toLex (n 0, n 1) < toLex (m 0, m 1) := by
  simp only [lexWeight, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff, neg_inj, Int.ofNat_lt,
    Int.ofNat_inj, eq_comm]

private noncomputable def mvLexPolyFun (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) :
    WithZero (Multiplicative (Lex (ℤ × ℤ))) := by
  classical
  exact if hf : f = 0 then 0 else
    WithZero.exp ((f.support.image lexWeight).max'
      ((MvPolynomial.support_nonempty.mpr hf).image lexWeight))

private theorem mvLexPolyFun_zero (k : Type u) [Field k] : mvLexPolyFun k 0 = 0 := by
  classical simp [mvLexPolyFun]

private theorem mvLexPolyFun_of_ne_zero {k : Type u} [Field k] {f : MvPolynomial (Fin 2) k}
    (hf : f ≠ 0) :
    mvLexPolyFun k f =
      WithZero.exp ((f.support.image lexWeight).max'
        ((MvPolynomial.support_nonempty.mpr hf).image lexWeight)) := by
  classical simp [mvLexPolyFun, hf]

private theorem mvLexPolyFun_eq_of_isMax {k : Type u} [Field k] {f : MvPolynomial (Fin 2) k}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) (hmax : ∀ n ∈ f.support, lexWeight n ≤ lexWeight m) :
    mvLexPolyFun k f = WithZero.exp (lexWeight m) := by
  classical
  have hf : f ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  rw [mvLexPolyFun_of_ne_zero hf, WithZero.exp_inj]
  refine le_antisymm (Finset.max'_le _ _ _ fun w hw ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_image_of_mem lexWeight hm))
  rcases Finset.mem_image.mp hw with ⟨n, hn, rfl⟩
  exact hmax n hn

private theorem exists_max_lexWeight {k : Type u} [Field k] {f : MvPolynomial (Fin 2) k}
    (hf : f ≠ 0) :
    ∃ m ∈ f.support, ∀ n ∈ f.support, lexWeight n ≤ lexWeight m := by
  classical
  have hne := (MvPolynomial.support_nonempty.mpr hf).image lexWeight
  rcases Finset.mem_image.mp (Finset.max'_mem _ hne) with ⟨m, hm, hmw⟩
  exact ⟨m, hm, fun n hn ↦ hmw ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem lexWeight hn)⟩

private theorem mvLexPolyFun_one (k : Type u) [Field k] : mvLexPolyFun k 1 = 1 := by
  classical
  have hsupp : (1 : MvPolynomial (Fin 2) k).support = {0} := by
    rw [← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial]; simp
  have h0 : (0 : Fin 2 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 2) k).support := by simp [hsupp]
  rw [mvLexPolyFun_eq_of_isMax h0 fun n hn ↦ by
    have : n = 0 := by simpa [hsupp] using hn
    subst this; exact le_rfl, lexWeight_zero, WithZero.exp_zero]

private theorem mvLexPolyFun_mul (k : Type u) [Field k] (f g : MvPolynomial (Fin 2) k) :
    mvLexPolyFun k (f * g) = mvLexPolyFun k f * mvLexPolyFun k g := by
  classical
  rcases eq_or_ne f 0 with rfl | hf; · simp [mvLexPolyFun_zero]
  rcases eq_or_ne g 0 with rfl | hg; · simp [mvLexPolyFun_zero]
  obtain ⟨m, hm, hm_max⟩ := exists_max_lexWeight hf
  obtain ⟨n, hn, hn_max⟩ := exists_max_lexWeight hg
  have hfg_coeff : (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
    rw [MvPolynomial.coeff_mul]
    have hmem_pair : (m, n) ∈ Finset.antidiagonal (m + n) := Finset.mem_antidiagonal.mpr rfl
    refine Finset.sum_eq_single (m, n) ?_ (fun h ↦ absurd hmem_pair h)
    intro p hp hne
    by_cases hp1 : p.1 ∈ f.support
    · by_cases hp2 : p.2 ∈ g.support
      · have hle1 := hm_max p.1 hp1; have hle2 := hn_max p.2 hp2
        have hsum : p.1 + p.2 = m + n := Finset.mem_antidiagonal.mp hp
        have hweq : lexWeight p.1 + lexWeight p.2 = lexWeight m + lexWeight n := by
          rw [← lexWeight_add, ← lexWeight_add, hsum]
        have hp1_eq : p.1 = m := lexWeight_injective <| (lt_or_eq_of_le hle1).resolve_left fun h ↦
          ne_of_lt (add_lt_add_of_lt_of_le h hle2) hweq
        exact absurd (Prod.ext hp1_eq (add_left_cancel (hp1_eq ▸ hsum))) hne
      · simp [show g.coeff p.2 = 0 by simpa [MvPolynomial.mem_support_iff] using hp2]
    · simp [show f.coeff p.1 = 0 by simpa [MvPolynomial.mem_support_iff] using hp1]
  have hmn_supp : m + n ∈ (f * g).support := by
    rw [MvPolynomial.mem_support_iff, hfg_coeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (MvPolynomial.mem_support_iff.mp hn)
  have hmn_max : ∀ r ∈ (f * g).support, lexWeight r ≤ lexWeight (m + n) := fun r hr ↦ by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hr) with ⟨a, ha, b, hb, rfl⟩
    rw [lexWeight_add, lexWeight_add]; exact add_le_add (hm_max a ha) (hn_max b hb)
  rw [mvLexPolyFun_eq_of_isMax hmn_supp hmn_max, mvLexPolyFun_eq_of_isMax hm hm_max,
    mvLexPolyFun_eq_of_isMax hn hn_max, lexWeight_add, WithZero.exp_add]

private theorem mvLexPolyFun_add_le_max (k : Type u) [Field k] (f g : MvPolynomial (Fin 2) k) :
    mvLexPolyFun k (f + g) ≤ max (mvLexPolyFun k f) (mvLexPolyFun k g) := by
  classical
  rcases eq_or_ne (f + g) 0 with hfg | hfg; · rw [hfg, mvLexPolyFun_zero]; exact zero_le
  obtain ⟨r, hr, hr_max⟩ := exists_max_lexWeight hfg
  rw [mvLexPolyFun_eq_of_isMax hr hr_max]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hr) with hrf | hrg
  · refine le_trans ?_ (le_max_left _ _)
    rw [mvLexPolyFun_of_ne_zero (MvPolynomial.support_nonempty.mp ⟨r, hrf⟩), WithZero.exp_le_exp]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem lexWeight hrf)
  · refine le_trans ?_ (le_max_right _ _)
    rw [mvLexPolyFun_of_ne_zero (MvPolynomial.support_nonempty.mp ⟨r, hrg⟩), WithZero.exp_le_exp]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem lexWeight hrg)

/-- The lexicographic monomial valuation on the bivariate polynomial ring `MvPolynomial (Fin 2) k`
valued in `WithZero (Multiplicative (Lex (ℤ × ℤ)))`. For `f ≠ 0`, it sends `f` to
`WithZero.exp (toLex (-(m 0 : ℤ), -(m 1 : ℤ)))` where `(m 0, m 1)` is the lexicographic minimum
exponent occurring in `f.support`. -/
noncomputable def mvLexPolyValuation (k : Type u) [Field k] :
    Valuation (MvPolynomial (Fin 2) k) (WithZero (Multiplicative (Lex (ℤ × ℤ)))) where
  toFun := mvLexPolyFun k
  map_zero' := mvLexPolyFun_zero k
  map_one' := mvLexPolyFun_one k
  map_mul' := mvLexPolyFun_mul k
  map_add_le_max' := mvLexPolyFun_add_le_max k

/-- Definitional piecewise formula for `mvLexPolyValuation`. -/
theorem mvLexPolyValuation_def (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) :
    mvLexPolyValuation k f = by
      classical
      exact if hf : f = 0 then 0 else
        WithZero.exp ((f.support.image fun m ↦ toLex (-(m 0 : ℤ), -(m 1 : ℤ))).max'
          ((MvPolynomial.support_nonempty.mpr hf).image _)) := by
  classical rfl

/-- Explicit evaluation of `mvLexPolyValuation` from a lexicographically minimal exponent in
`f.support`: if `m ∈ f.support` satisfies `toLex (m 0, m 1) ≤ toLex (n 0, n 1)` for every
`n ∈ f.support`, then `mvLexPolyValuation k f = WithZero.exp (toLex (-(m 0 : ℤ), -(m 1 : ℤ)))`. -/
theorem mvLexPolyValuation_eq_of_isMin {k : Type u} [Field k] {f : MvPolynomial (Fin 2) k}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hmin : ∀ n ∈ f.support, toLex (m 0, m 1) ≤ toLex (n 0, n 1)) :
    mvLexPolyValuation k f = WithZero.exp (toLex (-(m 0 : ℤ), -(m 1 : ℤ))) :=
  mvLexPolyFun_eq_of_isMax hm fun n hn ↦ (lexWeight_le_iff n m).mpr (hmin n hn)

/-- Every nonzero polynomial `f : MvPolynomial (Fin 2) k` has a lexicographically minimal exponent
`m ∈ f.support`. -/
theorem exists_isMin_support_of_ne_zero {k : Type u} [Field k] {f : MvPolynomial (Fin 2) k}
    (hf : f ≠ 0) :
    ∃ m ∈ f.support, ∀ n ∈ f.support, toLex (m 0, m 1) ≤ toLex (n 0, n 1) := by
  obtain ⟨m, hm, hmax⟩ := exists_max_lexWeight hf
  exact ⟨m, hm, fun n hn ↦ (lexWeight_le_iff n m).mp (hmax n hn)⟩

/-- Value of `mvLexPolyValuation` on a nonzero monomial `MvPolynomial.monomial m c`. -/
@[simp, grind =]
theorem mvLexPolyValuation_monomial (k : Type u) [Field k] (m : Fin 2 →₀ ℕ) {c : k} (hc : c ≠ 0) :
    mvLexPolyValuation k (MvPolynomial.monomial m c) =
      WithZero.exp (toLex (-(m 0 : ℤ), -(m 1 : ℤ))) := by
  classical
  have hsupp : (MvPolynomial.monomial m c).support = {m} := by
    rw [MvPolynomial.support_monomial]; exact ite_eq_right hc
  refine mvLexPolyValuation_eq_of_isMin (by simp [hsupp]) fun n hn ↦ ?_
  have : n = m := by simpa [hsupp] using hn
  subst this; exact le_rfl

/-- `mvLexPolyValuation` is trivial on nonzero constants `MvPolynomial.C c`. -/
@[simp, grind =]
theorem mvLexPolyValuation_C (k : Type u) [Field k] {c : k} (hc : c ≠ 0) :
    mvLexPolyValuation k (MvPolynomial.C c) = 1 := by
  rw [MvPolynomial.C_apply, mvLexPolyValuation_monomial k 0 hc]
  change WithZero.exp (lexWeight 0) = 1; rw [lexWeight_zero, WithZero.exp_zero]

/-- `mvLexPolyValuation` sends the first indeterminate `X 0` to `WithZero.exp (toLex (-1, 0))`. -/
@[simp, grind =]
theorem mvLexPolyValuation_X_zero (k : Type u) [Field k] :
    mvLexPolyValuation k (MvPolynomial.X (0 : Fin 2)) = WithZero.exp (toLex (-1, 0)) := by
  rw [MvPolynomial.X, mvLexPolyValuation_monomial k (Finsupp.single 0 1) one_ne_zero]; simp

/-- `mvLexPolyValuation` sends the second indeterminate `X 1` to `WithZero.exp (toLex (0, -1))`. -/
@[simp, grind =]
theorem mvLexPolyValuation_X_one (k : Type u) [Field k] :
    mvLexPolyValuation k (MvPolynomial.X (1 : Fin 2)) = WithZero.exp (toLex (0, -1)) := by
  rw [MvPolynomial.X, mvLexPolyValuation_monomial k (Finsupp.single 1 1) one_ne_zero]; simp

/-- `mvLexPolyValuation k f = 0` if and only if `f = 0`. -/
@[simp, grind =]
theorem mvLexPolyValuation_eq_zero_iff (k : Type u) [Field k] {f : MvPolynomial (Fin 2) k} :
    mvLexPolyValuation k f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ by_contra fun hf ↦ ?_, fun h ↦ by subst h; exact map_zero _⟩
  change mvLexPolyFun k f = 0 at h
  rw [mvLexPolyFun_of_ne_zero hf] at h
  exact WithZero.exp_ne_zero h

/-- The support ideal of `mvLexPolyValuation k` is `⊥`. -/
@[simp]
theorem mvLexPolyValuation_supp (k : Type u) [Field k] :
    (mvLexPolyValuation k).supp = ⊥ := by
  ext f; simp [Valuation.mem_supp_iff]

/-- Every polynomial `f : MvPolynomial (Fin 2) k` satisfies `mvLexPolyValuation k f ≤ 1`. -/
theorem mvLexPolyValuation_le_one (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) :
    mvLexPolyValuation k f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  obtain ⟨m, hm, hmin⟩ := exists_isMin_support_of_ne_zero hf
  rw [mvLexPolyValuation_eq_of_isMin hm hmin, ← WithZero.exp_zero, WithZero.exp_le_exp]
  change toLex (-(m 0 : ℤ), -(m 1 : ℤ)) ≤ toLex (0, 0)
  rw [Prod.Lex.toLex_le_toLex]
  rcases eq_or_ne (m 0) 0 with h0 | h0
  · exact Or.inr ⟨by simp [h0], by omega⟩
  · exact Or.inl (by omega)

/-- Nonzero divisors of `MvPolynomial (Fin 2) k` lie in the complement of the support of
`mvLexPolyValuation k`. -/
theorem nonZeroDivisors_le_mvLexPolyValuation_supp_primeCompl (k : Type u) [Field k] :
    nonZeroDivisors (MvPolynomial (Fin 2) k) ≤ (mvLexPolyValuation k).supp.primeCompl := by
  intro f hf hsupp
  have hmem : f ∈ (mvLexPolyValuation k).supp := hsupp
  rw [Valuation.mem_supp_iff, mvLexPolyValuation_eq_zero_iff] at hmem
  exact nonZeroDivisors.ne_zero hf hmem

/-- The lexicographic monomial valuation on the bivariate rational function field
`FractionRing (MvPolynomial (Fin 2) k)` valued in `WithZero (Multiplicative (Lex (ℤ × ℤ)))`,
obtained by extending `mvLexPolyValuation k` to the fraction field. -/
noncomputable def mvLexValuation (k : Type u) [Field k] :
    Valuation (FractionRing (MvPolynomial (Fin 2) k))
      (WithZero (Multiplicative (Lex (ℤ × ℤ)))) :=
  (mvLexPolyValuation k).extendToLocalization
    (nonZeroDivisors_le_mvLexPolyValuation_supp_primeCompl k)
    (FractionRing (MvPolynomial (Fin 2) k))

/-- Definitional unfolding of `mvLexValuation`. -/
theorem mvLexValuation_def (k : Type u) [Field k] :
    mvLexValuation k = (mvLexPolyValuation k).extendToLocalization
      (nonZeroDivisors_le_mvLexPolyValuation_supp_primeCompl k)
      (FractionRing (MvPolynomial (Fin 2) k)) := by rfl

/-- On polynomials embedded into `FractionRing (MvPolynomial (Fin 2) k)`, `mvLexValuation k` agrees
with `mvLexPolyValuation k`. -/
@[simp, grind =]
theorem mvLexValuation_algebraMap (k : Type u) [Field k] (f : MvPolynomial (Fin 2) k) :
    mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ f) = mvLexPolyValuation k f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

/-- `mvLexValuation k` is trivial on nonzero constants `k`. -/
@[grind =]
theorem mvLexValuation_C (k : Type u) [Field k] {c : k} (hc : c ≠ 0) :
    mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C c)) = 1 := by
  rw [mvLexValuation_algebraMap, mvLexPolyValuation_C k hc]

/-- `mvLexValuation k` maps the first indeterminate `X 0` to `WithZero.exp (toLex (-1, 0))`. -/
@[grind =]
theorem mvLexValuation_X_zero (k : Type u) [Field k] :
    mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (0 : Fin 2))) =
      WithZero.exp (toLex (-1, 0)) := by
  rw [mvLexValuation_algebraMap, mvLexPolyValuation_X_zero]

/-- `mvLexValuation k` maps the second indeterminate `X 1` to `WithZero.exp (toLex (0, -1))`. -/
@[grind =]
theorem mvLexValuation_X_one (k : Type u) [Field k] :
    mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (1 : Fin 2))) =
      WithZero.exp (toLex (0, -1)) := by
  rw [mvLexValuation_algebraMap, mvLexPolyValuation_X_one]

/-- The lexicographic monomial valuation `mvLexValuation k` surjects onto
`WithZero (Multiplicative (Lex (ℤ × ℤ)))`. -/
theorem mvLexValuation_surjective (k : Type u) [Field k] :
    Function.Surjective (mvLexValuation k) := by
  intro γ
  refine WithZero.expRecOn γ ⟨0, map_zero _⟩ fun w ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ℤ × ℤ, toLex p = w := ⟨ofLex w, rfl⟩
  refine ⟨algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (0 : Fin 2)) ^ (-a) *
      algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (1 : Fin 2)) ^ (-b), ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, mvLexValuation_X_zero, mvLexValuation_X_one,
    ← WithZero.exp_zsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add]
  congr 1; apply ofLex.injective
  have h1 : ofLex ((-a) • (toLex (-1, 0) : Lex (ℤ × ℤ))) = (-a) • (-1, 0) := rfl
  have h2 : ofLex ((-b) • (toLex (0, -1) : Lex (ℤ × ℤ))) = (-b) • (0, -1) := rfl
  rw [ofLex_add, h1, h2]; ext <;> simp

/-- The canonical value group `ValueGroup₀ (mvLexValuation k)` is order-isomorphic to
`WithZero (Multiplicative (Lex (ℤ × ℤ)))`. -/
noncomputable def mvLexValueGroup₀OrderIso (k : Type u) [Field k] :
    (mvLexValuation k).ValueGroup₀ ≃o WithZero (Multiplicative (Lex (ℤ × ℤ))) :=
  let v₀ : FractionRing (MvPolynomial (Fin 2) k) →*₀ WithZero (Multiplicative (Lex (ℤ × ℤ))) :=
    (mvLexValuation k).toMonoidWithZeroHom
  StrictMono.orderIsoOfSurjective
    (MonoidWithZeroHom.ValueGroup₀.embedding (f := v₀))
    (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := v₀)) fun γ ↦ by
      obtain ⟨x, rfl⟩ := mvLexValuation_surjective k γ
      exact ⟨MonoidWithZeroHom.ValueGroup₀.restrict₀ v₀ x,
        MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ x⟩

/-- Evaluation of `mvLexValueGroup₀OrderIso` coincides with `ValueGroup₀.embedding`. -/
@[simp]
theorem mvLexValueGroup₀OrderIso_apply (k : Type u) [Field k]
    (x : (mvLexValuation k).ValueGroup₀) :
    mvLexValueGroup₀OrderIso k x =
      MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (mvLexValuation k).toMonoidWithZeroHom) x := by rfl

private noncomputable def coeffToMvLexSubring (k : Type u) [Field k] :
    k →+* (mvLexValuation k).valuationSubring :=
  ((algebraMap (MvPolynomial (Fin 2) k)
      (FractionRing (MvPolynomial (Fin 2) k))).comp MvPolynomial.C).codRestrict
    (mvLexValuation k).valuationSubring.toSubring fun c ↦
      (Valuation.mem_valuationSubring_iff _ _).mpr (by
        rw [RingHom.comp_apply, mvLexValuation_algebraMap]; exact mvLexPolyValuation_le_one k _)

private noncomputable def coeffToMvLexResidue (k : Type u) [Field k] :
    k →+* IsLocalRing.ResidueField (mvLexValuation k).valuationSubring :=
  (IsLocalRing.residue _).comp (coeffToMvLexSubring k)

private theorem mvLexPolyValuation_sub_leading_lt {k : Type u} [Field k]
    {f g : MvPolynomial (Fin 2) k} {m : Fin 2 →₀ ℕ}
    (hmf : m ∈ f.support) (hminf : ∀ n ∈ f.support, toLex (m 0, m 1) ≤ toLex (n 0, n 1))
    (hmg : m ∈ g.support) (hming : ∀ n ∈ g.support, toLex (m 0, m 1) ≤ toLex (n 0, n 1)) :
    mvLexPolyValuation k
        (MvPolynomial.C (g.coeff m) * f - MvPolynomial.C (f.coeff m) * g) <
      WithZero.exp (lexWeight m) := by
  classical
  set h := MvPolynomial.C (g.coeff m) * f - MvPolynomial.C (f.coeff m) * g
  rcases eq_or_ne h 0 with hh | hh; · rw [hh, map_zero]; exact WithZero.zero_lt_coe _
  obtain ⟨r, hr, hr_min⟩ := exists_isMin_support_of_ne_zero hh
  rw [mvLexPolyValuation_eq_of_isMin hr hr_min]
  change WithZero.exp (lexWeight r) < WithZero.exp (lexWeight m)
  rw [WithZero.exp_lt_exp, lexWeight_lt_iff]
  have hr_ne_m : r ≠ m := by
    rintro rfl
    exact MvPolynomial.mem_support_iff.mp hr (by
      simp only [h, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul]; ring)
  have hr_le : toLex (m 0, m 1) ≤ toLex (r 0, r 1) := by
    by_cases hrf : r ∈ f.support; · exact hminf r hrf
    by_cases hrg : r ∈ g.support; · exact hming r hrg
    exfalso
    have hf0 : f.coeff r = 0 := by simpa [MvPolynomial.mem_support_iff] using hrf
    have hg0 : g.coeff r = 0 := by simpa [MvPolynomial.mem_support_iff] using hrg
    exact MvPolynomial.mem_support_iff.mp hr (by simp [h, MvPolynomial.coeff_C_mul, hf0, hg0])
  refine lt_of_le_of_ne hr_le fun heq ↦ hr_ne_m ?_
  have hpair : (m 0, m 1) = (r 0, r 1) := ofLex.injective heq
  ext i; fin_cases i <;> [exact (Prod.mk.inj hpair).1.symm; exact (Prod.mk.inj hpair).2.symm]

/-- Canonical ring isomorphism `k ≃+* IsLocalRing.ResidueField (mvLexValuation k).valuationSubring`
identifying the residue field of the lexicographic monomial valuation on `k(X, Y)` with `k`. -/
noncomputable def residueFieldMvLexEquiv (k : Type u) [Field k] :
    k ≃+* IsLocalRing.ResidueField (mvLexValuation k).valuationSubring :=
  RingEquiv.ofBijective (coeffToMvLexResidue k)
    ⟨RingHom.injective (coeffToMvLexResidue k), fun r ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      rcases eq_or_ne (x : FractionRing (MvPolynomial (Fin 2) k)) 0 with hx0 | hx0
      · exact ⟨0, by rw [map_zero, show x = 0 from Subtype.ext hx0, map_zero]⟩
      obtain ⟨⟨f, g⟩, hx_eq⟩ := IsLocalization.mk'_surjective
        (nonZeroDivisors (MvPolynomial (Fin 2) k)) (x : FractionRing (MvPolynomial (Fin 2) k))
      dsimp only at hx_eq
      have hg0 : (g : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero g.property
      have hf0 : f ≠ 0 := fun hf0 ↦ hx0 (by rw [← hx_eq, hf0, IsLocalization.mk'_zero])
      have hx_div : (x : FractionRing (MvPolynomial (Fin 2) k)) =
          algebraMap (MvPolynomial (Fin 2) k) _ f /
            algebraMap (MvPolynomial (Fin 2) k) _ (g : MvPolynomial (Fin 2) k) := by
        rw [← hx_eq, IsFractionRing.mk'_eq_div]
      have hgv : 0 < mvLexPolyValuation k g :=
        pos_iff_ne_zero.mpr ((mvLexPolyValuation_eq_zero_iff k).not.mpr hg0)
      have hval_le : mvLexPolyValuation k f ≤ mvLexPolyValuation k g := by
        have hv : mvLexValuation k (x : FractionRing (MvPolynomial (Fin 2) k)) ≤ 1 :=
          (Valuation.mem_valuationSubring_iff _ _).mp x.property
        rw [hx_div, map_div₀, mvLexValuation_algebraMap, mvLexValuation_algebraMap] at hv
        exact (div_le_one₀ hgv).mp hv
      rcases lt_or_eq_of_le hval_le with hlt | heq
      · refine ⟨0, ?_⟩
        rw [map_zero, eq_comm, IsLocalRing.residue_eq_zero_iff,
          ← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff,
          ← (mvLexValuation k).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one,
          hx_div, map_div₀, mvLexValuation_algebraMap, mvLexValuation_algebraMap]
        exact (div_lt_one₀ hgv).mpr hlt
      obtain ⟨mf, hmf, hminf⟩ := exists_isMin_support_of_ne_zero hf0
      obtain ⟨mg, hmg, hming⟩ := exists_isMin_support_of_ne_zero hg0
      have hmf_eq_mg : mf = mg := by
        have h1 := mvLexPolyValuation_eq_of_isMin hmf hminf
        have h2 := mvLexPolyValuation_eq_of_isMin hmg hming
        rw [h1, h2, WithZero.exp_inj] at heq
        exact lexWeight_injective heq
      subst hmf_eq_mg
      set cf := f.coeff mf; set cg := (g : MvPolynomial (Fin 2) k).coeff mf
      have hcg : cg ≠ 0 := MvPolynomial.mem_support_iff.mp hmg
      refine ⟨cf / cg, ?_⟩
      rw [eq_comm, ← sub_eq_zero]
      change IsLocalRing.residue _ x - IsLocalRing.residue _ (coeffToMvLexSubring k (cf / cg)) = 0
      rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
        ValuationSubring.mem_nonunits_iff,
        ← (mvLexValuation k).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
      change mvLexValuation k ((x : FractionRing (MvPolynomial (Fin 2) k)) -
        algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C (cf / cg))) < 1
      have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) k)
        (FractionRing (MvPolynomial (Fin 2) k))
      have hcg_alg : algebraMap (MvPolynomial (Fin 2) k)
          (FractionRing (MvPolynomial (Fin 2) k)) (MvPolynomial.C cg) ≠ 0 := fun h0 ↦
        hcg (MvPolynomial.C_injective _ _ ((hinj (h0.trans (map_zero _).symm)).trans
          (map_zero _).symm))
      have hg_alg : algebraMap (MvPolynomial (Fin 2) k)
          (FractionRing (MvPolynomial (Fin 2) k)) (g : MvPolynomial (Fin 2) k) ≠ 0 := fun h0 ↦
        hg0 (hinj (h0.trans (map_zero _).symm))
      have hsub_eq : (x : FractionRing (MvPolynomial (Fin 2) k)) -
          algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C (cf / cg)) =
          algebraMap (MvPolynomial (Fin 2) k) _
              (MvPolynomial.C cg * f - MvPolynomial.C cf * (g : MvPolynomial (Fin 2) k)) /
            algebraMap (MvPolynomial (Fin 2) k) _
              (MvPolynomial.C cg * (g : MvPolynomial (Fin 2) k)) := by
        rw [hx_div, map_sub, map_mul, map_mul, map_mul, show algebraMap (MvPolynomial (Fin 2) k)
            (FractionRing (MvPolynomial (Fin 2) k)) (MvPolynomial.C (cf / cg)) =
            algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C cf) /
              algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C cg) from by
          rw [eq_div_iff hcg_alg, ← map_mul, ← map_mul, div_mul_cancel₀ _ hcg]]
        field_simp [hg_alg, hcg_alg]
      rw [hsub_eq, map_div₀, mvLexValuation_algebraMap, mvLexValuation_algebraMap, map_mul,
        mvLexPolyValuation_C k hcg, one_mul, mvLexPolyValuation_eq_of_isMin hmg hming]
      exact (div_lt_one₀ (WithZero.zero_lt_coe _)).mpr
        (mvLexPolyValuation_sub_leading_lt hmf hminf hmg hming)⟩

/-- Evaluation of `residueFieldMvLexEquiv k` sends `c : k` to the residue class of `C c`. -/
@[simp, grind =]
theorem residueFieldMvLexEquiv_apply (k : Type u) [Field k] (c : k) :
    residueFieldMvLexEquiv k c =
      IsLocalRing.residue (mvLexValuation k).valuationSubring
        ⟨algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C c),
          (Valuation.mem_valuationSubring_iff _ _).mpr (by
            rw [mvLexValuation_algebraMap]; exact mvLexPolyValuation_le_one k _)⟩ := by rfl

/-- `CharP` transfers from `k` to the residue field of `mvLexValuation k`. -/
theorem charP_residueField_mvLexValuation (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    CharP (IsLocalRing.ResidueField (mvLexValuation k).valuationSubring) p :=
  charP_of_injective_ringHom (residueFieldMvLexEquiv k).injective p

/-- The residue field of `mvLexValuation k` has the same characteristic as `k`. -/
@[simp]
theorem ringChar_residueField_mvLexValuation (k : Type u) [Field k] :
    ringChar (IsLocalRing.ResidueField (mvLexValuation k).valuationSubring) = ringChar k := by
  have : CharP (IsLocalRing.ResidueField (mvLexValuation k).valuationSubring) (ringChar k) :=
    charP_residueField_mvLexValuation k (ringChar k)
  exact ringChar.eq _ (ringChar k)

/-- The residue field of `mvLexValuation k` has the same exponential characteristic as `k`. -/
@[simp]
theorem ringExpChar_residueField_mvLexValuation (k : Type u) [Field k] :
    ringExpChar (IsLocalRing.ResidueField (mvLexValuation k).valuationSubring) =
      ringExpChar k := by
  simp [ringExpChar]

private theorem mvLexValuation_X_zero_lt_X_one_lt_one (k : Type u) [Field k] :
    mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (0 : Fin 2))) <
      mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (1 : Fin 2))) ∧
    mvLexValuation k (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X (1 : Fin 2))) < 1 := by
  refine ⟨?_, ?_⟩
  · rw [mvLexValuation_X_zero, mvLexValuation_X_one, WithZero.exp_lt_exp, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by omega)
  · rw [mvLexValuation_X_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    change toLex (0, -1) < toLex (0, 0); rw [Prod.Lex.toLex_lt_toLex]; exact Or.inr ⟨rfl, by omega⟩

/-- Domain-authentic nontrivial witness over `ℚ`: `mvLexValuation ℚ` separates `X 0`, `X 1`, and `1`
and its residue field has characteristic `0`. -/
theorem mvLexValuation_nontrivial_rat :
    mvLexValuation ℚ (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (0 : Fin 2))) <
      mvLexValuation ℚ (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (1 : Fin 2))) ∧
    mvLexValuation ℚ (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (1 : Fin 2))) < 1 ∧
    ringChar (IsLocalRing.ResidueField (mvLexValuation ℚ).valuationSubring) = 0 :=
  let ⟨h1, h2⟩ := mvLexValuation_X_zero_lt_X_one_lt_one ℚ
  ⟨h1, h2, by rw [ringChar_residueField_mvLexValuation, ringChar.eq ℚ 0]⟩

/-- Domain-authentic positive-characteristic nontrivial witness over `ZMod 3`:
`mvLexValuation (ZMod 3)` separates `X 0`, `X 1`, and `1` and its residue field has characteristic
`3`. -/
theorem mvLexValuation_nontrivial_zmod3 :
    mvLexValuation (ZMod 3)
        (algebraMap (MvPolynomial (Fin 2) (ZMod 3)) _ (MvPolynomial.X (0 : Fin 2))) <
      mvLexValuation (ZMod 3)
        (algebraMap (MvPolynomial (Fin 2) (ZMod 3)) _ (MvPolynomial.X (1 : Fin 2))) ∧
    mvLexValuation (ZMod 3)
        (algebraMap (MvPolynomial (Fin 2) (ZMod 3)) _ (MvPolynomial.X (1 : Fin 2))) < 1 ∧
    ringChar (IsLocalRing.ResidueField (mvLexValuation (ZMod 3)).valuationSubring) = 3 :=
  let ⟨h1, h2⟩ := mvLexValuation_X_zero_lt_X_one_lt_one (ZMod 3)
  ⟨h1, h2, by rw [ringChar_residueField_mvLexValuation, ringChar.eq (ZMod 3) 3]⟩

end MvLexValuation

/-! ### 2. The `t`-adic (`X`-adic) valuation on `RatFunc k` -/

namespace RatFunc

section TAdicValuation

open IsDedekindDomain Polynomial WithZero

/-- The `t`-adic (`X`-adic) valuation on `RatFunc k` with value group `ℤᵐ⁰`, defined directly from
the height-one prime ideal `Polynomial.idealX k` of `k[X]`. -/
noncomputable def tAdicValuation (k : Type u) [Field k] : Valuation (RatFunc k) ℤᵐ⁰ :=
  (Polynomial.idealX k).valuation (RatFunc k)

/-- Definitional unfolding of `RatFunc.tAdicValuation`. -/
theorem tAdicValuation_def (k : Type u) [Field k] :
    tAdicValuation k = (Polynomial.idealX k).valuation (RatFunc k) := by rfl

/-- `RatFunc.tAdicValuation k` is trivial on nonzero constants `RatFunc.C c`. -/
@[simp, grind =]
theorem tAdicValuation_C (k : Type u) [Field k] {c : k} (hc : c ≠ 0) :
    tAdicValuation k (RatFunc.C c) = 1 := by
  rw [tAdicValuation_def, ← RatFunc.algebraMap_C]
  refine le_antisymm ((Polynomial.idealX k).valuation_le_one _) (le_of_not_gt ?_)
  rw [(Polynomial.idealX k).valuation_lt_one_iff_mem, Polynomial.idealX_span,
    Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero]
  exact hc

/-- `RatFunc.tAdicValuation k` sends the indeterminate `RatFunc.X` to `WithZero.exp (-1 : ℤ)`. -/
@[simp, grind =]
theorem tAdicValuation_X (k : Type u) [Field k] :
    tAdicValuation k (RatFunc.X : RatFunc k) = WithZero.exp (-1 : ℤ) :=
  Polynomial.valuation_X_eq_neg_one k

/-- `RatFunc.tAdicValuation k` surjects onto `ℤᵐ⁰`. -/
theorem tAdicValuation_surjective (k : Type u) [Field k] :
    Function.Surjective (tAdicValuation k) :=
  RatFunc.valuation_surjective k

private noncomputable def coeffToTAdicSubring (k : Type u) [Field k] :
    k →+* (tAdicValuation k).valuationSubring :=
  RatFunc.C.codRestrict (tAdicValuation k).valuationSubring.toSubring fun c ↦
    (Valuation.mem_valuationSubring_iff _ _).mpr (by
      rw [tAdicValuation_def, ← RatFunc.algebraMap_C]
      exact (Polynomial.idealX k).valuation_le_one _)

private noncomputable def coeffToTAdicResidue (k : Type u) [Field k] :
    k →+* IsLocalRing.ResidueField (tAdicValuation k).valuationSubring :=
  (IsLocalRing.residue _).comp (coeffToTAdicSubring k)

private theorem residue_algebraMap_eq_coeffToTAdicResidue (k : Type u) [Field k] (p : k[X]) :
    IsLocalRing.residue (tAdicValuation k).valuationSubring
        ⟨algebraMap k[X] (RatFunc k) p,
          (Valuation.mem_valuationSubring_iff _ _).mpr
            ((Polynomial.idealX k).valuation_le_one p)⟩ =
      coeffToTAdicResidue k (p.coeff 0) := by
  rw [← sub_eq_zero]
  change IsLocalRing.residue _ _ - IsLocalRing.residue _ (coeffToTAdicSubring k (p.coeff 0)) = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff,
    ← (tAdicValuation k).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
  change (Polynomial.idealX k).valuation (RatFunc k)
    (algebraMap k[X] (RatFunc k) p - algebraMap k[X] (RatFunc k) (Polynomial.C (p.coeff 0))) < 1
  rw [← map_sub]
  exact ((Polynomial.idealX k).valuation_lt_one_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr Polynomial.X_dvd_sub_C)

/-- Canonical ring isomorphism `k ≃+* IsLocalRing.ResidueField (tAdicValuation k).valuationSubring`
sending `c : k` to the residue class of `RatFunc.C c`. -/
noncomputable def residueFieldTAdicEquiv (k : Type u) [Field k] :
    k ≃+* IsLocalRing.ResidueField (tAdicValuation k).valuationSubring :=
  RingEquiv.ofBijective (coeffToTAdicResidue k)
    ⟨RingHom.injective (coeffToTAdicResidue k), fun r ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      obtain ⟨n, d, hnd⟩ := (Polynomial.idealX k).exists_primeCompl_mul_eq_of_integer
        (x : RatFunc k) ((Valuation.mem_valuationSubring_iff _ _).mp x.property)
      have hmem (q : k[X]) : algebraMap k[X] (RatFunc k) q ∈ (tAdicValuation k).valuationSubring :=
        (Valuation.mem_valuationSubring_iff _ _).mpr ((Polynomial.idealX k).valuation_le_one q)
      have hres_mul := congr_arg (IsLocalRing.residue _)
        (Subtype.ext hnd : x * ⟨algebraMap k[X] (RatFunc k) (d : k[X]), hmem d⟩ =
          ⟨algebraMap k[X] (RatFunc k) n, hmem n⟩)
      rw [map_mul, residue_algebraMap_eq_coeffToTAdicResidue,
        residue_algebraMap_eq_coeffToTAdicResidue] at hres_mul
      have hd0 : (d : k[X]).coeff 0 ≠ 0 := fun hc0 ↦
        d.property (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr hc0))
      refine ⟨n.coeff 0 / (d : k[X]).coeff 0, ?_⟩
      rw [map_div₀]
      exact (eq_div_of_mul_eq ((map_ne_zero_iff _ (RingHom.injective _)).mpr hd0) hres_mul).symm⟩

/-- Evaluation of `RatFunc.residueFieldTAdicEquiv k` sends `c : k` to the residue class of
`RatFunc.C c`. -/
@[simp, grind =]
theorem residueFieldTAdicEquiv_apply (k : Type u) [Field k] (c : k) :
    residueFieldTAdicEquiv k c =
      IsLocalRing.residue (tAdicValuation k).valuationSubring
        ⟨RatFunc.C c,
          (Valuation.mem_valuationSubring_iff _ _).mpr (by
            rw [tAdicValuation_def, ← RatFunc.algebraMap_C]
            exact (Polynomial.idealX k).valuation_le_one _)⟩ := by rfl

/-- `CharP` transfers from `k` to the residue field of `RatFunc.tAdicValuation k`. -/
theorem charP_residueField_tAdicValuation (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    CharP (IsLocalRing.ResidueField (tAdicValuation k).valuationSubring) p :=
  charP_of_injective_ringHom (residueFieldTAdicEquiv k).injective p

/-- The residue field of `RatFunc.tAdicValuation k` has the same characteristic as `k`. -/
@[simp]
theorem ringChar_residueField_tAdicValuation (k : Type u) [Field k] :
    ringChar (IsLocalRing.ResidueField (tAdicValuation k).valuationSubring) = ringChar k := by
  have : CharP (IsLocalRing.ResidueField (tAdicValuation k).valuationSubring) (ringChar k) :=
    charP_residueField_tAdicValuation k (ringChar k)
  exact ringChar.eq _ (ringChar k)

/-- The residue field of `RatFunc.tAdicValuation k` has the same exponential characteristic as
`k`. -/
@[simp]
theorem ringExpChar_residueField_tAdicValuation (k : Type u) [Field k] :
    ringExpChar (IsLocalRing.ResidueField (tAdicValuation k).valuationSubring) = ringExpChar k := by
  simp [ringExpChar]

/-- Domain-authentic nontrivial witness over `ℚ`: `tAdicValuation ℚ` strictly separates `RatFunc.X`
from `1` and its residue field has characteristic `0`. -/
theorem tAdicValuation_nontrivial_rat :
    tAdicValuation ℚ (RatFunc.X : RatFunc ℚ) < 1 ∧
    tAdicValuation ℚ (RatFunc.C (2 : ℚ)) = 1 ∧
    ringChar (IsLocalRing.ResidueField (tAdicValuation ℚ).valuationSubring) = 0 :=
  ⟨by rw [tAdicValuation_X, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega,
    tAdicValuation_C ℚ (by norm_num),
    by rw [ringChar_residueField_tAdicValuation, ringChar.eq ℚ 0]⟩

/-- Domain-authentic positive-characteristic nontrivial witness over `ZMod 3`:
`tAdicValuation (ZMod 3)` strictly separates `RatFunc.X` from `1` and its residue field has
characteristic `3`. -/
theorem tAdicValuation_nontrivial_zmod3 :
    tAdicValuation (ZMod 3) (RatFunc.X : RatFunc (ZMod 3)) < 1 ∧
    tAdicValuation (ZMod 3) (RatFunc.C (2 : ZMod 3)) = 1 ∧
    ringChar (IsLocalRing.ResidueField (tAdicValuation (ZMod 3)).valuationSubring) = 3 :=
  ⟨by rw [tAdicValuation_X, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega,
    tAdicValuation_C (ZMod 3) (by decide),
    by rw [ringChar_residueField_tAdicValuation, ringChar.eq (ZMod 3) 3]⟩

end TAdicValuation

end RatFunc
