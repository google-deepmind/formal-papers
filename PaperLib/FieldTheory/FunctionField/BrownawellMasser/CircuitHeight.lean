module

public import PaperLib.FieldTheory.FunctionField.MasonStothers
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

/-!
# Linear Circuits, Extended Global Heights, and $S$-Units on Function Fields

Develops function-field $S$-unit subgroups, `WithTop ℕ`-valued extended global heights, polynomial
evaluation height identities, and minimal linear-circuit Whitney connectivity.

## Main declarations
- `TauCeti.Place.sUnits`, `TauCeti.Place.mem_sUnits_empty_iff_mem_range_algebraMap`,
  `TauCeti.Place.exists_finset_sUnits_algebraMap_polynomial`.
- `TauCeti.Divisor.poles_aeval`, `TauCeti.Divisor.globalHeight_aeval`,
  `TauCeti.Divisor.extGlobalHeight`, `TauCeti.Divisor.extGlobalHeight_lt_top_iff`,
  `TauCeti.Divisor.extGlobalHeight_mul_le`, `TauCeti.Divisor.extGlobalHeight_add_le`.
- `TauCeti.IsMinimalDependent`, `TauCeti.exists_isMinimalDependent_mem_both_of_inter_nonempty`,
  `TauCeti.exists_isMinimalDependent_mem_both_of_sum_eq_zero`,
  `TauCeti.exists_isMinimalDependent_mem_both_of_isNondegenerateHomogeneousSolution`.

## References

* Sebastian Heintze, *Asymptotics for Pillai's problem with polynomials*, arXiv:2112.07367
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped IntermediateField Polynomial

namespace TauCeti

open AlgebraicGeometry

/-! ### 1. Place degrees over algebraically closed constant fields and $S$-units -/

namespace Place

section SUnits

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Over an algebraically closed constant field `k`, the sum of degrees of places in a finite set
`S` of an algebraic function field `F / k` equals `S.card`. -/
@[simp]
theorem sum_degree_eq_card_of_isAlgClosed (hF : IsFunctionField k F) [IsAlgClosed k]
    (S : Finset (Place k F)) :
    ∑ P ∈ S, P.degree = S.card := by
  calc ∑ P ∈ S, P.degree = ∑ _ ∈ S, 1 :=
        Finset.sum_congr rfl fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    _ = S.card := by simp

/-- Coerced to `ℤ`, the sum of residue degrees over `S` equals `(S.card : ℤ)` when `k` is
algebraically closed. -/
theorem sum_natCast_degree_eq_card_of_isAlgClosed (hF : IsFunctionField k F) [IsAlgClosed k]
    (S : Finset (Place k F)) :
    ∑ P ∈ S, (P.degree : ℤ) = (S.card : ℤ) := by
  exact_mod_cast sum_degree_eq_card_of_isAlgClosed hF S

/-- The **$S$-unit subgroup** $\mathcal{O}_{F, S}^\times \le F^\times$ of a field extension `F / k`
with respect to a finite set of places `S : Finset (Place k F)`, consisting of units `u : Fˣ` whose
valuation order vanishes outside `S`. -/
def sUnits (S : Finset (Place k F)) : Subgroup Fˣ where
  carrier := {u : Fˣ | ∀ P : Place k F, P ∉ S → P.ord (u : F) = 0}
  mul_mem' {u v} hu hv P hP := by
    rw [Units.val_mul, P.ord_mul u.ne_zero v.ne_zero, hu P hP, hv P hP, add_zero]
  one_mem' P _ := by rw [Units.val_one, P.ord_one]
  inv_mem' {u} hu P hP := by rw [Units.val_inv_eq_inv_val, P.ord_inv, hu P hP, neg_zero]

/-- Definitional carrier formula for `TauCeti.Place.sUnits`. -/
theorem sUnits_def (S : Finset (Place k F)) :
    (sUnits S : Set Fˣ) = {u : Fˣ | ∀ P : Place k F, P ∉ S → P.ord (u : F) = 0} := by
  rw [sUnits]
  rfl

@[simp, grind =]
theorem mem_sUnits_iff {S : Finset (Place k F)} {u : Fˣ} :
    u ∈ sUnits S ↔ ∀ P : Place k F, P ∉ S → P.ord (u : F) = 0 :=
  Iff.rfl

/-- Enlarging the finite set of places `S` enlarges the $S$-unit subgroup. -/
theorem sUnits_mono {S₁ S₂ : Finset (Place k F)} (h : S₁ ⊆ S₂) :
    sUnits S₁ ≤ sUnits S₂ :=
  fun _ hu P hP₂ ↦ hu P fun hP₁ ↦ hP₂ (h hP₁)

/-- For `S = ∅` on an algebraic function field `F / k`, `u ∈ sUnits ∅` holds if and only if
`(u : F)` is algebraic over `k`. -/
theorem mem_sUnits_empty_iff_isAlgebraic (hF : IsFunctionField k F) {u : Fˣ} :
    u ∈ sUnits (∅ : Finset (Place k F)) ↔ IsAlgebraic k (u : F) := by
  refine ⟨fun hu ↦ ?_, fun halg P _ ↦ P.ord_eq_zero_of_isAlgebraic halg⟩
  have hprin : Divisor.principal hF u = 0 := WeilDivisor.ext fun P ↦ by
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, hu P (Finset.notMem_empty P)]
  exact mem_algebraicClosure_iff.mp
    ((Divisor.principal_eq_zero_iff_mem_algebraicClosure hF u).mp hprin)

/-- When `k` is integrally closed in `F`, `u ∈ sUnits ∅` holds if and only if `(u : F)` lies in
`Set.range (algebraMap k F)`. -/
theorem mem_sUnits_empty_iff_mem_range_algebraMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {u : Fˣ} :
    u ∈ sUnits (∅ : Finset (Place k F)) ↔ (u : F) ∈ Set.range (algebraMap k F) := by
  rw [mem_sUnits_empty_iff_isAlgebraic hF, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]

/-- Nonzero constants from `k` belong to `sUnits S` for every finite set of places `S`. -/
theorem units_algebraMap_mem_sUnits (S : Finset (Place k F)) {c : k} (hc : c ≠ 0) :
    Units.mk0 (algebraMap k F c) ((map_ne_zero (algebraMap k F)).mpr hc) ∈ sUnits S :=
  fun P _ ↦ by rw [Units.val_mk0, P.ord_algebraMap c]

/-- Negating a unit preserves membership in `sUnits S` (`Units.mk0` form). -/
theorem neg_mem_sUnits {S : Finset (Place k F)} {u : Fˣ} :
    Units.mk0 (-(u : F)) (neg_ne_zero.mpr u.ne_zero) ∈ sUnits S ↔ u ∈ sUnits S := by
  simp only [mem_sUnits_iff, Units.val_mk0, ord_neg]

/-- Negating a unit preserves membership in `sUnits S`. -/
theorem neg_units_mem_sUnits {S : Finset (Place k F)} {u : Fˣ} :
    -u ∈ sUnits S ↔ u ∈ sUnits S := by
  simp only [mem_sUnits_iff, Units.val_neg, ord_neg]

/-- On an algebraic function field `F / k`, the support of `Divisor.principal hF u` is contained in
`S` if and only if `u ∈ sUnits S`. -/
theorem support_principal_subset_iff_mem_sUnits (hF : IsFunctionField k F)
    {S : Finset (Place k F)} {u : Fˣ} :
    (Divisor.principal hF u).support ⊆ S ↔ u ∈ sUnits S := by
  rw [Finset.subset_iff, mem_sUnits_iff]
  refine ⟨fun h P hPS ↦ ?_, fun h P hP ↦ ?_⟩
  · by_contra h0
    exact hPS (h ((Divisor.mem_support_principal_iff hF).mpr h0))
  · by_contra hPS
    exact (Divisor.mem_support_principal_iff hF).mp hP (h P hPS)

end SUnits

section RatFuncSUnits

variable {k : Type*} [Field k]

/-- Given any finite family `f : ι → k[X]` of nonzero polynomials, there exists a finite set of
places `S` of `RatFunc k` containing `Place.infty k` such that every `f i` defines an $S$-unit and
both `∑ P ∈ S, P.degree` and `S.card` are at most `1 + ∑ i, (f i).natDegree`. -/
theorem exists_finset_sUnits_algebraMap_polynomial {ι : Type*} [Fintype ι] {f : ι → k[X]}
    (hf : ∀ i, f i ≠ 0) :
    ∃ S : Finset (Place k (RatFunc k)),
      Place.infty k ∈ S ∧
      (∀ i, Units.mk0 (algebraMap k[X] (RatFunc k) (f i))
        (RatFunc.algebraMap_ne_zero (hf i)) ∈ Place.sUnits S) ∧
      ∑ P ∈ S, P.degree ≤ 1 + ∑ i, (f i).natDegree ∧
      S.card ≤ 1 + ∑ i, (f i).natDegree := by
  classical
  set F_prod : k[X] := ∏ i : ι, f i
  have hprod : F_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i
  set z : (RatFunc k)ˣ :=
    Units.mk0 (algebraMap k[X] (RatFunc k) F_prod) (RatFunc.algebraMap_ne_zero hprod)
  set D : Divisor k (RatFunc k) := Divisor.zeros (IsFunctionField.ratFunc k) z
  have hinf_notMem : Place.infty k ∉ D.support := by
    rw [Divisor.mem_support_zeros_iff]
    simp only [z, Units.val_mk0, ord_infty, RatFunc.intDegree_polynomial, not_lt]
    omega
  have hdeg_D : (∑ P ∈ D.support, P.degree : ℤ) ≤ ∑ i, ((f i).natDegree : ℤ) := by
    calc (∑ P ∈ D.support, P.degree : ℤ)
        = ∑ P ∈ D.support, (1 : ℤ) * P.degree := by simp
      _ ≤ ∑ P ∈ D.support, D.coeff P * P.degree := by
          refine Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h0 : 0 ≤ D.coeff P := WeilDivisor.coeff_nonneg (Divisor.zeros_nonneg _ z) P
          have hne := WeilDivisor.mem_support_iff.mp hP
          omega
      _ = Divisor.degree D := (Divisor.degree_eq_sum_support D).symm
      _ = (F_prod.natDegree : ℤ) := Divisor.degree_zeros_algebraMap hprod
      _ = ∑ i, ((f i).natDegree : ℤ) := by
          exact_mod_cast Polynomial.natDegree_prod Finset.univ f fun i _ ↦ hf i
  have hdeg_S : ∑ P ∈ insert (Place.infty k) D.support, P.degree =
      1 + ∑ P ∈ D.support, P.degree := by
    rw [Finset.sum_insert hinf_notMem, degree_infty]
  have hdeg_D_nat : ∑ P ∈ D.support, P.degree ≤ ∑ i, (f i).natDegree := by exact_mod_cast hdeg_D
  have hcard_le : (insert (Place.infty k) D.support).card ≤
      ∑ P ∈ insert (Place.infty k) D.support, P.degree := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P _ ↦ P.one_le_degree_of_isFunctionField (IsFunctionField.ratFunc k)
  refine ⟨insert (Place.infty k) D.support, Finset.mem_insert_self _ _, fun i ↦ ?_,
    by omega, by omega⟩
  rw [mem_sUnits_iff]
  intro P hPS
  have hPinf : P ≠ Place.infty k := fun h ↦ hPS (h ▸ Finset.mem_insert_self _ _)
  have hPD : P ∉ D.support := fun h ↦ hPS (Finset.mem_insert_of_mem h)
  rw [Divisor.mem_support_zeros_iff, not_lt] at hPD
  rcases eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · exact absurd rfl hPinf
  · set R_rest : k[X] := ∏ j ∈ Finset.univ.erase i, f j
    have hrest : R_rest ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf j
    have hsplit : F_prod = f i * R_rest :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
    have hord_i : 0 ≤ (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) (f i)) := by
      rw [ord_adicOfIrreducible_algebraMap hq]
      exact Nat.cast_nonneg _
    have hord_r : 0 ≤ (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) R_rest) := by
      rw [ord_adicOfIrreducible_algebraMap hq]
      exact Nat.cast_nonneg _
    have hord_prod : (adicOfIrreducible hq).ord (z : RatFunc k) =
        (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) (f i)) +
          (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) R_rest) := by
      simp only [z, Units.val_mk0, hsplit, map_mul]
      exact (adicOfIrreducible hq).ord_mul (RatFunc.algebraMap_ne_zero (hf i))
        (RatFunc.algebraMap_ne_zero hrest)
    rw [Units.val_mk0]
    omega

end RatFuncSUnits

end Place

/-! ### 2. Extended global height and polynomial evaluation height -/

namespace Divisor

section GlobalHeight

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Negating a unit `u : Fˣ` (`Units.mk0` form) preserves its global height. -/
@[simp]
theorem globalHeight_neg (hF : IsFunctionField k F) (u : Fˣ) :
    globalHeight hF (Units.mk0 (-(u : F)) (neg_ne_zero.mpr u.ne_zero)) = globalHeight hF u := by
  have hpoles : poles hF (Units.mk0 (-(u : F)) (neg_ne_zero.mpr u.ne_zero)) = poles hF u :=
    WeilDivisor.ext fun P ↦ by rw [coeff_poles, coeff_poles, Units.val_mk0, P.ord_neg]
  rw [globalHeight_def, globalHeight_def, hpoles]

@[simp]
theorem globalHeight_neg_units (hF : IsFunctionField k F) (u : Fˣ) :
    globalHeight hF (-u) = globalHeight hF u := by
  have heq : (-u : Fˣ) = Units.mk0 (-(u : F)) (neg_ne_zero.mpr u.ne_zero) := Units.ext rfl
  rw [heq, globalHeight_neg]

/-- Multiplying a unit by an algebraic unit over `k` leaves its global height unchanged. -/
theorem globalHeight_mul_of_isAlgebraic (hF : IsFunctionField k F) {c : Fˣ}
    (hc : IsAlgebraic k (c : F)) (u : Fˣ) :
    globalHeight hF (c * u) = globalHeight hF u := by
  have hpoles : poles hF (c * u) = poles hF u := WeilDivisor.ext fun P ↦ by
    rw [coeff_poles, coeff_poles, Units.val_mul, P.ord_mul c.ne_zero u.ne_zero,
      P.ord_eq_zero_of_isAlgebraic hc, zero_add]
  rw [globalHeight_def, globalHeight_def, hpoles]

/-- Quotient triangle inequality for global height: `h(u / v) ≤ h(u) + h(v)`. -/
theorem globalHeight_div_le (hF : IsFunctionField k F) (u v : Fˣ) :
    globalHeight hF (u / v) ≤ globalHeight hF u + globalHeight hF v := by
  rw [div_eq_mul_inv, ← globalHeight_inv hF v]
  exact globalHeight_mul_le hF u v⁻¹

/-- Reverse multiplicative triangle inequality: `h(u) - h(v) ≤ h(u * v)` in `ℤ`. -/
theorem globalHeight_sub_le_mul (hF : IsFunctionField k F) (u v : Fˣ) :
    (globalHeight hF u : ℤ) - globalHeight hF v ≤ globalHeight hF (u * v) := by
  have hle := globalHeight_mul_le hF (u * v) v⁻¹
  rw [mul_inv_cancel_right, globalHeight_inv] at hle
  omega

/-- Reverse additive triangle inequality: `h(u) - h(v) ≤ h(u + v)` in `ℤ` when `u + v ≠ 0`. -/
theorem globalHeight_sub_le_add (hF : IsFunctionField k F) {u v : Fˣ} (huv : (u : F) + v ≠ 0) :
    (globalHeight hF u : ℤ) - globalHeight hF v ≤
      globalHeight hF (Units.mk0 ((u : F) + v) huv) := by
  set w : Fˣ := Units.mk0 ((u : F) + v) huv
  have hwv : (w : F) + (-v : Fˣ) ≠ 0 := by
    rw [Units.val_mk0, Units.val_neg, add_neg_cancel_right]
    exact u.ne_zero
  have hwu : Units.mk0 ((w : F) + (-v : Fˣ)) hwv = u :=
    Units.ext (by simp [w])
  have hle := globalHeight_add_le hF hwv
  rw [hwu, globalHeight_neg_units] at hle
  omega

/-- Over an algebraically closed constant field `k`, the global height of `u : Fˣ` equals
`- ∑ P ∈ (principal hF u).support, min 0 (P.ord (u : F))`. -/
theorem natCast_globalHeight_eq_neg_sum_min_ord_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) (u : Fˣ) :
    (globalHeight hF u : ℤ) = - ∑ P ∈ (principal hF u).support, min 0 (P.ord (u : F)) := by
  rw [natCast_globalHeight_eq_degree_poles, degree_apply_of_isAlgClosed hF]
  have hsub : (poles hF u).support ⊆ (principal hF u).support := fun P hP ↦ by
    rw [mem_support_principal_iff]
    exact ((mem_support_poles_iff hF).mp hP).ne
  rw [Finset.sum_subset hsub fun P _ hP ↦ Finsupp.notMem_support_iff.mp hP,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  change (poles hF u).coeff P = -min 0 (P.ord (u : F))
  rw [coeff_poles]
  omega

/-- Over an algebraically closed constant field `k`, the global height of `u : Fˣ` equals
`∑ P ∈ (principal hF u).support, max 0 (P.ord (u : F))`. -/
theorem natCast_globalHeight_eq_sum_max_ord_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) (u : Fˣ) :
    (globalHeight hF u : ℤ) = ∑ P ∈ (principal hF u).support, max 0 (P.ord (u : F)) := by
  rw [natCast_globalHeight_eq_degree_zeros, degree_apply_of_isAlgClosed hF]
  have hsub : (zeros hF u).support ⊆ (principal hF u).support := fun P hP ↦ by
    rw [mem_support_principal_iff]
    exact ((mem_support_zeros_iff hF).mp hP).ne'
  rw [Finset.sum_subset hsub fun P _ hP ↦ Finsupp.notMem_support_iff.mp hP]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  change (zeros hF u).coeff P = max 0 (P.ord (u : F))
  rw [coeff_zeros]
  omega

/-- Evaluating a nonzero polynomial `A : k[X]` at an element transcendental over `k` yields a
nonzero element. -/
theorem aeval_ne_zero_of_transcendental {x : F} (hx : Transcendental k x) {A : k[X]}
    (hA : A ≠ 0) :
    Polynomial.aeval x A ≠ 0 :=
  fun h0 ↦ hx ⟨A, hA, h0⟩

private lemma ord_aeval_ge_of_ord_neg {P : Place k F} {x : F} (hx : P.ord x < 0) {m : ℕ}
    {B : k[X]} (hm : B.natDegree ≤ m) (hBx : Polynomial.aeval x B ≠ 0) :
    (m : ℤ) * P.ord x ≤ P.ord (Polynomial.aeval x B) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxinv_mem : x⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv]
    omega
  have hmem : (x⁻¹) ^ m * Polynomial.aeval x B ∈ P.integers := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine P.integers.sum_mem fun i hi ↦ ?_
    have him : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    have hrew : (x⁻¹) ^ m * (B.coeff i • x ^ i) =
        algebraMap k F (B.coeff i) * (x⁻¹) ^ (m - i) := by
      rw [Algebra.smul_def]
      have hm_eq : (x⁻¹) ^ m = (x⁻¹) ^ (m - i) * (x⁻¹) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel him]
      rw [hm_eq]
      have hcancel : (x⁻¹) ^ i * x ^ i = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
      calc (x⁻¹) ^ (m - i) * (x⁻¹) ^ i * (algebraMap k F (B.coeff i) * x ^ i)
          = algebraMap k F (B.coeff i) * (x⁻¹) ^ (m - i) * ((x⁻¹) ^ i * x ^ i) := by ring
        _ = algebraMap k F (B.coeff i) * (x⁻¹) ^ (m - i) := by rw [hcancel, mul_one]
    rw [hrew]
    exact mul_mem (P.algebraMap_mem_integers (B.coeff i)) (pow_mem hxinv_mem (m - i))
  have hnonneg := P.mem_integers_iff_ord_nonneg.mp hmem
  rw [P.ord_mul (pow_ne_zero m (inv_ne_zero hx0)) hBx, P.ord_pow, P.ord_inv] at hnonneg
  linarith

private lemma ord_aeval_of_ord_neg {P : Place k F} {x : F} (hx : P.ord x < 0) {A : k[X]}
    (hA : A ≠ 0) :
    Polynomial.aeval x A ≠ 0 ∧ P.ord (Polynomial.aeval x A) = A.natDegree * P.ord x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  set d := A.natDegree
  set t : F := algebraMap k F A.leadingCoeff * x ^ d
  set r : F := Polynomial.aeval x A.eraseLead
  have hlead : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA
  have ht0 : t ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hlead) (pow_ne_zero d hx0)
  have hord_t : P.ord t = d * P.ord x := by
    rw [P.ord_mul ((map_ne_zero _).mpr hlead) (pow_ne_zero d hx0),
      P.ord_algebraMap A.leadingCoeff, P.ord_pow, zero_add]
  have hdecomp : Polynomial.aeval x A = t + r := by
    conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow A]
    rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, add_comm]
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hdecomp, hr0, add_zero]
    exact ⟨ht0, hord_t⟩
  · have herase_ne : A.eraseLead ≠ 0 := fun h ↦ hr0 (by simp [r, h])
    have hlt : A.eraseLead.natDegree < d :=
      (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero A).resolve_right herase_ne
    have hd1 : 1 ≤ d := by omega
    have hord_r := ord_aeval_ge_of_ord_neg hx (m := d - 1) (by omega) hr0
    have hstrict : P.ord t < P.ord r := by
      rw [hord_t]
      have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub hd1
      rw [hsub] at hord_r
      linarith
    have htr0 : t + r ≠ 0 := fun h0 ↦ by
      have heq : r = -t := eq_neg_of_add_eq_zero_right h0
      rw [heq, P.ord_neg] at hstrict
      exact lt_irrefl _ hstrict
    rw [hdecomp]
    exact ⟨htr0, by
      rw [P.ord_add_eq_min_of_ord_ne ht0 hr0 hstrict.ne, min_eq_left hstrict.le, hord_t]⟩

/-- **Polynomial evaluation pole-divisor formula**: for any `u : Fˣ` and nonzero `A : k[X]` with
`Polynomial.aeval (u : F) A ≠ 0`, `poles hF (A(u)) = A.natDegree • poles hF u`. -/
theorem poles_aeval (hF : IsFunctionField k F) (u : Fˣ) {A : k[X]} (hA : A ≠ 0)
    (hAu : Polynomial.aeval (u : F) A ≠ 0) :
    poles hF (Units.mk0 (Polynomial.aeval (u : F) A) hAu) = A.natDegree • poles hF u :=
  WeilDivisor.ext fun P ↦ by
    rw [coeff_poles, WeilDivisor.coeff_nsmul, coeff_poles, Units.val_mk0]
    rcases lt_or_ge (P.ord (u : F)) 0 with hu_neg | hu_nonneg
    · rw [(ord_aeval_of_ord_neg hu_neg hA).2]
      have hd0 : (0 : ℤ) ≤ A.natDegree := Nat.cast_nonneg _
      have hprod_nonpos : (A.natDegree : ℤ) * P.ord (u : F) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd0 hu_neg.le
      rw [sup_eq_left.mpr (by linarith), sup_eq_left.mpr (by linarith), mul_neg]
    · have hu_val : P.valuation (u : F) ≤ 1 :=
        P.mem_integers_iff.mp (P.mem_integers_iff_ord_nonneg.mpr hu_nonneg)
      have hA_val : P.valuation (Polynomial.aeval (u : F) A) ≤ 1 :=
        P.valuation.aeval_le_one (fun r ↦ P.mem_integers_iff.mp (P.algebraMap_mem_integers r))
          hu_val A
      have hA_nonneg : 0 ≤ P.ord (Polynomial.aeval (u : F) A) :=
        P.mem_integers_iff_ord_nonneg.mp (P.mem_integers_iff.mpr hA_val)
      rw [sup_eq_right.mpr (by omega), sup_eq_right.mpr (by omega), mul_zero]

/-- **Polynomial evaluation height formula**: for any `u : Fˣ` and nonzero `A : k[X]` with
`Polynomial.aeval (u : F) A ≠ 0`, `h(A(u)) = deg(A) * h(u)`. -/
theorem globalHeight_aeval (hF : IsFunctionField k F) (u : Fˣ) {A : k[X]} (hA : A ≠ 0)
    (hAu : Polynomial.aeval (u : F) A ≠ 0) :
    globalHeight hF (Units.mk0 (Polynomial.aeval (u : F) A) hAu) =
      A.natDegree * globalHeight hF u := by
  have hcast : (globalHeight hF (Units.mk0 (Polynomial.aeval (u : F) A) hAu) : ℤ) =
      (A.natDegree * globalHeight hF u : ℕ) := by
    rw [natCast_globalHeight_eq_degree_poles, poles_aeval hF u hA hAu, map_nsmul, nsmul_eq_mul,
      ← natCast_globalHeight_eq_degree_poles, Nat.cast_mul]
  exact_mod_cast hcast

/-- On `RatFunc k`, the global height of a nonzero polynomial `p : k[X]` equals `p.natDegree`. -/
@[simp]
theorem globalHeight_algebraMap_polynomial {p : k[X]} (hp : p ≠ 0) :
    globalHeight (IsFunctionField.ratFunc k)
        (Units.mk0 (algebraMap k[X] (RatFunc k) p) (RatFunc.algebraMap_ne_zero hp)) =
      p.natDegree := by
  have hcast : (globalHeight (IsFunctionField.ratFunc k)
      (Units.mk0 (algebraMap k[X] (RatFunc k) p) (RatFunc.algebraMap_ne_zero hp)) : ℤ) =
      (p.natDegree : ℤ) := by
    rw [natCast_globalHeight_eq_degree_zeros, degree_zeros_algebraMap hp]
  exact_mod_cast hcast

/-- The **extended global height** $\widehat{h}_{F/k}(f) \in \mathbb{N} \cup \{\infty\}$ on all of
`F`, taking value `⊤` at `0` and `(globalHeight hF (Units.mk0 f hf) : WithTop ℕ)` for `f ≠ 0`. -/
def extGlobalHeight (hF : IsFunctionField k F) (f : F) : WithTop ℕ :=
  let _ := Classical.propDecidable (f = 0)
  if hf : f = 0 then ⊤ else (globalHeight hF (Units.mk0 f hf) : WithTop ℕ)

/-- Definitional formula for `TauCeti.Divisor.extGlobalHeight`. -/
theorem extGlobalHeight_def (hF : IsFunctionField k F) (f : F) [Decidable (f = 0)] :
    extGlobalHeight hF f =
      if hf : f = 0 then ⊤ else (globalHeight hF (Units.mk0 f hf) : WithTop ℕ) := by
  rw [extGlobalHeight]
  split_ifs <;> rfl

@[simp]
theorem extGlobalHeight_zero (hF : IsFunctionField k F) :
    extGlobalHeight hF (0 : F) = ⊤ := by
  classical
  rw [extGlobalHeight_def]
  simp

/-- For `f ≠ 0`, `extGlobalHeight hF f` equals `(globalHeight hF (Units.mk0 f hf) : WithTop ℕ)`. -/
theorem extGlobalHeight_of_ne_zero (hF : IsFunctionField k F) {f : F} (hf : f ≠ 0) :
    extGlobalHeight hF f = (globalHeight hF (Units.mk0 f hf) : WithTop ℕ) := by
  classical
  rw [extGlobalHeight_def]
  simp [hf]

@[simp]
theorem extGlobalHeight_coe_units (hF : IsFunctionField k F) (u : Fˣ) :
    extGlobalHeight hF (u : F) = (globalHeight hF u : WithTop ℕ) := by
  rw [extGlobalHeight_of_ne_zero hF u.ne_zero]
  have heq : Units.mk0 (u : F) u.ne_zero = u := Units.ext rfl
  rw [heq]

@[simp]
theorem extGlobalHeight_eq_top_iff (hF : IsFunctionField k F) {f : F} :
    extGlobalHeight hF f = ⊤ ↔ f = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [extGlobalHeight_of_ne_zero hF hf]
    simp [hf]

/-- An element `f : F` has finite extended global height (`extGlobalHeight hF f < ⊤`) if and only
if `f ≠ 0`. -/
theorem extGlobalHeight_lt_top_iff (hF : IsFunctionField k F) {f : F} :
    extGlobalHeight hF f < ⊤ ↔ f ≠ 0 := by
  rw [lt_top_iff_ne_top, ne_eq, extGlobalHeight_eq_top_iff]

@[simp]
theorem extGlobalHeight_neg (hF : IsFunctionField k F) (f : F) :
    extGlobalHeight hF (-f) = extGlobalHeight hF f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [extGlobalHeight_of_ne_zero hF (neg_ne_zero.mpr hf), extGlobalHeight_of_ne_zero hF hf]
    have heq : Units.mk0 (-f) (neg_ne_zero.mpr hf) = -(Units.mk0 f hf) := Units.ext rfl
    rw [heq, globalHeight_neg_units]

/-- For `f ≠ 0`, inverting `f` preserves `extGlobalHeight hF f`. -/
theorem extGlobalHeight_inv (hF : IsFunctionField k F) {f : F} (hf : f ≠ 0) :
    extGlobalHeight hF f⁻¹ = extGlobalHeight hF f := by
  rw [extGlobalHeight_of_ne_zero hF (inv_ne_zero hf), extGlobalHeight_of_ne_zero hF hf]
  have heq : Units.mk0 f⁻¹ (inv_ne_zero hf) = (Units.mk0 f hf)⁻¹ := Units.ext rfl
  rw [heq, globalHeight_inv]

/-- Multiplicative triangle inequality for extended global height on all of `F`. -/
theorem extGlobalHeight_mul_le (hF : IsFunctionField k F) (f g : F) :
    extGlobalHeight hF (f * g) ≤ extGlobalHeight hF f + extGlobalHeight hF g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [extGlobalHeight_of_ne_zero hF (mul_ne_zero hf hg), extGlobalHeight_of_ne_zero hF hf,
    extGlobalHeight_of_ne_zero hF hg]
  have heq : Units.mk0 (f * g) (mul_ne_zero hf hg) = Units.mk0 f hf * Units.mk0 g hg :=
    Units.ext rfl
  rw [heq]
  exact_mod_cast globalHeight_mul_le hF (Units.mk0 f hf) (Units.mk0 g hg)

/-- Additive triangle inequality for extended global height when `f + g ≠ 0`. -/
theorem extGlobalHeight_add_le (hF : IsFunctionField k F) {f g : F} (hfg : f + g ≠ 0) :
    extGlobalHeight hF (f + g) ≤ extGlobalHeight hF f + extGlobalHeight hF g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [extGlobalHeight_of_ne_zero hF hfg, extGlobalHeight_of_ne_zero hF hf,
    extGlobalHeight_of_ne_zero hF hg]
  exact_mod_cast globalHeight_add_le hF (u := Units.mk0 f hf) (v := Units.mk0 g hg) hfg

/-- Integer-power scaling `ĥ(f ^ n) = |n| * ĥ(f)` of extended global height for `f ≠ 0`. -/
theorem extGlobalHeight_zpow (hF : IsFunctionField k F) {f : F} (hf : f ≠ 0) (n : ℤ) :
    extGlobalHeight hF (f ^ n) = n.natAbs * extGlobalHeight hF f := by
  rw [extGlobalHeight_of_ne_zero hF (zpow_ne_zero n hf), extGlobalHeight_of_ne_zero hF hf]
  have heq : Units.mk0 (f ^ n) (zpow_ne_zero n hf) = (Units.mk0 f hf) ^ n := by
    ext
    simp
  rw [heq, globalHeight_zpow]
  rfl

/-- For `f ≠ 0`, `extGlobalHeight hF f = 0` holds if and only if `f` is algebraic over `k`. -/
theorem extGlobalHeight_eq_zero_iff_isAlgebraic (hF : IsFunctionField k F) {f : F} (hf : f ≠ 0) :
    extGlobalHeight hF f = 0 ↔ IsAlgebraic k f := by
  rw [extGlobalHeight_of_ne_zero hF hf]
  have hiff : ((globalHeight hF (Units.mk0 f hf) : WithTop ℕ) = 0) ↔
      globalHeight hF (Units.mk0 f hf) = 0 := by
    norm_cast
  rw [hiff, globalHeight_eq_zero_iff_isAlgebraic, Units.val_mk0]

/-- Over an exact constant field `k`, for `f ≠ 0`, `extGlobalHeight hF f = 0` holds if and only if
`f ∈ Set.range (algebraMap k F)`. -/
theorem extGlobalHeight_eq_zero_iff_mem_range_algebraMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {f : F} (hf : f ≠ 0) :
    extGlobalHeight hF f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  rw [extGlobalHeight_eq_zero_iff_isAlgebraic hF hf, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]

/-- Polynomial evaluation height formula for `extGlobalHeight` when `f ≠ 0`, `A ≠ 0`, and
`Polynomial.aeval f A ≠ 0`. -/
theorem extGlobalHeight_aeval (hF : IsFunctionField k F) {f : F} (hf : f ≠ 0) {A : k[X]}
    (hA : A ≠ 0) (hAf : Polynomial.aeval f A ≠ 0) :
    extGlobalHeight hF (Polynomial.aeval f A) = A.natDegree * extGlobalHeight hF f := by
  rw [extGlobalHeight_of_ne_zero hF hAf, extGlobalHeight_of_ne_zero hF hf]
  have heq : Units.mk0 (Polynomial.aeval ((Units.mk0 f hf : Fˣ) : F) A) hAf =
      Units.mk0 (Polynomial.aeval f A) hAf := Units.ext rfl
  have hgh := globalHeight_aeval hF (Units.mk0 f hf) hA hAf
  rw [heq] at hgh
  rw [hgh]
  rfl

end GlobalHeight

end Divisor

/-! ### 3. Linear circuits, Whitney transitivity, and nondegenerate connectivity -/

section LinearCircuits

/-- A finite subset `C : Finset ι` is a **minimal dependent subset** (or **linear circuit**) for a
family `v : ι → F` over `k` if `v` is linearly dependent on `C` and linearly independent on every
strict subset `(C : Set ι) \ {x}` for `x ∈ C`. -/
def IsMinimalDependent (k : Type*) {ι F : Type*} [Field k] [AddCommGroup F] [Module k F]
    (v : ι → F) (C : Finset ι) : Prop :=
  ¬ LinearIndependent k (fun i : C ↦ v i) ∧
    ∀ x ∈ C, LinearIndependent k (fun i : ↥((C : Set ι) \ {x}) ↦ v i.val)

/-- Definitional formula for `TauCeti.IsMinimalDependent`. -/
theorem isMinimalDependent_def (k : Type*) {ι F : Type*} [Field k] [AddCommGroup F] [Module k F]
    (v : ι → F) (C : Finset ι) :
    IsMinimalDependent k v C =
      (¬ LinearIndependent k (fun i : C ↦ v i) ∧
        ∀ x ∈ C, LinearIndependent k (fun i : ↥((C : Set ι) \ {x}) ↦ v i.val)) := by
  rw [IsMinimalDependent]

@[simp, grind =]
theorem isMinimalDependent_iff (k : Type*) {ι F : Type*} [Field k] [AddCommGroup F] [Module k F]
    {v : ι → F} {C : Finset ι} :
    IsMinimalDependent k v C ↔
      (¬ LinearIndependent k (fun i : C ↦ v i) ∧
        ∀ x ∈ C, LinearIndependent k (fun i : ↥((C : Set ι) \ {x}) ↦ v i.val)) :=
  Iff.rfl

private lemma isMinimalDependent_not_subset {k ι F : Type*} [Field k] [AddCommGroup F] [Module k F]
    {v : ι → F} {C₁ C₂ : Finset ι}
    (hC₁ : IsMinimalDependent k v C₁) (hC₂ : IsMinimalDependent k v C₂) {x : ι} (hx : x ∈ C₁)
    (hx2 : x ∉ C₂) :
    ¬ C₂ ⊆ C₁ := by
  intro hsub
  have hli : LinearIndependent k (fun i : C₂ ↦ v i) :=
    (hC₁.2 x hx).comp (fun i : C₂ ↦ ⟨i.val, hsub i.property, fun h ↦ hx2 (h ▸ i.property)⟩)
      fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact hC₂.1 hli

private lemma linearIndependent_coe_finset_iff {k ι F : Type*} [Field k] [AddCommGroup F]
    [Module k F] {v : ι → F} {S : Finset ι} :
    LinearIndependent k (fun i : S ↦ v i) ↔
      ∀ c : ι → k, ∑ i ∈ S, c i • v i = 0 → ∀ i ∈ S, c i = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h c hsum i hi ↦ h (fun j ↦ c j.val)
      (by rwa [Finset.sum_coe_sort S fun j ↦ c j • v j]) ⟨i, hi⟩,
    fun h g hg j ↦ ?_⟩
  simpa [j.property] using h (fun i ↦ if hi : i ∈ S then g ⟨i, hi⟩ else 0)
    (by
      rw [← Finset.sum_coe_sort S fun x ↦ (if hx : x ∈ S then g ⟨x, hx⟩ else 0) • v x]
      refine Eq.trans ?_ hg
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.property]) j.val j.property

private lemma linearIndependent_diff_singleton_iff {k ι F : Type*} [Field k] [AddCommGroup F]
    [Module k F] [DecidableEq ι] {v : ι → F} {C : Finset ι} {x : ι} :
    LinearIndependent k (fun j : ↥((C : Set ι) \ {x}) ↦ v j.val) ↔
      LinearIndependent k (fun j : ↥(C.erase x) ↦ v j.val) := by
  let e : ↥((C : Set ι) \ {x}) ≃ ↥(C.erase x) :=
    { toFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property.2, j.property.1⟩⟩
      invFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).2,
        (Finset.mem_erase.mp j.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨fun h ↦ h.comp e.symm e.symm.injective, fun h ↦ h.comp e e.injective⟩

/-- A minimal dependent subset `C` of `v` admits a linear relation `∑ i ∈ C, c i • v i = 0` whose
coefficients are nonzero on all of `C`. -/
theorem exists_coeff_sum_eq_zero_of_isMinimalDependent {k ι F : Type*} [Field k]
    [AddCommGroup F] [Module k F] {v : ι → F} {C : Finset ι} (hC : IsMinimalDependent k v C) :
    ∃ c : ι → k, (∀ i ∈ C, c i ≠ 0) ∧ ∑ i ∈ C, c i • v i = 0 := by
  classical
  have hdep := hC.1
  rw [linearIndependent_coe_finset_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, i₀, hi₀C, hci₀⟩ := hdep
  refine ⟨c, fun i hiC hci0 ↦ ?_, hsum⟩
  have hsum_erase : ∑ j ∈ C.erase i, c j • v j = 0 := by
    rwa [← Finset.add_sum_erase C (fun j ↦ c j • v j) hiC, hci0, zero_smul, zero_add] at hsum
  have hne : i₀ ≠ i := fun heq ↦ hci₀ (heq ▸ hci0)
  have hli := linearIndependent_coe_finset_iff.mp
    (linearIndependent_diff_singleton_iff.mp (hC.2 i hiC))
  exact hci₀ (hli c hsum_erase i₀ (Finset.mem_erase.mpr ⟨hne, hi₀C⟩))

/-- **Circuit extraction**: if `∑ i ∈ J, c i • v i = 0` and `a ∈ J` with `c a ≠ 0`, then there
exists a minimal dependent subset (circuit) `C ⊆ J` with `a ∈ C`. -/
theorem exists_isMinimalDependent_subset_of_sum_eq_zero {k ι F : Type*} [Field k]
    [AddCommGroup F] [Module k F] {v : ι → F} {J : Finset ι} {c : ι → k}
    (hsum : ∑ i ∈ J, c i • v i = 0) {a : ι} (haJ : a ∈ J) (hca : c a ≠ 0) :
    ∃ C ⊆ J, a ∈ C ∧ IsMinimalDependent k v C := by
  classical
  let S : Finset (Finset ι) :=
    J.powerset.filter fun C ↦ a ∈ C ∧ ∃ b : ι → k, b a ≠ 0 ∧ ∑ j ∈ C, b j • v j = 0
  have hJmem : J ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, haJ, c, hca, hsum⟩
  obtain ⟨C, hCmem, hCmin⟩ := S.exists_min_image Finset.card ⟨J, hJmem⟩
  obtain ⟨hCJ_pow, haC, b, hba, hbsum⟩ := Finset.mem_filter.mp hCmem
  have hCJ : C ⊆ J := Finset.mem_powerset.mp hCJ_pow
  refine ⟨C, hCJ, haC, ?_, fun x hxC ↦ ?_⟩
  · rw [linearIndependent_coe_finset_iff]
    exact fun hli ↦ hba (hli b hbsum a haC)
  · rw [linearIndependent_diff_singleton_iff, linearIndependent_coe_finset_iff]
    intro d hdsum i hi
    by_contra hdi
    obtain ⟨hix, hiC⟩ := Finset.mem_erase.mp hi
    let d' : ι → k := fun j ↦ if j = x then 0 else d j
    have hd'_erase : ∑ j ∈ C.erase x, d' j • v j = 0 := by
      rw [← hdsum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [d', (Finset.mem_erase.mp hj).1]
    have hd'_sum : ∑ j ∈ C, d' j • v j = 0 := by
      rw [← Finset.add_sum_erase C _ hxC, hd'_erase, add_zero]
      simp [d']
    have hd'i : d' i ≠ 0 := by simpa [d', hix] using hdi
    by_cases hda : d' a = 0
    · let α : k := b i * (d' i)⁻¹
      let b' : ι → k := fun j ↦ b j - α * d' j
      have hb'a : b' a ≠ 0 := by simpa [b', hda] using hba
      have haCi : a ∈ C.erase i :=
        Finset.mem_erase.mpr ⟨fun h ↦ hd'i (h ▸ hda), haC⟩
      have hb'_sum : ∑ j ∈ C.erase i, b' j • v j = 0 := by
        have hC_sum : ∑ j ∈ C, b' j • v j = 0 := by
          simp_rw [b', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hbsum,
            hd'_sum, smul_zero, sub_zero]
        have hb'i : b' i = 0 := by simp [b', α, mul_assoc, inv_mul_cancel₀ hd'i]
        rwa [← Finset.add_sum_erase C _ hiC, hb'i, zero_smul, zero_add] at hC_sum
      have hmem' : C.erase i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i C).trans hCJ), haCi, b', hb'a, hb'_sum⟩
      have hcard := hCmin (C.erase i) hmem'
      have hlt := Finset.card_erase_lt_of_mem hiC
      omega
    · have haCx : a ∈ C.erase x :=
        Finset.mem_erase.mpr ⟨fun h ↦ hda (by simp [d', h]), haC⟩
      have hmem' : C.erase x ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x C).trans hCJ), haCx, d', hda, hd'_erase⟩
      have hcard := hCmin (C.erase x) hmem'
      have hlt := Finset.card_erase_lt_of_mem hxC
      omega

/-- **Circuit extraction** (nonzero-support form): if `∑ i ∈ J, c i • v i = 0` and `a ∈ J` with
`c a ≠ 0`, then there exists a minimal dependent subset `C ⊆ J` with `∀ i ∈ C, c i ≠ 0` and
`a ∈ C`. -/
theorem exists_isMinimalDependent_subset_and_ne_zero_of_sum_eq_zero {k ι F : Type*} [Field k]
    [AddCommGroup F] [Module k F] {v : ι → F} {J : Finset ι} {c : ι → k}
    (hsum : ∑ i ∈ J, c i • v i = 0) {a : ι} (haJ : a ∈ J) (hca : c a ≠ 0) :
    ∃ C ⊆ J, (∀ i ∈ C, c i ≠ 0) ∧ a ∈ C ∧ IsMinimalDependent k v C := by
  classical
  let J₀ : Finset ι := J.filter fun i ↦ c i ≠ 0
  have hsum₀ : ∑ i ∈ J₀, c i • v i = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ J) fun i hi hi₀ ↦ ?_, hsum]
    have hci : c i = 0 := by
      by_contra hne
      exact hi₀ (Finset.mem_filter.mpr ⟨hi, hne⟩)
    simp [hci]
  obtain ⟨C, hCJ₀, haC, hC⟩ := exists_isMinimalDependent_subset_of_sum_eq_zero hsum₀
    (Finset.mem_filter.mpr ⟨haJ, hca⟩) hca
  exact ⟨C, hCJ₀.trans (Finset.filter_subset _ J),
    fun i hi ↦ (Finset.mem_filter.mp (hCJ₀ hi)).2, haC, hC⟩

/-- **Circuit elimination**: if `C₁` and `C₂` are circuits, `x ∈ C₁ ∩ C₂`, and `a ∈ C₁ \ C₂`, then
there exists a circuit `C ⊆ (C₁ ∪ C₂).erase x` with `a ∈ C`. -/
theorem exists_isMinimalDependent_elim {k ι F : Type*} [Field k] [AddCommGroup F] [Module k F]
    [DecidableEq ι] {v : ι → F} {C₁ C₂ : Finset ι}
    (hC₁ : IsMinimalDependent k v C₁) (hC₂ : IsMinimalDependent k v C₂) {x a : ι}
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) (ha₁ : a ∈ C₁) (ha₂ : a ∉ C₂) :
    ∃ C ⊆ (C₁ ∪ C₂).erase x, a ∈ C ∧ IsMinimalDependent k v C := by
  obtain ⟨c₁, hc₁ne, hc₁sum⟩ := exists_coeff_sum_eq_zero_of_isMinimalDependent hC₁
  obtain ⟨c₂, hc₂ne, hc₂sum⟩ := exists_coeff_sum_eq_zero_of_isMinimalDependent hC₂
  let d₁ : ι → k := fun i ↦ if i ∈ C₁ then c₁ i else 0
  let d₂ : ι → k := fun i ↦ if i ∈ C₂ then c₂ i else 0
  let U : Finset ι := C₁ ∪ C₂
  have hd₁ : ∑ i ∈ U, d₁ i • v i = 0 := by
    rw [← Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by simp [d₁, hi]]
    rw [← hc₁sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [d₁, hi]
  have hd₂ : ∑ i ∈ U, d₂ i • v i = 0 := by
    rw [← Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by simp [d₂, hi]]
    rw [← hc₂sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [d₂, hi]
  let c : ι → k := fun i ↦ c₂ x * d₁ i - c₁ x * d₂ i
  have hsum : ∑ i ∈ U.erase x, c i • v i = 0 := by
    have hU : ∑ i ∈ U, c i • v i = 0 := by
      simp_rw [c, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hd₁, hd₂,
        smul_zero, sub_zero]
    have hxU : x ∈ U := Finset.mem_union_left C₂ hx₁
    have hcx : c x = 0 := by
      simp [c, d₁, d₂, hx₁, hx₂]
      ring
    rwa [← Finset.add_sum_erase U (fun i ↦ c i • v i) hxU, hcx, zero_smul, zero_add] at hU
  have hax : a ≠ x := fun h ↦ ha₂ (h ▸ hx₂)
  have haU : a ∈ U.erase x := Finset.mem_erase.mpr ⟨hax, Finset.mem_union_left C₂ ha₁⟩
  have hca : c a ≠ 0 := by
    simp only [c, d₁, d₂, ha₁, ha₂, ↓reduceIte, mul_zero, sub_zero]
    exact mul_ne_zero (hc₂ne x hx₂) (hc₁ne a ha₁)
  exact exists_isMinimalDependent_subset_of_sum_eq_zero hsum haU hca

private theorem exists_isMinimalDependent_mem_both_aux {k F ι : Type*} [Field k]
    [AddCommGroup F] [Module k F] [DecidableEq ι] {v : ι → F} :
    ∀ n : ℕ, ∀ C₁ C₂ : Finset ι, (C₁ ∪ C₂).card ≤ n →
      IsMinimalDependent k v C₁ → IsMinimalDependent k v C₂ →
      (C₁ ∩ C₂).Nonempty → ∀ {a b : ι}, a ∈ C₁ → b ∈ C₂ → a ≠ b →
      ∃ C ⊆ C₁ ∪ C₂, a ∈ C ∧ b ∈ C ∧ IsMinimalDependent k v C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C₁ C₂ hcard hC₁ hC₂ hinter a b ha₁ hb₂ hab
    by_cases ha₂ : a ∈ C₂
    · exact ⟨C₂, Finset.subset_union_right, ha₂, hb₂, hC₂⟩
    by_cases hb₁ : b ∈ C₁
    · exact ⟨C₁, Finset.subset_union_left, ha₁, hb₁, hC₁⟩
    obtain ⟨x, hx⟩ := hinter
    have hx₁ : x ∈ C₁ := (Finset.mem_inter.mp hx).1
    have hx₂ : x ∈ C₂ := (Finset.mem_inter.mp hx).2
    obtain ⟨C₃, hC₃sub, ha₃, hC₃⟩ := exists_isMinimalDependent_elim hC₁ hC₂ hx₁ hx₂ ha₁ ha₂
    by_cases hb₃ : b ∈ C₃
    · exact ⟨C₃, hC₃sub.trans (Finset.erase_subset x (C₁ ∪ C₂)), ha₃, hb₃, hC₃⟩
    have hx3 : x ∉ C₃ := fun h ↦ (Finset.mem_erase.mp (hC₃sub h)).1 rfl
    have hnot_sub : ¬ C₃ ⊆ C₁ := isMinimalDependent_not_subset hC₁ hC₃ hx₁ hx3
    obtain ⟨y, hy₃, hy₁⟩ := Finset.not_subset.mp hnot_sub
    have hy₂ : y ∈ C₂ := by
      have hyU := Finset.erase_subset x (C₁ ∪ C₂) (hC₃sub hy₃)
      exact (Finset.mem_union.mp hyU).resolve_left hy₁
    obtain ⟨C₅, hC₅sub, hb₅, hC₅⟩ := exists_isMinimalDependent_elim hC₂ hC₃ hy₂ hy₃ hb₂ hb₃
    have hy5 : y ∉ C₅ := fun h ↦ (Finset.mem_erase.mp (hC₅sub h)).1 rfl
    have hnot_sub5 : ¬ C₅ ⊆ C₂ := isMinimalDependent_not_subset hC₂ hC₅ hy₂ hy5
    obtain ⟨z, hz₅, hz₂⟩ := Finset.not_subset.mp hnot_sub5
    have hz₁ : z ∈ C₁ := by
      have hz23 := Finset.erase_subset y (C₂ ∪ C₃) (hC₅sub hz₅)
      have hz₃ : z ∈ C₃ := (Finset.mem_union.mp hz23).resolve_left hz₂
      have hzU := Finset.erase_subset x (C₁ ∪ C₂) (hC₃sub hz₃)
      exact (Finset.mem_union.mp hzU).resolve_right hz₂
    have hU5_sub : C₁ ∪ C₅ ⊆ (C₁ ∪ C₂).erase y := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl
        rcases Finset.mem_union.mp hw with hw₁ | hw₅
        · exact hy₁ hw₁
        · exact hy5 hw₅
      · rcases Finset.mem_union.mp hw with hw₁ | hw₅
        · exact Finset.mem_union_left C₂ hw₁
        · have hw23 := Finset.erase_subset y (C₂ ∪ C₃) (hC₅sub hw₅)
          rcases Finset.mem_union.mp hw23 with hw₂ | hw₃
          · exact Finset.mem_union_right C₁ hw₂
          · exact Finset.erase_subset x (C₁ ∪ C₂) (hC₃sub hw₃)
    have hlt_card : (C₁ ∪ C₅).card < n := by
      have h1 : (C₁ ∪ C₅).card ≤ ((C₁ ∪ C₂).erase y).card := Finset.card_le_card hU5_sub
      have h2 : ((C₁ ∪ C₂).erase y).card < (C₁ ∪ C₂).card :=
        Finset.card_erase_lt_of_mem (Finset.mem_union_right C₁ hy₂)
      omega
    obtain ⟨C, hCsub, haC, hbC, hC⟩ :=
      ih (C₁ ∪ C₅).card hlt_card C₁ C₅ le_rfl hC₁ hC₅ ⟨z, Finset.mem_inter.mpr ⟨hz₁, hz₅⟩⟩
        ha₁ hb₅ hab
    exact ⟨C, hCsub.trans (hU5_sub.trans (Finset.erase_subset y (C₁ ∪ C₂))), haC, hbC, hC⟩

/-- **Whitney circuit transitivity**: if `C₁` and `C₂` are minimal dependent subsets (linear
circuits) with `(C₁ ∩ C₂).Nonempty`, then for all `a ∈ C₁` and `b ∈ C₂` there exists a minimal
dependent subset `C ⊆ C₁ ∪ C₂` containing both `a` and `b`. -/
theorem exists_isMinimalDependent_mem_both_of_inter_nonempty {k F ι : Type*} [Field k]
    [AddCommGroup F] [Module k F] [DecidableEq ι] {v : ι → F} {C₁ C₂ : Finset ι}
    (hC₁ : IsMinimalDependent k v C₁) (hC₂ : IsMinimalDependent k v C₂)
    (hinter : (C₁ ∩ C₂).Nonempty) {a b : ι} (ha : a ∈ C₁) (hb : b ∈ C₂) :
    ∃ C ⊆ C₁ ∪ C₂, a ∈ C ∧ b ∈ C ∧ IsMinimalDependent k v C := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨C₁, Finset.subset_union_left, ha, ha, hC₁⟩
  · exact exists_isMinimalDependent_mem_both_aux (C₁ ∪ C₂).card C₁ C₂ le_rfl hC₁ hC₂ hinter ha hb
      hab

private lemma exists_relation_eq_zero_of_disjoint_circuits {k F ι : Type*} [Field k]
    [AddCommGroup F] [Module k F] [Fintype ι] [DecidableEq ι] {v : ι → F} {R : Finset ι}
    (hdisj : ∀ C : Finset ι, IsMinimalDependent k v C → (C ∩ R).Nonempty → C ⊆ R)
    (n : ℕ) (c : ι → k) (hcR : ∀ i ∈ R, c i = 1) (hc_sum : ∑ i, c i • v i = 0)
    (hcard : {i : ι | i ∉ R ∧ c i ≠ 0}.ncard ≤ n) :
    ∑ i ∈ R, v i = 0 := by
  classical
  induction n generalizing c with
  | zero =>
    have hzero : ∀ i ∉ R, c i = 0 := by
      intro i hiR
      by_contra hci
      have hpos : 0 < {i : ι | i ∉ R ∧ c i ≠ 0}.ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨i, hiR, hci⟩
      omega
    have hsumR : ∑ i ∈ R, c i • v i = 0 := by
      calc ∑ i ∈ R, c i • v i
          = ∑ i ∈ Finset.univ, c i • v i :=
              Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ by simp [hzero i hi]
        _ = 0 := hc_sum
    have hsumR1 : ∑ i ∈ R, v i = ∑ i ∈ R, c i • v i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hcR i hi, one_smul]
    rw [hsumR1, hsumR]
  | succ n ih =>
    by_cases hempty : {i : ι | i ∉ R ∧ c i ≠ 0} = ∅
    · refine ih c hcR hc_sum ?_
      simp [hempty]
    · obtain ⟨i₀, hi₀R, hci₀⟩ := Set.ne_empty_iff_nonempty.mp hempty
      obtain ⟨C, -, hcC, hi₀C, hC⟩ := exists_isMinimalDependent_subset_and_ne_zero_of_sum_eq_zero
        hc_sum (Finset.mem_univ i₀) hci₀
      have hCR_disj : ∀ x ∈ C, x ∉ R := fun x hxC hxR ↦
        hi₀R (hdisj C hC ⟨x, Finset.mem_inter.mpr ⟨hxC, hxR⟩⟩ hi₀C)
      obtain ⟨d, hdne, hdsum⟩ := exists_coeff_sum_eq_zero_of_isMinimalDependent hC
      let α : k := c i₀ * (d i₀)⁻¹
      let c' : ι → k := fun i ↦ c i - if i ∈ C then α * d i else 0
      have hc'R : ∀ i ∈ R, c' i = 1 := fun i hiR ↦ by
        have hiC : i ∉ C := fun hiC ↦ hCR_disj i hiC hiR
        simp [c', hiC, hcR i hiR]
      have hc'_sum : ∑ i, c' i • v i = 0 := by
        have hd_univ : ∑ i : ι, (if i ∈ C then α * d i else 0) • v i = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ C) fun i _ hi ↦ by simp [hi]]
          calc ∑ i ∈ C, (if i ∈ C then α * d i else 0) • v i
              = ∑ i ∈ C, (α * d i) • v i := Finset.sum_congr rfl fun i hi ↦ by simp [hi]
            _ = α • ∑ i ∈ C, d i • v i := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [smul_smul]
            _ = 0 := by rw [hdsum, smul_zero]
        simp_rw [c', sub_smul, Finset.sum_sub_distrib, hc_sum, hd_univ, sub_zero]
      have hc'i₀ : c' i₀ = 0 := by
        simp [c', α, hi₀C, mul_assoc, inv_mul_cancel₀ (hdne i₀ hi₀C)]
      have hsub_set : {i : ι | i ∉ R ∧ c' i ≠ 0} ⊆ {i : ι | i ∉ R ∧ c i ≠ 0} \ {i₀} := by
        rintro i ⟨hiR, hci'⟩
        refine ⟨⟨hiR, fun hci0 ↦ ?_⟩, fun heq ↦ hci' (heq ▸ hc'i₀)⟩
        have hiC : i ∉ C := fun hiC ↦ hcC i hiC hci0
        exact hci' (by simp [c', hiC, hci0])
      have hcard' : {i : ι | i ∉ R ∧ c' i ≠ 0}.ncard ≤ n := by
        have h1 : {i : ι | i ∉ R ∧ c' i ≠ 0}.ncard ≤
            ({i : ι | i ∉ R ∧ c i ≠ 0} \ {i₀}).ncard :=
          Set.ncard_le_ncard hsub_set (Set.toFinite _)
        have h2 : ({i : ι | i ∉ R ∧ c i ≠ 0} \ {i₀}).ncard + 1 =
            {i : ι | i ∉ R ∧ c i ≠ 0}.ncard := by
          rw [← Set.ncard_sdiff_singleton_add_one
            (s := {i : ι | i ∉ R ∧ c i ≠ 0}) (a := i₀) ⟨hi₀R, hci₀⟩ (Set.toFinite _)]
        omega
      exact ih c' hc'R hc'_sum hcard'

/-- **Nondegenerate zero-sum connectivity** (vector-space form): for any finite family `v : ι → F`
over a `k`-vector space `F` satisfying `∑ i, v i = 0` with no proper nonempty vanishing subsum,
every pair of indices `a, b : ι` belongs to a common minimal dependent subset `C : Finset ι`. -/
theorem exists_isMinimalDependent_mem_both_of_sum_eq_zero {k F ι : Type*} [Field k]
    [AddCommGroup F] [Module k F] [Fintype ι] {v : ι → F}
    (hsum : ∑ i, v i = 0)
    (hsub : ∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ → ∑ i ∈ J, v i ≠ 0)
    (a b : ι) :
    ∃ C : Finset ι, a ∈ C ∧ b ∈ C ∧ IsMinimalDependent k v C := by
  classical
  have hsum_univ : ∑ i ∈ Finset.univ, (1 : k) • v i = 0 := by
    simpa [one_smul] using hsum
  obtain ⟨C₀, -, haC₀, hC₀⟩ := exists_isMinimalDependent_subset_of_sum_eq_zero
    (c := fun _ : ι ↦ (1 : k)) hsum_univ (Finset.mem_univ a) one_ne_zero
  let R : Finset ι :=
    Finset.univ.filter fun j ↦ ∃ C : Finset ι, a ∈ C ∧ j ∈ C ∧ IsMinimalDependent k v C
  have haR : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ a, C₀, haC₀, haC₀, hC₀⟩
  by_cases hbR : b ∈ R
  · exact (Finset.mem_filter.mp hbR).2
  · exfalso
    have hdisj : ∀ C : Finset ι, IsMinimalDependent k v C → (C ∩ R).Nonempty → C ⊆ R := by
      intro C hC ⟨x, hx⟩ j hjC
      obtain ⟨hxC, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨Cx, haCx, hxCx, hCx⟩ := (Finset.mem_filter.mp hxR).2
      obtain ⟨C', -, haC', hjC', hC'⟩ :=
        exists_isMinimalDependent_mem_both_of_inter_nonempty hCx hC
          ⟨x, Finset.mem_inter.mpr ⟨hxCx, hxC⟩⟩ haCx hjC
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, C', haC', hjC', hC'⟩
    exact hsub R ⟨a, haR⟩ (fun h ↦ hbR (h ▸ Finset.mem_univ b))
      (exists_relation_eq_zero_of_disjoint_circuits hdisj
        {i : ι | i ∉ R ∧ (1 : k) ≠ 0}.ncard (fun _ ↦ (1 : k))
        (fun _ _ ↦ rfl) hsum_univ le_rfl)

/-- **Nondegenerate zero-sum connectivity** (`IsNondegenerateHomogeneousSolution` form): for any
finite family `v : ι → F` in a commutative `k`-algebra `F` forming a nondegenerate homogeneous
solution (`∑ i, v i = 0` with no proper nonempty vanishing subsum), every pair of indices `a, b : ι`
belongs to a common minimal dependent subset `C : Finset ι`. -/
theorem exists_isMinimalDependent_mem_both_of_isNondegenerateHomogeneousSolution
    {k F ι : Type*} [Field k] [CommRing F] [Algebra k F] [Fintype ι] {v : ι → F}
    (hnondeg : IsNondegenerateHomogeneousSolution (fun _ : ι ↦ (1 : F)) v) (a b : ι) :
    ∃ C : Finset ι, a ∈ C ∧ b ∈ C ∧ IsMinimalDependent k v C :=
  exists_isMinimalDependent_mem_both_of_sum_eq_zero (by simpa using hnondeg.sum_eq_zero)
    (fun J hJ hJu ↦ by simpa using hnondeg.subsum_ne_zero hJ hJu) a b

end LinearCircuits

end TauCeti
