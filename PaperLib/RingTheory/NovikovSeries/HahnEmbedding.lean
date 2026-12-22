module

public import PaperLib.RingTheory.HahnSeries.PClosed
public import PaperLib.RingTheory.HahnSeries.SlopeNormalization
public import PaperLib.RingTheory.NovikovSeries.Henselian
public import PaperLib.RingTheory.NovikovSeries.ValuationRing
public import TauCeti.RingTheory.NovikovSeries.Field

import TauCeti.Order.WellFounded.Set

/-!
# Hahn Embedding, Perfectness, and Arbitrary-Characteristic Closure for Hahn and Novikov Fields

This module constructs the canonical `Field` structure on `NovikovSeries K H N` for injective period
homomorphisms `N : H →+ ℝ`, introduces the minimal and maximal real-exponent Novikov fields
`minNovikovField K` (`Λ^min_K`) and `maxNovikovField K` (`Λ^max_K = K⟦ℝ⟧`), builds the
order-preserving ring and algebra embeddings into Hahn series `HahnSeries H R`, proves perfectness
of Hahn and Novikov series fields in arbitrary characteristic, and establishes Ostrowski--Kaplansky
immediate-extension rigidity and the unconditional two-way algebraic closure criterion for `K⟦Γ⟧`
(and hence `maxNovikovField K`) in all characteristics:

1. **Field structure, minimal and maximal Novikov fields, and Hahn embedding**:
   - `fieldOfInjective`, `minNovikovField`, `instFieldMinNovikovField`, `maxNovikovField`,
     `minNovikovNonnegSubring`, and `maxNovikovNonnegSubring`.
   - `isPWO_support_of_le_iff`, `toHahnSeriesRingHom`, `toHahnSeriesAlgHom`, and `minToMaxAlgHom`,
     preserving monomials, constants, `order`, and nonnegative valuation subrings.
2. **Perfectness in arbitrary characteristic**:
   - `HahnSeries.pow_char_eq_embDomain_map`, `HahnSeries.coeff_pow_char_nsmul`, and
     `HahnSeries.instPerfectField` on `K⟦Γ⟧` for any perfect field `K` and `ℕ`-divisible `Γ`.
   - `perfectField_of_injective`, `instPerfectFieldMinNovikovField`, and
     `instPerfectFieldMaxNovikovField`.
3. **Immediate-extension rigidity and arbitrary-characteristic algebraic closure of `K⟦Γ⟧`**:
   - `HahnSeries.finrank_eq_one_of_immediate`,
     `HahnSeries.finrank_eq_one_of_isAlgClosed_of_divisibleBy`,
     `HahnSeries.isAlgClosed_of_isAlgClosed_of_divisibleBy`,
     `HahnSeries.isAlgClosed_iff_isAlgClosed_and_divisibleBy`, and
     `isAlgClosed_maxNovikovField_iff`.

For the characteristic-`0` algebraic closure equivalence on `NovikovSeries K H N` and
`minNovikovField K`, the characteristic-`p` Artin--Schreier obstruction, infinite algebraic-closure
degree, and Krasner topological incompleteness of `AlgebraicClosure (minNovikovField K)`, see
`PaperLib.RingTheory.NovikovSeries.Closure`.

## Main declarations

- `TauCeti.NovikovSeries.fieldOfInjective`, `TauCeti.NovikovSeries.minNovikovField`,
  `TauCeti.NovikovSeries.instFieldMinNovikovField`, `TauCeti.NovikovSeries.maxNovikovField`,
  `TauCeti.NovikovSeries.minNovikovNonnegSubring`, `TauCeti.NovikovSeries.maxNovikovNonnegSubring`
- `TauCeti.NovikovSeries.isPWO_support_of_le_iff`, `TauCeti.NovikovSeries.toHahnSeriesRingHom`,
  `TauCeti.NovikovSeries.toHahnSeriesAlgHom`, `TauCeti.NovikovSeries.minToMaxAlgHom`,
  `TauCeti.NovikovSeries.toHahnSeriesRingHom_injective`,
  `TauCeti.NovikovSeries.order_toHahnSeriesRingHom`,
  `TauCeti.NovikovSeries.mem_nonnegSubring_toHahnSeriesRingHom_iff`
- `HahnSeries.pow_char_eq_embDomain_map`, `HahnSeries.coeff_pow_char_nsmul`,
  `HahnSeries.instPerfectField`, `TauCeti.NovikovSeries.perfectField_of_injective`,
  `TauCeti.NovikovSeries.instPerfectFieldMinNovikovField`,
  `TauCeti.NovikovSeries.instPerfectFieldMaxNovikovField`
- `HahnSeries.finrank_eq_one_of_immediate`,
  `HahnSeries.isAlgClosed_of_isAlgClosed_of_divisibleBy`,
  `HahnSeries.isAlgClosed_iff_isAlgClosed_and_divisibleBy`,
  `TauCeti.NovikovSeries.isAlgClosed_maxNovikovField_iff`

## References

* Mohammed Abouzaid, Yohsuke Imagi, *Nearby Special Lagrangians*, arXiv:2112.10385 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Set

namespace TauCeti.NovikovSeries

/-! ### 1. Field Structure, Minimal and Maximal Novikov Fields, and Hahn Embedding -/

section FieldStructure

variable {K H : Type*} [Field K] [AddCommGroup H] {N : H →+ ℝ}

/-- Multiplicative inverse on `NovikovSeries K H N` when `K` is a field and `N : H →+ ℝ` is
injective (extended by `0⁻¹ = 0`). -/
def invOfInjective (hN : Function.Injective N) (a : NovikovSeries K H N) :
    NovikovSeries K H N := by
  classical
  exact if ha : a = 0 then 0 else (((isUnit_of_injective hN ha).unit⁻¹ : (NovikovSeries K H N)ˣ) :
    NovikovSeries K H N)

/-- Definitional unfolding of `invOfInjective`. -/
theorem invOfInjective_def (hN : Function.Injective N) (a : NovikovSeries K H N) :
    invOfInjective hN a = by
      classical
      exact if ha : a = 0 then 0 else
        (((isUnit_of_injective hN ha).unit⁻¹ : (NovikovSeries K H N)ˣ) :
          NovikovSeries K H N) := by
  rfl

/-- `invOfInjective` maps `0` to `0`. -/
@[simp, grind =]
theorem invOfInjective_zero (hN : Function.Injective N) :
    invOfInjective (K := K) hN 0 = 0 := by
  simp [invOfInjective]

/-- Right inverse identity `a * invOfInjective hN a = 1` for nonzero `a`. -/
@[simp, grind =]
theorem mul_invOfInjective_cancel (hN : Function.Injective N) {a : NovikovSeries K H N}
    (ha : a ≠ 0) : a * invOfInjective hN a = 1 := by
  simp only [invOfInjective, dite_eq_right ha]
  exact (isUnit_of_injective hN ha).mul_val_inv

private theorem cast_div_eq_single_zero (hN : Function.Injective N) (n : ℤ) (d : ℕ) :
    single 0 ((n : K) / (d : K)) = (n : NovikovSeries K H N) * invOfInjective hN d := by
  have hnum : (n : NovikovSeries K H N) = single 0 (n : K) :=
    (map_intCast (algebraMap K (NovikovSeries K H N)) n).symm
  have hden : (d : NovikovSeries K H N) = single 0 (d : K) :=
    (map_natCast (algebraMap K (NovikovSeries K H N)) d).symm
  rw [div_eq_mul_inv, hnum, hden]
  by_cases h0 : (d : K) = 0
  · rw [h0, inv_zero, mul_zero, single_zero, invOfInjective_zero, mul_zero]
  · have hs0 : (single 0 (d : K) : NovikovSeries K H N) ≠ 0 := single_eq_zero_iff.not.mpr h0
    have hmul : (single 0 (d : K) : NovikovSeries K H N) * single 0 (d : K)⁻¹ = 1 := by
      rw [single_mul_single, add_zero, mul_inv_cancel₀ h0, single_zero_one]
    have hinv : (single 0 (d : K)⁻¹ : NovikovSeries K H N) =
        invOfInjective hN (single 0 (d : K)) :=
      (isUnit_of_injective hN hs0).mul_left_cancel
        (hmul.trans (mul_invOfInjective_cancel hN hs0).symm)
    rw [← hinv, single_mul_single, add_zero]

/-- Canonical `Field` structure on `NovikovSeries K H N` for a field `K` and an injective period
homomorphism `N : H →+ ℝ`, extending the existing `CommRing (NovikovSeries K H N)` instance with
compatible `ℚ`/`ℚ≥0` scalar actions. -/
@[expose, implicit_reducible]
def fieldOfInjective (hN : Function.Injective N) : Field (NovikovSeries K H N) where
  __ := (inferInstance : CommRing (NovikovSeries K H N))
  inv := invOfInjective hN
  inv_zero := by exact invOfInjective_zero hN
  mul_inv_cancel _ ha := by exact mul_invOfInjective_cancel hN ha
  nnqsmul := (· • ·)
  qsmul := (· • ·)
  nnratCast q := single 0 (q : K)
  ratCast q := single 0 (q : K)
  nnqsmul_def q a := ext fun h ↦ by
    change (q • a).coeff h = (single 0 (q : K) * a).coeff h
    rw [coeff_smul, coeff_single_zero_mul, NNRat.smul_def]
  qsmul_def q a := ext fun h ↦ by
    change (q • a).coeff h = (single 0 (q : K) * a).coeff h
    rw [coeff_smul, coeff_single_zero_mul, Rat.smul_def]
  nnratCast_def q := by
    change single 0 (q : K) = (q.num : NovikovSeries K H N) * invOfInjective hN q.den
    rw [NNRat.cast_def]
    simpa using cast_div_eq_single_zero (K := K) hN (q.num : ℤ) q.den
  ratCast_def q := by
    change single 0 (q : K) = (q.num : NovikovSeries K H N) * invOfInjective hN q.den
    rw [Rat.cast_def]
    exact cast_div_eq_single_zero (K := K) hN q.num q.den

/-- The underlying commutative ring of `fieldOfInjective hN` is definitionally the canonical
`CommRing (NovikovSeries K H N)`. -/
theorem fieldOfInjective_toCommRing (hN : Function.Injective N) :
    (fieldOfInjective (K := K) hN).toCommRing = (inferInstance : CommRing (NovikovSeries K H N)) :=
  by rfl

end FieldStructure

/-- The **minimal real-exponent Novikov field** `Λ^min_K = NovikovSeries K ℝ (AddMonoidHom.id ℝ)`
consisting of formal series `∑_{γ ∈ ℝ} a_γ T^γ` over `K` with finitely many nonzero coefficients
below every real cutoff `C`. -/
abbrev minNovikovField (K : Type*) [Field K] : Type _ :=
  NovikovSeries K ℝ (AddMonoidHom.id ℝ)

/-- Definitional unfolding of `minNovikovField K`. -/
theorem minNovikovField_def (K : Type*) [Field K] :
    minNovikovField K = NovikovSeries K ℝ (AddMonoidHom.id ℝ) := rfl

/-- Canonical `Field` instance on `minNovikovField K`. -/
instance instFieldMinNovikovField (K : Type*) [Field K] : Field (minNovikovField K) :=
  fieldOfInjective Function.injective_id

/-- Characteristic-zero inheritance on `NovikovSeries K H N`. -/
instance instCharZeroNovikovSeries {K H : Type*} [Field K] [CharZero K] [AddCommGroup H]
    {N : H →+ ℝ} : CharZero (NovikovSeries K H N) :=
  charZero_of_injective_algebraMap (algebraMap K (NovikovSeries K H N)).injective

/-- Prime-characteristic inheritance on `NovikovSeries K H N`. -/
instance instCharPNovikovSeries {K H : Type*} [Field K] {p : ℕ} [CharP K p] [AddCommGroup H]
    {N : H →+ ℝ} : CharP (NovikovSeries K H N) p :=
  charP_of_injective_algebraMap (algebraMap K (NovikovSeries K H N)).injective p

/-- The **maximal real-exponent Novikov field** `Λ^max_K = HahnSeries ℝ K` consisting of formal
series `∑_{γ ∈ ℝ} a_γ T^γ` over `K` with well-ordered (partially well-ordered) real support. -/
abbrev maxNovikovField (K : Type*) [Field K] : Type _ :=
  HahnSeries ℝ K

/-- Definitional unfolding of `maxNovikovField K`. -/
theorem maxNovikovField_def (K : Type*) [Field K] :
    maxNovikovField K = HahnSeries ℝ K := rfl

/-- The nonnegative valuation subring `Λ^min_{K, ≥ 0}` of `minNovikovField K`. -/
abbrev minNovikovNonnegSubring (K : Type*) [Field K] : Subring (minNovikovField K) :=
  nonnegSubring K (AddMonoidHom.id ℝ)

/-- Definitional unfolding of `minNovikovNonnegSubring K`. -/
theorem minNovikovNonnegSubring_def (K : Type*) [Field K] :
    minNovikovNonnegSubring K = nonnegSubring K (AddMonoidHom.id ℝ) := rfl

/-- The nonnegative valuation subring `Λ^max_{K, ≥ 0}` of `maxNovikovField K`. -/
abbrev maxNovikovNonnegSubring (K : Type*) [Field K] : Subring (maxNovikovField K) :=
  HahnSeries.nonnegSubring ℝ K

/-- Definitional unfolding of `maxNovikovNonnegSubring K`. -/
theorem maxNovikovNonnegSubring_def (K : Type*) [Field K] :
    maxNovikovNonnegSubring K = HahnSeries.nonnegSubring ℝ K := rfl

section HahnEmbedding

/-- If `N : H →+ ℝ` is order-reflecting (`∀ g h, g ≤ h ↔ N g ≤ N h`), then every Novikov series
`a : NovikovSeries R H N` has partially well-ordered support in `H`. -/
theorem isPWO_support_of_le_iff {R H : Type*} [Zero R] [AddCommMonoid H] [LinearOrder H]
    {N : H →+ ℝ} (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) (a : NovikovSeries R H N) :
    a.support.IsPWO :=
  Set.IsPWO.of_finite_inter_Iic fun g₀ _ ↦
    (a.finite_lt (N g₀ + 1)).subset fun g ⟨hg, hle⟩ ↦
      ⟨mem_support.mp hg, ((hN g g₀).mp hle).trans_lt (lt_add_one (N g₀))⟩

private theorem isPWO_function_support_coeff {R H : Type*} [Zero R] [AddCommMonoid H]
    [LinearOrder H] {N : H →+ ℝ} (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) (a : NovikovSeries R H N) :
    (Function.support a.coeff).IsPWO :=
  (isPWO_support_of_le_iff hN a).mono fun _ hg ↦ mem_support.mpr hg

variable {S R H : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
  [AddCommMonoid H] [LinearOrder H] [IsOrderedCancelAddMonoid H] {N : H →+ ℝ}

/-- Canonical coefficientwise ring embedding `NovikovSeries R H N →+* HahnSeries H R` whenever the
period homomorphism `N : H →+ ℝ` is an order embedding (`∀ g h, g ≤ h ↔ N g ≤ N h`). -/
def toHahnSeriesRingHom (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) :
    NovikovSeries R H N →+* HahnSeries H R where
  toFun a :=
    { coeff := a.coeff
      isPWO_support' := isPWO_function_support_coeff hN a }
  map_one' := by
    classical
    ext g
    simp [HahnSeries.coeff_one, coeff_one]
  map_mul' a b := by
    classical
    ext g
    let ha := isPWO_function_support_coeff hN a
    let hb := isPWO_function_support_coeff hN b
    let s := Finset.antidiagonal (s := Function.support a.coeff) (t := Function.support b.coeff)
      ha hb g
    change (a * b).coeff g = ∑ p ∈ s, a.coeff p.1 * b.coeff p.2
    exact coeff_mul_eq_sum (fun p hp ↦ (Finset.mem_antidiagonal.mp hp).2.2) fun u v huv hu hv ↦
      Finset.mem_antidiagonal.mpr ⟨hu, hv, huv⟩
  map_zero' := by ext g; rfl
  map_add' a b := by ext g; rfl

/-- Coefficientwise evaluation of `toHahnSeriesRingHom`. -/
@[simp, grind =]
theorem coeff_toHahnSeriesRingHom (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    (a : NovikovSeries R H N) (g : H) :
    (toHahnSeriesRingHom hN a).coeff g = a.coeff g := by
  rfl

/-- Definitional unfolding of `toHahnSeriesRingHom` on series. -/
theorem toHahnSeriesRingHom_def (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    (a : NovikovSeries R H N) :
    (toHahnSeriesRingHom hN a).coeff = a.coeff := by
  rfl

/-- The Hahn support of `toHahnSeriesRingHom hN a` equals `a.support`. -/
@[simp, grind =]
theorem support_toHahnSeriesRingHom (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    (a : NovikovSeries R H N) :
    (toHahnSeriesRingHom hN a).support = a.support := by
  ext g
  simp [HahnSeries.mem_support, mem_support]

/-- `toHahnSeriesRingHom hN` is injective. -/
theorem toHahnSeriesRingHom_injective (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) :
    Function.Injective (toHahnSeriesRingHom (R := R) hN) := fun a b hab ↦
  ext fun g ↦ by
    simpa only [coeff_toHahnSeriesRingHom] using congrArg (fun x : HahnSeries H R ↦ x.coeff g) hab

/-- `toHahnSeriesRingHom` preserves monomials `single g r`. -/
@[simp, grind =]
theorem toHahnSeriesRingHom_single (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) (g : H) (r : R) :
    toHahnSeriesRingHom hN (single g r) = HahnSeries.single g r := by
  classical
  ext h
  simp [coeff_single, HahnSeries.coeff_single, Pi.single_apply]

/-- `toHahnSeriesRingHom` commutes with `algebraMap S` for any `Algebra S (HahnSeries H R)` whose
`algebraMap` sends `s` to `HahnSeries.C (algebraMap S R s)`. -/
theorem toHahnSeriesRingHom_algebraMap_of_eq (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    {inst : Algebra S (HahnSeries H R)}
    (halg : ∀ s : S, @algebraMap S (HahnSeries H R) _ _ inst s = HahnSeries.C (algebraMap S R s))
    (s : S) :
    toHahnSeriesRingHom (R := R) hN (algebraMap S (NovikovSeries R H N) s) =
      @algebraMap S (HahnSeries H R) _ _ inst s := by
  rw [algebraMap_apply, toHahnSeriesRingHom_single, halg, HahnSeries.C_apply]

/-- `toHahnSeriesRingHom` commutes with the canonical `algebraMap S (HahnSeries H R)`. -/
@[grind =]
theorem toHahnSeriesRingHom_algebraMap (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) (s : S) :
    toHahnSeriesRingHom (R := R) hN (algebraMap S (NovikovSeries R H N) s) =
      algebraMap S (HahnSeries H R) s :=
  toHahnSeriesRingHom_algebraMap_of_eq hN (fun _ ↦ rfl) s

/-- Canonical `S`-algebra embedding `NovikovSeries R H N →ₐ[S] HahnSeries H R` whenever
`∀ g h : H, g ≤ h ↔ N g ≤ N h`. -/
def toHahnSeriesAlgHom (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) :
    NovikovSeries R H N →ₐ[S] HahnSeries H R where
  __ := toHahnSeriesRingHom hN
  commutes' := toHahnSeriesRingHom_algebraMap hN

/-- Definitional unfolding of `toHahnSeriesAlgHom`. -/
theorem toHahnSeriesAlgHom_def (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) (a : NovikovSeries R H N) :
    toHahnSeriesAlgHom (S := S) hN a = toHahnSeriesRingHom hN a := by
  rfl

/-- Coefficientwise evaluation of `toHahnSeriesAlgHom`. -/
@[simp, grind =]
theorem coeff_toHahnSeriesAlgHom (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    (a : NovikovSeries R H N) (g : H) :
    (toHahnSeriesAlgHom (S := S) hN a).coeff g = a.coeff g := by
  rfl

/-- `toHahnSeriesAlgHom` preserves monomials `single g r`. -/
@[simp, grind =]
theorem toHahnSeriesAlgHom_single (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) (g : H) (r : R) :
    toHahnSeriesAlgHom (S := S) hN (single g r) = HahnSeries.single g r :=
  toHahnSeriesRingHom_single hN g r

/-- `toHahnSeriesAlgHom hN` is injective. -/
theorem toHahnSeriesAlgHom_injective (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h) :
    Function.Injective (toHahnSeriesAlgHom (S := S) (R := R) hN) :=
  toHahnSeriesRingHom_injective hN

/-- `toHahnSeriesRingHom` preserves the valuation order via `N`: for all `a : NovikovSeries R H N`,
`N (toHahnSeriesRingHom hN a).order = a.order`. -/
@[simp, grind =]
theorem order_toHahnSeriesRingHom (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    (a : NovikovSeries R H N) :
    N (toHahnSeriesRingHom hN a).order = a.order := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have ha' : toHahnSeriesRingHom hN a ≠ 0 :=
      (map_ne_zero_iff _ (toHahnSeriesRingHom_injective hN)).mpr ha
    have hmem : (toHahnSeriesRingHom hN a).order ∈ a.support := by
      rw [mem_support, ← coeff_toHahnSeriesRingHom hN]
      exact HahnSeries.coeff_order_eq_zero.not.mpr ha'
    refine (order_eq_of_isLeast ⟨⟨(toHahnSeriesRingHom hN a).order, hmem, rfl⟩, ?_⟩).symm
    rintro _ ⟨g, hg, rfl⟩
    apply (hN _ _).mp
    apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_toHahnSeriesRingHom]
    exact mem_support.mp hg

end HahnEmbedding

/-- Compatibility of `toHahnSeriesRingHom` with nonnegative valuation subrings when `R` is a
commutative ring and `H` is an ordered abelian group. -/
@[grind =]
theorem mem_nonnegSubring_toHahnSeriesRingHom_iff {R H : Type*} [CommRing R] [AddCommGroup H]
    [LinearOrder H] [IsOrderedAddMonoid H] {N : H →+ ℝ} (hN : ∀ g h : H, g ≤ h ↔ N g ≤ N h)
    (a : NovikovSeries R H N) :
    toHahnSeriesRingHom hN a ∈ HahnSeries.nonnegSubring H R ↔ a ∈ nonnegSubring R N := by
  rw [HahnSeries.mem_nonnegSubring_iff_support, support_toHahnSeriesRingHom, mem_nonnegSubring]
  have h0 : ∀ g : H, N g < 0 ↔ g < 0 := fun g ↦ by
    rw [← map_zero N, ← not_le, ← not_le, hN]
  exact ⟨fun h g hg ↦ by_contra fun hc ↦ (h0 g).mp hg |>.not_ge (h g (mem_support.mpr hc)),
    fun h g hg ↦ le_of_not_gt fun hlt ↦ mem_support.mp hg (h g ((h0 g).mpr hlt))⟩

/-- Canonical `K`-algebra embedding `minNovikovField K →ₐ[K] maxNovikovField K`
(`Λ^min_K ↪ Λ^max_K`) identifying minimal Novikov series with locally finite real-exponent Hahn
series. -/
def minToMaxAlgHom (K : Type*) [Field K] : minNovikovField K →ₐ[K] maxNovikovField K where
  __ := toHahnSeriesRingHom (R := K) (N := AddMonoidHom.id ℝ) fun _ _ ↦ Iff.rfl
  commutes' c := by
    rw [algebraMap_apply, RingHom.toFun_eq_coe, toHahnSeriesRingHom_single,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

/-- Definitional unfolding of `minToMaxAlgHom K`. -/
theorem minToMaxAlgHom_def (K : Type*) [Field K] (a : minNovikovField K) :
    minToMaxAlgHom K a =
      toHahnSeriesRingHom (R := K) (N := AddMonoidHom.id ℝ) (fun _ _ ↦ Iff.rfl) a := by
  rfl

/-- Coefficientwise evaluation of `minToMaxAlgHom K`. -/
@[simp, grind =]
theorem coeff_minToMaxAlgHom {K : Type*} [Field K] (a : minNovikovField K) (γ : ℝ) :
    (minToMaxAlgHom K a).coeff γ = a.coeff γ := by
  rfl

/-- `minToMaxAlgHom K` preserves monomials `single γ c`. -/
@[simp, grind =]
theorem minToMaxAlgHom_single {K : Type*} [Field K] (γ : ℝ) (c : K) :
    minToMaxAlgHom K (single γ c) = HahnSeries.single γ c :=
  toHahnSeriesRingHom_single (fun _ _ ↦ Iff.rfl) γ c

/-- `minToMaxAlgHom K` is injective. -/
theorem minToMaxAlgHom_injective (K : Type*) [Field K] :
    Function.Injective (minToMaxAlgHom K) :=
  toHahnSeriesRingHom_injective (fun _ _ ↦ Iff.rfl)

/-- `minToMaxAlgHom K` preserves `order` identically on all `a : minNovikovField K`
(including `0`). -/
@[simp, grind =]
theorem order_minToMaxAlgHom {K : Type*} [Field K] (a : minNovikovField K) :
    (minToMaxAlgHom K a).order = a.order :=
  order_toHahnSeriesRingHom (fun _ _ ↦ Iff.rfl) a

/-- `minToMaxAlgHom K` pulls `maxNovikovNonnegSubring K` back to `minNovikovNonnegSubring K`. -/
@[grind =]
theorem mem_maxNovikovNonnegSubring_minToMaxAlgHom_iff {K : Type*} [Field K]
    (a : minNovikovField K) :
    minToMaxAlgHom K a ∈ maxNovikovNonnegSubring K ↔ a ∈ minNovikovNonnegSubring K :=
  mem_nonnegSubring_toHahnSeriesRingHom_iff (fun _ _ ↦ Iff.rfl) a

end TauCeti.NovikovSeries

/-! ### 2. Perfectness of Hahn and Novikov Series Fields in Arbitrary Characteristic -/

open scoped HahnSeries Pointwise

namespace HahnSeries

section Frobenius

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [CommRing R]

private def supportClosure (s : Set Γ) : ℕ → Set Γ
  | 0 => {0}
  | n + 1 => supportClosure s n + s

private theorem isPWO_supportClosure {s : Set Γ} (hs : s.IsPWO) :
    ∀ n : ℕ, (supportClosure s n).IsPWO
  | 0 => Set.isPWO_singleton 0
  | n + 1 => (isPWO_supportClosure hs n).add hs

private theorem support_pow_subset_supportClosure {x y : R⟦Γ⟧} (hy : y.support ⊆ x.support) :
    ∀ n : ℕ, (y ^ n).support ⊆ supportClosure x.support n
  | 0 => fun g hg ↦ by
    rw [pow_zero, mem_support, coeff_one] at hg
    by_cases h0 : g = 0
    · exact Set.mem_singleton_iff.mpr h0
    · simp [h0] at hg
  | n + 1 => fun g hg ↦ by
    rw [pow_succ] at hg
    obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_subset hg
    exact Set.add_mem_add (support_pow_subset_supportClosure hy n hu) (hy hv)

private theorem exists_finset_pow_coeff_eq {x : R⟦Γ⟧} (n : ℕ) :
    ∀ S : Finset Γ, ∃ F : Finset Γ, S ⊆ F ∧ ∀ T : Finset Γ, F ⊆ T →
      ∀ a ∈ S, (x ^ n).coeff a = ((∑ γ ∈ T, single γ (x.coeff γ)) ^ n).coeff a := by
  classical
  induction n with
  | zero => exact fun S ↦ ⟨S, Finset.Subset.rfl, fun _ _ a _ ↦ by simp⟩
  | succ n ih =>
    intro S
    let D : Finset (Γ × Γ) := S.biUnion fun g ↦
      Finset.antidiagonal (isPWO_supportClosure x.isPWO_support n) x.isPWO_support g
    let S₁ : Finset Γ := D.image Prod.fst
    let S₂ : Finset Γ := D.image Prod.snd
    obtain ⟨F₁, _, hF₁⟩ := ih S₁
    refine ⟨S ∪ S₂ ∪ F₁, Finset.subset_union_left.trans Finset.subset_union_left,
      fun T hFT a haS ↦ ?_⟩
    have hS₂T : S₂ ⊆ T :=
      (Finset.subset_union_right.trans Finset.subset_union_left).trans hFT
    have hF₁T : F₁ ⊆ T := Finset.subset_union_right.trans hFT
    set y : R⟦Γ⟧ := ∑ γ ∈ T, single γ (x.coeff γ)
    have hy_coeff : ∀ γ, y.coeff γ = if γ ∈ T then x.coeff γ else 0 := fun γ ↦ by
      simp only [y, coeff_sum]
      split_ifs with hγ
      · rw [Finset.sum_eq_single γ (fun δ _ hδ ↦ coeff_single_of_ne (Ne.symm hδ))
          (fun hnot ↦ (hnot hγ).elim), coeff_single_same]
      · exact Finset.sum_eq_zero fun δ hδ ↦ coeff_single_of_ne fun h ↦ hγ (h ▸ hδ)
    have hy_supp : y.support ⊆ x.support := fun γ hγ ↦ by
      rw [mem_support, hy_coeff] at hγ
      split_ifs at hγ with h
      · exact hγ
      · exact (hγ rfl).elim
    have hC := isPWO_supportClosure x.isPWO_support n
    have hy_mul : (y ^ n * y).coeff a =
        ∑ ij ∈ Finset.antidiagonal hC x.isPWO_support a, (y ^ n).coeff ij.1 * y.coeff ij.2 := by
      rw [coeff_mul_left' hC (support_pow_subset_supportClosure hy_supp n)]
      refine Finset.sum_subset
        (fun uv huv ↦ Finset.mem_antidiagonal.mpr
          ⟨(Finset.mem_antidiagonal.mp huv).1, hy_supp (Finset.mem_antidiagonal.mp huv).2.1,
            (Finset.mem_antidiagonal.mp huv).2.2⟩)
        fun uv huv hnot ↦ ?_
      have h0 : y.coeff uv.2 = 0 := notMem_support.mp fun hv ↦ hnot (Finset.mem_antidiagonal.mpr
        ⟨(Finset.mem_antidiagonal.mp huv).1, hv, (Finset.mem_antidiagonal.mp huv).2.2⟩)
      rw [h0, mul_zero]
    rw [pow_succ, pow_succ (∑ γ ∈ T, single γ (x.coeff γ)) n,
      coeff_mul_left' hC (support_pow_subset_supportClosure Subset.rfl n), hy_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    obtain ⟨huC, hvx, huv_eq⟩ := Finset.mem_antidiagonal.mp huv
    have huvD : uv ∈ D := Finset.mem_biUnion.mpr ⟨a, haS,
      Finset.mem_antidiagonal.mpr ⟨huC, hvx, huv_eq⟩⟩
    rw [hF₁ T hF₁T uv.1 (Finset.mem_image_of_mem Prod.fst huvD), hy_coeff,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot (hS₂T (Finset.mem_image_of_mem Prod.snd huvD))).elim]

/-- On `R⟦Γ⟧` in prime characteristic `p`, Frobenius `x ↦ x ^ p` coincides with the pushforward of
coefficients under `frobenius R p` and the order-embedding `p • · : Γ →+ Γ`. -/
theorem pow_char_eq_embDomain_map {p : ℕ} [hp : Fact p.Prime] [CharP R p] (x : R⟦Γ⟧) :
    x ^ p = embDomainRingHom (nsmulAddMonoidHom (α := Γ) p)
      (nsmul_right_strictMono hp.out.ne_zero).injective
      (fun _ _ ↦ (nsmul_right_strictMono hp.out.ne_zero).le_iff_le)
      (x.map (frobenius R p)) := by
  classical
  have hC_inj : Function.Injective (C : R →+* R⟦Γ⟧) := fun r s hrs ↦ by
    simpa using congrArg (fun z : R⟦Γ⟧ ↦ z.coeff 0) hrs
  have : CharP R⟦Γ⟧ p := charP_of_injective_ringHom hC_inj p
  have hinj : Function.Injective (nsmulAddMonoidHom (α := Γ) p) :=
    (nsmul_right_strictMono hp.out.ne_zero).injective
  have hrel : ∀ a b : Γ, nsmulAddMonoidHom p a ≤ nsmulAddMonoidHom p b ↔ a ≤ b :=
    fun _ _ ↦ (nsmul_right_strictMono hp.out.ne_zero).le_iff_le
  let e : Γ ↪o Γ := ⟨⟨nsmulAddMonoidHom (α := Γ) p, hinj⟩, hrel _ _⟩
  let f : R⟦Γ⟧ →+* R⟦Γ⟧ := embDomainRingHom (nsmulAddMonoidHom (α := Γ) p) hinj hrel
  have hf_apply : ∀ z : R⟦Γ⟧, f z = embDomain e z := fun _ ↦ rfl
  have hsingle : ∀ γ r, (single γ r : R⟦Γ⟧) ^ p = f ((single γ r).map (frobenius R p)) := by
    intro γ r
    rw [single_pow, hf_apply]
    have hmap : (single γ r : R⟦Γ⟧).map (frobenius R p) = single γ (r ^ p) := by
      ext δ
      by_cases hδ : δ = γ
      · subst hδ; simp [frobenius_def]
      · simp [coeff_single_of_ne hδ]
    rw [hmap, embDomain_single]; rfl
  have hsum_eq : ∀ S : Finset Γ,
      ∑ γ ∈ S, (single γ (x.coeff γ) : R⟦Γ⟧) ^ p =
        embDomain e ((∑ γ ∈ S, single γ (x.coeff γ)).map (frobenius R p)) := fun S ↦ by
    have hmap_sum : ∑ γ ∈ S, ((single γ (x.coeff γ) : R⟦Γ⟧).map (frobenius R p)) =
        (∑ γ ∈ S, single γ (x.coeff γ)).map (frobenius R p) := by
      ext δ; simp [coeff_sum]
    calc ∑ γ ∈ S, (single γ (x.coeff γ) : R⟦Γ⟧) ^ p
      _ = ∑ γ ∈ S, f ((single γ (x.coeff γ)).map (frobenius R p)) :=
          Finset.sum_congr rfl fun γ _ ↦ hsingle γ (x.coeff γ)
      _ = f (∑ γ ∈ S, ((single γ (x.coeff γ)).map (frobenius R p))) := (map_sum f _ S).symm
      _ = embDomain e ((∑ γ ∈ S, single γ (x.coeff γ)).map (frobenius R p)) := by
          rw [hmap_sum, hf_apply]
  ext g
  obtain ⟨F, _, hF⟩ := exists_finset_pow_coeff_eq (x := x) p {g}
  change (x ^ p).coeff g = (embDomain e (x.map (frobenius R p))).coeff g
  by_cases hg : ∃ γ : Γ, p • γ = g
  · obtain ⟨γ₀, rfl⟩ := hg
    let T : Finset Γ := insert γ₀ F
    rw [hF T (Finset.subset_insert _ _) _ (Finset.mem_singleton_self _), sum_pow_char, hsum_eq T]
    change (embDomain e _).coeff (e γ₀) = (embDomain e _).coeff (e γ₀)
    rw [embDomain_coeff, embDomain_coeff, map_coeff, map_coeff, coeff_sum,
      Finset.sum_eq_single γ₀ (fun δ _ hδ ↦ coeff_single_of_ne (Ne.symm hδ))
        (fun hnot ↦ (hnot (Finset.mem_insert_self _ _)).elim), coeff_single_same]
  · rw [hF F Finset.Subset.rfl g (Finset.mem_singleton_self g), sum_pow_char, hsum_eq F]
    have hnot1 : g ∉ e '' ((∑ γ ∈ F, single γ (x.coeff γ)).map (frobenius R p)).support :=
      fun ⟨γ, _, hγ⟩ ↦ hg ⟨γ, hγ⟩
    have hnot2 : g ∉ e '' (x.map (frobenius R p)).support := fun ⟨γ, _, hγ⟩ ↦ hg ⟨γ, hγ⟩
    rw [embDomain_notin_image_support hnot1, embDomain_notin_image_support hnot2]

/-- Explicit coefficientwise formula for `(x ^ p).coeff (p • γ)` in `R⟦Γ⟧` when `[CharP R p]`. -/
@[simp, grind =]
theorem coeff_pow_char_nsmul {p : ℕ} [hp : Fact p.Prime] [CharP R p] (x : R⟦Γ⟧) (γ : Γ) :
    (x ^ p).coeff (p • γ) = (x.coeff γ) ^ p := by
  let e : Γ ↪o Γ := ⟨⟨nsmulAddMonoidHom (α := Γ) p,
    (nsmul_right_strictMono hp.out.ne_zero).injective⟩,
    (nsmul_right_strictMono hp.out.ne_zero).le_iff_le⟩
  rw [pow_char_eq_embDomain_map]
  change (embDomain e (x.map (frobenius R p))).coeff (e γ) = (x.coeff γ) ^ p
  rw [embDomain_coeff, map_coeff, frobenius_def]

/-- Outside `Set.range (p • ·)`, every `p`-th power in `R⟦Γ⟧` (`[CharP R p]`) has zero
coefficient. -/
theorem coeff_pow_char_of_notMem_range {p : ℕ} [hp : Fact p.Prime] [CharP R p] (x : R⟦Γ⟧) {g : Γ}
    (hg : g ∉ Set.range fun γ : Γ ↦ p • γ) : (x ^ p).coeff g = 0 := by
  rw [pow_char_eq_embDomain_map]
  exact embDomain_notin_image_support fun ⟨γ, _, hγ⟩ ↦ hg ⟨γ, hγ⟩

end Frobenius

section PerfectField

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- **Perfectness of Hahn series fields in arbitrary characteristic.** If `K` is a perfect field and
`Γ` is a `ℕ`-divisible linearly ordered additive commutative group, then `K⟦Γ⟧` is a perfect
field. -/
instance instPerfectField [PerfectField K] [IsDivisibleBy Γ ℕ] : PerfectField K⟦Γ⟧ := by
  obtain ⟨p, hchar⟩ := ExpChar.exists K
  rcases hchar with _ | hp_prime
  · have : CharZero K⟦Γ⟧ := charZero_of_injective_algebraMap (algebraMap K K⟦Γ⟧).injective
    exact PerfectField.ofCharZero
  · have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP K⟦Γ⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦Γ⟧).injective p
    have : ExpChar K⟦Γ⟧ p := ExpChar.prime hp_prime
    have : PerfectRing K p := PerfectField.toPerfectRing p
    have : PerfectRing K⟦Γ⟧ p := PerfectRing.ofSurjective K⟦Γ⟧ p fun x ↦ by
      let y : K⟦Γ⟧ :=
        { coeff := fun γ ↦ (frobeniusEquiv K p).symm (x.coeff (p • γ))
          isPWO_support' := by
            rw [Set.isPWO_iff_exists_monotone_subseq]
            intro seq hseq
            have hmem : ∀ n, p • seq n ∈ x.support := fun n ↦ by
              have hn := hseq n
              rwa [Function.mem_support, map_ne_zero_iff _ (frobeniusEquiv K p).symm.injective,
                ← mem_support] at hn
            obtain ⟨φ, hφ⟩ := x.isPWO_support.exists_monotone_subseq hmem
            exact ⟨φ, fun i j hij ↦
              (nsmul_right_strictMono hp_prime.ne_zero).le_iff_le.mp (hφ hij)⟩ }
      refine ⟨y, ?_⟩
      ext g
      obtain ⟨γ, rfl⟩ := IsDivisibleBy.surjective_smul Γ ℕ hp_prime.ne_zero g
      change (y ^ p).coeff (p • γ) = x.coeff (p • γ)
      rw [coeff_pow_char_nsmul]
      exact (frobeniusEquiv K p).apply_symm_apply (x.coeff (p • γ))
    exact PerfectRing.toPerfectField K⟦Γ⟧ p

end PerfectField

/-! ### 3. Immediate-Extension Rigidity and Arbitrary-Characteristic Algebraic Closure of `K⟦Γ⟧` -/

section ImmediateAndAlgClosed

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- **Finite immediate-extension rigidity for Hahn series fields.** For any finite field extension
`L / K⟦Γ⟧` (in any characteristic, without separability hypotheses), if the extended residue field
has degree `1` over `K` and the value-group ramification index `(valueGroupHom Γ K L).range.index`
equals `1`, then `Module.finrank K⟦Γ⟧ L = 1`. -/
theorem finrank_eq_one_of_immediate {L : Type*} [Field L] [Algebra K⟦Γ⟧ L]
    [FiniteDimensional K⟦Γ⟧ L]
    [Algebra K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L))]
    (hAlg : algebraMap K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) =
      residueFieldHom Γ K L)
    (hf : Module.finrank K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) = 1)
    (he : (valueGroupHom Γ K L).range.index = 1) :
    Module.finrank K⟦Γ⟧ L = 1 := by
  rw [finrank_eq_residue_mul_ramification hAlg, hf, he, mul_one]

/-- Over an algebraically closed field `K` and a `ℕ`-divisible linearly ordered abelian group `Γ`,
every finite field extension `L / K⟦Γ⟧` (in any characteristic) has degree `1`. -/
theorem finrank_eq_one_of_isAlgClosed_of_divisibleBy [IsAlgClosed K] [IsDivisibleBy Γ ℕ]
    (L : Type*) [Field L] [Algebra K⟦Γ⟧ L] [FiniteDimensional K⟦Γ⟧ L] :
    Module.finrank K⟦Γ⟧ L = 1 := by
  let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
  let H : Subgroup O_L.ValueGroupˣ := (valueGroupHom Γ K L).range
  let _ : Algebra K (IsLocalRing.ResidueField O_L) := RingHom.toAlgebra (residueFieldHom Γ K L)
  have hpos_prod : 0 < Module.finrank K (IsLocalRing.ResidueField O_L) * H.index := by
    have hfd := Module.finrank_pos (R := K⟦Γ⟧) (M := L)
    rwa [finrank_eq_residue_mul_ramification (Γ := Γ) (K := K) (L := L) rfl] at hfd
  have hres_fin : FiniteDimensional K (IsLocalRing.ResidueField O_L) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos_prod)
  have hf : Module.finrank K (IsLocalRing.ResidueField O_L) = 1 := by
    have : Algebra.IsIntegral K (IsLocalRing.ResidueField O_L) := Algebra.IsIntegral.of_finite K _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := IsLocalRing.ResidueField O_L)
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (Algebra.linearMap K (IsLocalRing.ResidueField O_L)) hbij).symm).trans (Module.finrank_self K)
  have he : H.index = 1 := by
    have hcop : ∀ n : ℕ, n.Coprime 2 → ∀ g : Γ, ∃ h : Γ, n • h = g := fun n hn g ↦
      IsDivisibleBy.surjective_smul Γ ℕ (by rintro rfl; simp at hn) g
    have hcop3 : ∀ n : ℕ, n.Coprime 3 → ∀ g : Γ, ∃ h : Γ, n • h = g := fun n hn g ↦
      IsDivisibleBy.surjective_smul Γ ℕ (by rintro rfl; simp at hn) g
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨k₂, hk₂⟩ := exists_ramification_eq_pow (Γ := Γ) (K := K) (L := L) (p := 2) hcop
    obtain ⟨k₃, hk₃⟩ := exists_ramification_eq_pow (Γ := Γ) (K := K) (L := L) (p := 3) hcop3
    have hcop23 : (2 ^ k₂).Coprime (3 ^ k₃) := (by decide : Nat.Coprime 2 3).pow k₂ k₃
    have hdvd : H.index ∣ 1 := by
      rw [← hcop23.gcd_eq_one]
      exact Nat.dvd_gcd (hk₂.symm ▸ dvd_rfl) (hk₃.symm ▸ dvd_rfl)
    exact Nat.eq_one_of_dvd_one hdvd
  exact finrank_eq_one_of_immediate rfl hf he

/-- **Mac Lane--Ostrowski--Kaplansky algebraic closure theorem in arbitrary characteristic
(upward direction).** If `K` is algebraically closed (of any characteristic) and `Γ` is a
`ℕ`-divisible linearly ordered abelian group, then `K⟦Γ⟧` is algebraically closed. -/
theorem isAlgClosed_of_isAlgClosed_of_divisibleBy [IsAlgClosed K] [IsDivisibleBy Γ ℕ] :
    IsAlgClosed K⟦Γ⟧ := by
  refine IsAlgClosed.of_finiteDimensional_imp_finrank_eq_one (k := K⟦Γ⟧) ?_
  intro L _ _ _
  exact finrank_eq_one_of_isAlgClosed_of_divisibleBy L

/-- **Two-way algebraic closure characterization for Hahn series fields in arbitrary
characteristic.** For any field `K` (of characteristic `0` or prime characteristic `p`) and any
linearly ordered additive commutative group `Γ`, `K⟦Γ⟧` is algebraically closed if and only if
`K` is algebraically closed and `Γ` is divisible by `ℕ`. -/
theorem isAlgClosed_iff_isAlgClosed_and_divisibleBy :
    IsAlgClosed K⟦Γ⟧ ↔ IsAlgClosed K ∧ IsDivisibleBy Γ ℕ :=
  ⟨fun _ ↦ ⟨isAlgClosed_of_isAlgClosed_hahnSeries (Γ := Γ) (K := K),
      isDivisibleBy_of_isAlgClosed_hahnSeries (Γ := Γ) (K := K)⟩,
   fun ⟨_, _⟩ ↦ isAlgClosed_of_isAlgClosed_of_divisibleBy⟩

end ImmediateAndAlgClosed

end HahnSeries

namespace TauCeti.NovikovSeries

section NovikovPerfectAndMaxClosure

/-- **Perfectness of Novikov series fields in arbitrary characteristic.** If `K` is a perfect field,
`H` is a `ℕ`-divisible abelian group, and `N : H →+ ℝ` is injective, then `NovikovSeries K H N`
(equipped with `fieldOfInjective hN`) is a perfect field. -/
theorem perfectField_of_injective {K H : Type*} [Field K] [PerfectField K] [AddCommGroup H]
    [IsDivisibleBy H ℕ] {N : H →+ ℝ} (hN : Function.Injective N) :
    @PerfectField (NovikovSeries K H N) (fieldOfInjective hN) := by
  let _ : Field (NovikovSeries K H N) := fieldOfInjective hN
  obtain ⟨p, hchar⟩ := ExpChar.exists K
  rcases hchar with _ | hp_prime
  · have : CharZero (NovikovSeries K H N) :=
      charZero_of_injective_algebraMap (algebraMap K (NovikovSeries K H N)).injective
    exact PerfectField.ofCharZero
  · have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP (NovikovSeries K H N) p :=
      charP_of_injective_algebraMap (algebraMap K (NovikovSeries K H N)).injective p
    have : ExpChar (NovikovSeries K H N) p := ExpChar.prime hp_prime
    have : PerfectRing K p := PerfectField.toPerfectRing p
    have hinj_smul : Function.Injective (nsmulAddMonoidHom (α := H) p) := fun g h hgh ↦ by
      apply hN
      have hN_eq := congrArg N hgh
      simp only [nsmulAddMonoidHom_apply, map_nsmul, nsmul_eq_mul] at hN_eq
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero) hN_eq
    have hsurj_smul : Function.Surjective (nsmulAddMonoidHom (α := H) p) :=
      IsDivisibleBy.surjective_smul H ℕ hp_prime.ne_zero
    have hresc : ∃ c > 0, ∀ h : H, N (nsmulAddMonoidHom p h) = c * N h :=
      ⟨p, Nat.cast_pos.mpr hp_prime.pos, fun h ↦ by simp [nsmul_eq_mul]⟩
    let φ : NovikovSeries K H N →+* NovikovSeries K H N :=
      TauCeti.NovikovSeries.mapRingHom (frobenius K p) (nsmulAddMonoidHom p) hresc
    have hφ_surj : Function.Surjective φ := fun b ↦ by
      obtain ⟨a, ha⟩ := map_surjective (frobenius K p).toAddMonoidHom (nsmulAddMonoidHom p) hresc
        (surjective_frobenius K p) hsurj_smul b
      exact ⟨a, by rwa [TauCeti.NovikovSeries.mapRingHom_apply]⟩
    let ordH : LinearOrder H := LinearOrder.lift' N hN
    let _ : LinearOrder H := ordH
    have : IsOrderedAddMonoid H :=
      { add_le_add_left := fun a b hab c ↦ by
          change N (a + c) ≤ N (b + c)
          have hab' : N a ≤ N b := hab
          rw [map_add, map_add]
          linarith }
    have : IsOrderedCancelAddMonoid H := inferInstance
    have hle : ∀ g h : H, g ≤ h ↔ N g ≤ N h := fun _ _ ↦ Iff.rfl
    have hpow_eq : ∀ a : NovikovSeries K H N, a ^ p = φ a := fun a ↦ by
      apply toHahnSeriesRingHom_injective hle
      rw [map_pow]
      ext g
      obtain ⟨γ, rfl⟩ := hsurj_smul g
      change ((toHahnSeriesRingHom hle a) ^ p).coeff (p • γ) =
        (toHahnSeriesRingHom hle (φ a)).coeff (nsmulAddMonoidHom p γ)
      rw [HahnSeries.coeff_pow_char_nsmul, coeff_toHahnSeriesRingHom, coeff_toHahnSeriesRingHom,
        mapRingHom_apply, coeff_map_of_injective _ _ hresc hinj_smul]
      rfl
    have : PerfectRing (NovikovSeries K H N) p := PerfectRing.ofSurjective _ p fun x ↦ by
      obtain ⟨y, rfl⟩ := hφ_surj x
      exact ⟨y, hpow_eq y⟩
    exact PerfectRing.toPerfectField (NovikovSeries K H N) p

/-- Over any perfect field `K`, the minimal Novikov field `minNovikovField K` is perfect. -/
instance instPerfectFieldMinNovikovField (K : Type*) [Field K] [PerfectField K] :
    PerfectField (minNovikovField K) :=
  perfectField_of_injective Function.injective_id

/-- Over any perfect field `K`, the maximal Novikov field `maxNovikovField K = HahnSeries ℝ K` is
perfect. -/
instance instPerfectFieldMaxNovikovField (K : Type*) [Field K] [PerfectField K] :
    PerfectField (maxNovikovField K) :=
  HahnSeries.instPerfectField

/-- **Arbitrary-characteristic algebraic closure criterion for `maxNovikovField K`.** For any field
`K` (of characteristic `0` or prime characteristic `p`), `maxNovikovField K` (`Λ^max_K = K⟦ℝ⟧`) is
algebraically closed if and only if `K` is algebraically closed. -/
@[simp, grind =]
theorem isAlgClosed_maxNovikovField_iff (K : Type*) [Field K] :
    IsAlgClosed (maxNovikovField K) ↔ IsAlgClosed K :=
  HahnSeries.isAlgClosed_iff_isAlgClosed_and_divisibleBy.trans (and_iff_left inferInstance)

/-- Nontrivial witness: `maxNovikovField (AlgebraicClosure (ZMod 2))` is algebraically closed in
characteristic `2`. -/
theorem isAlgClosed_maxNovikovField_algClosure_zmod2 :
    IsAlgClosed (maxNovikovField (AlgebraicClosure (ZMod 2))) :=
  (isAlgClosed_maxNovikovField_iff _).mpr inferInstance

/-- Negative witness: `maxNovikovField (ZMod 2)` is not algebraically closed. -/
theorem not_isAlgClosed_maxNovikovField_zmod2 :
    ¬ IsAlgClosed (maxNovikovField (ZMod 2)) := by
  rw [isAlgClosed_maxNovikovField_iff]
  intro h
  have : Infinite (ZMod 2) := IsAlgClosed.instInfinite
  exact not_finite (ZMod 2)

end NovikovPerfectAndMaxClosure

end TauCeti.NovikovSeries
