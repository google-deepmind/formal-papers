module

public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.SelmerGroup

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.NumberTheory.LocalField.FiniteExtension.SquareClass
import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField

/-!
# Singular Square Classes and Local Hilbert-Symbol Orthogonality Counts

For a global field $K$ ($\mathrm{char}(K) \neq 2$) and finite set $S$ of nonarchimedean places, a
square class in `TauCeti.SquareClassGroup K` is **$S$-singular** if its valuation parity vanishes
outside $S$, forming an $\mathbb{F}_2$-subspace $\mathbb{E}_S \le K^\times / (K^\times)^2$:
1. **Parity**: `PaperLib.NumberField.ordAt` (`= -toAdd (v.valuationOfNeZero a)`),
   `PaperLib.NumberField.valuationParityAt`, and `PaperLib.NumberField.oddValuationPrimeFinset`.
2. **Finiteness**: `PaperLib.NumberField.singularSquareClasses` $\simeq K(S, 2)$
   (`PaperLib.NumberField.exists_basis_singularSquareClasses`), and
   `PaperLib.FunctionField.singularSquareClasses` (finite over `[Finite k]` via $\mathrm{Cl}^0$).
3. **Non-dyadic vanishing**: even-valuation units at $(2 \notin \mathfrak{p}_v)$ pair to $+1$
   (`PaperLib.NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt`).
4. **Dyadic counts**: at $(2 \in \mathfrak{p}_v)$ of degree $n = [K_v : \mathbb{Q}_2] \ge 1$,
   $|K_v^\times / (K_v^\times)^2| = 2^{n+2}$, giving counts/densities for
   `PaperLib.NumberField.dyadicGoodFirstClasses` and global existence of $g, h \in K^\times$ with
   $(a, g)_v = 1$, $(g, h)_v = -1$.
5. **Witnesses on $\mathbb{Q}$**: $\mathbb{E}_\emptyset(\mathbb{Q}) = \langle[-1]\rangle$ and
   $|(\mathbb{Q}_2)^\times / ((\mathbb{Q}_2)^\times)^2| = 8$.

## Main declarations
- `PaperLib.NumberField.ordAt`, `PaperLib.NumberField.oddValuationPrimeFinset`,
  `PaperLib.NumberField.valuationParityAt`
- `PaperLib.NumberField.singularSquareClasses`,
  `PaperLib.NumberField.singularSquareClassesMulEquivSelmerGroup`,
  `PaperLib.NumberField.singularSquareClassesEquivSelmerGroup`,
  `PaperLib.NumberField.exists_basis_singularSquareClasses`
- `PaperLib.FunctionField.valuationParityAt`, `PaperLib.FunctionField.singularSquareClasses`,
  `PaperLib.FunctionField.finite_singularSquareClasses`,
  `PaperLib.FunctionField.exists_basis_singularSquareClasses`
- `PaperLib.NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt`
- `PaperLib.NumberField.natCard_squareClassGroup_adicCompletion_of_mem_two`,
  `PaperLib.NumberField.dyadicGoodFirstClasses`,
  `PaperLib.NumberField.ncard_dyadicGoodFirstClasses_of_not_isSquare`,
  `PaperLib.NumberField.ncard_dyadicGoodFirstClasses_of_isSquare`,
  `PaperLib.NumberField.ncard_hilbertSymbolOnSquareClasses_eq_neg_one`,
  `PaperLib.NumberField.exists_hilbertSymbol_eq_one_and_eq_neg_one_at_prime`
- `PaperLib.NumberField.singularSquareClasses_empty_rat`,
  `PaperLib.NumberField.natCard_squareClassGroup_rat_two`

## References

* Przemysław Koprowski, *Solving sums of squares in global fields*, arXiv:2111.08558 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum ValuativeRel IsLocalRing
open scoped WithZero NumberField

namespace PaperLib

/-! ### 1. Discrete valuation and parity on `TauCeti.SquareClassGroup K` -/

namespace NumberField

section ValuationAndParity

variable {K : Type*} [Field K] [NumberField K]

/-- Additively normalized discrete valuation `ord_v(a) ∈ ℤ` of `a : Kˣ` at `v`. -/
noncomputable def ordAt (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) : ℤ :=
  (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace a)).toAdd

/-- Definitional formula for `PaperLib.NumberField.ordAt`. -/
theorem ordAt_def (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) : ordAt v a =
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace a)).toAdd := by rfl

@[simp, grind =] theorem ordAt_one (v : HeightOneSpectrum (𝓞 K)) : ordAt v (1 : Kˣ) = 0 := by
  simp [ordAt_def]

@[simp, grind =] theorem ordAt_mul (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    ordAt v (a * b) = ordAt v a + ordAt v b := by simp [ordAt_def, toAdd_mul]

@[simp, grind =] theorem ordAt_inv (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ordAt v a⁻¹ = -ordAt v a := by simp [ordAt_def]

@[simp, grind =] theorem ordAt_div (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    ordAt v (a / b) = ordAt v a - ordAt v b := by rw [div_eq_mul_inv, ordAt_mul, ordAt_inv]; ring

@[simp, grind =] theorem ordAt_neg (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ordAt v (-a) = ordAt v a := by
  have hmap : v.unitAtFinitePlace (-a) = -(v.unitAtFinitePlace a) := Units.ext (by simp)
  rw [ordAt_def, ordAt_def, hmap, TauCeti.normalizedValuation_neg]

@[simp, grind =] theorem ordAt_pow (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (n : ℕ) :
    ordAt v (a ^ n) = n * ordAt v a := by simp [ordAt_def, toAdd_pow]

@[simp, grind =] theorem ordAt_zpow (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (n : ℤ) :
    ordAt v (a ^ n) = n * ordAt v a := by simp [ordAt_def, toAdd_zpow]

/-- `ordAt v a` equals `-Multiplicative.toAdd (v.valuationOfNeZero a)`. -/
theorem ordAt_eq_neg_toAdd_valuationOfNeZero (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ordAt v a = -Multiplicative.toAdd (v.valuationOfNeZero a) := by
  have hcoe : (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace a) : ℤᵐ⁰) =
      ((v.valuationOfNeZero a)⁻¹ : ℤᵐ⁰) := by
    have h1 := v.coe_normalizedValuation_unitsMap_algebraMap (K := K) a
    have hunit : Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a =
        v.unitAtFinitePlace a := Units.ext (by simp)
    rw [hunit] at h1; rw [h1, ← v.valuationOfNeZero_eq a]
  rw [ordAt_def, WithZero.coe_inj.mp hcoe, toAdd_inv]

/-- Converse sign formula `Multiplicative.toAdd (v.valuationOfNeZero a) = -ordAt v a`. -/
theorem toAdd_valuationOfNeZero_eq_neg_ordAt (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero a) = -ordAt v a := by
  rw [ordAt_eq_neg_toAdd_valuationOfNeZero, neg_neg]

/-- `ordAt v a = 0` holds if and only if `v.valuation K (a : K) = 1`. -/
theorem ordAt_eq_zero_iff (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ordAt v a = 0 ↔ v.valuation K (a : K) = 1 := by
  rw [ordAt_eq_neg_toAdd_valuationOfNeZero, neg_eq_zero, toAdd_eq_zero,
    ← WithZero.coe_inj, v.valuationOfNeZero_eq, WithZero.coe_one]

/-- Parity of `ordAt v a` agrees with parity of `Multiplicative.toAdd (v.valuationOfNeZero a)`. -/
theorem even_ordAt_iff_even_toAdd_valuationOfNeZero (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    Even (ordAt v a) ↔ Even (Multiplicative.toAdd (v.valuationOfNeZero a)) := by
  rw [ordAt_eq_neg_toAdd_valuationOfNeZero, even_neg]

/-- Oddness of `ordAt v a` agrees with oddness of `Multiplicative.toAdd (v.valuationOfNeZero a)`. -/
theorem odd_ordAt_iff_odd_toAdd_valuationOfNeZero (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    Odd (ordAt v a) ↔ Odd (Multiplicative.toAdd (v.valuationOfNeZero a)) := by
  rw [ordAt_eq_neg_toAdd_valuationOfNeZero, odd_neg]

/-- Every square in `Kˣ` has even `v`-adic valuation at every finite place `v`. -/
theorem even_ordAt_of_isSquare {a : Kˣ} (ha : IsSquare a) (v : HeightOneSpectrum (𝓞 K)) :
    Even (ordAt v a) := by obtain ⟨u, rfl⟩ := ha; exact ⟨ordAt v u, ordAt_mul v u u⟩

/-- A global unit `a : Kˣ` has nonzero valuation `ordAt v a ≠ 0` at only finitely many primes. -/
theorem finite_setOf_ordAt_ne_zero (a : Kˣ) :
    {v : HeightOneSpectrum (𝓞 K) | ordAt v a ≠ 0}.Finite :=
  (HeightOneSpectrum.finite_setOfPred_valuation_ne_one (R := 𝓞 K) a.ne_zero).subset fun v hv ↦
    mt (ordAt_eq_zero_iff v a).mpr hv

/-- A global unit `a : Kˣ` has odd valuation `Odd (ordAt v a)` at only finitely many primes. -/
theorem finite_setOf_odd_ordAt (a : Kˣ) : {v : HeightOneSpectrum (𝓞 K) | Odd (ordAt v a)}.Finite :=
  (finite_setOf_ordAt_ne_zero a).subset fun w hv h0 ↦ by
    rw [Set.mem_ofPred_eq, h0] at hv; exact Int.not_odd_zero hv

/-- The finite set of finite primes of `K` at which `a : Kˣ` has odd valuation. -/
noncomputable def oddValuationPrimeFinset (a : Kˣ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_setOf_odd_ordAt a).toFinset

/-- Definitional formula for `PaperLib.NumberField.oddValuationPrimeFinset`. -/
theorem oddValuationPrimeFinset_def (a : Kˣ) :
    oddValuationPrimeFinset a = (finite_setOf_odd_ordAt a).toFinset := by rfl

@[simp, grind =] theorem mem_oddValuationPrimeFinset_iff {v : HeightOneSpectrum (𝓞 K)} {a : Kˣ} :
    v ∈ oddValuationPrimeFinset a ↔ Odd (ordAt v a) := by
  rw [oddValuationPrimeFinset_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Outside `oddValuationPrimeFinset a`, `ordAt v a` is even. -/
theorem even_ordAt_of_not_mem_oddValuationPrimeFinset {v : HeightOneSpectrum (𝓞 K)} {a : Kˣ}
    (hv : v ∉ oddValuationPrimeFinset a) : Even (ordAt v a) :=
  Int.not_odd_iff_even.mp (mt mem_oddValuationPrimeFinset_iff.mpr hv)

private noncomputable def ordAtModAddHom (v : HeightOneSpectrum (𝓞 K)) : Additive Kˣ →+ ZMod 2 where
  toFun x := (ordAt v (Additive.toMul x) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp [toMul_add]

/-- The `𝔽₂`-linear discrete-valuation parity map `Kˣ / (Kˣ)² →ₗ[ZMod 2] ZMod 2` at `v`. -/
noncomputable def valuationParityAt (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.SquareClassGroup K →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2 <|
    QuotientAddGroup.lift (Subgroup.square Kˣ).toAddSubgroup (ordAtModAddHom v) fun x hx ↦ by
      rw [Additive.mem_toAddSubgroup, Subgroup.mem_square] at hx
      exact ZMod.intCast_eq_zero_iff_even.mpr (even_ordAt_of_isSquare hx v)

/-- Definitional characterization of `PaperLib.NumberField.valuationParityAt` on quotient
elements. -/
theorem valuationParityAt_def (v : HeightOneSpectrum (𝓞 K)) (x : Additive Kˣ) :
    valuationParityAt v (QuotientAddGroup.mk x) = (ordAt v (Additive.toMul x) : ZMod 2) := by rfl

@[simp, grind =] theorem valuationParityAt_squareClass (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    valuationParityAt v (TauCeti.squareClass a) = (ordAt v a : ZMod 2) := by
  rw [TauCeti.squareClass_def, valuationParityAt_def, toMul_ofMul]

theorem valuationParityAt_squareClass_eq_zero_iff (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    valuationParityAt v (TauCeti.squareClass a) = 0 ↔ Even (ordAt v a) := by
  rw [valuationParityAt_squareClass, ZMod.intCast_eq_zero_iff_even]

theorem valuationParityAt_squareClass_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    valuationParityAt v (TauCeti.squareClass a) = 1 ↔ Odd (ordAt v a) := by
  rw [← Int.not_even_iff_odd, ← valuationParityAt_squareClass_eq_zero_iff]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (valuationParityAt v (TauCeti.squareClass a))
    with h0 | h1
  · simp [h0]
  · simp [h1]

end ValuationAndParity

/-! ### 2. `S`-singular square classes `𝔼_S` and Selmer-group finiteness -/

section SingularSquareClasses

variable {K : Type*} [Field K] [NumberField K]

/-- The `𝔽₂`-subspace `𝔼_S ≤ SquareClassGroup K` of `S`-singular square classes. -/
noncomputable def singularSquareClasses (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Submodule (ZMod 2) (TauCeti.SquareClassGroup K) where
  carrier := {α | ∀ v ∉ S, valuationParityAt v α = 0}
  add_mem' hα hβ v hv := by rw [map_add, hα v hv, hβ v hv, add_zero]
  zero_mem' v _ := map_zero _
  smul_mem' c α hα v hv := by rw [map_smul, hα v hv, smul_zero]

/-- Definitional carrier formula for `PaperLib.NumberField.singularSquareClasses`. -/
theorem singularSquareClasses_def (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (singularSquareClasses S : Set (TauCeti.SquareClassGroup K)) =
      {α | ∀ v ∉ S, valuationParityAt v α = 0} := by rfl

@[grind =] theorem mem_singularSquareClasses_iff {S : Finset (HeightOneSpectrum (𝓞 K))}
    {α : TauCeti.SquareClassGroup K} :
    α ∈ singularSquareClasses S ↔ ∀ v ∉ S, valuationParityAt v α = 0 := by rfl

theorem squareClass_mem_singularSquareClasses_iff {S : Finset (HeightOneSpectrum (𝓞 K))}
    {a : Kˣ} : TauCeti.squareClass a ∈ singularSquareClasses S ↔ ∀ v ∉ S, Even (ordAt v a) := by
  simp only [mem_singularSquareClasses_iff, valuationParityAt_squareClass,
    ZMod.intCast_eq_zero_iff_even]

/-- Enlarging `S` enlarges `singularSquareClasses S`. -/
theorem singularSquareClasses_mono {S T : Finset (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T) :
    singularSquareClasses S ≤ singularSquareClasses T :=
  fun _ hα v hvT ↦ hα v (fun hvS ↦ hvT (hST hvS))

omit [NumberField K] in
private lemma subgroup_square_eq_range_powMonoidHom_two :
    Subgroup.square Kˣ = (powMonoidHom 2 : Kˣ →* Kˣ).range := by
  ext u; simp [Subgroup.mem_square, IsSquare, sq, eq_comm]

private noncomputable def multiplicativeSquareClassEquivPowTwo :
    Multiplicative (TauCeti.SquareClassGroup K) ≃* Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  (TauCeti.multiplicativeSquareClassEquiv (K := K)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq subgroup_square_eq_range_powMonoidHom_two)

omit [NumberField K] in
private theorem multiplicativeSquareClassEquivPowTwo_ofAdd_squareClass (a : Kˣ) :
    multiplicativeSquareClassEquivPowTwo (Multiplicative.ofAdd (TauCeti.squareClass a)) =
      QuotientGroup.mk a := by
  rw [multiplicativeSquareClassEquivPowTwo, MulEquiv.trans_apply,
    ← TauCeti.multiplicativeSquareClassEquiv_mk, MulEquiv.symm_apply_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]

private theorem mem_singularSquareClasses_iff_mem_selmerGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : TauCeti.SquareClassGroup K) :
    α ∈ singularSquareClasses S ↔ multiplicativeSquareClassEquivPowTwo (Multiplicative.ofAdd α) ∈
      IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K)
        (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) := by
  rw [← TauCeti.squareClass_toMul_out α, multiplicativeSquareClassEquivPowTwo_ofAdd_squareClass,
    squareClass_mem_singularSquareClasses_iff]
  exact forall₂_congr fun v _ ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff, Nat.cast_ofNat,
      ← even_iff_two_dvd, even_ordAt_iff_even_toAdd_valuationOfNeZero,
      HeightOneSpectrum.toAdd_valuationOfNeZero_eq_log]

/-- Explicit multiplicative isomorphism identifying `Multiplicative (singularSquareClasses S)` with
the `2`-Selmer group `K(S, 2)`. -/
noncomputable def singularSquareClassesMulEquivSelmerGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Multiplicative (singularSquareClasses S) ≃* IsDedekindDomain.selmerGroup
      (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) where
  toFun x := ⟨multiplicativeSquareClassEquivPowTwo
    (Multiplicative.ofAdd (Multiplicative.toAdd x).val),
    (mem_singularSquareClasses_iff_mem_selmerGroup S (Multiplicative.toAdd x).val).mp
      (Multiplicative.toAdd x).property⟩
  invFun y := Multiplicative.ofAdd
    ⟨Multiplicative.toAdd (multiplicativeSquareClassEquivPowTwo.symm y.val), by
      have hy := y.property
      rw [← multiplicativeSquareClassEquivPowTwo.apply_symm_apply y.val,
        ← ofAdd_toAdd (multiplicativeSquareClassEquivPowTwo.symm y.val)] at hy
      exact (mem_singularSquareClasses_iff_mem_selmerGroup S _).mpr hy⟩
  left_inv x := Multiplicative.toAdd.injective (Subtype.ext (by simp))
  right_inv y := Subtype.ext (by simp)
  map_mul' x₁ x₂ := Subtype.ext <| by
    change multiplicativeSquareClassEquivPowTwo
        (Multiplicative.ofAdd ((Multiplicative.toAdd x₁).val + (Multiplicative.toAdd x₂).val)) =
      multiplicativeSquareClassEquivPowTwo (Multiplicative.ofAdd (Multiplicative.toAdd x₁).val) *
        multiplicativeSquareClassEquivPowTwo (Multiplicative.ofAdd (Multiplicative.toAdd x₂).val)
    rw [ofAdd_add, map_mul]

theorem coe_singularSquareClassesMulEquivSelmerGroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : singularSquareClasses S) {a : Kˣ} (ha : x.val = TauCeti.squareClass a) :
    (singularSquareClassesMulEquivSelmerGroup S (Multiplicative.ofAdd x) :
      Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = QuotientGroup.mk a := by
  change multiplicativeSquareClassEquivPowTwo (Multiplicative.ofAdd x.val) = QuotientGroup.mk a
  rw [ha, multiplicativeSquareClassEquivPowTwo_ofAdd_squareClass]

/-- Explicit equivalence between `singularSquareClasses S` and the `2`-Selmer group `K(S, 2)`. -/
noncomputable def singularSquareClassesEquivSelmerGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    singularSquareClasses S ≃ IsDedekindDomain.selmerGroup
      (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) :=
  Multiplicative.ofAdd.trans (singularSquareClassesMulEquivSelmerGroup S).toEquiv

@[simp] theorem singularSquareClassesEquivSelmerGroup_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : singularSquareClasses S) : singularSquareClassesEquivSelmerGroup S x =
      singularSquareClassesMulEquivSelmerGroup S (Multiplicative.ofAdd x) := by rfl

@[simp] theorem singularSquareClassesEquivSelmerGroup_symm_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : IsDedekindDomain.selmerGroup
      (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)) :
    (singularSquareClassesEquivSelmerGroup S).symm y =
      Multiplicative.toAdd ((singularSquareClassesMulEquivSelmerGroup S).symm y) := by rfl

/-- For any finite set `S` of finite primes of `K`, `singularSquareClasses S` is finite. -/
instance instFiniteSingularSquareClasses (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite (singularSquareClasses S) := by
  have _ := IsDedekindDomain.finite_selmerGroup_of_numberField K
    (S : Set (HeightOneSpectrum (𝓞 K))) 2 S.finite_toSet
  exact Finite.of_equiv _ (singularSquareClassesEquivSelmerGroup S).symm

/-- `singularSquareClasses S` is finite-dimensional over `ZMod 2`. -/
instance instModuleFiniteSingularSquareClasses (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module.Finite (ZMod 2) (singularSquareClasses S) := Module.Finite.of_finite

/-- Existence of a finite `𝔽₂`-basis `B` of `singularSquareClasses S` represented by global units
`κ : Fin k → Kˣ`. -/
theorem exists_basis_singularSquareClasses (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (k : ℕ) (κ : Fin k → Kˣ) (B : Module.Basis (Fin k) (ZMod 2) (singularSquareClasses S)),
      ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j) := by
  let B := Module.finBasis (ZMod 2) (singularSquareClasses S)
  exact ⟨Module.finrank (ZMod 2) (singularSquareClasses S),
    fun j ↦ Additive.toMul (Quotient.out (B j : TauCeti.SquareClassGroup K)), B,
    fun j ↦ (TauCeti.squareClass_toMul_out _).symm⟩

end SingularSquareClasses

end NumberField

/-! ### 2b. Global function-field counterpart `PaperLib.FunctionField.singularSquareClasses` -/

namespace FunctionField

open TauCeti IntermediateField TauCeti.AlgebraicGeometry

section FunctionFieldSingular

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma even_ord_of_isSquare (P : Place k F) {a : Fˣ} (ha : IsSquare a) :
    Even (P.ord (a : F)) := by
  obtain ⟨u, rfl⟩ := ha; rw [Units.val_mul, P.ord_mul u.ne_zero u.ne_zero]
  exact ⟨P.ord (u : F), rfl⟩

private noncomputable def ordModAddHom (P : Place k F) : Additive Fˣ →+ ZMod 2 where
  toFun x := (P.ord ((Additive.toMul x : Fˣ) : F) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    change (P.ord ((((Additive.toMul x) * (Additive.toMul y) : Fˣ) : F)) : ZMod 2) = _
    rw [Units.val_mul, P.ord_mul (Additive.toMul x).ne_zero (Additive.toMul y).ne_zero]
    exact Int.cast_add _ _

/-- The `𝔽₂`-linear discrete-valuation parity map `Fˣ / (Fˣ)² →ₗ[ZMod 2] ZMod 2` at `P`. -/
noncomputable def valuationParityAt (P : Place k F) : SquareClassGroup F →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2 <|
    QuotientAddGroup.lift (Subgroup.square Fˣ).toAddSubgroup (ordModAddHom P) fun x hx ↦ by
      rw [Additive.mem_toAddSubgroup, Subgroup.mem_square] at hx
      exact ZMod.intCast_eq_zero_iff_even.mpr (even_ord_of_isSquare P hx)

/-- Definitional characterization of `PaperLib.FunctionField.valuationParityAt`. -/
theorem valuationParityAt_def (P : Place k F) (x : Additive Fˣ) : valuationParityAt P
    (QuotientAddGroup.mk x) = (P.ord ((Additive.toMul x : Fˣ) : F) : ZMod 2) := by rfl

@[simp, grind =] theorem valuationParityAt_squareClass (P : Place k F) (a : Fˣ) :
    valuationParityAt P (squareClass a) = (P.ord (a : F) : ZMod 2) := by
  rw [squareClass_def, valuationParityAt_def, toMul_ofMul]

theorem valuationParityAt_squareClass_eq_zero_iff (P : Place k F) (a : Fˣ) :
    valuationParityAt P (squareClass a) = 0 ↔ Even (P.ord (a : F)) := by
  rw [valuationParityAt_squareClass, ZMod.intCast_eq_zero_iff_even]

theorem valuationParityAt_squareClass_eq_one_iff (P : Place k F) (a : Fˣ) :
    valuationParityAt P (squareClass a) = 1 ↔ Odd (P.ord (a : F)) := by
  rw [← Int.not_even_iff_odd, ← valuationParityAt_squareClass_eq_zero_iff]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (valuationParityAt P (squareClass a))
    with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The `𝔽₂`-subspace `𝔼_S ≤ SquareClassGroup F` of `S`-singular square classes of `F / k`. -/
noncomputable def singularSquareClasses (S : Finset (Place k F)) :
    Submodule (ZMod 2) (SquareClassGroup F) where
  carrier := {α | ∀ P ∉ S, valuationParityAt P α = 0}
  add_mem' hα hβ P hP := by rw [map_add, hα P hP, hβ P hP, add_zero]
  zero_mem' P _ := map_zero _
  smul_mem' c α hα P hP := by rw [map_smul, hα P hP, smul_zero]

/-- Definitional carrier formula for `PaperLib.FunctionField.singularSquareClasses`. -/
theorem singularSquareClasses_def (S : Finset (Place k F)) :
    (singularSquareClasses S : Set (SquareClassGroup F)) =
      {α | ∀ P ∉ S, valuationParityAt P α = 0} := by rfl

@[grind =] theorem mem_singularSquareClasses_iff {S : Finset (Place k F)}
    {α : SquareClassGroup F} :
    α ∈ singularSquareClasses S ↔ ∀ P ∉ S, valuationParityAt P α = 0 := by rfl

theorem squareClass_mem_singularSquareClasses_iff {S : Finset (Place k F)} {a : Fˣ} :
    squareClass a ∈ singularSquareClasses S ↔ ∀ P ∉ S, Even (P.ord (a : F)) := by
  simp only [mem_singularSquareClasses_iff, valuationParityAt_squareClass,
    ZMod.intCast_eq_zero_iff_even]

/-- Enlarging `S` enlarges `PaperLib.FunctionField.singularSquareClasses S`. -/
theorem singularSquareClasses_mono {S T : Finset (Place k F)} (hST : S ⊆ T) :
    singularSquareClasses S ≤ singularSquareClasses T :=
  fun _ hα P hPT ↦ hα P (fun hPS ↦ hPT (hST hPS))

private lemma coeff_finset_sum_zsmul_ofPoint (T : Finset (Place k F)) (f : Place k F → ℤ)
    (Q : Place k F) : (∑ P ∈ T, f P • WeilDivisor.ofPoint P).coeff Q =
      let _ := Classical.decEq (Place k F); if Q ∈ T then f Q else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert P t hPt ih =>
    rw [Finset.sum_insert hPt, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, ih]
    by_cases hQP : Q = P
    · subst hQP; simp [WeilDivisor.coeff_ofPoint_self, hPt]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hQP, Finset.mem_insert, hQP]

private noncomputable def halfPrincipalDivisor (hF : IsFunctionField k F) (a : Fˣ) : Divisor k F :=
  ∑ P ∈ (Divisor.principal hF a).support, (P.ord (a : F) / 2) • WeilDivisor.ofPoint P

private lemma coeff_halfPrincipalDivisor (hF : IsFunctionField k F) (a : Fˣ) (Q : Place k F) :
    (halfPrincipalDivisor hF a).coeff Q = Q.ord (a : F) / 2 := by
  classical
  rw [halfPrincipalDivisor, coeff_finset_sum_zsmul_ofPoint]; dsimp only
  split_ifs with hQ
  · rfl
  · rw [WeilDivisor.mem_support_iff, not_not, Divisor.coeff_principal] at hQ; rw [hQ, Int.zero_ediv]

private lemma two_nsmul_halfPrincipalDivisor (hF : IsFunctionField k F) {a : Fˣ}
    (ha : ∀ P : Place k F, Even (P.ord (a : F))) :
    2 • halfPrincipalDivisor hF a = Divisor.principal hF a := by
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [WeilDivisor.coeff_nsmul, coeff_halfPrincipalDivisor, Divisor.coeff_principal]
  obtain ⟨m, hm⟩ := ha Q; omega

private lemma degree_halfPrincipalDivisor_eq_zero (hF : IsFunctionField k F) {a : Fˣ}
    (ha : ∀ P : Place k F, Even (P.ord (a : F))) :
    Divisor.degree (halfPrincipalDivisor hF a) = 0 := by
  have h2 : 2 • Divisor.degree (halfPrincipalDivisor hF a) = 0 := by
    rw [← map_nsmul, two_nsmul_halfPrincipalDivisor hF ha, Divisor.degree_principal hF]
  rw [nsmul_eq_mul] at h2; omega

private lemma constUnit_squareClass_mem_empty (u : (algebraicClosure k F)ˣ) :
    squareClass (Units.map (algebraicClosure k F).val.toMonoidHom u) ∈
      singularSquareClasses (∅ : Finset (Place k F)) := by
  rw [squareClass_mem_singularSquareClasses_iff]; intro P _
  have hval : ((Units.map (algebraicClosure k F).val.toMonoidHom u : Fˣ) : F) =
      ((u : algebraicClosure k F) : F) := rfl
  rw [hval, P.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp u.val.property)]
  exact Even.zero

private lemma finite_singularSquareClasses_empty [Finite k] (hF : IsFunctionField k F) :
    Finite (singularSquareClasses (∅ : Finset (Place k F))) := by
  classical
  let _ := Divisor.finite_ker_degreeClass hF
  have _ : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure k F) := Module.finite_of_finite k
  let rep (x : singularSquareClasses (∅ : Finset (Place k F))) : Fˣ :=
    Additive.toMul (Quotient.out x.val)
  have hrep_even (x : singularSquareClasses (∅ : Finset (Place k F))) (P : Place k F) :
      Even (P.ord (rep x : F)) := by
    have hx := x.property
    rw [← squareClass_toMul_out x.val, squareClass_mem_singularSquareClasses_iff] at hx
    exact hx P (Finset.notMem_empty P)
  let picOf (x : singularSquareClasses (∅ : Finset (Place k F))) : (Divisor.degreeClass hF).ker :=
    ⟨(Place.orderSystem hF).divisorClass (halfPrincipalDivisor hF (rep x)), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]
      exact degree_halfPrincipalDivisor_eq_zero hF (hrep_even x)⟩
  let constToEmpty (u : (algebraicClosure k F)ˣ) : singularSquareClasses (∅ : Finset (Place k F)) :=
    ⟨squareClass (Units.map (algebraicClosure k F).val.toMonoidHom u),
      constUnit_squareClass_mem_empty u⟩
  refine Finite.of_surjective (fun p : (Divisor.degreeClass hF).ker × (algebraicClosure k F)ˣ ↦
    if hc : ∃ x, picOf x = p.1 then hc.choose + constToEmpty p.2 else 0) fun x ↦ ?_
  have hex : ∃ y, picOf y = picOf x := ⟨x, rfl⟩
  set x₀ := hex.choose
  obtain ⟨g, hg⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp
    (by rw [map_sub, sub_eq_zero]; exact (congrArg Subtype.val hex.choose_spec).symm :
      (Place.orderSystem hF).divisorClass
        (halfPrincipalDivisor hF (rep x) - halfPrincipalDivisor hF (rep x₀)) = 0)
  have h2eq : Divisor.principal hF (rep x) - Divisor.principal hF (rep x₀) =
      2 • Divisor.principal hF g := by
    rw [← two_nsmul_halfPrincipalDivisor hF (hrep_even x),
      ← two_nsmul_halfPrincipalDivisor hF (hrep_even x₀), ← nsmul_sub, hg]
  let uF : Fˣ := rep x * (rep x₀)⁻¹ * (g ^ 2)⁻¹
  have hu_div : Divisor.principal hF uF = 0 := by
    refine WeilDivisor.ext fun Q ↦ ?_
    have hQ := congrArg (fun D : Divisor k F ↦ D.coeff Q) h2eq
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, Divisor.coeff_principal] at hQ
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero,
      show (uF : F) = (rep x : F) * ((rep x₀ : F)⁻¹ * ((g : F) ^ 2)⁻¹) by simp [uF, mul_assoc],
      Q.ord_mul (rep x).ne_zero (mul_ne_zero (inv_ne_zero (rep x₀).ne_zero)
        (inv_ne_zero (pow_ne_zero 2 g.ne_zero))),
      Q.ord_mul (inv_ne_zero (rep x₀).ne_zero) (inv_ne_zero (pow_ne_zero 2 g.ne_zero)),
      Q.ord_inv, Q.ord_inv, Q.ord_pow]; omega
  let u₀ : (algebraicClosure k F)ˣ := Units.mk0 ⟨(uF : F),
    (Divisor.principal_eq_zero_iff_mem_algebraicClosure hF uF).mp hu_div⟩
    (fun h ↦ uF.ne_zero (congrArg Subtype.val h))
  refine ⟨(picOf x, u₀), ?_⟩; dsimp only; rw [dite_eq_left hex]; apply Subtype.ext
  have hu₀_eq : Units.map (algebraicClosure k F).val.toMonoidHom u₀ = uF := Units.ext rfl
  have hrep_eq : rep x = rep x₀ * uF * g ^ 2 := by
    ext; simp only [uF, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    have hx0_ne : (rep x₀ : F) ≠ 0 := (rep x₀).ne_zero; have hg_ne : (g : F) ≠ 0 := g.ne_zero
    field_simp [hx0_ne, hg_ne]
  change x₀.val + squareClass (Units.map (algebraicClosure k F).val.toMonoidHom u₀) = x.val
  rw [hu₀_eq, ← squareClass_toMul_out x₀.val, ← squareClass_toMul_out x.val]
  change squareClass (rep x₀) + squareClass uF = squareClass (rep x)
  conv_rhs => rw [hrep_eq, squareClass_mul, squareClass_mul]
  rw [(squareClass_eq_zero_iff _).mpr ⟨g, sq g⟩]
  exact (add_zero (squareClass (rep x₀) + squareClass uF)).symm

/-- Over a global function field `F / k` with finite constant field `k`,
`PaperLib.FunctionField.singularSquareClasses S` is finite for every finite set of places
`S`. -/
theorem finite_singularSquareClasses [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) : Finite (singularSquareClasses S) := by
  classical
  have _ := finite_singularSquareClasses_empty hF
  let res : singularSquareClasses S → (S → ZMod 2) := fun x P ↦ valuationParityAt P.val x.val
  let incl : singularSquareClasses (∅ : Finset (Place k F)) → singularSquareClasses S :=
    fun z ↦ ⟨z.val, singularSquareClasses_mono (Finset.empty_subset S) z.property⟩
  refine Finite.of_surjective (fun p : (S → ZMod 2) × singularSquareClasses (∅ : Finset (Place k F))
    ↦ if hv : ∃ x₀, res x₀ = p.1 then hv.choose + incl p.2 else 0) fun x ↦ ?_
  have hex : ∃ x₀, res x₀ = res x := ⟨x, rfl⟩
  set x₀ := hex.choose
  have hdiff : (x - x₀).val ∈ singularSquareClasses (∅ : Finset (Place k F)) := by
    rw [mem_singularSquareClasses_iff]; intro P _
    by_cases hPS : P ∈ S
    · have hP := congrFun hex.choose_spec ⟨P, hPS⟩
      change valuationParityAt P (x.val - x₀.val) = 0; rw [map_sub, sub_eq_zero]; exact hP.symm
    · exact (x - x₀).property P hPS
  refine ⟨(res x, ⟨(x - x₀).val, hdiff⟩), ?_⟩
  dsimp only; rw [dite_eq_left hex]
  exact Subtype.ext (by change x₀.val + (x.val - x₀.val) = x.val; abel)

/-- Over a global function field `F / k` with finite constant field `k`,
`PaperLib.FunctionField.singularSquareClasses S` is finite-dimensional over `ZMod 2`. -/
theorem moduleFinite_singularSquareClasses [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) : Module.Finite (ZMod 2) (singularSquareClasses S) := by
  have _ := finite_singularSquareClasses hF S; exact Module.Finite.of_finite

/-- Over a global function field `F / k` with finite constant field `k`, `singularSquareClasses S`
admits a finite `𝔽₂`-basis represented by explicit global units `κ : Fin m → Fˣ`. -/
theorem exists_basis_singularSquareClasses [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    ∃ (m : ℕ) (κ : Fin m → Fˣ) (B : Module.Basis (Fin m) (ZMod 2) (singularSquareClasses S)),
      ∀ j, (B j : SquareClassGroup F) = squareClass (κ j) := by
  have _ := moduleFinite_singularSquareClasses hF S
  let B := Module.finBasis (ZMod 2) (singularSquareClasses S)
  exact ⟨Module.finrank (ZMod 2) (singularSquareClasses S),
    fun j ↦ Additive.toMul (Quotient.out (B j : SquareClassGroup F)), B,
    fun j ↦ (squareClass_toMul_out _).symm⟩

end FunctionFieldSingular
end FunctionField

/-! ### 3. Non-dyadic even-valuation Hilbert symbol vanishing -/

namespace NumberField
section NondyadicHilbert
variable {K : Type*} [Field K] [NumberField K]

private lemma exists_mul_sq_valued_eq_one_of_even_ordAt {v : HeightOneSpectrum (𝓞 K)} {a : Kˣ}
    (ha : Even (ordAt v a)) : ∃ c : (v.adicCompletion K)ˣ,
      Valued.v ((v.unitAtFinitePlace a * c ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
        1 := by
  obtain ⟨k, hk⟩ := ha; obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hϖ_val : (TauCeti.normalizedValuation (v.adicCompletion K) ϖ).toAdd = 1 := by
    rw [(TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]
  refine ⟨ϖ ^ (-k), ?_⟩; set u : (v.adicCompletion K)ˣ := v.unitAtFinitePlace a * (ϖ ^ (-k)) ^ 2
  have hu_norm : TauCeti.normalizedValuation (v.adicCompletion K) u = 1 := by
    apply Multiplicative.toAdd.injective
    have ha_def : (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace a)).toAdd =
        ordAt v a := rfl
    simp only [u, map_mul, map_pow, map_zpow, toAdd_mul, toAdd_pow, toAdd_zpow, ha_def, hk,
      hϖ_val, toAdd_one]; ring
  have h := v.normalizedValuationWithZero_adicCompletion (K := K) (u : v.adicCompletion K)
  rw [TauCeti.normalizedValuationWithZero_coe, hu_norm] at h; simpa [inv_eq_one] using h.symm

/-- At a non-dyadic finite prime `v` (`(2 : 𝓞 K) ∉ v.asIdeal`), any two global units `a, b : Kˣ`
with even `v`-adic valuations have trivial localized Hilbert symbol `(a, b)_v = 1`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∉ v.asIdeal) {a b : Kˣ}
    (ha : Even (ordAt v a)) (hb : Even (ordAt v b)) :
    TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 := by
  have h2 : v.valuation K 2 = 1 := by
    rw [show (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) from (map_ofNat (algebraMap (𝓞 K) K) 2).symm,
      v.valuation_of_algebraMap, v.intValuation_eq_one_iff]; exact hv
  obtain ⟨c₁, hc₁⟩ := exists_mul_sq_valued_eq_one_of_even_ordAt ha
  obtain ⟨c₂, hc₂⟩ := exists_mul_sq_valued_eq_one_of_even_ordAt hb
  rw [← TauCeti.hilbertSymbol_mul_sq_left (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) c₁,
    ← TauCeti.hilbertSymbol_mul_sq_right _ (v.unitAtFinitePlace b) c₂]
  exact TauCeti.hilbertSymbol_eq_one_of_valued_eq_one h2 hc₁ hc₂
end NondyadicHilbert

/-! ### 4. Dyadic local square-class cardinality `2^(n + 2)` and Hilbert-orthogonality counts -/

section DyadicHilbertCounts
variable {K : Type*} [Field K] [NumberField K]

private lemma two_mul_ncard_fiber_eq_natCard {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (f : V →ₗ[ZMod 2] ZMod 2) {y₀ : V} (hy₀ : f y₀ = 1) :
    2 * {x : V | f x = 0}.ncard = Nat.card V ∧ 2 * {x : V | f x = 1}.ncard = Nat.card V := by
  have himg : (fun x : V ↦ x + y₀) '' {x : V | f x = 0} = {x : V | f x = 1} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz, map_add, hx, hy₀, zero_add],
      fun hz ↦ ⟨z - y₀, by rw [map_sub, hz, hy₀, sub_self], sub_add_cancel z y₀⟩⟩
  have heq_card : {x : V | f x = 0}.ncard = {x : V | f x = 1}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (add_left_injective y₀)]
  have huniv : {x : V | f x = 0} ∪ {x : V | f x = 1} = (Set.univ : Set V) := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f x)
  have hdisj : Disjoint {x : V | f x = 0} {x : V | f x = 1} :=
    Set.disjoint_left.mpr fun _ hx0 hx1 ↦ zero_ne_one (hx0.symm.trans hx1)
  have hsum : {x : V | f x = 0}.ncard + {x : V | f x = 1}.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hdisj, huniv, Set.ncard_univ]
  omega

private lemma charZero_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

@[instance_reducible]
private noncomputable def invertibleTwoAdicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    Invertible (2 : v.adicCompletion K) :=
  let _ := charZero_adicCompletion v; invertibleOfNonzero two_ne_zero

private lemma four_le_natCard_squareClassGroup_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    4 ≤ Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) := by
  have _ := charZero_adicCompletion v
  rw [TauCeti.natCard_squareClassGroup (K := v.adicCompletion K) two_ne_zero]
  have hpow : 1 ≤ Nat.card 𝓀[v.adicCompletion K] ^
      TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero :=
    Nat.one_le_pow _ _ (Finite.one_lt_card : 1 < Nat.card 𝓀[v.adicCompletion K]).le
  omega

private lemma finite_squareClassGroup_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    Finite (TauCeti.SquareClassGroup (v.adicCompletion K)) :=
  Nat.finite_of_card_ne_zero (by have := four_le_natCard_squareClassGroup_adicCompletion v; omega)

/-- At a dyadic prime `v` (`(2 : 𝓞 K) ∈ v.asIdeal`), `𝓀[v.adicCompletion K]` has char `2`. -/
theorem charP_residueField_adicCompletion_two_of_mem_two {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) : CharP 𝓀[v.adicCompletion K] 2 := by
  have hdvd := (v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := 2)).mpr hv
  have hp : (ringChar 𝓀[v.adicCompletion K]).Prime := CharP.prime_ringChar 𝓀[v.adicCompletion K]
  exact ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one) ▸
    ringChar.charP 𝓀[v.adicCompletion K]

/-- Canonical `FinitePadicExtension (v.adicCompletion K) 2` structure at a dyadic prime `v`. -/
@[instance_reducible]
noncomputable def finitePadicExtensionAdicCompletionTwo {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 :=
  let _ := charP_residueField_adicCompletion_two_of_mem_two hv
  let _ := charZero_adicCompletion v
  TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) 2

/-- At any dyadic prime `v` (`(2 : 𝓞 K) ∈ v.asIdeal`), `1 ≤ [K_v : ℚ_2]`. -/
theorem one_le_finrank_padicTwo_adicCompletion_of_mem_two {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    1 ≤ Module.finrank ℚ_[2] (v.adicCompletion K) := by
  let _ := charP_residueField_adicCompletion_two_of_mem_two hv
  let _ := charZero_adicCompletion v
  have hrc : 2 = TauCeti.residueChar (v.adicCompletion K) :=
    TauCeti.eq_residueChar_of_charP_residueField (v.adicCompletion K) 2
  have he_pos : 1 ≤ TauCeti.natCastValuation (v.adicCompletion K) 2
      (Nat.cast_ne_zero.mpr (by decide)) := by
    simpa only [← hrc] using TauCeti.one_le_natCastValuation_residueChar_of_charZero
      (v.adicCompletion K)
  change 1 ≤ (let _ := finitePadicExtensionAdicCompletionTwo hv;
    Module.finrank ℚ_[2] (v.adicCompletion K))
  rw [finitePadicExtensionAdicCompletionTwo, TauCeti.finrank_over_padic_eq (v.adicCompletion K) 2]
  exact Nat.mul_pos he_pos (TauCeti.absoluteInertiaDegree_pos (v.adicCompletion K))

/-- At any dyadic prime `v` (`(2 : 𝓞 K) ∈ v.asIdeal`), `SquareClassGroup (v.adicCompletion K)` has
cardinality `2 ^ ([K_v : ℚ_2] + 2)`. -/
theorem natCard_squareClassGroup_adicCompletion_of_mem_two {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) =
      2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  let _ : TauCeti.FinitePadicExtension ℚ_[2] 2 :=
    { algebra := Algebra.id ℚ_[2], toModuleFinite := inferInstance,
      toValuativeExtension := inferInstance }
  have hval2 : TauCeti.natCastValuation ℚ_[2] 2 two_ne_zero = 1 := by
    rw [← TauCeti.absoluteRamificationIndex_eq_natCastValuation ℚ_[2] 2,
      TauCeti.absoluteRamificationIndex_padic 2]
  rw [TauCeti.natCard_squareClassGroup_eq_four_mul_pow_finrank (K := ℚ_[2]) two_ne_zero
    (v.adicCompletion K), Padic.natCard_residueField 2, hval2, pow_one]; ring

/-- The set of nontrivial local square classes `x ≠ 0` at `v` pairing to `+1` with `a`. -/
def dyadicGoodFirstClasses (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    Set (TauCeti.SquareClassGroup (v.adicCompletion K)) :=
  {x | TauCeti.hilbertSymbolOnSquareClasses
    (TauCeti.squareClass (v.unitAtFinitePlace a)) x = 1 ∧ x ≠ 0}

/-- Definitional formula for `PaperLib.NumberField.dyadicGoodFirstClasses`. -/
theorem dyadicGoodFirstClasses_def (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    dyadicGoodFirstClasses v a = {x | TauCeti.hilbertSymbolOnSquareClasses
      (TauCeti.squareClass (v.unitAtFinitePlace a)) x = 1 ∧ x ≠ 0} := by rfl

@[simp, grind =] theorem mem_dyadicGoodFirstClasses_iff {v : HeightOneSpectrum (𝓞 K)} {a : Kˣ}
    {x : TauCeti.SquareClassGroup (v.adicCompletion K)} : x ∈ dyadicGoodFirstClasses v a ↔
      TauCeti.hilbertSymbolOnSquareClasses (TauCeti.squareClass (v.unitAtFinitePlace a)) x = 1 ∧
        x ≠ 0 := by rfl

/-- Nondegeneracy on `SquareClassGroup (v.adicCompletion K)`: `x ≠ 0` iff `∃ y, (x, y)_v = -1`. -/
theorem ne_zero_iff_exists_hilbertSymbolOnSquareClasses_eq_neg_one
    (v : HeightOneSpectrum (𝓞 K)) (x : TauCeti.SquareClassGroup (v.adicCompletion K)) :
    x ≠ 0 ↔ ∃ y : TauCeti.SquareClassGroup (v.adicCompletion K),
      TauCeti.hilbertSymbolOnSquareClasses x y = -1 := by
  let _ := invertibleTwoAdicCompletion v
  refine ⟨fun hx ↦ TauCeti.exists_hilbertSymbolOnSquareClasses_eq_neg_one hx, ?_⟩
  rintro ⟨y, hy⟩ rfl; rw [TauCeti.hilbertSymbolOnSquareClasses_zero_left] at hy
  exact absurd hy (by decide)

private lemma two_mul_ncard_hilbert_fibers {v : HeightOneSpectrum (𝓞 K)}
    {α : TauCeti.SquareClassGroup (v.adicCompletion K)} (hα : α ≠ 0) :
    2 * {x : TauCeti.SquareClassGroup (v.adicCompletion K) |
        TauCeti.hilbertSymbolOnSquareClasses α x = 1}.ncard =
      Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) ∧
    2 * {x : TauCeti.SquareClassGroup (v.adicCompletion K) |
        TauCeti.hilbertSymbolOnSquareClasses α x = -1}.ncard =
      Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) := by
  let _ := invertibleTwoAdicCompletion v
  have _ := finite_squareClassGroup_adicCompletion v
  obtain ⟨y₀, hy₀⟩ := TauCeti.exists_hilbertSymbolOnSquareClasses_eq_neg_one hα
  have hfib := two_mul_ncard_fiber_eq_natCard
    (TauCeti.hilbertSymbolForm (v.adicCompletion K) α)
    ((TauCeti.hilbertSymbolForm_eq_one_iff α y₀).mpr hy₀)
  simp_rw [TauCeti.hilbertSymbolForm_eq_zero_iff, TauCeti.hilbertSymbolForm_eq_one_iff] at hfib
  exact hfib

private lemma one_div_two_pow_finrank_add_two_le {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    1 / (2 : ℚ) ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) ≤ 1 / 4 := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  have hn := one_le_finrank_padicTwo_adicCompletion_of_mem_two hv
  refine one_div_le_one_div_of_le (by norm_num) ?_
  calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
    _ ≤ (2 : ℚ) ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)

/-- At a dyadic prime `v`, when `a` is not a local square at `v`, `dyadicGoodFirstClasses v a` has
cardinality `2 ^ ([K_v : ℚ_2] + 1) - 1`. -/
theorem ncard_dyadicGoodFirstClasses_of_not_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {a : Kˣ} (ha : ¬ IsSquare (v.unitAtFinitePlace a)) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    (dyadicGoodFirstClasses v a).ncard =
      2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 1) - 1 := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  have _ := finite_squareClassGroup_adicCompletion v
  set α := TauCeti.squareClass (v.unitAtFinitePlace a)
  have h2 := (two_mul_ncard_hilbert_fibers (mt (TauCeti.squareClass_eq_zero_iff _).mp ha)).1
  rw [natCard_squareClassGroup_adicCompletion_of_mem_two hv,
    show 2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) =
      2 * 2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 1) by ring] at h2
  have hdiff : dyadicGoodFirstClasses v a =
      {x | TauCeti.hilbertSymbolOnSquareClasses α x = 1} \ {0} := by
    ext x; simp [dyadicGoodFirstClasses_def, α]
  have h0mem : (0 : TauCeti.SquareClassGroup (v.adicCompletion K)) ∈
      {x | TauCeti.hilbertSymbolOnSquareClasses α x = 1} := by simp
  rw [hdiff, Set.ncard_sdiff_singleton_of_mem h0mem, Nat.mul_left_cancel two_pos h2]

/-- Rational density `1 / 2 - 1 / 2 ^ ([K_v : ℚ_2] + 2)` of `dyadicGoodFirstClasses v a` when `a`
is not a local square at `v`. -/
theorem density_dyadicGoodFirstClasses_of_not_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {a : Kˣ} (ha : ¬ IsSquare (v.unitAtFinitePlace a)) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    ((dyadicGoodFirstClasses v a).ncard : ℚ) /
        (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ) =
      1 / 2 - 1 / (2 : ℚ) ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  set n := Module.finrank ℚ_[2] (v.adicCompletion K)
  rw [ncard_dyadicGoodFirstClasses_of_not_isSquare hv ha,
    natCard_squareClassGroup_adicCompletion_of_mem_two hv, Nat.cast_sub Nat.one_le_two_pow]
  push_cast; have hne : (2 : ℚ) ^ (n + 2) ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Lower bound `1 / 4 ≤ density` when `a` is not a local square at `v`. -/
theorem one_fourth_le_density_dyadicGoodFirstClasses_of_not_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {a : Kˣ} (ha : ¬ IsSquare (v.unitAtFinitePlace a)) :
    (1 / 4 : ℚ) ≤ ((dyadicGoodFirstClasses v a).ncard : ℚ) /
      (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ) := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  rw [density_dyadicGoodFirstClasses_of_not_isSquare hv ha]
  linarith [one_div_two_pow_finrank_add_two_le hv]

/-- At a dyadic prime `v`, when `a` is a local square at `v`, `dyadicGoodFirstClasses v a` has
cardinality `2 ^ ([K_v : ℚ_2] + 2) - 1`. -/
theorem ncard_dyadicGoodFirstClasses_of_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {a : Kˣ} (ha : IsSquare (v.unitAtFinitePlace a)) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    (dyadicGoodFirstClasses v a).ncard =
      2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) - 1 := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  let _ := invertibleTwoAdicCompletion v
  have _ := finite_squareClassGroup_adicCompletion v
  have h0 : TauCeti.squareClass (v.unitAtFinitePlace a) = 0 :=
    (TauCeti.squareClass_eq_zero_iff _).mpr ha
  have heq : dyadicGoodFirstClasses v a =
      (Set.univ : Set (TauCeti.SquareClassGroup (v.adicCompletion K))) \ {0} := by
    ext x; simp [dyadicGoodFirstClasses_def, h0]
  rw [heq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ 0), Set.ncard_univ,
    natCard_squareClassGroup_adicCompletion_of_mem_two hv]

/-- Rational density `1 - 1 / 2 ^ ([K_v : ℚ_2] + 2)` of `dyadicGoodFirstClasses v a` when `a` is a
local square at `v`. -/
theorem density_dyadicGoodFirstClasses_of_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {a : Kˣ} (ha : IsSquare (v.unitAtFinitePlace a)) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    ((dyadicGoodFirstClasses v a).ncard : ℚ) /
        (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ) =
      1 - 1 / (2 : ℚ) ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  set n := Module.finrank ℚ_[2] (v.adicCompletion K)
  rw [ncard_dyadicGoodFirstClasses_of_isSquare hv ha,
    natCard_squareClassGroup_adicCompletion_of_mem_two hv, Nat.cast_sub Nat.one_le_two_pow]
  push_cast; have hne : (2 : ℚ) ^ (n + 2) ≠ 0 := by positivity
  field_simp [hne]

/-- Lower bound `3 / 4 ≤ density` when `a` is a local square at `v`. -/
theorem three_fourths_le_density_dyadicGoodFirstClasses_of_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {a : Kˣ} (ha : IsSquare (v.unitAtFinitePlace a)) :
    (3 / 4 : ℚ) ≤ ((dyadicGoodFirstClasses v a).ncard : ℚ) /
      (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ) := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  rw [density_dyadicGoodFirstClasses_of_isSquare hv ha]
  linarith [one_div_two_pow_finrank_add_two_le hv]

/-- At a dyadic prime `v`, for any `x ≠ 0`, `{y | (x, y)_v = -1}` has cardinality
`2 ^ ([K_v : ℚ_2] + 1)`. -/
theorem ncard_hilbertSymbolOnSquareClasses_eq_neg_one {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) {x : TauCeti.SquareClassGroup (v.adicCompletion K)} (hx : x ≠ 0) :
    let _ := finitePadicExtensionAdicCompletionTwo hv
    {y | TauCeti.hilbertSymbolOnSquareClasses x y = -1}.ncard =
      2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 1) := by
  let _ := finitePadicExtensionAdicCompletionTwo hv
  have h2 := (two_mul_ncard_hilbert_fibers hx).2
  rw [natCard_squareClassGroup_adicCompletion_of_mem_two hv,
    show 2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 2) =
      2 * 2 ^ (Module.finrank ℚ_[2] (v.adicCompletion K) + 1) by ring] at h2
  exact Nat.mul_left_cancel two_pos h2

/-- For any finite prime `v` and any `x ≠ 0`, the rational density of `{y | (x, y)_v = -1}` in
`SquareClassGroup (v.adicCompletion K)` equals `1 / 2`. -/
theorem density_hilbertSymbolOnSquareClasses_eq_neg_one (v : HeightOneSpectrum (𝓞 K))
    {x : TauCeti.SquareClassGroup (v.adicCompletion K)} (hx : x ≠ 0) :
    (({y | TauCeti.hilbertSymbolOnSquareClasses x y = -1}.ncard : ℚ) /
      (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ)) = 1 / 2 := by
  have h2 := (two_mul_ncard_hilbert_fibers hx).2
  have hcard4 := four_le_natCard_squareClassGroup_adicCompletion v
  have hne : (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) ≠ 0)
  have hcast : (2 : ℚ) * ({y | TauCeti.hilbertSymbolOnSquareClasses x y = -1}.ncard : ℚ) =
      (Nat.card (TauCeti.SquareClassGroup (v.adicCompletion K)) : ℚ) := by exact_mod_cast h2
  rw [div_eq_iff hne]; linarith

private lemma isSquare_mul_of_isSquare_div_adicCompletion {v : HeightOneSpectrum (𝓞 K)}
    {x : Kˣ} {u : (v.adicCompletion K)ˣ}
    (hsq : IsSquare (algebraMap K (v.adicCompletion K) (x : K) / (u : v.adicCompletion K))) :
    IsSquare (v.unitAtFinitePlace x * u) := by
  have hdiv : IsSquare (v.unitAtFinitePlace x / u) := Units.isSquare_coe_iff.mp
    (by simpa only [Units.val_div_eq_div_val, unitAtFinitePlace_apply] using hsq)
  obtain ⟨w, hw⟩ := hdiv; refine ⟨w * u, Units.ext ?_⟩
  have hval := congrArg Units.val hw; rw [Units.val_div_eq_div_val, Units.val_mul] at hval
  simp only [Units.val_mul]; have hu0 : (u : v.adicCompletion K) ≠ 0 := u.ne_zero
  field_simp [hu0] at hval; rw [hval]; ring

/-- **Global weak-approximation existence of local Hilbert-symbol witnesses.** For every finite
prime `v : HeightOneSpectrum (𝓞 K)` of `K` and every `a : Kˣ`, there exist global units `g, h : Kˣ`
satisfying `(a, g)_v = 1` and `(g, h)_v = -1`. -/
theorem exists_hilbertSymbol_eq_one_and_eq_neg_one_at_prime
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ∃ g h : Kˣ, TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace g) = 1 ∧
      TauCeti.hilbertSymbol (v.unitAtFinitePlace g) (v.unitAtFinitePlace h) = -1 := by
  let _ := invertibleTwoAdicCompletion v; have _ := finite_squareClassGroup_adicCompletion v
  have hcard4 := four_le_natCard_squareClassGroup_adicCompletion v
  set α := TauCeti.squareClass (v.unitAtFinitePlace a)
  have h2_good : 2 ≤ {x | TauCeti.hilbertSymbolOnSquareClasses α x = 1}.ncard := by
    by_cases hα : α = 0
    · have huniv : {x | TauCeti.hilbertSymbolOnSquareClasses α x = 1} = Set.univ := by
        ext x; simp [hα]
      rw [huniv, Set.ncard_univ]; omega
    · have hfib := (two_mul_ncard_hilbert_fibers hα).1; omega
  have h0mem : (0 : TauCeti.SquareClassGroup (v.adicCompletion K)) ∈
      {x | TauCeti.hilbertSymbolOnSquareClasses α x = 1} := by simp
  have hgood_pos : 0 < (dyadicGoodFirstClasses v a).ncard := by
    have hdiff : dyadicGoodFirstClasses v a =
        {x | TauCeti.hilbertSymbolOnSquareClasses α x = 1} \ {0} := by
      ext x; simp [dyadicGoodFirstClasses_def, α]
    rw [hdiff, Set.ncard_sdiff_singleton_of_mem h0mem]; omega
  obtain ⟨x, hx_mem⟩ := Set.nonempty_of_ncard_ne_zero hgood_pos.ne'
  rw [mem_dyadicGoodFirstClasses_iff] at hx_mem
  obtain ⟨y, hy⟩ := TauCeti.exists_hilbertSymbolOnSquareClasses_eq_neg_one hx_mem.2
  set g₀ : (v.adicCompletion K)ˣ := Additive.toMul (Quotient.out x)
  set h₀ : (v.adicCompletion K)ˣ := Additive.toMul (Quotient.out y)
  let fg : ∀ w : ({v} : Finset (HeightOneSpectrum (𝓞 K))), (w.val.adicCompletion K)ˣ :=
    fun ⟨w, hw⟩ ↦ by cases Finset.mem_singleton.mp hw; exact g₀
  let fh : ∀ w : ({v} : Finset (HeightOneSpectrum (𝓞 K))), (w.val.adicCompletion K)ˣ :=
    fun ⟨w, hw⟩ ↦ by cases Finset.mem_singleton.mp hw; exact h₀
  obtain ⟨g, hg_sq, -⟩ := TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places
    {v} ∅ fg isEmptyElim
  obtain ⟨h, hh_sq, -⟩ := TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places
    {v} ∅ fh isEmptyElim
  have hg_mul := isSquare_mul_of_isSquare_div_adicCompletion
    (hg_sq ⟨v, Finset.mem_singleton_self v⟩)
  have hh_mul := isSquare_mul_of_isSquare_div_adicCompletion
    (hh_sq ⟨v, Finset.mem_singleton_self v⟩)
  refine ⟨g, h, ?_, ?_⟩
  · rw [TauCeti.hilbertSymbol_congr_sq (v.unitAtFinitePlace a) (v.unitAtFinitePlace a)
        (v.unitAtFinitePlace g) g₀ (IsSquare.mul_self _) hg_mul,
      ← TauCeti.hilbertSymbolOnSquareClasses_squareClass, TauCeti.squareClass_toMul_out]
    exact hx_mem.1
  · rw [TauCeti.hilbertSymbol_congr_sq (v.unitAtFinitePlace g) g₀
        (v.unitAtFinitePlace h) h₀ hg_mul hh_mul,
      ← TauCeti.hilbertSymbolOnSquareClasses_squareClass, TauCeti.squareClass_toMul_out,
      TauCeti.squareClass_toMul_out]; exact hy

end DyadicHilbertCounts

/-! ### 5. Concrete non-vacuity witnesses on `ℚ` -/

section RatExamples

/-- The unique dyadic finite place `(2)` of `ℚ`. -/
noncomputable def ratTwoPrime : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

/-- Definitional formula for `PaperLib.NumberField.ratTwoPrime`. -/
theorem ratTwoPrime_def :
    ratTwoPrime = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩ := by rfl

/-- `(2 : 𝓞 ℚ)` belongs to the dyadic prime ideal `ratTwoPrime.asIdeal`. -/
theorem two_mem_ratTwoPrime : (2 : 𝓞 ℚ) ∈ ratTwoPrime.asIdeal := by
  rw [ratTwoPrime_def]
  set v₂ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  have hgen : Rat.HeightOneSpectrum.natGenerator v₂ = 2 :=
    congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨2, Nat.prime_two⟩)
  rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator v₂, hgen, map_ofNat]
  exact Ideal.mem_span_singleton_self 2

/-- Over `ℚ`, `singularSquareClasses ∅` is spanned over `𝔽₂` by `[ -1 ]`. -/
theorem singularSquareClasses_empty_rat :
    singularSquareClasses (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) =
      Submodule.span (ZMod 2) {TauCeti.squareClass (-1 : ℚˣ)} := by
  refine le_antisymm (fun α hα ↦ ?_) ?_
  · have hcard1 : Fintype.card (ClassGroup (𝓞 ℚ)) = 1 := Rat.classNumber_eq
    have hsub : Subsingleton (ClassGroup (𝓞 ℚ)) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have htop : Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤ :=
      eq_top_iff.mpr fun c _ ↦ Subsingleton.elim 1 c ▸ Subgroup.one_mem _
    set q : ℚˣ := Additive.toMul (Quotient.out α)
    have hsel : (QuotientGroup.mk q : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) ∈
        IsDedekindDomain.selmerGroup
          (R := 𝓞 ℚ) (K := ℚ) (S := (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))) (n := 2) := by
      have hm := (mem_singularSquareClasses_iff_mem_selmerGroup ∅ α).mp hα
      rwa [← TauCeti.squareClass_toMul_out α,
        multiplicativeSquareClassEquivPowTwo_ofAdd_squareClass, Finset.coe_empty] at hm
    obtain ⟨c, hc⟩ := IsDedekindDomain.selmerGroup.exists_mul_pow_mem_unit ℚ ∅ 2 htop hsel
    let uO : (𝓞 ℚ)ˣ := (Set.unitEmptyEquivUnits (R := 𝓞 ℚ) ℚ) ⟨q * c ^ 2, hc⟩
    have huO : Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom uO = q * c ^ 2 :=
      Units.ext (Set.algebraMap_unitEmptyEquivUnits_apply (R := 𝓞 ℚ) ℚ ⟨q * c ^ 2, hc⟩)
    let uZ : ℤˣ := Units.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toMonoidHom uO
    have hcls_q : α = TauCeti.squareClass (Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom uO) := by
      rw [← TauCeti.squareClass_toMul_out α, huO, TauCeti.squareClass_mul,
        (TauCeti.squareClass_eq_zero_iff (c ^ 2)).mpr ⟨c, sq c⟩, add_zero]
    rcases Int.units_eq_one_or uZ with hu1 | hun1
    · have huO1 : uO = 1 := Units.ext ((Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective
        (by simpa [uZ] using congrArg Units.val hu1))
      rw [hcls_q, huO1, map_one, TauCeti.squareClass_one]; exact Submodule.zero_mem _
    · have huOn1 : uO = -1 := Units.ext ((Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective
        (by simpa [uZ] using congrArg Units.val hun1))
      have hmap_neg1 : Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom (-1 : (𝓞 ℚ)ˣ) = (-1 : ℚˣ) :=
        Units.ext (by simp)
      rw [hcls_q, huOn1, hmap_neg1]; exact Submodule.subset_span rfl
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      squareClass_mem_singularSquareClasses_iff]
    intro v _; rw [ordAt_neg, ordAt_one]; exact Even.zero

/-- Over `ℚ`, `singularSquareClasses ∅` has `𝔽₂`-dimension `1`. -/
theorem finrank_singularSquareClasses_empty_rat :
    Module.finrank (ZMod 2) (singularSquareClasses (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) = 1 := by
  rw [singularSquareClasses_empty_rat]; refine finrank_span_singleton ?_
  rw [ne_eq, TauCeti.squareClass_eq_zero_iff]; rintro ⟨u, hu⟩
  have hval : (-1 : ℚ) = (u : ℚ) * (u : ℚ) := by
    simpa only [Units.val_neg, Units.val_one, Units.val_mul] using congrArg Units.val hu
  nlinarith [mul_self_nonneg (u : ℚ)]

/-- At the dyadic prime `(2)` of `ℚ`, `SquareClassGroup (ratTwoPrime.adicCompletion ℚ)` has
cardinality `8`. -/
theorem natCard_squareClassGroup_rat_two :
    Nat.card (TauCeti.SquareClassGroup (ratTwoPrime.adicCompletion ℚ)) = 8 := by
  rw [ratTwoPrime_def]
  set v₂ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let _ : Algebra ℚ (v₂.adicCompletion ℚ) := instAlgebraAdicCompletion (𝓞 ℚ) ℚ v₂
  let e : ℚ_[2] ≃+* v₂.adicCompletion ℚ :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).toAlgEquiv.toRingEquiv
  have hcard : Nat.card (TauCeti.SquareClassGroup ℚ_[2]) =
      Nat.card (TauCeti.SquareClassGroup (v₂.adicCompletion ℚ)) := Nat.card_congr
    { toFun := e.toRingHom.squareClassMap, invFun := e.symm.toRingHom.squareClassMap
      left_inv := fun x ↦ by
        rw [← LinearMap.comp_apply, ← RingHom.squareClassMap_comp,
          show e.symm.toRingHom.comp e.toRingHom = RingHom.id ℚ_[2] from
            RingHom.ext fun z ↦ e.symm_apply_apply z,
          RingHom.squareClassMap_id, LinearMap.id_apply]
      right_inv := fun y ↦ by
        rw [← LinearMap.comp_apply, ← RingHom.squareClassMap_comp,
          show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
            RingHom.ext fun z ↦ e.apply_symm_apply z,
          RingHom.squareClassMap_id, LinearMap.id_apply] }
  rw [← hcard]
  let _ : TauCeti.FinitePadicExtension ℚ_[2] 2 :=
    { algebra := Algebra.id ℚ_[2], toModuleFinite := inferInstance,
      toValuativeExtension := inferInstance }
  rw [TauCeti.natCard_squareClassGroup_dyadic, Padic.natCard_residueField 2,
    TauCeti.absoluteRamificationIndex_padic 2]; norm_num

/-- At the dyadic prime `(2)` of `ℚ`, `[ratTwoPrime.adicCompletion ℚ : ℚ_[2]] = 1`. -/
theorem finrank_padicTwo_ratTwoPrime :
    let _ := finitePadicExtensionAdicCompletionTwo two_mem_ratTwoPrime
    Module.finrank ℚ_[2] (ratTwoPrime.adicCompletion ℚ) = 1 := by
  let _ := finitePadicExtensionAdicCompletionTwo two_mem_ratTwoPrime
  have h := natCard_squareClassGroup_adicCompletion_of_mem_two two_mem_ratTwoPrime
  rw [natCard_squareClassGroup_rat_two] at h
  have hpow : 2 ^ (Module.finrank ℚ_[2] (ratTwoPrime.adicCompletion ℚ) + 2) = 2 ^ 3 := by omega
  have heq := Nat.pow_right_injective (by norm_num : 1 < 2) hpow; omega
end RatExamples
end NumberField
end PaperLib
