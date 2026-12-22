module

public import PaperLib.FieldTheory.Galois.PClosedField
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.IsAlgClosed.Units

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.RatFunc.Valuation

/-!
# Characterizations, Transport, Roots of Unity, and Witnesses for Algebraically Closed Fields

This module extends `Mathlib.FieldTheory.IsAlgClosed.Basic`, `Mathlib.FieldTheory.IsSepClosed`,
`TauCeti.FieldTheory.IsAlgClosed.Units`, and `PaperLib.FieldTheory.Galois.PClosedField` with:

1. **Equivalence and surjective-hom transport**:
   universe-polymorphic transport of `IsAlgClosed` and `IsAlgClosure` along ring equivalences,
   surjective ring homomorphisms, and algebra equivalences (`RingEquiv.isAlgClosed`,
   `RingHom.isAlgClosed_of_surjective`, `AlgEquiv.isAlgClosed`, `IsAlgClosure.of_ringEquiv`,
   `AlgEquiv.isAlgClosure`, and their `_iff` equivalences).
2. **Nine-way `List.TFAE`, coprime $p$-closed criterion, and integral/division-algebra rigidity**:
   the nine-way omnibus characterization `IsAlgClosed.tfae`, coprime $m$- and $n$-closedness
   (`Field.isAlgClosed_of_isPClosed_of_coprime`, `Field.isAlgClosed_iff_forall_prime_isPClosed`),
   and canonical isomorphism `IsAlgClosed.algEquivOfIsIntegral` onto any integral domain algebra
   in any universe, yielding `IsAlgClosed.isField_of_isIntegral`,
   `IsAlgClosed.finrank_eq_one_of_isIntegral`, `IsAlgClosed.instUniqueAlgHomOfIsIntegral`, and
   commutativity of algebraic division algebras (`IsAlgClosed.mul_comm_of_isAlgebraic`).
3. **Multiplicative divisibility, $\mathbb{Z}$-rootability, and roots of unity in all
   characteristics**:
   power surjectivity (`IsAlgClosed.pow_surjective`, `IsAlgClosed.units_powMonoidHom_surjective`,
   `IsAlgClosed.units_zpow_surjective`), cyclotomic root counts
   when `(n : K) ≠ 0`, prime-characteristic `p`-power collapse (`rootsOfUnity_mul_charP_pow`,
   `rootsOfUnity_eq_ordCompl`), exact prime-characteristic count `ordCompl[p] n`
   (`IsAlgClosed.natCard_rootsOfUnity_charP`, `IsAlgClosed.natCard_rootsOfUnity_eq_iff_ne_zero`).
4. **Separating `[Nontrivial]` witnesses**:
   concrete witnesses on `ℂ`, `ℝ`, `ℚ`, `ZMod p`, and `SeparableClosure (RatFunc (ZMod p))`.

## Main declarations

- `RingEquiv.isAlgClosed`, `RingEquiv.isAlgClosed_iff`, `RingHom.isAlgClosed_of_surjective`,
  `AlgEquiv.isAlgClosed`, `AlgEquiv.isAlgClosed_iff`, `IsAlgClosure.of_ringEquiv`,
  `IsAlgClosure.iff_of_ringEquiv`, `AlgEquiv.isAlgClosure`, `AlgEquiv.isAlgClosure_iff`
- `IsAlgClosed.iff_forall_degree_pos_exists_isRoot`,
  `IsAlgClosed.iff_forall_monic_natDegree_pos_exists_isRoot`,
  `IsAlgClosed.iff_forall_irreducible_degree_eq_one`,
  `IsAlgClosed.iff_forall_natDegree_ne_zero_eval_surjective`,
  `IsAlgClosed.iff_forall_isAlgebraic_bijective_algebraMap`,
  `IsAlgClosed.iff_forall_finiteDimensional_finrank_eq_one`,
  `IsAlgClosed.iff_forall_algebraicClosure_eq_bot`,
  `IsAlgClosed.iff_perfectField_and_isSepClosed`, `IsAlgClosed.tfae`,
  `Field.isAlgClosed_of_isPClosed_of_coprime`, `Field.isAlgClosed_iff_forall_prime_isPClosed`
- `IsAlgClosed.algEquivOfIsIntegral`, `IsAlgClosed.isField_of_isIntegral`,
  `IsAlgClosed.finrank_eq_one_of_isIntegral`, `IsAlgClosed.instUniqueAlgHomOfIsIntegral`,
  `IsAlgClosed.mul_comm_of_isAlgebraic`
- `IsAlgClosed.not_finite`, `IsAlgClosed.pow_surjective`,
  `IsAlgClosed.units_powMonoidHom_surjective`, `IsAlgClosed.units_zpow_surjective`,
  `IsAlgClosed.separable_X_pow_sub_one`, `IsAlgClosed.splits_X_pow_sub_one`,
  `IsAlgClosed.isCyclic_rootsOfUnity`, `IsAlgClosed.natCard_rootsOfUnity`,
  `IsAlgClosed.exists_isPrimitiveRoot`, `IsAlgClosed.exists_isPrimitiveRoot_iff_ne_zero`,
  `IsAlgClosed.card_primitiveRoots`, `IsAlgClosed.natCard_isPrimitiveRoot`,
  `IsAlgClosed.pow_prime_pow_eq_one_iff`, `IsAlgClosed.rootsOfUnity_prime_pow_eq_bot`,
  `IsAlgClosed.natCard_rootsOfUnity_prime_pow`, `rootsOfUnity_mul_charP_pow`,
  `rootsOfUnity_eq_ordCompl`, `IsAlgClosed.natCard_rootsOfUnity_charP`,
  `IsAlgClosed.natCard_rootsOfUnity_eq_iff_ne_zero`
- `IsAlgClosed.complex_isAlgClosed_and_perfectField_and_isSepClosed`,
  `IsAlgClosed.zmod_perfectField_and_not_isSepClosed_and_not_isAlgClosed`,
  `IsAlgClosed.rat_perfectField_and_not_isSepClosed_and_not_isAlgClosed`,
  `IsAlgClosed.separableClosure_ratFunc_zmod_not_perfectField`,
  `IsAlgClosed.real_isPClosed_two_and_not_isAlgClosed`
-/

@[expose] public section

universe u

open Module Polynomial IntermediateField

/-! ### 1. Ring- and algebra-equivalence transport -/

section RingEquivTransport

variable {K K' : Type*} [Field K] [Field K']

/-- Algebraic closure transfers along a ring isomorphism of fields in arbitrary universes. -/
theorem RingEquiv.isAlgClosed (e : K ≃+* K') [IsAlgClosed K] : IsAlgClosed K' where
  splits p := by
    have hp : ((p.map e.symm.toRingHom).map e.toRingHom).Splits :=
      (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
    simpa [Polynomial.map_map] using hp

/-- Two ring-isomorphic fields (in arbitrary universes) are simultaneously algebraically closed or
not algebraically closed. -/
theorem RingEquiv.isAlgClosed_iff (e : K ≃+* K') : IsAlgClosed K ↔ IsAlgClosed K' :=
  ⟨fun _ ↦ e.isAlgClosed, fun _ ↦ e.symm.isAlgClosed⟩

/-- Algebraic closedness transfers along a surjective ring homomorphism of fields in arbitrary
universes. -/
theorem RingHom.isAlgClosed_of_surjective [IsAlgClosed K] {φ : K →+* K'}
    (hφ : Function.Surjective φ) : IsAlgClosed K' :=
  (RingEquiv.ofBijective φ ⟨φ.injective, hφ⟩).isAlgClosed

/-- Algebraic closedness transfers along an algebra isomorphism of fields in arbitrary universes. -/
theorem AlgEquiv.isAlgClosed {R : Type*} [CommSemiring R] [Algebra R K] [Algebra R K']
    [IsAlgClosed K] (e : K ≃ₐ[R] K') : IsAlgClosed K' :=
  e.toRingEquiv.isAlgClosed

/-- Two algebra-isomorphic fields (in arbitrary universes) are simultaneously algebraically closed
or not algebraically closed. -/
theorem AlgEquiv.isAlgClosed_iff {R : Type*} [CommSemiring R] [Algebra R K] [Algebra R K']
    (e : K ≃ₐ[R] K') : IsAlgClosed K ↔ IsAlgClosed K' :=
  e.toRingEquiv.isAlgClosed_iff

/-- Being an algebraic closure transfers across a pair of ring isomorphisms intertwining the
structure maps, across arbitrary universes. -/
theorem IsAlgClosure.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R K] [Algebra S K'] [IsTorsionFree R K] [IsTorsionFree S K'] [IsAlgClosure R K]
    (eR : R ≃+* S) (eK : K ≃+* K')
    (h : (eK : K →+* K').comp (algebraMap R K) = (algebraMap S K').comp eR) :
    IsAlgClosure S K' where
  isAlgClosed :=
    have : IsAlgClosed K := IsAlgClosure.isAlgClosed R
    eK.isAlgClosed
  isAlgebraic := ⟨fun y ↦ by
    obtain ⟨p, hp0, hpy⟩ := IsAlgClosure.isAlgebraic.isAlgebraic (R := R) (eK.symm y)
    refine ⟨p.map (eR : R →+* S), fun hmap ↦ hp0 <|
      Polynomial.map_injective (eR : R →+* S) eR.injective (by simpa using hmap), ?_⟩
    rw [aeval_def, Polynomial.eval₂_map, ← h]
    have hcomm : Polynomial.eval₂ ((eK : K →+* K').comp (algebraMap R K)) y p =
        eK (Polynomial.eval₂ (algebraMap R K) (eK.symm y) p) := by
      simpa [RingEquiv.apply_symm_apply] using
        (Polynomial.hom_eval₂ p (algebraMap R K) (eK : K →+* K') (eK.symm y)).symm
    rw [hcomm, ← aeval_def, hpy, map_zero]⟩

/-- Being an algebraic closure is invariant under a pair of ring isomorphisms intertwining the
structure maps, across arbitrary universes. -/
theorem IsAlgClosure.iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R K] [Algebra S K'] [IsTorsionFree R K] [IsTorsionFree S K']
    (eR : R ≃+* S) (eK : K ≃+* K')
    (h : (eK : K →+* K').comp (algebraMap R K) = (algebraMap S K').comp eR) :
    IsAlgClosure R K ↔ IsAlgClosure S K' := by
  refine ⟨fun _ ↦ of_ringEquiv eR eK h, fun _ ↦ of_ringEquiv eR.symm eK.symm ?_⟩
  ext s
  apply eK.injective
  simpa using (RingHom.congr_fun h (eR.symm s)).symm

/-- Being an algebraic closure over a commutative ring `R` transfers along an `R`-algebra
equivalence of fields across arbitrary universes. -/
theorem AlgEquiv.isAlgClosure {R : Type*} [CommRing R] [Algebra R K] [Algebra R K']
    [IsTorsionFree R K] [IsTorsionFree R K'] [IsAlgClosure R K] (e : K ≃ₐ[R] K') :
    IsAlgClosure R K' :=
  IsAlgClosure.of_ringEquiv (RingEquiv.refl R) e.toRingEquiv (by ext r; simp)

/-- Being an algebraic closure over a commutative ring `R` is invariant under `R`-algebra
equivalences of fields across arbitrary universes. -/
theorem AlgEquiv.isAlgClosure_iff {R : Type*} [CommRing R] [Algebra R K] [Algebra R K']
    [IsTorsionFree R K] [IsTorsionFree R K'] (e : K ≃ₐ[R] K') :
    IsAlgClosure R K ↔ IsAlgClosure R K' :=
  ⟨fun _ ↦ e.isAlgClosure, fun _ ↦ e.symm.isAlgClosure⟩

end RingEquivTransport

/-! ### 2. Nine-way `List.TFAE`, coprime $p$-closedness, and integral/division-algebra rigidity -/

namespace IsAlgClosed

section Characterizations

variable {K : Type u} [Field K]

/-- A field `K` is algebraically closed if and only if every polynomial over `K` of positive degree
has a root in `K`. -/
theorem iff_forall_degree_pos_exists_isRoot :
    IsAlgClosed K ↔ ∀ p : K[X], 0 < p.degree → ∃ x : K, p.IsRoot x :=
  ⟨fun _ p hp ↦ IsAlgClosed.exists_root p hp.ne',
    fun h ↦ IsAlgClosed.of_exists_root K fun p _ hirr ↦ h p (degree_pos_of_irreducible hirr)⟩

/-- A field `K` is algebraically closed if and only if every monic polynomial over `K` of positive
natural degree has a root in `K`. -/
theorem iff_forall_monic_natDegree_pos_exists_isRoot :
    IsAlgClosed K ↔ ∀ p : K[X], p.Monic → 0 < p.natDegree → ∃ x : K, p.IsRoot x :=
  ⟨fun _ p _ hp ↦ IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp).ne',
    fun h ↦ IsAlgClosed.of_exists_root K fun p hmon hirr ↦ h p hmon hirr.natDegree_pos⟩

/-- A field `K` is algebraically closed if and only if every irreducible polynomial over `K` has
degree `1`. -/
theorem iff_forall_irreducible_degree_eq_one :
    IsAlgClosed K ↔ ∀ p : K[X], Irreducible p → p.degree = 1 :=
  ⟨fun _ _ hp ↦ IsAlgClosed.degree_eq_one_of_irreducible K hp,
    fun h ↦ IsAlgClosed.of_exists_root K fun p _ hirr ↦
      exists_root_of_degree_eq_one (h p hirr)⟩

/-- A field `K` is algebraically closed if and only if for every nonconstant polynomial `p` over `K`
(`p.natDegree ≠ 0`), polynomial evaluation `p.eval : K → K` is surjective. -/
theorem iff_forall_natDegree_ne_zero_eval_surjective :
    IsAlgClosed K ↔ ∀ p : K[X], p.natDegree ≠ 0 → Function.Surjective p.eval := by
  refine ⟨fun _ p hp ↦ IsAlgClosed.eval_surjective hp,
    fun h ↦ iff_forall_degree_pos_exists_isRoot.mpr fun p hp ↦ ?_⟩
  obtain ⟨x, hx⟩ := h p (natDegree_pos_iff_degree_pos.mpr hp).ne' 0
  exact ⟨x, hx⟩

/-- A field `K : Type u` is algebraically closed if and only if for every algebraic field extension
`L : Type u` of `K`, the structure homomorphism `algebraMap K L` is bijective. -/
theorem iff_forall_isAlgebraic_bijective_algebraMap :
    IsAlgClosed K ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
        Function.Bijective (algebraMap K L) := by
  refine ⟨fun _ L _ _ _ ↦ IsAlgClosed.algebraMap_bijective_of_isIntegral, fun h ↦ ?_⟩
  have hbot : algebraicClosure K (AlgebraicClosure K) = ⊥ :=
    bot_unique fun x hx ↦ by
      obtain ⟨y, hy⟩ := (h (algebraicClosure K (AlgebraicClosure K))).2 ⟨x, hx⟩
      exact ⟨y, congrArg (algebraMap (algebraicClosure K (AlgebraicClosure K)) _) hy⟩
  exact (IsAlgClosed.algebraicClosure_eq_bot_iff K (AlgebraicClosure K)).mp hbot

/-- A field `K : Type u` is algebraically closed if and only if every finite-dimensional field
extension `L : Type u` of `K` has vector-space dimension `Module.finrank K L = 1`. -/
theorem iff_forall_finiteDimensional_finrank_eq_one :
    IsAlgClosed K ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L = 1 := by
  refine ⟨fun _ L _ _ _ ↦ ?_, IsAlgClosed.of_finiteDimensional_imp_finrank_eq_one K⟩
  have hbij : Function.Bijective (Algebra.ofId K L) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact (AlgEquiv.ofBijective (Algebra.ofId K L) hbij).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_self K)

/-- A field `K : Type u` is algebraically closed if and only if its relative algebraic closure
`algebraicClosure K E` equals `⊥` inside every field extension `E : Type u` of `K`. -/
theorem iff_forall_algebraicClosure_eq_bot :
    IsAlgClosed K ↔ ∀ (E : Type u) [Field E] [Algebra K E], algebraicClosure K E = ⊥ :=
  ⟨fun _ _ _ _ ↦ IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _,
    fun h ↦ (IsAlgClosed.algebraicClosure_eq_bot_iff K (AlgebraicClosure K)).mp
      (h (AlgebraicClosure K))⟩

/-- A field `K` is algebraically closed if and only if `K` is both a perfect field and separably
closed. -/
theorem iff_perfectField_and_isSepClosed :
    IsAlgClosed K ↔ PerfectField K ∧ IsSepClosed K :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ IsSepClosed.isAlgClosed_of_perfectField K⟩

variable (K) in
/-- **Nine-way equivalence characterizing algebraically closed fields** (`K : Type u`):
1. `IsAlgClosed K`;
2. every polynomial `p : K[X]` with `0 < p.degree` has a root in `K`;
3. every monic polynomial `p : K[X]` with `0 < p.natDegree` has a root in `K`;
4. every irreducible polynomial `p : K[X]` has degree `1`;
5. for every polynomial `p : K[X]` with `p.natDegree ≠ 0`, `p.eval : K → K` is surjective;
6. for every algebraic field extension `L : Type u` of `K`, `algebraMap K L` is bijective;
7. for every finite-dimensional field extension `L : Type u` of `K`, `Module.finrank K L = 1`;
8. for every field extension `E : Type u` of `K`, `algebraicClosure K E = ⊥`;
9. `PerfectField K ∧ IsSepClosed K`. -/
theorem tfae :
    [IsAlgClosed K,
      ∀ p : K[X], 0 < p.degree → ∃ x : K, p.IsRoot x,
      ∀ p : K[X], p.Monic → 0 < p.natDegree → ∃ x : K, p.IsRoot x,
      ∀ p : K[X], Irreducible p → p.degree = 1,
      ∀ p : K[X], p.natDegree ≠ 0 → Function.Surjective p.eval,
      ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
        Function.Bijective (algebraMap K L),
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L = 1,
      ∀ (E : Type u) [Field E] [Algebra K E], algebraicClosure K E = ⊥,
      PerfectField K ∧ IsSepClosed K].TFAE := by
  tfae_have 1 ↔ 2 := iff_forall_degree_pos_exists_isRoot
  tfae_have 1 ↔ 3 := iff_forall_monic_natDegree_pos_exists_isRoot
  tfae_have 1 ↔ 4 := iff_forall_irreducible_degree_eq_one
  tfae_have 1 ↔ 5 := iff_forall_natDegree_ne_zero_eval_surjective
  tfae_have 1 ↔ 6 := iff_forall_isAlgebraic_bijective_algebraMap
  tfae_have 1 ↔ 7 := iff_forall_finiteDimensional_finrank_eq_one
  tfae_have 1 ↔ 8 := iff_forall_algebraicClosure_eq_bot
  tfae_have 1 ↔ 9 := iff_perfectField_and_isSepClosed
  tfae_finish

end Characterizations

section IntegralDomainUpgrade

/-- Canonical `K`-algebra isomorphism `K ≃ₐ[K] L` from an algebraically closed field `K` onto any
integral (equivalently algebraic) domain `L` over `K` in any universe, with explicit inverse sending
`y : L` to `-(minpoly K y).coeff 0`. -/
noncomputable def algEquivOfIsIntegral (K L : Type*) [Field K] [IsAlgClosed K]
    [Ring L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] : K ≃ₐ[K] L where
  toFun := algebraMap K L
  invFun y := -(minpoly K y).coeff 0
  left_inv x := by
    dsimp only
    rw [minpoly.algebraMap_eq (algebraMap K L).injective, minpoly.eq_X_sub_C' x]
    simp
  right_inv y := by
    dsimp only
    have hmon : (minpoly K y).leadingCoeff = 1 :=
      minpoly.monic (Algebra.IsIntegral.isIntegral y)
    have hdeg : (minpoly K y).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible K
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral y))
    have haeval : aeval y (minpoly K y) = 0 := minpoly.aeval K y
    rw [eq_X_add_C_of_degree_eq_one hdeg, hmon, C_1, one_mul, aeval_add, aeval_X, aeval_C,
      add_eq_zero_iff_eq_neg] at haeval
    rw [map_neg, haeval.symm]
  map_mul' := map_mul (algebraMap K L)
  map_add' := map_add (algebraMap K L)
  map_smul' r x := by simp [Algebra.smul_def]

/-- Underlying `K`-algebra homomorphism of `IsAlgClosed.algEquivOfIsIntegral K L`. -/
theorem algEquivOfIsIntegral_def (K L : Type*) [Field K] [IsAlgClosed K]
    [Ring L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] :
    (algEquivOfIsIntegral K L : K →ₐ[K] L) = Algebra.ofId K L :=
  rfl

/-- Applying `IsAlgClosed.algEquivOfIsIntegral K L` to `x : K` equals `algebraMap K L x`. -/
@[simp, grind =]
theorem algEquivOfIsIntegral_apply (K L : Type*) [Field K] [IsAlgClosed K]
    [Ring L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] (x : K) :
    algEquivOfIsIntegral K L x = algebraMap K L x :=
  rfl

/-- Applying the inverse of `IsAlgClosed.algEquivOfIsIntegral K L` to `y : L` returns the negated
constant coefficient `-(minpoly K y).coeff 0`. -/
@[simp, grind =]
theorem algEquivOfIsIntegral_symm_apply (K L : Type*) [Field K] [IsAlgClosed K]
    [Ring L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] (y : L) :
    (algEquivOfIsIntegral K L).symm y = -(minpoly K y).coeff 0 :=
  rfl

/-- Evaluating the inverse of `IsAlgClosed.algEquivOfIsIntegral` on `algebraMap K L x` recovers `x`.
-/
theorem algEquivOfIsIntegral_symm_algebraMap {K L : Type*} [Field K] [IsAlgClosed K]
    [Ring L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] (x : K) :
    (algEquivOfIsIntegral K L).symm (algebraMap K L x) = x :=
  (algEquivOfIsIntegral K L).symm_apply_apply x

/-- Every element `y : L` of an integral domain over an algebraically closed field `K` equals the
image under `algebraMap K L` of `-(minpoly K y).coeff 0`. -/
theorem algebraMap_algEquivOfIsIntegral_symm {K L : Type*} [Field K] [IsAlgClosed K]
    [Ring L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] (y : L) :
    algebraMap K L ((algEquivOfIsIntegral K L).symm y) = y :=
  (algEquivOfIsIntegral K L).apply_symm_apply y

/-- Every commutative integral domain `L` integral (equivalently algebraic) over an algebraically
closed field `K` (in any universe) is a field. -/
theorem isField_of_isIntegral (K : Type*) {L : Type*} [Field K] [IsAlgClosed K]
    [CommRing L] [IsDomain L] [Algebra K L] [Algebra.IsIntegral K L] : IsField L :=
  (algEquivOfIsIntegral K L).symm.toMulEquiv.isField (Field.toIsField K)

/-- Every domain `K`-algebra `A` integral over an algebraically closed field `K` has vector-space
dimension `Module.finrank K A = 1`. -/
theorem finrank_eq_one_of_isIntegral (K A : Type*) [Field K] [IsAlgClosed K]
    [Ring A] [IsDomain A] [Algebra K A] [Algebra.IsIntegral K A] :
    Module.finrank K A = 1 :=
  (algEquivOfIsIntegral K A).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)

/-- For any domain `K`-algebra `A` integral over an algebraically closed field `K` and any
`K`-semiring `B`, there is a unique `K`-algebra homomorphism `A →ₐ[K] B`. -/
noncomputable instance instUniqueAlgHomOfIsIntegral {K A B : Type*} [Field K] [IsAlgClosed K]
    [Ring A] [IsDomain A] [Algebra K A] [Algebra.IsIntegral K A] [Semiring B] [Algebra K B] :
    Unique (A →ₐ[K] B) where
  default := (Algebra.ofId K B).comp (algEquivOfIsIntegral K A).symm.toAlgHom
  uniq f := AlgHom.ext fun x ↦ by
    conv_lhs => rw [← (algEquivOfIsIntegral K A).apply_symm_apply x]
    exact f.commutes ((algEquivOfIsIntegral K A).symm x)

/-- Every algebraic division `K`-algebra `D` over an algebraically closed field `K` is commutative:
there exist no noncommutative algebraic division algebras over `K`. -/
theorem mul_comm_of_isAlgebraic (K : Type*) {D : Type*} [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] [Algebra.IsAlgebraic K D] (x y : D) :
    x * y = y * x := by
  let e := algEquivOfIsIntegral K D
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, mul_comm, map_mul]

end IntegralDomainUpgrade

end IsAlgClosed

namespace Field

/-- If a field `K` is simultaneously `m`-closed and `n`-closed for coprime natural numbers `m` and
`n`, then `K` is algebraically closed. -/
theorem isAlgClosed_of_isPClosed_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) {K : Type*}
    [Field K] (hm : Field.IsPClosed m K) (hn : Field.IsPClosed n K) : IsAlgClosed K :=
  IsAlgClosed.of_exists_root K fun f _ hf ↦ by
    obtain ⟨a, ha⟩ := hm.exists_natDegree_eq_pow_of_irreducible hf
    obtain ⟨b, hb⟩ := hn.exists_natDegree_eq_pow_of_irreducible hf
    have hcop : f.natDegree.Coprime f.natDegree := by
      conv_lhs => rw [ha]
      conv_rhs => rw [hb]
      exact hmn.pow a b
    exact exists_root_of_natDegree_eq_one (by simpa [Nat.Coprime] using hcop)

/-- A field `K` is algebraically closed if and only if `K` is `p`-closed for every prime `p`. -/
theorem isAlgClosed_iff_forall_prime_isPClosed (K : Type*) [Field K] :
    IsAlgClosed K ↔ ∀ p : ℕ, p.Prime → Field.IsPClosed p K :=
  ⟨fun _ p _ ↦ Field.IsPClosed.of_isAlgClosed p K,
    fun h ↦ isAlgClosed_of_isPClosed_of_coprime (by decide : Nat.Coprime 2 3)
      (h 2 Nat.prime_two) (h 3 Nat.prime_three)⟩

end Field

/-! ### 3. Multiplicative divisibility, cyclotomic root counts, and characteristic-$p$ collapse -/

section RootsOfUnityCharP

variable {R : Type*} [CommRing R] [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Over a reduced commutative ring of prime characteristic `p`, multiplying the exponent by any
power `p ^ k` does not change the subgroup of roots of unity. -/
theorem rootsOfUnity_mul_charP_pow (k m : ℕ) :
    rootsOfUnity (p ^ k * m) R = rootsOfUnity m R := by
  ext ζ
  simp only [mem_rootsOfUnity]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [mul_comm, pow_mul, h, one_pow]⟩
  have h1 : (((ζ ^ m : Rˣ) : R) - 1) ^ p ^ k = 0 := by
    rw [sub_pow_char_pow, one_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, h,
      Units.val_one, sub_self]
  exact Units.ext (sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p ^ k, h1⟩))

/-- Over a reduced commutative ring of prime characteristic `p`, the subgroup of `n`-th roots of
unity coincides with the subgroup of `(ordCompl[p] n)`-th roots of unity. -/
theorem rootsOfUnity_eq_ordCompl (n : ℕ) :
    rootsOfUnity n R = rootsOfUnity (ordCompl[p] n) R := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  exact rootsOfUnity_mul_charP_pow p (n.factorization p) (ordCompl[p] n)

end RootsOfUnityCharP

namespace IsAlgClosed

section MultiplicativeAndRootsOfUnity

variable {K : Type*} [Field K]

variable (K) in
/-- No finite field is algebraically closed. -/
theorem not_finite [Finite K] : ¬ IsAlgClosed K :=
  fun _ ↦ _root_.not_finite K

/-- Over an algebraically closed field `K`, the `n`-th power map `(· ^ n) : K → K` is surjective for
every `n ≠ 0`. -/
theorem pow_surjective [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : K ↦ x ^ n) :=
  fun x ↦ IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hn)

/-- Over an algebraically closed field `K`, the `n`-th power group endomorphism
`powMonoidHom n : Kˣ →* Kˣ` on units is surjective for every `n ≠ 0`. -/
theorem units_powMonoidHom_surjective [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (powMonoidHom n : Kˣ →* Kˣ) := by
  intro u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (Nat.pos_of_ne_zero hn)
  refine ⟨Units.mk0 z ?_, Units.ext hz⟩
  rintro rfl
  exact u.ne_zero (by simpa [zero_pow hn] using hz.symm)

/-- On the unit group of an algebraically closed field, the integer power homomorphism
`zpowGroupHom n` is surjective for every nonzero `n : ℤ`. -/
theorem units_zpow_surjective [IsAlgClosed K] {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (zpowGroupHom n : Kˣ →* Kˣ) :=
  IsRootableBy.surjective_pow Kˣ ℤ hn

variable (K) in
/-- In any field `K` in which `(n : K) ≠ 0`, the polynomial `X ^ n - 1 : K[X]` is separable. -/
theorem separable_X_pow_sub_one (n : ℕ) [hn : NeZero (n : K)] :
    (X ^ n - 1 : K[X]).Separable := by
  simpa using separable_X_pow_sub_C (1 : K) hn.out one_ne_zero

variable (K) in
/-- Over an algebraically closed field `K`, `X ^ n - 1 : K[X]` splits into linear factors for every
`n : ℕ`. -/
theorem splits_X_pow_sub_one [IsAlgClosed K] (n : ℕ) :
    (X ^ n - 1 : K[X]).Splits :=
  IsAlgClosed.splits _

variable (K) in
/-- Over an algebraically closed field `K`, if `(n : K) ≠ 0`, the subgroup `rootsOfUnity n K` is
cyclic. -/
theorem isCyclic_rootsOfUnity [IsAlgClosed K] (n : ℕ) [NeZero (n : K)] :
    IsCyclic (rootsOfUnity n K) :=
  HasEnoughRootsOfUnity.rootsOfUnity_isCyclic K n

variable (K) in
/-- Over an algebraically closed field `K`, if `0 < n` and `(n : K) ≠ 0`, the subgroup
`rootsOfUnity n K` has cardinality `n`. -/
theorem natCard_rootsOfUnity [IsAlgClosed K] {n : ℕ} (hn : 0 < n) [NeZero (n : K)] :
    Nat.card (rootsOfUnity n K) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity K n

variable (K) in
/-- Over an algebraically closed field `K`, if `(n : K) ≠ 0`, `K` contains a primitive `n`-th root
of unity. -/
theorem exists_isPrimitiveRoot [IsAlgClosed K] (n : ℕ) [NeZero (n : K)] :
    ∃ ζ : K, IsPrimitiveRoot ζ n :=
  HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n

/-- For `n ≠ 0`, an algebraically closed field `K` contains a primitive `n`-th root of unity if
and only if `(n : K) ≠ 0`. -/
theorem exists_isPrimitiveRoot_iff_ne_zero [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    (∃ ζ : K, IsPrimitiveRoot ζ n) ↔ (n : K) ≠ 0 := by
  have : NeZero n := ⟨hn⟩
  refine ⟨fun ⟨_, hζ⟩ ↦ ?_, fun h ↦ have : NeZero (n : K) := ⟨h⟩; exists_isPrimitiveRoot K n⟩
  have : NeZero (n : K) := hζ.neZero'
  exact NeZero.ne (n : K)

variable (K) in
/-- Over an algebraically closed field `K`, if `(n : K) ≠ 0`, the finset `primitiveRoots n K` has
cardinality `Nat.totient n`. -/
theorem card_primitiveRoots [IsAlgClosed K] (n : ℕ) [NeZero (n : K)] :
    (primitiveRoots n K).card = Nat.totient n := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot K n
  exact hζ.card_primitiveRoots

variable (K) in
/-- Over an algebraically closed field `K`, if `0 < n` and `(n : K) ≠ 0`, the subtype of primitive
`n`-th roots of unity in `K` has cardinality `Nat.totient n`. -/
theorem natCard_isPrimitiveRoot [IsAlgClosed K] {n : ℕ} (hn : 0 < n) [NeZero (n : K)] :
    Nat.card {ζ : K // IsPrimitiveRoot ζ n} = Nat.totient n := by
  classical
  have heq : {ζ : K // IsPrimitiveRoot ζ n} ≃ (primitiveRoots n K : Set K) :=
    Equiv.subtypeEquivRight fun x ↦ (mem_primitiveRoots hn).symm
  rw [Nat.card_congr heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_primitiveRoots K n]

/-- In any field `K` of prime characteristic `p`, `z ^ p ^ k = 1` holds if and only if `z = 1`. -/
@[simp, grind =]
theorem pow_prime_pow_eq_one_iff (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {z : K} :
    z ^ p ^ k = 1 ↔ z = 1 := by
  simpa using ExpChar.pow_prime_pow_mul_eq_one_iff (R := K) p k 1 z

variable (K) in
/-- In any field `K` of prime characteristic `p`, the subgroup `rootsOfUnity (p ^ k) K` of
`p ^ k`-th roots of unity is trivial (`⊥`). -/
@[simp, grind =]
theorem rootsOfUnity_prime_pow_eq_bot (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    rootsOfUnity (p ^ k) K = ⊥ := by
  ext ζ
  rw [mem_rootsOfUnity', Subgroup.mem_bot, Units.ext_iff, Units.val_one,
    pow_prime_pow_eq_one_iff p k]

variable (K) in
/-- In any field `K` of prime characteristic `p`, the subgroup `rootsOfUnity (p ^ k) K` has
cardinality `1`. -/
theorem natCard_rootsOfUnity_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    Nat.card (rootsOfUnity (p ^ k) K) = 1 := by
  rw [rootsOfUnity_prime_pow_eq_bot K p k, Subgroup.card_bot]

/-- In an algebraically closed field of prime characteristic `p`, for every `n ≠ 0` the group of
`n`-th roots of unity has cardinality `ordCompl[p] n` (the prime-to-`p` part of `n`). -/
theorem natCard_rootsOfUnity_charP [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : n ≠ 0) :
    Nat.card (rootsOfUnity n K) = ordCompl[p] n := by
  rw [rootsOfUnity_eq_ordCompl (R := K) p n]
  have hndvd : ¬ p ∣ ordCompl[p] n := Nat.not_dvd_ordCompl Fact.out hn
  have hne : ((ordCompl[p] n : ℕ) : K) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff K p]
  have : NeZero ((ordCompl[p] n : ℕ) : K) := ⟨hne⟩
  have hpos : 0 < ordCompl[p] n := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
  exact natCard_rootsOfUnity K hpos

/-- For `n ≠ 0`, an algebraically closed field `K` has `n` distinct `n`-th roots of unity if and
only if `(n : K) ≠ 0`. -/
theorem natCard_rootsOfUnity_eq_iff_ne_zero [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (rootsOfUnity n K) = n ↔ (n : K) ≠ 0 := by
  refine ⟨fun hcard hzero ↦ ?_, fun hne ↦ ?_⟩
  · obtain _ | ⟨p, hp, _⟩ := CharP.exists' K
    · exact hn (Nat.cast_eq_zero.mp hzero)
    rw [natCard_rootsOfUnity_charP p hn] at hcard
    have hdvd : p ∣ n := (CharP.cast_eq_zero_iff K p n).mp hzero
    exact Nat.not_dvd_ordCompl hp.out hn (hcard.symm ▸ hdvd)
  · have : NeZero (n : K) := ⟨hne⟩
    exact natCard_rootsOfUnity K (Nat.pos_of_ne_zero hn)

end MultiplicativeAndRootsOfUnity

/-! ### 4. Non-vacuity and separating `[Nontrivial]` witnesses -/

section Witnesses

private lemma not_isAlgClosed_of_linearOrderedField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ IsAlgClosed K := fun _ ↦ by
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (-1 : K)
  exact not_lt_of_ge (mul_self_nonneg r) (hr ▸ neg_lt_zero.mpr zero_lt_one)

/-- Positive witness on `ℂ`: `ℂ` is algebraically closed, perfect, and separably closed. -/
theorem complex_isAlgClosed_and_perfectField_and_isSepClosed :
    IsAlgClosed ℂ ∧ PerfectField ℂ ∧ IsSepClosed ℂ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Separating witness in positive characteristic: for every prime `p`, the finite prime field
`ZMod p` is perfect, yet neither separably closed nor algebraically closed. -/
theorem zmod_perfectField_and_not_isSepClosed_and_not_isAlgClosed (p : ℕ) [Fact p.Prime] :
    PerfectField (ZMod p) ∧ ¬ IsSepClosed (ZMod p) ∧ ¬ IsAlgClosed (ZMod p) :=
  ⟨inferInstance,
    fun _ ↦ not_finite (ZMod p) (IsSepClosed.isAlgClosed_of_perfectField (ZMod p)),
    not_finite (ZMod p)⟩

/-- Separating witness in characteristic zero: `ℚ` is perfect, yet neither separably closed nor
algebraically closed because `-1` is not a square in `ℚ`. -/
theorem rat_perfectField_and_not_isSepClosed_and_not_isAlgClosed :
    PerfectField ℚ ∧ ¬ IsSepClosed ℚ ∧ ¬ IsAlgClosed ℚ := by
  have hnot_alg : ¬ IsAlgClosed ℚ := not_isAlgClosed_of_linearOrderedField
  exact ⟨inferInstance, fun _ ↦ hnot_alg (IsSepClosed.isAlgClosed_of_perfectField ℚ), hnot_alg⟩

/-- Separating witness for separable closure without perfection: for every prime `p`, the separable
closure `SeparableClosure (RatFunc (ZMod p))` of `𝔽_p(t)` is separably closed, yet neither perfect
nor algebraically closed because the indeterminate `t` is not a `p`-th power in `𝔽_p(t)`. -/
theorem separableClosure_ratFunc_zmod_not_perfectField (p : ℕ) [Fact p.Prime] :
    IsSepClosed (SeparableClosure (RatFunc (ZMod p))) ∧
      ¬ PerfectField (SeparableClosure (RatFunc (ZMod p))) ∧
      ¬ IsAlgClosed (SeparableClosure (RatFunc (ZMod p))) := by
  have hnot_perf : ¬ PerfectField (SeparableClosure (RatFunc (ZMod p))) := fun _ ↦ by
    have : PerfectField (RatFunc (ZMod p)) :=
      perfectField_of_isSeparable_of_perfectField_top
        (RatFunc (ZMod p)) (SeparableClosure (RatFunc (ZMod p)))
    obtain ⟨b, hb⟩ := surjective_frobenius (RatFunc (ZMod p)) p RatFunc.X
    rw [frobenius_def] at hb
    exact TauCeti.ratFunc_pow_ne_X (Fact.out : p.Prime).one_lt b hb
  exact ⟨inferInstance, hnot_perf, fun _ ↦ hnot_perf inferInstance⟩

/-- Separating witness between single-prime `p`-closedness and algebraic closedness: `ℝ` is
`2`-closed, not `3`-closed, and not algebraically closed. -/
theorem real_isPClosed_two_and_not_isAlgClosed :
    Field.IsPClosed 2 ℝ ∧ ¬ Field.IsPClosed 3 ℝ ∧ ¬ IsAlgClosed ℝ := by
  have hnot3 : ¬ Field.IsPClosed 3 ℝ := Real.not_isPClosed_of_ne_two (by decide : 3 ≠ 2)
  exact ⟨Real.isPClosed_two, hnot3, fun hR ↦ hnot3 (@Field.IsPClosed.of_isAlgClosed 3 ℝ _ hR)⟩

end Witnesses

end IsAlgClosed

end
