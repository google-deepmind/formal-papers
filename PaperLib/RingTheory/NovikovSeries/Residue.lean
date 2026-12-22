module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Period-Zero Residue Quotients, Principal Units, and Local Novikov Subrings

This module develops the residue quotient, unit reflection, principal-unit group splitting, and
local-ring theory of the nonnegative Novikov subring `nonnegSubring R N` (`Λ₀(R, H, N)`) modulo its
two-sided positive-period ideal `posIdeal R N` (`Λ₊(R, H, N)`):

1. **Period-zero slice, kernel section, and residue quotient isomorphisms**:
   - `periodZeroSlice` (`π₀ : nonnegSubring R N →+* AddMonoidAlgebra R (AddMonoidHom.mker N)`) and
     its injective section `ofPeriodKernel` (`σ₀`), satisfying `π₀ ∘ σ₀ = id` and
     `ker π₀ = posIdeal R N`, inducing `quotientPosIdealRingEquiv` and `quotientPosIdealAlgEquiv`.
   - Under `∀ h : H, N h = 0 → h = 0` (and for `Function.Injective N` over `[AddGroup H]`), the
     constant-term projection `constantTermHom` (`ct₀ : nonnegSubring R N →+* R`) with section
     `constNonnegSubring` (`ι₀`), inducing `quotientPosIdealConstRingEquiv` and
     `quotientPosIdealConstAlgEquiv`.
2. **Jacobson containment, unit reflection, principal-unit splitting, and local Novikov subrings**:
   - Two-sided Jacobson containment `posIdeal R N ≤ Ring.jacobson (nonnegSubring R N)` and unit
     reflection `IsLocalHom periodZeroSlice`, `isUnit_periodZeroSlice_iff`, and
     `isUnit_nonnegSubring_iff_coeff_zero`.
   - Direct-product unit splittings `nonnegUnitsMulEquiv` and `nonnegUnitsConstMulEquiv`.
   - Exact two-way local-ring criteria `isLocalRing_nonnegSubring_iff`,
     `isLocalRing_nonnegSubring_iff_of_ker_eq_bot`, `isLocalRing_nonnegSubring_iff_of_injective`,
     maximal-ideal characterization `maximalIdeal_nonnegSubring_eq_comap`, residue-field
     isomorphism `residueFieldNonnegSubringEquiv`, field criterion
     `maximalIdeal_nonnegSubring_eq_posIdeal_iff_isField`, and concrete nontrivial separation
     witnesses on `ℚ[ℤ/2ℤ]` and `ℤ_(2)⟦e^ℤ⟧`.

## Main declarations

- `TauCeti.NovikovSeries.periodZeroSlice`, `TauCeti.NovikovSeries.ofPeriodKernel`,
  `TauCeti.NovikovSeries.quotientPosIdealRingEquiv`,
  `TauCeti.NovikovSeries.quotientPosIdealAlgEquiv`
- `TauCeti.NovikovSeries.constNonnegSubring`, `TauCeti.NovikovSeries.constantTermHom`,
  `TauCeti.NovikovSeries.quotientPosIdealConstRingEquiv`,
  `TauCeti.NovikovSeries.quotientPosIdealConstAlgEquiv`
- `TauCeti.NovikovSeries.posIdeal_le_jacobson`,
  `TauCeti.NovikovSeries.isLocalHom_periodZeroSlice`,
  `TauCeti.NovikovSeries.isUnit_periodZeroSlice_iff`,
  `TauCeti.NovikovSeries.isUnit_nonnegSubring_iff_coeff_zero`
- `TauCeti.NovikovSeries.nonnegUnitsMulEquiv`,
  `TauCeti.NovikovSeries.nonnegUnitsConstMulEquiv`
- `TauCeti.NovikovSeries.isLocalRing_nonnegSubring_iff`,
  `TauCeti.NovikovSeries.isLocalRing_nonnegSubring_iff_of_ker_eq_bot`,
  `TauCeti.NovikovSeries.maximalIdeal_nonnegSubring_eq_comap`,
  `TauCeti.NovikovSeries.residueFieldNonnegSubringEquiv`,
  `TauCeti.NovikovSeries.maximalIdeal_nonnegSubring_eq_posIdeal_iff_isField`
- `TauCeti.NovikovSeries.nontrivial_and_not_isLocalRing_rat_zmod_two`,
  `TauCeti.NovikovSeries.isLocalRing_and_posIdeal_lt_maximalIdeal_localization_two`

## References

* Mohammed Abouzaid, Yohsuke Imagi, *Nearby Special Lagrangians*, arXiv:2112.10385 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

/-! ### Period-zero slice, kernel monoid-algebra section, and residue quotients -/

section PeriodZeroSlice

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ}

/-- For any Novikov series `a`, only finitely many elements of the period kernel
`AddMonoidHom.mker N` lie in its support. -/
theorem finite_mker_coeff_ne_zero (a : NovikovSeries R H N) :
    (Function.support fun k : AddMonoidHom.mker N ↦ a.coeff k.val).Finite :=
  ((a.finite_lt 1).preimage Subtype.val_injective.injOn).subset fun k hk ↦
    ⟨hk, by rw [AddMonoidHom.mem_mker.1 k.property]; exact zero_lt_one⟩

/-- The period-zero slice homomorphism
`π₀ : nonnegSubring R N →+* AddMonoidAlgebra R (AddMonoidHom.mker N)` extracting the coefficients
at exponents in the period kernel `AddMonoidHom.mker N`. -/
def periodZeroSlice : nonnegSubring R N →+* AddMonoidAlgebra R (AddMonoidHom.mker N) where
  toFun a := .ofCoeff <| Finsupp.ofSupportFinite
    (fun k : AddMonoidHom.mker N ↦ (a : NovikovSeries R H N).coeff k.val)
    (finite_mker_coeff_ne_zero (a : NovikovSeries R H N))
  map_zero' := by ext k; simp [Finsupp.ofSupportFinite_coe, coeff_zero]
  map_add' a b := by ext k; simp [Finsupp.ofSupportFinite_coe, coeff_add]
  map_one' := by
    classical
    ext k
    simp only [Finsupp.ofSupportFinite_coe, Subring.coe_one, coeff_one,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, show (k : H) ≠ 0 from fun h0 ↦ hk (Subtype.ext h0)]
  map_mul' a b := by
    classical
    ext k
    set pa := Finsupp.ofSupportFinite
      (fun x : AddMonoidHom.mker N ↦ (a : NovikovSeries R H N).coeff x.val)
      (finite_mker_coeff_ne_zero (a : NovikovSeries R H N))
    set pb := Finsupp.ofSupportFinite
      (fun x : AddMonoidHom.mker N ↦ (b : NovikovSeries R H N).coeff x.val)
      (finite_mker_coeff_ne_zero (b : NovikovSeries R H N))
    let s : Finset (AddMonoidHom.mker N × AddMonoidHom.mker N) :=
      (pa.support ×ˢ pb.support).filter fun p ↦ p.1 + p.2 = k
    change ((a : NovikovSeries R H N) * (b : NovikovSeries R H N)).coeff k.val =
      (AddMonoidAlgebra.ofCoeff pa * AddMonoidAlgebra.ofCoeff pb).coeff k
    rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_ofCoeff]
    simp only [Finsupp.sum]
    rw [← Finset.sum_product', ← Finset.sum_filter, coeff_mul_eq_sum_of_injOn
      (F := s) (f := fun p : AddMonoidHom.mker N × AddMonoidHom.mker N ↦ (p.1.val, p.2.val))]
    · exact Finset.sum_congr rfl fun p _ ↦ by simp [pa, pb, Finsupp.ofSupportFinite_coe]
    · exact fun p hp ↦ congrArg Subtype.val (Finset.mem_filter.1 hp).2
    · intro u v huv hu hv
      have hu0 : 0 ≤ N u := not_lt.1 fun hlt ↦ hu (mem_nonnegSubring.1 a.property u hlt)
      have hv0 : 0 ≤ N v := not_lt.1 fun hlt ↦ hv (mem_nonnegSubring.1 b.property v hlt)
      have huvN : N u + N v = 0 := by rw [← map_add, huv, AddMonoidHom.mem_mker.1 k.property]
      have huK : u ∈ AddMonoidHom.mker N := AddMonoidHom.mem_mker.2 (by linarith)
      have hvK : v ∈ AddMonoidHom.mker N := AddMonoidHom.mem_mker.2 (by linarith)
      refine ⟨(⟨u, huK⟩, ⟨v, hvK⟩), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩,
        Subtype.ext huv⟩, rfl⟩
      · simp [pa, Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe, hu]
      · simp [pb, Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe, hv]
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)

/-- Unfolding characterization of `periodZeroSlice a`. -/
theorem periodZeroSlice_def (a : nonnegSubring R N) :
    periodZeroSlice a = AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
      (fun k : AddMonoidHom.mker N ↦ (a : NovikovSeries R H N).coeff k.val)
      (finite_mker_coeff_ne_zero (a : NovikovSeries R H N))) := by rfl

/-- The coefficient of `periodZeroSlice a` at `k ∈ AddMonoidHom.mker N` equals `a.coeff k.1`. -/
@[simp, grind =]
theorem coeff_periodZeroSlice (a : nonnegSubring R N) (k : AddMonoidHom.mker N) :
    (periodZeroSlice a).coeff k = (a : NovikovSeries R H N).coeff k.val := by
  rw [periodZeroSlice_def, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- The period-zero slice sends a monomial of period zero to the corresponding kernel monomial. -/
theorem periodZeroSlice_single_of_period_eq_zero {h : H} (hh : N h = 0) (r : R) :
    periodZeroSlice (⟨single h r, single_mem_nonnegSubring hh.ge r⟩ : nonnegSubring R N) =
      AddMonoidAlgebra.single ⟨h, AddMonoidHom.mem_mker.2 hh⟩ r := by
  classical
  ext k
  rw [coeff_periodZeroSlice, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hk : k = ⟨h, AddMonoidHom.mem_mker.2 hh⟩
  · subst hk; simp
  · simp [hk, show k.val ≠ h from fun h0 ↦ hk (Subtype.ext h0)]

/-- The period-zero slice annihilates any monomial of strictly positive period. -/
theorem periodZeroSlice_single_of_period_pos {h : H} (hh : 0 < N h) (r : R) :
    periodZeroSlice (⟨single h r, single_mem_nonnegSubring hh.le r⟩ : nonnegSubring R N) = 0 := by
  ext k
  simp [show k.val ≠ h from fun h0 ↦ hh.ne' (h0 ▸ AddMonoidHom.mem_mker.1 k.property)]

/-- The canonical injective section
`σ₀ : AddMonoidAlgebra R (AddMonoidHom.mker N) →+* nonnegSubring R N` embedding the period-kernel
monoid algebra into the nonnegative Novikov subring. -/
def ofPeriodKernel : AddMonoidAlgebra R (AddMonoidHom.mker N) →+* nonnegSubring R N :=
  ((ofAddMonoidAlgebra (R := R) (N := N)).comp
    (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mker N).subtype)).codRestrict
    (nonnegSubring R N) fun x ↦ mem_nonnegSubring.2 fun h hh ↦ by
      rw [RingHom.comp_apply, coeff_ofAddMonoidAlgebra, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.coeff_mapDomain]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ ↦
        hh.ne (hk ▸ AddMonoidHom.mem_mker.1 k.property)

/-- Unfolding characterization of `ofPeriodKernel x` coerced to `NovikovSeries R H N`. -/
theorem ofPeriodKernel_def (x : AddMonoidAlgebra R (AddMonoidHom.mker N)) :
    (ofPeriodKernel x : NovikovSeries R H N) =
      ofAddMonoidAlgebra (AddMonoidAlgebra.mapDomain (AddMonoidHom.mker N).subtype x) := by rfl

/-- Coefficient of `ofPeriodKernel x` at `k ∈ AddMonoidHom.mker N`. -/
@[simp, grind =]
theorem coeff_ofPeriodKernel_coe (x : AddMonoidAlgebra R (AddMonoidHom.mker N))
    (k : AddMonoidHom.mker N) :
    (ofPeriodKernel x : NovikovSeries R H N).coeff k.val = x.coeff k := by
  rw [ofPeriodKernel_def, coeff_ofAddMonoidAlgebra, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective x.coeff k

/-- Coefficients of `ofPeriodKernel x` vanish at exponents `h` with `N h ≠ 0`. -/
@[simp]
theorem coeff_ofPeriodKernel_of_period_ne_zero (x : AddMonoidAlgebra R (AddMonoidHom.mker N))
    {h : H} (hh : N h ≠ 0) :
    (ofPeriodKernel x : NovikovSeries R H N).coeff h = 0 := by
  rw [ofPeriodKernel_def, coeff_ofAddMonoidAlgebra, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k,
    hk⟩ ↦ hh (hk ▸ AddMonoidHom.mem_mker.1 k.property)

/-- `ofPeriodKernel` maps `AddMonoidAlgebra.single k r` to the monomial `single k.1 r` in
`nonnegSubring R N`. -/
@[simp]
theorem ofPeriodKernel_single (k : AddMonoidHom.mker N) (r : R) :
    ofPeriodKernel (AddMonoidAlgebra.single k r) =
      ⟨single k.val r, single_mem_nonnegSubring (AddMonoidHom.mem_mker.1 k.property).ge r⟩ := by
  ext h; simp [ofPeriodKernel_def]

/-- The kernel monoid-algebra section `ofPeriodKernel` is injective. -/
theorem ofPeriodKernel_injective :
    Function.Injective (ofPeriodKernel (R := R) (N := N)) := fun x y hxy ↦ by
  ext k
  simpa using congrArg (fun a : nonnegSubring R N ↦ (a : NovikovSeries R H N).coeff k.val) hxy

/-- `periodZeroSlice` is a left inverse to `ofPeriodKernel` pointwise. -/
@[simp]
theorem periodZeroSlice_ofPeriodKernel (x : AddMonoidAlgebra R (AddMonoidHom.mker N)) :
    periodZeroSlice (ofPeriodKernel (N := N) x) = x := by ext k; simp

/-- The period-zero slice is a left inverse to the kernel section `ofPeriodKernel`. -/
theorem periodZeroSlice_comp_ofPeriodKernel :
    (periodZeroSlice (R := R) (N := N)).comp ofPeriodKernel =
      RingHom.id (AddMonoidAlgebra R (AddMonoidHom.mker N)) :=
  RingHom.ext periodZeroSlice_ofPeriodKernel

/-- The period-zero slice `periodZeroSlice` is surjective. -/
theorem periodZeroSlice_surjective :
    Function.Surjective (periodZeroSlice (R := R) (N := N)) :=
  Function.RightInverse.surjective periodZeroSlice_ofPeriodKernel

/-- An element `a : nonnegSubring R N` lies in `ker periodZeroSlice` if and only if it belongs to
`posIdeal R N`. -/
@[simp, grind =]
theorem periodZeroSlice_eq_zero_iff {a : nonnegSubring R N} :
    periodZeroSlice a = 0 ↔ a ∈ posIdeal R N := by
  rw [mem_posIdeal]
  refine ⟨fun ha h hh ↦ ?_, fun ha ↦ ?_⟩
  · rcases hh.lt_or_eq with hlt | heq
    · exact mem_nonnegSubring.1 a.property h hlt
    · simpa using congrArg (fun x ↦ x.coeff ⟨h, AddMonoidHom.mem_mker.2 heq⟩) ha
  · ext k
    simpa using ha k.val (AddMonoidHom.mem_mker.1 k.property).le

/-- The kernel of `periodZeroSlice` is the positive-period ideal `posIdeal R N`. -/
theorem ker_periodZeroSlice :
    RingHom.ker (periodZeroSlice (R := R) (N := N)) = posIdeal R N :=
  Ideal.ext fun _ ↦ periodZeroSlice_eq_zero_iff

/-- Subtracting the lifted period-zero slice from `a` lands in the positive-period ideal. -/
theorem sub_ofPeriodKernel_periodZeroSlice_mem_posIdeal (a : nonnegSubring R N) :
    a - ofPeriodKernel (periodZeroSlice a) ∈ posIdeal R N := by
  rw [← periodZeroSlice_eq_zero_iff, map_sub, periodZeroSlice_ofPeriodKernel, sub_self]

/-- Every period ideal `periodIdeal R N C` with `0 < C` is contained in `posIdeal R N`. -/
theorem periodIdeal_le_posIdeal {C : ℝ} (hC : 0 < C) :
    periodIdeal R N C ≤ posIdeal R N :=
  fun _ ha ↦ mem_posIdeal.2 (exists_pos_mem_periodFiltration_iff.1 ⟨C, hC, mem_periodIdeal.1 ha⟩)

/-- The canonical ring isomorphism `(nonnegSubring R N ⧸ posIdeal R N) ≃+* R[ker N]` induced by
the period-zero slice `periodZeroSlice`, with inverse given by the coset of `ofPeriodKernel`. -/
def quotientPosIdealRingEquiv :
    (nonnegSubring R N ⧸ posIdeal R N) ≃+* AddMonoidAlgebra R (AddMonoidHom.mker N) :=
  (Ideal.quotEquivOfEq (ker_periodZeroSlice (R := R) (N := N)).symm).trans
    (RingHom.quotientKerEquivOfRightInverse periodZeroSlice_ofPeriodKernel)

/-- Unfolding characterization of `quotientPosIdealRingEquiv`. -/
theorem quotientPosIdealRingEquiv_def :
    quotientPosIdealRingEquiv (R := R) (N := N) =
      (Ideal.quotEquivOfEq (ker_periodZeroSlice (R := R) (N := N)).symm).trans
        (RingHom.quotientKerEquivOfRightInverse periodZeroSlice_ofPeriodKernel) := by rfl

/-- Action of `quotientPosIdealRingEquiv` on quotient cosets modulo `posIdeal R N`. -/
@[simp]
theorem quotientPosIdealRingEquiv_mk (a : nonnegSubring R N) :
    quotientPosIdealRingEquiv (Ideal.Quotient.mk (posIdeal R N) a) = periodZeroSlice a := by rfl

/-- Action of `quotientPosIdealRingEquiv.symm` on `AddMonoidAlgebra R (AddMonoidHom.mker N)`. -/
@[simp]
theorem quotientPosIdealRingEquiv_symm_apply
    (x : AddMonoidAlgebra R (AddMonoidHom.mker N)) :
    (quotientPosIdealRingEquiv (R := R) (N := N)).symm x =
      Ideal.Quotient.mk (posIdeal R N) (ofPeriodKernel x) := by rfl

/-- The constant-term additive homomorphism `ct₀ : nonnegSubring R N →+ R` sending `a ↦ a₀`. -/
def constantTermAddHom : nonnegSubring R N →+ R where
  toFun a := (a : NovikovSeries R H N).coeff 0
  map_zero' := coeff_zero 0
  map_add' a b := coeff_add (a : NovikovSeries R H N) (b : NovikovSeries R H N) 0

/-- Evaluating `constantTermAddHom` at `a` returns `(a : NovikovSeries R H N).coeff 0`. -/
@[simp, grind =]
theorem constantTermAddHom_apply (a : nonnegSubring R N) :
    constantTermAddHom a = (a : NovikovSeries R H N).coeff 0 := by rfl

/-- The canonical constant-monomial ring embedding `ι₀ : R →+* nonnegSubring R N` sending
`r ↦ single 0 r`. -/
def constNonnegSubring : R →+* nonnegSubring R N where
  toFun r := ⟨single 0 r, single_mem_nonnegSubring (map_zero N).ge r⟩
  map_one' := Subtype.ext single_zero_one
  map_mul' r s := Subtype.ext <| by rw [Subring.coe_mul, single_mul_single, add_zero]
  map_zero' := Subtype.ext <| single_zero 0
  map_add' r s := Subtype.ext <| single_add 0 r s

/-- Underlying `NovikovSeries` of `constNonnegSubring r`. -/
@[simp, grind =]
theorem coe_constNonnegSubring (r : R) :
    ((constNonnegSubring r : nonnegSubring R N) : NovikovSeries R H N) = single 0 r := by rfl

/-- `constantTermAddHom` is a left inverse to `constNonnegSubring`. -/
theorem constantTermAddHom_constNonnegSubring (r : R) :
    constantTermAddHom (constNonnegSubring (N := N) r) = r := by simp

/-- The constant-monomial embedding `constNonnegSubring` is injective. -/
theorem constNonnegSubring_injective :
    Function.Injective (constNonnegSubring (R := R) (N := N)) :=
  Function.LeftInverse.injective constantTermAddHom_constNonnegSubring

/-- `periodZeroSlice` sends `constNonnegSubring r` to `AddMonoidAlgebra.single 0 r`. -/
@[simp]
theorem periodZeroSlice_constNonnegSubring (r : R) :
    periodZeroSlice (constNonnegSubring (N := N) r) = AddMonoidAlgebra.single 0 r :=
  periodZeroSlice_single_of_period_eq_zero (map_zero N) r

/-- `ofPeriodKernel` maps `AddMonoidAlgebra.single 0 r` to `constNonnegSubring r`. -/
theorem ofPeriodKernel_single_zero (r : R) :
    ofPeriodKernel (AddMonoidAlgebra.single (0 : AddMonoidHom.mker N) r) =
      constNonnegSubring r :=
  ofPeriodKernel_single 0 r

end PeriodZeroSlice

section QuotientAlgEquiv

variable {S R H : Type*} [CommSemiring S] [Ring R] [Algebra S R] [AddMonoid H] {N : H →+ ℝ}

/-- Over an `S`-algebra `R`, the canonical `S`-algebra isomorphism
`(nonnegSubring R N ⧸ posIdeal R N) ≃ₐ[S] R[ker N]`. -/
def quotientPosIdealAlgEquiv :
    (nonnegSubring R N ⧸ posIdeal R N) ≃ₐ[S] AddMonoidAlgebra R (AddMonoidHom.mker N) :=
  AlgEquiv.ofCommutes (quotientPosIdealRingEquiv (R := R) (N := N))
    fun s ↦ periodZeroSlice_constNonnegSubring (algebraMap S R s)

/-- Action of `quotientPosIdealAlgEquiv` on quotient cosets modulo `posIdeal R N`. -/
@[simp]
theorem quotientPosIdealAlgEquiv_mk (a : nonnegSubring R N) :
    quotientPosIdealAlgEquiv (S := S) (R := R) (N := N) (Ideal.Quotient.mk (posIdeal R N) a) =
      periodZeroSlice a := by rfl

/-- Action of `quotientPosIdealAlgEquiv.symm` on `AddMonoidAlgebra R (AddMonoidHom.mker N)`. -/
@[simp]
theorem quotientPosIdealAlgEquiv_symm_apply
    (x : AddMonoidAlgebra R (AddMonoidHom.mker N)) :
    (quotientPosIdealAlgEquiv (S := S) (R := R) (N := N)).symm x =
      Ideal.Quotient.mk (posIdeal R N) (ofPeriodKernel x) := by rfl

end QuotientAlgEquiv

/-! ### Trivial-kernel specialization and constant-term projection -/

section TrivialKernel

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ}

private lemma subsingleton_mker_of_ker_eq_bot (hN : ∀ h : H, N h = 0 → h = 0) :
    Subsingleton (AddMonoidHom.mker N) :=
  ⟨fun x y ↦ Subtype.ext <| (hN x.val (AddMonoidHom.mem_mker.1 x.property)).trans
    (hN y.val (AddMonoidHom.mem_mker.1 y.property)).symm⟩

/-- When `ker N = {0}`, the constant-term projection `ct₀ : nonnegSubring R N →+* R` sending
`a ↦ a₀` is a unital ring homomorphism. -/
def constantTermHom (hN : ∀ h : H, N h = 0 → h = 0) : nonnegSubring R N →+* R :=
  let hsub := subsingleton_mker_of_ker_eq_bot hN
  (@AddMonoidAlgebra.uniqueRingEquiv R (AddMonoidHom.mker N) _ _ hsub).toRingHom.comp
    (periodZeroSlice (R := R) (N := N))

/-- Evaluating `constantTermHom hN` at `a` returns `(a : NovikovSeries R H N).coeff 0`. -/
@[simp, grind =]
theorem constantTermHom_apply (hN : ∀ h : H, N h = 0 → h = 0) (a : nonnegSubring R N) :
    constantTermHom hN a = (a : NovikovSeries R H N).coeff 0 := by
  have hsub := subsingleton_mker_of_ker_eq_bot hN
  change (@AddMonoidAlgebra.uniqueRingEquiv R (AddMonoidHom.mker N) _ _ hsub)
    (periodZeroSlice a) = (a : NovikovSeries R H N).coeff 0
  rw [AddMonoidAlgebra.uniqueRingEquiv_apply, coeff_periodZeroSlice, AddSubmonoid.coe_zero]

/-- `constantTermHom hN` sends `constNonnegSubring r` to `r`. -/
theorem constantTermHom_constNonnegSubring (hN : ∀ h : H, N h = 0 → h = 0) (r : R) :
    constantTermHom hN (constNonnegSubring r) = r := by simp

/-- `constantTermHom` is a left inverse to `constNonnegSubring`. -/
theorem constantTermHom_comp_constNonnegSubring (hN : ∀ h : H, N h = 0 → h = 0) :
    (constantTermHom (R := R) hN).comp constNonnegSubring = RingHom.id R :=
  RingHom.ext (constantTermHom_constNonnegSubring hN)

/-- When `ker N = {0}`, `constantTermHom hN` is surjective. -/
theorem constantTermHom_surjective (hN : ∀ h : H, N h = 0 → h = 0) :
    Function.Surjective (constantTermHom (R := R) hN) :=
  Function.RightInverse.surjective (constantTermHom_constNonnegSubring hN)

/-- When `ker N = {0}`, lifting `periodZeroSlice a` back via `ofPeriodKernel` coincides with
`constNonnegSubring (constantTermHom hN a)`. -/
theorem ofPeriodKernel_periodZeroSlice_eq_constNonnegSubring
    (hN : ∀ h : H, N h = 0 → h = 0) (a : nonnegSubring R N) :
    ofPeriodKernel (periodZeroSlice a) = constNonnegSubring (constantTermHom hN a) := by
  have hsub := subsingleton_mker_of_ker_eq_bot hN
  have hslice : periodZeroSlice a = AddMonoidAlgebra.single 0 (constantTermHom hN a) := by
    ext k
    rw [Subsingleton.elim k 0, coeff_periodZeroSlice, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, constantTermHom_apply, AddSubmonoid.coe_zero]
  rw [hslice, ofPeriodKernel_single_zero]

/-- When `ker N = {0}`, `constantTermHom hN a = 0` if and only if `a ∈ posIdeal R N`. -/
@[grind =]
theorem constantTermHom_eq_zero_iff (hN : ∀ h : H, N h = 0 → h = 0) {a : nonnegSubring R N} :
    constantTermHom hN a = 0 ↔ a ∈ posIdeal R N := by
  have hsub := subsingleton_mker_of_ker_eq_bot hN
  rw [← periodZeroSlice_eq_zero_iff]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · ext k
    rw [Subsingleton.elim k 0, coeff_periodZeroSlice, AddSubmonoid.coe_zero,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    exact (constantTermHom_apply hN a).symm.trans ha
  · rw [constantTermHom_apply]
    simpa using congrArg (fun x ↦ x.coeff (0 : AddMonoidHom.mker N)) ha

/-- When `ker N = {0}`, the kernel of `constantTermHom hN` is `posIdeal R N`. -/
theorem ker_constantTermHom (hN : ∀ h : H, N h = 0 → h = 0) :
    RingHom.ker (constantTermHom (R := R) hN) = posIdeal R N :=
  Ideal.ext fun _ ↦ constantTermHom_eq_zero_iff hN

/-- Subtracting `constNonnegSubring (constantTermHom hN a)` from `a` lands in `posIdeal R N`. -/
theorem sub_constNonnegSubring_constantTermHom_mem_posIdeal
    (hN : ∀ h : H, N h = 0 → h = 0) (a : nonnegSubring R N) :
    a - constNonnegSubring (constantTermHom hN a) ∈ posIdeal R N := by
  rw [← constantTermHom_eq_zero_iff hN, map_sub, constantTermHom_constNonnegSubring, sub_self]

/-- When `ker N = {0}`, the quotient `nonnegSubring R N ⧸ posIdeal R N` is canonically ring
isomorphic to `R` via the constant-term projection. -/
def quotientPosIdealConstRingEquiv (hN : ∀ h : H, N h = 0 → h = 0) :
    (nonnegSubring R N ⧸ posIdeal R N) ≃+* R :=
  (Ideal.quotEquivOfEq (ker_constantTermHom (R := R) hN).symm).trans
    (RingHom.quotientKerEquivOfRightInverse (constantTermHom_constNonnegSubring hN))

/-- Unfolding characterization of `quotientPosIdealConstRingEquiv`. -/
theorem quotientPosIdealConstRingEquiv_def (hN : ∀ h : H, N h = 0 → h = 0) :
    quotientPosIdealConstRingEquiv (R := R) hN =
      (Ideal.quotEquivOfEq (ker_constantTermHom (R := R) hN).symm).trans
        (RingHom.quotientKerEquivOfRightInverse (constantTermHom_constNonnegSubring hN)) := by rfl

/-- Action of `quotientPosIdealConstRingEquiv` on quotient cosets modulo `posIdeal R N`. -/
@[simp]
theorem quotientPosIdealConstRingEquiv_mk (hN : ∀ h : H, N h = 0 → h = 0)
    (a : nonnegSubring R N) :
    quotientPosIdealConstRingEquiv hN (Ideal.Quotient.mk (posIdeal R N) a) =
      (a : NovikovSeries R H N).coeff 0 :=
  constantTermHom_apply hN a

/-- Action of `quotientPosIdealConstRingEquiv.symm` on `r : R`. -/
@[simp]
theorem quotientPosIdealConstRingEquiv_symm_apply (hN : ∀ h : H, N h = 0 → h = 0) (r : R) :
    (quotientPosIdealConstRingEquiv hN).symm r =
      Ideal.Quotient.mk (posIdeal R N) (constNonnegSubring r) := by rfl

end TrivialKernel

section TrivialKernelGroup

variable {R H : Type*} [Ring R] [AddGroup H] {N : H →+ ℝ}

/-- When `N` is injective on an additive group `H`, `nonnegSubring R N ⧸ posIdeal R N ≃+* R` via
the constant-term projection. -/
def quotientPosIdealConstRingEquivOfInjective (hN : Function.Injective N) :
    (nonnegSubring R N ⧸ posIdeal R N) ≃+* R :=
  quotientPosIdealConstRingEquiv fun _ hh ↦ (map_eq_zero_iff N hN).1 hh

/-- Unfolding characterization of `quotientPosIdealConstRingEquivOfInjective`. -/
theorem quotientPosIdealConstRingEquivOfInjective_def (hN : Function.Injective N) :
    quotientPosIdealConstRingEquivOfInjective (R := R) hN =
      quotientPosIdealConstRingEquiv fun _ hh ↦ (map_eq_zero_iff N hN).1 hh := by rfl

/-- Action of `quotientPosIdealConstRingEquivOfInjective` on quotient cosets modulo
`posIdeal R N`. -/
@[simp]
theorem quotientPosIdealConstRingEquivOfInjective_mk (hN : Function.Injective N)
    (a : nonnegSubring R N) :
    quotientPosIdealConstRingEquivOfInjective hN (Ideal.Quotient.mk (posIdeal R N) a) =
      (a : NovikovSeries R H N).coeff 0 :=
  quotientPosIdealConstRingEquiv_mk (fun _ hh ↦ (map_eq_zero_iff N hN).1 hh) a

/-- Action of `quotientPosIdealConstRingEquivOfInjective.symm` on `r : R`. -/
@[simp]
theorem quotientPosIdealConstRingEquivOfInjective_symm_apply (hN : Function.Injective N) (r : R) :
    (quotientPosIdealConstRingEquivOfInjective hN).symm r =
      Ideal.Quotient.mk (posIdeal R N) (constNonnegSubring r) := by rfl

end TrivialKernelGroup

section TrivialKernelQuotientAlgEquiv

variable {S R H : Type*} [CommSemiring S] [Ring R] [Algebra S R] [AddMonoid H] {N : H →+ ℝ}

/-- Over an `S`-algebra `R` with `ker N = {0}`, the canonical `S`-algebra isomorphism
`(nonnegSubring R N ⧸ posIdeal R N) ≃ₐ[S] R`. -/
def quotientPosIdealConstAlgEquiv (hN : ∀ h : H, N h = 0 → h = 0) :
    (nonnegSubring R N ⧸ posIdeal R N) ≃ₐ[S] R :=
  AlgEquiv.ofCommutes (quotientPosIdealConstRingEquiv (R := R) hN)
    fun s ↦ constantTermHom_constNonnegSubring hN (algebraMap S R s)

/-- Unfolding characterization of `quotientPosIdealConstAlgEquiv` on quotient cosets. -/
theorem quotientPosIdealConstAlgEquiv_def (hN : ∀ h : H, N h = 0 → h = 0)
    (a : nonnegSubring R N) :
    quotientPosIdealConstAlgEquiv (S := S) (R := R) hN (Ideal.Quotient.mk (posIdeal R N) a) =
      constantTermHom hN a := by rfl

/-- Action of `quotientPosIdealConstAlgEquiv` on quotient cosets modulo `posIdeal R N`. -/
@[simp]
theorem quotientPosIdealConstAlgEquiv_mk (hN : ∀ h : H, N h = 0 → h = 0)
    (a : nonnegSubring R N) :
    quotientPosIdealConstAlgEquiv (S := S) (R := R) hN (Ideal.Quotient.mk (posIdeal R N) a) =
      (a : NovikovSeries R H N).coeff 0 :=
  constantTermHom_apply hN a

/-- Action of `quotientPosIdealConstAlgEquiv.symm` on `r : R`. -/
@[simp]
theorem quotientPosIdealConstAlgEquiv_symm_apply (hN : ∀ h : H, N h = 0 → h = 0) (r : R) :
    (quotientPosIdealConstAlgEquiv (S := S) (R := R) hN).symm r =
      Ideal.Quotient.mk (posIdeal R N) (constNonnegSubring r) := by rfl

/-- When `N` is injective on an additive group, `(nonnegSubring R N ⧸ posIdeal R N) ≃ₐ[S] R`. -/
def quotientPosIdealConstAlgEquivOfInjective {G : Type*} [AddGroup G] {M : G →+ ℝ}
    (hM : Function.Injective M) :
    (nonnegSubring R M ⧸ posIdeal R M) ≃ₐ[S] R :=
  quotientPosIdealConstAlgEquiv fun _ hh ↦ (map_eq_zero_iff M hM).1 hh

/-- Unfolding characterization of `quotientPosIdealConstAlgEquivOfInjective`. -/
theorem quotientPosIdealConstAlgEquivOfInjective_def {G : Type*} [AddGroup G] {M : G →+ ℝ}
    (hM : Function.Injective M) :
    quotientPosIdealConstAlgEquivOfInjective (S := S) (R := R) hM =
      quotientPosIdealConstAlgEquiv fun _ hh ↦ (map_eq_zero_iff M hM).1 hh := by rfl

/-- Action of `quotientPosIdealConstAlgEquivOfInjective` on quotient cosets modulo
`posIdeal R M`. -/
@[simp]
theorem quotientPosIdealConstAlgEquivOfInjective_mk {G : Type*} [AddGroup G] {M : G →+ ℝ}
    (hM : Function.Injective M) (a : nonnegSubring R M) :
    quotientPosIdealConstAlgEquivOfInjective (S := S) (R := R) hM
        (Ideal.Quotient.mk (posIdeal R M) a) =
      (a : NovikovSeries R G M).coeff 0 :=
  quotientPosIdealConstAlgEquiv_mk (fun _ hh ↦ (map_eq_zero_iff M hM).1 hh) a

/-- Action of `quotientPosIdealConstAlgEquivOfInjective.symm` on `r : R`. -/
@[simp]
theorem quotientPosIdealConstAlgEquivOfInjective_symm_apply {G : Type*} [AddGroup G] {M : G →+ ℝ}
    (hM : Function.Injective M) (r : R) :
    (quotientPosIdealConstAlgEquivOfInjective (S := S) (R := R) hM).symm r =
      Ideal.Quotient.mk (posIdeal R M) (constNonnegSubring r) := by rfl

end TrivialKernelQuotientAlgEquiv

/-! ### Jacobson containment and two-sided unit reflection -/

section JacobsonAndUnits

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ}

/-- Left multiples of elements in `posIdeal R N` yield invertible perturbations `1 - y * x` in
`nonnegSubring R N`. -/
theorem isUnit_one_sub_mul_of_mem_posIdeal_left {x : nonnegSubring R N} (hx : x ∈ posIdeal R N)
    (y : nonnegSubring R N) : IsUnit (1 - y * x) :=
  isUnit_one_sub_of_mem_posIdeal ((posIdeal R N).mul_mem_left y hx)

/-- Right multiples of elements in `posIdeal R N` yield invertible perturbations `1 - x * y` in
`nonnegSubring R N`. -/
theorem isUnit_one_sub_mul_of_mem_posIdeal_right {x : nonnegSubring R N} (hx : x ∈ posIdeal R N)
    (y : nonnegSubring R N) : IsUnit (1 - x * y) :=
  isUnit_one_sub_of_mem_posIdeal (Ideal.mul_mem_right y (posIdeal R N) hx)

/-- The positive-period ideal `posIdeal R N` is contained in the Jacobson radical
`Ring.jacobson (nonnegSubring R N)`. -/
theorem posIdeal_le_jacobson :
    posIdeal R N ≤ Ring.jacobson (nonnegSubring R N) := fun x hx ↦
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y ↦ by
    simpa [sub_neg_eq_add] using isUnit_one_sub_mul_of_mem_posIdeal_left hx (-y)

private lemma isUnit_of_exists_inverse_mod_posIdeal {a b : nonnegSubring R N}
    (hab : 1 - a * b ∈ posIdeal R N) (hba : 1 - b * a ∈ posIdeal R N) : IsUnit a := by
  obtain ⟨u, hu⟩ := (sub_sub_cancel 1 (a * b)) ▸ isUnit_one_sub_of_mem_posIdeal hab
  obtain ⟨v, hv⟩ := (sub_sub_cancel 1 (b * a)) ▸ isUnit_one_sub_of_mem_posIdeal hba
  exact isUnit_iff_exists_and_exists.2
    ⟨⟨b * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
     ⟨↑v⁻¹ * b, by rw [mul_assoc, ← hv, Units.inv_mul]⟩⟩

/-- The period-zero slice `periodZeroSlice` is a local ring homomorphism: it reflects two-sided
units from `R[ker N]` back to `nonnegSubring R N`. -/
instance isLocalHom_periodZeroSlice :
    IsLocalHom (periodZeroSlice (R := R) (N := N)) where
  map_nonunit a ha := by
    obtain ⟨u₀, hu₀⟩ := ha
    refine isUnit_of_exists_inverse_mod_posIdeal (b := ofPeriodKernel ↑u₀⁻¹) ?_ ?_
    · rw [← periodZeroSlice_eq_zero_iff, map_sub, map_one, map_mul, ← hu₀,
        periodZeroSlice_ofPeriodKernel, Units.mul_inv, sub_self]
    · rw [← periodZeroSlice_eq_zero_iff, map_sub, map_one, map_mul, ← hu₀,
        periodZeroSlice_ofPeriodKernel, Units.inv_mul, sub_self]

/-- An element `a : nonnegSubring R N` is a unit if and only if `periodZeroSlice a` is a unit in
`AddMonoidAlgebra R (AddMonoidHom.mker N)`. -/
@[grind =]
theorem isUnit_periodZeroSlice_iff {a : nonnegSubring R N} :
    IsUnit (periodZeroSlice a) ↔ IsUnit a :=
  isUnit_map_iff (periodZeroSlice (R := R) (N := N)) a

/-- When `ker N = {0}`, the constant-term projection `constantTermHom hN` is a local ring
homomorphism. -/
theorem isLocalHom_constantTermHom (hN : ∀ h : H, N h = 0 → h = 0) :
    IsLocalHom (constantTermHom (R := R) hN) :=
  let _ := subsingleton_mker_of_ker_eq_bot hN
  let e := AddMonoidAlgebra.uniqueRingEquiv (R := R) (AddMonoidHom.mker N)
  have : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm e.symm_apply_apply
  RingHom.isLocalHom_comp e.toRingHom (periodZeroSlice (R := R) (N := N))

/-- When `ker N = {0}`, `constantTermHom hN a` is a unit in `R` if and only if `a` is a unit in
`nonnegSubring R N`. -/
@[grind =]
theorem isUnit_constantTermHom_iff (hN : ∀ h : H, N h = 0 → h = 0) {a : nonnegSubring R N} :
    IsUnit (constantTermHom hN a) ↔ IsUnit a := by
  have := isLocalHom_constantTermHom (R := R) hN
  exact isUnit_map_iff (constantTermHom hN) a

/-- When `ker N = {0}`, an element of `nonnegSubring R N` is a unit if and only if its constant
coefficient at `0` is a unit in `R`. -/
theorem isUnit_nonnegSubring_iff_coeff_zero (hN : ∀ h : H, N h = 0 → h = 0)
    {a : nonnegSubring R N} :
    IsUnit a ↔ IsUnit ((a : NovikovSeries R H N).coeff 0) := by
  rw [← isUnit_constantTermHom_iff hN, constantTermHom_apply]

/-- When `N` is injective on an additive group `H`, an element of `nonnegSubring R N` is a unit
if and only if its constant coefficient at `0` is a unit in `R`. -/
theorem isUnit_nonnegSubring_iff_coeff_zero_of_injective {G : Type*} [AddGroup G] {M : G →+ ℝ}
    (hM : Function.Injective M) {a : nonnegSubring R M} :
    IsUnit a ↔ IsUnit ((a : NovikovSeries R G M).coeff 0) :=
  isUnit_nonnegSubring_iff_coeff_zero fun _ hh ↦ (map_eq_zero_iff M hM).1 hh

end JacobsonAndUnits

/-! ### Direct-product splitting of the unit group -/

section UnitSplitting

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

private lemma splitUnitsOfSection_mem {A B : Type*} [CommRing A] [Ring B] {I : Ideal A}
    (π : A →+* B) (σ : B →+* A) (hπσ : π.comp σ = RingHom.id B) (hker : RingHom.ker π = I)
    (u : Aˣ) :
    (Units.map σ.toMonoidHom (Units.map π.toMonoidHom u))⁻¹ * u ∈ I.principalUnitGroup := by
  have hk := Ideal.principalUnitGroup_ker π
  rw [hker] at hk
  rw [hk, MonoidHom.mem_ker, map_mul, map_inv]
  change (Units.map (π.comp σ).toMonoidHom (Units.map π.toMonoidHom u))⁻¹ *
    Units.map π.toMonoidHom u = 1
  rw [hπσ]; simp

private def splitUnitsMulEquiv {A B : Type*} [CommRing A] [Ring B] {I : Ideal A}
    (π : A →+* B) (σ : B →+* A) (hπσ : π.comp σ = RingHom.id B) (hker : RingHom.ker π = I) :
    Aˣ ≃* Bˣ × I.principalUnitGroup where
  toFun u := (Units.map π.toMonoidHom u,
    ⟨(Units.map σ.toMonoidHom (Units.map π.toMonoidHom u))⁻¹ * u,
      splitUnitsOfSection_mem π σ hπσ hker u⟩)
  invFun p := Units.map σ.toMonoidHom p.1 * p.2.val
  left_inv u := mul_inv_cancel_left _ u
  right_inv := by
    rintro ⟨u₀, v, hv⟩
    have hv1 : Units.map π.toMonoidHom v = 1 := by
      have hk := Ideal.principalUnitGroup_ker π
      rw [hker] at hk
      exact MonoidHom.mem_ker.1 (hk ▸ hv)
    have hu₀ : Units.map π.toMonoidHom (Units.map σ.toMonoidHom u₀) = u₀ := by
      change Units.map (π.comp σ).toMonoidHom u₀ = u₀
      rw [hπσ]; rfl
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only; rw [map_mul, hv1, mul_one, hu₀]
    · dsimp only; rw [map_mul, hv1, mul_one, hu₀, inv_mul_cancel_left]
  map_mul' u₁ u₂ := by
    refine Prod.ext (map_mul _ _ _) (Subtype.ext ?_)
    dsimp only [Prod.snd_mul, Subgroup.coe_mul]
    rw [map_mul, map_mul, mul_inv]
    exact (mul_mul_mul_comm _ _ _ _).symm

/-- Dividing a unit `u : (nonnegSubring R N)ˣ` by its lifted period-zero slice yields a principal
unit modulo `posIdeal R N`. -/
theorem inv_map_ofPeriodKernel_mul_mem_principalUnitGroup (u : (nonnegSubring R N)ˣ) :
    (Units.map (ofPeriodKernel (R := R) (N := N)).toMonoidHom
      (Units.map (periodZeroSlice (R := R) (N := N)).toMonoidHom u))⁻¹ * u ∈
      (posIdeal R N).principalUnitGroup :=
  splitUnitsOfSection_mem (periodZeroSlice (R := R) (N := N)) ofPeriodKernel
    periodZeroSlice_comp_ofPeriodKernel ker_periodZeroSlice u

/-- Over a commutative ring `R` and additive commutative monoid `H`, the unit group
`(nonnegSubring R N)ˣ` splits as the direct product of `(AddMonoidAlgebra R (AddMonoidHom.mker N))ˣ`
and the principal unit group `(posIdeal R N).principalUnitGroup`. -/
def nonnegUnitsMulEquiv :
    (nonnegSubring R N)ˣ ≃*
      (AddMonoidAlgebra R (AddMonoidHom.mker N))ˣ × (posIdeal R N).principalUnitGroup :=
  splitUnitsMulEquiv (periodZeroSlice (R := R) (N := N)) ofPeriodKernel
    periodZeroSlice_comp_ofPeriodKernel ker_periodZeroSlice

/-- Unfolding characterization of `nonnegUnitsMulEquiv u`. -/
theorem nonnegUnitsMulEquiv_def (u : (nonnegSubring R N)ˣ) :
    nonnegUnitsMulEquiv u =
      (Units.map (periodZeroSlice (R := R) (N := N)).toMonoidHom u,
       ⟨(Units.map (ofPeriodKernel (R := R) (N := N)).toMonoidHom
          (Units.map (periodZeroSlice (R := R) (N := N)).toMonoidHom u))⁻¹ * u,
        inv_map_ofPeriodKernel_mul_mem_principalUnitGroup u⟩) := by rfl

/-- First projection of `nonnegUnitsMulEquiv u`. -/
@[simp]
theorem nonnegUnitsMulEquiv_apply_fst (u : (nonnegSubring R N)ˣ) :
    (nonnegUnitsMulEquiv u).1 =
      Units.map (periodZeroSlice (R := R) (N := N)).toMonoidHom u := by rfl

/-- Second projection of `nonnegUnitsMulEquiv u`, coerced to `(nonnegSubring R N)ˣ`. -/
@[simp]
theorem nonnegUnitsMulEquiv_apply_snd_coe (u : (nonnegSubring R N)ˣ) :
    ((nonnegUnitsMulEquiv u).2 : (nonnegSubring R N)ˣ) =
      (Units.map (ofPeriodKernel (R := R) (N := N)).toMonoidHom
        (Units.map (periodZeroSlice (R := R) (N := N)).toMonoidHom u))⁻¹ * u := by rfl

/-- Inverse evaluation of `nonnegUnitsMulEquiv`. -/
@[simp]
theorem nonnegUnitsMulEquiv_symm_apply
    (p : (AddMonoidAlgebra R (AddMonoidHom.mker N))ˣ × (posIdeal R N).principalUnitGroup) :
    (nonnegUnitsMulEquiv (R := R) (N := N)).symm p =
      Units.map (ofPeriodKernel (R := R) (N := N)).toMonoidHom p.1 * p.2.val := by rfl

/-- When `ker N = {0}`, dividing a unit `u : (nonnegSubring R N)ˣ` by its constant coefficient
monomial yields a principal unit modulo `posIdeal R N`. -/
theorem inv_map_constNonnegSubring_mul_mem_principalUnitGroup
    (hN : ∀ h : H, N h = 0 → h = 0) (u : (nonnegSubring R N)ˣ) :
    (Units.map (constNonnegSubring (R := R) (N := N)).toMonoidHom
      (Units.map (constantTermHom (R := R) hN).toMonoidHom u))⁻¹ * u ∈
      (posIdeal R N).principalUnitGroup :=
  splitUnitsOfSection_mem (constantTermHom (R := R) hN) constNonnegSubring
    (constantTermHom_comp_constNonnegSubring hN) (ker_constantTermHom hN) u

/-- When `ker N = {0}`, `(nonnegSubring R N)ˣ` splits canonically as
`Rˣ × (posIdeal R N).principalUnitGroup`. -/
def nonnegUnitsConstMulEquiv (hN : ∀ h : H, N h = 0 → h = 0) :
    (nonnegSubring R N)ˣ ≃* Rˣ × (posIdeal R N).principalUnitGroup :=
  splitUnitsMulEquiv (constantTermHom (R := R) hN) constNonnegSubring
    (constantTermHom_comp_constNonnegSubring hN) (ker_constantTermHom hN)

/-- Unfolding characterization of `nonnegUnitsConstMulEquiv hN u`. -/
theorem nonnegUnitsConstMulEquiv_def (hN : ∀ h : H, N h = 0 → h = 0)
    (u : (nonnegSubring R N)ˣ) :
    nonnegUnitsConstMulEquiv hN u =
      (Units.map (constantTermHom (R := R) hN).toMonoidHom u,
       ⟨(Units.map (constNonnegSubring (R := R) (N := N)).toMonoidHom
          (Units.map (constantTermHom (R := R) hN).toMonoidHom u))⁻¹ * u,
        inv_map_constNonnegSubring_mul_mem_principalUnitGroup hN u⟩) := by rfl

/-- First projection of `nonnegUnitsConstMulEquiv hN u`. -/
@[simp]
theorem nonnegUnitsConstMulEquiv_apply_fst (hN : ∀ h : H, N h = 0 → h = 0)
    (u : (nonnegSubring R N)ˣ) :
    (nonnegUnitsConstMulEquiv hN u).1 =
      Units.map (constantTermHom (R := R) hN).toMonoidHom u := by rfl

/-- Second projection of `nonnegUnitsConstMulEquiv hN u`, coerced to `(nonnegSubring R N)ˣ`. -/
@[simp]
theorem nonnegUnitsConstMulEquiv_apply_snd_coe (hN : ∀ h : H, N h = 0 → h = 0)
    (u : (nonnegSubring R N)ˣ) :
    ((nonnegUnitsConstMulEquiv hN u).2 : (nonnegSubring R N)ˣ) =
      (Units.map (constNonnegSubring (R := R) (N := N)).toMonoidHom
        (Units.map (constantTermHom (R := R) hN).toMonoidHom u))⁻¹ * u := by rfl

/-- Inverse evaluation of `nonnegUnitsConstMulEquiv hN`. -/
@[simp]
theorem nonnegUnitsConstMulEquiv_symm_apply (hN : ∀ h : H, N h = 0 → h = 0)
    (p : Rˣ × (posIdeal R N).principalUnitGroup) :
    (nonnegUnitsConstMulEquiv hN).symm p =
      Units.map (constNonnegSubring (R := R) (N := N)).toMonoidHom p.1 * p.2.val := by rfl

end UnitSplitting

/-! ### Local-ring characterizations, maximal ideal, and residue field -/

section LocalRing

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ}

/-- Over any ring `R`, `nonnegSubring R N` is nontrivial if and only if `R[ker N]` is nontrivial. -/
theorem nontrivial_nonnegSubring_iff_mker :
    Nontrivial (nonnegSubring R N) ↔
      Nontrivial (AddMonoidAlgebra R (AddMonoidHom.mker N)) :=
  ⟨fun _ ↦ (ofPeriodKernel (R := R) (N := N)).domain_nontrivial,
   fun _ ↦ (periodZeroSlice (R := R) (N := N)).domain_nontrivial⟩

/-- Over any ring `R`, `nonnegSubring R N` is nontrivial if and only if `R` is nontrivial. -/
theorem nontrivial_nonnegSubring_iff :
    Nontrivial (nonnegSubring R N) ↔ Nontrivial R :=
  ⟨fun _ ↦ (constNonnegSubring (R := R) (N := N)).domain_nontrivial,
   fun _ ↦ constNonnegSubring_injective.nontrivial⟩

/-- Over a nontrivial ring `R`, `nonnegSubring R N` is nontrivial. -/
instance instNontrivialNonnegSubring [Nontrivial R] : Nontrivial (nonnegSubring R N) :=
  nontrivial_nonnegSubring_iff.2 inferInstance

/-- **Two-way local-ring criterion**: for any (not necessarily commutative) ring `R`, additive
monoid `H`, and period homomorphism `N : H →+ ℝ`, the nonnegative Novikov subring
`nonnegSubring R N` is a local ring if and only if the period-kernel monoid algebra
`AddMonoidAlgebra R (AddMonoidHom.mker N)` is a local ring. -/
theorem isLocalRing_nonnegSubring_iff :
    IsLocalRing (nonnegSubring R N) ↔
      IsLocalRing (AddMonoidAlgebra R (AddMonoidHom.mker N)) := by
  refine ⟨fun hloc ↦ ?_, fun _ ↦
    RingHom.domain_isLocalRing (periodZeroSlice (R := R) (N := N))⟩
  have : Nontrivial (AddMonoidAlgebra R (AddMonoidHom.mker N)) :=
    nontrivial_nonnegSubring_iff_mker.1 hloc.toNontrivial
  exact IsLocalRing.of_surjective' (periodZeroSlice (R := R) (N := N)) periodZeroSlice_surjective

/-- When `ker N = {0}`, `nonnegSubring R N` is a local ring if and only if `R` is a local ring. -/
theorem isLocalRing_nonnegSubring_iff_of_ker_eq_bot (hN : ∀ h : H, N h = 0 → h = 0) :
    IsLocalRing (nonnegSubring R N) ↔ IsLocalRing R := by
  have hsub := subsingleton_mker_of_ker_eq_bot hN
  let e : AddMonoidAlgebra R (AddMonoidHom.mker N) ≃+* R :=
    @AddMonoidAlgebra.uniqueRingEquiv R (AddMonoidHom.mker N) _ _ hsub
  exact isLocalRing_nonnegSubring_iff.trans ⟨fun _ ↦ e.isLocalRing, fun _ ↦ e.symm.isLocalRing⟩

/-- When `ker N = {0}` and `R` is a local ring, `nonnegSubring R N` is a local ring. -/
theorem isLocalRing_nonnegSubring_of_ker_eq_bot [IsLocalRing R]
    (hN : ∀ h : H, N h = 0 → h = 0) :
    IsLocalRing (nonnegSubring R N) :=
  (isLocalRing_nonnegSubring_iff_of_ker_eq_bot hN).2 inferInstance

/-- When `N` is injective on an additive group `H`, `nonnegSubring R N` is a local ring if and
only if `R` is a local ring. -/
theorem isLocalRing_nonnegSubring_iff_of_injective {G : Type*} [AddGroup G] {M : G →+ ℝ}
    (hM : Function.Injective M) :
    IsLocalRing (nonnegSubring R M) ↔ IsLocalRing R :=
  isLocalRing_nonnegSubring_iff_of_ker_eq_bot fun _ hh ↦ (map_eq_zero_iff M hM).1 hh

/-- When `N` is injective on an additive group `H` and `R` is a local ring, `nonnegSubring R N` is
a local ring. -/
theorem isLocalRing_nonnegSubring_of_injective [IsLocalRing R] {G : Type*} [AddGroup G]
    {M : G →+ ℝ} (hM : Function.Injective M) :
    IsLocalRing (nonnegSubring R M) :=
  (isLocalRing_nonnegSubring_iff_of_injective hM).2 inferInstance

end LocalRing

section CommLocalRing

variable {R H : Type*} [CommRing R] [IsLocalRing R] [AddCommMonoid H] {N : H →+ ℝ}

/-- Over a commutative local ring `R` and additive commutative monoid `H` with `ker N = {0}`, an
element of `nonnegSubring R N` lies in its maximal ideal if and only if its constant coefficient
lies in `IsLocalRing.maximalIdeal R`. -/
theorem mem_maximalIdeal_nonnegSubring_iff (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] {a : nonnegSubring R N} :
    a ∈ IsLocalRing.maximalIdeal (nonnegSubring R N) ↔
      (a : NovikovSeries R H N).coeff 0 ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_nonnegSubring_iff_coeff_zero hN]

/-- Over a commutative local ring `R` with `ker N = {0}`, the maximal ideal of `nonnegSubring R N`
is the preimage of `IsLocalRing.maximalIdeal R` under `constantTermHom hN`. -/
theorem maximalIdeal_nonnegSubring_eq_comap (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] :
    IsLocalRing.maximalIdeal (nonnegSubring R N) =
      (IsLocalRing.maximalIdeal R).comap (constantTermHom hN) :=
  Ideal.ext fun _ ↦ (mem_maximalIdeal_nonnegSubring_iff hN).trans <| by
    rw [Ideal.mem_comap, constantTermHom_apply]

/-- Over a commutative local ring `R` with `ker N = {0}`, the positive-period ideal is contained
in the maximal ideal of `nonnegSubring R N`. -/
theorem posIdeal_le_maximalIdeal_nonnegSubring (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] :
    posIdeal R N ≤ IsLocalRing.maximalIdeal (nonnegSubring R N) := by
  rw [maximalIdeal_nonnegSubring_eq_comap hN, ← ker_constantTermHom hN]
  exact Ideal.ker_le_comap (constantTermHom hN)

/-- Over a commutative local ring `R` with `ker N = {0}`, the composite
`nonnegSubring R N → R → ResidueField R` has kernel equal to the maximal ideal of
`nonnegSubring R N`. -/
theorem ker_residue_comp_constantTermHom (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] :
    RingHom.ker ((IsLocalRing.residue R).comp (constantTermHom (R := R) hN)) =
      IsLocalRing.maximalIdeal (nonnegSubring R N) := by
  rw [← RingHom.comap_ker, IsLocalRing.ker_residue, maximalIdeal_nonnegSubring_eq_comap hN]

/-- Over a commutative local ring `R` with `ker N = {0}`, the residue field of `nonnegSubring R N`
is canonically isomorphic to the residue field of `R` via the constant-term map. -/
def residueFieldNonnegSubringEquiv (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] :
    IsLocalRing.ResidueField (nonnegSubring R N) ≃+* IsLocalRing.ResidueField R :=
  (Ideal.quotEquivOfEq (ker_residue_comp_constantTermHom hN).symm).trans
    (RingHom.quotientKerEquivOfRightInverse
      (f := (IsLocalRing.residue R).comp (constantTermHom (R := R) hN))
      (g := fun q ↦ constNonnegSubring (Quotient.out q)) fun q ↦ by
        rw [RingHom.comp_apply, constantTermHom_constNonnegSubring, IsLocalRing.residue_def]
        exact Ideal.Quotient.mk_out q)

/-- Unfolding characterization of `residueFieldNonnegSubringEquiv` on residue classes. -/
theorem residueFieldNonnegSubringEquiv_def (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] (a : nonnegSubring R N) :
    residueFieldNonnegSubringEquiv hN (IsLocalRing.residue (nonnegSubring R N) a) =
      IsLocalRing.residue R (constantTermHom hN a) := by rfl

/-- Evaluating `residueFieldNonnegSubringEquiv hN` on the residue of `a` gives the residue of
`a.coeff 0`. -/
@[simp]
theorem residueFieldNonnegSubringEquiv_residue (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] (a : nonnegSubring R N) :
    residueFieldNonnegSubringEquiv hN (IsLocalRing.residue (nonnegSubring R N) a) =
      IsLocalRing.residue R ((a : NovikovSeries R H N).coeff 0) := by
  rw [residueFieldNonnegSubringEquiv_def, constantTermHom_apply]

/-- Action of `(residueFieldNonnegSubringEquiv hN).symm` on residue classes in `ResidueField R`. -/
@[simp]
theorem residueFieldNonnegSubringEquiv_symm_residue (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] (r : R) :
    (residueFieldNonnegSubringEquiv (R := R) (N := N) hN).symm (IsLocalRing.residue R r) =
      IsLocalRing.residue (nonnegSubring R N) (constNonnegSubring r) := by
  apply (residueFieldNonnegSubringEquiv (R := R) (N := N) hN).injective
  rw [RingEquiv.apply_symm_apply, residueFieldNonnegSubringEquiv_residue]; simp

/-- Over a commutative local ring `R` with `ker N = {0}`, the maximal ideal of `nonnegSubring R N`
coincides with `posIdeal R N` if and only if `R` is a field. -/
theorem maximalIdeal_nonnegSubring_eq_posIdeal_iff_isField (hN : ∀ h : H, N h = 0 → h = 0)
    [IsLocalRing (nonnegSubring R N)] :
    IsLocalRing.maximalIdeal (nonnegSubring R N) = posIdeal R N ↔ IsField R := by
  rw [maximalIdeal_nonnegSubring_eq_comap hN, ← ker_constantTermHom hN,
    IsLocalRing.isField_iff_maximalIdeal_eq, RingHom.ker_eq_comap_bot]
  exact ⟨fun h ↦ by
      have hm := congrArg (Ideal.map (constantTermHom hN)) h
      rwa [Ideal.map_comap_of_surjective _ (constantTermHom_surjective hN),
        Ideal.map_comap_of_surjective _ (constantTermHom_surjective hN)] at hm,
    fun h ↦ h ▸ rfl⟩

end CommLocalRing

/-! ### Nontrivial separation witnesses -/

section SeparationWitnesses

/-- Over the field `ℚ` on `H = ZMod 2` with `N = 0`, the nonnegative Novikov subring
`nonnegSubring ℚ (0 : ZMod 2 →+ ℝ)` is nontrivial and not a local ring. -/
theorem nontrivial_and_not_isLocalRing_rat_zmod_two :
    Nontrivial (nonnegSubring ℚ (0 : ZMod 2 →+ ℝ)) ∧
      ¬ IsLocalRing (nonnegSubring ℚ (0 : ZMod 2 →+ ℝ)) := by
  refine ⟨inferInstance, fun hloc ↦ ?_⟩
  let s₀ : NovikovSeries ℚ (ZMod 2) 0 := single (0 : ZMod 2) (1 / 2 : ℚ)
  let s₁ : NovikovSeries ℚ (ZMod 2) 0 := single (1 : ZMod 2) (1 / 2 : ℚ)
  let ePos : nonnegSubring ℚ (0 : ZMod 2 →+ ℝ) := ⟨s₀ + s₁, by simp [s₀, s₁]⟩
  let eNeg : nonnegSubring ℚ (0 : ZMod 2 →+ ℝ) := ⟨s₀ - s₁, by simp [s₀, s₁]⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  have hmul : ePos * eNeg = 0 := Subtype.ext <| by
    change (s₀ + s₁) * (s₀ - s₁) = 0
    rw [add_mul, mul_sub, mul_sub]
    simp only [s₀, s₁, single_mul_single, add_zero, zero_add, h11]
    abel
  have hne : ePos ≠ 0 ∧ eNeg ≠ 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hc := congrArg (fun x : nonnegSubring ℚ (0 : ZMod 2 →+ ℝ) ↦
        (x : NovikovSeries ℚ (ZMod 2) 0).coeff 0) h0
      rw [Subring.coe_zero, coeff_zero] at hc
      change (s₀ + s₁).coeff 0 = 0 at hc
      rw [coeff_add, coeff_single_same, coeff_single_of_ne h10, add_zero] at hc
      norm_num at hc
    · have hc := congrArg (fun x : nonnegSubring ℚ (0 : ZMod 2 →+ ℝ) ↦
        (x : NovikovSeries ℚ (ZMod 2) 0).coeff 0) h0
      rw [Subring.coe_zero, coeff_zero] at hc
      change (s₀ - s₁).coeff 0 = 0 at hc
      rw [coeff_sub, coeff_single_same, coeff_single_of_ne h10, sub_zero] at hc
      norm_num at hc
  have hsum : ePos + eNeg = 1 := Subtype.ext <| by
    change (s₀ + s₁) + (s₀ - s₁) = single (0 : ZMod 2) 1
    calc (s₀ + s₁) + (s₀ - s₁) = s₀ + s₀ := by abel
      _ = single (0 : ZMod 2) ((1 / 2 : ℚ) + 1 / 2) := (single_add 0 _ _).symm
      _ = single (0 : ZMod 2) 1 := by norm_num
  rcases hloc.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · exact hne.2 ((hu.mul_right_eq_zero).1 hmul)
  · exact hne.1 ((hu.mul_left_eq_zero).1 hmul)

/-- Over the mixed-characteristic local ring `ℤ_(2) = Localization.AtPrime (Ideal.span {(2 : ℤ)})`
on `H = ℤ` with `N = Int.castAddHom ℝ`, `nonnegSubring` is a local ring whose maximal ideal strictly
contains `posIdeal`. -/
theorem isLocalRing_and_posIdeal_lt_maximalIdeal_localization_two :
    ∃ (hP : (Ideal.span {(2 : ℤ)}).IsPrime)
      (hloc : @IsLocalRing
        (nonnegSubring (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) hP) (Int.castAddHom ℝ)) _),
      posIdeal (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) hP) (Int.castAddHom ℝ) <
        @IsLocalRing.maximalIdeal _ _ hloc := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide)).2 Int.prime_two
  let R₂ := Localization.AtPrime P
  have hinj : Function.Injective (Int.castAddHom ℝ) := Int.cast_injective
  have hker : ∀ m : ℤ, Int.castAddHom ℝ m = 0 → m = 0 := fun _ hm ↦ (map_eq_zero_iff _ hinj).1 hm
  let hloc : IsLocalRing (nonnegSubring R₂ (Int.castAddHom ℝ)) :=
    isLocalRing_nonnegSubring_of_injective hinj
  refine ⟨hP, hloc, lt_of_le_of_ne (posIdeal_le_maximalIdeal_nonnegSubring hker) fun heq ↦ ?_⟩
  have hfield : IsField R₂ :=
    (maximalIdeal_nonnegSubring_eq_posIdeal_iff_isField hker).1 heq.symm
  have h2notUnit : ¬ IsUnit (algebraMap ℤ R₂ 2) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff R₂ P 2]
    exact fun hc ↦ hc (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  have h2ne : algebraMap ℤ R₂ 2 ≠ 0 := fun hz ↦ by
    have hinjZ : Function.Injective (algebraMap ℤ R₂) :=
      IsLocalization.injective R₂ P.primeCompl_le_nonZeroDivisors
    have h20 : (2 : ℤ) = 0 := hinjZ (hz.trans (map_zero _).symm)
    omega
  obtain ⟨inv2, hinv2⟩ := hfield.mul_inv_cancel h2ne
  exact h2notUnit (isUnit_iff_exists_inv.2 ⟨inv2, hinv2⟩)

end SeparationWitnesses

end TauCeti.NovikovSeries
