module

public import PaperLib.Algebra.AffineMonoid.Seminormal.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.MonoidAlgebra.Saturation

/-!
# Halfspace Integrality, Torsion-Free Group Algebras, and Grothendieck Integral Closure

This module establishes the foundational ring-theoretic bridges between monoid saturation and
integral closure for commutative monoid algebras:

1. **Nonnegative halfspaces and torsion-free monoid algebra domains**: defines the nonnegative
   halfspace submonoid `AddMonoidHom.nonnegHalfspace ℓ = {x : M | 0 ≤ ℓ x}` with its inherited
   finite-generation, affine, and normality instances, and registers `TwoUniqueSums`,
   `TwoUniqueProds`, and `IsDomain` for cancellative torsion-free monoid algebras.
2. **Halfspace integrality and torsion-free group algebras**: proves that over an integral domain
   `R` and cancellative torsion-free `M`, any element of `AddMonoidAlgebra R M` integral over
   `R[ℓ.nonnegHalfspace]` has monomial support contained in `ℓ.nonnegHalfspace`, and deduces that
   every torsion-free group algebra `AddMonoidAlgebra R G` / `MonoidAlgebra R G` over an integrally
   closed domain `R` is integrally closed.
3. **Support characterization of integral closure in `R[Gp(M)]`**: proves that over an integral
   domain `R` and cancellative torsion-free `M`, an element `f : R[GrothendieckAddGroup M]` is
   integral over `R[M]` if and only if its monomial support lies in `AddCommMonoid.normalization M`
   (equivalently, `f` lies in `(mapDomainRingHom R (AddCommMonoid.normalization M).subtype).range`).

## Main declarations

- `AddMonoidHom.nonnegHalfspace`, `AddMonoidHom.nonnegHalfspace_def`,
  `AddMonoidHom.mem_nonnegHalfspace_iff`, `AddMonoidHom.nonnegHalfspace_eq_nonnegSubmonoid_unit`:
  the nonnegative halfspace submonoid `{x : M | 0 ≤ ℓ x}` and its finiteness/normality instances.
- `HasUniqueDiv.instTwoUniqueSumsOfIsCancelAdd`, `HasUniqueRoots.instTwoUniqueProdsOfIsCancelMul`,
  `Algebra.GrothendieckAddGroup.instHasUniqueDivOfIsCancelAdd`,
  `AddMonoidAlgebra.isDomain_of_hasUniqueDiv`, `MonoidAlgebra.isDomain_of_hasUniqueRoots`: unique
  sums/products and integral domain structure for cancellative torsion-free monoid algebras.
- `AddMonoidAlgebra.mem_range_mapDomainRingHom_subtype_iff`,
  `AddMonoidAlgebra.nonneg_of_mem_support_of_isIntegralElem_nonnegHalfspace`,
  `AddMonoidAlgebra.mem_range_nonnegHalfspace_of_isIntegralElem`,
  `AddMonoidAlgebra.isIntegralElem_nonnegHalfspace_iff_support_subset`,
  `AddMonoidAlgebra.isIntegralElem_nonnegHalfspace_iff_mem_range`: halfspace integrality.
- `AddMonoidAlgebra.isIntegrallyClosed_of_hasUniqueDiv`,
  `MonoidAlgebra.isIntegrallyClosed_of_hasUniqueRoots`: integral closedness of torsion-free group
  algebras.
- `AddMonoidAlgebra.isIntegralElem_grothendieckOf_of_support_subset_normalization`,
  `AddMonoidAlgebra.isIntegralElem_grothendieckOf_iff_support_subset_normalization`,
  `AddMonoidAlgebra.isIntegralElem_grothendieckOf_iff_mem_range_normalization`: monomial support
  characterization of the integral closure of `R[M]` inside `R[GrothendieckAddGroup M]`.

## References

* Magdalena Jankowska, Lukasz Matysiak, *A polynomial composites and monoid domains as algebraic
  structures and their applications*, arXiv:2105.15145 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Algebra Function Polynomial
open scoped nonZeroDivisors

/-! ### Nonnegative Halfspaces and Domain Structure of Torsion-Free Monoid Algebras -/

section HalfspaceAndDomain

namespace AddMonoidHom

section OrderedCodomain

variable {M A : Type*} [AddCommMonoid M] [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]

/-- The nonnegative halfspace submonoid `{x : M | 0 ≤ ℓ x}` of an additive commutative monoid `M`
cut out by an additive homomorphism `ℓ : M →+ A` into an ordered additive commutative monoid `A`. -/
def nonnegHalfspace (ℓ : M →+ A) : AddSubmonoid M where
  carrier := {x : M | 0 ≤ ℓ x}
  zero_mem' := by simp
  add_mem' hx hy := by change 0 ≤ ℓ (_ + _); rw [map_add]; exact add_nonneg hx hy

/-- Definitional unfolding of `AddMonoidHom.nonnegHalfspace`. -/
lemma nonnegHalfspace_def (ℓ : M →+ A) :
    nonnegHalfspace ℓ =
      { carrier := {x : M | 0 ≤ ℓ x}
        zero_mem' := by simp
        add_mem' := fun hx hy ↦ by
          change 0 ≤ ℓ (_ + _); rw [map_add]; exact add_nonneg hx hy } :=
  rfl

/-- Membership in `AddMonoidHom.nonnegHalfspace ℓ` holds if and only if `0 ≤ ℓ x`. -/
@[simp, grind =]
lemma mem_nonnegHalfspace_iff {ℓ : M →+ A} {x : M} : x ∈ nonnegHalfspace ℓ ↔ 0 ≤ ℓ x := Iff.rfl

/-- `AddMonoidHom.nonnegHalfspace ℓ` agrees with `nonnegSubmonoid (fun _ : Unit ↦ ℓ)`. -/
theorem nonnegHalfspace_eq_nonnegSubmonoid_unit (ℓ : M →+ A) :
    nonnegHalfspace ℓ = nonnegSubmonoid (fun _ : Unit ↦ ℓ) := by
  ext; simp [mem_nonnegSubmonoid_iff]

end OrderedCodomain

/-- Finite generation of `AddMonoidHom.nonnegHalfspace ℓ` over a finitely generated monoid. -/
instance instAddMonoidFGNonnegHalfspace {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]
    (ℓ : M →+ ℤ) : AddMonoid.FG (nonnegHalfspace ℓ) := by
  rw [nonnegHalfspace_eq_nonnegSubmonoid_unit]; infer_instance

/-- Affine additive monoid instance on `AddMonoidHom.nonnegHalfspace ℓ` when `M` is affine. -/
instance instIsAffineAddMonoidNonnegHalfspace {M : Type*} [AddCommMonoid M] [IsAffineAddMonoid M]
    (ℓ : M →+ ℤ) : IsAffineAddMonoid (nonnegHalfspace ℓ) := by
  rw [nonnegHalfspace_eq_nonnegSubmonoid_unit]; infer_instance

/-- Normality instance on `AddMonoidHom.nonnegHalfspace ℓ` when `M` is cancellative and normal. -/
instance instIsNormalAddMonoidNonnegHalfspace {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    [IsNormalAddMonoid M] (ℓ : M →+ ℤ) : IsNormalAddMonoid (nonnegHalfspace ℓ) := by
  rw [nonnegHalfspace_eq_nonnegSubmonoid_unit]; infer_instance

end AddMonoidHom

namespace HasUniqueDiv

/-- Every additive commutative monoid satisfying `IsCancelAdd` and `HasUniqueDiv` has two unique
sums, extending `HasUniqueDiv.to_twoUniqueSums` to unbundled cancellativity classes. -/
instance (priority := low) instTwoUniqueSumsOfIsCancelAdd {M : Type*}
    [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M] : TwoUniqueSums M :=
  let _ : AddCancelCommMonoid M :=
    { ‹AddCommMonoid M› with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
  TauCeti.IsAddTorsionFree.to_twoUniqueSums

end HasUniqueDiv

namespace HasUniqueRoots

/-- Every commutative monoid satisfying `IsCancelMul` and `HasUniqueRoots` has two unique
products. -/
@[to_additive existing]
instance (priority := low) instTwoUniqueProdsOfIsCancelMul {M : Type*}
    [CommMonoid M] [IsCancelMul M] [HasUniqueRoots M] : TwoUniqueProds M :=
  let _ : CancelCommMonoid M :=
    { ‹CommMonoid M› with mul_left_cancel := fun _ _ _ ↦ mul_left_cancel }
  TauCeti.IsMulTorsionFree.to_twoUniqueProds

end HasUniqueRoots

namespace Algebra.GrothendieckAddGroup

/-- `GrothendieckAddGroup M` inherits `HasUniqueDiv` from `[IsCancelAdd M] [HasUniqueDiv M]`. -/
instance (priority := low) instHasUniqueDivOfIsCancelAdd {M : Type*}
    [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M] : HasUniqueDiv (GrothendieckAddGroup M) :=
  let inst : AddCancelCommMonoid M :=
    { ‹AddCommMonoid M› with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
  (@Algebra.GrothendieckAddGroup.hasUniqueDiv_iff M inst).mpr ‹HasUniqueDiv M›

end Algebra.GrothendieckAddGroup

/-- Over an integral domain `R`, `AddMonoidAlgebra R M` is an integral domain for any cancellative
torsion-free additive commutative monoid `M`. -/
theorem AddMonoidAlgebra.isDomain_of_hasUniqueDiv (R M : Type*) [CommRing R] [IsDomain R]
    [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M] : IsDomain (AddMonoidAlgebra R M) :=
  inferInstance

/-- Over an integral domain `R`, `MonoidAlgebra R M` is an integral domain for any cancellative
torsion-free commutative monoid `M`. -/
@[to_additive existing]
theorem MonoidAlgebra.isDomain_of_hasUniqueRoots (R M : Type*) [CommRing R] [IsDomain R]
    [CommMonoid M] [IsCancelMul M] [HasUniqueRoots M] : IsDomain (MonoidAlgebra R M) :=
  inferInstance

end HalfspaceAndDomain

/-! ### Halfspace Integrality and Integral Closedness of Torsion-Free Group Algebras -/

section HalfspaceAndGroupAlgebras

namespace AddMonoidAlgebra

/-- An element `f : AddMonoidAlgebra R M` belongs to `(mapDomainRingHom R S.subtype).range` if and
only if its monomial support is contained in `S`. -/
theorem mem_range_mapDomainRingHom_subtype_iff {R M : Type*} [Ring R] [AddCommMonoid M]
    (S : AddSubmonoid M) (f : AddMonoidAlgebra R M) :
    f ∈ (mapDomainRingHom R S.subtype).range ↔ (f.coeff.support : Set M) ⊆ S := by
  classical
  rw [RingHom.mem_range]
  refine ⟨fun ⟨g, hg⟩ x hx ↦ ?_, fun hf ↦ ?_⟩
  · subst hg; rw [mapDomainRingHom_apply, coeff_mapDomain] at hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx); exact s.property
  · have hrange : (f.coeff.support : Set M) ⊆ Set.range S.subtype := by
      rwa [AddSubmonoid.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq]
    exact ⟨comapDomain S.subtype S.subtype_injective f,
      mapDomain_comapDomain hrange S.subtype_injective⟩

private lemma support_add_lower_bound {R M : Type*} [Semiring R] [AddCommMonoid M] (ℓ : M →+ ℤ)
    {u v : AddMonoidAlgebra R M} {m : ℤ} (hu : ∀ g ∈ u.coeff.support, m ≤ ℓ g)
    (hv : ∀ g ∈ v.coeff.support, m ≤ ℓ g) : ∀ g ∈ (u + v).coeff.support, m ≤ ℓ g := by
  classical
  intro g hg; rw [coeff_add] at hg
  exact (Finset.mem_union.mp (Finsupp.support_add hg)).elim (hu g) (hv g)

private lemma support_sum_lower_bound {ι R M : Type*} [Semiring R] [AddCommMonoid M] (ℓ : M →+ ℤ)
    (s : Finset ι) (F : ι → AddMonoidAlgebra R M) {m : ℤ}
    (hF : ∀ i ∈ s, ∀ g ∈ (F i).coeff.support, m ≤ ℓ g) :
    ∀ g ∈ (∑ i ∈ s, F i).coeff.support, m ≤ ℓ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact support_add_lower_bound ℓ (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma support_mul_lower_bound {R M : Type*} [Semiring R] [AddCommMonoid M] (ℓ : M →+ ℤ)
    {u v : AddMonoidAlgebra R M} {a b : ℤ} (hu : ∀ g ∈ u.coeff.support, a ≤ ℓ g)
    (hv : ∀ g ∈ v.coeff.support, b ≤ ℓ g) : ∀ g ∈ (u * v).coeff.support, a + b ≤ ℓ g := by
  classical
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset u v hg)
  rw [map_add]; exact add_le_add (hu g₁ hg₁) (hv g₂ hg₂)

private lemma support_pow_lower_bound {R M : Type*} [Semiring R] [AddCommMonoid M] (ℓ : M →+ ℤ)
    {u : AddMonoidAlgebra R M} {a : ℤ} (hu : ∀ g ∈ u.coeff.support, a ≤ ℓ g) :
    ∀ (k : ℕ), ∀ g ∈ (u ^ k).coeff.support, (k : ℤ) * a ≤ ℓ g
  | 0, g, hg => by simp [Finset.mem_singleton.mp (support_coeff_one_subset hg)]
  | k + 1, g, hg => by
    rw [pow_succ] at hg
    have h := support_mul_lower_bound ℓ (support_pow_lower_bound ℓ hu k) hu g hg
    push_cast; linarith

private lemma support_pow_homogeneous {R M : Type*} [Semiring R] [AddCommMonoid M] (ℓ : M →+ ℤ)
    {u : AddMonoidAlgebra R M} {a : ℤ} (hu : ∀ g ∈ u.coeff.support, ℓ g = a) :
    ∀ (k : ℕ), ∀ g ∈ (u ^ k).coeff.support, ℓ g = (k : ℤ) * a
  | 0, g, hg => by simp [Finset.mem_singleton.mp (support_coeff_one_subset hg)]
  | k + 1, g, hg => by
    classical
    rw [pow_succ] at hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset (u ^ k) u hg)
    rw [map_add, support_pow_homogeneous ℓ hu k g₁ hg₁, hu g₂ hg₂]; push_cast; ring

section HalfspaceIntegrality

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M]

/-- **Halfspace integrality**: if `f : AddMonoidAlgebra R M` is integral over the nonnegative
halfspace subalgebra `R[ℓ.nonnegHalfspace]` for `ℓ : M →+ ℤ`, then `0 ≤ ℓ g` for every
`g ∈ f.coeff.support`. -/
theorem nonneg_of_mem_support_of_isIntegralElem_nonnegHalfspace (ℓ : M →+ ℤ)
    {f : AddMonoidAlgebra R M}
    (hf : (mapDomainRingHom R ℓ.nonnegHalfspace.subtype).IsIntegralElem f) :
    ∀ g ∈ f.coeff.support, 0 ≤ ℓ g := by
  classical
  obtain ⟨P, hPmonic, hPeval⟩ := hf
  let n : ℕ := P.natDegree
  have hn_pos : 0 < n := by
    by_contra hn0
    have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos hn0
    have hP1 : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg0,
        show P.coeff 0 = 1 by rw [← hdeg0]; exact hPmonic.coeff_natDegree, map_one]
    rw [hP1, eval₂_one] at hPeval; exact one_ne_zero hPeval
  by_contra hnot; push Not at hnot
  obtain ⟨g₀, hg₀_mem, hg₀_neg⟩ := hnot
  let S : Finset ℤ := f.coeff.support.image ℓ
  have hS_ne : S.Nonempty := ⟨ℓ g₀, Finset.mem_image_of_mem ℓ hg₀_mem⟩
  let m : ℤ := S.min' hS_ne
  have hm_le_all : ∀ g ∈ f.coeff.support, m ≤ ℓ g :=
    fun g hg ↦ Finset.min'_le S (ℓ g) (Finset.mem_image_of_mem ℓ hg)
  have hm_neg : m < 0 := lt_of_le_of_lt (hm_le_all g₀ hg₀_mem) hg₀_neg
  obtain ⟨g_min, hg_min_mem, hg_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  let fMin : AddMonoidAlgebra R M := ofCoeff (f.coeff.filter fun g ↦ ℓ g = m)
  let fGt : AddMonoidAlgebra R M := ofCoeff (f.coeff.filter fun g ↦ ¬ ℓ g = m)
  have hf_split : fMin + fGt = f := by
    rw [← ofCoeff_add, Finsupp.filter_add_filter_not, ofCoeff_coeff]
  have hfMin_hom : ∀ g ∈ fMin.coeff.support, ℓ g = m := fun g hg ↦ by
    rw [coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter] at hg; exact hg.2
  have hfGt_bound : ∀ g ∈ fGt.coeff.support, m + 1 ≤ ℓ g := fun g hg ↦ by
    rw [coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter] at hg
    have hle := hm_le_all g hg.1; omega
  have hfMin_ne : fMin ≠ 0 := fun h0 ↦ by
    have hc : fMin.coeff g_min = 0 := by rw [h0, coeff_zero, zero_apply]
    have hgm : ℓ g_min = m := hg_min_eq
    simp only [fMin, Finsupp.filter_apply, hgm, ↓reduceIte] at hc
    exact (Finsupp.mem_support_iff.mp hg_min_mem) hc
  obtain ⟨z, hz_mem⟩ : (fMin ^ n).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr (pow_ne_zero n hfMin_ne))
  have hz_deg : ℓ z = (n : ℤ) * m := support_pow_homogeneous ℓ hfMin_hom n z hz_mem
  let cross : AddMonoidAlgebra R M :=
    ∑ i ∈ Finset.range n, fMin ^ i * fGt ^ (n - i) * (n.choose i : AddMonoidAlgebra R M)
  have hpow_split : f ^ n = cross + fMin ^ n := by
    rw [← hf_split, add_pow, Finset.sum_range_succ]; simp [cross]
  have hcross_bound : ∀ g ∈ cross.coeff.support, (n : ℤ) * m + 1 ≤ ℓ g := by
    refine support_sum_lower_bound ℓ (Finset.range n) _ fun i hi g hg ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hprod1 := support_mul_lower_bound ℓ
      (support_pow_lower_bound ℓ (fun x hx ↦ (hfMin_hom x hx).ge) i)
      (support_pow_lower_bound ℓ hfGt_bound (n - i))
    have hnat : ∀ x ∈ (n.choose i : AddMonoidAlgebra R M).coeff.support, (0 : ℤ) ≤ ℓ x := by
      intro x hx; rw [natCast_def, coeff_single] at hx
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx), map_zero]
    have htot := support_mul_lower_bound ℓ hprod1 hnat g hg
    have hni : (1 : ℤ) ≤ ((n - i : ℕ) : ℤ) := by omega
    have hsum_eq : (i : ℤ) + ((n - i : ℕ) : ℤ) = (n : ℤ) := by omega
    refine le_trans ?_ htot
    calc
      (n : ℤ) * m + 1 = ((i : ℤ) + ((n - i : ℕ) : ℤ)) * m + 1 := by rw [hsum_eq]
      _ ≤ (i : ℤ) * m + ((n - i : ℕ) : ℤ) * m + ((n - i : ℕ) : ℤ) := by linarith
      _ = (i : ℤ) * m + ((n - i : ℕ) : ℤ) * (m + 1) + 0 := by ring
  let lower : AddMonoidAlgebra R M :=
    ∑ k ∈ Finset.range n, mapDomainRingHom R ℓ.nonnegHalfspace.subtype (P.coeff k) * f ^ k
  have hlower_bound : ∀ g ∈ lower.coeff.support, (n : ℤ) * m + 1 ≤ ℓ g := by
    refine support_sum_lower_bound ℓ (Finset.range n) _ fun k hk g hg ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha_nonneg : ∀ x ∈
        (mapDomainRingHom R ℓ.nonnegHalfspace.subtype (P.coeff k)).coeff.support, 0 ≤ ℓ x :=
      fun x hx ↦ (mem_range_mapDomainRingHom_subtype_iff ℓ.nonnegHalfspace _).mp
        ⟨P.coeff k, rfl⟩ hx
    have htot := support_mul_lower_bound ℓ ha_nonneg (support_pow_lower_bound ℓ hm_le_all k) g hg
    exact le_trans (by nlinarith) htot
  have heq : (lower + cross) + fMin ^ n = 0 := by
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree, map_one, one_mul]
      at hPeval
    change lower + f ^ n = 0 at hPeval; rwa [hpow_split, ← add_assoc] at hPeval
  have hrest_zero : (lower + cross).coeff z = 0 := by
    by_contra hnz
    have hgt := support_add_lower_bound ℓ hlower_bound hcross_bound z
      (Finsupp.mem_support_iff.mpr hnz)
    omega
  have h0 := congrArg (fun x : AddMonoidAlgebra R M ↦ x.coeff z) heq
  rw [coeff_add, coeff_zero, add_apply, zero_apply, hrest_zero, zero_add] at h0
  exact (Finsupp.mem_support_iff.mp hz_mem) h0

/-- If `f : AddMonoidAlgebra R M` is integral over `R[ℓ.nonnegHalfspace]`, then `f` lies in the
range of `AddMonoidAlgebra.mapDomainRingHom R ℓ.nonnegHalfspace.subtype`. -/
theorem mem_range_nonnegHalfspace_of_isIntegralElem (ℓ : M →+ ℤ) {f : AddMonoidAlgebra R M}
    (hf : (mapDomainRingHom R ℓ.nonnegHalfspace.subtype).IsIntegralElem f) :
    f ∈ (mapDomainRingHom R ℓ.nonnegHalfspace.subtype).range :=
  (mem_range_mapDomainRingHom_subtype_iff ℓ.nonnegHalfspace f).mpr
    fun g hg ↦ nonneg_of_mem_support_of_isIntegralElem_nonnegHalfspace ℓ hf g hg

/-- An element `f : AddMonoidAlgebra R M` is integral over `R[ℓ.nonnegHalfspace]` if and only if
its monomial support is contained in `ℓ.nonnegHalfspace`. -/
theorem isIntegralElem_nonnegHalfspace_iff_support_subset (ℓ : M →+ ℤ)
    (f : AddMonoidAlgebra R M) :
    (mapDomainRingHom R ℓ.nonnegHalfspace.subtype).IsIntegralElem f ↔
      (f.coeff.support : Set M) ⊆ ℓ.nonnegHalfspace := by
  refine ⟨fun hf g hg ↦ nonneg_of_mem_support_of_isIntegralElem_nonnegHalfspace ℓ hf g hg,
    fun hf ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (mem_range_mapDomainRingHom_subtype_iff ℓ.nonnegHalfspace f).mpr hf
  exact RingHom.isIntegralElem_map _

/-- An element `f : AddMonoidAlgebra R M` is integral over `R[ℓ.nonnegHalfspace]` if and only if
`f` belongs to `(mapDomainRingHom R ℓ.nonnegHalfspace.subtype).range`. -/
theorem isIntegralElem_nonnegHalfspace_iff_mem_range (ℓ : M →+ ℤ) (f : AddMonoidAlgebra R M) :
    (mapDomainRingHom R ℓ.nonnegHalfspace.subtype).IsIntegralElem f ↔
      f ∈ (mapDomainRingHom R ℓ.nonnegHalfspace.subtype).range := by
  rw [isIntegralElem_nonnegHalfspace_iff_support_subset, mem_range_mapDomainRingHom_subtype_iff]

end HalfspaceIntegrality

section TorsionFreeGroupAlgebra

private def intProdPiFinAddEquiv (d : ℕ) : (ℤ × (Fin d → ℤ)) ≃+ (Fin (d + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by simp
  right_inv v := Fin.cons_self_tail v
  map_add' p q := by ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma isIntegrallyClosed_addMonoidAlgebra_int (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsIntegrallyClosed (AddMonoidAlgebra R ℤ) := by
  have hpow : Submonoid.powers (Polynomial.X : R[X]) ≤ R[X]⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n Polynomial.X_ne_zero)
  exact isIntegrallyClosed_of_isLocalization (LaurentPolynomial R)
    (Submonoid.powers (Polynomial.X : R[X])) hpow

private lemma isIntegrallyClosed_addMonoidAlgebra_pi_int (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ d : ℕ, IsIntegrallyClosed (AddMonoidAlgebra R (Fin d → ℤ))
  | 0 => IsIntegrallyClosed.of_equiv (uniqueRingEquiv (R := R) (Fin 0 → ℤ)).symm
  | d + 1 => by
    let _ := isIntegrallyClosed_addMonoidAlgebra_pi_int R d
    let _ := isIntegrallyClosed_addMonoidAlgebra_int (AddMonoidAlgebra R (Fin d → ℤ))
    let e : AddMonoidAlgebra (AddMonoidAlgebra R (Fin d → ℤ)) ℤ ≃+*
        AddMonoidAlgebra R (Fin (d + 1) → ℤ) :=
      (curryRingEquiv (R := R) (M := ℤ) (N := Fin d → ℤ)).symm.trans
        (mapDomainRingEquiv R (intProdPiFinAddEquiv d))
    exact IsIntegrallyClosed.of_equiv e

private lemma monic_X_pow_add_sum_range {A : Type*} [CommRing A] [Nontrivial A] (n : ℕ)
    (c : ℕ → A) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.X ^ k).Monic := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine (monic_X_pow n).add_of_left (lt_of_le_of_lt (degree_sum_le _ _) ?_)
    rw [Finset.sup_lt_iff (by rw [degree_X_pow]; exact WithBot.bot_lt_coe n)]
    exact fun k hk ↦ (degree_C_mul_X_pow_le k _).trans_lt
      ((WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)).trans_eq (degree_X_pow n).symm)

private lemma eval₂_X_pow_add_sum_range {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (b : B) (n : ℕ) (c : ℕ → A) :
    eval₂ φ b (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.X ^ k) =
      b ^ n + ∑ k ∈ Finset.range n, φ (c k) * b ^ k := by
  rw [eval₂_add, eval₂_X_pow, ← coe_eval₂RingHom, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow]

private lemma sum_clear_denom {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K)
    (z : K) (p q : A) (hz : z * φ q = φ p) (n : ℕ) (c : ℕ → A) :
    ∑ k ∈ Finset.range n, φ (c k) * z ^ k * (φ q) ^ n =
      φ (∑ k ∈ Finset.range n, c k * q ^ (n - k) * p ^ k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hqn : (φ q) ^ n = (φ q) ^ k * (φ q) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hk).le]
  calc
    φ (c k) * z ^ k * (φ q) ^ n = φ (c k) * (z * φ q) ^ k * (φ q) ^ (n - k) := by
      rw [hqn, mul_pow]; ring
    _ = φ (c k * q ^ (n - k) * p ^ k) := by simp only [hz, map_mul, map_pow]; ring

/-- **Integral closedness of torsion-free abelian group algebras**: if `R` is an integrally closed
integral domain and `G` is a torsion-free additive commutative group (`HasUniqueDiv G`), then
`AddMonoidAlgebra R G` is integrally closed. -/
theorem isIntegrallyClosed_of_hasUniqueDiv (R G : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [AddCommGroup G] [HasUniqueDiv G] :
    IsIntegrallyClosed (AddMonoidAlgebra R G) := by
  classical
  let A := AddMonoidAlgebra R G
  let K := FractionRing A
  rw [isIntegrallyClosed_iff K]
  intro z ⟨P, hPmonic, hPeval⟩
  obtain ⟨⟨p, q, hq⟩, hz_spec⟩ := IsLocalization.surj A⁰ z
  have hq_ne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  let n : ℕ := P.natDegree
  have hclear : (∑ k ∈ Finset.range n, P.coeff k * q ^ (n - k) * p ^ k) + p ^ n = 0 := by
    apply IsFractionRing.injective A K
    have hmul_zero : (eval₂ (algebraMap A K) z P) * (algebraMap A K q) ^ n = 0 := by
      rw [hPeval, zero_mul]
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree, map_one, one_mul,
      add_mul, Finset.sum_mul, sum_clear_denom (algebraMap A K) z p q hz_spec n P.coeff,
      ← mul_pow, hz_spec, ← map_pow, ← map_add] at hmul_zero
    simpa only [map_zero] using hmul_zero
  let T₀ : Finset G :=
    p.coeff.support ∪ q.coeff.support ∪
      (Finset.range n).biUnion fun k ↦ (P.coeff k).coeff.support
  let N₀ : AddSubgroup G := AddSubgroup.closure (T₀ : Set G)
  have hN₀_fg : AddGroup.FG N₀ := (AddSubgroup.fg_iff N₀).mpr ⟨T₀, rfl, T₀.finite_toSet⟩
  have hN₀_div : HasUniqueDiv N₀ :=
    Function.Injective.hasUniqueDiv N₀.subtype N₀.subtype_injective
  let eN₀ : N₀ ≃+ (Fin (Module.finrank ℤ N₀) → ℤ) :=
    (Module.finBasis ℤ N₀).equivFun.toAddEquiv
  let A₀ := AddMonoidAlgebra R N₀
  have hA₀_ic : IsIntegrallyClosed A₀ :=
    let _ := isIntegrallyClosed_addMonoidAlgebra_pi_int R (Module.finrank ℤ N₀)
    IsIntegrallyClosed.of_equiv (mapDomainRingEquiv R eN₀.symm)
  let ι : A₀ →+* A := mapDomainRingHom R N₀.subtype
  have hsub_range : ∀ {u : A}, (u.coeff.support : Set G) ⊆ (T₀ : Set G) →
      (u.coeff.support : Set G) ⊆ Set.range N₀.subtype :=
    fun hu g hg ↦ ⟨⟨g, AddSubgroup.subset_closure (hu hg)⟩, rfl⟩
  let p₀ : A₀ := comapDomain N₀.subtype N₀.subtype_injective p
  let q₀ : A₀ := comapDomain N₀.subtype N₀.subtype_injective q
  let c₀ : ℕ → A₀ := fun k ↦
    if k < n then comapDomain N₀.subtype N₀.subtype_injective (P.coeff k) else 0
  have hp₀ : ι p₀ = p := mapDomain_comapDomain
    (hsub_range (Finset.coe_subset.mpr
      (Finset.subset_union_left.trans Finset.subset_union_left))) N₀.subtype_injective
  have hq₀ : ι q₀ = q := mapDomain_comapDomain
    (hsub_range (Finset.coe_subset.mpr
      (Finset.subset_union_right.trans Finset.subset_union_left))) N₀.subtype_injective
  have hc₀ : ∀ k ∈ Finset.range n, ι (c₀ k) = P.coeff k := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    simp only [c₀, hk_lt, ↓reduceIte]
    exact mapDomain_comapDomain
      (hsub_range (Finset.coe_subset.mpr
        ((Finset.subset_biUnion_of_mem (fun j ↦ (P.coeff j).coeff.support) hk).trans
          Finset.subset_union_right))) N₀.subtype_injective
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hq_ne (by rw [← hq₀, h0, map_zero])
  have hclear₀ : (∑ k ∈ Finset.range n, c₀ k * q₀ ^ (n - k) * p₀ ^ k) + p₀ ^ n = 0 := by
    apply mapDomain_injective N₀.subtype_injective
    change ι _ = ι 0; rw [map_add, map_sum, map_pow, hp₀, map_zero]
    have hcongr : ∑ k ∈ Finset.range n, ι (c₀ k * q₀ ^ (n - k) * p₀ ^ k) =
        ∑ k ∈ Finset.range n, P.coeff k * q ^ (n - k) * p ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [map_mul, map_mul, map_pow, map_pow, hc₀ k hk, hq₀, hp₀]
    rw [hcongr, hclear]
  let K₀ := FractionRing A₀
  have hq₀_mem : q₀ ∈ A₀⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hq₀_ne
  let z₀ : K₀ := IsLocalization.mk' K₀ p₀ ⟨q₀, hq₀_mem⟩
  have hz₀_spec : z₀ * algebraMap A₀ K₀ q₀ = algebraMap A₀ K₀ p₀ :=
    IsLocalization.mk'_spec K₀ p₀ ⟨q₀, hq₀_mem⟩
  have hz₀_int : IsIntegral A₀ z₀ := by
    refine ⟨Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (c₀ k) * Polynomial.X ^ k,
      monic_X_pow_add_sum_range n c₀, ?_⟩
    have hqK₀_ne : (algebraMap A₀ K₀ q₀) ^ n ≠ 0 :=
      pow_ne_zero n fun h0 ↦ hq₀_ne
        (IsFractionRing.injective A₀ K₀ (by simpa only [map_zero] using h0))
    refine mul_right_cancel₀ hqK₀_ne ?_
    rw [zero_mul, eval₂_X_pow_add_sum_range, add_mul, Finset.sum_mul, ← mul_pow, hz₀_spec,
      ← map_pow]
    rw [sum_clear_denom (algebraMap A₀ K₀) z₀ p₀ q₀ hz₀_spec n c₀, ← map_add, add_comm,
      hclear₀, map_zero]
  obtain ⟨y₀, hy₀⟩ := (isIntegrallyClosed_iff K₀).mp hA₀_ic hz₀_int
  have hpq : ι y₀ * q = p := by
    rw [← hq₀, ← hp₀, ← map_mul]
    exact congrArg ι (IsFractionRing.injective A₀ K₀ (by rw [map_mul, hy₀, hz₀_spec]))
  refine ⟨ι y₀, ?_⟩
  have hqK_ne : algebraMap A K q ≠ 0 :=
    fun h0 ↦ hq_ne (IsFractionRing.injective A K (by simpa only [map_zero] using h0))
  exact mul_right_cancel₀ hqK_ne (by rw [← map_mul, hpq]; exact hz_spec.symm)

/-- Torsion-free additive commutative group algebras over integrally closed domains are integrally
closed. -/
instance instIsIntegrallyClosedOfAddCommGroup {R G : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [AddCommGroup G] [HasUniqueDiv G] :
    IsIntegrallyClosed (AddMonoidAlgebra R G) :=
  isIntegrallyClosed_of_hasUniqueDiv R G

end TorsionFreeGroupAlgebra

end AddMonoidAlgebra

namespace MonoidAlgebra

/-- **Integral closedness of torsion-free commutative group algebras**: if `R` is an integrally
closed integral domain and `G` is a commutative group satisfying `HasUniqueRoots G`, then
`MonoidAlgebra R G` is integrally closed. -/
@[to_additive existing]
theorem isIntegrallyClosed_of_hasUniqueRoots (R G : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommGroup G] [HasUniqueRoots G] :
    IsIntegrallyClosed (MonoidAlgebra R G) :=
  IsIntegrallyClosed.of_equiv (toAdditive R G).symm

/-- Torsion-free commutative group algebras over integrally closed domains are integrally closed. -/
@[to_additive existing]
instance instIsIntegrallyClosedOfCommGroup {R G : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommGroup G] [HasUniqueRoots G] :
    IsIntegrallyClosed (MonoidAlgebra R G) :=
  isIntegrallyClosed_of_hasUniqueRoots R G

end MonoidAlgebra

end HalfspaceAndGroupAlgebras

/-! ### Monomial Support Characterization of Integral Closure in `R[Gp(M)]` -/

section GrothendieckIntegralClosure

namespace AddMonoidAlgebra

/-- Over any commutative ring `R` and additive commutative monoid `M`, every element of
`AddMonoidAlgebra R (GrothendieckAddGroup M)` supported on `AddCommMonoid.normalization M` is
integral over `AddMonoidAlgebra R M`. -/
theorem isIntegralElem_grothendieckOf_of_support_subset_normalization {R M : Type*} [CommRing R]
    [AddCommMonoid M] {f : AddMonoidAlgebra R (GrothendieckAddGroup M)}
    (hf : (f.coeff.support : Set (GrothendieckAddGroup M)) ⊆ AddCommMonoid.normalization M) :
    (mapDomainRingHom R (GrothendieckAddGroup.of (M := M))).IsIntegralElem f := by
  classical
  induction f using AddMonoidAlgebra.induction with
  | zero => exact RingHom.isIntegralElem_zero _
  | single_add g r x hg hr ih =>
    have hg_mem : g ∈ AddCommMonoid.normalization M := by
      refine hf (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ?_))
      rw [coeff_add, coeff_single, add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hg, add_zero]
      exact hr
    have hx_sub : (x.coeff.support : Set (GrothendieckAddGroup M)) ⊆
        AddCommMonoid.normalization M := fun y hy ↦ by
      have hy_ne : y ≠ g := fun h ↦ hg (h ▸ hy)
      refine hf (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ?_))
      rw [coeff_add, coeff_single, add_apply, Finsupp.single_eq_of_ne hy_ne, zero_add]
      exact Finsupp.mem_support_iff.mp hy
    exact ((GrothendieckAddGroup.of (M := M)).isIntegralElem_mapDomainRingHom_single hg_mem r).add
      _ (ih hx_sub)

section DomainCancelTorsionFree

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M]

/-- **Monomial support characterization of integral closure in the Grothendieck group algebra**:
for an integral domain `R` and cancellative torsion-free additive commutative monoid `M`, an
element `f : AddMonoidAlgebra R (GrothendieckAddGroup M)` is integral over `AddMonoidAlgebra R M`
if and only if its monomial support is contained in `AddCommMonoid.normalization M`. -/
theorem isIntegralElem_grothendieckOf_iff_support_subset_normalization
    (f : AddMonoidAlgebra R (GrothendieckAddGroup M)) :
    (mapDomainRingHom R (GrothendieckAddGroup.of (M := M))).IsIntegralElem f ↔
      (f.coeff.support : Set (GrothendieckAddGroup M)) ⊆ AddCommMonoid.normalization M := by
  refine ⟨fun ⟨P, hPmonic, hPeval⟩ ↦ ?_,
    isIntegralElem_grothendieckOf_of_support_subset_normalization⟩
  classical
  let n : ℕ := P.natDegree
  let S₀ : Finset M := (Finset.range n).biUnion fun k ↦ (P.coeff k).coeff.support
  let T₀ : Finset (GrothendieckAddGroup M) :=
    S₀.image (GrothendieckAddGroup.of (M := M)) ∪ f.coeff.support
  let N₀ : AddSubgroup (GrothendieckAddGroup M) := AddSubgroup.closure (T₀ : Set _)
  have hN₀_fg : AddGroup.FG N₀ := (AddSubgroup.fg_iff N₀).mpr ⟨T₀, rfl, T₀.finite_toSet⟩
  have hN₀_div : HasUniqueDiv N₀ :=
    Function.Injective.hasUniqueDiv N₀.subtype N₀.subtype_injective
  let σ : S₀ → N₀ := fun s ↦
    ⟨GrothendieckAddGroup.of s.val, AddSubgroup.subset_closure
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.property))⟩
  let P₀ : AddSubmonoid N₀ := AddSubmonoid.closure (Set.range σ)
  have hP₀_fg : P₀.FG := (AddSubmonoid.fg_iff P₀).mpr ⟨Set.range σ, rfl, Set.finite_range σ⟩
  let jP₀ : P₀ →+ GrothendieckAddGroup M := N₀.subtype.comp P₀.subtype
  have hjP₀_inj : Injective jP₀ := N₀.subtype_injective.comp P₀.subtype_injective
  let f₀ : AddMonoidAlgebra R N₀ := comapDomain N₀.subtype N₀.subtype_injective f
  have hf₀_map : mapDomain N₀.subtype f₀ = f :=
    mapDomain_comapDomain
      (fun g hg ↦ ⟨⟨g, AddSubgroup.subset_closure (Finset.mem_union_right _ hg)⟩, rfl⟩)
      N₀.subtype_injective
  let b₀ : ℕ → AddMonoidAlgebra R P₀ := fun k ↦
    if k < n then
      comapDomain jP₀ hjP₀_inj (mapDomainRingHom R (GrothendieckAddGroup.of (M := M)) (P.coeff k))
    else 0
  have hb₀_map : ∀ k ∈ Finset.range n,
      mapDomain N₀.subtype (mapDomain P₀.subtype (b₀ k)) =
        mapDomainRingHom R (GrothendieckAddGroup.of (M := M)) (P.coeff k) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    simp only [b₀, hk_lt, ↓reduceIte, mapDomain_mapDomain]
    refine mapDomain_comapDomain (fun g hg ↦ ?_) hjP₀_inj
    rw [mapDomainRingHom_apply, coeff_mapDomain] at hg
    obtain ⟨m, hm_supp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
    have hm_S₀ : m ∈ S₀ := Finset.mem_biUnion.mpr ⟨k, hk, hm_supp⟩
    exact ⟨⟨σ ⟨m, hm_S₀⟩, AddSubmonoid.subset_closure ⟨⟨m, hm_S₀⟩, rfl⟩⟩, rfl⟩
  have hf₀_int : (mapDomainRingHom R P₀.subtype).IsIntegralElem f₀ := by
    refine ⟨Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (b₀ k) * Polynomial.X ^ k,
      monic_X_pow_add_sum_range n b₀, ?_⟩
    apply mapDomain_injective (R := R) N₀.subtype_injective
    rw [mapDomain_zero, ← mapDomainRingHom_apply, eval₂_X_pow_add_sum_range, map_add, map_pow,
      mapDomainRingHom_apply, hf₀_map, map_sum]
    have hsum : ∑ k ∈ Finset.range n,
        mapDomainRingHom R N₀.subtype (mapDomainRingHom R P₀.subtype (b₀ k) * f₀ ^ k) =
        ∑ k ∈ Finset.range n,
          mapDomainRingHom R (GrothendieckAddGroup.of (M := M)) (P.coeff k) * f ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [map_mul, map_pow, mapDomainRingHom_apply, hb₀_map k hk, hf₀_map]
    rw [hsum]
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree, map_one, one_mul,
      add_comm] at hPeval
    exact hPeval
  obtain ⟨r, ℓ, hℓ_sat⟩ := hP₀_fg.exists_eq_nonnegSubmonoid_nsmulSaturation
  have hf₀_sat : ∀ x ∈ f₀.coeff.support, x ∈ P₀.nsmulSaturation := fun x hx ↦ by
    rw [hℓ_sat, AddMonoidHom.mem_nonnegSubmonoid_iff]
    intro j
    have hP₀_le_j : P₀ ≤ (ℓ j).nonnegHalfspace := fun y hy ↦ by
      have hy_sat : y ∈ P₀.nsmulSaturation := P₀.le_nsmulSaturation hy
      rw [hℓ_sat, AddMonoidHom.mem_nonnegSubmonoid_iff] at hy_sat; exact hy_sat j
    have hsub_comp :
        P₀.subtype = (ℓ j).nonnegHalfspace.subtype.comp (AddSubmonoid.inclusion hP₀_le_j) := rfl
    have hf₀_int_j : (mapDomainRingHom R (ℓ j).nonnegHalfspace.subtype).IsIntegralElem f₀ := by
      obtain ⟨Q, hQmonic, hQeval⟩ := hf₀_int
      rw [hsub_comp, mapDomainRingHom_comp] at hQeval
      exact ⟨Q.map (mapDomainRingHom R (AddSubmonoid.inclusion hP₀_le_j)),
        hQmonic.map _, by rwa [eval₂_map]⟩
    exact nonneg_of_mem_support_of_isIntegralElem_nonnegHalfspace (ℓ j) hf₀_int_j x hx
  have hP₀_le_mrange : P₀.map N₀.subtype ≤
      AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) := by
    rw [AddSubmonoid.map_le_iff_le_comap]
    exact AddSubmonoid.closure_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ ⟨s.val, rfl⟩
  intro g hg
  have hg_N₀ : g ∈ N₀ := AddSubgroup.subset_closure (Finset.mem_union_right _ hg)
  have hg_f₀ : (⟨g, hg_N₀⟩ : N₀) ∈ f₀.coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_comapDomain, Finsupp.comapDomain_apply]
    exact Finsupp.mem_support_iff.mp hg
  obtain ⟨m, hm_pos, hm_mem⟩ := AddSubmonoid.mem_nsmulSaturation.mp (hf₀_sat ⟨g, hg_N₀⟩ hg_f₀)
  exact AddCommMonoid.mem_normalization_iff.mpr
    ⟨m, hm_pos, hP₀_le_mrange ⟨m • (⟨g, hg_N₀⟩ : N₀), hm_mem, rfl⟩⟩

/-- Equivalent subring-range form of
`AddMonoidAlgebra.isIntegralElem_grothendieckOf_iff_support_subset_normalization`:
`f : AddMonoidAlgebra R (GrothendieckAddGroup M)` is integral over `AddMonoidAlgebra R M` if and
only if `f` lies in `(mapDomainRingHom R (AddCommMonoid.normalization M).subtype).range`. -/
theorem isIntegralElem_grothendieckOf_iff_mem_range_normalization
    (f : AddMonoidAlgebra R (GrothendieckAddGroup M)) :
    (mapDomainRingHom R (GrothendieckAddGroup.of (M := M))).IsIntegralElem f ↔
      f ∈ (mapDomainRingHom R (AddCommMonoid.normalization M).subtype).range := by
  rw [isIntegralElem_grothendieckOf_iff_support_subset_normalization,
    mem_range_mapDomainRingHom_subtype_iff]

end DomainCancelTorsionFree

end AddMonoidAlgebra

end GrothendieckIntegralClosure
