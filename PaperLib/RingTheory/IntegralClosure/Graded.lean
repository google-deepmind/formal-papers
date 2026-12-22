module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.GroupTheory.MonoidLocalization.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Graded Integral Closure, Monoid Algebra Coefficient Integrality, and Torsion Sharpness

This module establishes coefficientwise integrality in monoid algebras over cancellative
torsion-free monoids, deduces homogeneity of graded integral closures via the injective grading
coaction together with a homogeneous non-zero-divisor criterion for relative integral closedness,
and constructs a positive-characteristic `ℤ / 2ℤ`-graded counterexample demonstrating that
torsion-freeness of the grading monoid is essential.

## Main declarations

* `AddMonoidAlgebra.isIntegral_of_isIntegral_coeff`,
  `AddMonoidAlgebra.isIntegral_iff_isIntegral_coeff`,
  `MonoidAlgebra.isIntegral_of_isIntegral_coeff`,
  `MonoidAlgebra.isIntegral_iff_isIntegral_coeff`: coefficientwise characterization of integrality
  in monoid algebras over cancellative torsion-free commutative monoids.
* `GradedRing.coaction`, `GradedRing.coeff_coaction`, `GradedRing.coaction_injective`,
  `GradedAlgebra.coaction`, `GradedAlgebra.coaction_injective`: the injective grading coaction
  `B →+* AddMonoidAlgebra B M` sending `b` to `∑ m, proj ℬ m b · e^m`.
* `GradedRing.isIntegral_proj_of_isHomogeneous`, `GradedRing.isHomogeneous_integralClosure_subring`,
  `GradedRing.isHomogeneous_toSubring_integralClosure`,
  `GradedRing.isHomogeneous_integralClosure_of_linearOrder`,
  `GradedRing.isHomogeneous_integralClosure_int`, `GradedRing.isHomogeneous_integralClosure_nat`,
  `GradedAlgebra.isHomogeneous_bot`, `GradedAlgebra.isIntegral_proj_of_isHomogeneous`,
  `GradedAlgebra.isHomogeneous_integralClosure_subalgebra`, `GradedAlgebra.isIntegral_proj`,
  `GradedAlgebra.isHomogeneous_integralClosure`: homogeneity of graded integral closures.
* `GradedRing.homogeneousNonZeroDivisors`,
  `GradedRing.isIntegrallyClosedIn_homogeneousLocalization_iff`,
  `GradedRing.exists_mem_homogeneousNonZeroDivisors_mvPolynomial`,
  `GradedRing.exists_notMem_homogeneousNonZeroDivisors_mvPolynomial`: homogeneous non-zero-divisors
  and the homogeneous fraction divisibility criterion for relative integral closedness.
* `GradedAlgebra.zmodTwoWeight`, `GradedAlgebra.zmodTwoPolyGrading`,
  `GradedAlgebra.zmodTwoTorsionIdeal`, `GradedAlgebra.ZModTwoTorsionQuotient`,
  `GradedAlgebra.zmodTwoQuotientX`, `GradedAlgebra.zmodTwoQuotientY`,
  `GradedAlgebra.zmodTwoNilpotent`, `GradedAlgebra.isIntegral_zmodTwoNilpotent`,
  `GradedAlgebra.proj_zero_zmodTwoNilpotent`,
  `GradedAlgebra.not_isIntegral_proj_zero_zmodTwoNilpotent`,
  `GradedAlgebra.not_isHomogeneous_integralClosure_zmodTwoTorsionQuotient`: `ℤ / 2ℤ`-graded
  `𝔽₂`-algebra `𝔽₂[X, Y] / (X² + Y²)` witnessing sharpness of torsion-freeness.
-/

public section

open DirectSum
open scoped AlgebraMonoidAlgebra

/-! ### Coefficientwise integrality in monoid algebras -/

namespace AddMonoidAlgebra
section CoeffIntegrality

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If every coefficient of `f : AddMonoidAlgebra S M` is integral over `R`, then `f` is integral
over `AddMonoidAlgebra R M`. -/
theorem isIntegral_of_isIntegral_coeff {M : Type*} [AddCommMonoid M]
    {f : AddMonoidAlgebra S M} (hf : ∀ m : M, IsIntegral R (f.coeff m)) :
    IsIntegral (AddMonoidAlgebra R M) f := by
  classical
  rw [← f.sum_coeff_single, Finsupp.sum]
  refine IsIntegral.sum _ fun m _ ↦ ?_
  have hsingle : single m (f.coeff m) = single (0 : M) (f.coeff m) * single m (1 : S) := by
    rw [single_mul_single, zero_add, mul_one]
  rw [hsingle]
  have h0 : IsIntegral (AddMonoidAlgebra R M) (single (0 : M) (f.coeff m)) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hf m
    refine ⟨p.map (singleZeroRingHom (R := R) (M := M)),
      hp_monic.map (singleZeroRingHom (R := R) (M := M)), ?_⟩
    have hcomp :
        (algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)).comp singleZeroRingHom =
          (singleZeroRingHom (R := S) (M := M)).comp (algebraMap R S) := by ext r; simp
    rw [Polynomial.eval₂_map, hcomp]
    change Polynomial.eval₂ ((singleZeroRingHom (R := S) (M := M)).comp (algebraMap R S))
      (singleZeroRingHom (f.coeff m)) p = 0
    rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
  have hm : IsIntegral (AddMonoidAlgebra R M) (single m (1 : S)) := by
    have heq : single m (1 : S) =
        algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra S M) (single m (1 : R)) := by simp
    exact heq ▸ isIntegral_algebraMap
  exact h0.mul hm

private lemma isIntegral_coeff_of_addMonoidHom_injective {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (φ : M →+ N) (hφ : Function.Injective φ)
    (hN : ∀ g : AddMonoidAlgebra S N,
      IsIntegral (AddMonoidAlgebra R N) g → ∀ n : N, IsIntegral R (g.coeff n))
    {f : AddMonoidAlgebra S M} (hf : IsIntegral (AddMonoidAlgebra R M) f) (m : M) :
    IsIntegral R (f.coeff m) := by
  have hmap : IsIntegral (AddMonoidAlgebra R N) (mapDomainRingHom S φ f) :=
    hf.map_of_comp_eq (mapDomainRingHom R φ) (mapDomainRingHom S φ)
      (mapRingHom_comp_mapDomainRingHom (algebraMap R S) φ)
  exact Finsupp.mapDomain_apply_of_injective hφ f.coeff m ▸ hN _ hmap (φ m)

private lemma finsupp_natCast_injective (r : ℕ) :
    Function.Injective (Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom :
      (Fin r →₀ ℕ) →+ (Fin r →₀ ℤ)) :=
  fun _ _ h ↦ Finsupp.mapRange_injective Int.ofNatHom.toAddMonoidHom rfl Int.ofNat_injective h

private lemma mapDomainRingHom_comapDomain_finsupp_nat {T : Type*} [CommRing T] {r : ℕ}
    (x : AddMonoidAlgebra T (Fin r →₀ ℤ)) (hx : ∀ v ∈ x.coeff.support, ∀ i : Fin r, 0 ≤ v i) :
    mapDomainRingHom T (Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom)
      (comapDomain (Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom)
        (finsupp_natCast_injective r) x) = x := by
  change mapDomain (Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom) _ = x
  refine mapDomain_comapDomain (fun v hv ↦ ⟨v.mapRange Int.toNat rfl, ?_⟩)
    (finsupp_natCast_injective r)
  ext i; simp [Int.toNat_of_nonneg (hx v hv i)]

private lemma isIntegral_coeff_finsupp_int {r : ℕ} {f : AddMonoidAlgebra S (Fin r →₀ ℤ)}
    (hf : IsIntegral (AddMonoidAlgebra R (Fin r →₀ ℤ)) f) (m : Fin r →₀ ℤ) :
    IsIntegral R (f.coeff m) := by
  classical
  nontriviality S
  obtain ⟨P, hP_monic, hP_eval⟩ := hf
  let d := P.natDegree
  let suppAll : Finset (Fin r →₀ ℤ) :=
    insert m (f.coeff.support ∪ (Finset.range d).biUnion fun k ↦ (P.coeff k).coeff.support)
  let N : ℕ := suppAll.sup fun v ↦ Finset.univ.sup fun i : Fin r ↦ (v i).natAbs
  have hnonneg : ∀ v ∈ suppAll, ∀ i : Fin r, 0 ≤ (N : ℤ) + v i := fun v hv i ↦ by
    have h1 := Finset.le_sup (f := fun j : Fin r ↦ (v j).natAbs) (Finset.mem_univ i)
    have h2 := Finset.le_sup
      (f := fun w : Fin r →₀ ℤ ↦ Finset.univ.sup fun j : Fin r ↦ (w j).natAbs) hv
    have hle := h1.trans h2
    omega
  let ι : (Fin r →₀ ℕ) →+ (Fin r →₀ ℤ) :=
    Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom
  have hι : Function.Injective ι := finsupp_natCast_injective r
  let u : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin r ↦ N
  have hu_apply : ∀ i : Fin r, (ι u) i = (N : ℤ) := fun i ↦ by simp [ι, u]
  let f' : AddMonoidAlgebra S (Fin r →₀ ℤ) := single (ι u) 1 * f
  have hf'_supp : ∀ v ∈ f'.coeff.support, ∀ i : Fin r, 0 ≤ v i := fun v hv i ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset f 1 (ι u) hv)
    rw [_root_.add_apply, hu_apply]
    exact hnonneg w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)) i
  let f₀ : AddMonoidAlgebra S (Fin r →₀ ℕ) := comapDomain ι hι f'
  have hf₀ : mapDomainRingHom S ι f₀ = f' := mapDomainRingHom_comapDomain_finsupp_nat f' hf'_supp
  let g' : ℕ → AddMonoidAlgebra R (Fin r →₀ ℤ) := fun k ↦ single ((d - k) • ι u) 1 * P.coeff k
  have hg'_supp : ∀ k ∈ Finset.range d, ∀ v ∈ (g' k).coeff.support, ∀ i : Fin r, 0 ≤ v i := by
    intro k hk v hv i
    obtain ⟨w, hw, rfl⟩ :=
      Finset.mem_image.mp (support_coeff_single_mul_subset (P.coeff k) 1 ((d - k) • ι u) hv)
    have hdk : 1 ≤ d - k := by rw [Finset.mem_range] at hk; omega
    have hNw := hnonneg w
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hw⟩))) i
    have hle : (N : ℤ) ≤ ((d - k : ℕ) : ℤ) * (N : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left N hdk
    simp only [_root_.add_apply, _root_.smul_apply, hu_apply, nsmul_eq_mul]; omega
  let g₀ : ℕ → AddMonoidAlgebra R (Fin r →₀ ℕ) := fun k ↦ comapDomain ι hι (g' k)
  have hg₀ : ∀ k ∈ Finset.range d, mapDomainRingHom R ι (g₀ k) = g' k :=
    fun k hk ↦ mapDomainRingHom_comapDomain_finsupp_nat (g' k) (hg'_supp k hk)
  have hQ₀_monic :
      (Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (g₀ k) * Polynomial.X ^ k).Monic := by
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le k (g₀ k)).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  have hrel_S : f' ^ d + ∑ k ∈ Finset.range d,
      algebraMap (AddMonoidAlgebra R (Fin r →₀ ℤ)) (AddMonoidAlgebra S (Fin r →₀ ℤ)) (g' k) *
        f' ^ k = 0 := by
    have hmul : single (d • ι u) (1 : S) *
        P.eval₂ (algebraMap (AddMonoidAlgebra R (Fin r →₀ ℤ))
          (AddMonoidAlgebra S (Fin r →₀ ℤ))) f = 0 := by rw [hP_eval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
      map_one, one_mul, mul_add, Finset.mul_sum, add_comm] at hmul
    refine Eq.trans ?_ hmul; congr 1
    · dsimp only [f']; rw [mul_pow, single_pow, one_pow]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsingle_split : single (d • ι u) (1 : S) =
          single ((d - k) • ι u) (1 : S) * single (ι u) (1 : S) ^ k := by
        rw [single_pow, one_pow, single_mul_single, mul_one, ← add_nsmul,
          Nat.sub_add_cancel (Finset.mem_range.mp hk).le]
      have halg : algebraMap (AddMonoidAlgebra R (Fin r →₀ ℤ))
            (AddMonoidAlgebra S (Fin r →₀ ℤ)) (g' k) =
          single ((d - k) • ι u) (1 : S) *
            algebraMap (AddMonoidAlgebra R (Fin r →₀ ℤ))
              (AddMonoidAlgebra S (Fin r →₀ ℤ)) (P.coeff k) := by simp [g']
      rw [hsingle_split, halg]; dsimp only [f']; rw [mul_pow]; ring
  have hQ₀_eval :
      (Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (g₀ k) * Polynomial.X ^ k).eval₂
        (algebraMap (AddMonoidAlgebra R (Fin r →₀ ℕ))
          (AddMonoidAlgebra S (Fin r →₀ ℕ))) f₀ = 0 := by
    apply mapDomain_injective hι
    change mapDomainRingHom S ι _ = mapDomainRingHom S ι 0
    rw [map_zero, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      map_add, map_pow, hf₀, map_sum]
    refine Eq.trans ?_ hrel_S; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, hf₀]
    congr 1; rw [← hg₀ k hk]
    exact DFunLike.congr_fun
      (mapRingHom_comp_mapDomainRingHom (algebraMap R S) ι).symm (g₀ k)
  let w : Fin r →₀ ℕ := (ι u + m).mapRange Int.toNat rfl
  have hw : ι w = ι u + m := by
    ext i; have hnn := hnonneg m (Finset.mem_insert_self _ _) i
    change ((ι u + m) i).toNat = (ι u + m) i
    rw [_root_.add_apply, hu_apply, Int.toNat_of_nonneg hnn]
  have heq : f₀.coeff w = f.coeff m := by
    have h1 : (mapDomainRingHom S ι f₀).coeff (ι w) = f₀.coeff w :=
      Finsupp.mapDomain_apply_of_injective hι f₀.coeff w
    rw [← h1, hf₀, hw]; simp [f']
  exact heq ▸ MvPolynomial.isIntegral_iff_isIntegral_coeff.mp ⟨_, hQ₀_monic, hQ₀_eval⟩ w

/-- Let `R → S` be a homomorphism of commutative rings and let `M` be a cancellative torsion-free
additive commutative monoid. An element `f : AddMonoidAlgebra S M` is integral over
`AddMonoidAlgebra R M` if and only if every coefficient `f.coeff m` (`m : M`) is integral over
`R`. -/
theorem isIntegral_iff_isIntegral_coeff {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    [Module.IsTorsionFree ℕ M] {f : AddMonoidAlgebra S M} :
    IsIntegral (AddMonoidAlgebra R M) f ↔ ∀ m : M, IsIntegral R (f.coeff m) := by
  refine ⟨fun hf m ↦ ?_, isIntegral_of_isIntegral_coeff⟩
  classical
  obtain ⟨P, hP_monic, hP_eval⟩ := hf
  let S_M : Finset M :=
    insert m (f.coeff.support ∪ P.support.biUnion fun k ↦ (P.coeff k).coeff.support)
  let M₀ : AddSubmonoid M := AddSubmonoid.closure (S_M : Set M)
  have hM₀_inj : Function.Injective M₀.subtype := Subtype.val_injective
  have hf_supp : (f.coeff.support : Set M) ⊆ Set.range M₀.subtype := fun x hx ↦
    ⟨⟨x, AddSubmonoid.subset_closure (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))⟩, rfl⟩
  let f₀ : AddMonoidAlgebra S M₀ := comapDomain M₀.subtype hM₀_inj f
  have hf₀ : mapDomainRingHom S M₀.subtype f₀ = f := mapDomain_comapDomain hf_supp hM₀_inj
  have hP_lifts : P ∈ Polynomial.lifts (mapDomainRingHom R M₀.subtype) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro k
    by_cases hk : k ∈ P.support
    · refine ⟨comapDomain M₀.subtype hM₀_inj (P.coeff k), ?_⟩
      refine mapDomain_comapDomain (fun x hx ↦ ⟨⟨x, AddSubmonoid.subset_closure ?_⟩, rfl⟩) hM₀_inj
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hx⟩))
    · rw [Polynomial.notMem_support_iff.mp hk]; exact ⟨0, map_zero _⟩
  obtain ⟨P₀, hP₀_map, -, hP₀_monic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hP_lifts hP_monic
  have hP₀_eval :
      P₀.eval₂ (algebraMap (AddMonoidAlgebra R M₀) (AddMonoidAlgebra S M₀)) f₀ = 0 := by
    apply mapDomain_injective hM₀_inj
    change mapDomainRingHom S M₀.subtype _ = mapDomainRingHom S M₀.subtype 0
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomm : (mapDomainRingHom S M₀.subtype).comp
          (algebraMap (AddMonoidAlgebra R M₀) (AddMonoidAlgebra S M₀)) =
        (algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)).comp
          (mapDomainRingHom R M₀.subtype) :=
      (mapRingHom_comp_mapDomainRingHom (algebraMap R S) M₀.subtype).symm
    rw [hcomm, hf₀, ← Polynomial.eval₂_map, hP₀_map, hP_eval]
  have hM_div : HasUniqueDiv M := Module.isTorsionFree_nat_iff_hasUniqueDiv.mp inferInstance
  have hM₀_div : HasUniqueDiv M₀ :=
    { nsmul_right_injective n hn x y hxy :=
        Subtype.ext (nsmul_right_injective hn (congrArg Subtype.val hxy)) }
  let G₀ := Algebra.GrothendieckAddGroup M₀
  let b := Module.finBasis ℤ G₀
  let ψ : M₀ →+ (Fin (Module.finrank ℤ G₀) →₀ ℤ) :=
    b.repr.toAddMonoidHom.comp (Algebra.GrothendieckAddGroup.of (M := M₀))
  have hψ : Function.Injective ψ := b.repr.injective.comp Algebra.GrothendieckAddGroup.of_injective
  have hm_mem : m ∈ M₀ := AddSubmonoid.subset_closure (Finset.mem_insert_self _ _)
  have hcoeff₀ : IsIntegral R (f₀.coeff ⟨m, hm_mem⟩) :=
    isIntegral_coeff_of_addMonoidHom_injective ψ hψ
      (fun _ hg n ↦ isIntegral_coeff_finsupp_int hg n) ⟨P₀, hP₀_monic, hP₀_eval⟩ ⟨m, hm_mem⟩
  have h1 := Finsupp.mapDomain_apply_of_injective hM₀_inj f₀.coeff ⟨m, hm_mem⟩
  exact (congrArg (fun z : AddMonoidAlgebra S M ↦ z.coeff m) hf₀ ▸ h1).symm ▸ hcoeff₀

end CoeffIntegrality
end AddMonoidAlgebra

namespace MonoidAlgebra
section CoeffIntegrality

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If every coefficient of `f : MonoidAlgebra S M` is integral over `R`, then `f` is integral over
`MonoidAlgebra R M`. -/
theorem isIntegral_of_isIntegral_coeff {M : Type*} [CommMonoid M]
    {f : MonoidAlgebra S M} (hf : ∀ m : M, IsIntegral R (f.coeff m)) :
    IsIntegral (MonoidAlgebra R M) f := by
  have hadd : IsIntegral (AddMonoidAlgebra R (Additive M)) (toAdditive S M f) := by
    refine AddMonoidAlgebra.isIntegral_of_isIntegral_coeff fun m ↦ ?_
    exact Finsupp.mapDomain_apply_of_injective Additive.ofMul.injective f.coeff
      (Additive.toMul m) ▸ hf (Additive.toMul m)
  simpa using hadd.map_of_comp_eq (toAdditive R M).symm.toRingHom (toAdditive S M).symm.toRingHom
    (by ext r m <;> simp [toAdditive])

/-- Let `R → S` be a homomorphism of commutative rings and let `M` be a cancellative torsion-free
multiplicative commutative monoid (`[IsCancelMul M] [HasUniqueRoots M]`). An element
`f : MonoidAlgebra S M` is integral over `MonoidAlgebra R M` if and only if every coefficient
`f.coeff m` (`m : M`) is integral over `R`. -/
theorem isIntegral_iff_isIntegral_coeff {M : Type*} [CommMonoid M] [IsCancelMul M]
    [HasUniqueRoots M] {f : MonoidAlgebra S M} :
    IsIntegral (MonoidAlgebra R M) f ↔ ∀ m : M, IsIntegral R (f.coeff m) := by
  refine ⟨fun hf m ↦ ?_, isIntegral_of_isIntegral_coeff⟩
  have hadd : IsIntegral (AddMonoidAlgebra R (Additive M)) (toAdditive S M f) :=
    hf.map_of_comp_eq (toAdditive R M).toRingHom (toAdditive S M).toRingHom
      (by ext r x <;> simp [toAdditive])
  exact Finsupp.mapDomain_apply_of_injective Additive.ofMul.injective f.coeff m ▸
    (AddMonoidAlgebra.isIntegral_iff_isIntegral_coeff (R := R) (S := S)
      (M := Additive M)).mp hadd (Additive.ofMul m)

end CoeffIntegrality
end MonoidAlgebra

/-! ### The grading coaction -/

namespace GradedRing
section Coaction

variable {M B σ : Type*} [DecidableEq M] [AddMonoid M] [Semiring B] [SetLike σ B]
  [AddSubmonoidClass σ B] (ℬ : M → σ) [GradedRing ℬ]

/-- The grading coaction ring homomorphism `B →+* AddMonoidAlgebra B M` sending `b` to
`∑ m, proj ℬ m b · e^m`. -/
noncomputable def coaction : B →+* AddMonoidAlgebra B M where
  toFun b := DirectSum.toSemiring
    (fun m ↦ (AddMonoidAlgebra.singleAddHom m).comp (AddSubmonoidClass.subtype (ℬ m)))
    AddMonoidAlgebra.one_def.symm (fun _ _ ↦ by simp) (DirectSum.decompose ℬ b)
  map_one' := by rw [DirectSum.decompose_one]; exact map_one _
  map_mul' x y := by rw [DirectSum.decompose_mul]; exact map_mul _ _ _
  map_zero' := by simp
  map_add' := by simp

/-- Definitional unfolding of `GradedRing.coaction`. -/
theorem coaction_def (b : B) :
    coaction ℬ b = DirectSum.toSemiring
      (fun m ↦ (AddMonoidAlgebra.singleAddHom m).comp (AddSubmonoidClass.subtype (ℬ m)))
      AddMonoidAlgebra.one_def.symm (fun _ _ ↦ by simp) (DirectSum.decompose ℬ b) := (rfl)

/-- A homogeneous element `b ∈ ℬ m` is sent by `GradedRing.coaction ℬ` to `single m b`. -/
theorem coaction_of_mem {b : B} {m : M} (hb : b ∈ ℬ m) :
    coaction ℬ b = AddMonoidAlgebra.single m b := by
  simp only [coaction_def, DirectSum.decompose_of_mem ℬ hb]
  exact DirectSum.toSemiring_of
    (fun i ↦ (AddMonoidAlgebra.singleAddHom i).comp (AddSubmonoidClass.subtype (ℬ i)))
    _ _ m ⟨b, hb⟩

/-- The `m`-th coefficient of `GradedRing.coaction ℬ b` is `GradedRing.proj ℬ m b`. -/
@[simp, grind =]
theorem coeff_coaction (b : B) (m : M) : (coaction ℬ b).coeff m = proj ℬ m b := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous i b =>
    obtain ⟨b, hb⟩ := b
    rw [coaction_of_mem ℬ hb, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, proj_apply]
    split_ifs with h
    · subst h; exact (DirectSum.decompose_of_mem_same ℬ hb).symm
    · exact (DirectSum.decompose_of_mem_ne ℬ hb (Ne.symm h)).symm
  | add x y hx hy => simp [hx, hy]

/-- An element `b : B` satisfies `coaction ℬ b = single m b` if and only if `b ∈ ℬ m`. -/
theorem coaction_eq_single_iff {b : B} {m : M} :
    coaction ℬ b = AddMonoidAlgebra.single m b ↔ b ∈ ℬ m := by
  refine ⟨fun h ↦ ?_, coaction_of_mem ℬ⟩
  have hm := congrArg (fun x : AddMonoidAlgebra B M ↦ x.coeff m) h
  simp only [coeff_coaction, proj_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hm
  exact hm ▸ SetLike.coe_mem _

/-- The grading coaction `GradedRing.coaction ℬ : B →+* AddMonoidAlgebra B M` is injective. -/
theorem coaction_injective : Function.Injective (coaction ℬ) := fun x y hxy ↦
  (DirectSum.decompose ℬ).injective <| by
    ext m : 2
    simpa only [coeff_coaction, proj_apply] using
      congrArg (fun z : AddMonoidAlgebra B M ↦ z.coeff m) hxy

end Coaction
end GradedRing

namespace GradedAlgebra
section Coaction

variable {M R B : Type*} [DecidableEq M] [AddMonoid M] [CommSemiring R] [Semiring B]
  [Algebra R B] (ℬ : M → Submodule R B) [GradedAlgebra ℬ]

private lemma algebraMap_mem_gradeZero (r : R) : algebraMap R B r ∈ ℬ 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (ℬ 0).smul_mem r SetLike.GradedOne.one_mem

/-- The grading coaction `B →ₐ[R] AddMonoidAlgebra B M` of an internally `M`-graded `R`-algebra. -/
noncomputable def coaction : B →ₐ[R] AddMonoidAlgebra B M where
  __ := GradedRing.coaction ℬ
  commutes' r := by
    change GradedRing.coaction ℬ (algebraMap R B r) = algebraMap R (AddMonoidAlgebra B M) r
    rw [GradedRing.coaction_of_mem ℬ (algebraMap_mem_gradeZero ℬ r)]; rfl

/-- Definitional unfolding of `GradedAlgebra.coaction`. -/
theorem coaction_def :
    coaction ℬ =
      { GradedRing.coaction ℬ with
        commutes' := fun r ↦ by
          change GradedRing.coaction ℬ (algebraMap R B r) = algebraMap R (AddMonoidAlgebra B M) r
          rw [GradedRing.coaction_of_mem ℬ (algebraMap_mem_gradeZero ℬ r)]; rfl } := (rfl)

/-- The underlying ring homomorphism of `GradedAlgebra.coaction ℬ` is `GradedRing.coaction ℬ`. -/
theorem toRingHom_coaction : (coaction ℬ).toRingHom = GradedRing.coaction ℬ := (rfl)

/-- Coercing `GradedAlgebra.coaction ℬ` to a ring homomorphism yields `GradedRing.coaction ℬ`. -/
@[simp, grind =]
theorem coe_coaction_ringHom : (coaction ℬ : B →+* AddMonoidAlgebra B M) = GradedRing.coaction ℬ :=
  (rfl)

/-- Coercing `GradedAlgebra.coaction ℬ` to a function yields `GradedRing.coaction ℬ`. -/
@[simp, grind =] theorem coe_coaction : ⇑(coaction ℬ) = GradedRing.coaction ℬ := (rfl)

/-- The `R`-algebra grading coaction `GradedAlgebra.coaction ℬ` is injective. -/
theorem coaction_injective : Function.Injective (coaction ℬ) := GradedRing.coaction_injective ℬ

/-- In any internally `M`-graded `R`-algebra `B`, the image `(⊥ : Subalgebra R B)` of the base
semiring `R` is concentrated in degree `0` and is therefore a homogeneous `R`-subalgebra. -/
theorem isHomogeneous_bot : DirectSum.SetLike.IsHomogeneous ℬ (⊥ : Subalgebra R B) := by
  intro m b hb
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hb
  have hr0 : algebraMap R B r ∈ ℬ 0 := algebraMap_mem_gradeZero ℬ r
  by_cases hm : m = 0
  · subst hm; rw [DirectSum.decompose_of_mem_same ℬ hr0]; exact Algebra.mem_bot.mpr ⟨r, rfl⟩
  · rw [DirectSum.decompose_of_mem_ne ℬ hr0 (Ne.symm hm)]; exact Subalgebra.zero_mem _

end Coaction
end GradedAlgebra

/-! ### Homogeneity of graded integral closure -/

namespace GradedRing
section IntegralClosure

variable {M B σ : Type*} [DecidableEq M] [AddCommMonoid M] [CommRing B] [SetLike σ B]
  [AddSubmonoidClass σ B] (ℬ : M → σ) [GradedRing ℬ]

private noncomputable def coactionSubring {A : Subring B}
    (hA : DirectSum.SetLike.IsHomogeneous ℬ A) : A →+* AddMonoidAlgebra A M :=
  let toFun : A → AddMonoidAlgebra A M := fun a ↦
    .ofCoeff <| Finsupp.onFinset (coaction ℬ (a : B)).coeff.support
      (fun m ↦ ⟨(coaction ℬ (a : B)).coeff m, coeff_coaction ℬ (a : B) m ▸ hA m a.property⟩)
      (fun _ hm ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hm (Subtype.ext h0))
  have hcomp : ∀ a : A, AddMonoidAlgebra.mapRingHom M A.subtype (toFun a) = coaction ℬ (a : B) :=
    fun a ↦ by ext m; simp [toFun]
  have hinj : Function.Injective (AddMonoidAlgebra.mapRingHom M A.subtype) :=
    AddMonoidAlgebra.map_injective A.subtype.toAddMonoidHom Subtype.val_injective
  { toFun := toFun
    map_one' := hinj (by rw [hcomp, map_one]; exact map_one (coaction ℬ))
    map_mul' := fun x y ↦ hinj (by rw [hcomp, Subring.coe_mul, map_mul, map_mul, hcomp, hcomp])
    map_zero' := hinj (by rw [hcomp, map_zero]; exact map_zero (coaction ℬ))
    map_add' := fun x y ↦ hinj (by rw [hcomp, Subring.coe_add, map_add, map_add, hcomp, hcomp]) }

private lemma mapRingHom_coactionSubring {A : Subring B}
    (hA : DirectSum.SetLike.IsHomogeneous ℬ A) (a : A) :
    AddMonoidAlgebra.mapRingHom M A.subtype (coactionSubring ℬ hA a) = coaction ℬ (a : B) := by
  ext m; simp [coactionSubring]

/-- Let `B` be a commutative ring graded by a cancellative torsion-free commutative monoid `M`, and
let `A` be a homogeneous subring of `B`. If `x : B` is integral over `A`, then every homogeneous
projection `GradedRing.proj ℬ m x` (`m : M`) is integral over `A`. -/
theorem isIntegral_proj_of_isHomogeneous [IsCancelAdd M] [Module.IsTorsionFree ℕ M]
    {A : Subring B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) {x : B} (hx : IsIntegral A x)
    (m : M) : IsIntegral A (proj ℬ m x) := by
  have hcoact : IsIntegral (AddMonoidAlgebra A M) (coaction ℬ x) :=
    hx.map_of_comp_eq (coactionSubring ℬ hA) (coaction ℬ)
      (RingHom.ext fun a ↦ mapRingHom_coactionSubring ℬ hA a)
  have hcoeff := (AddMonoidAlgebra.isIntegral_iff_isIntegral_coeff (R := A) (S := B)
    (M := M)).mp hcoact m
  rwa [coeff_coaction] at hcoeff

/-- The integral closure `integralClosure A B` of a homogeneous subring `A` in a commutative ring
`B` graded by a cancellative torsion-free commutative monoid `M` is homogeneous. -/
theorem isHomogeneous_integralClosure_subring [IsCancelAdd M] [Module.IsTorsionFree ℕ M]
    {A : Subring B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    DirectSum.SetLike.IsHomogeneous ℬ (integralClosure A B) := fun m _ hx ↦
  (mem_integralClosure_iff A B).mpr
    (isIntegral_proj_of_isHomogeneous ℬ hA ((mem_integralClosure_iff A B).mp hx) m)

/-- The underlying subring `(integralClosure A B).toSubring` of the integral closure of a
homogeneous subring `A ⊆ B` is homogeneous whenever `M` is cancellative and torsion-free. -/
theorem isHomogeneous_toSubring_integralClosure [IsCancelAdd M] [Module.IsTorsionFree ℕ M]
    {A : Subring B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    DirectSum.SetLike.IsHomogeneous ℬ (integralClosure A B).toSubring :=
  isHomogeneous_integralClosure_subring ℬ hA

/-- For any commutative ring `B` graded by a linearly ordered cancellative commutative monoid `M`
and any homogeneous subring `A ⊆ B`, `integralClosure A B` is homogeneous. -/
theorem isHomogeneous_integralClosure_of_linearOrder [LinearOrder M] [IsOrderedCancelAddMonoid M]
    {A : Subring B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    DirectSum.SetLike.IsHomogeneous ℬ (integralClosure A B) :=
  isHomogeneous_integralClosure_subring ℬ hA

end IntegralClosure

section IntNatSpecializations

/-- In a `ℤ`-graded commutative ring `B`, the integral closure of any homogeneous subring `A ⊆ B`
is homogeneous. -/
theorem isHomogeneous_integralClosure_int {B σ : Type*} [CommRing B] [SetLike σ B]
    [AddSubmonoidClass σ B] (ℬ : ℤ → σ) [GradedRing ℬ] {A : Subring B}
    (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    DirectSum.SetLike.IsHomogeneous ℬ (integralClosure A B) :=
  isHomogeneous_integralClosure_subring ℬ hA

/-- In an `ℕ`-graded commutative ring `B`, the integral closure of any homogeneous subring `A ⊆ B`
is homogeneous. -/
theorem isHomogeneous_integralClosure_nat {B σ : Type*} [CommRing B] [SetLike σ B]
    [AddSubmonoidClass σ B] (ℬ : ℕ → σ) [GradedRing ℬ] {A : Subring B}
    (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    DirectSum.SetLike.IsHomogeneous ℬ (integralClosure A B) :=
  isHomogeneous_integralClosure_subring ℬ hA

end IntNatSpecializations
end GradedRing

namespace GradedAlgebra
section IntegralClosure

variable {M R B : Type*} [DecidableEq M] [AddCommMonoid M] [CommRing R] [CommRing B]
  [Algebra R B] (ℬ : M → Submodule R B) [GradedAlgebra ℬ]

/-- Let `B` be an `M`-graded commutative `R`-algebra over a cancellative torsion-free commutative
monoid `M`, and let `A` be a homogeneous `R`-subalgebra of `B`. If `x : B` is integral over `A`,
then every homogeneous projection `GradedAlgebra.proj ℬ m x` (`m : M`) is integral over `A`. -/
theorem isIntegral_proj_of_isHomogeneous [IsCancelAdd M] [Module.IsTorsionFree ℕ M]
    {A : Subalgebra R B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) {x : B} (hx : IsIntegral A x)
    (m : M) : IsIntegral A (proj ℬ m x) :=
  GradedRing.isIntegral_proj_of_isHomogeneous ℬ (A := A.toSubring) hA hx m

/-- For a homogeneous `R`-subalgebra `A` of an `M`-graded commutative `R`-algebra `B` with `M`
cancellative and torsion-free, `(integralClosure A B).restrictScalars R` is homogeneous. -/
theorem isHomogeneous_integralClosure_subalgebra [IsCancelAdd M] [Module.IsTorsionFree ℕ M]
    {A : Subalgebra R B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    DirectSum.SetLike.IsHomogeneous ℬ ((integralClosure A B).restrictScalars R) :=
  GradedRing.isHomogeneous_integralClosure_subring ℬ (A := A.toSubring) hA

/-- If `B` is an `M`-graded commutative `R`-algebra with `M` cancellative and torsion-free and
`x : B` is integral over `R`, then every `GradedAlgebra.proj ℬ m x` is integral over `R`. -/
theorem isIntegral_proj [IsCancelAdd M] [Module.IsTorsionFree ℕ M] {x : B}
    (hx : IsIntegral R x) (m : M) : IsIntegral R (proj ℬ m x) := by
  have hcoact : IsIntegral (AddMonoidAlgebra R M) (GradedRing.coaction ℬ x) :=
    hx.map_of_comp_eq AddMonoidAlgebra.singleZeroRingHom (GradedRing.coaction ℬ)
      (RingHom.ext fun r ↦ by
        change AddMonoidAlgebra.mapRingHom M (algebraMap R B) (AddMonoidAlgebra.single 0 r) =
          GradedRing.coaction ℬ (algebraMap R B r)
        rw [AddMonoidAlgebra.mapRingHom_single,
          GradedRing.coaction_of_mem ℬ (algebraMap_mem_gradeZero ℬ r)])
  have hcoeff := (AddMonoidAlgebra.isIntegral_iff_isIntegral_coeff (R := R) (S := B)
    (M := M)).mp hcoact m
  simpa only [GradedRing.coeff_coaction, GradedRing.proj_apply, proj_apply] using hcoeff

/-- In any `M`-graded commutative `R`-algebra `B` over a cancellative torsion-free commutative
monoid `M`, `integralClosure R B` is a homogeneous `R`-subalgebra. -/
theorem isHomogeneous_integralClosure [IsCancelAdd M] [Module.IsTorsionFree ℕ M] :
    DirectSum.SetLike.IsHomogeneous ℬ (integralClosure R B) := fun m _ hx ↦
  (mem_integralClosure_iff R B).mpr (isIntegral_proj ℬ ((mem_integralClosure_iff R B).mp hx) m)

end IntegralClosure
end GradedAlgebra

/-! ### Homogeneous non-zero-divisors and relative integral closedness -/

namespace GradedRing
section HomogeneousLocalization

variable {M B σ : Type*} [AddMonoid M] [Semiring B] [SetLike σ B] (ℬ : M → σ)
  [SetLike.GradedMonoid ℬ]

/-- The multiplicative submonoid `S_hom = homogeneousSubmonoid ℬ ⊓ nonZeroDivisors B` of
homogeneous non-zero-divisors of a graded semiring `B`. -/
def homogeneousNonZeroDivisors : Submonoid B := SetLike.homogeneousSubmonoid ℬ ⊓ nonZeroDivisors B

/-- Definitional unfolding of `GradedRing.homogeneousNonZeroDivisors`. -/
theorem homogeneousNonZeroDivisors_def :
    homogeneousNonZeroDivisors ℬ = SetLike.homogeneousSubmonoid ℬ ⊓ nonZeroDivisors B := (rfl)

/-- Membership characterization for `GradedRing.homogeneousNonZeroDivisors`. -/
@[simp, grind =]
theorem mem_homogeneousNonZeroDivisors_iff {x : B} :
    x ∈ homogeneousNonZeroDivisors ℬ ↔ SetLike.IsHomogeneousElem ℬ x ∧ x ∈ nonZeroDivisors B :=
  Iff.rfl

/-- Every homogeneous non-zero-divisor belongs to `SetLike.homogeneousSubmonoid ℬ`. -/
theorem homogeneousNonZeroDivisors_le_homogeneousSubmonoid :
    homogeneousNonZeroDivisors ℬ ≤ SetLike.homogeneousSubmonoid ℬ := inf_le_left

/-- Every homogeneous non-zero-divisor belongs to `nonZeroDivisors B`. -/
theorem homogeneousNonZeroDivisors_le_nonZeroDivisors :
    homogeneousNonZeroDivisors ℬ ≤ nonZeroDivisors B := inf_le_right

end HomogeneousLocalization

section LocalizationCriterion

variable {M B σ : Type*} [DecidableEq M] [AddCommMonoid M] [IsCancelAdd M]
  [Module.IsTorsionFree ℕ M] [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B] (ℬ : M → σ)
  [GradedRing ℬ]

/-- Let `B` be a commutative ring graded by a cancellative torsion-free commutative monoid `M`, and
let `L` be a localization of `B` at `GradedRing.homogeneousNonZeroDivisors ℬ`. Then `B` is
integrally closed in `L` if and only if for every `s : homogeneousNonZeroDivisors ℬ` and every
homogeneous `a : B` with `a / s ∈ L` integral over `B`, one has `(s : B) ∣ a` in `B`. -/
theorem isIntegrallyClosedIn_homogeneousLocalization_iff (L : Type*) [CommRing L] [Algebra B L]
    [IsLocalization (homogeneousNonZeroDivisors ℬ) L] :
    IsIntegrallyClosedIn B L ↔
      ∀ (s : homogeneousNonZeroDivisors ℬ) (a : B),
        SetLike.IsHomogeneousElem ℬ a → IsIntegral B (IsLocalization.mk' L a s) → (s : B) ∣ a := by
  have hinj : Function.Injective (algebraMap B L) :=
    IsLocalization.injective L (homogeneousNonZeroDivisors_le_nonZeroDivisors ℬ)
  refine ⟨fun h s a _ hint ↦ ?_, fun H ↦ isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {q} hq ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := (isIntegrallyClosedIn_iff.mp h).2 hint
    exact ⟨b, hinj (by rw [map_mul, hb, IsLocalization.mk'_spec'])⟩
  · let G := Algebra.GrothendieckAddGroup M
    let ιM : M →+ G := Algebra.GrothendieckAddGroup.of
    have hιM : Function.Injective ιM := Algebra.GrothendieckAddGroup.of_injective
    have hM_div : HasUniqueDiv M := Module.isTorsionFree_nat_iff_hasUniqueDiv.mp inferInstance
    let φB : B →+* AddMonoidAlgebra B G :=
      (AddMonoidAlgebra.mapDomainRingHom B ιM).comp (coaction ℬ)
    let φL : B →+* AddMonoidAlgebra L G :=
      (AddMonoidAlgebra.mapDomainRingHom L ιM).comp
        ((AddMonoidAlgebra.mapRingHom M (algebraMap B L)).comp (coaction ℬ))
    have hφL_units : ∀ s : homogeneousNonZeroDivisors ℬ, IsUnit (φL s) := fun s ↦ by
      obtain ⟨d, hd⟩ := s.property.1
      obtain ⟨u, hu⟩ := IsLocalization.map_units L s
      have hφs : φL s = AddMonoidAlgebra.single (ιM d) (u : L) := by
        simp only [φL, RingHom.comp_apply, coaction_of_mem ℬ hd,
          AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single, hu]
      rw [hφs]
      refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-ιM d) (↑u⁻¹ : L)) ?_
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, Units.mul_inv]; rfl
    let Ψ : L →+* AddMonoidAlgebra L G := IsLocalization.lift hφL_units
    have hΨ_comp : Ψ.comp (algebraMap B L) =
        (algebraMap (AddMonoidAlgebra B G) (AddMonoidAlgebra L G)).comp φB := by
      refine RingHom.ext fun b ↦ ?_
      simp only [Ψ, RingHom.comp_apply, IsLocalization.lift_eq, φL, φB,
        AddMonoidAlgebra.algebraMap_def]
      exact DFunLike.congr_fun
        (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom (algebraMap B L) ιM).symm (coaction ℬ b)
    have hΨq_int : IsIntegral (AddMonoidAlgebra B G) (Ψ q) :=
      hq.map_of_comp_eq φB Ψ hΨ_comp.symm
    obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj (homogeneousNonZeroDivisors ℬ) q
    obtain ⟨d, hd⟩ := s.property.1
    have hΨs : Ψ (algebraMap B L s) = AddMonoidAlgebra.single (ιM d) (algebraMap B L s) := by
      simp only [Ψ, IsLocalization.lift_eq, φL, RingHom.comp_apply, coaction_of_mem ℬ hd,
        AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
    have hdvd_proj : ∀ m : M, (s : B) ∣ proj ℬ m f := fun m ↦ by
      have hmul_eq : Ψ q * AddMonoidAlgebra.single (ιM d) (algebraMap B L s) = φL f := by
        rw [← hΨs, ← map_mul, hfs]; exact IsLocalization.lift_eq hφL_units f
      have hcoeff_eq := congrArg (fun z : AddMonoidAlgebra L G ↦ z.coeff (ιM m)) hmul_eq
      rw [AddMonoidAlgebra.coeff_mul_single_apply] at hcoeff_eq
      have hφLf_coeff : (φL f).coeff (ιM m) = algebraMap B L (proj ℬ m f) := by
        change (Finsupp.mapDomain ιM
          ((AddMonoidAlgebra.mapRingHom M (algebraMap B L) (coaction ℬ f)).coeff)) (ιM m) = _
        rw [Finsupp.mapDomain_apply_of_injective hιM, AddMonoidAlgebra.coeff_mapRingHom,
          coeff_coaction]
      rw [hφLf_coeff] at hcoeff_eq
      have hmk_int : IsIntegral B (IsLocalization.mk' L (proj ℬ m f) s) :=
        IsLocalization.eq_mk'_iff_mul_eq.mpr hcoeff_eq ▸
          (AddMonoidAlgebra.isIntegral_iff_isIntegral_coeff (R := B) (S := L)
            (M := G)).mp hΨq_int (ιM m - ιM d)
      exact H s (proj ℬ m f) ⟨m, SetLike.coe_mem (DirectSum.decompose ℬ f m)⟩ hmk_int
    have hdvd_f : (s : B) ∣ f := by
      classical
      rw [← DirectSum.sum_support_decompose ℬ f]
      exact Finset.dvd_sum fun m _ ↦ hdvd_proj m
    obtain ⟨c, rfl⟩ := hdvd_f
    exact ⟨c, (IsLocalization.map_units L s).mul_right_cancel (by rw [hfs, map_mul, mul_comm])⟩

/-- Positive non-vacuity witness on `MvPolynomial Unit ℤ`: `X ()` is a homogeneous
non-zero-divisor. -/
theorem exists_mem_homogeneousNonZeroDivisors_mvPolynomial :
    ∃ x : MvPolynomial Unit ℤ,
      x ∈ homogeneousNonZeroDivisors (MvPolynomial.homogeneousSubmodule Unit ℤ) :=
  ⟨MvPolynomial.X (), ⟨⟨1, MvPolynomial.isHomogeneous_X ℤ ()⟩,
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero ())⟩⟩

/-- Negative non-vacuity witness on `MvPolynomial Unit ℤ`: `1 + X ()` is not in
`homogeneousNonZeroDivisors`. -/
theorem exists_notMem_homogeneousNonZeroDivisors_mvPolynomial :
    ∃ x : MvPolynomial Unit ℤ,
      x ∉ homogeneousNonZeroDivisors (MvPolynomial.homogeneousSubmodule Unit ℤ) := by
  refine ⟨1 + MvPolynomial.X (), fun hx ↦ ?_⟩
  obtain ⟨d, hd⟩ := hx.1
  have hne : (Finsupp.single () 1 : Unit →₀ ℕ) ≠ 0 := fun h ↦ by
    simpa using DFunLike.congr_fun h ()
  have hcoeff0 : ((1 + MvPolynomial.X () : MvPolynomial Unit ℤ)).coeff 0 ≠ 0 := by
    change ((AddMonoidAlgebra.single 0 1 +
      AddMonoidAlgebra.single (Finsupp.single () 1) 1 : MvPolynomial Unit ℤ)).coeff 0 ≠ 0
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
    exact one_ne_zero
  have hd0 : 0 = d := by simpa using hd hcoeff0
  have hcoeff1 :
      ((1 + MvPolynomial.X () : MvPolynomial Unit ℤ)).coeff (Finsupp.single () 1) ≠ 0 := by
    change ((AddMonoidAlgebra.single 0 1 +
      AddMonoidAlgebra.single (Finsupp.single () 1) 1 : MvPolynomial Unit ℤ)).coeff
        (Finsupp.single () 1) ≠ 0
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same]
    exact one_ne_zero
  have hd1 : 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_single] using hd hcoeff1
  omega

end LocalizationCriterion
end GradedRing

/-! ### Sharpness of torsion-freeness in positive characteristic -/

namespace GradedAlgebra
section TorsionCounterexample

/-- The weight map `Fin 2 → ZMod 2` assigning degree `0` to `0` and degree `1` to `1`. -/
def zmodTwoWeight (i : Fin 2) : ZMod 2 := (i.val : ZMod 2)

/-- Definitional unfolding of `GradedAlgebra.zmodTwoWeight`. -/
theorem zmodTwoWeight_def (i : Fin 2) : zmodTwoWeight i = (i.val : ZMod 2) := (rfl)

/-- The weight of variable index `0` under `GradedAlgebra.zmodTwoWeight` is `0`. -/
@[simp, grind =] theorem zmodTwoWeight_zero : zmodTwoWeight 0 = 0 := (rfl)

/-- The weight of variable index `1` under `GradedAlgebra.zmodTwoWeight` is `1`. -/
@[simp, grind =] theorem zmodTwoWeight_one : zmodTwoWeight 1 = 1 := (rfl)

/-- The `ZMod 2`-grading on `MvPolynomial (Fin 2) (ZMod 2)` with `deg(X 0) = 0` and
`deg(X 1) = 1`. -/
@[expose]
noncomputable def zmodTwoPolyGrading :
    ZMod 2 → Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
  MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) zmodTwoWeight

/-- Definitional unfolding of `GradedAlgebra.zmodTwoPolyGrading`. -/
theorem zmodTwoPolyGrading_def :
    zmodTwoPolyGrading = MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) zmodTwoWeight := (rfl)

/-- Membership characterization for `GradedAlgebra.zmodTwoPolyGrading`. -/
@[simp, grind =]
theorem mem_zmodTwoPolyGrading_iff {d : ZMod 2} {p : MvPolynomial (Fin 2) (ZMod 2)} :
    p ∈ zmodTwoPolyGrading d ↔ p.IsWeightedHomogeneous zmodTwoWeight d := Iff.rfl

/-- `MvPolynomial (Fin 2) (ZMod 2)` is internally `ZMod 2`-graded by `zmodTwoPolyGrading`. -/
noncomputable scoped instance instGradedAlgebraZModTwoPolyGrading :
    GradedAlgebra zmodTwoPolyGrading :=
  MvPolynomial.weightedGradedAlgebra (ZMod 2) zmodTwoWeight

/-- The polynomial `X 0 ^ 2 + X 1 ^ 2` in `𝔽₂[X₀, X₁]` has degree `0` under `zmodTwoPolyGrading`,
so the principal ideal it spans is `ZMod 2`-homogeneous. -/
theorem isHomogeneous_span_sq_add_sq_zmodTwo :
    (Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2} :
      Ideal (MvPolynomial (Fin 2) (ZMod 2))).IsHomogeneous zmodTwoPolyGrading := by
  refine Ideal.homogeneous_span zmodTwoPolyGrading _ fun p hp ↦ ?_
  rw [Set.mem_singleton_iff] at hp; subst hp
  refine ⟨0, ?_⟩; rw [mem_zmodTwoPolyGrading_iff]
  have h0 := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) zmodTwoWeight 0
  have h1 := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) zmodTwoWeight 1
  have h0_sq : (MvPolynomial.X (0 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) (ZMod 2)).IsWeightedHomogeneous zmodTwoWeight 0 := by
    simpa only [sq, zmodTwoWeight_zero, add_zero] using h0.mul h0
  have h1_sq : (MvPolynomial.X (1 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) (ZMod 2)).IsWeightedHomogeneous zmodTwoWeight 0 := by
    have h11 : zmodTwoWeight 1 + zmodTwoWeight 1 = 0 := by decide
    simpa only [sq, h11] using h1.mul h1
  exact h0_sq.add h1_sq

/-- The `ZMod 2`-homogeneous ideal `(X₀² + X₁²)` of `𝔽₂[X₀, X₁]`. -/
noncomputable def zmodTwoTorsionIdeal : HomogeneousIdeal zmodTwoPolyGrading :=
  ⟨Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2},
    isHomogeneous_span_sq_add_sq_zmodTwo⟩

/-- Definitional unfolding of `GradedAlgebra.zmodTwoTorsionIdeal`. -/
theorem zmodTwoTorsionIdeal_def :
    zmodTwoTorsionIdeal =
      ⟨Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2},
        isHomogeneous_span_sq_add_sq_zmodTwo⟩ := (rfl)

/-- The underlying ideal of `GradedAlgebra.zmodTwoTorsionIdeal` is `(X₀² + X₁²)`. -/
@[simp, grind =]
theorem toIdeal_zmodTwoTorsionIdeal :
    zmodTwoTorsionIdeal.toIdeal =
      Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2} := (rfl)

/-- The `ℤ / 2ℤ`-graded commutative `𝔽₂`-algebra `B = 𝔽₂[X, Y] / (X² + Y²)`. -/
abbrev ZModTwoTorsionQuotient : Type :=
  MvPolynomial (Fin 2) (ZMod 2) ⧸ zmodTwoTorsionIdeal.toIdeal

private noncomputable def zmodTwoDiagEvalAlgHom :
    ZModTwoTorsionQuotient →ₐ[ZMod 2] Polynomial (ZMod 2) :=
  Ideal.Quotient.liftₐ zmodTwoTorsionIdeal.toIdeal
    (MvPolynomial.aeval fun _ : Fin 2 ↦ (Polynomial.X : Polynomial (ZMod 2)))
    (fun p hp ↦ by
      rw [toIdeal_zmodTwoTorsionIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_add, map_pow, MvPolynomial.aeval_X]
      rw [CharTwo.add_self_eq_zero (Polynomial.X ^ 2), zero_mul])

/-- The `ℤ / 2ℤ`-graded quotient algebra `𝔽₂[X, Y] / (X² + Y²)` is nontrivial. -/
scoped instance instNontrivialZModTwoTorsionQuotient : Nontrivial ZModTwoTorsionQuotient :=
  zmodTwoDiagEvalAlgHom.domain_nontrivial

/-- The residue class `X̄` of `X₀` in `ZModTwoTorsionQuotient`, homogeneous of degree `0`. -/
noncomputable def zmodTwoQuotientX : ZModTwoTorsionQuotient :=
  Ideal.Quotient.mk zmodTwoTorsionIdeal.toIdeal (MvPolynomial.X 0)

/-- Definitional unfolding of `GradedAlgebra.zmodTwoQuotientX`. -/
theorem zmodTwoQuotientX_def :
    zmodTwoQuotientX = Ideal.Quotient.mk zmodTwoTorsionIdeal.toIdeal (MvPolynomial.X 0) := (rfl)

/-- The residue class `Ȳ` of `X₁` in `ZModTwoTorsionQuotient`, homogeneous of degree `1`. -/
noncomputable def zmodTwoQuotientY : ZModTwoTorsionQuotient :=
  Ideal.Quotient.mk zmodTwoTorsionIdeal.toIdeal (MvPolynomial.X 1)

/-- Definitional unfolding of `GradedAlgebra.zmodTwoQuotientY`. -/
theorem zmodTwoQuotientY_def :
    zmodTwoQuotientY = Ideal.Quotient.mk zmodTwoTorsionIdeal.toIdeal (MvPolynomial.X 1) := (rfl)

/-- The inhomogeneous nilpotent element `z = X̄ + Ȳ` in `ZModTwoTorsionQuotient`. -/
noncomputable def zmodTwoNilpotent : ZModTwoTorsionQuotient := zmodTwoQuotientX + zmodTwoQuotientY

/-- Definitional unfolding of `GradedAlgebra.zmodTwoNilpotent`. -/
theorem zmodTwoNilpotent_def : zmodTwoNilpotent = zmodTwoQuotientX + zmodTwoQuotientY := (rfl)

/-- `zmodTwoQuotientX` has degree `0` in `ZModTwoTorsionQuotient`. -/
theorem zmodTwoQuotientX_mem_zero :
    zmodTwoQuotientX ∈ zmodTwoTorsionIdeal.quotientGrading 0 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece zmodTwoPolyGrading zmodTwoTorsionIdeal.toIdeal
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) zmodTwoWeight 0)

/-- `zmodTwoQuotientY` has degree `1` in `ZModTwoTorsionQuotient`. -/
theorem zmodTwoQuotientY_mem_one :
    zmodTwoQuotientY ∈ zmodTwoTorsionIdeal.quotientGrading 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece zmodTwoPolyGrading zmodTwoTorsionIdeal.toIdeal
    (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) zmodTwoWeight 1)

/-- The constant subalgebra `𝔽₂ = (⊥ : Subalgebra (ZMod 2) ZModTwoTorsionQuotient)` is a
homogeneous subalgebra of `ZModTwoTorsionQuotient`. -/
theorem isHomogeneous_bot_zmodTwoTorsionQuotient :
    DirectSum.SetLike.IsHomogeneous zmodTwoTorsionIdeal.quotientGrading
      (⊥ : Subalgebra (ZMod 2) ZModTwoTorsionQuotient) :=
  isHomogeneous_bot zmodTwoTorsionIdeal.quotientGrading

/-- In `𝔽₂[X, Y] / (X² + Y²)`, the element `z = X̄ + Ȳ` satisfies `z² = 0`. -/
theorem zmodTwoNilpotent_sq : zmodTwoNilpotent ^ 2 = 0 := by
  rw [zmodTwoNilpotent_def, zmodTwoQuotientX_def, zmodTwoQuotientY_def, ← map_add, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, toIdeal_zmodTwoTorsionIdeal]
  have hring :
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) (ZMod 2)) ^ 2 =
        MvPolynomial.X 0 ^ 2 +
          (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.X 1 ^ 2 := by ring
  rw [hring, CharTwo.add_self_eq_zero, add_zero]
  exact Ideal.subset_span rfl

/-- The element `z = X̄ + Ȳ` is integral over `𝔽₂`. -/
theorem isIntegral_zmodTwoNilpotent : IsIntegral (ZMod 2) zmodTwoNilpotent :=
  ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, by simp [zmodTwoNilpotent_sq]⟩

/-- The element `z = X̄ + Ȳ` is integral over `(⊥ : Subalgebra (ZMod 2) ZModTwoTorsionQuotient)`. -/
theorem isIntegral_bot_zmodTwoNilpotent :
    IsIntegral (⊥ : Subalgebra (ZMod 2) ZModTwoTorsionQuotient) zmodTwoNilpotent :=
  ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, by simp [zmodTwoNilpotent_sq]⟩

/-- The degree-`0` homogeneous projection of `z = X̄ + Ȳ` is `X̄`. -/
theorem proj_zero_zmodTwoNilpotent :
    GradedRing.proj zmodTwoTorsionIdeal.quotientGrading 0 zmodTwoNilpotent = zmodTwoQuotientX := by
  rw [zmodTwoNilpotent_def, map_add, GradedRing.proj_apply, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_same _ zmodTwoQuotientX_mem_zero,
    DirectSum.decompose_of_mem_ne _ zmodTwoQuotientY_mem_one (by decide), add_zero]

/-- The element `X̄` in `𝔽₂[X, Y] / (X² + Y²)` is not integral over `𝔽₂`. -/
theorem not_isIntegral_zmodTwoQuotientX : ¬ IsIntegral (ZMod 2) zmodTwoQuotientX := by
  intro hx
  have hx_poly : IsIntegral (ZMod 2) (zmodTwoDiagEvalAlgHom zmodTwoQuotientX) :=
    hx.map zmodTwoDiagEvalAlgHom
  have hevalX : zmodTwoDiagEvalAlgHom zmodTwoQuotientX = Polynomial.X := by
    rw [zmodTwoQuotientX_def]
    exact (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X _ 0)
  rw [hevalX] at hx_poly
  obtain ⟨P, hP_monic, hP_eval⟩ := hx_poly
  rw [← Polynomial.aeval_def, Polynomial.aeval_X_left_apply] at hP_eval
  exact hP_monic.ne_zero hP_eval

/-- Although `z = X̄ + Ȳ` is integral over `𝔽₂`, its degree-`0` homogeneous component
`GradedRing.proj _ 0 z = X̄` is not integral over `𝔽₂`. -/
theorem not_isIntegral_proj_zero_zmodTwoNilpotent :
    ¬ IsIntegral (ZMod 2)
      (GradedRing.proj zmodTwoTorsionIdeal.quotientGrading 0 zmodTwoNilpotent) :=
  proj_zero_zmodTwoNilpotent ▸ not_isIntegral_zmodTwoQuotientX

/-- Although `z = X̄ + Ȳ` is integral over `(⊥ : Subalgebra (ZMod 2) ZModTwoTorsionQuotient)`, its
degree-`0` homogeneous component is not integral over that homogeneous subalgebra. -/
theorem not_isIntegral_bot_proj_zero_zmodTwoNilpotent :
    ¬ IsIntegral (⊥ : Subalgebra (ZMod 2) ZModTwoTorsionQuotient)
      (GradedRing.proj zmodTwoTorsionIdeal.quotientGrading 0 zmodTwoNilpotent) := fun hint ↦
  not_isIntegral_proj_zero_zmodTwoNilpotent (isIntegral_trans _ hint)

/-- The integral closure `integralClosure (ZMod 2) ZModTwoTorsionQuotient` is not homogeneous with
respect to the `ℤ / 2ℤ`-grading, proving that torsion-freeness of `M` cannot be omitted in
`GradedAlgebra.isHomogeneous_integralClosure`. -/
theorem not_isHomogeneous_integralClosure_zmodTwoTorsionQuotient :
    ¬ DirectSum.SetLike.IsHomogeneous zmodTwoTorsionIdeal.quotientGrading
      (integralClosure (ZMod 2) ZModTwoTorsionQuotient) := fun hhom ↦
  not_isIntegral_proj_zero_zmodTwoNilpotent <|
    (mem_integralClosure_iff (ZMod 2) ZModTwoTorsionQuotient).mp <|
      hhom 0 ((mem_integralClosure_iff (ZMod 2) ZModTwoTorsionQuotient).mpr
        isIntegral_zmodTwoNilpotent)

end TorsionCounterexample
end GradedAlgebra
