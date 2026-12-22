module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient
public import TauCeti.RingTheory.Norm.Units

import PaperLib.NumberTheory.ClassFieldTheory.QuadraticAmbiguousIdeals
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Chevalley's Ambiguous Class Number Formula and the 2-Rank Formula

For any quadratic extension `K / k` of algebraic number fields (without any parity restriction on
the base class number `h(k)` and covering both ramified extensions `t ≥ 1` and totally unramified
extensions `t = 0`), this module proves Chevalley's general ambiguous class number formula
`2 * |Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ t`, deduces the ramified specialization
(`t ≥ 1`) and totally unramified specialization (`t = 0`), and when `h(k)` is odd proves the
structural decomposition `Cl(k) × Cl(K)[2] ≃* Cl(K)^G` and the quadratic 2-rank formula under
standard Lean axioms.

## Main definitions

* `NumberField.ramifiedPlaceCount`: the number `t` of finite and infinite places of `k` that ramify
  in `K`.
* `NumberField.normUnitsSubgroup`: the subgroup `E_k ∩ N_{K/k}(Kˣ)` of units of `𝓞 k` that are
  field norms from `Kˣ`.
* `NumberField.ambiguousClassSubgroup`: the subgroup `Cl(K)^G` of ideal classes fixed by every
  `k`-automorphism of `K`.

## Main results

* `NumberField.two_mul_ambiguousClassGroup_card_mul_index_normUnits_eq`: Chevalley's general
  ambiguous class number formula `2 * |Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ t`
  without parity restriction on `h(k)`.
* `NumberField.ambiguousClassGroup_card_mul_index_normUnits_eq_of_one_le`: ramified specialization
  `|Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ (t - 1)` for `1 ≤ t`.
* `NumberField.two_mul_ambiguousClassGroup_card_mul_index_normUnits_of_ramifiedPlaceCount_eq_zero`:
  totally unramified specialization `2 * |Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k)` for `t = 0`.
* `NumberField.one_le_ramifiedPlaceCount_of_quadratic_of_odd_classNumber`: at least one place
  ramifies in `K / k` when `h(k)` is odd.
* `NumberField.ambiguousClassGroup_card_mul_index_normUnits_eq`: Chevalley's ambiguous class
  number formula `|Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ (t - 1)` for odd `h(k)`.
* `NumberField.ambiguousClassSubgroupMulEquiv`: structural decomposition
  `Cl(k) × Cl(K)[2] ≃* Cl(K)^G` for odd `h(k)`.
* `NumberField.ambiguousClassGroup_card_eq_classNumber_mul_two_pow_twoRank`:
  `|Cl(K)^G| = h(k) * 2 ^ twoRank (𝓞 K)` for odd `h(k)`.
* `NumberField.two_pow_twoRank_mul_index_normUnits_eq_two_pow_of_quadratic`:
  `2 ^ twoRank (𝓞 K) * [E_k : E_k ∩ N_{K/k}(Kˣ)] = 2 ^ (t - 1)` for odd `h(k)`.
* `NumberField.twoRank_eq_sub_one_sub_of_quadratic`: `twoRank (𝓞 K) = t - 1 - e` when `h(k)` is
  odd and the unit norm index is `2 ^ e`.

## References

* Mohamed Mahmoud Chems-Eddin, *The rank of the 2-class group of some fields with large degree*,
  arXiv:2001.00865 (2020) (source licensed under CC BY 4.0).
-/

public section

open IsDedekindDomain NumberField TauCeti
open scoped NumberField nonZeroDivisors

namespace NumberField

section Definitions

variable (k K : Type*) [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]

section RamifiedPlaceCount

/-- The number `t` of places (finite primes and infinite places) of `k` that ramify in `K`. -/
noncomputable def ramifiedPlaceCount : ℕ :=
  (Chebotarev.ramifiedPrimes k K).card +
    (@Finset.filter _ (fun w : InfinitePlace k ↦ ¬ w.IsUnramifiedIn K)
      (Classical.decPred _) Finset.univ).card

/-- Unfolding lemma for `ramifiedPlaceCount`. -/
theorem ramifiedPlaceCount_def
    [DecidablePred fun w : InfinitePlace k ↦ ¬ w.IsUnramifiedIn K] :
    ramifiedPlaceCount k K =
      (Chebotarev.ramifiedPrimes k K).card +
        (Finset.univ.filter fun w : InfinitePlace k ↦ ¬ w.IsUnramifiedIn K).card := by
  rw [ramifiedPlaceCount]
  congr 2
  ext w
  simp

end RamifiedPlaceCount

/-- The subgroup `E_k ∩ N_{K/k}(Kˣ)` of units of `𝓞 k` that are field norms of elements of
`Kˣ`. -/
noncomputable def normUnitsSubgroup : Subgroup (𝓞 k)ˣ :=
  (TauCeti.Algebra.normUnits k : Kˣ →* kˣ).range.comap
    (Units.map (algebraMap (𝓞 k) k : 𝓞 k →+* k).toMonoidHom)

omit [NumberField k] [NumberField K] in
/-- Unfolding lemma for `normUnitsSubgroup`. -/
theorem normUnitsSubgroup_def :
    normUnitsSubgroup k K =
      (TauCeti.Algebra.normUnits k : Kˣ →* kˣ).range.comap
        (Units.map (algebraMap (𝓞 k) k : 𝓞 k →+* k).toMonoidHom) := by
  simp [normUnitsSubgroup]

omit [NumberField k] [NumberField K] in
/-- A unit of `𝓞 k` belongs to `normUnitsSubgroup k K` iff its image in `k` is the field norm of
an element of `Kˣ`. -/
@[simp]
theorem mem_normUnitsSubgroup_iff (u : (𝓞 k)ˣ) :
    u ∈ normUnitsSubgroup k K ↔
      ∃ x : Kˣ, Algebra.norm k (x : K) = algebraMap (𝓞 k) k (u : 𝓞 k) := by
  simp [normUnitsSubgroup_def, Units.ext_iff]

/-- The ambiguous ideal class group `Cl(K)^G`, consisting of classes fixed by every
`k`-automorphism of `K`. -/
noncomputable def ambiguousClassSubgroup : Subgroup (ClassGroup (𝓞 K)) where
  carrier := {C | ∀ σ : K ≃ₐ[k] K,
    ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv C = C}
  mul_mem' hC hD σ := by rw [map_mul, hC σ, hD σ]
  one_mem' σ := map_one _
  inv_mem' hC σ := by rw [map_inv, hC σ]

omit [NumberField k] [NumberField K] in
/-- An ideal class of `𝓞 K` belongs to `ambiguousClassSubgroup k K` iff it is fixed by every
`k`-automorphism of `K`. -/
@[simp]
theorem mem_ambiguousClassSubgroup_iff (C : ClassGroup (𝓞 K)) :
    C ∈ ambiguousClassSubgroup k K ↔
      ∀ σ : K ≃ₐ[k] K, ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv C = C := by
  change (∀ σ : K ≃ₐ[k] K,
    ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv C = C) ↔ _
  rfl

end Definitions

section Transport

private def algEquivOfRingEquiv {k₀ K₀ k K : Type*} [Field k₀] [Field K₀] [Field k] [Field K]
    [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) :
    (K₀ ≃ₐ[k₀] K₀) ≃* (K ≃ₐ[k] K) where
  toFun σ :=
    AlgEquiv.ofCommutes ((eK.symm.trans σ.toRingEquiv).trans eK) fun y ↦ by
      obtain ⟨x, rfl⟩ := ek.surjective y
      change eK (σ (eK.symm (algebraMap k K (ek x)))) = algebraMap k K (ek x)
      rw [← hcomm x, eK.symm_apply_apply, σ.commutes x, hcomm x]
  invFun τ :=
    AlgEquiv.ofCommutes ((eK.trans τ.toRingEquiv).trans eK.symm) fun x ↦ by
      change eK.symm (τ (eK (algebraMap k₀ K₀ x))) = algebraMap k₀ K₀ x
      rw [hcomm x, τ.commutes (ek x), ← hcomm x, eK.symm_apply_apply]
  left_inv σ := AlgEquiv.ext fun x ↦ by change eK.symm (eK (σ (eK.symm (eK x)))) = σ x; simp
  right_inv τ := AlgEquiv.ext fun y ↦ by change eK (eK.symm (τ (eK (eK.symm y)))) = τ y; simp
  map_mul' σ₁ σ₂ := AlgEquiv.ext fun y ↦ by
    change eK ((σ₁ * σ₂) (eK.symm y)) = eK (σ₁ (eK.symm (eK (σ₂ (eK.symm y)))))
    simp [AlgEquiv.mul_apply]

private theorem finrank_eq_of_ringEquiv {k₀ K₀ k K : Type*} [Field k₀] [Field K₀]
    [Field k] [Field K] [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) [Module.Finite k K] :
    Module.finrank k₀ K₀ = Module.finrank k K := by
  let _ : Algebra k₀ K := RingHom.toAlgebra ((algebraMap k K).comp ek.toRingHom)
  let eKa : K₀ ≃ₐ[k₀] K := AlgEquiv.ofCommutes eK fun r ↦ hcomm r
  rw [eKa.toLinearEquiv.finrank_eq]
  let b := Module.finBasis k K
  have hli : LinearIndependent k₀ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    apply ek.injective
    rw [map_zero]
    refine (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j ↦ ek (g j)) ?_ i
    simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hg
  have hsp : ⊤ ≤ Submodule.span k₀ (Set.range b) := by
    intro x _
    have hx : x = ∑ i, (ek.symm (b.repr x i)) • b i := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₀ : Module.Basis (Fin (Module.finrank k K)) k₀ K := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]

private theorem norm_eq_of_ringEquiv {k₀ K₀ k K : Type*} [Field k₀] [Field K₀]
    [Field k] [Field K] [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) (x : K₀) :
    ek (Algebra.norm k₀ x) = Algebra.norm k (eK x) := by
  let _ : Algebra k₀ K := RingHom.toAlgebra ((algebraMap k K).comp ek.toRingHom)
  let eKa : K₀ ≃ₐ[k₀] K := AlgEquiv.ofCommutes eK fun r ↦ hcomm r
  rw [← Algebra.norm_eq_of_algEquiv eKa x]
  exact Algebra.norm_eq_of_ringEquiv ek rfl (eKa x)

private theorem normUnitsSubgroup_index_eq_of_ringEquiv {k₀ K₀ k K : Type*} [Field k₀] [Field K₀]
    [Field k] [Field K] [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) :
    (normUnitsSubgroup k₀ K₀).index = (normUnitsSubgroup k K).index := by
  let uk : (𝓞 k₀)ˣ ≃* (𝓞 k)ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv ek).toMulEquiv
  have hcomap : (normUnitsSubgroup k K).comap uk.toMonoidHom = normUnitsSubgroup k₀ K₀ := by
    ext u
    simp only [Subgroup.mem_comap, mem_normUnitsSubgroup_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Units.map eK.symm.toMonoidHom y, ?_⟩
      apply ek.injective
      rw [norm_eq_of_ringEquiv ek eK hcomm]
      have hye : eK ((Units.map eK.symm.toMonoidHom y : K₀ˣ) : K₀) = (y : K) := by
        simp [eK.apply_symm_apply]
      rw [hye, hy]
      change algebraMap (𝓞 k) k (RingOfIntegers.mapRingEquiv ek (u : 𝓞 k₀)) =
        ek (algebraMap (𝓞 k₀) k₀ (u : 𝓞 k₀))
      exact RingOfIntegers.mapRingEquiv_apply ek (u : 𝓞 k₀)
    · rintro ⟨x, hx⟩
      refine ⟨Units.map eK.toMonoidHom x, ?_⟩
      change Algebra.norm k (eK (x : K₀)) =
        algebraMap (𝓞 k) k (RingOfIntegers.mapRingEquiv ek (u : 𝓞 k₀))
      rw [← norm_eq_of_ringEquiv ek eK hcomm, hx]
      exact (RingOfIntegers.mapRingEquiv_apply ek (u : 𝓞 k₀)).symm
  rw [← hcomap]
  exact Subgroup.index_comap_of_surjective (normUnitsSubgroup k K) uk.surjective

private theorem ambiguousClassSubgroup_card_eq_of_ringEquiv {k₀ K₀ k K : Type*} [Field k₀]
    [Field K₀] [Field k] [Field K] [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) :
    Nat.card (ambiguousClassSubgroup k₀ K₀) = Nat.card (ambiguousClassSubgroup k K) := by
  let gEq := algEquivOfRingEquiv ek eK hcomm
  let cK : ClassGroup (𝓞 K₀) ≃* ClassGroup (𝓞 K) := eK.classGroupEquiv
  have hmem : ∀ C : ClassGroup (𝓞 K₀),
      C ∈ ambiguousClassSubgroup k₀ K₀ ↔ cK C ∈ ambiguousClassSubgroup k K := by
    intro C
    simp only [mem_ambiguousClassSubgroup_iff]
    have hconj (σ₀ : K₀ ≃ₐ[k₀] K₀) :
        cK (ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv σ₀).toRingEquiv C) =
          ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv (gEq σ₀)).toRingEquiv (cK C) := by
      dsimp only [cK]
      rw [RingEquiv.classGroupEquiv_def, ← MulEquiv.trans_apply, ← MulEquiv.trans_apply,
        ← ClassGroup.mulEquiv_trans, ← ClassGroup.mulEquiv_trans]
      congr 2
      apply RingEquiv.ext
      intro z
      apply RingOfIntegers.ext
      change eK (σ₀ (z : K₀)) = gEq σ₀ (eK (z : K₀))
      change eK (σ₀ (z : K₀)) = eK (σ₀ (eK.symm (eK (z : K₀))))
      rw [eK.symm_apply_apply]
    constructor
    · intro h τ
      obtain ⟨σ₀, rfl⟩ := gEq.surjective τ
      rw [← hconj σ₀, h σ₀]
    · intro h σ₀
      apply cK.injective
      rw [hconj σ₀, h (gEq σ₀)]
  refine Nat.card_congr ?_
  exact Equiv.subtypeEquiv cK.toEquiv fun C ↦ hmem C

private theorem ramifiedPlaceCount_le_of_ringEquiv {k₀ K₀ k K : Type*} [Field k₀] [Field K₀]
    [Field k] [Field K] [NumberField k₀] [NumberField K₀] [NumberField k] [NumberField K]
    [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) :
    ramifiedPlaceCount k₀ K₀ ≤ ramifiedPlaceCount k K := by
  classical
  rw [ramifiedPlaceCount_def, ramifiedPlaceCount_def]
  have hmap_alg (r : 𝓞 k₀) :
      RingOfIntegers.mapRingEquiv eK (algebraMap (𝓞 k₀) (𝓞 K₀) r) =
        algebraMap (𝓞 k) (𝓞 K) (RingOfIntegers.mapRingEquiv ek r) := by
    apply RingOfIntegers.ext
    change eK (algebraMap k₀ K₀ (r : k₀)) = algebraMap k K (ek (r : k₀))
    exact hcomm (r : k₀)
  have hfin : (Chebotarev.ramifiedPrimes k₀ K₀).card ≤ (Chebotarev.ramifiedPrimes k K).card := by
    let fk : 𝓞 k₀ ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv ek
    let fK : 𝓞 K₀ ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv eK
    have hfk_symm : (fk.symm : 𝓞 k →+* 𝓞 k₀).comp (fk : 𝓞 k₀ →+* 𝓞 k) = RingHom.id _ :=
      RingHom.ext fk.symm_apply_apply
    let φk : HeightOneSpectrum (𝓞 k₀) → HeightOneSpectrum (𝓞 k) := fun p ↦
      ⟨p.asIdeal.map (fk : 𝓞 k₀ →+* 𝓞 k), Ideal.map_isPrime_of_equiv fk, fun h0 ↦ by
        have h1 := congrArg (Ideal.map (fk.symm : 𝓞 k →+* 𝓞 k₀)) h0
        rw [Ideal.map_map, hfk_symm, Ideal.map_id, Ideal.map_bot] at h1
        exact p.ne_bot h1⟩
    have hφ_inj : Function.Injective φk := by
      intro p₁ p₂ hp
      apply HeightOneSpectrum.asIdeal_injective
      have hp' := congrArg (fun q : HeightOneSpectrum (𝓞 k) ↦
        q.asIdeal.map (fk.symm : 𝓞 k →+* 𝓞 k₀)) hp
      change (p₁.asIdeal.map (fk : 𝓞 k₀ →+* 𝓞 k)).map (fk.symm : 𝓞 k →+* 𝓞 k₀) =
        (p₂.asIdeal.map (fk : 𝓞 k₀ →+* 𝓞 k)).map (fk.symm : 𝓞 k →+* 𝓞 k₀) at hp'
      rwa [Ideal.map_map, Ideal.map_map, hfk_symm, Ideal.map_id, Ideal.map_id] at hp'
    refine Finset.card_le_card_of_injOn φk (fun p hp ↦ ?_) fun p₁ _ p₂ _ h ↦ hφ_inj h
    simp only [Finset.mem_coe, Chebotarev.mem_ramifiedPrimes_iff] at hp ⊢
    intro hunr
    apply hp
    intro Q₀ hQ₀p hQ₀lo
    let Q := Q₀.map (fK : 𝓞 K₀ →+* 𝓞 K)
    have hQp : Q.IsPrime := by
      have h : Q = Q₀.map fK := by ext x; rfl
      rw [h]; exact Ideal.map_isPrime_of_equiv fK
    have hQlo : Q.LiesOver (φk p).asIdeal := by
      rw [Ideal.liesOver_iff, Ideal.under_def]; ext r
      simp only [Ideal.mem_comap]
      rw [Ideal.mem_map_iff_of_surjective (fK : 𝓞 K₀ →+* 𝓞 K) fK.surjective]
      constructor
      · intro hr
        obtain ⟨r₀, hr₀, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective (fk : 𝓞 k₀ →+* 𝓞 k) fk.surjective).mp hr
        exact ⟨algebraMap (𝓞 k₀) (𝓞 K₀) r₀, Ideal.mem_comap.mp
          ((Q₀.over_def p.asIdeal).symm ▸ hr₀ : r₀ ∈ Q₀.under (𝓞 k₀)), hmap_alg r₀⟩
      · rintro ⟨y, hy, hyr⟩
        obtain ⟨r₀, rfl⟩ := fk.surjective r
        rw [← hmap_alg r₀] at hyr
        have hyr' : y = algebraMap (𝓞 k₀) (𝓞 K₀) r₀ := fK.injective hyr
        subst hyr'
        have hr₀ : r₀ ∈ p.asIdeal := by
          have : r₀ ∈ Q₀.under (𝓞 k₀) := Ideal.mem_comap.mp hy
          rwa [← Q₀.over_def p.asIdeal] at this
        exact Ideal.mem_map_of_mem _ hr₀
    have : Q.IsPrime := hQp
    have : Q.LiesOver (φk p).asIdeal := hQlo
    have hunrQ := hunr Q
    rw [← Ideal.ramificationIdx_eq_one_iff] at hunrQ ⊢
    have hQ₀ne : Q₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q₀
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (φk p).ne_bot Q
    have hmap₀ : p.asIdeal.map (algebraMap (𝓞 k₀) (𝓞 K₀)) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot p.ne_bot
    have hmap₁ : (φk p).asIdeal.map (algebraMap (𝓞 k) (𝓞 K)) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot (φk p).ne_bot
    have hge2_₀ : 2 ≤ Q₀.ramificationIdx (𝓞 k₀) ↔
        p.asIdeal.map (algebraMap (𝓞 k₀) (𝓞 K₀)) ≤ Q₀ ^ 2 := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal Q₀ hmap₀,
        ← Ideal.count_associates_factors_eq hmap₀ hQ₀p hQ₀ne]
      exact HeightOneSpectrum.le_count_associates_iff_le_pow ⟨Q₀, hQ₀p, hQ₀ne⟩ hmap₀ 2
    have hge2_₁ : 2 ≤ Q.ramificationIdx (𝓞 k) ↔
        (φk p).asIdeal.map (algebraMap (𝓞 k) (𝓞 K)) ≤ Q ^ 2 := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (φk p).asIdeal Q hmap₁,
        ← Ideal.count_associates_factors_eq hmap₁ hQp hQne]
      exact HeightOneSpectrum.le_count_associates_iff_le_pow ⟨Q, hQp, hQne⟩ hmap₁ 2
    have hnot2 : ¬ 2 ≤ Q₀.ramificationIdx (𝓞 k₀) := by
      intro h2
      have hle0 := hge2_₀.mp h2
      have hmap_ext : (φk p).asIdeal.map (algebraMap (𝓞 k) (𝓞 K)) =
          (p.asIdeal.map (algebraMap (𝓞 k₀) (𝓞 K₀))).map (fK : 𝓞 K₀ →+* 𝓞 K) := by
        change (p.asIdeal.map (fk : 𝓞 k₀ →+* 𝓞 k)).map (algebraMap (𝓞 k) (𝓞 K)) = _
        rw [Ideal.map_map, Ideal.map_map]
        exact congrArg (Ideal.map · p.asIdeal) (RingHom.ext fun r ↦ (hmap_alg r).symm)
      have hle1 : (φk p).asIdeal.map (algebraMap (𝓞 k) (𝓞 K)) ≤ Q ^ 2 := by
        rw [hmap_ext]; change _ ≤ (Q₀.map (fK : 𝓞 K₀ →+* 𝓞 K)) ^ 2
        rw [← Ideal.map_pow]; exact Ideal.map_mono hle0
      have h2' := hge2_₁.mpr hle1
      omega
    have hpos₀ : 0 < Q₀.ramificationIdx (𝓞 k₀) := Ideal.ramificationIdx_pos (𝓞 k₀) Q₀
    omega
  have hinf :
      (Finset.univ.filter fun w₀ : InfinitePlace k₀ ↦ ¬ w₀.IsUnramifiedIn K₀).card ≤
        (Finset.univ.filter fun w : InfinitePlace k ↦ ¬ w.IsUnramifiedIn K).card := by
    let ψk := InfinitePlace.equivOfRingEquiv ek
    let ψK := InfinitePlace.equivOfRingEquiv eK
    have hcomap (v₀ : InfinitePlace K₀) :
        (ψK v₀).comap (algebraMap k K) = ψk (v₀.comap (algebraMap k₀ K₀)) := by
      ext x
      simp only [ψk, ψK, InfinitePlace.comap_apply, InfinitePlace.equivOfRingEquiv_apply]
      congr 1; apply eK.injective
      rw [eK.apply_symm_apply, hcomm (ek.symm x), ek.apply_symm_apply]
    refine Finset.card_le_card_of_injOn ψk (fun w₀ hw₀ ↦ ?_) fun _ _ _ _ h ↦ ψk.injective h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₀ ⊢
    intro hunr
    apply hw₀
    intro v₀ hv₀
    have hv : (ψK v₀).comap (algebraMap k K) = ψk w₀ := by rw [hcomap, hv₀]
    have h' := hunr (ψK v₀) hv
    simp only [InfinitePlace.IsUnramified] at h' ⊢
    rwa [hcomap, InfinitePlace.mult_equivOfRingEquiv, InfinitePlace.mult_equivOfRingEquiv] at h'
  exact Nat.add_le_add hfin hinf

private theorem ramifiedPlaceCount_eq_of_ringEquiv {k₀ K₀ k K : Type*} [Field k₀] [Field K₀]
    [Field k] [Field K] [NumberField k₀] [NumberField K₀] [NumberField k] [NumberField K]
    [Algebra k₀ K₀] [Algebra k K] (ek : k₀ ≃+* k) (eK : K₀ ≃+* K)
    (hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x)) :
    ramifiedPlaceCount k₀ K₀ = ramifiedPlaceCount k K := by
  have hcomm_symm : ∀ y : k, eK.symm (algebraMap k K y) = algebraMap k₀ K₀ (ek.symm y) := fun y ↦ by
    apply eK.injective
    rw [eK.apply_symm_apply, hcomm (ek.symm y), ek.apply_symm_apply]
  exact le_antisymm (ramifiedPlaceCount_le_of_ringEquiv ek eK hcomm)
    (ramifiedPlaceCount_le_of_ringEquiv ek.symm eK.symm hcomm_symm)

end Transport

section ChevalleyFormula

private theorem units_smul_eq_mapAlgEquiv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) (u : (𝓞 K)ˣ) :
    σ • u = Units.map (RingOfIntegers.mapAlgEquiv σ).toMonoidHom u := by
  apply Units.ext; apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K (σ • (u : 𝓞 K)) =
    algebraMap (𝓞 K) K (RingOfIntegers.mapAlgEquiv σ (u : 𝓞 K))
  rw [NumberField.algebraMap_smul_eq_apply]; rfl

private theorem exists_unit_ringOfIntegers_of_eq_algebraMap {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (u : (𝓞 K)ˣ) (c : k)
    (hc : ((u : 𝓞 K) : K) = algebraMap k K c) :
    ∃ a : (𝓞 k)ˣ, algebraMap (𝓞 k) k (a : 𝓞 k) = c ∧
      Units.map (algebraMap (𝓞 k) (𝓞 K) : 𝓞 k →+* 𝓞 K).toMonoidHom a = u := by
  have hc0 : c ≠ 0 := fun h0 ↦
    (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) (by rw [h0, map_zero] at hc; exact hc)
  have hint_c : IsIntegral ℤ c := by
    rw [← isIntegral_algebraMap_iff (A := k) (B := K), ← hc]; exact (u : 𝓞 K).property
  have hc_inv : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap k K c⁻¹ := by
    have hmul : (((u : 𝓞 K) : K)) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [hc] at hmul; rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hmul
  have hint_cinv : IsIntegral ℤ c⁻¹ := by
    rw [← isIntegral_algebraMap_iff (A := k) (B := K), ← hc_inv]
    exact ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K).property
  let c₀ : 𝓞 k := ⟨c, hint_c⟩; let d₀ : 𝓞 k := ⟨c⁻¹, hint_cinv⟩
  refine ⟨⟨c₀, d₀, RingOfIntegers.ext (mul_inv_cancel₀ hc0),
    RingOfIntegers.ext (inv_mul_cancel₀ hc0)⟩, rfl, Units.ext (RingOfIntegers.ext ?_)⟩
  change algebraMap (𝓞 K) K (algebraMap (𝓞 k) (𝓞 K) c₀) = ((u : 𝓞 K) : K)
  rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K, hc]; rfl

private noncomputable def unitNormSubgroup (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Subgroup (𝓞 k)ˣ :=
  (Subgroup.map (TauCeti.Algebra.normUnits k : Kˣ →* kˣ)
    (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom).range).comap
    (Units.map (algebraMap (𝓞 k) k : 𝓞 k →+* k).toMonoidHom)

private theorem mem_unitNormSubgroup_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    (u : (𝓞 k)ˣ) :
    u ∈ unitNormSubgroup k K ↔
      ∃ v : (𝓞 K)ˣ, Algebra.norm k (v : K) = algebraMap (𝓞 k) k (u : 𝓞 k) := by
  simp only [unitNormSubgroup, Subgroup.mem_comap, Subgroup.mem_map, MonoidHom.mem_range,
    Units.ext_iff, TauCeti.Algebra.coe_normUnits, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨x, ⟨v, hvx⟩, hv⟩
    exact ⟨v, hvx.symm ▸ hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v, ⟨v, rfl⟩, hv⟩

private theorem unitNormSubgroup_le_normUnitsSubgroup (k K : Type*) [Field k] [Field K]
    [Algebra k K] : unitNormSubgroup k K ≤ normUnitsSubgroup k K := by
  intro u hu
  rw [mem_normUnitsSubgroup_iff]
  obtain ⟨v, hv⟩ := (mem_unitNormSubgroup_iff u).mp hu
  exact ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v, hv⟩

private noncomputable def unitNormKer (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Subgroup (𝓞 K)ˣ :=
  ((TauCeti.Algebra.normUnits k : Kˣ →* kˣ).comp
    (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom)).ker

private theorem mem_unitNormKer_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    (u : (𝓞 K)ˣ) : u ∈ unitNormKer k K ↔ Algebra.norm k (u : K) = 1 := by
  simp [unitNormKer, Units.ext_iff]

private noncomputable def unitCoboundaryHom {k K : Type*} [Field k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) : (𝓞 K)ˣ →* (𝓞 K)ˣ where
  toFun v := Units.map (RingOfIntegers.mapAlgEquiv σ).toMonoidHom v / v
  map_one' := by simp
  map_mul' v₁ v₂ := by simp only [map_mul]; exact mul_div_mul_comm _ _ _ _

private noncomputable def unitCoboundarySubgroup (k K : Type*) [Field k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) : Subgroup (𝓞 K)ˣ :=
  (unitCoboundaryHom σ).range

private theorem unitCoboundarySubgroup_le_unitNormKer {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) :
    unitCoboundarySubgroup k K σ ≤ unitNormKer k K := by
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  rintro _ ⟨v, rfl⟩
  rw [mem_unitNormKer_iff]
  apply (algebraMap k K).injective
  rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, map_one]
  have hval : ((unitCoboundaryHom σ v : 𝓞 K) : K) = σ (v : K) / (v : K) := by
    have hd := congrArg (fun z : Kˣ ↦ (z : K))
      (map_div (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom)
        (Units.map (RingOfIntegers.mapAlgEquiv σ).toMonoidHom v) v)
    rw [Units.val_div_eq_div_val] at hd
    exact hd
  change ((unitCoboundaryHom σ v : 𝓞 K) : K) * σ ((unitCoboundaryHom σ v : 𝓞 K) : K) = 1
  rw [hval, map_div₀]
  have hσσ : σ (σ (v : K)) = (v : K) := by
    have hmul := DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self k K σ) (v : K)
    rw [AlgEquiv.mul_apply, AlgEquiv.one_apply] at hmul
    exact hmul
  rw [hσσ]
  have hv0 : (v : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero
  have hσv0 : σ (v : K) ≠ 0 := (map_ne_zero _).mpr hv0
  field_simp [hv0, hσv0]

private theorem tateCohomology_units_cards {k K : Type} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) :
    2 * (unitNormSubgroup k K).index =
      Nat.card (unitNormKer k K ⧸
          (unitCoboundarySubgroup k K σ).subgroupOf (unitNormKer k K)) *
        2 ^ Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K} := by
  classical
  have : Module.Finite k K := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  have : IsGalois k K := Algebra.IsQuadraticExtension.isGalois k K
  have hcard : Nat.card (K ≃ₐ[k] K) = 2 := Algebra.IsQuadraticExtension.card_algEquiv_eq_two k K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (K ≃ₐ[k] K) := isCyclic_of_prime_card hcard
  let M : Rep ℤ (K ≃ₐ[k] K) := Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ
  let ofU : (𝓞 K)ˣ → ↑M := fun u ↦ @Additive.ofMul (𝓞 K)ˣ u
  let toU : ↑M → (𝓞 K)ˣ := fun x ↦ @Additive.toMul (𝓞 K)ˣ x
  have hofU_inj : Function.Injective ofU := (@Additive.ofMul (𝓞 K)ˣ).injective
  have hofU_one : ofU 1 = 0 := rfl
  have hofU_mul (x y : (𝓞 K)ˣ) : ofU (x * y) = ofU x + ofU y := ofMul_mul x y
  have hq : TateCohomology.herbrandQuotient M =
      (2 : ℚ) ^ Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K} / 2 := by
    rw [TauCeti.ClassFieldTheory.herbrandQuotient_units, hdeg, Nat.cast_ofNat,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hq_ne : TateCohomology.herbrandQuotient M ≠ 0 := by rw [hq]; positivity
  obtain ⟨hfin0, hfin1⟩ :=
    TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero hq_ne
  have hgen : ∀ τ : K ≃ₐ[k] K, τ ∈ Subgroup.zpowers σ := fun τ ↦ by
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k K hσ τ with hτ | hτ
    · rw [hτ]; exact one_mem _
    · rw [hτ]; exact Subgroup.mem_zpowers σ
  have hρ (τ : K ≃ₐ[k] K) (u : (𝓞 K)ˣ) : (M.ρ τ) (ofU u) = ofU (τ • u) := by
    have h := Rep.ofMulDistribMulAction_ρ_apply_apply (M := K ≃ₐ[k] K) (G := (𝓞 K)ˣ) τ
      (@Additive.ofMul (𝓞 K)ˣ u)
    rw [toMul_ofMul] at h
    exact h
  have hnorm_apply (v : (𝓞 K)ˣ) : M.ρ.norm (ofU v) = ofU (v * (σ • v)) := by
    apply (@Additive.toMul (𝓞 K)ˣ).injective
    change Additive.toMul
      ((Representation.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).norm (Additive.ofMul v)) =
      v * (σ • v)
    rw [Representation.norm_ofMulDistribMulAction_eq,
      Algebra.IsQuadraticExtension.univ_eq_pair k K hσ, Finset.prod_pair hσ.symm, one_smul]
    rfl
  let incl : (𝓞 k)ˣ →* (𝓞 K)ˣ :=
    Units.map (algebraMap (𝓞 k) (𝓞 K) : 𝓞 k →+* 𝓞 K).toMonoidHom
  have hincl_inv (a : (𝓞 k)ˣ) : ofU (incl a) ∈ M.ρ.invariants := fun τ ↦ by
    rw [hρ]; congr 1; rw [units_smul_eq_mapAlgEquiv]
    apply Units.ext; apply RingOfIntegers.ext
    change τ (algebraMap k K (algebraMap (𝓞 k) k (a : 𝓞 k))) =
      algebraMap k K (algebraMap (𝓞 k) k (a : 𝓞 k))
    exact τ.commutes _
  let h0π := CategoryTheory.ConcreteCategory.hom (TateCohomology.H0π M)
  let π₀ : (𝓞 k)ˣ →* Multiplicative (_root_.tateCohomology M 0) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (h0π ⟨ofU (incl a), hincl_inv a⟩)
      map_one' := by
        rw [← ofAdd_zero, ← map_zero h0π]
        exact congrArg (Multiplicative.ofAdd ∘ h0π)
          (Subtype.ext (show ofU (incl 1) = 0 from by rw [map_one, hofU_one]))
      map_mul' := fun a b ↦ by
        rw [← ofAdd_add, ← map_add h0π]
        exact congrArg (Multiplicative.ofAdd ∘ h0π)
          (Subtype.ext (show ofU (incl (a * b)) = ofU (incl a) + ofU (incl b) from by
            rw [map_mul, hofU_mul])) }
  have hπ₀_surj : Function.Surjective π₀ := by
    intro q
    have hsurj : ∀ q0 : _root_.tateCohomology M 0,
        ∃ a : (𝓞 k)ˣ, h0π ⟨ofU (incl a), hincl_inv a⟩ = q0 := by
      intro q0
      refine TateCohomology.H0_induction_on q0 fun y ↦ ?_
      have hσy : σ • toU y.val = toU y.val := by
        have hyσ := y.property σ
        change (M.ρ σ) (ofU (toU y.val)) = ofU (toU y.val) at hyσ
        rw [hρ] at hyσ
        exact hofU_inj hyσ
      have hσK : σ ((toU y.val : 𝓞 K) : K) = ((toU y.val : 𝓞 K) : K) := by
        rw [← NumberField.algebraMap_smul_eq_apply]
        exact congrArg (fun w : (𝓞 K)ˣ ↦ ((w : 𝓞 K) : K)) hσy
      obtain ⟨c, hc⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self k K hσ).mpr hσK
      obtain ⟨a, _, ha⟩ := exists_unit_ringOfIntegers_of_eq_algebraMap (toU y.val) c hc.symm
      refine ⟨a, ?_⟩
      exact congrArg h0π (Subtype.ext (by change ofU (incl a) = ofU (toU y.val); rw [ha]))
    obtain ⟨a, ha⟩ := hsurj (Multiplicative.toAdd q)
    exact ⟨a, Multiplicative.toAdd.injective (by simpa [π₀] using ha)⟩
  have hπ₀_ker : π₀.ker = unitNormSubgroup k K := by
    ext a
    rw [MonoidHom.mem_ker, mem_unitNormSubgroup_iff]
    change Multiplicative.ofAdd (h0π ⟨ofU (incl a), hincl_inv a⟩) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, TateCohomology.H0π_eq_zero_iff,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨toU x, ?_⟩
      have hx' := hnorm_apply (toU x)
      rw [show ofU (toU x) = x from rfl, hx] at hx'
      have hxmul : toU x * (σ • toU x) = incl a := hofU_inj hx'.symm
      apply (algebraMap k K).injective
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ]
      have hK := congrArg (fun u : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (u : 𝓞 K)) hxmul
      rw [Units.val_mul, map_mul, units_smul_eq_mapAlgEquiv] at hK
      have hK' : algebraMap (𝓞 K) K (toU x : 𝓞 K) *
          σ (algebraMap (𝓞 K) K (toU x : 𝓞 K)) = algebraMap (𝓞 K) K (incl a : 𝓞 K) := by
        convert hK using 2
        rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap]
        rfl
      simpa [incl, ← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K,
        IsScalarTower.algebraMap_apply (𝓞 k) k K] using hK'
    · rintro ⟨v, hv⟩
      refine ⟨ofU v, ?_⟩
      rw [hnorm_apply]; congr 1; apply Units.ext; apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [Units.val_mul, map_mul, units_smul_eq_mapAlgEquiv]
      change (v : K) * σ (v : K) = algebraMap k K (algebraMap (𝓞 k) k (a : 𝓞 k))
      rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, hv]
  have hcard0 : Nat.card (_root_.tateCohomology M 0) = (unitNormSubgroup k K).index := by
    have he0 := (QuotientGroup.quotientMulEquivOfEq hπ₀_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π₀ hπ₀_surj)
    rw [Subgroup.index_eq_card, Nat.card_congr he0.toEquiv, Nat.card_congr Multiplicative.toAdd]
  have hnorm_mem_ker (u : (𝓞 K)ˣ) : ofU u ∈ LinearMap.ker M.ρ.norm ↔ u ∈ unitNormKer k K := by
    rw [LinearMap.mem_ker, mem_unitNormKer_iff, hnorm_apply, ← hofU_one, hofU_inj.eq_iff]
    constructor
    · intro h
      apply (algebraMap k K).injective
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, map_one]
      have hK := congrArg (fun w : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (w : 𝓞 K)) h
      rw [Units.val_mul, map_mul, units_smul_eq_mapAlgEquiv, Units.val_one, map_one] at hK
      change ((u : 𝓞 K) : K) * σ ((u : 𝓞 K) : K) = 1 at hK
      exact hK
    · intro h
      apply Units.ext; apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [Units.val_mul, map_mul, units_smul_eq_mapAlgEquiv]
      change (u : K) * σ (u : K) = 1
      rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, h, map_one]
  let h1π := CategoryTheory.ConcreteCategory.hom (TateCohomology.HNegOneπ M)
  let π₁ : unitNormKer k K →* Multiplicative (_root_.tateCohomology M (-1)) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (h1π ⟨ofU u.val, (hnorm_mem_ker u.val).mpr u.property⟩)
      map_one' := by rw [← ofAdd_zero, ← map_zero h1π]; congr 2
      map_mul' := fun u₁ u₂ ↦ by rw [← ofAdd_add, ← map_add h1π]; congr 2 }
  have hπ₁_surj : Function.Surjective π₁ := by
    intro q
    have hsurj : ∀ q1 : _root_.tateCohomology M (-1),
        ∃ u : unitNormKer k K,
          h1π ⟨ofU u.val, (hnorm_mem_ker u.val).mpr u.property⟩ = q1 := fun q1 ↦
      TateCohomology.HNegOne_induction_on q1 fun x ↦
        ⟨⟨toU x.val, (hnorm_mem_ker (toU x.val)).mp x.property⟩, by congr 1⟩
    obtain ⟨u, hu⟩ := hsurj (Multiplicative.toAdd q)
    exact ⟨u, Multiplicative.toAdd.injective (by simpa [π₁] using hu)⟩
  have hcoinv_eq : Representation.Coinvariants.ker M.ρ =
      LinearMap.range (M.ρ σ - LinearMap.id) :=
    Representation.coinvariantsKer_eq_range_of_forall_mem_zpowers M.ρ σ hgen
  have hπ₁_ker : π₁.ker = (unitCoboundarySubgroup k K σ).subgroupOf (unitNormKer k K) := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change Multiplicative.ofAdd (h1π ⟨ofU u.val, (hnorm_mem_ker u.val).mpr u.property⟩) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, TateCohomology.HNegOneπ_eq_zero_iff,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, hcoinv_eq,
      LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨toU y, ?_⟩
      rw [LinearMap.sub_apply, LinearMap.id_apply] at hy
      have hdiff : (M.ρ σ) y - y = ofU (unitCoboundaryHom σ (toU y)) := by
        rw [show (M.ρ σ) y - y = ofU (σ • toU y) - ofU (toU y) from by
          change (M.ρ σ) (ofU (toU y)) - ofU (toU y) = _; rw [hρ]]
        rw [show ofU (σ • toU y) - ofU (toU y) = ofU (σ • toU y / toU y) from
          (ofMul_div _ _).symm, units_smul_eq_mapAlgEquiv]
        rfl
      rw [hdiff] at hy
      exact (@Additive.ofMul (𝓞 K)ˣ).injective hy
    · rintro ⟨v, hv⟩
      refine ⟨ofU v, ?_⟩
      rw [LinearMap.sub_apply, LinearMap.id_apply, hρ,
        show ofU (σ • v) - ofU v = ofU (σ • v / v) from (ofMul_div _ _).symm,
        units_smul_eq_mapAlgEquiv]
      exact congrArg ofU hv
  have hcard1 : Nat.card (_root_.tateCohomology M (-1)) =
      Nat.card (unitNormKer k K ⧸
        (unitCoboundarySubgroup k K σ).subgroupOf (unitNormKer k K)) := by
    have he1 := (QuotientGroup.quotientMulEquivOfEq hπ₁_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj)
    rw [Nat.card_congr he1.toEquiv, Nat.card_congr Multiplicative.toAdd]
  have hne1 : (Nat.card (_root_.tateCohomology M (-1)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [TateCohomology.herbrandQuotient_def] at hq
  have hQ : (2 : ℚ) * Nat.card (_root_.tateCohomology M 0) =
      Nat.card (_root_.tateCohomology M (-1)) *
        (2 : ℚ) ^ Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K} := by
    field_simp [hne1] at hq ⊢; linarith
  rw [hcard0, hcard1] at hQ
  exact_mod_cast hQ

private theorem fixedPrincipalSubgroup_relIndex {k K : Type} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) :
    2 ^ (Chebotarev.ramifiedPrimes k K).card * NumberField.classNumber k =
      Nat.card (Subgroup.map (ClassGroup.mk K) (fixedFracSubgroup σ)) *
        Nat.card (unitNormKer k K ⧸
          (unitCoboundarySubgroup k K σ).subgroupOf (unitNormKer k K)) := by
  classical
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  let G₀ := fixedFracSubgroup σ
  let P_K : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ := (toPrincipalIdeal (𝓞 K) K).range
  let extPk : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    ((extFrac k K).comp (toPrincipalIdeal (𝓞 k) k)).range
  have hextPk_le_G₀ : extPk ≤ G₀ := by
    rintro _ ⟨x, rfl⟩
    exact (mem_fixedFracSubgroup_iff σ _).mpr (fracGal_extFrac σ _)
  have hextPk_le_PK : extPk ≤ P_K := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.comp_apply, extFrac_toPrincipalIdeal]
    exact ⟨_, rfl⟩
  let H₁ : Subgroup G₀ := extPk.subgroupOf G₀
  let H₂ : Subgroup G₀ := P_K.subgroupOf G₀
  let H₃ : Subgroup G₀ := (extFrac k K).range.subgroupOf G₀
  have h12 : H₁ ≤ H₂ := Subgroup.subgroupOf_mono G₀ hextPk_le_PK
  have h13 : H₁ ≤ H₃ := by
    intro A hA
    rw [Subgroup.mem_subgroupOf] at hA ⊢
    rcases hA with ⟨x, hx⟩
    exact ⟨toPrincipalIdeal (𝓞 k) k x, hx⟩
  obtain ⟨hinj, hle, hidx3⟩ := extFrac_injective_and_index hdeg hσ
  have htower1 : H₁.relIndex H₂ * H₂.index = H₁.index := Subgroup.relIndex_mul_index h12
  have htower2 : H₁.relIndex H₃ * H₃.index = H₁.index := Subgroup.relIndex_mul_index h13
  let C₀ := Subgroup.map (ClassGroup.mk K) G₀
  let mkRes : G₀ →* C₀ :=
    ((ClassGroup.mk K).comp G₀.subtype).codRestrict C₀ fun A ↦ ⟨A.val, A.property, rfl⟩
  have hmkRes_surj : Function.Surjective mkRes := by
    rintro ⟨_, A, hA, rfl⟩
    exact ⟨⟨A, hA⟩, rfl⟩
  have hmkRes_ker : mkRes.ker = H₂ := by
    ext A
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    change ClassGroup.mk K A.val = 1 ↔ A.val ∈ (toPrincipalIdeal (𝓞 K) K).range
    rw [ClassGroup.mk_eq_one_iff_exists]
    rfl
  have hcard_H₂ : H₂.index = Nat.card C₀ := by
    have e := (QuotientGroup.quotientMulEquivOfEq hmkRes_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective mkRes hmkRes_surj)
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv]
  let e_ext : (FractionalIdeal (𝓞 k)⁰ k)ˣ ≃* H₃ :=
    { toFun := fun J ↦ ⟨⟨extFrac k K J, hle ⟨J, rfl⟩⟩, ⟨J, rfl⟩⟩
      invFun := fun A ↦ Classical.choose A.property
      left_inv := fun J ↦ hinj (Classical.choose_spec
        (⟨J, rfl⟩ : extFrac k K J ∈ (extFrac k K).range))
      right_inv := fun A ↦ Subtype.ext (Subtype.ext (Classical.choose_spec A.property))
      map_mul' := fun J₁ J₂ ↦ Subtype.ext (Subtype.ext (map_mul (extFrac k K) J₁ J₂)) }
  have he_ext_img : Subgroup.map e_ext.toMonoidHom (toPrincipalIdeal (𝓞 k) k).range =
      H₁.subgroupOf H₃ := by
    ext ⟨⟨A, hAG⟩, hA3⟩
    rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨J, ⟨x, rfl⟩, hJ⟩
      have hval := congrArg (fun z : H₃ ↦ (z.val : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) hJ
      refine ⟨x, ?_⟩
      simpa [e_ext] using hval
    · rintro ⟨x, hx⟩
      refine ⟨toPrincipalIdeal (𝓞 k) k x, ⟨x, rfl⟩, Subtype.ext (Subtype.ext ?_)⟩
      simpa [e_ext] using hx
  have hcard_H₃_rel : H₁.relIndex H₃ = NumberField.classNumber k := by
    have e := (QuotientGroup.congr (toPrincipalIdeal (𝓞 k) k).range (H₁.subgroupOf H₃)
      e_ext he_ext_img).symm.trans (ClassGroup.equiv k).symm
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr e.toEquiv,
      NumberField.classNumber, Nat.card_eq_fintype_card]
  have hψ_aux : ∀ I : H₂, ∃ u : unitNormKer k K, ∃ α : Kˣ,
      toPrincipalIdeal (𝓞 K) K α = I.val.val ∧
      Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom u.val =
        Units.map σ.toMonoidHom α / α := by
    intro I
    obtain ⟨α, hα⟩ := I.property
    change toPrincipalIdeal (𝓞 K) K α = I.val.val at hα
    have hfix : fracGal σ I.val.val = I.val.val :=
      (mem_fixedFracSubgroup_iff σ I.val.val).mp I.val.property
    rw [← hα, fracGal_toPrincipalIdeal] at hfix
    have h1 : toPrincipalIdeal (𝓞 K) K (Units.map σ.toMonoidHom α / α) = 1 := by
      rw [map_div, hfix, div_self']
    obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp h1
    have hu_ker : u ∈ unitNormKer k K := by
      rw [mem_unitNormKer_iff]
      apply (algebraMap k K).injective
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, map_one]
      have huK : ((u : 𝓞 K) : K) = σ (α : K) / (α : K) := by
        simpa [Units.ext_iff] using congrArg (fun z : Kˣ ↦ (z : K)) hu
      have hσσ : σ (σ (α : K)) = (α : K) := by
        have hmul := DFunLike.congr_fun
          (Algebra.IsQuadraticExtension.algEquiv_mul_self k K σ) (α : K)
        rw [AlgEquiv.mul_apply, AlgEquiv.one_apply] at hmul; exact hmul
      change ((u : 𝓞 K) : K) * σ ((u : 𝓞 K) : K) = 1
      rw [huK, map_div₀, hσσ]
      have hα0 : (α : K) ≠ 0 := α.ne_zero
      have hσα0 : σ (α : K) ≠ 0 := (map_ne_zero _).mpr hα0
      field_simp [hα0, hσα0]
    exact ⟨⟨u, hu_ker⟩, α, hα, hu⟩
  let B₁ := (unitCoboundarySubgroup k K σ).subgroupOf (unitNormKer k K)
  have hψ_well : ∀ (I : H₂) (α₁ α₂ : Kˣ) (u₁ u₂ : unitNormKer k K),
      toPrincipalIdeal (𝓞 K) K α₁ = I.val.val → toPrincipalIdeal (𝓞 K) K α₂ = I.val.val →
      Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom u₁.val =
        Units.map σ.toMonoidHom α₁ / α₁ →
      Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom u₂.val =
        Units.map σ.toMonoidHom α₂ / α₂ →
      (QuotientGroup.mk u₁ : unitNormKer k K ⧸ B₁) = QuotientGroup.mk u₂ := by
    intro I α₁ α₂ u₁ u₂ h₁ h₂ hu₁ hu₂
    have h12' : toPrincipalIdeal (𝓞 K) K (α₁ / α₂) = 1 := by
      rw [map_div, h₁, h₂, div_self']
    obtain ⟨v, hv⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp h12'
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, unitCoboundarySubgroup, MonoidHom.mem_range]
    refine ⟨v⁻¹, (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)) ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_inv, map_mul, Units.ext_iff,
      Units.val_inv_eq_inv_val, Units.val_mul]
    have hu₁K : ((u₁.val : 𝓞 K) : K) = σ (α₁ : K) / (α₁ : K) := by
      have h := congrArg (fun z : Kˣ ↦ (z : K)) hu₁
      rw [Units.val_div_eq_div_val] at h
      exact h
    have hu₂K : ((u₂.val : 𝓞 K) : K) = σ (α₂ : K) / (α₂ : K) := by
      have h := congrArg (fun z : Kˣ ↦ (z : K)) hu₂
      rw [Units.val_div_eq_div_val] at h
      exact h
    have hvK : ((v : 𝓞 K) : K) = (α₁ : K) / (α₂ : K) := by
      have h := congrArg (fun z : Kˣ ↦ (z : K)) hv
      rw [Units.val_div_eq_div_val] at h
      exact h
    have hLHS : ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom
        (unitCoboundaryHom σ v) : Kˣ) : K) = σ (v : K) / (v : K) := by
      have hd := congrArg (fun z : Kˣ ↦ (z : K))
        (map_div (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom)
          (Units.map (RingOfIntegers.mapAlgEquiv σ).toMonoidHom v) v)
      rw [Units.val_div_eq_div_val] at hd
      exact hd
    rw [hLHS, ← RingOfIntegers.coe_eq_algebraMap (v : 𝓞 K), hvK, map_div₀]
    change _ = ((u₁.val : 𝓞 K) : K)⁻¹ * ((u₂.val : 𝓞 K) : K)
    rw [hu₁K, hu₂K]
    have ha1 : (α₁ : K) ≠ 0 := α₁.ne_zero
    have ha2 : (α₂ : K) ≠ 0 := α₂.ne_zero
    have hsa1 : σ (α₁ : K) ≠ 0 := (map_ne_zero _).mpr ha1
    have hsa2 : σ (α₂ : K) ≠ 0 := (map_ne_zero _).mpr ha2
    field_simp [ha1, ha2, hsa1, hsa2]
  let ψ : H₂ →* unitNormKer k K ⧸ B₁ :=
    { toFun := fun I ↦ QuotientGroup.mk (Classical.choose (hψ_aux I))
      map_one' := by
        obtain ⟨α, hα, hu⟩ := Classical.choose_spec (hψ_aux 1)
        exact hψ_well 1 α 1 _ 1 hα (map_one _) hu (by simp)
      map_mul' := fun I₁ I₂ ↦ by
        obtain ⟨α₁, hα₁, hu₁⟩ := Classical.choose_spec (hψ_aux I₁)
        obtain ⟨α₂, hα₂, hu₂⟩ := Classical.choose_spec (hψ_aux I₂)
        obtain ⟨α₃, hα₃, hu₃⟩ := Classical.choose_spec (hψ_aux (I₁ * I₂))
        have hmul : toPrincipalIdeal (𝓞 K) K (α₁ * α₂) = (I₁ * I₂).val.val := by
          rw [map_mul, hα₁, hα₂]; rfl
        have humul : Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom
            (Classical.choose (hψ_aux I₁) * Classical.choose (hψ_aux I₂)).val =
            Units.map σ.toMonoidHom (α₁ * α₂) / (α₁ * α₂) := by
          simp only [Subgroup.coe_mul, map_mul, hu₁, hu₂, ← mul_div_mul_comm]
        exact (hψ_well (I₁ * I₂) (α₁ * α₂) α₃ _ _ hmul hα₃ humul hu₃).symm }
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    let x : Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom u.val
    have hx_norm : Algebra.norm k (x : K) = 1 := (mem_unitNormKer_iff u.val).mp u.property
    obtain ⟨α, hα⟩ := hilbert90_quadratic hdeg hσ hx_norm
    let A : (FractionalIdeal (𝓞 K)⁰ K)ˣ := toPrincipalIdeal (𝓞 K) K α
    have hA_fix : A ∈ G₀ := by
      rw [mem_fixedFracSubgroup_iff]
      have h1 : toPrincipalIdeal (𝓞 K) K (Units.map σ.toMonoidHom α / α) = 1 := by
        rw [hα]
        exact (FractionalIdeal.toPrincipalIdeal_eq_one_iff x).mpr ⟨u.val, rfl⟩
      rw [map_div, ← fracGal_toPrincipalIdeal] at h1
      exact div_eq_one.mp h1
    have hA_PK : (⟨A, hA_fix⟩ : G₀) ∈ H₂ := ⟨α, rfl⟩
    refine ⟨⟨⟨A, hA_fix⟩, hA_PK⟩, ?_⟩
    obtain ⟨α', hα', hu'⟩ := Classical.choose_spec (hψ_aux ⟨⟨A, hA_fix⟩, hA_PK⟩)
    exact (hψ_well _ α α' u _ rfl hα' hα.symm hu').symm
  have hψ_ker : ψ.ker = H₁.subgroupOf H₂ := by
    ext ⟨A, hA⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    let u₀ := Classical.choose (hψ_aux ⟨A, hA⟩)
    obtain ⟨α, hα, hu⟩ := Classical.choose_spec (hψ_aux ⟨A, hA⟩)
    change QuotientGroup.mk u₀ = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    change u₀ ∈ B₁ ↔ A.val ∈ extPk
    constructor
    · intro hmem
      rw [Subgroup.mem_subgroupOf, unitCoboundarySubgroup, MonoidHom.mem_range] at hmem
      obtain ⟨v, hv⟩ := hmem
      let β : Kˣ := α / Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v
      have hβ_fix : σ (β : K) = (β : K) := by
        have hvK : σ (v : K) / (v : K) = σ (α : K) / (α : K) := by
          have h1 := congrArg (fun w : (𝓞 K)ˣ ↦ ((w : 𝓞 K) : K)) hv
          have h2 := congrArg (fun z : Kˣ ↦ (z : K)) hu
          have hLHS : ((unitCoboundaryHom σ v : 𝓞 K) : K) = σ (v : K) / (v : K) := by
            have hd := congrArg (fun z : Kˣ ↦ (z : K))
              (map_div (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom)
                (Units.map (RingOfIntegers.mapAlgEquiv σ).toMonoidHom v) v)
            rw [Units.val_div_eq_div_val] at hd
            exact hd
          have hRHS : ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom u₀.val : Kˣ) : K) =
              ((u₀.val : 𝓞 K) : K) := rfl
          rw [← hLHS, h1, ← hRHS, h2]
          simp [Units.val_div_eq_div_val]
        have hβK : (β : K) = (α : K) / (v : K) := by simp [β, Units.val_div_eq_div_val]
        rw [hβK, map_div₀]
        have ha0 : (α : K) ≠ 0 := α.ne_zero
        have hv0 : (v : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero
        have hsa0 : σ (α : K) ≠ 0 := (map_ne_zero _).mpr ha0
        have hsv0 : σ (v : K) ≠ 0 := (map_ne_zero _).mpr hv0
        rw [div_eq_div_iff hsv0 hv0]
        rw [div_eq_div_iff hv0 ha0] at hvK
        linear_combination -hvK
      obtain ⟨c, hc⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self k K hσ).mpr hβ_fix
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, map_zero] at hc; exact β.ne_zero hc.symm
      refine ⟨Units.mk0 c hc0, ?_⟩
      rw [MonoidHom.comp_apply, extFrac_toPrincipalIdeal]
      have hβ_eq : Units.map (algebraMap k K : k →* K) (Units.mk0 c hc0) = β := Units.ext hc
      have hv1 : toPrincipalIdeal (𝓞 K) K
          (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v) = 1 :=
        (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ⟨v, Units.ext rfl⟩
      rw [hβ_eq, show β = α / Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v from rfl,
        map_div, hα, hv1, div_one]
    · rintro ⟨c, hc⟩
      rw [MonoidHom.comp_apply, extFrac_toPrincipalIdeal] at hc
      have h1 : (QuotientGroup.mk u₀ : unitNormKer k K ⧸ B₁) = QuotientGroup.mk 1 :=
        hψ_well ⟨A, hA⟩ α (Units.map (algebraMap k K : k →* K) c) _ 1 hα hc hu (by
          ext; simp [AlgEquiv.commutes])
      rw [QuotientGroup.mk_one] at h1
      rw [QuotientGroup.eq_one_iff] at h1
      exact h1
  have hcard_H₂_rel : H₁.relIndex H₂ = Nat.card (unitNormKer k K ⧸ B₁) := by
    have e := (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr e.toEquiv]
  rw [← hcard_H₃_rel, ← hidx3, mul_comm H₃.index, htower2, ← htower1, hcard_H₂, hcard_H₂_rel,
    mul_comm]

private theorem classGroup_mulEquiv_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    (C : ClassGroup (𝓞 K)) :
    ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[k] K)).toRingEquiv C = C := by
  have h1 : (RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[k] K)).toRingEquiv =
      RingEquiv.refl (𝓞 K) := RingEquiv.ext fun _ ↦ rfl
  rw [h1, ClassGroup.mulEquiv_refl]
  rfl

private theorem ambiguousClassSubgroup_card_eq_card_map_mul_relIndex {k K : Type} [Field k]
    [Field K] [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) :
    Nat.card (ambiguousClassSubgroup k K) =
      Nat.card (Subgroup.map (ClassGroup.mk K) (fixedFracSubgroup σ)) *
        (unitNormSubgroup k K).relIndex (normUnitsSubgroup k K) := by
  classical
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  let G₀ := fixedFracSubgroup σ
  let C₀ := Subgroup.map (ClassGroup.mk K) G₀
  have hC₀_le : C₀ ≤ ambiguousClassSubgroup k K := by
    rintro _ ⟨A, hA, rfl⟩
    rw [mem_ambiguousClassSubgroup_iff]
    intro τ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k K hσ τ with hτ | hτ
    · rw [hτ]; exact classGroup_mulEquiv_one _
    · rw [hτ, ← classGroupMk_fracGal, (mem_fixedFracSubgroup_iff σ A).mp hA]
  have hrep_aux : ∀ C : ambiguousClassSubgroup k K, ∃ u : normUnitsSubgroup k K,
      ∃ (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Kˣ),
        ClassGroup.mk K A = C.val ∧ fracGal σ A / A = toPrincipalIdeal (𝓞 K) K x ∧
        Algebra.norm k (x : K) = algebraMap (𝓞 k) k (u.val : 𝓞 k) := by
    intro C
    obtain ⟨A, hA⟩ := ClassGroup.induction K (P := fun c ↦ ∃ A, ClassGroup.mk K A = c)
      (fun A ↦ ⟨A, rfl⟩) C.val
    have hCσ := (mem_ambiguousClassSubgroup_iff k K C.val).mp C.property σ
    have hmk : ClassGroup.mk K (fracGal σ A / A) = 1 := by
      rw [map_div, classGroupMk_fracGal, hA, hCσ, div_self']
    obtain ⟨x, hx⟩ := ClassGroup.mk_eq_one_iff_exists.mp hmk
    have hprod1 : toPrincipalIdeal (𝓞 K) K (x * Units.map σ.toMonoidHom x) = 1 := by
      rw [map_mul, ← fracGal_toPrincipalIdeal, hx, map_div, fracGal_involutive hdeg σ A,
        div_mul_div_cancel', div_self']
    obtain ⟨uK, huK⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hprod1
    have huK_eq : ((uK : 𝓞 K) : K) = algebraMap k K (Algebra.norm k (x : K)) := by
      have h1 := congrArg (fun z : Kˣ ↦ (z : K)) huK
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ]
      simpa using h1
    obtain ⟨u, hu_eq, _⟩ := exists_unit_ringOfIntegers_of_eq_algebraMap uK _ huK_eq
    exact ⟨⟨u, (mem_normUnitsSubgroup_iff k K u).mpr ⟨x, hu_eq.symm⟩⟩,
      A, x, hA, hx.symm, hu_eq.symm⟩
  let Q_U := normUnitsSubgroup k K ⧸ (unitNormSubgroup k K).subgroupOf (normUnitsSubgroup k K)
  have hδ_well : ∀ (C : ambiguousClassSubgroup k K)
      (A₁ A₂ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x₁ x₂ : Kˣ) (u₁ u₂ : normUnitsSubgroup k K),
      ClassGroup.mk K A₁ = C.val → ClassGroup.mk K A₂ = C.val →
      fracGal σ A₁ / A₁ = toPrincipalIdeal (𝓞 K) K x₁ →
      fracGal σ A₂ / A₂ = toPrincipalIdeal (𝓞 K) K x₂ →
      Algebra.norm k (x₁ : K) = algebraMap (𝓞 k) k (u₁.val : 𝓞 k) →
      Algebra.norm k (x₂ : K) = algebraMap (𝓞 k) k (u₂.val : 𝓞 k) →
      (QuotientGroup.mk u₁ : Q_U) = QuotientGroup.mk u₂ := by
    intro C A₁ A₂ x₁ x₂ u₁ u₂ hA₁ hA₂ hx₁ hx₂ hu₁ hu₂
    have hmk12 : ClassGroup.mk K (A₁ / A₂) = 1 := by rw [map_div, hA₁, hA₂, div_self']
    obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff_exists.mp hmk12
    have hA12 : A₁ = A₂ * toPrincipalIdeal (𝓞 K) K α := by rw [hα, mul_div_cancel]
    have hprin : toPrincipalIdeal (𝓞 K) K (x₁ / (x₂ * (Units.map σ.toMonoidHom α / α))) = 1 := by
      rw [map_div, map_mul, map_div, ← hx₁, ← hx₂, ← fracGal_toPrincipalIdeal, hA12, map_mul,
        mul_div_mul_comm, div_self']
    obtain ⟨v, hv⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hprin
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_unitNormSubgroup_iff]
    refine ⟨v⁻¹, ?_⟩
    have hvK : ((v : 𝓞 K) : K) = (x₁ : K) / ((x₂ : K) * (σ (α : K) / (α : K))) := by
      simpa [Units.ext_iff] using congrArg (fun z : Kˣ ↦ (z : K)) hv
    have hnorm_α : Algebra.norm k (σ (α : K) / (α : K)) = 1 := by
      apply (algebraMap k K).injective
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, map_one]
      have hσσ : σ (σ (α : K)) = (α : K) := by
        have hmul := DFunLike.congr_fun
          (Algebra.IsQuadraticExtension.algEquiv_mul_self k K σ) (α : K)
        rw [AlgEquiv.mul_apply, AlgEquiv.one_apply] at hmul; exact hmul
      rw [map_div₀, hσσ]
      have hα0 : (α : K) ≠ 0 := α.ne_zero
      have hσα0 : σ (α : K) ≠ 0 := (map_ne_zero _).mpr hα0
      field_simp [hα0, hσα0]
    have hx₁_eq : (x₁ : K) = (v : K) * ((x₂ : K) * (σ (α : K) / (α : K))) := by
      have hne : (x₂ : K) * (σ (α : K) / (α : K)) ≠ 0 :=
        mul_ne_zero x₂.ne_zero (div_ne_zero ((map_ne_zero _).mpr α.ne_zero) α.ne_zero)
      exact (div_eq_iff hne).mp hvK.symm
    have hnorm_v : Algebra.norm k (v : K) = Algebra.norm k (x₁ : K) / Algebra.norm k (x₂ : K) := by
      have hnv := congrArg (Algebra.norm k) hx₁_eq
      rw [map_mul, map_mul, hnorm_α, mul_one] at hnv
      have hx₂0 : Algebra.norm k (x₂ : K) ≠ 0 := by
        rw [hu₂]; exact FaithfulSMul.algebraMap_injective (𝓞 k) k |>.ne u₂.val.ne_zero
      exact eq_div_of_mul_eq hx₂0 hnv.symm
    have hvinv : ((v⁻¹ : (𝓞 K)ˣ) : K) =
        (((Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v)⁻¹ : Kˣ) : K) := by
      rw [← map_inv]; rfl
    rw [hvinv, ← TauCeti.Algebra.coe_normUnits, map_inv, Units.val_inv_eq_inv_val,
      TauCeti.Algebra.coe_normUnits]
    change (Algebra.norm k ((v : 𝓞 K) : K))⁻¹ = _
    rw [hnorm_v, inv_div, div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
      map_mul, map_units_inv, hu₁, hu₂, mul_comm]
  let δ : ambiguousClassSubgroup k K →* Q_U :=
    { toFun := fun C ↦ QuotientGroup.mk (Classical.choose (hrep_aux C))
      map_one' := by
        obtain ⟨A, x, hA, hx, hu⟩ := Classical.choose_spec (hrep_aux 1)
        exact hδ_well 1 A 1 x 1 _ 1 hA (map_one _) hx (by simp) hu (by simp)
      map_mul' := fun C₁ C₂ ↦ by
        obtain ⟨A₁, x₁, hA₁, hx₁, hu₁⟩ := Classical.choose_spec (hrep_aux C₁)
        obtain ⟨A₂, x₂, hA₂, hx₂, hu₂⟩ := Classical.choose_spec (hrep_aux C₂)
        obtain ⟨A₃, x₃, hA₃, hx₃, hu₃⟩ := Classical.choose_spec (hrep_aux (C₁ * C₂))
        have hA12 : ClassGroup.mk K (A₁ * A₂) = (C₁ * C₂).val := by rw [map_mul, hA₁, hA₂]; rfl
        have hx12 : fracGal σ (A₁ * A₂) / (A₁ * A₂) = toPrincipalIdeal (𝓞 K) K (x₁ * x₂) := by
          rw [map_mul, mul_div_mul_comm, hx₁, hx₂, map_mul]
        have hu12 : Algebra.norm k ((x₁ * x₂ : Kˣ) : K) =
            algebraMap (𝓞 k) k (((Classical.choose (hrep_aux C₁) *
              Classical.choose (hrep_aux C₂)).val : (𝓞 k)ˣ) : 𝓞 k) := by
          simp only [Units.val_mul, map_mul, Subgroup.coe_mul, hu₁, hu₂]
        exact (hδ_well (C₁ * C₂) (A₁ * A₂) A₃ (x₁ * x₂) x₃ _ _ hA12 hA₃ hx12 hx₃ hu12 hu₃).symm }
  have hδ_surj : Function.Surjective δ := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := (mem_normUnitsSubgroup_iff k K u.val).mp u.property
    let D := toPrincipalIdeal (𝓞 K) K x
    have hD_norm : D * fracGal σ D = 1 := by
      rw [show D = toPrincipalIdeal (𝓞 K) K x from rfl, fracGal_toPrincipalIdeal, ← map_mul]
      refine (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ?_
      refine ⟨Units.map (algebraMap (𝓞 k) (𝓞 K) : 𝓞 k →+* 𝓞 K).toMonoidHom u.val, Units.ext ?_⟩
      change algebraMap (𝓞 K) K (algebraMap (𝓞 k) (𝓞 K) (u.val : 𝓞 k)) = (x : K) * σ (x : K)
      rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K,
        IsScalarTower.algebraMap_apply (𝓞 k) k K,
        ← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ, hx]
    obtain ⟨A, hA⟩ := frac_hilbert90 hdeg σ _ D le_rfl hD_norm
    have hC_mem : ClassGroup.mk K A ∈ ambiguousClassSubgroup k K := by
      rw [mem_ambiguousClassSubgroup_iff]
      intro τ
      rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k K hσ τ with hτ | hτ
      · rw [hτ]; exact classGroup_mulEquiv_one _
      · rw [hτ, ← classGroupMk_fracGal, eq_mul_of_div_eq' hA, map_mul,
          ClassGroup.mk_toPrincipalIdeal, mul_one]
    refine ⟨⟨ClassGroup.mk K A, hC_mem⟩, ?_⟩
    obtain ⟨A', x', hA', hx', hu'⟩ := Classical.choose_spec (hrep_aux ⟨ClassGroup.mk K A, hC_mem⟩)
    exact hδ_well ⟨ClassGroup.mk K A, hC_mem⟩ A' A x' x _ u hA' rfl hx' hA hu' hx
  have hδ_ker : δ.ker = C₀.subgroupOf (ambiguousClassSubgroup k K) := by
    ext C
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    obtain ⟨A, x, hA, hx, hu⟩ := Classical.choose_spec (hrep_aux C)
    change QuotientGroup.mk (Classical.choose (hrep_aux C)) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro hmem
      obtain ⟨v, hv⟩ := (mem_unitNormSubgroup_iff (Classical.choose (hrep_aux C)).val).mp hmem
      let y : Kˣ := (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v) / x
      have hy_norm : Algebra.norm k (y : K) = 1 := by
        have hEq : TauCeti.Algebra.normUnits k
            (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v) =
            TauCeti.Algebra.normUnits k x := Units.ext (by simp [hv, hu])
        rw [← TauCeti.Algebra.coe_normUnits,
          show y = Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v / x from rfl,
          map_div, hEq, div_self', Units.val_one]
      obtain ⟨z, hz⟩ := hilbert90_quadratic hdeg hσ hy_norm
      refine ⟨A * toPrincipalIdeal (𝓞 K) K z, ?_, by
        rw [map_mul, ClassGroup.mk_toPrincipalIdeal, mul_one, hA]⟩
      rw [SetLike.mem_coe, mem_fixedFracSubgroup_iff, map_mul, fracGal_toPrincipalIdeal,
        eq_mul_of_div_eq' hz, map_mul]
      have h1 : fracGal σ A * toPrincipalIdeal (𝓞 K) K y = A := by
        have hv1 : toPrincipalIdeal (𝓞 K) K
            (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v) = 1 :=
          (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ⟨v, Units.ext rfl⟩
        have hy' : toPrincipalIdeal (𝓞 K) K y =
            toPrincipalIdeal (𝓞 K) K
              (Units.map (algebraMap (𝓞 K) K : 𝓞 K →+* K).toMonoidHom v) /
              toPrincipalIdeal (𝓞 K) K x := by dsimp only [y]; rw [map_div]
        rw [hy', hv1, one_div, ← hx, inv_div, mul_comm, div_mul_cancel]
      rw [mul_left_comm, h1, mul_comm]
    · rintro ⟨A', hA', hA'C⟩
      have h1 : δ C = QuotientGroup.mk 1 :=
        hδ_well C A A' x 1 _ 1 hA hA'C hx (by
          rw [(mem_fixedFracSubgroup_iff σ A').mp hA', div_self', map_one]) hu (by simp)
      rw [QuotientGroup.mk_one] at h1
      change QuotientGroup.mk (Classical.choose (hrep_aux C)) = 1 at h1
      rw [QuotientGroup.eq_one_iff] at h1
      exact h1
  have e := (QuotientGroup.quotientMulEquivOfEq hδ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective δ hδ_surj)
  have hcard_C : Nat.card (ambiguousClassSubgroup k K) = Nat.card C₀ * Nat.card Q_U := by
    have hLag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (C₀.subgroupOf (ambiguousClassSubgroup k K))
    rw [Nat.card_congr e.toEquiv, mul_comm] at hLag
    have hsub : Nat.card (C₀.subgroupOf (ambiguousClassSubgroup k K)) = Nat.card C₀ :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hC₀_le).toEquiv
    rwa [hsub] at hLag
  rw [hcard_C, Subgroup.relIndex, Subgroup.index_eq_card]

private theorem chevalley_formula_two_mul_type {k K : Type} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) :
    2 * Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index =
      NumberField.classNumber k * 2 ^ ramifiedPlaceCount k K := by
  classical
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one k K
  have htate := tateCohomology_units_cards hdeg hσ
  have hprin := fixedPrincipalSubgroup_relIndex hdeg hσ
  have hamb := ambiguousClassSubgroup_card_eq_card_map_mul_relIndex hdeg hσ
  have hidx : (unitNormSubgroup k K).relIndex (normUnitsSubgroup k K) *
      (normUnitsSubgroup k K).index = (unitNormSubgroup k K).index :=
    Subgroup.relIndex_mul_index (unitNormSubgroup_le_normUnitsSubgroup k K)
  have hram : ramifiedPlaceCount k K =
      (Chebotarev.ramifiedPrimes k K).card +
        Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K} := by
    rw [ramifiedPlaceCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    2 * Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index
        = Nat.card (Subgroup.map (ClassGroup.mk K) (fixedFracSubgroup σ)) *
            (2 * ((unitNormSubgroup k K).relIndex (normUnitsSubgroup k K) *
              (normUnitsSubgroup k K).index)) := by rw [hamb]; ring
    _ = Nat.card (Subgroup.map (ClassGroup.mk K) (fixedFracSubgroup σ)) *
          (2 * (unitNormSubgroup k K).index) := by rw [hidx]
    _ = (Nat.card (Subgroup.map (ClassGroup.mk K) (fixedFracSubgroup σ)) *
          Nat.card (unitNormKer k K ⧸
            (unitCoboundarySubgroup k K σ).subgroupOf (unitNormKer k K))) *
          2 ^ Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K} := by rw [htate]; ring
    _ = (2 ^ (Chebotarev.ramifiedPrimes k K).card * NumberField.classNumber k) *
          2 ^ Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K} := by rw [← hprin]
    _ = NumberField.classNumber k *
          2 ^ ((Chebotarev.ramifiedPrimes k K).card +
            Nat.card {w : InfinitePlace k // ¬ w.IsUnramifiedIn K}) := by rw [pow_add]; ring
    _ = NumberField.classNumber k * 2 ^ ramifiedPlaceCount k K := by rw [← hram]

end ChevalleyFormula

section PublicFormulas

/-- **Chevalley's general ambiguous class number formula.** For any quadratic extension `K / k` of
algebraic number fields (without any parity restriction on `h(k)`, covering both ramified
extensions `t ≥ 1` and totally unramified extensions `t = 0`),
`2 * |Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ t`, where `t` is the total number of
finite and infinite places of `k` ramified in `K`. -/
theorem two_mul_ambiguousClassGroup_card_mul_index_normUnits_eq {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) :
    2 * Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index =
      NumberField.classNumber k * 2 ^ ramifiedPlaceCount k K := by
  have : Small.{0} k := Module.Finite.small ℚ k
  have : Small.{0} K := Module.Finite.small ℚ K
  let k₀ : Type := Shrink.{0} k; let K₀ : Type := Shrink.{0} K
  have : NumberField k₀ := NumberField.of_module_finite ℚ k₀
  have : NumberField K₀ := NumberField.of_module_finite ℚ K₀
  let ek : k₀ ≃+* k := Shrink.ringEquiv k; let eK : K₀ ≃+* K := Shrink.ringEquiv K
  let _ : Algebra k₀ K₀ :=
    RingHom.toAlgebra ((eK.symm.toRingHom.comp (algebraMap k K)).comp ek.toRingHom)
  have hcomm : ∀ x : k₀, eK (algebraMap k₀ K₀ x) = algebraMap k K (ek x) := fun x ↦
    eK.apply_symm_apply _
  rw [← ambiguousClassSubgroup_card_eq_of_ringEquiv ek eK hcomm,
    ← normUnitsSubgroup_index_eq_of_ringEquiv ek eK hcomm,
    ← ek.classNumber_eq, ← ramifiedPlaceCount_eq_of_ringEquiv ek eK hcomm]
  exact chevalley_formula_two_mul_type ((finrank_eq_of_ringEquiv ek eK hcomm).trans hdeg)

/-- If at least one finite prime of `𝓞 k` ramifies in `K`, then `1 ≤ ramifiedPlaceCount k K`. -/
theorem one_le_ramifiedPlaceCount_of_ramifiedPrime {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K]
    {p : HeightOneSpectrum (𝓞 k)} (hp : p ∈ Chebotarev.ramifiedPrimes k K) :
    1 ≤ ramifiedPlaceCount k K := by
  classical
  rw [ramifiedPlaceCount_def]
  exact le_add_right (Finset.card_pos.mpr ⟨p, hp⟩)

/-- If at least one infinite place of `k` ramifies in `K`, then `1 ≤ ramifiedPlaceCount k K`. -/
theorem one_le_ramifiedPlaceCount_of_ramifiedInfinitePlace {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K]
    {w : InfinitePlace k} (hw : ¬ w.IsUnramifiedIn K) :
    1 ≤ ramifiedPlaceCount k K := by
  classical
  rw [ramifiedPlaceCount_def]
  exact le_add_left (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)

/-- **Ramified specialization of Chevalley's ambiguous class number formula.** For any quadratic
extension `K / k` of number fields with `1 ≤ t` (without any parity restriction on `h(k)`),
`|Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ (t - 1)`. -/
theorem ambiguousClassGroup_card_mul_index_normUnits_eq_of_one_le {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hram : 1 ≤ ramifiedPlaceCount k K) :
    Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index =
      NumberField.classNumber k * 2 ^ (ramifiedPlaceCount k K - 1) := by
  have hgen := two_mul_ambiguousClassGroup_card_mul_index_normUnits_eq hdeg
  have htwo : 2 * (Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index) =
      2 * (NumberField.classNumber k * 2 ^ (ramifiedPlaceCount k K - 1)) := by
    calc
      2 * (Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index)
          = 2 * Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index := by ring
      _ = NumberField.classNumber k * 2 ^ ramifiedPlaceCount k K := hgen
      _ = NumberField.classNumber k * 2 ^ (ramifiedPlaceCount k K - 1 + 1) := by congr 2; omega
      _ = 2 * (NumberField.classNumber k * 2 ^ (ramifiedPlaceCount k K - 1)) := by
          rw [pow_succ]; ring
  exact Nat.mul_left_cancel (by decide : 0 < 2) htwo

/-- **Totally unramified specialization of Chevalley's formula.** For a quadratic extension `K / k`
of number fields with `t = 0`, `2 * |Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k)`. -/
theorem two_mul_ambiguousClassGroup_card_mul_index_normUnits_of_ramifiedPlaceCount_eq_zero
    {k K : Type*} [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]
    (hdeg : Module.finrank k K = 2) (h0 : ramifiedPlaceCount k K = 0) :
    2 * Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index =
      NumberField.classNumber k := by
  simpa [h0] using two_mul_ambiguousClassGroup_card_mul_index_normUnits_eq hdeg

/-- If a quadratic extension `K / k` of number fields is unramified at every finite and infinite
place (`t = 0`), then `h(k)` is even. -/
theorem even_classNumber_of_ramifiedPlaceCount_eq_zero {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (h0 : ramifiedPlaceCount k K = 0) :
    Even (NumberField.classNumber k) := by
  refine even_iff_two_dvd.mpr ⟨Nat.card (ambiguousClassSubgroup k K) *
    (normUnitsSubgroup k K).index, ?_⟩
  rw [← mul_assoc]
  exact (two_mul_ambiguousClassGroup_card_mul_index_normUnits_of_ramifiedPlaceCount_eq_zero
    hdeg h0).symm

/-- If a quadratic extension `K / k` of number fields is unramified at every finite and infinite
place (`t = 0`), then `2 * [E_k : E_k ∩ N_{K/k}(Kˣ)]` divides `h(k)`. -/
theorem two_mul_index_normUnits_dvd_classNumber_of_ramifiedPlaceCount_eq_zero {k K : Type*}
    [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]
    (hdeg : Module.finrank k K = 2) (h0 : ramifiedPlaceCount k K = 0) :
    2 * (normUnitsSubgroup k K).index ∣ NumberField.classNumber k := by
  refine ⟨Nat.card (ambiguousClassSubgroup k K), ?_⟩
  calc
    NumberField.classNumber k
        = 2 * Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index :=
          (two_mul_ambiguousClassGroup_card_mul_index_normUnits_of_ramifiedPlaceCount_eq_zero
            hdeg h0).symm
    _ = 2 * (normUnitsSubgroup k K).index * Nat.card (ambiguousClassSubgroup k K) := by ring

/-- For a quadratic extension `K / k` of number fields where `k` has odd class number, at least one
finite or infinite place of `k` ramifies in `K`. -/
theorem one_le_ramifiedPlaceCount_of_quadratic_of_odd_classNumber {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hodd : Odd (NumberField.classNumber k)) :
    1 ≤ ramifiedPlaceCount k K := by
  by_contra! hlt
  exact Nat.not_odd_iff_even.mpr
    (even_classNumber_of_ramifiedPlaceCount_eq_zero hdeg (Nat.lt_one_iff.mp hlt)) hodd

/-- **Chevalley's ambiguous class number formula.** For a quadratic extension `K / k` of number
fields where `k` has odd class number, `|Cl(K)^G| * [E_k : E_k ∩ N_{K/k}(Kˣ)] = h(k) * 2 ^ (t - 1)`,
where `t` is the number of finite and infinite places of `k` ramified in `K`. -/
theorem ambiguousClassGroup_card_mul_index_normUnits_eq {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hodd : Odd (NumberField.classNumber k)) :
    Nat.card (ambiguousClassSubgroup k K) * (normUnitsSubgroup k K).index =
      NumberField.classNumber k * 2 ^ (ramifiedPlaceCount k K - 1) :=
  ambiguousClassGroup_card_mul_index_normUnits_eq_of_one_le hdeg
    (one_le_ramifiedPlaceCount_of_quadratic_of_odd_classNumber hdeg hodd)

/-- For a quadratic extension `K / k` of number fields where `k` has odd class number, every
ambiguous ideal class decomposes uniquely as a product `ext(y) * z` with `y : Cl(k)` and
`z : Cl(K)[2]`, giving an isomorphism `Cl(k) × Cl(K)[2] ≃* Cl(K)^G`. -/
noncomputable def ambiguousClassSubgroupMulEquiv
    {k K : Type*} [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]
    (hdeg : Module.finrank k K = 2) (hodd : Odd (NumberField.classNumber k)) :
    ClassGroup (𝓞 k) × (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker ≃*
      ambiguousClassSubgroup k K := by
  classical
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  let σ : K ≃ₐ[k] K := Classical.choose (Algebra.IsQuadraticExtension.exists_algEquiv_ne_one k K)
  have hσ : σ ≠ 1 := Classical.choose_spec (Algebra.IsQuadraticExtension.exists_algEquiv_ne_one k K)
  let h := NumberField.classNumber k
  let m : ℕ := Classical.choose hodd
  have hm : h = 2 * m + 1 := Classical.choose_spec hodd
  have hpow_k : ∀ y : ClassGroup (𝓞 k), y ^ h = 1 := fun y ↦ by
    simp [h, NumberField.classNumber]
  have hext_ambig : ∀ y : ClassGroup (𝓞 k),
      ClassGroup.extendedHom (𝓞 k) (𝓞 K) y ∈ ambiguousClassSubgroup k K := by
    intro y
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective y
    rw [ClassGroup.extendedHom_mk0, mem_ambiguousClassSubgroup_iff]
    intro τ
    rw [ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change (I.val.map (algebraMap (𝓞 k) (𝓞 K))).map (RingOfIntegers.mapAlgEquiv τ : 𝓞 K →+* 𝓞 K) =
      I.val.map (algebraMap (𝓞 k) (𝓞 K))
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun r ↦ (RingOfIntegers.mapAlgEquiv τ).commutes r
  have hmul_relNorm : ∀ C : ClassGroup (𝓞 K),
      ∃ u : ClassGroup (𝓞 k),
        C * ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv C =
          ClassGroup.extendedHom (𝓞 k) (𝓞 K) u := by
    suffices h : ∀ (e : 𝓞 K ≃+* 𝓞 K), (∀ x, e x = RingOfIntegers.mapAlgEquiv σ x) →
        ∀ C : ClassGroup (𝓞 K), ∃ u : ClassGroup (𝓞 k),
          C * ClassGroup.mulEquiv e C = ClassGroup.extendedHom (𝓞 k) (𝓞 K) u from
      h _ fun _ ↦ rfl
    intro e he C
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
    have hI : I.val * I.val.map (e : 𝓞 K →+* 𝓞 K) =
        (Ideal.relNorm (𝓞 k) I.val).map (algebraMap (𝓞 k) (𝓞 K)) := by
      have h0 := ideal_mul_map_eq_relNorm_map hdeg hσ I.val
      have hmap_eq : ∀ (f : 𝓞 K →+* 𝓞 K), (∀ x, f x = RingOfIntegers.mapAlgEquiv σ x) →
          I.val.map f = I.val.map (e : 𝓞 K →+* 𝓞 K) := fun f hf ↦
        congrArg (I.val.map ·) (RingHom.ext fun x ↦ (hf x).trans (he x).symm)
      rwa [hmap_eq _ fun _ ↦ rfl] at h0
    have hIne : I.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    have hmapne : I.val.map (e : 𝓞 K →+* 𝓞 K) ≠ ⊥ := fun h0 ↦
      hIne ((Ideal.map_eq_bot_iff_of_injective (f := (e : 𝓞 K →+* 𝓞 K)) e.injective).mp h0)
    have hrelne : Ideal.relNorm (𝓞 k) I.val ≠ ⊥ := fun h0 ↦
      mul_ne_zero hIne hmapne (by rw [hI, h0, Ideal.map_bot]; rfl)
    refine ⟨ClassGroup.mk0 ⟨Ideal.relNorm (𝓞 k) I.val,
      mem_nonZeroDivisors_iff_ne_zero.mpr hrelne⟩, ?_⟩
    rw [ClassGroup.mulEquiv_mk0, ← map_mul, ClassGroup.extendedHom_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext hI)
  have htwo_ambig : ∀ z : (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker,
      (z : ClassGroup (𝓞 K)) ∈ ambiguousClassSubgroup k K := by
    rintro ⟨z, hz⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hz
    rw [mem_ambiguousClassSubgroup_iff]
    intro τ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k K hσ τ with hτ | hτ
    · rw [hτ]; exact classGroup_mulEquiv_one _
    · rw [hτ]
      obtain ⟨u, hu⟩ := hmul_relNorm z
      have hu2 : ClassGroup.extendedHom (𝓞 k) (𝓞 K) u ^ 2 = 1 := by
        rw [← hu, mul_pow, hz, ← map_pow, hz, map_one, one_mul]
      have huh : ClassGroup.extendedHom (𝓞 k) (𝓞 K) u ^ h = 1 := by
        rw [← map_pow, hpow_k u, map_one]
      have hu1 : ClassGroup.extendedHom (𝓞 k) (𝓞 K) u = 1 := by
        rwa [hm, pow_add, pow_mul, hu2, one_pow, one_mul, pow_one] at huh
      rw [hu1] at hu; rw [eq_inv_of_mul_eq_one_right hu]
      exact (eq_inv_of_mul_eq_one_left (by rw [← sq]; exact hz)).symm
  have hext_sq_eq_one : ∀ y : ClassGroup (𝓞 k),
      ClassGroup.extendedHom (𝓞 k) (𝓞 K) y ^ 2 = 1 → y = 1 := by
    intro y hy2
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective y
    have hy1 : ClassGroup.extendedHom (𝓞 k) (𝓞 K) (ClassGroup.mk0 I) = 1 := by
      have hyh : ClassGroup.extendedHom (𝓞 k) (𝓞 K) (ClassGroup.mk0 I) ^ h = 1 := by
        rw [← map_pow, hpow_k, map_one]
      rwa [hm, pow_add, pow_mul, hy2, one_pow, one_mul, pow_one] at hyh
    let J : (FractionalIdeal (𝓞 k)⁰ k)ˣ := FractionalIdeal.mk0 k I
    have hextJ : extFrac k K J =
        FractionalIdeal.mk0 K (ClassGroup.extendedIdeal (𝓞 k) (𝓞 K) I) := by
      apply Units.ext
      rw [coe_extFrac, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]
      exact FractionalIdeal.extendedHom_coeIdeal_eq_map (L := K) (B := 𝓞 K) I.val
    have hmkJ : ClassGroup.mk K (extFrac k K J) = 1 := by
      rw [hextJ, ClassGroup.mk_mk0, ← ClassGroup.extendedHom_mk0, hy1]
    obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff_exists.mp hmkJ
    have hprod : extFrac k K (J ^ 2) =
        extFrac k K (toPrincipalIdeal (𝓞 k) k (TauCeti.Algebra.normUnits k α)) := by
      rw [map_pow, sq, extFrac_toPrincipalIdeal]
      conv_lhs => rhs; rw [← fracGal_extFrac σ J]
      rw [← hα, fracGal_toPrincipalIdeal, ← map_mul]
      congr 1; apply Units.ext
      simp [TauCeti.Algebra.coe_normUnits,
        Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ]
    obtain ⟨hinj, _, _⟩ := extFrac_injective_and_index hdeg hσ
    have hJ2 : J ^ 2 = toPrincipalIdeal (𝓞 k) k (TauCeti.Algebra.normUnits k α) := hinj hprod
    have hy2_k : ClassGroup.mk0 I ^ 2 = 1 := by
      rw [← ClassGroup.mk_mk0 k I, ← map_pow, show FractionalIdeal.mk0 k I = J from rfl, hJ2,
        ClassGroup.mk_toPrincipalIdeal]
    have hyh_k : ClassGroup.mk0 I ^ h = 1 := hpow_k (ClassGroup.mk0 I)
    rwa [hm, pow_add, pow_mul, hy2_k, one_pow, one_mul, pow_one] at hyh_k
  let f : ClassGroup (𝓞 k) ×
      (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker →*
      ambiguousClassSubgroup k K :=
    { toFun := fun p ↦ ⟨ClassGroup.extendedHom (𝓞 k) (𝓞 K) p.1 * p.2.val,
        mul_mem (hext_ambig p.1) (htwo_ambig p.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q ↦ Subtype.ext (by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]; ac_rfl) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_one f).mpr fun p hp ↦ ?_
    have hval : ClassGroup.extendedHom (𝓞 k) (𝓞 K) p.1 * p.2.val = 1 := congrArg Subtype.val hp
    have hz2 : p.2.val ^ 2 = 1 := (powMonoidHom_apply 2 p.2.val).symm.trans p.2.property
    have hext2 : ClassGroup.extendedHom (𝓞 k) (𝓞 K) p.1 ^ 2 = 1 := by
      rw [eq_inv_of_mul_eq_one_left hval, inv_pow, hz2, inv_one]
    have hp1 : p.1 = 1 := hext_sq_eq_one p.1 hext2
    exact Prod.ext hp1 (Subtype.ext (by simpa [hp1] using hval))
  · rintro ⟨C, hC⟩
    obtain ⟨u, hu⟩ := hmul_relNorm C
    have hCσ := (mem_ambiguousClassSubgroup_iff k K C).mp hC σ
    rw [hCσ, ← sq] at hu
    let y : ClassGroup (𝓞 k) := u ^ (m + 1)
    have hy2 : y ^ 2 = u := by
      dsimp only [y]
      rw [← pow_mul, show (m + 1) * 2 = 2 * m + 1 + 1 by ring, pow_succ, ← hm, hpow_k u, one_mul]
    let z : ClassGroup (𝓞 K) := C / ClassGroup.extendedHom (𝓞 k) (𝓞 K) y
    have hz2 : z ∈ (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      dsimp only [z]
      rw [div_pow, ← map_pow, hy2, hu, div_self']
    refine ⟨(y, ⟨z, hz2⟩), Subtype.ext ?_⟩
    dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk, z]
    exact mul_div_cancel _ _

/-- Pointwise evaluation of `ambiguousClassSubgroupMulEquiv`. -/
@[simp]
theorem ambiguousClassSubgroupMulEquiv_apply
    {k K : Type*} [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]
    (hdeg : Module.finrank k K = 2) (hodd : Odd (NumberField.classNumber k))
    (p : ClassGroup (𝓞 k) × (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker) :
    (ambiguousClassSubgroupMulEquiv hdeg hodd p : ClassGroup (𝓞 K)) =
      ClassGroup.extendedHom (𝓞 k) (𝓞 K) p.1 * (p.2 : ClassGroup (𝓞 K)) := by
  rfl

/-- For a quadratic extension `K / k` of number fields where `k` has odd class number, the size
of the ambiguous class group is `h(k) * 2 ^ twoRank (𝓞 K)`. -/
theorem ambiguousClassGroup_card_eq_classNumber_mul_two_pow_twoRank {k K : Type*} [Field k]
    [Field K] [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hodd : Odd (NumberField.classNumber k)) :
    Nat.card (ambiguousClassSubgroup k K) =
      NumberField.classNumber k * 2 ^ ClassGroup.twoRank (𝓞 K) := by
  let e := ambiguousClassSubgroupMulEquiv hdeg hodd
  have hcard_prod : Nat.card (ambiguousClassSubgroup k K) =
      Nat.card (ClassGroup (𝓞 k)) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod]
  have hcard_two :
      Nat.card (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker =
        2 ^ ClassGroup.twoRank (𝓞 K) := by
    have heq : (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker ≃
        {C : ClassGroup (𝓞 K) // C ^ 2 = 1} :=
      Equiv.subtypeEquivRight fun C ↦ by simp [MonoidHom.mem_ker]
    rw [Nat.card_congr heq, ← ClassGroup.card_elementaryTwoQuotient_eq_card_twoTorsion,
      ClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank]
  rw [hcard_prod, hcard_two, NumberField.classNumber, Nat.card_eq_fintype_card]

/-- **Quadratic 2-rank formula (product form).** For a quadratic extension `K / k` of number fields
where `k` has odd class number, `2 ^ twoRank (𝓞 K) * [E_k : E_k ∩ N_{K/k}(Kˣ)] = 2 ^ (t - 1)`. -/
theorem two_pow_twoRank_mul_index_normUnits_eq_two_pow_of_quadratic {k K : Type*} [Field k]
    [Field K] [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hodd : Odd (NumberField.classNumber k)) :
    2 ^ ClassGroup.twoRank (𝓞 K) * (normUnitsSubgroup k K).index =
      2 ^ (ramifiedPlaceCount k K - 1) := by
  have hchev := ambiguousClassGroup_card_mul_index_normUnits_eq hdeg hodd
  rw [ambiguousClassGroup_card_eq_classNumber_mul_two_pow_twoRank hdeg hodd, mul_assoc] at hchev
  exact Nat.mul_left_cancel (NumberField.classNumber_pos k) hchev

/-- When the unit norm index `[E_k : E_k ∩ N_{K/k}(Kˣ)]` equals `2 ^ e`, the exponent `e` is at
most `t - 1`. -/
theorem le_ramifiedPlaceCount_sub_one_of_index_normUnits_eq {k K : Type*} [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hodd : Odd (NumberField.classNumber k)) {e : ℕ}
    (he : (normUnitsSubgroup k K).index = 2 ^ e) :
    e ≤ ramifiedPlaceCount k K - 1 := by
  have hprod := two_pow_twoRank_mul_index_normUnits_eq_two_pow_of_quadratic hdeg hodd
  rw [he, ← pow_add] at hprod
  have hadd := Nat.pow_right_injective (by decide : 2 ≤ 2) hprod
  omega

/-- **Quadratic 2-rank formula.** For a quadratic extension `K / k` of number fields where `k` has
odd class number and `[E_k : E_k ∩ N_{K/k}(Kˣ)] = 2 ^ e`, the `2`-rank of `Cl(K)` is
`t - 1 - e`. -/
theorem twoRank_eq_sub_one_sub_of_quadratic {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    (hodd : Odd (NumberField.classNumber k)) {e : ℕ}
    (he : (normUnitsSubgroup k K).index = 2 ^ e) :
    ClassGroup.twoRank (𝓞 K) = ramifiedPlaceCount k K - 1 - e := by
  have hprod := two_pow_twoRank_mul_index_normUnits_eq_two_pow_of_quadratic hdeg hodd
  rw [he, ← pow_add] at hprod
  have hadd := Nat.pow_right_injective (by decide : 2 ≤ 2) hprod
  omega

end PublicFormulas

end NumberField
