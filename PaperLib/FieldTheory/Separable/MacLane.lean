module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Mac Lane's Theorem, Geometric Reducedness, and Transcendental Separability

This module formalizes Mac Lane's characterization of transcendentally separable field extensions,
separating transcendence bases, Frobenius linear-independence criteria via $p$-th root tensor
products, reduced base change for purely transcendental and separably generated extensions, tower
and subextension closure properties, and linear disjointness from purely inseparable extensions.

## Main declarations

* `Algebra.IsSeparatingTranscendenceBasis`: predicate that a subset `s : Set K` is a transcendence
  basis of `K / k` over which `K` is separable algebraic (`IsTranscendenceBasis k ((↑) : s → K)` and
  `Algebra.IsSeparable (IntermediateField.adjoin k s) K`).
* `Algebra.isSeparatingTranscendenceBasis_def`, `Algebra.isSeparatingTranscendenceBasis_iff`,
  `Algebra.isSeparablyGenerated_iff_exists_isSeparatingTranscendenceBasis`,
  `Algebra.isSeparatingTranscendenceBasis_empty_iff`,
  `AlgEquiv.isSeparatingTranscendenceBasis_image`: basic API and invariance under `k`-algebra
  equivalences for separating transcendence bases.
* `Algebra.linearIndepOn_pow_of_isReduced_adjoinPthRoots_tensorProduct`,
  `Algebra.isReduced_adjoinPthRoots_tensorProduct_of_linearIndepOn_pow`,
  `Algebra.isReduced_adjoinPthRoots_tensorProduct_iff`, `Algebra.frobenius_linearIndepOn_tfae`:
  equivalence of reducedness of `AdjoinPthRoots k ⊗[k] A` with preservation of `k`-linear
  independence by the $p$-th power map on arbitrary or finite subsets of a reduced commutative
  `k`-algebra `A`.
* `Algebra.isReduced_fractionRing_mvPolynomial_tensorProduct`,
  `Algebra.IsSeparablyGenerated.isReduced_tensorProduct`,
  `Algebra.IsSeparablyGenerated.isGeometricallyReduced`: reducedness of `FractionRing
  (MvPolynomial σ k) ⊗[k] A` and `K ⊗[k] A` for every reduced commutative `k`-algebra `A` when
  `K / k` is separably generated, together with geometric reducedness of `K / k`.
* `Algebra.IsTranscendentalSeparable.isReduced_tensorProduct`,
  `Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced`,
  `Algebra.isTranscendentalSeparable_iff_isReduced_adjoinPthRoots_tensorProduct`,
  `Algebra.isTranscendentalSeparable_iff_linearIndepOn_pow`,
  `Algebra.isTranscendentalSeparable_iff_forall_finset_linearIndepOn_pow`,
  `Algebra.isTranscendentalSeparable_tfae`: Mac Lane's theorem equating transcendental separability,
  universal reduced base change, geometric reducedness, reducedness of `AdjoinPthRoots k ⊗[k] K`,
  and preservation of `k`-linear independence under `(· ^ p)`.
* `Algebra.isSeparablyGenerated_iff_isTranscendentalSeparable`,
  `Algebra.isSeparablyGenerated_iff_isGeometricallyReduced`,
  `Algebra.isSeparablyGenerated_iff_exists_finset_isSeparatingTranscendenceBasis`: equivalences
  with separable generation and finite separating transcendence bases for finitely generated field
  extensions (`Algebra.EssFiniteType k K`).
* `Algebra.IsSeparablyGenerated.toIsTranscendentalSeparable`,
  `Algebra.IsTranscendentalSeparable.tower_bot`, `Algebra.IsTranscendentalSeparable.of_algHom`,
  `Algebra.IsTranscendentalSeparable.isSeparablyGenerated_of_essFiniteType`,
  `Algebra.IsTranscendentalSeparable.trans`, `Algebra.IsSeparablyGenerated.trans`: permanence
  properties under subextensions, embeddings, and field towers.
* `Algebra.IsTranscendentalSeparable.isDomain_tensorProduct_of_isPurelyInseparable`,
  `Algebra.IsTranscendentalSeparable.isField_tensorProduct_of_isPurelyInseparable`,
  `Algebra.IsTranscendentalSeparable.linearDisjoint_of_isPurelyInseparable`,
  `Algebra.isTranscendentalSeparable_of_linearDisjoint_adjoinPthRoots`: tensor-field and linear
  disjointness criteria with purely inseparable extensions and `AdjoinPthRoots k`.
* `RatFunc.isSeparatingTranscendenceBasis_singleton_X`,
  `RatFunc.instIsSeparablyGenerated`,
  `RatFunc.not_isAlgebraic`,
  `AdjoinPthRoots.not_isTranscendentalSeparable_ratFunc_zmod_two`,
  `AdjoinPthRoots.not_isSeparablyGenerated_ratFunc_zmod_two`,
  `AdjoinPthRoots.not_surjective_algebraMap_ratFunc_zmod_two`: concrete `[Nontrivial]` positive and
  negative witnesses.

## References

* Dorin Popescu, *Immediate extensions of valuation rings and ultrapowers*, arXiv:2001.02930
  (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped TensorProduct IntermediateField

/-! ### Separating transcendence bases -/

section SeparatingTranscendenceBasis

/-- A subset `s` of a field extension `K / k` is a *separating transcendence basis* if `s` is a
transcendence basis of `K / k` and `K` is separable algebraic over the intermediate field
`IntermediateField.adjoin k s` generated by `s`. -/
def Algebra.IsSeparatingTranscendenceBasis (k : Type*) {K : Type*} [Field k] [Field K]
    [Algebra k K] (s : Set K) : Prop :=
  IsTranscendenceBasis k ((↑) : s → K) ∧ Algebra.IsSeparable (IntermediateField.adjoin k s) K

/-- Definitional formula for `Algebra.IsSeparatingTranscendenceBasis`. -/
theorem Algebra.isSeparatingTranscendenceBasis_def (k : Type*) {K : Type*} [Field k] [Field K]
    [Algebra k K] (s : Set K) :
    Algebra.IsSeparatingTranscendenceBasis k s =
      (IsTranscendenceBasis k ((↑) : s → K) ∧
        Algebra.IsSeparable (IntermediateField.adjoin k s) K) :=
  rfl

/-- A subset `s : Set K` is a separating transcendence basis of `K / k` if and only if `s` is a
transcendence basis of `K / k` and `K` is separable over `IntermediateField.adjoin k s`. -/
@[simp, grind =]
theorem Algebra.isSeparatingTranscendenceBasis_iff {k K : Type*} [Field k] [Field K]
    [Algebra k K] {s : Set K} :
    Algebra.IsSeparatingTranscendenceBasis k s ↔
      IsTranscendenceBasis k ((↑) : s → K) ∧
        Algebra.IsSeparable (IntermediateField.adjoin k s) K :=
  Iff.rfl

/-- A field extension `K / k` is separably generated if and only if it admits a separating
transcendence basis. -/
theorem Algebra.isSeparablyGenerated_iff_exists_isSeparatingTranscendenceBasis
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Algebra.IsSeparablyGenerated k K ↔ ∃ s : Set K, Algebra.IsSeparatingTranscendenceBasis k s :=
  Algebra.isSeparablyGenerated_iff k K

/-- The empty set is a separating transcendence basis of `K / k` if and only if `K / k` is
separable algebraic. -/
theorem Algebra.isSeparatingTranscendenceBasis_empty_iff {k K : Type*} [Field k] [Field K]
    [Algebra k K] :
    Algebra.IsSeparatingTranscendenceBasis k (∅ : Set K) ↔ Algebra.IsSeparable k K := by
  refine ⟨fun ⟨_, hsep⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hbot : IntermediateField.adjoin k (∅ : Set K) = ⊥ := IntermediateField.adjoin_empty k K
    rw [hbot] at hsep
    have := IntermediateField.isSeparable_bot k K
    exact Algebra.IsSeparable.trans k (⊥ : IntermediateField k K) K
  · refine ⟨isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa using RingHom.injective (algebraMap k K)
    · simpa [← IntermediateField.isAlgebraic_adjoin_iff_top] using h.isAlgebraic.tower_top _
    · exact Algebra.isSeparable_tower_top_of_isSeparable k
        (IntermediateField.adjoin k (∅ : Set K)) K

private lemma AlgEquiv.isSeparatingTranscendenceBasis_image_imp {k K K' : Type*} [Field k]
    [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K') {s : Set K}
    (hs : Algebra.IsSeparatingTranscendenceBasis k s) :
    Algebra.IsSeparatingTranscendenceBasis k (e '' s) := by
  rcases hs with ⟨ht, hsep⟩
  refine ⟨(e.isTranscendenceBasis ht).to_subtype_range' (by simp [Set.range_comp]), ?_⟩
  let e' := ((IntermediateField.adjoin k s).equivMap e.toAlgHom).trans
    (IntermediateField.equivOfEq (IntermediateField.adjoin_map k s e.toAlgHom))
  exact Algebra.IsSeparable.of_equiv_equiv e'.toRingEquiv e.toRingEquiv rfl

/-- Image under a `k`-algebra equivalence preserves and reflects separating transcendence bases. -/
theorem AlgEquiv.isSeparatingTranscendenceBasis_image {k K K' : Type*} [Field k] [Field K]
    [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K') {s : Set K} :
    Algebra.IsSeparatingTranscendenceBasis k (e '' s) ↔
      Algebra.IsSeparatingTranscendenceBasis k s := by
  refine ⟨fun h ↦ ?_, e.isSeparatingTranscendenceBasis_image_imp⟩
  convert e.symm.isSeparatingTranscendenceBasis_image_imp h
  ext x
  simp

end SeparatingTranscendenceBasis

/-! ### Frobenius linear independence and `p`-th root tensor products -/

section FrobeniusLinearIndep

/-- If `k` is a field of exponential characteristic `p` and `AdjoinPthRoots k ⊗[k] A` is reduced,
then the `p`-th power map preserves `k`-linear independence on subsets of `A`. -/
theorem Algebra.linearIndepOn_pow_of_isReduced_adjoinPthRoots_tensorProduct
    {k A : Type*} [Field k] (p : ℕ) [ExpChar k p] [CommRing A] [Algebra k A]
    [IsReduced (AdjoinPthRoots k ⊗[k] A)] {s : Set A} (hs : LinearIndepOn k _root_.id s) :
    LinearIndepOn k (· ^ p) s := by
  classical
  let L := AdjoinPthRoots k
  have hs' : LinearIndepOn L (fun a : A ↦ (1 : L) ⊗ₜ[k] a) s :=
    Module.Flat.linearIndependent_one_tmul hs
  rw [linearIndepOn_iff] at hs' ⊢
  intro l hl hl0
  let l' : A →₀ L := l.mapRange (AdjoinPthRoots.root k) (map_zero _)
  have hsum : Finsupp.linearCombination L (fun a : A ↦ (1 : L) ⊗ₜ[k] a) l' =
      ∑ a ∈ l.support, AdjoinPthRoots.root k (l a) ⊗ₜ[k] a := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, TensorProduct.smul_tmul']
  have hzero : ∑ a ∈ l.support, AdjoinPthRoots.root k (l a) ⊗ₜ[k] a = 0 := by
    rcases subsingleton_or_nontrivial (L ⊗[k] A) with _ | _
    · exact Subsingleton.elim _ _
    have := expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
    refine IsReduced.eq_zero _ ⟨p, ?_⟩
    rw [sum_pow_char]
    simp_rw [Algebra.TensorProduct.tmul_pow, AdjoinPthRoots.root_pow p,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl0
    rw [← TensorProduct.tmul_sum, hl0, TensorProduct.tmul_zero]
  have hl'0 : l' = 0 := by
    refine hs' l' ?_ (hsum.trans hzero)
    rw [Finsupp.mem_supported] at hl ⊢
    exact (Finset.coe_subset.2 Finsupp.support_mapRange).trans hl
  ext a
  have ha : AdjoinPthRoots.root k (l a) = 0 := by simpa [l'] using congr($hl'0 a)
  exact (AdjoinPthRoots.root k).injective (ha.trans (map_zero _).symm)

/-- For a reduced commutative `k`-algebra `A` over a field `k` of exponential characteristic `p`,
if the `p`-th power map preserves `k`-linear independence on every finite `k`-linearly independent
subset of `A`, then `AdjoinPthRoots k ⊗[k] A` is reduced. -/
theorem Algebra.isReduced_adjoinPthRoots_tensorProduct_of_linearIndepOn_pow
    {k A : Type*} [Field k] (p : ℕ) [hchar : ExpChar k p] [CommRing A] [IsReduced A] [Algebra k A]
    (hpow : ∀ s : Finset A,
      LinearIndepOn k _root_.id (s : Set A) → LinearIndepOn k (· ^ p) (s : Set A)) :
    IsReduced (AdjoinPthRoots k ⊗[k] A) := by
  classical
  cases hchar with
  | zero =>
    have : ExpChar k 1 := .zero
    have hbij : Function.Bijective (algebraMap k (AdjoinPthRoots k)) := by
      refine ⟨(algebraMap k _).injective, fun y ↦ ⟨(AdjoinPthRoots.root k).symm y, ?_⟩⟩
      rw [AdjoinPthRoots.algebraMap_root_symm 1, pow_one]
    let e : AdjoinPthRoots k ⊗[k] A ≃ₐ[k] A :=
      (Algebra.TensorProduct.congr
        (AlgEquiv.ofBijective (Algebra.ofId k (AdjoinPthRoots k)) hbij).symm
        AlgEquiv.refl).trans (Algebra.TensorProduct.lid k A)
    exact isReduced_of_injective e e.injective
  | @prime p hp _ =>
    have : ExpChar k p := .prime hp
    rcases subsingleton_or_nontrivial (AdjoinPthRoots k ⊗[k] A) with _ | _
    · infer_instance
    have : ExpChar (AdjoinPthRoots k ⊗[k] A) p :=
      expChar_of_injective_algebraMap (algebraMap k (AdjoinPthRoots k ⊗[k] A)).injective p
    have hstep : ∀ z : AdjoinPthRoots k ⊗[k] A, z ^ p = 0 → z = 0 := by
      intro z hz
      let b := Module.Basis.ofVectorSpace k A
      let bL := b.baseChange (AdjoinPthRoots k)
      set S := (bL.repr z).support
      have hz_eq : z = ∑ i ∈ S, bL.repr z i ⊗ₜ[k] b i := by
        conv_lhs => rw [← bL.linearCombination_repr z]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        simp [bL, TensorProduct.smul_tmul', S]
      have hzq : z ^ p =
          (1 : AdjoinPthRoots k) ⊗ₜ[k]
            ∑ i ∈ S, (AdjoinPthRoots.root k).symm (bL.repr z i) • b i ^ p := by
        conv_lhs => rw [hz_eq]
        rw [sum_pow_char]
        simp_rw [Algebra.TensorProduct.tmul_pow, ← AdjoinPthRoots.algebraMap_root_symm p,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      rw [hz] at hzq
      have hsum0 : ∑ i ∈ S, (AdjoinPthRoots.root k).symm (bL.repr z i) • b i ^ p = 0 :=
        Algebra.TensorProduct.includeRight_injective (algebraMap k (AdjoinPthRoots k)).injective
          (hzq.symm.trans (TensorProduct.tmul_zero A (1 : AdjoinPthRoots k)).symm)
      have hb_indep : LinearIndepOn k _root_.id ((S.image b : Finset A) : Set A) := by
        rw [Finset.coe_image]
        exact b.linearIndependent.linearIndepOn_id.mono (Set.image_subset_range b _)
      have hb_pow : LinearIndepOn k (· ^ p) ((S.image b : Finset A) : Set A) :=
        hpow (S.image b) hb_indep
      have hlin_b : LinearIndependent k (fun i : S ↦ b i ^ p) :=
        hb_pow.comp (fun i : S ↦ (⟨b i, Finset.mem_coe.mpr (Finset.mem_image_of_mem b i.property)⟩ :
            ((S.image b : Finset A) : Set A)))
          (fun i j hij ↦ Subtype.ext (b.injective (congrArg Subtype.val hij)))
      rw [Fintype.linearIndependent_iff] at hlin_b
      have hcoeff : ∀ i : S, (AdjoinPthRoots.root k).symm (bL.repr z i) = 0 :=
        hlin_b (fun i : S ↦ (AdjoinPthRoots.root k).symm (bL.repr z i))
          (by simpa [Finset.univ_eq_attach, ← S.sum_attach] using hsum0)
      refine bL.repr.injective ?_
      rw [map_zero]
      ext i
      by_cases hi : i ∈ S
      · simpa using (AdjoinPthRoots.root k).symm.injective
          ((hcoeff ⟨i, hi⟩).trans (map_zero _).symm)
      · exact Finsupp.notMem_support_iff.mp hi
    refine ⟨fun z ⟨n, hzn⟩ ↦ ?_⟩
    have hzqn : z ^ p ^ n = 0 :=
      pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hzn
    clear hzn
    induction n with
    | zero => simpa using hzqn
    | succ m ih =>
      apply ih
      apply hstep
      rwa [← pow_mul, ← pow_succ]

/-- For a reduced commutative `k`-algebra `A` over a field `k` of exponential characteristic `p`,
`AdjoinPthRoots k ⊗[k] A` is reduced if and only if the `p`-th power map preserves `k`-linear
independence on subsets of `A`. -/
theorem Algebra.isReduced_adjoinPthRoots_tensorProduct_iff
    {k A : Type*} [Field k] (p : ℕ) [ExpChar k p] [CommRing A] [IsReduced A] [Algebra k A] :
    IsReduced (AdjoinPthRoots k ⊗[k] A) ↔
      ∀ s : Set A, LinearIndepOn k _root_.id s → LinearIndepOn k (· ^ p) s :=
  ⟨fun _ _ hs ↦ Algebra.linearIndepOn_pow_of_isReduced_adjoinPthRoots_tensorProduct p hs,
    fun h ↦ Algebra.isReduced_adjoinPthRoots_tensorProduct_of_linearIndepOn_pow p fun s hs ↦ h s hs⟩

/-- Equivalence of `p`-th power linear independence on arbitrary subsets, `p`-th power linear
independence on finite subsets, and reducedness of `AdjoinPthRoots k ⊗[k] A` for a reduced
commutative `k`-algebra `A`. -/
theorem Algebra.frobenius_linearIndepOn_tfae
    (k A : Type*) [Field k] (p : ℕ) [ExpChar k p] [CommRing A] [IsReduced A] [Algebra k A] :
    List.TFAE
      [∀ s : Set A, LinearIndepOn k _root_.id s → LinearIndepOn k (· ^ p) s,
        ∀ s : Finset A,
          LinearIndepOn k _root_.id (s : Set A) → LinearIndepOn k (· ^ p) (s : Set A),
        IsReduced (AdjoinPthRoots k ⊗[k] A)] := by
  tfae_have 1 → 2 := fun h s hs ↦ h (s : Set A) hs
  tfae_have 2 → 3 := Algebra.isReduced_adjoinPthRoots_tensorProduct_of_linearIndepOn_pow p
  tfae_have 3 → 1 := fun _ s hs ↦
    Algebra.linearIndepOn_pow_of_isReduced_adjoinPthRoots_tensorProduct p hs
  tfae_finish

end FrobeniusLinearIndep

/-! ### Purely transcendental and separably generated reduced tensor products -/

section SeparablyGeneratedTensor

namespace Algebra

/-- The tensor product of a multivariate rational function field `FractionRing (MvPolynomial σ k)`
with any reduced commutative `k`-algebra `A` is reduced. -/
instance isReduced_fractionRing_mvPolynomial_tensorProduct
    {k σ A : Type*} [Field k] [CommRing A] [IsReduced A] [Algebra k A] :
    IsReduced (FractionRing (MvPolynomial σ k) ⊗[k] A) := by
  have : IsReduced (MvPolynomial σ k ⊗[k] A) :=
    let e := (Algebra.TensorProduct.comm k (MvPolynomial σ k) A).trans
      ((MvPolynomial.algebraTensorAlgEquiv k A).restrictScalars k)
    isReduced_of_injective e e.injective
  exact TauCeti.isReduced_tensorProduct_of_isLocalization (nonZeroDivisors (MvPolynomial σ k)) _ A

end Algebra

/-- If `K / k` is a separably generated field extension, then `K ⊗[k] A` is reduced for every
reduced commutative `k`-algebra `A`. -/
theorem Algebra.IsSeparablyGenerated.isReduced_tensorProduct
    {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparablyGenerated k K]
    (A : Type*) [CommRing A] [IsReduced A] [Algebra k A] :
    IsReduced (K ⊗[k] A) := by
  obtain ⟨s, hs, hsep⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := K)
  let E := IntermediateField.adjoin k s
  let eE : FractionRing (MvPolynomial s k) ≃ₐ[k] E :=
    hs.1.aevalEquivField.trans
      (IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin k) Subtype.range_val))
  have hE : IsReduced (E ⊗[k] A) :=
    let e := Algebra.TensorProduct.congr eE.symm (AlgEquiv.refl : A ≃ₐ[k] A)
    isReduced_of_injective e e.injective
  exact TauCeti.isReduced_tensorProduct_of_isReduced_of_isSeparable k (E := E) A (hE := hE)

namespace Algebra.IsSeparablyGenerated

/-- Every separably generated field extension is geometrically reduced. -/
instance (priority := low) isGeometricallyReduced
    {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparablyGenerated k K] :
    Algebra.IsGeometricallyReduced k K := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  have := Algebra.IsSeparablyGenerated.isReduced_tensorProduct (k := k) (K := K)
    (AlgebraicClosure k)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k (AlgebraicClosure k) K)
    (Algebra.TensorProduct.comm k (AlgebraicClosure k) K).injective

end Algebra.IsSeparablyGenerated

end SeparablyGeneratedTensor

/-! ### Mac Lane's theorem on transcendentally separable extensions -/

section MacLaneTheorem

/-- If `K / k` is a transcendentally separable field extension, then `K ⊗[k] A` is reduced for
every reduced commutative `k`-algebra `A`. -/
theorem Algebra.IsTranscendentalSeparable.isReduced_tensorProduct
    {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsTranscendentalSeparable k K]
    (A : Type*) [CommRing A] [IsReduced A] [Algebra k A] :
    IsReduced (K ⊗[k] A) := by
  have : IsReduced (A ⊗[k] K) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro B hB
    obtain ⟨t, ht⟩ := hB
    let L := IntermediateField.adjoin k (t : Set K)
    have hfg : Algebra.EssFiniteType k L :=
      IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset t)
    have : Algebra.IsSeparablyGenerated k L :=
      Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated L hfg
    have : IsReduced (L ⊗[k] A) := Algebra.IsSeparablyGenerated.isReduced_tensorProduct A
    have : IsReduced (A ⊗[k] L) :=
      isReduced_of_injective (Algebra.TensorProduct.comm k A L)
        (Algebra.TensorProduct.comm k A L).injective
    have hBL : B ≤ L.toSubalgebra := by
      rw [← ht, Algebra.adjoin_le_iff]
      exact IntermediateField.subset_adjoin k (t : Set K)
    exact isReduced_of_injective (Algebra.TensorProduct.map 1 (Subalgebra.inclusion hBL))
      (Module.Flat.lTensor_preserves_injective_linearMap _ (Subalgebra.inclusion_injective hBL))
  exact isReduced_of_injective (Algebra.TensorProduct.comm k K A)
    (Algebra.TensorProduct.comm k K A).injective

private lemma isTranscendentalSeparable_of_forall_finset_linearIndepOn_pow_aux
    {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [hchar : ExpChar k p]
    (hpow : ∀ s : Finset K,
      LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K)) :
    Algebra.IsTranscendentalSeparable k K := by
  cases hchar with
  | zero => infer_instance
  | @prime p hp _ =>
    have : ExpChar k p := .prime hp
    refine ⟨fun L _ ↦ ?_⟩
    have hpowL : ∀ s : Finset L,
        LinearIndepOn k _root_.id (s : Set L) → LinearIndepOn k (· ^ p) (s : Set L) := by
      classical
      intro s hs
      have hsL_val : LinearIndepOn k L.val (s : Set L) :=
        hs.map' L.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      have hsK : LinearIndepOn k _root_.id ((s.image L.val : Finset K) : Set K) := by
        rw [Finset.coe_image]
        exact hsL_val.id_image
      have hpowK := hpow (s.image L.val) hsK
      rw [Finset.coe_image] at hpowK
      have hcomp : LinearIndepOn k (L.val.toLinearMap ∘ (· ^ p)) (s : Set L) :=
        hpowK.comp_of_image Subtype.val_injective.injOn
      exact LinearIndepOn.of_comp L.val.toLinearMap hcomp
    obtain ⟨s, hs, hsep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp hpowL
    exact ⟨s, hs, hsep⟩

/-- A field extension `K / k` is transcendentally separable if and only if `K` is geometrically
reduced over `k`. -/
theorem Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Algebra.IsTranscendentalSeparable k K ↔ Algebra.IsGeometricallyReduced k K := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [Algebra.isGeometricallyReduced_field_iff]
    have := Algebra.IsTranscendentalSeparable.isReduced_tensorProduct (k := k) (K := K)
      (AlgebraicClosure k)
    exact isReduced_of_injective (Algebra.TensorProduct.comm k (AlgebraicClosure k) K)
      (Algebra.TensorProduct.comm k (AlgebraicClosure k) K).injective
  · refine ⟨fun L _ ↦ ?_⟩
    have : Algebra.IsGeometricallyReduced k L :=
      Algebra.IsGeometricallyReduced.of_injective L.val L.val.injective
    obtain ⟨s, hs, hsep⟩ :=
      TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced k L
    exact ⟨s, hs, hsep⟩

/-- For a field `k` of exponential characteristic `p`, an extension `K / k` is transcendentally
separable if and only if `AdjoinPthRoots k ⊗[k] K` is reduced. -/
theorem Algebra.isTranscendentalSeparable_iff_isReduced_adjoinPthRoots_tensorProduct
    (k K : Type*) [Field k] (p : ℕ) [ExpChar k p] [Field K] [Algebra k K] :
    Algebra.IsTranscendentalSeparable k K ↔ IsReduced (AdjoinPthRoots k ⊗[k] K) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k K).mp ‹_›
    infer_instance
  · exact isTranscendentalSeparable_of_forall_finset_linearIndepOn_pow_aux p fun s hs ↦
      Algebra.linearIndepOn_pow_of_isReduced_adjoinPthRoots_tensorProduct p hs

/-- For a field `k` of exponential characteristic `p`, an extension `K / k` is transcendentally
separable if and only if the `p`-th power map preserves `k`-linear independence on every subset of
`K`. -/
theorem Algebra.isTranscendentalSeparable_iff_linearIndepOn_pow
    (k K : Type*) [Field k] (p : ℕ) [ExpChar k p] [Field K] [Algebra k K] :
    Algebra.IsTranscendentalSeparable k K ↔
      ∀ s : Set K, LinearIndepOn k _root_.id s → LinearIndepOn k (· ^ p) s := by
  rw [Algebra.isTranscendentalSeparable_iff_isReduced_adjoinPthRoots_tensorProduct k K p,
    Algebra.isReduced_adjoinPthRoots_tensorProduct_iff p]

/-- For a field `k` of exponential characteristic `p`, an extension `K / k` is transcendentally
separable if and only if the `p`-th power map preserves `k`-linear independence on every finite
subset of `K`. -/
theorem Algebra.isTranscendentalSeparable_iff_forall_finset_linearIndepOn_pow
    (k K : Type*) [Field k] (p : ℕ) [ExpChar k p] [Field K] [Algebra k K] :
    Algebra.IsTranscendentalSeparable k K ↔
      ∀ s : Finset K,
        LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K) :=
  ⟨fun h s hs ↦ (Algebra.isTranscendentalSeparable_iff_linearIndepOn_pow k K p).mp h (s : Set K) hs,
    isTranscendentalSeparable_of_forall_finset_linearIndepOn_pow_aux p⟩

/-- **Mac Lane's Theorem**: for a field `k` of exponential characteristic `p` and an arbitrary
field extension `K / k`, the following six conditions are equivalent:
1. `K / k` is transcendentally separable;
2. `K ⊗[k] A` is reduced for every reduced commutative `k`-algebra `A`;
3. `K` is geometrically reduced over `k`;
4. `AdjoinPthRoots k ⊗[k] K` is reduced;
5. `(· ^ p)` preserves `k`-linear independence on arbitrary subsets of `K`;
6. `(· ^ p)` preserves `k`-linear independence on finite subsets of `K`. -/
theorem Algebra.isTranscendentalSeparable_tfae.{u, v}
    (k : Type u) (K : Type v) [Field k] (p : ℕ) [ExpChar k p] [Field K] [Algebra k K] :
    List.TFAE
      [Algebra.IsTranscendentalSeparable k K,
        ∀ (A : Type (max u v)) [CommRing A] [IsReduced A] [Algebra k A], IsReduced (K ⊗[k] A),
        Algebra.IsGeometricallyReduced k K,
        IsReduced (AdjoinPthRoots k ⊗[k] K),
        ∀ s : Set K, LinearIndepOn k _root_.id s → LinearIndepOn k (· ^ p) s,
        ∀ s : Finset K,
          LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K)] := by
  tfae_have 1 → 2 := fun _ A _ _ _ ↦ Algebra.IsTranscendentalSeparable.isReduced_tensorProduct A
  tfae_have 2 → 3 := fun h ↦ by
    rw [Algebra.isGeometricallyReduced_field_iff]
    let L := ULift.{v} (AlgebraicClosure k)
    have : IsReduced (K ⊗[k] L) := h L
    let e : AlgebraicClosure k ⊗[k] K ≃ₐ[k] K ⊗[k] L :=
      (Algebra.TensorProduct.congr ULift.algEquiv.symm (AlgEquiv.refl : K ≃ₐ[k] K)).trans
        (Algebra.TensorProduct.comm k L K)
    exact isReduced_of_injective e e.injective
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ s hs ↦
    Algebra.linearIndepOn_pow_of_isReduced_adjoinPthRoots_tensorProduct p hs
  tfae_have 5 → 6 := fun h s hs ↦ h (s : Set K) hs
  tfae_have 6 → 1 := isTranscendentalSeparable_of_forall_finset_linearIndepOn_pow_aux p
  tfae_finish

/-- A finitely generated field extension `K / k` is separably generated if and only if it is
transcendentally separable. -/
theorem Algebra.isSeparablyGenerated_iff_isTranscendentalSeparable
    (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    Algebra.IsSeparablyGenerated k K ↔ Algebra.IsTranscendentalSeparable k K := by
  rw [Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  obtain ⟨s, hs, hsep⟩ :=
    TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced k K
  exact ⟨s, hs, hsep⟩

/-- A finitely generated field extension `K / k` is separably generated if and only if it is
geometrically reduced over `k`. -/
theorem Algebra.isSeparablyGenerated_iff_isGeometricallyReduced
    (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    Algebra.IsSeparablyGenerated k K ↔ Algebra.IsGeometricallyReduced k K := by
  rw [Algebra.isSeparablyGenerated_iff_isTranscendentalSeparable,
    Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced]

/-- A finitely generated field extension `K / k` is separably generated if and only if it admits a
finite separating transcendence basis. -/
theorem Algebra.isSeparablyGenerated_iff_exists_finset_isSeparatingTranscendenceBasis
    (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    Algebra.IsSeparablyGenerated k K ↔
      ∃ s : Finset K, Algebra.IsSeparatingTranscendenceBasis k (s : Set K) := by
  refine ⟨fun _ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨s, hs⟩⟩
  obtain ⟨s, hs, hsep⟩ :=
    TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced k K
  exact ⟨s, hs, hsep⟩

end MacLaneTheorem

/-! ### Closure properties and linear disjointness -/

section ClosureAndLinearDisjoint

namespace Algebra.IsSeparablyGenerated

/-- Every separably generated field extension is transcendentally separable. -/
instance (priority := low) toIsTranscendentalSeparable
    {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparablyGenerated k K] :
    Algebra.IsTranscendentalSeparable k K :=
  (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k K).mpr inferInstance

end Algebra.IsSeparablyGenerated

/-- Transcendental separability descends along `k`-algebra homomorphisms of fields. -/
theorem Algebra.IsTranscendentalSeparable.of_algHom {k E K : Type*} [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] (f : E →ₐ[k] K) [Algebra.IsTranscendentalSeparable k K] :
    Algebra.IsTranscendentalSeparable k E := by
  have : Algebra.IsGeometricallyReduced k K :=
    (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k K).mp ‹_›
  have : Algebra.IsGeometricallyReduced k E :=
    Algebra.IsGeometricallyReduced.of_injective f f.injective
  exact (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k E).mpr ‹_›

/-- In a field tower `k → E → K`, if `K / k` is transcendentally separable, then `E / k` is
transcendentally separable. -/
theorem Algebra.IsTranscendentalSeparable.tower_bot (k E K : Type*) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [Algebra.IsTranscendentalSeparable k K] :
    Algebra.IsTranscendentalSeparable k E :=
  Algebra.IsTranscendentalSeparable.of_algHom (IsScalarTower.toAlgHom k E K)

/-- Every finitely generated transcendentally separable field extension is separably generated. -/
theorem Algebra.IsTranscendentalSeparable.isSeparablyGenerated_of_essFiniteType
    (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.IsTranscendentalSeparable k K]
    [Algebra.EssFiniteType k K] :
    Algebra.IsSeparablyGenerated k K :=
  (Algebra.isSeparablyGenerated_iff_isTranscendentalSeparable k K).mpr ‹_›

/-- Transcendental separability is transitive across field towers `k → E → K`. -/
theorem Algebra.IsTranscendentalSeparable.trans (k E K : Type*) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [Algebra.IsTranscendentalSeparable k E] [Algebra.IsTranscendentalSeparable E K] :
    Algebra.IsTranscendentalSeparable k K := by
  rw [Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced,
    Algebra.isGeometricallyReduced_field_iff]
  have : IsReduced (E ⊗[k] AlgebraicClosure k) :=
    Algebra.IsTranscendentalSeparable.isReduced_tensorProduct (AlgebraicClosure k)
  have : IsReduced (K ⊗[E] (E ⊗[k] AlgebraicClosure k)) :=
    Algebra.IsTranscendentalSeparable.isReduced_tensorProduct (E ⊗[k] AlgebraicClosure k)
  let e : AlgebraicClosure k ⊗[k] K ≃ₐ[k] K ⊗[E] (E ⊗[k] AlgebraicClosure k) :=
    (Algebra.TensorProduct.comm k (AlgebraicClosure k) K).trans
      ((Algebra.TensorProduct.cancelBaseChange k E E K (AlgebraicClosure k)).symm.restrictScalars k)
  exact isReduced_of_injective e e.injective

/-- Separable generation is transitive across field towers `k → E → K`. -/
theorem Algebra.IsSeparablyGenerated.trans (k E K : Type*) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [Algebra.IsSeparablyGenerated k E] [Algebra.IsSeparablyGenerated E K] :
    Algebra.IsSeparablyGenerated k K := by
  obtain ⟨s₁, hs₁, hsep₁⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := E)
  obtain ⟨s₂, hs₂, hsep₂⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := E) (K := K)
  set f : E →ₐ[k] K := IsScalarTower.toAlgHom k E K
  refine ⟨f '' s₁ ∪ s₂, ?_, ?_⟩
  · have hsum : IsTranscendenceBasis k
        (Sum.elim ((↑) : s₂ → K) (algebraMap E K ∘ ((↑) : s₁ → E))) :=
      hs₁.sumElim_comp hs₂
    refine hsum.to_subtype_range' ?_
    rw [Set.Sum.elim_range, Set.range_comp, Subtype.range_val, Subtype.range_val, Set.union_comm]
    rfl
  · let F₀ : IntermediateField k K := IntermediateField.adjoin k (f '' s₁)
    let F₁ : IntermediateField k K := IntermediateField.adjoin k (f '' s₁ ∪ s₂)
    let F₂ : IntermediateField E K := IntermediateField.adjoin E s₂
    have hF₀F₁ : F₀ ≤ F₁ := IntermediateField.adjoin.mono k _ _ Set.subset_union_left
    have hF₀E : F₀ ≤ f.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨e, _, rfl⟩
      exact ⟨e, rfl⟩
    let _ : Algebra F₀ F₁ := (IntermediateField.inclusion hF₀F₁).toAlgebra
    have : IsScalarTower F₀ F₁ K := .of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra F₀ f.fieldRange := (IntermediateField.inclusion hF₀E).toAlgebra
    have : IsScalarTower F₀ f.fieldRange K := .of_algebraMap_eq fun _ ↦ rfl
    let e₀ : IntermediateField.adjoin k s₁ ≃ₐ[k] F₀ :=
      ((IntermediateField.adjoin k s₁).equivMap f).trans
        (IntermediateField.equivOfEq (IntermediateField.adjoin_map k s₁ f))
    have hsep_F₀_fE : Algebra.IsSeparable F₀ f.fieldRange := by
      refine Algebra.IsSeparable.of_equiv_equiv e₀.toRingEquiv
        (AlgEquiv.ofInjectiveField f).toRingEquiv ?_
      ext ⟨z, hz⟩
      rfl
    have hsep_f : ∀ e : E, IsSeparable F₁ (f e) := by
      intro e
      have he : IsSeparable F₀ (⟨f e, ⟨e, rfl⟩⟩ : f.fieldRange) :=
        Algebra.IsSeparable.isSeparable _ _
      exact (he.map (IsScalarTower.toAlgHom F₀ f.fieldRange K)
        (RingHom.injective _)).tower_top F₁
    have hF₁_le_F₂ : F₁.toSubfield ≤ F₂.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨c, rfl⟩ | ⟨e, _, rfl⟩ | hx)
      · rw [IsScalarTower.algebraMap_apply k E K]
        exact F₂.algebraMap_mem (algebraMap k E c)
      · exact F₂.algebraMap_mem e
      · exact IntermediateField.subset_adjoin E s₂ hx
    let _ : Algebra F₁ F₂ := (Subring.inclusion hF₁_le_F₂).toAlgebra
    have : IsScalarTower F₁ F₂ K := .of_algebraMap_eq fun _ ↦ rfl
    have hF₂_sub : F₂.toSubfield ≤ (separableClosure F₁ K).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨e, rfl⟩ | hy)
      · exact mem_separableClosure_iff.mpr (hsep_f e)
      · exact mem_separableClosure_iff.mpr <|
          isSeparable_algebraMap (F := F₁) ⟨x, IntermediateField.subset_adjoin k _ (.inr hy)⟩
    have hsep_F₁_F₂ : Algebra.IsSeparable F₁ F₂ :=
      ⟨fun ⟨x, hx⟩ ↦ IsSeparable.tower_bot (h := mem_separableClosure_iff.mp (hF₂_sub hx))⟩
    exact Algebra.IsSeparable.trans F₁ F₂ K

/-- If `L / k` is purely inseparable and `K / k` is transcendentally separable, then `L ⊗[k] K` is
an integral domain. -/
theorem Algebra.IsTranscendentalSeparable.isDomain_tensorProduct_of_isPurelyInseparable
    (k L K : Type*) [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
    [IsPurelyInseparable k L] [Algebra.IsTranscendentalSeparable k K] :
    IsDomain (L ⊗[k] K) := by
  have : IsReduced (K ⊗[k] L) := Algebra.IsTranscendentalSeparable.isReduced_tensorProduct L
  have := TauCeti.IsPurelyInseparable.isDomain_tensorProduct k L K
  exact (Algebra.TensorProduct.comm k L K).toMulEquiv.isDomain

/-- If `L / k` is purely inseparable and `K / k` is transcendentally separable, then `L ⊗[k] K` is
a field. -/
theorem Algebra.IsTranscendentalSeparable.isField_tensorProduct_of_isPurelyInseparable
    (k L K : Type*) [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
    [IsPurelyInseparable k L] [Algebra.IsTranscendentalSeparable k K] :
    IsField (L ⊗[k] K) := by
  have := Algebra.IsTranscendentalSeparable.isDomain_tensorProduct_of_isPurelyInseparable k L K
  exact Algebra.TensorProduct.isField_of_isAlgebraic k L K (.inl inferInstance)

/-- Inside any common ambient field `Ω`, a purely inseparable extension `L / k` and a
transcendentally separable extension `K / k` are linearly disjoint over `k`. -/
theorem Algebra.IsTranscendentalSeparable.linearDisjoint_of_isPurelyInseparable
    (k L K Ω : Type*) [Field k] [Field L] [Field K] [Field Ω]
    [Algebra k L] [Algebra k K] [Algebra k Ω] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower k L Ω] [IsScalarTower k K Ω]
    [IsPurelyInseparable k L] [Algebra.IsTranscendentalSeparable k K] :
    (IsScalarTower.toAlgHom k L Ω).fieldRange.LinearDisjoint K := by
  have hfield :=
    Algebra.IsTranscendentalSeparable.isField_tensorProduct_of_isPurelyInseparable k L K
  have hdisj := IntermediateField.LinearDisjoint.of_isField' hfield
    (IsScalarTower.toAlgHom k L Ω) (IsScalarTower.toAlgHom k K Ω)
  rwa [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra] at hdisj

/-- If `AdjoinPthRoots k` and `K` embed into a common ambient field `Ω` with linearly disjoint
images over `k`, then `K / k` is transcendentally separable. -/
theorem Algebra.isTranscendentalSeparable_of_linearDisjoint_adjoinPthRoots
    (k K Ω : Type*) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra k Ω] [Algebra (AdjoinPthRoots k) Ω] [Algebra K Ω]
    [IsScalarTower k (AdjoinPthRoots k) Ω] [IsScalarTower k K Ω]
    (hdisj : (IsScalarTower.toAlgHom k (AdjoinPthRoots k) Ω).fieldRange.LinearDisjoint K) :
    Algebra.IsTranscendentalSeparable k K := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  have := hdisj.isDomain
  let e : AdjoinPthRoots k ⊗[k] K ≃ₐ[k]
      (IsScalarTower.toAlgHom k (AdjoinPthRoots k) Ω).fieldRange ⊗[k] K :=
    Algebra.TensorProduct.congr
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k (AdjoinPthRoots k) Ω))
      (AlgEquiv.refl : K ≃ₐ[k] K)
  have : IsDomain (AdjoinPthRoots k ⊗[k] K) := e.toMulEquiv.isDomain
  exact (Algebra.isTranscendentalSeparable_iff_isReduced_adjoinPthRoots_tensorProduct k K p).mpr
    inferInstance

end ClosureAndLinearDisjoint

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- In the rational function field `RatFunc K` over any field `K`, the singleton `{RatFunc.X}` is a
separating transcendence basis over `K`. -/
theorem RatFunc.isSeparatingTranscendenceBasis_singleton_X (K : Type*) [Field K] :
    Algebra.IsSeparatingTranscendenceBasis K ({RatFunc.X} : Set (RatFunc K)) := by
  have htop : IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have halg_ind : AlgebraicIndependent K ((↑) : ({RatFunc.X} : Set (RatFunc K)) → RatFunc K) := by
    have hX : AlgebraicIndependent K (fun _ : Unit ↦ (RatFunc.X : RatFunc K)) :=
      algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
    exact hX.to_subtype_range' (by ext; simp)
  have halg : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range ((↑) : ({RatFunc.X} : Set (RatFunc K)) → RatFunc K)))
      (RatFunc K) := by
    rw [Subtype.range_val, ← IntermediateField.isAlgebraic_adjoin_iff_top, htop,
      Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  refine ⟨isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨halg_ind, halg⟩, ?_⟩
  rw [htop]
  exact ⟨fun y ↦ isSeparable_algebraMap (F := (⊤ : IntermediateField K (RatFunc K))) ⟨y, trivial⟩⟩

namespace RatFunc

/-- Over any field `K`, the rational function field `RatFunc K` is separably generated over `K`
(and hence transcendentally separable over `K`). -/
instance instIsSeparablyGenerated (K : Type*) [Field K] :
    Algebra.IsSeparablyGenerated K (RatFunc K) :=
  ⟨{RatFunc.X}, RatFunc.isSeparatingTranscendenceBasis_singleton_X K⟩

end RatFunc

/-- Over any field `K`, the rational function field `RatFunc K` is not algebraic over `K`. -/
theorem RatFunc.not_isAlgebraic (K : Type*) [Field K] :
    ¬ Algebra.IsAlgebraic K (RatFunc K) :=
  fun h ↦ RatFunc.transcendental_X (h.isAlgebraic RatFunc.X)

/-- The `2`-th root extension `AdjoinPthRoots (RatFunc (ZMod 2))` over `RatFunc (ZMod 2)` is a
nontrivial extension: `algebraMap` is not surjective because `RatFunc.X` has no square root in
`RatFunc (ZMod 2)`. -/
theorem AdjoinPthRoots.not_surjective_algebraMap_ratFunc_zmod_two :
    ¬ Function.Surjective
      (algebraMap (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2)))) := by
  let F := RatFunc (ZMod 2)
  let L := AdjoinPthRoots F
  have : CharP F 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) F) 2 (by decide)
  have : ExpChar F 2 := .prime Nat.prime_two
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj (AdjoinPthRoots.root F RatFunc.X)
  have hg2 : AdjoinPthRoots.root F (g ^ 2) = AdjoinPthRoots.root F RatFunc.X := by
    rw [map_pow, AdjoinPthRoots.root_pow 2, hg]
  have hX : g ^ 2 = RatFunc.X := (AdjoinPthRoots.root F).injective hg2
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hX.symm)
  have hdeg := congrArg RatFunc.intDegree hX
  rw [sq, RatFunc.intDegree_mul hg0 hg0, RatFunc.intDegree_X] at hdeg
  omega

/-- The nontrivial purely inseparable extension `AdjoinPthRoots (RatFunc (ZMod 2))` over
`RatFunc (ZMod 2)` is not transcendentally separable. -/
theorem AdjoinPthRoots.not_isTranscendentalSeparable_ratFunc_zmod_two :
    ¬ Algebra.IsTranscendentalSeparable
      (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2))) := by
  intro h
  have : IsReduced (AdjoinPthRoots (RatFunc (ZMod 2)) ⊗[RatFunc (ZMod 2)]
      AdjoinPthRoots (RatFunc (ZMod 2))) :=
    Algebra.IsTranscendentalSeparable.isReduced_tensorProduct _
  exact AdjoinPthRoots.not_surjective_algebraMap_ratFunc_zmod_two
    (TauCeti.IsPurelyInseparable.surjective_algebraMap_of_isReduced_tensorProduct
      (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2))))

/-- The nontrivial purely inseparable extension `AdjoinPthRoots (RatFunc (ZMod 2))` over
`RatFunc (ZMod 2)` is not separably generated. -/
theorem AdjoinPthRoots.not_isSeparablyGenerated_ratFunc_zmod_two :
    ¬ Algebra.IsSeparablyGenerated
      (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2))) :=
  fun _ ↦ AdjoinPthRoots.not_isTranscendentalSeparable_ratFunc_zmod_two inferInstance

end Witnesses
