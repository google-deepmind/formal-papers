module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat

import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.Consistency

/-!
# Equidistribution of Prime Ideals in Ray Classes, Ideal Classes, and Order Picard Classes

Let `K` be a number field. Global class field theory identifies the ray class group
`RayClassGroup 𝔪` of a modulus `𝔪`, the ordinary class group `ClassGroup (𝓞 K)`, the narrow
class group `NarrowClassGroup K`, and the Picard group `Pic O` of an order `O` with the Galois
groups of `rayClassField 𝔪`, `hilbertClassField K`, `narrowHilbertClassField K`, and
`ringClassField O`, respectively. Combining the splitting laws of these class fields with the
Chebotarev density theorem and its prime-counting transfer yields exact equidistribution of prime
ideals across ray classes, ideal classes, narrow ideal classes, and order Picard classes.

1. **Prime fibres and Frobenius comparison**: introduces `rayClassPrimeSet 𝔪 c`,
   `classGroupPrimeSet K c`, `narrowClassGroupPrimeSet K c`, and `picClassPrimeSet O c`, proves
   that each family partitions the height-one primes outside the finite support of the modulus,
   and identifies each fibre with the corresponding Frobenius prime set minus the modulus support
   (with exact equality when the finite support is empty, in particular for `hilbertClassField K`
   and `narrowHilbertClassField K`).
2. **Finite symmetric-difference invariance for prime counting**: establishes that modifying a set
   of height-one primes on finitely many elements alters `primeCount K S` and `primeTheta K S` by
   `O(1)`, hence preserves `ϑ_S(x) = δ x + o(x)`, `π_S(x) = δ Li(x) + o(x / log x)`, and
   `π_S(x) ~ δ Li(x)`.
3. **Dirichlet density, natural density, infinitude, and prime ideal theorem**: proves that every
   ray class of `𝔪` has Dirichlet density and natural density `1 / #(RayClassGroup 𝔪)`, contains
   infinitely many height-one primes, and satisfies `ϑ(x) = x / #(RayClassGroup 𝔪) + o(x)` and
   `π(x) ~ Li(x) / #(RayClassGroup 𝔪)`, with full specializations to `classGroupPrimeSet K c`,
   `narrowClassGroupPrimeSet K c`, and `picClassPrimeSet O c`, plus concrete `[Nontrivial]`
   separation witnesses over `ℚ` at `ratModulus 4 four_ne_zero`.

## Main declarations

- `TauCeti.ClassFieldTheory.rayClassPrimeSet`,
  `TauCeti.ClassFieldTheory.rayClassPrimeSet_eq_frobeniusPrimeSet_sdiff`,
  `TauCeti.ClassFieldTheory.finite_symmDiff_rayClassPrimeSet_frobeniusPrimeSet`: height-one primes
  coprime to `𝔪` in a given ray class and their exact Frobenius comparison in `rayClassField 𝔪`.
- `TauCeti.ClassFieldTheory.classGroupPrimeSet`,
  `TauCeti.ClassFieldTheory.narrowClassGroupPrimeSet`,
  `TauCeti.ClassFieldTheory.picClassPrimeSet`: height-one prime fibres of `ClassGroup (𝓞 K)`,
  `NarrowClassGroup K`, and `Pic O`, with exact comparisons to `hilbertClassField K`,
  `narrowHilbertClassField K`, and `ringClassField O`.
- `TauCeti.primeTheta_asymptotic_iff_of_finite_symmDiff`,
  `TauCeti.primeCount_sub_mul_logIntegral_isLittleO_iff_of_finite_symmDiff`: invariance of
  weighted and unweighted prime-ideal asymptotics under finite symmetric differences.
- `TauCeti.ClassFieldTheory.hasDirichletDensity_rayClassPrimeSet`,
  `TauCeti.ClassFieldTheory.hasNaturalDensity_rayClassPrimeSet`,
  `TauCeti.ClassFieldTheory.infinite_rayClassPrimeSet`,
  `TauCeti.ClassFieldTheory.primeTheta_rayClassPrimeSet_asymptotic`,
  `TauCeti.ClassFieldTheory.primeCount_rayClassPrimeSet_sub_mul_logIntegral_isLittleO`,
  `TauCeti.ClassFieldTheory.primeCount_rayClassPrimeSet_isEquivalent_logIntegral`: Dirichlet
  density, natural density, infinitude, and `Li(x)` prime-counting asymptotics for ray classes,
  together with matching suites for `classGroupPrimeSet`, `narrowClassGroupPrimeSet`, and
  `picClassPrimeSet`.

## References

* Christine McMeekin, *On the Asymptotics of a Prime Spin Relation*, arXiv:1807.00892 (2018)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Asymptotics Filter IsDedekindDomain NumberField NumberField.Chebotarev
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped nonZeroDivisors NumberField symmDiff Topology

namespace TauCeti

section FiniteSymmDiffInvariance

variable {K : Type*} [Field K] [NumberField K]
variable {S T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}

/-- Modifying a set of height-one primes on finitely many elements changes its logarithmically
weighted count `primeTheta` by `O(1)` as `x → ∞`. -/
theorem primeTheta_sub_primeTheta_isBigO_one (hST : (S ∆ T).Finite) :
    (fun x : ℝ ↦ primeTheta K S x - primeTheta K T x) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  refine (isBigO_const_const
    (∑ v ∈ hST.toFinset, (S.indicator (fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) v -
      T.indicator (fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) v))
    one_ne_zero atTop).congr' ?_ EventuallyEq.rfl
  exact (eventually_primeTheta_sub_eq hST).mono fun _ hx ↦ hx.symm

/-- Modifying a set of height-one primes on finitely many elements changes its unweighted count
`primeCount` by `O(1)` as `x → ∞`. -/
theorem primeCount_sub_primeCount_isBigO_one (hST : (S ∆ T).Finite) :
    (fun x : ℝ ↦ primeCount K S x - primeCount K T x) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  refine (isBigO_const_const
    (∑ v ∈ hST.toFinset, (S.indicator 1 v - T.indicator 1 v))
    one_ne_zero atTop).congr' ?_ EventuallyEq.rfl
  exact (eventually_primeCount_sub_eq hST).mono fun _ hx ↦ hx.symm

/-- Modifying a set of height-one primes on finitely many elements changes `primeTheta` by
`o(x)`. -/
theorem primeTheta_sub_primeTheta_isLittleO_id (hST : (S ∆ T).Finite) :
    (fun x : ℝ ↦ primeTheta K S x - primeTheta K T x) =o[atTop] (id : ℝ → ℝ) :=
  (primeTheta_sub_primeTheta_isBigO_one hST).trans_isLittleO (isLittleO_const_id_atTop 1)

/-- Modifying a set of height-one primes on finitely many elements changes `primeCount` by
`o(x / log x)`. -/
theorem primeCount_sub_primeCount_isLittleO_div_log (hST : (S ∆ T).Finite) :
    (fun x : ℝ ↦ primeCount K S x - primeCount K T x) =o[atTop] fun x : ℝ ↦ x / Real.log x :=
  (primeCount_sub_primeCount_isBigO_one hST).trans_isLittleO
    (TauCeti.Real.isLittleO_const_div_log 1)

/-- Two sets of height-one primes with finite symmetric difference satisfy the Chebyshev
asymptotic `ϑ(x) = δ x + o(x)` simultaneously. -/
theorem primeTheta_asymptotic_iff_of_finite_symmDiff (hST : (S ∆ T).Finite) :
    ((fun x : ℝ ↦ primeTheta K S x - δ * x) =o[atTop] (id : ℝ → ℝ)) ↔
      ((fun x : ℝ ↦ primeTheta K T x - δ * x) =o[atTop] (id : ℝ → ℝ)) := by
  have hdiff := primeTheta_sub_primeTheta_isLittleO_id hST
  exact ⟨fun h ↦ (h.sub hdiff).congr_left (fun x ↦ by ring),
    fun h ↦ (h.add hdiff).congr_left (fun x ↦ by ring)⟩

/-- Two sets of height-one primes with finite symmetric difference satisfy the
logarithmic-integral prime-counting asymptotic `π(x) = δ Li(x) + o(x / log x)` simultaneously. -/
theorem primeCount_sub_mul_logIntegral_isLittleO_iff_of_finite_symmDiff (hST : (S ∆ T).Finite) :
    ((fun x : ℝ ↦ primeCount K S x - δ * TauCeti.Real.logIntegral x) =o[atTop]
        fun x : ℝ ↦ x / Real.log x) ↔
      ((fun x : ℝ ↦ primeCount K T x - δ * TauCeti.Real.logIntegral x) =o[atTop]
        fun x : ℝ ↦ x / Real.log x) := by
  have hdiff := primeCount_sub_primeCount_isLittleO_div_log hST
  exact ⟨fun h ↦ (h.sub hdiff).congr_left (fun x ↦ by ring),
    fun h ↦ (h.add hdiff).congr_left (fun x ↦ by ring)⟩

/-- For `δ ≠ 0`, two sets of height-one primes with finite symmetric difference are asymptotically
equivalent to `δ Li(x)` simultaneously. -/
theorem primeCount_isEquivalent_logIntegral_iff_of_finite_symmDiff (hδ : δ ≠ 0)
    (hST : (S ∆ T).Finite) :
    (primeCount K S ~[atTop] fun x : ℝ ↦ δ * TauCeti.Real.logIntegral x) ↔
      (primeCount K T ~[atTop] fun x : ℝ ↦ δ * TauCeti.Real.logIntegral x) := by
  have hbig : (fun x : ℝ ↦ δ * TauCeti.Real.logIntegral x) =O[atTop]
      fun x : ℝ ↦ x / Real.log x :=
    TauCeti.Real.logIntegral_isEquivalent_div_log.isBigO.const_mul_left δ
  have hsymm : (fun x : ℝ ↦ x / Real.log x) =O[atTop]
      fun x : ℝ ↦ δ * TauCeti.Real.logIntegral x :=
    TauCeti.Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right hδ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((primeCount_sub_mul_logIntegral_isLittleO_iff_of_finite_symmDiff hST).mp
      (h.isLittleO.trans_isBigO hbig)).trans_isBigO hsymm
  · exact ((primeCount_sub_mul_logIntegral_isLittleO_iff_of_finite_symmDiff hST).mpr
      (h.isLittleO.trans_isBigO hbig)).trans_isBigO hsymm

end FiniteSymmDiffInvariance

end TauCeti

namespace TauCeti.ClassFieldTheory

section PrimeFibers

variable {K : Type} [Field K] [NumberField K]

/-- A height-one prime ideal `𝔭` of `𝓞 K` is coprime to a modulus `𝔪` if and only if `𝔭` does not
belong to `𝔪.support`. -/
theorem isCoprimeTo_asIdeal_iff_notMem_support {𝔪 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔪.IsCoprimeTo 𝔭.asIdeal ↔ 𝔭 ∉ 𝔪.support := by
  rw [← Modulus.mem_integralIdealsPrimeTo,
    NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo, Ideal.isPrimeTo_asIdeal_iff,
    Finset.mem_coe]

/-! ### Ray class prime sets and comparison with `rayClassField` -/

/-- The set of height-one primes `𝔭` of `𝓞 K` coprime to `𝔪` whose ray class in `RayClassGroup 𝔪`
equals `c`. -/
def rayClassPrimeSet (𝔪 : Modulus K) (c : RayClassGroup 𝔪) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ h : 𝔪.IsCoprimeTo 𝔭.asIdeal,
    idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩ = c}

/-- Definitional expansion of `rayClassPrimeSet 𝔪 c`. -/
theorem rayClassPrimeSet_def (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    rayClassPrimeSet 𝔪 c = {𝔭 | ∃ h : 𝔪.IsCoprimeTo 𝔭.asIdeal,
      idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩ = c} := by
  rw [rayClassPrimeSet]

/-- Membership characterization for `rayClassPrimeSet 𝔪 c`. -/
@[simp, grind =]
theorem mem_rayClassPrimeSet_iff {𝔪 : Modulus K} {c : RayClassGroup 𝔪}
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ rayClassPrimeSet 𝔪 c ↔
      ∃ h : 𝔪.IsCoprimeTo 𝔭.asIdeal,
        idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩ = c := by
  rw [rayClassPrimeSet_def, Set.mem_ofPred_eq]

/-- For a height-one prime `𝔭 ∉ 𝔪.support`, membership in `rayClassPrimeSet 𝔪 c` reduces to the
equality of its ray class with `c`. -/
theorem mem_rayClassPrimeSet_iff_of_notMem_support {𝔪 : Modulus K} {c : RayClassGroup 𝔪}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∉ 𝔪.support) :
    𝔭 ∈ rayClassPrimeSet 𝔪 c ↔
      idealClass 𝔪 ⟨𝔭.asIdeal,
        Modulus.mem_integralIdealsPrimeTo.mpr (isCoprimeTo_asIdeal_iff_notMem_support.mpr h𝔭)⟩ =
        c :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨isCoprimeTo_asIdeal_iff_notMem_support.mpr h𝔭, h⟩⟩

/-- No prime in the finite support of `𝔪` lies in `rayClassPrimeSet 𝔪 c`. -/
theorem notMem_rayClassPrimeSet_of_mem_support {𝔪 : Modulus K} {c : RayClassGroup 𝔪}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ 𝔪.support) :
    𝔭 ∉ rayClassPrimeSet 𝔪 c :=
  fun ⟨hcop, _⟩ ↦ isCoprimeTo_asIdeal_iff_notMem_support.mp hcop h𝔭

/-- Every member of `rayClassPrimeSet 𝔪 c` lies outside `𝔪.support`. -/
theorem notMem_support_of_mem_rayClassPrimeSet {𝔪 : Modulus K} {c : RayClassGroup 𝔪}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h : 𝔭 ∈ rayClassPrimeSet 𝔪 c) :
    𝔭 ∉ 𝔪.support :=
  fun hmem ↦ notMem_rayClassPrimeSet_of_mem_support hmem h

/-- Every ray-class prime fibre is contained in the complement of `𝔪.support`. -/
theorem rayClassPrimeSet_subset_compl_support (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    rayClassPrimeSet 𝔪 c ⊆ (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
  fun _ h hmem ↦ notMem_support_of_mem_rayClassPrimeSet h (Finset.mem_coe.mp hmem)

/-- Distinct ray classes have disjoint prime sets. -/
theorem disjoint_rayClassPrimeSet {𝔪 : Modulus K} {c d : RayClassGroup 𝔪} (h : c ≠ d) :
    Disjoint (rayClassPrimeSet 𝔪 c) (rayClassPrimeSet 𝔪 d) := by
  rw [Set.disjoint_left]
  rintro 𝔭 ⟨_, rfl⟩ ⟨_, hd⟩
  exact h hd

/-- The ray-class prime sets are pairwise disjoint across `RayClassGroup 𝔪`. -/
theorem pairwiseDisjoint_rayClassPrimeSet (𝔪 : Modulus K) :
    (Set.univ : Set (RayClassGroup 𝔪)).PairwiseDisjoint (rayClassPrimeSet 𝔪) :=
  fun _ _ _ _ h ↦ disjoint_rayClassPrimeSet h

/-- The union of `rayClassPrimeSet 𝔪 c` over all `c : RayClassGroup 𝔪` is the complement of
`𝔪.support`. -/
@[simp]
theorem iUnion_rayClassPrimeSet (𝔪 : Modulus K) :
    (⋃ c : RayClassGroup 𝔪, rayClassPrimeSet 𝔪 c) =
      (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ := by
  refine Set.Subset.antisymm (Set.iUnion_subset (rayClassPrimeSet_subset_compl_support 𝔪))
    fun 𝔭 h𝔭 ↦ ?_
  have hnot : 𝔭 ∉ 𝔪.support := fun hm ↦ h𝔭 (Finset.mem_coe.mpr hm)
  have hcop : 𝔪.IsCoprimeTo 𝔭.asIdeal := isCoprimeTo_asIdeal_iff_notMem_support.mpr hnot
  exact Set.mem_iUnion.mpr ⟨_, ⟨hcop, rfl⟩⟩

/-- **Exact Frobenius comparison for `rayClassField 𝔪`.** The primes coprime to `𝔪` in ray class
`c` are precisely the primes outside `𝔪.support` whose Frobenius in `rayClassField 𝔪` is
`rayClassArtinEquiv 𝔪 c`. -/
theorem rayClassPrimeSet_eq_frobeniusPrimeSet_sdiff (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    rayClassPrimeSet 𝔪 c =
      frobeniusPrimeSet K (rayClassField 𝔪) (ConjClasses.mk (rayClassArtinEquiv 𝔪 c)) \
        (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := by
  ext 𝔭
  simp only [mem_rayClassPrimeSet_iff, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro ⟨hcop, rfl⟩
    have hnot : 𝔭 ∉ 𝔪.support := isCoprimeTo_asIdeal_iff_notMem_support.mp hcop
    refine ⟨?_, hnot⟩
    let I : integralIdealsPrimeTo 𝔪 := ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩
    have : (I : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    have hur := (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAway 𝔭 hnot
    rw [mem_frobeniusPrimeSet_iff_artinSymbol_eq hur, rayClassArtinEquiv_apply]
    exact (rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) I hur).symm
  · rintro ⟨hfrob, hnot⟩
    have hcop : 𝔪.IsCoprimeTo 𝔭.asIdeal := isCoprimeTo_asIdeal_iff_notMem_support.mpr hnot
    refine ⟨hcop, ?_⟩
    let I : integralIdealsPrimeTo 𝔪 := ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩
    have : (I : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    have hur := (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAway 𝔭 hnot
    have heq := (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur _).mp hfrob
    have hsym := rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) I hur
    rw [← rayClassArtinEquiv_apply] at hsym
    have hconj := (rayClassArtinEquiv 𝔪).isConj_apply_iff.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (hsym.trans heq))
    exact isConj_iff_eq.mp hconj

/-- The symmetric difference between `rayClassPrimeSet 𝔪 c` and the corresponding Frobenius prime
set of `rayClassField 𝔪` is contained in `𝔪.support` (consisting of primes dividing `𝔪` that
remain unramified in `rayClassField 𝔪`). -/
theorem symmDiff_rayClassPrimeSet_frobeniusPrimeSet_subset (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    rayClassPrimeSet 𝔪 c ∆
      frobeniusPrimeSet K (rayClassField 𝔪) (ConjClasses.mk (rayClassArtinEquiv 𝔪 c)) ⊆
        (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := by
  rw [rayClassPrimeSet_eq_frobeniusPrimeSet_sdiff]
  intro 𝔭 h𝔭
  rcases Set.mem_symmDiff.mp h𝔭 with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩
  · exact (h2 h1).elim
  · by_contra hnot
    exact h2 ⟨h1, hnot⟩

/-- `rayClassPrimeSet 𝔪 c` and the corresponding Frobenius prime set of `rayClassField 𝔪` have
finite symmetric difference. -/
theorem finite_symmDiff_rayClassPrimeSet_frobeniusPrimeSet (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (rayClassPrimeSet 𝔪 c ∆
      frobeniusPrimeSet K (rayClassField 𝔪) (ConjClasses.mk (rayClassArtinEquiv 𝔪 c))).Finite :=
  𝔪.support.finite_toSet.subset (symmDiff_rayClassPrimeSet_frobeniusPrimeSet_subset 𝔪 c)

/-- When `𝔪` has empty finite support, `rayClassPrimeSet 𝔪 c` equals the Frobenius prime set in
`rayClassField 𝔪` with zero exceptional primes. -/
theorem rayClassPrimeSet_eq_frobeniusPrimeSet_of_support_eq_empty {𝔪 : Modulus K}
    (h𝔪 : 𝔪.support = ∅) (c : RayClassGroup 𝔪) :
    rayClassPrimeSet 𝔪 c =
      frobeniusPrimeSet K (rayClassField 𝔪) (ConjClasses.mk (rayClassArtinEquiv 𝔪 c)) := by
  rw [rayClassPrimeSet_eq_frobeniusPrimeSet_sdiff, h𝔪, Finset.coe_empty, Set.sdiff_empty]

/-! ### Ordinary class group prime sets and `hilbertClassField` -/

variable (K) in
/-- The set of height-one primes `𝔭` of `𝓞 K` whose ideal class in `ClassGroup (𝓞 K)` equals
`c`. -/
def classGroupPrimeSet (c : ClassGroup (𝓞 K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ = c}

/-- Definitional expansion of `classGroupPrimeSet K c`. -/
theorem classGroupPrimeSet_def (c : ClassGroup (𝓞 K)) :
    classGroupPrimeSet K c =
      {𝔭 | ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ = c} := by
  rw [classGroupPrimeSet]

/-- Membership characterization for `classGroupPrimeSet K c`. -/
@[simp, grind =]
theorem mem_classGroupPrimeSet_iff {c : ClassGroup (𝓞 K)} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ classGroupPrimeSet K c ↔
      ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ = c := by
  rw [classGroupPrimeSet_def, Set.mem_ofPred_eq]

/-- Distinct ideal classes have disjoint prime sets. -/
theorem disjoint_classGroupPrimeSet {c d : ClassGroup (𝓞 K)} (h : c ≠ d) :
    Disjoint (classGroupPrimeSet K c) (classGroupPrimeSet K d) := by
  rw [Set.disjoint_left]
  intro 𝔭 hc hd
  exact h ((mem_classGroupPrimeSet_iff.mp hc).symm.trans (mem_classGroupPrimeSet_iff.mp hd))

/-- The ideal-class prime sets are pairwise disjoint across `ClassGroup (𝓞 K)`. -/
theorem pairwiseDisjoint_classGroupPrimeSet :
    (Set.univ : Set (ClassGroup (𝓞 K))).PairwiseDisjoint (classGroupPrimeSet K) :=
  fun _ _ _ _ h ↦ disjoint_classGroupPrimeSet h

/-- The ideal-class prime sets partition the entire height-one spectrum of `𝓞 K`. -/
@[simp]
theorem iUnion_classGroupPrimeSet :
    (⋃ c : ClassGroup (𝓞 K), classGroupPrimeSet K c) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    Set.mem_iUnion.mpr ⟨_, mem_classGroupPrimeSet_iff.mpr rfl⟩

/-- `classGroupPrimeSet K c` coincides with the ray-class prime set at the trivial modulus
`Modulus.one K` under `oneEquivClassGroup`. -/
theorem classGroupPrimeSet_eq_rayClassPrimeSet (c : ClassGroup (𝓞 K)) :
    classGroupPrimeSet K c = rayClassPrimeSet (Modulus.one K) (oneEquivClassGroup.symm c) := by
  ext 𝔭
  simp only [mem_classGroupPrimeSet_iff, mem_rayClassPrimeSet_iff]
  have hcop : (Modulus.one K).IsCoprimeTo 𝔭.asIdeal :=
    isCoprimeTo_asIdeal_iff_notMem_support.mpr (by simp)
  have hcl : oneEquivClassGroup (idealClass (Modulus.one K)
      ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩) =
      ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ := by
    rw [idealClass_apply, oneEquivClassGroup_rayClassMk, ← ClassGroup.mk_mk0 K]
    exact congrArg (ClassGroup.mk K) (Units.ext (by
      rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]))
  refine ⟨fun h ↦ ⟨hcop, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · exact oneEquivClassGroup.injective (by rw [hcl, h, MulEquiv.apply_symm_apply])
  · rw [← hcl, h, MulEquiv.apply_symm_apply]

/-- **Exact Frobenius comparison for `hilbertClassField K`.** Every height-one prime of `𝓞 K` is
unramified in `hilbertClassField K`, and its Frobenius element is `hilbertClassArtinEquiv K c` if
and only if its ideal class is `c`. -/
theorem classGroupPrimeSet_eq_frobeniusPrimeSet (c : ClassGroup (𝓞 K)) :
    classGroupPrimeSet K c =
      frobeniusPrimeSet K (hilbertClassField K) (ConjClasses.mk (hilbertClassArtinEquiv K c)) := by
  rw [classGroupPrimeSet_eq_rayClassPrimeSet,
    rayClassPrimeSet_eq_frobeniusPrimeSet_of_support_eq_empty Modulus.support_one,
    ← hilbertClassArtinEquiv_oneEquivClassGroup, MulEquiv.apply_symm_apply]

/-! ### Narrow class group prime sets and `narrowHilbertClassField` -/

variable (K) in
/-- The set of height-one primes `𝔭` of `𝓞 K` whose narrow ideal class in `NarrowClassGroup K`
equals `c`. -/
def narrowClassGroupPrimeSet (c : NarrowClassGroup K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | NarrowClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ = c}

/-- Definitional expansion of `narrowClassGroupPrimeSet K c`. -/
theorem narrowClassGroupPrimeSet_def (c : NarrowClassGroup K) :
    narrowClassGroupPrimeSet K c =
      {𝔭 | NarrowClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ = c} := by
  rw [narrowClassGroupPrimeSet]

/-- Membership characterization for `narrowClassGroupPrimeSet K c`. -/
@[simp, grind =]
theorem mem_narrowClassGroupPrimeSet_iff {c : NarrowClassGroup K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ narrowClassGroupPrimeSet K c ↔
      NarrowClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ = c := by
  rw [narrowClassGroupPrimeSet_def, Set.mem_ofPred_eq]

/-- Distinct narrow ideal classes have disjoint prime sets. -/
theorem disjoint_narrowClassGroupPrimeSet {c d : NarrowClassGroup K} (h : c ≠ d) :
    Disjoint (narrowClassGroupPrimeSet K c) (narrowClassGroupPrimeSet K d) := by
  rw [Set.disjoint_left]
  intro 𝔭 hc hd
  exact h ((mem_narrowClassGroupPrimeSet_iff.mp hc).symm.trans
    (mem_narrowClassGroupPrimeSet_iff.mp hd))

/-- The narrow-class prime sets are pairwise disjoint across `NarrowClassGroup K`. -/
theorem pairwiseDisjoint_narrowClassGroupPrimeSet :
    (Set.univ : Set (NarrowClassGroup K)).PairwiseDisjoint (narrowClassGroupPrimeSet K) :=
  fun _ _ _ _ h ↦ disjoint_narrowClassGroupPrimeSet h

/-- The narrow-class prime sets partition the entire height-one spectrum of `𝓞 K`. -/
@[simp]
theorem iUnion_narrowClassGroupPrimeSet :
    (⋃ c : NarrowClassGroup K, narrowClassGroupPrimeSet K c) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    Set.mem_iUnion.mpr ⟨_, mem_narrowClassGroupPrimeSet_iff.mpr rfl⟩

/-- `narrowClassGroupPrimeSet K c` coincides with the ray-class prime set at `narrowModulus K`
under `narrowEquivNarrowClassGroup`. -/
theorem narrowClassGroupPrimeSet_eq_rayClassPrimeSet (c : NarrowClassGroup K) :
    narrowClassGroupPrimeSet K c =
      rayClassPrimeSet (narrowModulus K) (narrowEquivNarrowClassGroup.symm c) := by
  ext 𝔭
  simp only [mem_narrowClassGroupPrimeSet_iff, mem_rayClassPrimeSet_iff]
  have hcop : (narrowModulus K).IsCoprimeTo 𝔭.asIdeal :=
    isCoprimeTo_asIdeal_iff_notMem_support.mpr (by simp)
  have hcl : narrowEquivNarrowClassGroup (idealClass (narrowModulus K)
      ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩) =
      NarrowClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ := by
    rw [idealClass_apply, narrowEquivNarrowClassGroup_rayClassMk, ← NarrowClassGroup.mk_mk0]
    exact congrArg NarrowClassGroup.mk (Units.ext (by
      rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]))
  refine ⟨fun h ↦ ⟨hcop, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · exact narrowEquivNarrowClassGroup.injective (by rw [hcl, h, MulEquiv.apply_symm_apply])
  · rw [← hcl, h, MulEquiv.apply_symm_apply]

/-- **Exact Frobenius comparison for `narrowHilbertClassField K`.** Every height-one prime of `𝓞 K`
is unramified in `narrowHilbertClassField K`, and its Frobenius element is
`narrowHilbertClassArtinEquiv K c` if and only if its narrow ideal class is `c`. -/
theorem narrowClassGroupPrimeSet_eq_frobeniusPrimeSet (c : NarrowClassGroup K) :
    narrowClassGroupPrimeSet K c =
      frobeniusPrimeSet K (narrowHilbertClassField K)
        (ConjClasses.mk (narrowHilbertClassArtinEquiv K c)) := by
  rw [narrowClassGroupPrimeSet_eq_rayClassPrimeSet,
    rayClassPrimeSet_eq_frobeniusPrimeSet_of_support_eq_empty narrowModulus_support,
    ← narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup, MulEquiv.apply_symm_apply]

/-! ### Order Picard group prime sets and `ringClassField` -/

/-- The set of height-one primes `𝔭` of `𝓞 K` coprime to `O.conductorModulus` whose contracted
Picard class `O.picClass` in `Pic O` equals `c`. -/
def picClassPrimeSet (O : NumberFieldOrder K) (c : Pic O) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ h : O.conductorModulus.IsCoprimeTo 𝔭.asIdeal,
    O.picClass ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩ = c}

/-- Definitional expansion of `picClassPrimeSet O c`. -/
theorem picClassPrimeSet_def (O : NumberFieldOrder K) (c : Pic O) :
    picClassPrimeSet O c = {𝔭 | ∃ h : O.conductorModulus.IsCoprimeTo 𝔭.asIdeal,
      O.picClass ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩ = c} := by
  rw [picClassPrimeSet]

/-- Membership characterization for `picClassPrimeSet O c`. -/
@[simp, grind =]
theorem mem_picClassPrimeSet_iff {O : NumberFieldOrder K} {c : Pic O}
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ picClassPrimeSet O c ↔
      ∃ h : O.conductorModulus.IsCoprimeTo 𝔭.asIdeal,
        O.picClass ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩ = c := by
  rw [picClassPrimeSet_def, Set.mem_ofPred_eq]

/-- For a height-one prime `𝔭 ∉ O.conductorModulus.support`, membership in `picClassPrimeSet O c`
reduces to the equality of `O.picClass` with `c`. -/
theorem mem_picClassPrimeSet_iff_of_notMem_support {O : NumberFieldOrder K} {c : Pic O}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∉ O.conductorModulus.support) :
    𝔭 ∈ picClassPrimeSet O c ↔
      O.picClass ⟨𝔭.asIdeal,
        Modulus.mem_integralIdealsPrimeTo.mpr (isCoprimeTo_asIdeal_iff_notMem_support.mpr h𝔭)⟩ =
        c :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨isCoprimeTo_asIdeal_iff_notMem_support.mpr h𝔭, h⟩⟩

/-- No prime dividing the conductor of `O` lies in `picClassPrimeSet O c`. -/
theorem notMem_picClassPrimeSet_of_mem_support {O : NumberFieldOrder K} {c : Pic O}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ O.conductorModulus.support) :
    𝔭 ∉ picClassPrimeSet O c :=
  fun ⟨hcop, _⟩ ↦ isCoprimeTo_asIdeal_iff_notMem_support.mp hcop h𝔭

/-- Distinct classes in `Pic O` have disjoint prime sets. -/
theorem disjoint_picClassPrimeSet {O : NumberFieldOrder K} {c d : Pic O} (h : c ≠ d) :
    Disjoint (picClassPrimeSet O c) (picClassPrimeSet O d) := by
  rw [Set.disjoint_left]
  rintro 𝔭 ⟨_, rfl⟩ ⟨_, hd⟩
  exact h hd

/-- The Picard-class prime sets are pairwise disjoint across `Pic O`. -/
theorem pairwiseDisjoint_picClassPrimeSet (O : NumberFieldOrder K) :
    (Set.univ : Set (Pic O)).PairwiseDisjoint (picClassPrimeSet O) :=
  fun _ _ _ _ h ↦ disjoint_picClassPrimeSet h

/-- The union of `picClassPrimeSet O c` over all `c : Pic O` is the complement of
`O.conductorModulus.support`. -/
@[simp]
theorem iUnion_picClassPrimeSet (O : NumberFieldOrder K) :
    (⋃ c : Pic O, picClassPrimeSet O c) =
      (O.conductorModulus.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun c 𝔭 h hmem ↦
      notMem_picClassPrimeSet_of_mem_support (Finset.mem_coe.mp hmem) h)
    fun 𝔭 h𝔭 ↦ ?_
  have hnot : 𝔭 ∉ O.conductorModulus.support := fun hm ↦ h𝔭 (Finset.mem_coe.mpr hm)
  have hcop : O.conductorModulus.IsCoprimeTo 𝔭.asIdeal :=
    isCoprimeTo_asIdeal_iff_notMem_support.mpr hnot
  exact Set.mem_iUnion.mpr ⟨_, mem_picClassPrimeSet_iff.mpr ⟨hcop, rfl⟩⟩

/-- **Exact Frobenius comparison for `ringClassField O`.** The primes coprime to `O.conductor`
whose contracted Picard class is `c` are precisely the primes outside `O.conductorModulus.support`
whose Frobenius in `ringClassField O` is `ringClassArtinEquiv O c`. -/
theorem picClassPrimeSet_eq_frobeniusPrimeSet_sdiff (O : NumberFieldOrder K) (c : Pic O) :
    picClassPrimeSet O c =
      frobeniusPrimeSet K (ringClassField O) (ConjClasses.mk (ringClassArtinEquiv O c)) \
        (O.conductorModulus.support : Set (HeightOneSpectrum (𝓞 K))) := by
  ext 𝔭
  simp only [mem_picClassPrimeSet_iff, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro ⟨hcop, rfl⟩
    have hnot : 𝔭 ∉ O.conductorModulus.support := isCoprimeTo_asIdeal_iff_notMem_support.mp hcop
    refine ⟨?_, hnot⟩
    let J : integralIdealsPrimeTo O.conductorModulus :=
      ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩
    have : (J : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    have hur := (isAdmissibleModulus_ringClassField O).isUnramifiedAway 𝔭 hnot
    obtain ⟨Q, _, _⟩ :=
      (inferInstance : Nonempty ((J : Ideal (𝓞 K)).primesOver (𝓞 (ringClassField O))))
    exact mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q
      (isArithFrobAt_ringClassArtinEquiv_picClass O J Q)
  · rintro ⟨hfrob, hnot⟩
    have hcop : O.conductorModulus.IsCoprimeTo 𝔭.asIdeal :=
      isCoprimeTo_asIdeal_iff_notMem_support.mpr hnot
    refine ⟨hcop, ?_⟩
    let J : integralIdealsPrimeTo O.conductorModulus :=
      ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩
    have : (J : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    have hur := (isAdmissibleModulus_ringClassField O).isUnramifiedAway 𝔭 hnot
    obtain ⟨Q, _, _⟩ :=
      (inferInstance : Nonempty ((J : Ideal (𝓞 K)).primesOver (𝓞 (ringClassField O))))
    have hsym := artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q _
      (isArithFrobAt_ringClassArtinEquiv_picClass O J Q)
    have heq := (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur _).mp hfrob
    have hconj := (ringClassArtinEquiv O).isConj_apply_iff.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (hsym.symm.trans heq))
    exact isConj_iff_eq.mp hconj

/-- The symmetric difference between `picClassPrimeSet O c` and the corresponding Frobenius prime
set of `ringClassField O` is contained in `O.conductorModulus.support`. -/
theorem symmDiff_picClassPrimeSet_frobeniusPrimeSet_subset (O : NumberFieldOrder K) (c : Pic O) :
    picClassPrimeSet O c ∆
      frobeniusPrimeSet K (ringClassField O) (ConjClasses.mk (ringClassArtinEquiv O c)) ⊆
        (O.conductorModulus.support : Set (HeightOneSpectrum (𝓞 K))) := by
  rw [picClassPrimeSet_eq_frobeniusPrimeSet_sdiff]
  intro 𝔭 h𝔭
  rcases Set.mem_symmDiff.mp h𝔭 with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩
  · exact (h2 h1).elim
  · by_contra hnot
    exact h2 ⟨h1, hnot⟩

/-- `picClassPrimeSet O c` and the corresponding Frobenius prime set of `ringClassField O` have
finite symmetric difference. -/
theorem finite_symmDiff_picClassPrimeSet_frobeniusPrimeSet (O : NumberFieldOrder K) (c : Pic O) :
    (picClassPrimeSet O c ∆
      frobeniusPrimeSet K (ringClassField O) (ConjClasses.mk (ringClassArtinEquiv O c))).Finite :=
  O.conductorModulus.support.finite_toSet.subset
    (symmDiff_picClassPrimeSet_frobeniusPrimeSet_subset O c)

/-- When `O.conductorModulus.support = ∅`, `picClassPrimeSet O c` coincides identically with the
Frobenius prime set of `ringClassArtinEquiv O c` in `ringClassField O`. -/
theorem picClassPrimeSet_eq_frobeniusPrimeSet_of_support_eq_empty (O : NumberFieldOrder K)
    (hO : O.conductorModulus.support = ∅) (c : Pic O) :
    picClassPrimeSet O c =
      frobeniusPrimeSet K (ringClassField O) (ConjClasses.mk (ringClassArtinEquiv O c)) := by
  rw [picClassPrimeSet_eq_frobeniusPrimeSet_sdiff, hO, Finset.coe_empty, Set.sdiff_empty]

/-- **Maximal-order (`O = 𝓞 K`) prime-fiber equality**: for `maximalNumberFieldOrder K`,
`picClassPrimeSet` coincides identically with the Frobenius prime set in
`ringClassField (maximalNumberFieldOrder K)`. -/
theorem picClassPrimeSet_maximalNumberFieldOrder_eq_frobeniusPrimeSet
    (c : Pic (maximalNumberFieldOrder K)) :
    picClassPrimeSet (maximalNumberFieldOrder K) c =
      frobeniusPrimeSet K (ringClassField (maximalNumberFieldOrder K))
        (ConjClasses.mk (ringClassArtinEquiv (maximalNumberFieldOrder K) c)) :=
  picClassPrimeSet_eq_frobeniusPrimeSet_of_support_eq_empty (maximalNumberFieldOrder K)
    (by rw [conductorModulus_maximalNumberFieldOrder, Modulus.support_one]) c

/-- For `maximalNumberFieldOrder K` (`O = 𝓞 K`), the symmetric difference between `picClassPrimeSet`
and the Frobenius prime set in `ringClassField (maximalNumberFieldOrder K)` is empty. -/
@[simp]
theorem symmDiff_picClassPrimeSet_maximalNumberFieldOrder
    (c : Pic (maximalNumberFieldOrder K)) :
    picClassPrimeSet (maximalNumberFieldOrder K) c ∆
      frobeniusPrimeSet K (ringClassField (maximalNumberFieldOrder K))
        (ConjClasses.mk (ringClassArtinEquiv (maximalNumberFieldOrder K) c)) = ∅ := by
  rw [picClassPrimeSet_maximalNumberFieldOrder_eq_frobeniusPrimeSet, symmDiff_self,
    Set.bot_eq_empty]

end PrimeFibers

/-! ### Densities, infinitude, and prime-counting asymptotics -/

section DensitiesAndAsymptotics

/-- In an abelian Galois extension `L/K`, every conjugacy class `ConjClasses.mk σ` is a singleton,
so its Chebotarev density ratio `#C / #Gal(L/K)` simplifies to `1 / #Gal(L/K)`. -/
private lemma card_carrier_mk_div_card_of_isAbelianGalois {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAbelianGalois K L] (σ : L ≃ₐ[K] L) :
    (Nat.card (ConjClasses.mk σ).carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) =
      1 / (Nat.card (L ≃ₐ[K] L) : ℝ) := by
  have h1 : Nat.card (ConjClasses.mk σ).carrier = 1 := by
    rw [Nat.card_coe_set_eq, ConjClasses.ncard_carrier_mk_of_mem_center]
    exact Submonoid.mem_center_iff.mpr fun τ ↦ (algEquiv_commute_of_isAbelianGalois τ σ).eq
  rw [h1, Nat.cast_one]

variable {K : Type} [Field K] [NumberField K]

/-- Generic transfer of Dirichlet density, natural density, Chebyshev `ϑ`, and `Li(x)` prime
counting from an abelian Galois extension `L/K` along a group isomorphism `e : A ≃* Gal(L/K)` to
any prime set `S` differing from the Frobenius fibre of `e c` in finitely many primes. -/
private lemma abelian_frob_density_and_primeCount {L A : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] [Group A] (e : A ≃* (L ≃ₐ[K] L)) (c : A)
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hfin : (S ∆ frobeniusPrimeSet K L (ConjClasses.mk (e c))).Finite) :
    NumberField.Set.HasDirichletDensity S (1 / (Nat.card A : ℝ)) ∧
      NumberField.Set.HasNaturalDensity S (1 / (Nat.card A : ℝ)) ∧
      ((fun x : ℝ ↦ primeTheta K S x - (1 / (Nat.card A : ℝ)) * x) =o[atTop] (id : ℝ → ℝ)) ∧
      ((fun x : ℝ ↦ primeCount K S x -
          (1 / (Nat.card A : ℝ)) * TauCeti.Real.logIntegral x) =o[atTop]
        fun x : ℝ ↦ x / Real.log x) := by
  have hcard : (Nat.card (L ≃ₐ[K] L) : ℝ) = (Nat.card A : ℝ) := by
    exact_mod_cast Nat.card_congr e.symm.toEquiv
  have hratio : (Nat.card (ConjClasses.mk (e c)).carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) =
      1 / (Nat.card A : ℝ) := by
    rw [card_carrier_mk_div_card_of_isAbelianGalois, hcard]
  have hdir : NumberField.Set.HasDirichletDensity S (1 / (Nat.card A : ℝ)) :=
    (hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet hfin).mpr hratio.symm
  have hnat : NumberField.Set.HasNaturalDensity S (1 / (Nat.card A : ℝ)) :=
    (hasNaturalDensity_iff_of_finite_symmDiff_frobeniusPrimeSet hfin).mpr hratio.symm
  have hthetaFrob : (fun x : ℝ ↦ primeTheta K (frobeniusPrimeSet K L (ConjClasses.mk (e c))) x -
      (1 / (Nat.card A : ℝ)) * x) =o[atTop] (id : ℝ → ℝ) := by
    rw [← hratio]
    have h := (frobeniusPsi_asymptotic K L (ConjClasses.mk (e c))).sub
      (frobeniusPsi_sub_frobeniusTheta_isLittleO (ConjClasses.mk (e c)))
    exact (h.congr_left fun x ↦ by
      rw [frobeniusTheta_def]
      ring).congr_right fun _ ↦ rfl
  have htheta : (fun x : ℝ ↦ primeTheta K S x - (1 / (Nat.card A : ℝ)) * x) =o[atTop]
      (id : ℝ → ℝ) :=
    (primeTheta_asymptotic_iff_of_finite_symmDiff hfin).mpr hthetaFrob
  have hpi : (fun x : ℝ ↦ primeCount K S x -
      (1 / (Nat.card A : ℝ)) * TauCeti.Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
    NumberField.Set.hasNaturalDensity_iff_isLittleO_logIntegral.mp hnat
  exact ⟨hdir, hnat, htheta, hpi⟩

/-! #### Ray class equidistribution -/

/-- **Dirichlet density of primes in a ray class.** For every modulus `𝔪` of `K` and every ray
class `c : RayClassGroup 𝔪`, `rayClassPrimeSet 𝔪 c` has Dirichlet density
`1 / #(RayClassGroup 𝔪)`. -/
theorem hasDirichletDensity_rayClassPrimeSet (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    NumberField.Set.HasDirichletDensity (rayClassPrimeSet 𝔪 c)
      (1 / (Nat.card (RayClassGroup 𝔪) : ℝ)) :=
  (abelian_frob_density_and_primeCount (rayClassArtinEquiv 𝔪) c
    (finite_symmDiff_rayClassPrimeSet_frobeniusPrimeSet 𝔪 c)).1

/-- **Natural density of primes in a ray class.** For every modulus `𝔪` of `K` and every ray class
`c : RayClassGroup 𝔪`, `rayClassPrimeSet 𝔪 c` has natural density `1 / #(RayClassGroup 𝔪)`. -/
theorem hasNaturalDensity_rayClassPrimeSet (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    NumberField.Set.HasNaturalDensity (rayClassPrimeSet 𝔪 c)
      (1 / (Nat.card (RayClassGroup 𝔪) : ℝ)) :=
  (abelian_frob_density_and_primeCount (rayClassArtinEquiv 𝔪) c
    (finite_symmDiff_rayClassPrimeSet_frobeniusPrimeSet 𝔪 c)).2.1

/-- **Infinitude of primes in every ray class.** Every ray class `c : RayClassGroup 𝔪` contains
infinitely many height-one prime ideals coprime to `𝔪`. -/
theorem infinite_rayClassPrimeSet (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (rayClassPrimeSet 𝔪 c).Infinite :=
  (hasDirichletDensity_rayClassPrimeSet 𝔪 c).infinite
    (one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- **Chebyshev `ϑ` asymptotic for a ray class.** The logarithmically weighted prime count over
`rayClassPrimeSet 𝔪 c` satisfies `ϑ(x) = (1 / #(RayClassGroup 𝔪)) x + o(x)`. -/
theorem primeTheta_rayClassPrimeSet_asymptotic (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ primeTheta K (rayClassPrimeSet 𝔪 c) x -
      (1 / (Nat.card (RayClassGroup 𝔪) : ℝ)) * x) =o[atTop] (id : ℝ → ℝ) :=
  (abelian_frob_density_and_primeCount (rayClassArtinEquiv 𝔪) c
    (finite_symmDiff_rayClassPrimeSet_frobeniusPrimeSet 𝔪 c)).2.2.1

/-- **Prime ideal theorem with `Li(x)` remainder for a ray class.** The unweighted prime count over
`rayClassPrimeSet 𝔪 c` satisfies `π(x) = (1 / #(RayClassGroup 𝔪)) Li(x) + o(x / log x)`. -/
theorem primeCount_rayClassPrimeSet_sub_mul_logIntegral_isLittleO (𝔪 : Modulus K)
    (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ primeCount K (rayClassPrimeSet 𝔪 c) x -
        (1 / (Nat.card (RayClassGroup 𝔪) : ℝ)) * TauCeti.Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
  (abelian_frob_density_and_primeCount (rayClassArtinEquiv 𝔪) c
    (finite_symmDiff_rayClassPrimeSet_frobeniusPrimeSet 𝔪 c)).2.2.2

/-- **Prime ideal theorem in asymptotic-equivalence form for a ray class.** The number of primes in
`rayClassPrimeSet 𝔪 c` of norm at most `x` is asymptotic to `(1 / #(RayClassGroup 𝔪)) Li(x)`. -/
theorem primeCount_rayClassPrimeSet_isEquivalent_logIntegral (𝔪 : Modulus K)
    (c : RayClassGroup 𝔪) :
    primeCount K (rayClassPrimeSet 𝔪 c) ~[atTop]
      fun x : ℝ ↦ (1 / (Nat.card (RayClassGroup 𝔪) : ℝ)) * TauCeti.Real.logIntegral x :=
  (primeCount_rayClassPrimeSet_sub_mul_logIntegral_isLittleO 𝔪 c).trans_isBigO
    (TauCeti.Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right
      (one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))

/-! #### Ideal class equidistribution -/

private lemma natCard_classGroup_eq_classNumber :
    Nat.card (ClassGroup (𝓞 K)) = classNumber K := by
  rw [classNumber, Nat.card_eq_fintype_card]

/-- **Dirichlet density of primes in an ideal class.** Every ideal class `c : ClassGroup (𝓞 K)` has
Dirichlet density `1 / classNumber K`. -/
theorem hasDirichletDensity_classGroupPrimeSet (c : ClassGroup (𝓞 K)) :
    NumberField.Set.HasDirichletDensity (classGroupPrimeSet K c) (1 / (classNumber K : ℝ)) := by
  rw [← natCard_classGroup_eq_classNumber]
  exact (abelian_frob_density_and_primeCount (hilbertClassArtinEquiv K) c
    (by rw [classGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).1

/-- **Natural density of primes in an ideal class.** Every ideal class `c : ClassGroup (𝓞 K)` has
natural density `1 / classNumber K`. -/
theorem hasNaturalDensity_classGroupPrimeSet (c : ClassGroup (𝓞 K)) :
    NumberField.Set.HasNaturalDensity (classGroupPrimeSet K c) (1 / (classNumber K : ℝ)) := by
  rw [← natCard_classGroup_eq_classNumber]
  exact (abelian_frob_density_and_primeCount (hilbertClassArtinEquiv K) c
    (by rw [classGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).2.1

/-- **Infinitude of primes in every ideal class.** Every ideal class `c : ClassGroup (𝓞 K)`
contains infinitely many height-one prime ideals of `𝓞 K`. -/
theorem infinite_classGroupPrimeSet (c : ClassGroup (𝓞 K)) :
    (classGroupPrimeSet K c).Infinite :=
  (hasDirichletDensity_classGroupPrimeSet c).infinite
    (one_div_ne_zero (Nat.cast_ne_zero.mpr (NumberField.classNumber_pos K).ne'))

/-- **Chebyshev `ϑ` asymptotic for an ideal class.** -/
theorem primeTheta_classGroupPrimeSet_asymptotic (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ primeTheta K (classGroupPrimeSet K c) x -
      (1 / (classNumber K : ℝ)) * x) =o[atTop] (id : ℝ → ℝ) := by
  rw [← natCard_classGroup_eq_classNumber]
  exact (abelian_frob_density_and_primeCount (hilbertClassArtinEquiv K) c
    (by rw [classGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).2.2.1

/-- **Prime ideal theorem with `Li(x)` remainder for an ideal class.** -/
theorem primeCount_classGroupPrimeSet_sub_mul_logIntegral_isLittleO (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ primeCount K (classGroupPrimeSet K c) x -
        (1 / (classNumber K : ℝ)) * TauCeti.Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  rw [← natCard_classGroup_eq_classNumber]
  exact (abelian_frob_density_and_primeCount (hilbertClassArtinEquiv K) c
    (by rw [classGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).2.2.2

/-- **Prime ideal theorem in asymptotic-equivalence form for an ideal class.** -/
theorem primeCount_classGroupPrimeSet_isEquivalent_logIntegral (c : ClassGroup (𝓞 K)) :
    primeCount K (classGroupPrimeSet K c) ~[atTop]
      fun x : ℝ ↦ (1 / (classNumber K : ℝ)) * TauCeti.Real.logIntegral x :=
  (primeCount_classGroupPrimeSet_sub_mul_logIntegral_isLittleO c).trans_isBigO
    (TauCeti.Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right
      (one_div_ne_zero (Nat.cast_ne_zero.mpr (NumberField.classNumber_pos K).ne')))

/-! #### Narrow class group equidistribution -/

/-- **Dirichlet density of primes in a narrow ideal class.** Every narrow class
`c : NarrowClassGroup K` has Dirichlet density `1 / #(NarrowClassGroup K)`. -/
theorem hasDirichletDensity_narrowClassGroupPrimeSet (c : NarrowClassGroup K) :
    NumberField.Set.HasDirichletDensity (narrowClassGroupPrimeSet K c)
      (1 / (Nat.card (NarrowClassGroup K) : ℝ)) :=
  (abelian_frob_density_and_primeCount (narrowHilbertClassArtinEquiv K) c
    (by rw [narrowClassGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).1

/-- **Natural density of primes in a narrow ideal class.** Every narrow class
`c : NarrowClassGroup K` has natural density `1 / #(NarrowClassGroup K)`. -/
theorem hasNaturalDensity_narrowClassGroupPrimeSet (c : NarrowClassGroup K) :
    NumberField.Set.HasNaturalDensity (narrowClassGroupPrimeSet K c)
      (1 / (Nat.card (NarrowClassGroup K) : ℝ)) :=
  (abelian_frob_density_and_primeCount (narrowHilbertClassArtinEquiv K) c
    (by rw [narrowClassGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).2.1

/-- **Infinitude of primes in every narrow ideal class.** Every narrow class
`c : NarrowClassGroup K` contains infinitely many height-one prime ideals of `𝓞 K`. -/
theorem infinite_narrowClassGroupPrimeSet (c : NarrowClassGroup K) :
    (narrowClassGroupPrimeSet K c).Infinite := by
  have : Finite (NarrowClassGroup K) :=
    Finite.of_equiv _ (narrowEquivNarrowClassGroup (K := K)).toEquiv
  exact (hasDirichletDensity_narrowClassGroupPrimeSet c).infinite
    (one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- **Chebyshev `ϑ` asymptotic for a narrow ideal class.** -/
theorem primeTheta_narrowClassGroupPrimeSet_asymptotic (c : NarrowClassGroup K) :
    (fun x : ℝ ↦ primeTheta K (narrowClassGroupPrimeSet K c) x -
      (1 / (Nat.card (NarrowClassGroup K) : ℝ)) * x) =o[atTop] (id : ℝ → ℝ) :=
  (abelian_frob_density_and_primeCount (narrowHilbertClassArtinEquiv K) c
    (by rw [narrowClassGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).2.2.1

/-- **Prime ideal theorem with `Li(x)` remainder for a narrow ideal class.** -/
theorem primeCount_narrowClassGroupPrimeSet_sub_mul_logIntegral_isLittleO
    (c : NarrowClassGroup K) :
    (fun x : ℝ ↦ primeCount K (narrowClassGroupPrimeSet K c) x -
        (1 / (Nat.card (NarrowClassGroup K) : ℝ)) * TauCeti.Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
  (abelian_frob_density_and_primeCount (narrowHilbertClassArtinEquiv K) c
    (by rw [narrowClassGroupPrimeSet_eq_frobeniusPrimeSet]; simp)).2.2.2

/-- **Prime ideal theorem in asymptotic-equivalence form for a narrow ideal class.** -/
theorem primeCount_narrowClassGroupPrimeSet_isEquivalent_logIntegral (c : NarrowClassGroup K) :
    primeCount K (narrowClassGroupPrimeSet K c) ~[atTop]
      fun x : ℝ ↦ (1 / (Nat.card (NarrowClassGroup K) : ℝ)) * TauCeti.Real.logIntegral x := by
  have : Finite (NarrowClassGroup K) :=
    Finite.of_equiv _ (narrowEquivNarrowClassGroup (K := K)).toEquiv
  exact (primeCount_narrowClassGroupPrimeSet_sub_mul_logIntegral_isLittleO c).trans_isBigO
    (TauCeti.Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right
      (one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))

/-! #### Order Picard group equidistribution -/

/-- **Dirichlet density of primes in an order Picard class.** For every order `O` in `K` and every
class `c : Pic O`, `picClassPrimeSet O c` has Dirichlet density `1 / #(Pic O)`. -/
theorem hasDirichletDensity_picClassPrimeSet (O : NumberFieldOrder K) (c : Pic O) :
    NumberField.Set.HasDirichletDensity (picClassPrimeSet O c) (1 / (Nat.card (Pic O) : ℝ)) :=
  (abelian_frob_density_and_primeCount (ringClassArtinEquiv O) c
    (finite_symmDiff_picClassPrimeSet_frobeniusPrimeSet O c)).1

/-- **Natural density of primes in an order Picard class.** For every order `O` in `K` and every
class `c : Pic O`, `picClassPrimeSet O c` has natural density `1 / #(Pic O)`. -/
theorem hasNaturalDensity_picClassPrimeSet (O : NumberFieldOrder K) (c : Pic O) :
    NumberField.Set.HasNaturalDensity (picClassPrimeSet O c) (1 / (Nat.card (Pic O) : ℝ)) :=
  (abelian_frob_density_and_primeCount (ringClassArtinEquiv O) c
    (finite_symmDiff_picClassPrimeSet_frobeniusPrimeSet O c)).2.1

/-- **Infinitude of primes in every order Picard class.** Every Picard class `c : Pic O` contains
infinitely many height-one prime ideals of `𝓞 K` coprime to the conductor of `O`. -/
theorem infinite_picClassPrimeSet (O : NumberFieldOrder K) (c : Pic O) :
    (picClassPrimeSet O c).Infinite :=
  (hasDirichletDensity_picClassPrimeSet O c).infinite
    (one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- **Chebyshev `ϑ` asymptotic for an order Picard class.** -/
theorem primeTheta_picClassPrimeSet_asymptotic (O : NumberFieldOrder K) (c : Pic O) :
    (fun x : ℝ ↦ primeTheta K (picClassPrimeSet O c) x -
      (1 / (Nat.card (Pic O) : ℝ)) * x) =o[atTop] (id : ℝ → ℝ) :=
  (abelian_frob_density_and_primeCount (ringClassArtinEquiv O) c
    (finite_symmDiff_picClassPrimeSet_frobeniusPrimeSet O c)).2.2.1

/-- **Prime ideal theorem with `Li(x)` remainder for an order Picard class.** -/
theorem primeCount_picClassPrimeSet_sub_mul_logIntegral_isLittleO (O : NumberFieldOrder K)
    (c : Pic O) :
    (fun x : ℝ ↦ primeCount K (picClassPrimeSet O c) x -
        (1 / (Nat.card (Pic O) : ℝ)) * TauCeti.Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
  (abelian_frob_density_and_primeCount (ringClassArtinEquiv O) c
    (finite_symmDiff_picClassPrimeSet_frobeniusPrimeSet O c)).2.2.2

/-- **Prime ideal theorem in asymptotic-equivalence form for an order Picard class.** -/
theorem primeCount_picClassPrimeSet_isEquivalent_logIntegral (O : NumberFieldOrder K) (c : Pic O) :
    primeCount K (picClassPrimeSet O c) ~[atTop]
      fun x : ℝ ↦ (1 / (Nat.card (Pic O) : ℝ)) * TauCeti.Real.logIntegral x :=
  (primeCount_picClassPrimeSet_sub_mul_logIntegral_isLittleO O c).trans_isBigO
    (TauCeti.Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right
      (one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))

end DensitiesAndAsymptotics

/-! ### Non-vacuity witnesses over `ℚ` modulo `(4)·∞` -/

section RatModulusFourWitnesses

/-- The ray class group of `ℚ` modulo `(4)·∞` has order `2`, hence is `Nontrivial`. -/
instance instNontrivialRayClassGroupRatModulusFour :
    Nontrivial (RayClassGroup (ratModulus 4 four_ne_zero)) := by
  have heq : Nat.card (RayClassGroup (ratModulus 4 four_ne_zero)) = 2 := by
    rw [Nat.card_congr (ratModulusEquivZMod 4 four_ne_zero).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  exact Finite.one_lt_card_iff_nontrivial.mp (by rw [heq]; decide)

private def ratPrimeOfPrime (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

private lemma absNorm_ratPrimeOfPrime (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (ratPrimeOfPrime p hp).asIdeal = p := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

/-- **Concrete `[Nontrivial]` witness over `ℚ` at `ratModulus 4 four_ne_zero`.** The modulus
`(4)·∞` has two distinct ray classes (each of Dirichlet and natural density `1/2`), represented
concretely by the rational primes `5 ≡ 1 (mod 4)` and `3 ≡ -1 (mod 4)`, while the prime `2` lies
in the modulus support and therefore belongs to neither ray-class prime set. -/
theorem exists_disjoint_infinite_rayClassPrimeSet_ratModulus_four :
    ∃ (c₁ c₂ : RayClassGroup (ratModulus 4 four_ne_zero))
      (𝔭₁ 𝔭₂ 𝔭_ram : HeightOneSpectrum (𝓞 ℚ)),
      c₁ ≠ c₂ ∧
        Disjoint (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁)
          (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂) ∧
        (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁).Infinite ∧
        (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂).Infinite ∧
        NumberField.Set.HasNaturalDensity
          (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁) (1 / 2) ∧
        NumberField.Set.HasNaturalDensity
          (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂) (1 / 2) ∧
        𝔭₁ ∈ rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁ ∧
        𝔭₂ ∈ rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂ ∧
        𝔭_ram ∈ (ratModulus 4 four_ne_zero).support ∧
        𝔭_ram ∉ rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁ ∧
        𝔭_ram ∉ rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂ := by
  let e := ratModulusEquivZMod 4 four_ne_zero
  let c₁ : RayClassGroup (ratModulus 4 four_ne_zero) := e.symm 1
  let c₂ : RayClassGroup (ratModulus 4 four_ne_zero) := e.symm (-1)
  let 𝔭₁ := ratPrimeOfPrime 5 (by decide)
  let 𝔭₂ := ratPrimeOfPrime 3 (by decide)
  let 𝔭_ram := ratPrimeOfPrime 2 Nat.prime_two
  have hcne : c₁ ≠ c₂ := fun h ↦ by
    have h1 : (1 : (ZMod 4)ˣ) = -1 := e.symm.injective h
    exact absurd (congrArg Units.val h1) (by decide)
  have hcard : Nat.card (RayClassGroup (ratModulus 4 four_ne_zero)) = 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hmem₁ : 𝔭₁ ∈ rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁ := by
    have hnot : ((4 : ℕ) : 𝓞 ℚ) ∉ 𝔭₁.asIdeal := by
      rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_ratPrimeOfPrime]
      decide
    have hcop : (ratModulus 4 four_ne_zero).IsCoprimeTo 𝔭₁.asIdeal :=
      Modulus.mem_integralIdealsPrimeTo.mp
        (asIdeal_mem_integralIdealsPrimeTo_ratModulus_iff.mpr hnot)
    refine ⟨hcop, e.injective ?_⟩
    rw [MulEquiv.apply_symm_apply]
    ext
    rw [coe_ratModulusEquivZMod_idealClass, absNorm_ratPrimeOfPrime]
    decide
  have hmem₂ : 𝔭₂ ∈ rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂ := by
    have hnot : ((4 : ℕ) : 𝓞 ℚ) ∉ 𝔭₂.asIdeal := by
      rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_ratPrimeOfPrime]
      decide
    have hcop : (ratModulus 4 four_ne_zero).IsCoprimeTo 𝔭₂.asIdeal :=
      Modulus.mem_integralIdealsPrimeTo.mp
        (asIdeal_mem_integralIdealsPrimeTo_ratModulus_iff.mpr hnot)
    refine ⟨hcop, e.injective ?_⟩
    rw [MulEquiv.apply_symm_apply]
    ext
    rw [coe_ratModulusEquivZMod_idealClass, absNorm_ratPrimeOfPrime]
    decide
  have hram : 𝔭_ram ∈ (ratModulus 4 four_ne_zero).support := by
    rw [mem_ratModulus_support_iff,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_ratPrimeOfPrime]
    decide
  have hd₁ : NumberField.Set.HasNaturalDensity
      (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁) (1 / 2) := by
    have h := hasNaturalDensity_rayClassPrimeSet (ratModulus 4 four_ne_zero) c₁
    rwa [hcard, Nat.cast_ofNat] at h
  have hd₂ : NumberField.Set.HasNaturalDensity
      (rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂) (1 / 2) := by
    have h := hasNaturalDensity_rayClassPrimeSet (ratModulus 4 four_ne_zero) c₂
    rwa [hcard, Nat.cast_ofNat] at h
  exact ⟨c₁, c₂, 𝔭₁, 𝔭₂, 𝔭_ram, hcne, disjoint_rayClassPrimeSet hcne,
    infinite_rayClassPrimeSet _ c₁, infinite_rayClassPrimeSet _ c₂, hd₁, hd₂, hmem₁, hmem₂, hram,
    notMem_rayClassPrimeSet_of_mem_support hram, notMem_rayClassPrimeSet_of_mem_support hram⟩

end RatModulusFourWitnesses

end TauCeti.ClassFieldTheory
