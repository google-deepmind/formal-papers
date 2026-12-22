module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.Dedekind
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# The 2-Hilbert Class Field and Compositum Embedding

Under standard Lean axioms, this module develops the class-field-theoretic prerequisites for
class group $2$-rank stabilization along $\mathbb{Z}_2$-towers:

1. **Odd-order quotient of finite abelian groups**: defines the odd-order subgroup
   `Iwasawa.oddOrderSubgroup` of a commutative group, proves that the quotient of a finite
   commutative group by its odd-order subgroup is a $2$-group
   (`Iwasawa.isPGroup_quotient_oddOrderSubgroup`), and proves that quotienting by it preserves the
   $2$-rank (`Iwasawa.twoRank_quotient_oddOrderSubgroup`).
2. **Existence and universal property of the $2$-Hilbert class field**: constructs the $2$-Hilbert
   class field $H_2$ of a finite Galois extension $E / k_0$ of number fields inside the Hilbert
   class field, proves that $H_2 / k_0$ is Galois with $\mathrm{Gal}(H_2 / E) \simeq
   \mathrm{Cl}(\mathcal{O}_E) / \mathrm{Cl}(\mathcal{O}_E)_{\mathrm{odd}}$, and establishes its
   universal property among finite everywhere unramified abelian $2$-extensions of $E$
   (`Iwasawa.twoHilbertClassField_exists`).
3. **Compositum embedding for intermediate fields**: proves that for any intermediate field
   $k_0 \le E_0 \le E$, every finite everywhere unramified abelian $2$-extension $F / E_0$ embeds
   over $E_0$ into $H_2$ (`Iwasawa.exists_compositum_twoHilbert_embedding`).

## Main declarations

* `Iwasawa.oddOrderSubgroup`, `Iwasawa.oddOrderSubgroup_def`,
  `Iwasawa.mem_oddOrderSubgroup_iff`: the subgroup of odd-order elements of a commutative group.
* `Iwasawa.isPGroup_quotient_oddOrderSubgroup`, `Iwasawa.twoRank_quotient_oddOrderSubgroup`: the
  quotient by the odd-order subgroup is a $2$-group preserving $2$-rank.
* `Iwasawa.twoHilbertClassField_exists`: existence and universal property of the $2$-Hilbert
  class field $H_2$ of $E$ over a Galois base $k_0$.
* `Iwasawa.exists_compositum_twoHilbert_embedding`: embedding of any everywhere unramified
  abelian $2$-extension of an intermediate field $E_0$ ($k_0 \le E_0 \le E$) into $H_2$.

## References

* Mohamed Mahmoud Chems-Eddin, *The rank of the 2-class group of some fields with large degree*,
  arXiv:2001.00865 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory
open scoped NumberField

namespace Iwasawa

/-! ### 1. Private Galois and ramification transport helpers -/

section TransportHelpers

private theorem isUnramifiedAtInfinitePlaces_of_ringEquiv
    {K₁ K₂ L M : Type*} [Field K₁] [Field K₂] [Field L] [Field M] [Algebra K₁ L] [Algebra K₂ M]
    [h : IsUnramifiedAtInfinitePlaces K₁ L] (f : K₁ ≃+* K₂) (ψ : L ≃+* M)
    (hcomm : (algebraMap K₂ M).comp (f : K₁ →+* K₂) = (ψ : L →+* M).comp (algebraMap K₁ L)) :
    IsUnramifiedAtInfinitePlaces K₂ M where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    rcases InfinitePlace.isUnramified_iff.mp (h.isUnramified (w.comap (ψ : L →+* M))) with hr | hc
    · exact .inl ((InfinitePlace.isReal_comap_iff ψ).mp hr)
    · rw [← InfinitePlace.comap_comp, ← hcomm, InfinitePlace.comap_comp,
        ← InfinitePlace.not_isReal_iff_isComplex] at hc
      exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦
        hc ((InfinitePlace.isReal_comap_iff f).mpr hr))

private theorem isUnramifiedAt_of_ringEquiv {R₁ R₂ A B : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing A] [CommRing B] [Algebra R₁ A] [Algebra R₂ B]
    (f : R₁ ≃+* R₂) (ψ : A ≃+* B)
    (hcomm : (algebraMap R₂ B).comp (f : R₁ →+* R₂) = (ψ : A →+* B).comp (algebraMap R₁ A))
    {q : Ideal B} [q.IsPrime] (hA : Algebra.IsUnramifiedAt R₁ (q.comap (ψ : A →+* B))) :
    Algebra.IsUnramifiedAt R₂ q :=
  (RingEquiv.isUnramifiedAt_iff_of_eq_comap f ψ hcomm rfl).mp hA

private theorem ringOfIntegers_coe_algebraMap {A B : Type*} [Field A] [Field B] [Algebra A B]
    (y : 𝓞 A) : ((algebraMap (𝓞 A) (𝓞 B) y : 𝓞 B) : B) = algebraMap A B (y : A) := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 A) (𝓞 B) B,
    IsScalarTower.algebraMap_apply (𝓞 A) A B, ← RingOfIntegers.coe_eq_algebraMap]

private theorem mapRingEquiv_comm {A₁ A₂ B₁ B₂ : Type*} [Field A₁] [Field A₂] [Field B₁]
    [Field B₂] [Algebra A₁ B₁] [Algebra A₂ B₂] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hcomm : (algebraMap A₂ B₂).comp (eA : A₁ →+* A₂) = (eB : B₁ →+* B₂).comp (algebraMap A₁ B₁)) :
    (algebraMap (𝓞 A₂) (𝓞 B₂)).comp (RingOfIntegers.mapRingEquiv eA : 𝓞 A₁ →+* 𝓞 A₂) =
      (RingOfIntegers.mapRingEquiv eB : 𝓞 B₁ →+* 𝓞 B₂).comp (algebraMap (𝓞 A₁) (𝓞 B₁)) := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  change ((algebraMap (𝓞 A₂) (𝓞 B₂) (RingOfIntegers.mapRingEquiv eA x) : 𝓞 B₂) : B₂) =
    ((RingOfIntegers.mapRingEquiv eB (algebraMap (𝓞 A₁) (𝓞 B₁) x) : 𝓞 B₂) : B₂)
  rw [ringOfIntegers_coe_algebraMap, NumberField.RingOfIntegers.mapRingEquiv_apply,
    NumberField.RingOfIntegers.mapRingEquiv_apply, ringOfIntegers_coe_algebraMap]
  exact RingHom.congr_fun hcomm (x : A₁)

private theorem isUnramifiedAt_of_square_ringEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L₁), Algebra.IsUnramifiedAt (𝓞 K₁) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 L₂)) : Algebra.IsUnramifiedAt (𝓞 K₂) w.asIdeal := by
  let q := w.asIdeal.comap (RingOfIntegers.mapRingEquiv eL : 𝓞 L₁ →+* 𝓞 L₂)
  have hq_ne : q ≠ ⊥ := (Ideal.comap_mapRingEquiv_eq_bot_iff w.asIdeal eL).not.mpr w.ne_bot
  exact isUnramifiedAt_of_ringEquiv (RingOfIntegers.mapRingEquiv eK)
    (RingOfIntegers.mapRingEquiv eL) (mapRingEquiv_comm eK eL hcomm)
    (hunr ⟨q, inferInstance, hq_ne⟩)

private theorem finrank_eq_of_ringEquiv {E₁ E₂ M₁ M₂ : Type*} [Field E₁] [Field E₂] [Field M₁]
    [Field M₂] [NumberField E₁] [NumberField E₂] [NumberField M₁] [NumberField M₂]
    [Algebra E₁ M₁] [Algebra E₂ M₂] (eE : E₁ ≃+* E₂) (eM : M₁ ≃+* M₂) :
    Module.finrank E₂ M₂ = Module.finrank E₁ M₁ := by
  let lE : E₁ ≃ₗ[ℚ] E₂ :=
    { __ := eE, map_smul' := fun q z ↦ by
        change eE (q • z) = q • eE z; rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
  let lM : M₁ ≃ₗ[ℚ] M₂ :=
    { __ := eM, map_smul' := fun q z ↦ by
        change eM (q • z) = q • eM z; rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
  have hmul : Module.finrank ℚ E₁ * Module.finrank E₂ M₂ =
      Module.finrank ℚ E₁ * Module.finrank E₁ M₁ := by
    calc Module.finrank ℚ E₁ * Module.finrank E₂ M₂
        = Module.finrank ℚ E₂ * Module.finrank E₂ M₂ := by rw [lE.finrank_eq]
      _ = Module.finrank ℚ M₂ := Module.finrank_mul_finrank ℚ E₂ M₂
      _ = Module.finrank ℚ M₁ := lM.finrank_eq.symm
      _ = Module.finrank ℚ E₁ * Module.finrank E₁ M₁ := (Module.finrank_mul_finrank ℚ E₁ M₁).symm
  exact mul_left_cancel₀ (Module.finrank_pos (R := ℚ) (M := E₁)).ne' hmul

private def galEquivOfRingEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁)) :
    Gal(L₁/K₁) ≃* Gal(L₂/K₂) where
  toFun σ :=
    AlgEquiv.ofCommutes (eL.symm.trans (σ.toRingEquiv.trans eL)) fun r ↦ by
      obtain ⟨r₀, rfl⟩ := eK.surjective r
      change eL (σ (eL.symm (algebraMap K₂ L₂ (eK r₀)))) = algebraMap K₂ L₂ (eK r₀)
      have h1 : algebraMap K₂ L₂ (eK r₀) = eL (algebraMap K₁ L₁ r₀) := RingHom.congr_fun hcomm r₀
      rw [h1, eL.symm_apply_apply, σ.commutes]
  invFun τ :=
    AlgEquiv.ofCommutes (eL.trans (τ.toRingEquiv.trans eL.symm)) fun r ↦ by
      change eL.symm (τ (eL (algebraMap K₁ L₁ r))) = algebraMap K₁ L₁ r
      have h1 : algebraMap K₂ L₂ (eK r) = eL (algebraMap K₁ L₁ r) := RingHom.congr_fun hcomm r
      rw [← h1, τ.commutes, h1, eL.symm_apply_apply]
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' _ _ := by ext x; simp

private theorem isGalois_of_ringEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    [IsGalois K₁ L₁] [FiniteDimensional K₁ L₁] [FiniteDimensional K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (hfin : Module.finrank K₂ L₂ = Module.finrank K₁ L₁) :
    IsGalois K₂ L₂ := by
  refine IsGalois.of_card_aut_eq_finrank K₂ L₂ ?_
  rw [← Nat.card_congr (galEquivOfRingEquiv eK eL hcomm).toEquiv,
    IsGalois.card_aut_eq_finrank K₁ L₁, hfin]

private theorem isAbelianGalois_of_ringEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    [IsAbelianGalois K₁ L₁] [FiniteDimensional K₁ L₁] [FiniteDimensional K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (hfin : Module.finrank K₂ L₂ = Module.finrank K₁ L₁) :
    IsAbelianGalois K₂ L₂ := by
  have _ : IsGalois K₂ L₂ := isGalois_of_ringEquiv eK eL hcomm hfin
  let eGal := galEquivOfRingEquiv eK eL hcomm
  have _ : IsMulCommutative Gal(L₂/K₂) := ⟨⟨fun σ τ ↦ by
    obtain ⟨σ₀, rfl⟩ := eGal.surjective σ; obtain ⟨τ₀, rfl⟩ := eGal.surjective τ
    rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm σ₀ τ₀]⟩⟩
  exact ⟨⟩

private theorem exists_typeZero_extension (k L : Type*) [Field k] [Field L]
    [NumberField k] [NumberField L] [Algebra k L] :
    ∃ (k₀ L₀ : Type) (_ : Field k₀) (_ : Field L₀) (_ : NumberField k₀) (_ : NumberField L₀)
      (_ : Algebra k₀ L₀) (eK : k ≃+* k₀) (eL : L ≃+* L₀),
      (algebraMap k₀ L₀).comp (eK : k →+* k₀) = (eL : L →+* L₀).comp (algebraMap k L) ∧
        Module.finrank k₀ L₀ = Module.finrank k L := by
  let ιL : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L_alg : IntermediateField ℚ (AlgebraicClosure ℚ) := ιL.fieldRange
  have _ : FiniteDimensional ℚ L_alg := Module.Finite.equiv ιL.equivFieldRange.toLinearEquiv
  have _ : NumberField L_alg := ⟨⟩
  let ιk := ιL.comp (IsScalarTower.toAlgHom ℚ k L)
  let k_alg : IntermediateField ℚ (AlgebraicClosure ℚ) := ιk.fieldRange
  have _ : FiniteDimensional ℚ k_alg := Module.Finite.equiv ιk.equivFieldRange.toLinearEquiv
  have _ : NumberField k_alg := ⟨⟩
  have hk_le_L : k_alg ≤ L_alg := by rintro x ⟨y, rfl⟩; exact ⟨algebraMap k L y, rfl⟩
  let _ : Algebra k_alg L_alg := (IntermediateField.inclusion hk_le_L).toAlgebra
  have _ : IsScalarTower ℚ k_alg L_alg := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eK : k ≃+* k_alg := ιk.equivFieldRange.toRingEquiv
  let eL : L ≃+* L_alg := ιL.equivFieldRange.toRingEquiv
  exact ⟨k_alg, L_alg, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    eK, eL, rfl, finrank_eq_of_ringEquiv eK eL⟩

end TransportHelpers

/-! ### 2. Odd-order subgroup and 2-group quotient -/

section OddOrder

/-- The subgroup $\{a \in A \mid \mathrm{Odd}(\mathrm{ord}(a))\}$ of elements of odd order in a
commutative group $A$. -/
def oddOrderSubgroup (A : Type*) [Group A] (hcomm : ∀ a b : A, a * b = b * a) :
    Subgroup A where
  carrier := { a : A | Odd (orderOf a) }
  one_mem' := by simp
  mul_mem' {a b} ha hb := (ha.mul hb).of_dvd_nat
    ((Commute.orderOf_mul_dvd_lcm (hcomm a b)).trans
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
  inv_mem' {a} ha := by simpa using ha

/-- Definitional carrier equation for `Iwasawa.oddOrderSubgroup`. -/
theorem oddOrderSubgroup_def (A : Type*) [Group A] (hcomm : ∀ a b : A, a * b = b * a) :
    (oddOrderSubgroup A hcomm : Set A) = { a : A | Odd (orderOf a) } := by rfl

/-- An element belongs to `Iwasawa.oddOrderSubgroup A hcomm` if and only if its order is odd. -/
@[simp, grind =]
theorem mem_oddOrderSubgroup_iff {A : Type*} [Group A] (hcomm : ∀ a b : A, a * b = b * a)
    {a : A} :
    a ∈ oddOrderSubgroup A hcomm ↔ Odd (orderOf a) := Iff.rfl

/-- The quotient of a finite commutative group by its odd-order subgroup is a $2$-group. -/
theorem isPGroup_quotient_oddOrderSubgroup (A : Type*) [Group A] [Finite A]
    (hcomm : ∀ a b : A, a * b = b * a) :
    let _ : (oddOrderSubgroup A hcomm).Normal := ⟨fun n hn g ↦ by
      rw [mem_oddOrderSubgroup_iff] at hn ⊢; simpa [hcomm g n] using hn⟩
    IsPGroup 2 (A ⧸ oddOrderSubgroup A hcomm) := by
  intro _
  rw [isPGroup_iff_pow_pow_eq_one]
  intro g
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  set n := orderOf a
  have hn : n ≠ 0 := (orderOf_pos a).ne'
  set k := n.factorization 2
  set m := n / 2 ^ k
  have hmul : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2dvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_oddOrderSubgroup_iff]
  exact (Nat.odd_iff.mpr (by omega) : Odd m).of_dvd_nat
    (orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, hmul, pow_orderOf_eq_one]))

/-- Quotienting a finite commutative group by its odd-order subgroup preserves its $2$-rank. -/
theorem twoRank_quotient_oddOrderSubgroup (A : Type*) [CommGroup A] [Finite A] :
    twoRank (A ⧸ oddOrderSubgroup A mul_comm) = twoRank A := by
  refine (MonoidHom.twoRank_eq_twoRank_iff_ker_le_square
    (QuotientGroup.mk' (oddOrderSubgroup A mul_comm)) (QuotientGroup.mk'_surjective _)).mpr ?_
  rw [QuotientGroup.ker_mk']
  intro a ha
  rw [mem_oddOrderSubgroup_iff] at ha
  obtain ⟨t, ht⟩ := ha
  refine Subgroup.mem_square.mpr ⟨a ^ (t + 1), ?_⟩
  have h1 : a ^ (t + 1) * a ^ (t + 1) = a ^ (orderOf a + 1) := by
    rw [← pow_add]; congr 1; rw [ht]; ring
  rw [h1, pow_succ, pow_orderOf_eq_one, one_mul]

end OddOrder

/-! ### 3. The $2$-Hilbert class field and inertia compositum embedding -/

section TwoHilbert

private theorem separableClosureAlgEquiv_symm_apply {K L : Type*} [Field K] [Field L]
    [Algebra K L] (σ : L →ₐ[K] SeparableClosure K) (z : SeparableClosure L) :
    (separableClosureAlgEquiv K L σ).symm z = separableClosureRingEquiv K L σ z := by
  apply (separableClosureAlgEquiv K L σ).injective
  rw [AlgEquiv.apply_symm_apply, separableClosureAlgEquiv_apply, RingEquiv.symm_apply_apply]

private theorem isUnramifiedAt_of_algHom {E M H : Type*} [Field E] [Field M] [Field H]
    [NumberField E] [NumberField M] [NumberField H] [Algebra E M] [Algebra E H]
    (φ : M →ₐ[E] H) (hH : ∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := by
  let M' : IntermediateField E H := φ.fieldRange
  have _ : FiniteDimensional E M' := Module.Finite.equiv φ.equivFieldRange.toLinearEquiv
  have _ : FiniteDimensional ℚ M' := Module.Finite.trans E M'
  have _ : NumberField M' := ⟨⟩
  refine isUnramifiedAt_of_square_ringEquiv (RingEquiv.refl E) φ.equivFieldRange.symm.toRingEquiv
    (by ext x; simp [AlgEquiv.commutes]) (fun u ↦ ?_) w
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (u.asIdeal.primesOver (𝓞 H)))
  have _ : Algebra.IsUnramifiedAt (𝓞 E) Q :=
    hH ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q⟩
  have _ : Module.IsTorsionFree (𝓞 M') (𝓞 H) := IsIntegralClosure.isTorsionFree (𝓞 M') H
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 E) u.asIdeal Q

private theorem hilbertClassField_lift_normal (k₀ E : Type) [Field k₀] [Field E]
    [NumberField k₀] [NumberField E] [Algebra k₀ E] [IsGalois k₀ E]
    (ιE : E →ₐ[k₀] SeparableClosure k₀) :
    let eSep := separableClosureAlgEquiv k₀ E ιE
    let H_sc : IntermediateField k₀ (SeparableClosure k₀) :=
      ((hilbertClassField E).restrictScalars k₀).map eSep.symm.toAlgHom
    Normal k₀ H_sc := by
  intro eSep H_sc
  have hE_le_H : ιE.fieldRange ≤ H_sc := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap E (SeparableClosure E) x, (hilbertClassField E).algebraMap_mem x,
      (separableClosureAlgEquiv_symm_apply ιE _).trans
        (separableClosureRingEquiv_algebraMap k₀ E ιE x)⟩
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  have hE_map_symm : ιE.fieldRange.map σ.symm.toAlgHom ≤ ιE.fieldRange :=
    IntermediateField.normal_iff_forall_map_le'.mp (Normal.of_algEquiv ιE.equivFieldRange) σ.symm
  let M' : IntermediateField E (SeparableClosure E) :=
    { carrier := eSep '' (σ '' (H_sc : Set (SeparableClosure k₀)))
      mul_mem' := by rintro _ _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
                     exact ⟨_, ⟨a * b, H_sc.mul_mem ha hb, map_mul σ a b⟩, map_mul eSep _ _⟩
      add_mem' := by rintro _ _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
                     exact ⟨_, ⟨a + b, H_sc.add_mem ha hb, map_add σ a b⟩, map_add eSep _ _⟩
      zero_mem' := ⟨0, ⟨0, H_sc.zero_mem, map_zero σ⟩, map_zero eSep⟩
      inv_mem' := by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                     exact ⟨_, ⟨a⁻¹, H_sc.inv_mem ha, map_inv₀ σ a⟩, map_inv₀ eSep _⟩
      algebraMap_mem' := fun x ↦ by
        refine ⟨ιE x, ⟨σ.symm (ιE x), hE_le_H (hE_map_symm ⟨ιE x, ⟨x, rfl⟩, rfl⟩), by simp⟩, ?_⟩
        rw [separableClosureAlgEquiv_apply]
        exact separableClosureRingEquiv_symm_apply_eq_algebraMap k₀ E ιE x }
  let e_E : E ≃+* E := (ιE.equivFieldRange.trans
    ((σ.restrictNormal ιE.fieldRange).trans ιE.equivFieldRange.symm)).toRingEquiv
  let ψ : hilbertClassField E ≃+* M' :=
    { toFun := fun y ↦ ⟨eSep (σ (eSep.symm y.val)),
        ⟨σ (eSep.symm y.val), ⟨eSep.symm y.val, ⟨y.val, y.property, rfl⟩, rfl⟩, rfl⟩⟩
      invFun := fun z ↦ ⟨eSep (σ.symm (eSep.symm z.val)), by
        rcases z with ⟨_, ⟨_, ⟨a, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩⟩
        rw [eSep.symm_apply_apply, σ.symm_apply_apply]
        change (eSep : SeparableClosure k₀ → SeparableClosure E) (eSep.symm y) ∈
          hilbertClassField E
        rwa [eSep.apply_symm_apply]⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hcomm_M : (algebraMap E M').comp (e_E : E →+* E) =
      (ψ : hilbertClassField E →+* M').comp (algebraMap E (hilbertClassField E)) := by
    refine RingHom.ext fun x ↦ Subtype.ext ?_
    change algebraMap E (SeparableClosure E) (e_E x) =
      eSep (σ (eSep.symm (algebraMap E (SeparableClosure E) x)))
    have h1 : ιE (e_E x) = σ (ιE x) := by
      let hsub := (σ.restrictNormal ιE.fieldRange) (ιE.equivFieldRange x)
      have h2 : ιE (e_E x) = algebraMap ιE.fieldRange (SeparableClosure k₀) hsub :=
        congrArg Subtype.val (ιE.equivFieldRange.apply_symm_apply hsub)
      exact h2.trans (AlgEquiv.restrictNormal_commutes σ ιE.fieldRange (ιE.equivFieldRange x))
    rw [← separableClosureRingEquiv_symm_apply_eq_algebraMap k₀ E ιE (e_E x),
      ← separableClosureAlgEquiv_apply, h1, separableClosureAlgEquiv_symm_apply,
      separableClosureRingEquiv_algebraMap]
  have hfin_rat : Module.finrank ℚ M' = Module.finrank ℚ (hilbertClassField E) :=
    ({ __ := ψ, map_smul' := fun q y ↦ Subtype.ext <| by
        change eSep (σ (eSep.symm (q • y.val))) = q • eSep (σ (eSep.symm y.val))
        rw [Rat.smul_def, Rat.smul_def, map_mul, map_mul, map_mul,
          map_ratCast, map_ratCast, map_ratCast] } : hilbertClassField E ≃ₗ[ℚ] M').finrank_eq.symm
  have _ : FiniteDimensional ℚ M' := Module.finite_of_finrank_pos (hfin_rat ▸ Module.finrank_pos)
  have _ : NumberField M' := ⟨⟩
  have _ : FiniteDimensional E M' := Module.Finite.of_restrictScalars_finite ℚ E M'
  have _ : IsAbelianGalois E M' :=
    isAbelianGalois_of_ringEquiv e_E ψ hcomm_M (finrank_eq_of_ringEquiv e_E ψ)
  have hle_M : M'.val.fieldRange ≤ hilbertClassField E :=
    (fieldRange_le_hilbertClassField_iff M'.val).mpr
      ⟨isUnramifiedAt_of_square_ringEquiv e_E ψ hcomm_M (isUnramifiedAt_hilbertClassField E),
        isUnramifiedAtInfinitePlaces_of_ringEquiv e_E ψ hcomm_M
          (h := isUnramifiedAtInfinitePlaces_hilbertClassField E)⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨eSep (σ a), hle_M ⟨⟨eSep (σ a), ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩⟩, rfl⟩,
    eSep.symm_apply_apply (σ a)⟩

private def hilbertLift (k₀ E : Type) [Field k₀] [Field E] [NumberField E]
    [Algebra k₀ E] (ιE : E →ₐ[k₀] SeparableClosure k₀) :
    IntermediateField k₀ (SeparableClosure k₀) :=
  ((hilbertClassField E).restrictScalars k₀).map (separableClosureAlgEquiv k₀ E ιE).symm.toAlgHom

private def hilbertLiftEquiv (k₀ E : Type) [Field k₀] [Field E] [NumberField k₀] [NumberField E]
    [Algebra k₀ E] (ιE : E →ₐ[k₀] SeparableClosure k₀) :
    (hilbertLift k₀ E ιE : Type) ≃ₐ[k₀] hilbertClassField E :=
  AlgEquiv.ofCommutes
    { toFun := fun x ↦ ⟨separableClosureAlgEquiv k₀ E ιE x.val, by
        rcases x with ⟨_, y, hy, rfl⟩
        change (separableClosureAlgEquiv k₀ E ιE : SeparableClosure k₀ → SeparableClosure E)
          ((separableClosureAlgEquiv k₀ E ιE).symm y) ∈ hilbertClassField E
        rwa [AlgEquiv.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨(separableClosureAlgEquiv k₀ E ιE).symm y.val, y.val, y.property, rfl⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (AlgEquiv.apply_symm_apply _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    fun r ↦ Subtype.ext (AlgEquiv.commutes _ r)

private def oddSubgroupOfNormal {G H : Type*} [Group G] [Group H] (N : Subgroup G)
    (e : N ≃* H) (hcomm : ∀ a b : H, a * b = b * a) : Subgroup G where
  carrier := { σ : G | σ ∈ N ∧ Odd (orderOf σ) }
  one_mem' := ⟨N.one_mem, by simp⟩
  mul_mem' {a b} ha hb := by
    have hcab : Commute a b := congrArg Subtype.val
      (e.injective (by rw [map_mul, map_mul, hcomm]) :
        (⟨a, ha.1⟩ * ⟨b, hb.1⟩ : N) = ⟨b, hb.1⟩ * ⟨a, ha.1⟩)
    exact ⟨N.mul_mem ha.1 hb.1, (ha.2.mul hb.2).of_dvd_nat
      ((Commute.orderOf_mul_dvd_lcm hcab).trans
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))⟩
  inv_mem' {a} ha := ⟨N.inv_mem ha.1, by simpa using ha.2⟩

private theorem oddSubgroupOfNormal_normal {G H : Type*} [Group G] [Group H] (N : Subgroup G)
    [hN : N.Normal] (e : N ≃* H) (hcomm : ∀ a b : H, a * b = b * a) :
    (oddSubgroupOfNormal N e hcomm).Normal :=
  ⟨fun σ hσ g ↦ ⟨hN.conj_mem σ hσ.1 g, by
    simpa [MulAut.conj_apply] using (MulEquiv.orderOf_eq (MulAut.conj g) σ).symm ▸ hσ.2⟩⟩

private theorem twoHilbert_univ_step {k₀ E : Type} [Field k₀] [Field E] [NumberField k₀]
    [NumberField E] [Algebra k₀ E]
    (ιE : E →ₐ[k₀] SeparableClosure k₀) (hE_le : ιE.fieldRange ≤ hilbertLift k₀ E ιE)
    (O : Subgroup Gal(hilbertLift k₀ E ιE/k₀))
    (H₂ : IntermediateField k₀ (hilbertLift k₀ E ιE))
    (hH₂_eq : H₂ = IntermediateField.fixedField O)
    [Algebra E H₂]
    (hι_H₂ : ∀ x : E, (algebraMap E H₂ x : hilbertLift k₀ E ιE).val = ιE x)
    (hO_iff : ∀ σ, σ ∈ O ↔
      σ ∈ (ιE.codRestrict (hilbertLift k₀ E ιE).toSubalgebra fun x ↦
        hE_le ⟨x, rfl⟩).fieldRange.fixingSubgroup ∧ Odd (orderOf σ))
    (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M]
    (hM_unr : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (hM_inf : IsUnramifiedAtInfinitePlaces E M) (hM_p : IsPGroup 2 Gal(M/E)) :
    Nonempty (M →ₐ[E] H₂) := by
  let H_sc := hilbertLift k₀ E ιE
  let eSep := separableClosureAlgEquiv k₀ E ιE
  let eH := hilbertLiftEquiv k₀ E ιE
  let ιM : M →ₐ[E] SeparableClosure E := IsSepClosed.lift
  have hM_le : ιM.fieldRange ≤ hilbertClassField E :=
    (fieldRange_le_hilbertClassField_iff ιM).mpr ⟨hM_unr, hM_inf⟩
  let φM : M →ₐ[E] hilbertClassField E :=
    ιM.codRestrict (hilbertClassField E).toSubalgebra fun x ↦ hM_le ⟨x, rfl⟩
  let M_in_H : IntermediateField E (hilbertClassField E) := φM.fieldRange
  have _ : Normal E M_in_H := Normal.of_algEquiv φM.equivFieldRange
  have _ : IsGalois E M_in_H := IsGalois.of_algEquiv φM.equivFieldRange
  obtain ⟨n_p, hn_p⟩ := isPGroup_iff_card_dvd_pow.mp hM_p
  have hcard_M : Nat.card Gal(M_in_H/E) ∣ 2 ^ n_p := by
    rwa [Nat.card_congr φM.equivFieldRange.symm.autCongr.toEquiv]
  have heH_x : ∀ x : E, eH.symm (algebraMap E (hilbertClassField E) x) =
      ⟨ιE x, hE_le ⟨x, rfl⟩⟩ := fun x ↦ Subtype.ext <| by
    change (eSep.symm (algebraMap E (SeparableClosure E) x) : SeparableClosure k₀) = ιE x
    rw [separableClosureAlgEquiv_symm_apply, separableClosureRingEquiv_algebraMap]
  have hM_le_H₂ : ∀ m : M, (eH.symm (φM m) : H_sc) ∈ H₂ := fun m ↦ by
    rw [hH₂_eq, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨hσN, hσOdd⟩ := (hO_iff σ).mp hσ
    let τ : Gal(hilbertClassField E/E) :=
      AlgEquiv.ofCommutes (eH.toRingEquiv.symm.trans (σ.toRingEquiv.trans eH.toRingEquiv)) fun x ↦
        by
          have hfix : σ ⟨ιE x, hE_le ⟨x, rfl⟩⟩ = ⟨ιE x, hE_le ⟨x, rfl⟩⟩ :=
            hσN ⟨⟨ιE x, hE_le ⟨x, rfl⟩⟩, x, rfl⟩
          change eH (σ (eH.symm (algebraMap E (hilbertClassField E) x))) =
            algebraMap E (hilbertClassField E) x
          rw [heH_x x, hfix, ← heH_x x, eH.apply_symm_apply]
    have hτ_iter : ∀ (t : ℕ) (z : H_sc), (τ ^ t) (eH z) = eH ((σ ^ t) z) := fun t z ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, iht]
        change eH (σ (eH.symm (eH ((σ ^ t) z)))) = _
        rw [eH.symm_apply_apply]
    have hτ_pow : τ ^ orderOf σ = 1 := AlgEquiv.ext fun y ↦ by
      have h := hτ_iter (orderOf σ) (eH.symm y)
      rw [eH.apply_symm_apply, pow_orderOf_eq_one, AlgEquiv.one_apply, eH.apply_symm_apply] at h
      exact h
    let ρ : Gal(M_in_H/E) := AlgEquiv.restrictNormalHom M_in_H τ
    have hρ_dvd : orderOf ρ ∣ orderOf σ :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hτ_pow, map_one])
    have hcop : Nat.Coprime (orderOf ρ) (2 ^ n_p) :=
      (hσOdd.of_dvd_nat hρ_dvd).coprime_two_right.pow_right n_p
    have hρ_one : orderOf ρ = 1 := Nat.dvd_one.mp
      (hcop.dvd_of_dvd_mul_left (by simpa using (orderOf_dvd_natCard ρ).trans hcard_M))
    have hfix := congrArg (fun f : Gal(M_in_H/E) ↦ (f ⟨φM m, m, rfl⟩ : hilbertClassField E))
      (orderOf_eq_one_iff.mp hρ_one)
    have hcomm_ρ := AlgEquiv.restrictNormal_commutes τ M_in_H ⟨φM m, m, rfl⟩
    have hfix' : eH (σ (eH.symm (φM m))) = φM m := hcomm_ρ.symm.trans hfix
    exact eH.injective (hfix'.trans (eH.apply_symm_apply (φM m)).symm)
  exact ⟨{ toFun := fun m ↦ ⟨eH.symm (φM m), hM_le_H₂ m⟩
           map_one' := Subtype.ext (by simp)
           map_mul' := fun _ _ ↦ Subtype.ext (by simp)
           map_zero' := Subtype.ext (by simp)
           map_add' := fun _ _ ↦ Subtype.ext (by simp)
           commutes' := fun x ↦ Subtype.ext <| Subtype.ext <| by
             have h1 : eH.symm (φM (algebraMap E M x)) = ⟨ιE x, hE_le ⟨x, rfl⟩⟩ := by
               rw [φM.commutes, heH_x x]
             exact (congrArg (fun z : H_sc ↦ (z : SeparableClosure k₀)) h1).trans
               (hι_H₂ x).symm }⟩

private noncomputable def fixingSubgroupQuotientEquiv {k₀ H_sc : Type} [Field k₀] [Field H_sc]
    [Algebra k₀ H_sc] [FiniteDimensional k₀ H_sc] [IsGalois k₀ H_sc]
    (E_in_H : IntermediateField k₀ H_sc) (O : Subgroup Gal(H_sc/k₀)) [hO_norm : O.Normal]
    (hE_le : E_in_H ≤ IntermediateField.fixedField O) :
    let H₂ : IntermediateField k₀ H_sc := IntermediateField.fixedField O
    let E_in_H₂ : IntermediateField k₀ H₂ := (IntermediateField.inclusion hE_le).fieldRange
    let _ : (O.subgroupOf E_in_H.fixingSubgroup).Normal :=
      ⟨fun ⟨a, _⟩ ha ⟨b, _⟩ ↦ hO_norm.conj_mem a ha b⟩
    E_in_H₂.fixingSubgroup ≃* (E_in_H.fixingSubgroup ⧸ O.subgroupOf E_in_H.fixingSubgroup) := by
  intro H₂ E_in_H₂ _
  have _ : IsGalois k₀ H₂ := IsGalois.of_fixedField_normal_subgroup O
  let resH₂ : Gal(H_sc/k₀) →* Gal(H₂/k₀) := AlgEquiv.restrictNormalHom H₂
  let N := E_in_H.fixingSubgroup
  let φ_N : N →* E_in_H₂.fixingSubgroup :=
    { toFun := fun σ ↦ ⟨resH₂ σ.val, by
        rintro ⟨x, ⟨y, hy⟩, rfl⟩
        apply Subtype.ext
        have hcomm := AlgEquiv.restrictNormal_commutes σ.val H₂
          (IntermediateField.inclusion hE_le ⟨y, hy⟩)
        exact hcomm.trans (σ.property ⟨y, hy⟩)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hφN_surj : Function.Surjective φ_N := by
    rintro ⟨τ, hτ⟩
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective H_sc τ
    have hσN : σ ∈ N := by
      rintro ⟨y, hy⟩
      have h1 := congrArg
        (fun f : Gal(H₂/k₀) ↦ (f (IntermediateField.inclusion hE_le ⟨y, hy⟩) : H_sc)) hσ
      have h2 : (τ (IntermediateField.inclusion hE_le ⟨y, hy⟩) : H_sc) = y :=
        congrArg Subtype.val (hτ ⟨IntermediateField.inclusion hE_le ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩)
      have hcomm := AlgEquiv.restrictNormal_commutes σ H₂
        (IntermediateField.inclusion hE_le ⟨y, hy⟩)
      exact hcomm.symm.trans (h1.trans h2)
    exact ⟨⟨σ, hσN⟩, Subtype.ext hσ⟩
  have hker_φN : φ_N.ker = O.subgroupOf N := by
    ext ⟨σ, _⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]
    change σ ∈ resH₂.ker ↔ σ ∈ O
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  exact ((QuotientGroup.quotientMulEquivOfEq hker_φN).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective φ_N hφN_surj)).symm

private theorem twoHilbert_quotient_step (k₀ E H_sc H_hilb : Type) [Field k₀] [Field E]
    [Field H_sc] [Field H_hilb] [NumberField k₀] [NumberField E] [NumberField H_sc]
    [NumberField H_hilb] [Algebra k₀ E] [Algebra k₀ H_sc] [Algebra k₀ H_hilb] [Algebra E H_hilb]
    [IsGalois k₀ E] [IsGalois k₀ H_sc] [IsAbelianGalois E H_hilb]
    (h_unr_hilb : ∀ w : HeightOneSpectrum (𝓞 H_hilb), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (h_inf_hilb : IsUnramifiedAtInfinitePlaces E H_hilb)
    (e_cl_hilb : ClassGroup (𝓞 E) ≃* Gal(H_hilb/E))
    (ιE_H : E →ₐ[k₀] H_sc) (eH : H_sc ≃ₐ[k₀] H_hilb)
    (heH_compat : ∀ x : E, eH (ιE_H x) = algebraMap E H_hilb x) :
    ∃ (O : Subgroup Gal(H_sc/k₀)) (_ : O.Normal)
      (H₂ : IntermediateField k₀ H_sc) (_ : H₂ = IntermediateField.fixedField O)
      (_ : ∀ σ, σ ∈ O ↔ σ ∈ ιE_H.fieldRange.fixingSubgroup ∧ Odd (orderOf σ))
      (_ : Algebra E H₂) (_ : IsScalarTower k₀ E H₂)
      (_ : ∀ x : E, (algebraMap E H₂ x : H_sc) = ιE_H x)
      (_ : IsGalois k₀ H₂) (_ : IsAbelianGalois E H₂),
      (∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces E H₂ ∧ IsPGroup 2 Gal(H₂/E) ∧
      Nonempty (Gal(H₂/E) ≃*
        (ClassGroup (𝓞 E) ⧸ oddOrderSubgroup (ClassGroup (𝓞 E)) mul_comm)) := by
  have _ : FiniteDimensional k₀ H_sc := Module.Finite.of_restrictScalars_finite ℚ k₀ H_sc
  have _ : FiniteDimensional k₀ E := Module.Finite.of_restrictScalars_finite ℚ k₀ E
  let E_in_H : IntermediateField k₀ H_sc := ιE_H.fieldRange
  have _ : IsGalois k₀ E_in_H := IsGalois.of_algEquiv ιE_H.equivFieldRange
  let N : Subgroup Gal(H_sc/k₀) := E_in_H.fixingSubgroup
  have _ : N.Normal := by
    change E_in_H.fixingSubgroup.Normal
    rw [← IntermediateField.restrictNormalHom_ker E_in_H]; exact MonoidHom.normal_ker _
  let e_E_in_H : (E_in_H : Type) ≃+* E := ιE_H.equivFieldRange.symm.toRingEquiv
  have hcomm_H : (algebraMap E H_hilb).comp (e_E_in_H : E_in_H →+* E) =
      (eH : H_sc →+* H_hilb).comp (algebraMap E_in_H H_sc) := by
    refine RingHom.ext fun x ↦ ?_
    rcases x with ⟨_, y, rfl⟩
    have hxy : e_E_in_H ⟨ιE_H y, y, rfl⟩ = y := ιE_H.equivFieldRange.symm_apply_apply y
    change algebraMap E H_hilb (e_E_in_H ⟨ιE_H y, y, rfl⟩) = eH (ιE_H y)
    rw [hxy, heH_compat y]
  let e_N_full : N ≃* Gal(H_hilb/E) :=
    (IntermediateField.fixingSubgroupEquiv E_in_H).trans
      (galEquivOfRingEquiv e_E_in_H eH.toRingEquiv hcomm_H)
  let O := oddSubgroupOfNormal N e_N_full (fun a b ↦ IsMulCommutative.is_comm.comm a b)
  have hO_norm : O.Normal := oddSubgroupOfNormal_normal N e_N_full _
  let H₂ : IntermediateField k₀ H_sc := IntermediateField.fixedField O
  have hE_le_H₂ : E_in_H ≤ H₂ := fun x hx ↦ by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [← IntermediateField.fixedField_fixingSubgroup E_in_H,
      IntermediateField.mem_fixedField_iff] at hx
    exact hx σ hσ.1
  have _ : IsGalois k₀ H₂ := IsGalois.of_fixedField_normal_subgroup O
  let E_in_H₂ : IntermediateField k₀ H₂ := (IntermediateField.inclusion hE_le_H₂).fieldRange
  let O_N : Subgroup N := O.subgroupOf N
  have _ : O_N.Normal := ⟨fun ⟨a, _⟩ ha ⟨b, _⟩ ↦ hO_norm.conj_mem a ha b⟩
  let e_fix : E_in_H₂.fixingSubgroup ≃* (N ⧸ O_N) :=
    fixingSubgroupQuotientEquiv E_in_H O hE_le_H₂
  let ιE_H₂ : E →ₐ[k₀] H₂ := ιE_H.codRestrict H₂.toSubalgebra fun x ↦ hE_le_H₂ ⟨x, rfl⟩
  let ιE_in_H₂ : E ≃ₐ[k₀] E_in_H₂ :=
    ιE_H.equivFieldRange.trans (IntermediateField.inclusion hE_le_H₂).equivFieldRange
  let e_E_in_H₂ : (E_in_H₂ : Type) ≃+* E := ιE_in_H₂.symm.toRingEquiv
  have h_incl_apply : ∀ z : E_in_H₂, ιE_H₂ (e_E_in_H₂ z) = (z : H₂) := fun z ↦ by
    apply Subtype.ext
    let u := (IntermediateField.inclusion hE_le_H₂).equivFieldRange.symm z
    have h1 : ιE_H (ιE_H.equivFieldRange.symm u) = (u : H_sc) :=
      congrArg Subtype.val (ιE_H.equivFieldRange.apply_symm_apply u)
    have h3 : ((IntermediateField.inclusion hE_le_H₂ u : H₂) : H_sc) = ((z : H₂) : H_sc) :=
      congrArg (fun w : E_in_H₂ ↦ ((w : H₂) : H_sc))
        ((IntermediateField.inclusion hE_le_H₂).equivFieldRange.apply_symm_apply z)
    exact h1.trans h3
  let _ : Algebra E H₂ := ιE_H₂.toRingHom.toAlgebra
  have _ : IsScalarTower k₀ E H₂ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext (ιE_H.commutes r).symm
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.left k₀ H₂ H_sc
  have _ : FiniteDimensional ℚ H₂ := Module.Finite.trans k₀ H₂
  have _ : NumberField H₂ := ⟨⟩
  have _ : FiniteDimensional E H₂ := Module.Finite.of_restrictScalars_finite k₀ E H₂
  have _ : IsGalois E H₂ := IsGalois.tower_top_of_isGalois k₀ E H₂
  have hcomm_H₂_E : (algebraMap E H₂).comp (e_E_in_H₂ : E_in_H₂ →+* E) =
      (RingEquiv.refl H₂ : H₂ →+* H₂).comp (algebraMap E_in_H₂ H₂) :=
    RingHom.ext h_incl_apply
  let O_galH := oddOrderSubgroup Gal(H_hilb/E) IsMulCommutative.is_comm.comm
  have _ : O_galH.Normal := Subgroup.normal_of_isMulCommutative (H := O_galH)
  have hON_eq : O_N.map e_N_full.toMonoidHom = O_galH := by
    ext τ
    rw [Subgroup.mem_map]
    simp only [MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨⟨σ, hσN⟩, hσO, rfl⟩
      have hσOdd : Odd (orderOf σ) := hσO.2
      rw [mem_oddOrderSubgroup_iff, MulEquiv.orderOf_eq]
      rwa [← Subgroup.orderOf_coe (H := N) ⟨σ, hσN⟩]
    · intro hτ
      rw [mem_oddOrderSubgroup_iff] at hτ
      refine ⟨e_N_full.symm τ, ⟨(e_N_full.symm τ).property, ?_⟩, e_N_full.apply_symm_apply τ⟩
      change Odd (orderOf ((e_N_full.symm τ : N) : Gal(H_sc/k₀)))
      rwa [Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
  let O_cl := oddOrderSubgroup (ClassGroup (𝓞 E)) mul_comm
  have _ : O_cl.Normal := Subgroup.normal_of_isMulCommutative (H := O_cl)
  have hOcl_eq : O_galH.map e_cl_hilb.symm.toMonoidHom = O_cl := by
    ext c
    rw [Subgroup.mem_map]
    simp only [MulEquiv.coe_toMonoidHom, O_galH, O_cl, mem_oddOrderSubgroup_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩; rwa [MulEquiv.orderOf_eq]
    · intro hc; exact ⟨e_cl_hilb c, by rwa [MulEquiv.orderOf_eq], e_cl_hilb.symm_apply_apply c⟩
  let e_Gal_H₂ : Gal(H₂/E) ≃* (ClassGroup (𝓞 E) ⧸ O_cl) :=
    (galEquivOfRingEquiv e_E_in_H₂ (RingEquiv.refl H₂) hcomm_H₂_E).symm.trans
      ((IntermediateField.fixingSubgroupEquiv E_in_H₂).symm.trans
        (e_fix.trans ((QuotientGroup.congr O_N O_galH e_N_full hON_eq).trans
          (QuotientGroup.congr O_galH O_cl e_cl_hilb.symm hOcl_eq))))
  have _ : IsMulCommutative Gal(H₂/E) := ⟨⟨fun a b ↦
    e_Gal_H₂.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have _ : IsAbelianGalois E H₂ := ⟨⟩
  have hp2 : IsPGroup 2 Gal(H₂/E) := by
    obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp
      (isPGroup_quotient_oddOrderSubgroup (ClassGroup (𝓞 E)) mul_comm)
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n, by rwa [Nat.card_congr e_Gal_H₂.toEquiv]⟩
  let φ_H₂_hilb : H₂ →ₐ[E] H_hilb :=
    { toRingHom := eH.toRingHom.comp H₂.val.toRingHom
      commutes' := fun x ↦ by
        change eH (ιE_H x) = algebraMap E H_hilb x
        exact heH_compat x }
  have h_inf : IsUnramifiedAtInfinitePlaces E H₂ := by
    have _ : IsUnramifiedAtInfinitePlaces E H_hilb := h_inf_hilb
    let _ : Algebra H₂ H_hilb := φ_H₂_hilb.toRingHom.toAlgebra
    have _ : IsScalarTower E H₂ H_hilb :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (φ_H₂_hilb.commutes x).symm
    exact IsUnramifiedAtInfinitePlaces.bot E H₂ H_hilb
  exact ⟨O, hO_norm, H₂, rfl, fun _ ↦ Iff.rfl, inferInstance, inferInstance, fun _ ↦ rfl,
    inferInstance, inferInstance, isUnramifiedAt_of_algHom φ_H₂_hilb h_unr_hilb, h_inf, hp2,
    ⟨e_Gal_H₂⟩⟩

private theorem twoHilbertClassField_exists_type (k₀ E : Type) [Field k₀] [Field E]
    [NumberField k₀] [NumberField E] [Algebra k₀ E] [IsGalois k₀ E] :
    ∃ (H₂ : Type) (_ : Field H₂) (_ : NumberField H₂) (_ : Algebra k₀ H₂) (_ : Algebra E H₂)
      (_ : IsScalarTower k₀ E H₂) (_ : IsGalois k₀ H₂) (_ : IsAbelianGalois E H₂),
      (∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces E H₂ ∧ IsPGroup 2 Gal(H₂/E) ∧
      Nonempty (Gal(H₂/E) ≃*
        (ClassGroup (𝓞 E) ⧸ oddOrderSubgroup (ClassGroup (𝓞 E)) mul_comm)) ∧
      (∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
        (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
        IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂)) := by
  let ιE : E →ₐ[k₀] SeparableClosure k₀ := IsSepClosed.lift
  let H_sc := hilbertLift k₀ E ιE
  let eH := hilbertLiftEquiv k₀ E ιE
  have _ : FiniteDimensional k₀ (hilbertClassField E) := Module.Finite.trans E (hilbertClassField E)
  have _ : FiniteDimensional k₀ H_sc := Module.Finite.equiv eH.symm.toLinearEquiv
  have _ : FiniteDimensional ℚ H_sc := Module.Finite.trans k₀ H_sc
  have _ : NumberField H_sc := ⟨⟩
  have hE_le_H : ιE.fieldRange ≤ H_sc := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap E (SeparableClosure E) x, (hilbertClassField E).algebraMap_mem x,
      (separableClosureAlgEquiv_symm_apply ιE _).trans
        (separableClosureRingEquiv_algebraMap k₀ E ιE x)⟩
  have _ : Normal k₀ H_sc := hilbertClassField_lift_normal k₀ E ιE
  have _ : IsGalois k₀ H_sc := ⟨⟩
  let ιE_H : E →ₐ[k₀] H_sc := ιE.codRestrict H_sc.toSubalgebra fun x ↦ hE_le_H ⟨x, rfl⟩
  have heH_compat : ∀ x : E, eH (ιE_H x) = algebraMap E (hilbertClassField E) x := fun x ↦
    Subtype.ext <| by
      change (separableClosureAlgEquiv k₀ E ιE) (ιE x) = algebraMap E (SeparableClosure E) x
      rw [separableClosureAlgEquiv_apply]
      exact separableClosureRingEquiv_symm_apply_eq_algebraMap k₀ E ιE x
  obtain ⟨O, _, H₂, hH₂, hO, _, _, hι, _, _, h_unr, h_inf, hp2, e_gal⟩ :=
    twoHilbert_quotient_step k₀ E H_sc (hilbertClassField E)
      (isUnramifiedAt_hilbertClassField E) (isUnramifiedAtInfinitePlaces_hilbertClassField E)
      (hilbertClassArtinEquiv E) ιE_H eH heH_compat
  exact ⟨H₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h_unr, h_inf, hp2, e_gal, fun M _ _ _ _ h1 h2 h3 ↦
      twoHilbert_univ_step ιE hE_le_H O H₂ hH₂ (fun x ↦ congrArg Subtype.val (hι x))
        hO M h1 h2 h3⟩

/-- For any Galois extension $E / k_0$ of number fields, there exists a finite extension $H_2 / E$
that is Galois over $k_0$, abelian over $E$, unramified at all finite primes and infinite places
of $E$, has $2$-group Galois group
$\mathrm{Gal}(H_2 / E) \simeq \mathrm{Cl}(\mathcal{O}_E) /
\mathrm{Cl}(\mathcal{O}_E)_{\mathrm{odd}}$,
and is universal among finite unramified abelian $2$-extensions of $E$. -/
theorem twoHilbertClassField_exists (k₀ E : Type*) [Field k₀] [Field E]
    [NumberField k₀] [NumberField E] [Algebra k₀ E] [IsGalois k₀ E] :
    ∃ (H₂ : Type) (_ : Field H₂) (_ : NumberField H₂) (_ : Algebra k₀ H₂) (_ : Algebra E H₂)
      (_ : IsScalarTower k₀ E H₂) (_ : IsGalois k₀ H₂) (_ : IsAbelianGalois E H₂),
      (∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces E H₂ ∧ IsPGroup 2 Gal(H₂/E) ∧
      Nonempty (Gal(H₂/E) ≃*
        (ClassGroup (𝓞 E) ⧸ oddOrderSubgroup (ClassGroup (𝓞 E)) mul_comm)) ∧
      (∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
        (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
        IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂)) := by
  obtain ⟨k₀', E', _, _, _, _, _, eK, eE, hcomm, hfin⟩ := exists_typeZero_extension k₀ E
  have _ : FiniteDimensional k₀' E' :=
    Module.finite_of_finrank_pos (hfin ▸ Module.finrank_pos)
  have _ : IsGalois k₀' E' := isGalois_of_ringEquiv eK eE hcomm hfin
  obtain ⟨H₂, _, _, _, _, _, _, _, h_unr', h_inf', hp2', ⟨e_gal'⟩, h_univ'⟩ :=
    twoHilbertClassField_exists_type k₀' E'
  let _ : Algebra k₀ H₂ := ((algebraMap k₀' H₂).comp (eK : k₀ →+* k₀')).toAlgebra
  let _ : Algebra E H₂ := ((algebraMap E' H₂).comp (eE : E →+* E')).toAlgebra
  have hcomm_E : (algebraMap E' H₂).comp (eE : E →+* E') =
      (RingEquiv.refl H₂ : H₂ →+* H₂).comp (algebraMap E H₂) := rfl
  have hcomm_k_symm : (algebraMap k₀ H₂).comp (eK.symm : k₀' →+* k₀) =
      (RingEquiv.refl H₂ : H₂ →+* H₂).comp (algebraMap k₀' H₂) := by
    refine RingHom.ext fun x ↦ ?_
    change algebraMap k₀' H₂ (eK (eK.symm x)) = algebraMap k₀' H₂ x
    rw [eK.apply_symm_apply]
  have hcomm_E_symm : (algebraMap E H₂).comp (eE.symm : E' →+* E) =
      (RingEquiv.refl H₂ : H₂ →+* H₂).comp (algebraMap E' H₂) := by
    refine RingHom.ext fun x ↦ ?_
    change algebraMap E' H₂ (eE (eE.symm x)) = algebraMap E' H₂ x
    rw [eE.apply_symm_apply]
  have _ : IsScalarTower k₀ E H₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ by
    change algebraMap k₀' H₂ (eK r) = algebraMap E' H₂ (eE (algebraMap k₀ E r))
    have h1 : eE (algebraMap k₀ E r) = algebraMap k₀' E' (eK r) := (RingHom.congr_fun hcomm r).symm
    rw [h1, ← IsScalarTower.algebraMap_apply k₀' E' H₂])
  have _ : FiniteDimensional k₀ H₂ :=
    Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv eK.symm (RingEquiv.refl H₂)) ▸
      Module.finrank_pos)
  have _ : FiniteDimensional E H₂ :=
    Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv eE.symm (RingEquiv.refl H₂)) ▸
      Module.finrank_pos)
  have _ : IsGalois k₀ H₂ :=
    isGalois_of_ringEquiv eK.symm (RingEquiv.refl H₂)
      hcomm_k_symm (finrank_eq_of_ringEquiv eK.symm (RingEquiv.refl H₂))
  have _ : IsAbelianGalois E H₂ :=
    isAbelianGalois_of_ringEquiv eE.symm (RingEquiv.refl H₂)
      hcomm_E_symm (finrank_eq_of_ringEquiv eE.symm (RingEquiv.refl H₂))
  let e_Gal : Gal(H₂/E) ≃* Gal(H₂/E') :=
    galEquivOfRingEquiv eE (RingEquiv.refl H₂) hcomm_E
  have hp2 : IsPGroup 2 Gal(H₂/E) := by
    obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hp2'
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n, by rwa [Nat.card_congr e_Gal.toEquiv]⟩
  let e_Cl : ClassGroup (𝓞 E) ≃* ClassGroup (𝓞 E') := eE.classGroupEquiv
  let O := oddOrderSubgroup (ClassGroup (𝓞 E)) mul_comm
  let O' := oddOrderSubgroup (ClassGroup (𝓞 E')) mul_comm
  have _ : O.Normal := Subgroup.normal_of_isMulCommutative (H := O)
  have _ : O'.Normal := Subgroup.normal_of_isMulCommutative (H := O')
  have hO_eq : O.map e_Cl.toMonoidHom = O' := by
    ext c
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, O, O', mem_oddOrderSubgroup_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩; rwa [MulEquiv.orderOf_eq]
    · intro hc; exact ⟨e_Cl.symm c, by rwa [MulEquiv.orderOf_eq], e_Cl.apply_symm_apply c⟩
  have h_unr : ∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal :=
    isUnramifiedAt_of_square_ringEquiv eE.symm (RingEquiv.refl H₂) hcomm_E_symm h_unr'
  have h_inf : IsUnramifiedAtInfinitePlaces E H₂ :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv eE.symm (RingEquiv.refl H₂) hcomm_E_symm
      (h := h_inf')
  refine ⟨H₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h_unr, h_inf, hp2,
    ⟨e_Gal.trans (e_gal'.trans (QuotientGroup.congr O O' e_Cl hO_eq).symm)⟩, ?_⟩
  intro M _ _ _ _ hM_unr hM_inf hM_p
  let _ : Algebra E' M := ((algebraMap E M).comp (eE.symm : E' →+* E)).toAlgebra
  have hcomm_EM : (algebraMap E' M).comp (eE : E →+* E') =
      (RingEquiv.refl M : M →+* M).comp (algebraMap E M) := by
    refine RingHom.ext fun x ↦ ?_
    change algebraMap E M (eE.symm (eE x)) = algebraMap E M x
    rw [eE.symm_apply_apply]
  have _ : FiniteDimensional E' M :=
    Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv eE (RingEquiv.refl M)) ▸
      Module.finrank_pos)
  have _ : IsAbelianGalois E' M :=
    isAbelianGalois_of_ringEquiv eE (RingEquiv.refl M)
      hcomm_EM (finrank_eq_of_ringEquiv eE (RingEquiv.refl M))
  have hM_unr' : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E') w.asIdeal :=
    isUnramifiedAt_of_square_ringEquiv eE (RingEquiv.refl M) hcomm_EM hM_unr
  have hM_inf' : IsUnramifiedAtInfinitePlaces E' M :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv eE (RingEquiv.refl M) hcomm_EM (h := hM_inf)
  let e_GalM : Gal(M/E) ≃* Gal(M/E') :=
    galEquivOfRingEquiv eE (RingEquiv.refl M) hcomm_EM
  have hM_p' : IsPGroup 2 Gal(M/E') := by
    obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hM_p
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n, by rwa [← Nat.card_congr e_GalM.toEquiv]⟩
  obtain ⟨φ⟩ := h_univ' M hM_unr' hM_inf' hM_p'
  exact ⟨{ toRingHom := φ.toRingHom
           commutes' := fun r ↦ by
             have h1 : algebraMap E M r = algebraMap E' M (eE r) := by
               change algebraMap E M r = algebraMap E M (eE.symm (eE r))
               rw [eE.symm_apply_apply]
             rw [h1]
             exact φ.commutes (eE r) }⟩

private theorem compositum_of_intermediateFields {E₀ Ω : Type} [Field E₀] [Field Ω]
    [NumberField E₀] [Algebra E₀ Ω] (F' E' : IntermediateField E₀ Ω)
    [FiniteDimensional E₀ F'] [FiniteDimensional E₀ E'] [Normal E₀ F'] [Normal E₀ E']
    [IsAbelianGalois E₀ F']
    (hF_unr : ∀ w : HeightOneSpectrum (𝓞 F'), Algebra.IsUnramifiedAt (𝓞 E₀) w.asIdeal)
    (hF_inf : IsUnramifiedAtInfinitePlaces E₀ F') (hF_p : IsPGroup 2 Gal(F'/E₀)) :
    let C : IntermediateField E₀ Ω := F' ⊔ E'
    let _ : Algebra E' C := (IntermediateField.inclusion (le_sup_right : E' ≤ C)).toAlgebra
    have _ : FiniteDimensional E₀ C := IntermediateField.finiteDimensional_sup F' E'
    have _ : FiniteDimensional ℚ E' := Module.Finite.trans E₀ E'
    have _ : FiniteDimensional ℚ C := Module.Finite.trans E₀ C
    have _ : NumberField E' := ⟨⟩
    have _ : NumberField C := ⟨⟩
    have _ : Normal E₀ C := IntermediateField.normal_sup E₀ Ω F' E'
    have _ : IsGalois E₀ C := ⟨⟩
    have _ : IsScalarTower E₀ E' C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : FiniteDimensional E' C := Module.Finite.of_restrictScalars_finite E₀ E' C
    have _ : IsGalois E' C := IsGalois.tower_top_of_isGalois E₀ E' C
    IsAbelianGalois E' C ∧
      (∀ w : HeightOneSpectrum (𝓞 C), Algebra.IsUnramifiedAt (𝓞 E') w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces E' C ∧ IsPGroup 2 Gal(C/E') := by
  intro C _ _ _ _ _ _ _ _ _ _ _
  have _ : FiniteDimensional ℚ F' := Module.Finite.trans E₀ F'
  have _ : NumberField F' := ⟨⟩
  have hcommF : ∀ a b : Gal(F'/E₀), a * b = b * a := fun a b ↦ IsMulCommutative.is_comm.comm a b
  let F_in_C : IntermediateField E₀ C :=
    (IntermediateField.inclusion (le_sup_left : F' ≤ C)).fieldRange
  let E_in_C : IntermediateField E₀ C :=
    (IntermediateField.inclusion (le_sup_right : E' ≤ C)).fieldRange
  have hFE_sup : F_in_C ⊔ E_in_C = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let S : IntermediateField E₀ Ω := (F_in_C ⊔ E_in_C).map C.val
    have hle : F' ⊔ E' ≤ S := sup_le
      (fun y hy ↦ ⟨⟨y, (le_sup_left : F' ≤ C) hy⟩,
        (le_sup_left : F_in_C ≤ F_in_C ⊔ E_in_C) ⟨⟨y, hy⟩, rfl⟩, rfl⟩)
      (fun y hy ↦ ⟨⟨y, (le_sup_right : E' ≤ C) hy⟩,
        (le_sup_right : E_in_C ≤ F_in_C ⊔ E_in_C) ⟨⟨y, hy⟩, rfl⟩, rfl⟩)
    obtain ⟨y, hy, hyx⟩ := hle x.property
    exact Subtype.ext hyx ▸ hy
  let φ_F_C : F' ≃ₐ[E₀] F_in_C :=
    (IntermediateField.inclusion (le_sup_left : F' ≤ C)).equivFieldRange
  have _ : IsGalois E₀ F_in_C := IsGalois.of_algEquiv φ_F_C
  let ρ : Gal(C/E') →* Gal(F_in_C/E₀) :=
    (AlgEquiv.restrictNormalHom F_in_C).comp
      { toFun := fun σ ↦ σ.restrictScalars E₀, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hρ_inj : Function.Injective ρ := (injective_iff_map_eq_one ρ).mpr fun σ hσ ↦ by
    let Fix : IntermediateField E₀ C :=
      { carrier := { x : C | σ x = x }
        mul_mem' := fun ha hb ↦ by change σ _ = _; rw [map_mul, ha, hb]
        add_mem' := fun ha hb ↦ by change σ _ = _; rw [map_add, ha, hb]
        zero_mem' := map_zero σ
        inv_mem' := fun {a} ha ↦ by change σ _ = _; rw [map_inv₀, ha]
        algebraMap_mem' := fun r ↦ (σ.restrictScalars E₀).commutes r }
    have htop : Fix = ⊤ := eq_top_iff.mpr (hFE_sup ▸ sup_le
      (fun x (hx : x ∈ F_in_C) ↦ by
        change σ x = x
        have h1 := congrArg (fun f : Gal(F_in_C/E₀) ↦ (f ⟨x, hx⟩ : C)) hσ
        have hcomm := AlgEquiv.restrictNormal_commutes (σ.restrictScalars E₀) F_in_C ⟨x, hx⟩
        exact hcomm.symm.trans h1)
      (by rintro _ ⟨y, rfl⟩; exact σ.commutes y))
    exact AlgEquiv.ext fun x ↦ (htop.ge IntermediateField.mem_top : σ x = x)
  let e_Gal_F : Gal(F_in_C/E₀) ≃* Gal(F'/E₀) := φ_F_C.symm.autCongr
  have _ : FiniteDimensional ℚ F_in_C := Module.Finite.trans E₀ F_in_C
  have _ : NumberField F_in_C := ⟨⟩
  have hcommFC : (algebraMap E₀ F_in_C).comp (RingEquiv.refl E₀ : E₀ →+* E₀) =
      (φ_F_C.toRingEquiv : F' →+* F_in_C).comp (algebraMap E₀ F') :=
    RingHom.ext fun x ↦ (φ_F_C.commutes x).symm
  have hF_in_C_unr :
      ∀ w : HeightOneSpectrum (𝓞 F_in_C), Algebra.IsUnramifiedAt (𝓞 E₀) w.asIdeal :=
    isUnramifiedAt_of_square_ringEquiv (RingEquiv.refl E₀) φ_F_C.toRingEquiv hcommFC hF_unr
  have hF_in_C_inf : IsUnramifiedAtInfinitePlaces E₀ F_in_C :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv (RingEquiv.refl E₀) φ_F_C.toRingEquiv hcommFC
      (h := hF_inf)
  have _ : IsMulCommutative Gal(C/E') := ⟨⟨fun a b ↦ hρ_inj <| e_Gal_F.injective <| by
    rw [map_mul, map_mul, map_mul, map_mul, hcommF]⟩⟩
  have hC_p : IsPGroup 2 Gal(C/E') := by
    obtain ⟨n_p, hn_p⟩ := isPGroup_iff_card_dvd_pow.mp hF_p
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n_p, (Subgroup.card_dvd_of_injective _ hρ_inj).trans
      (by rw [Nat.card_congr e_Gal_F.toEquiv]; exact hn_p)⟩
  have hC_unr : ∀ w : HeightOneSpectrum (𝓞 C), Algebra.IsUnramifiedAt (𝓞 E') w.asIdeal :=
    fun w ↦ by
    have _ : w.asIdeal.IsMaximal := w.isMaximal
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(C/E')), eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    apply hρ_inj
    rw [map_one]
    let u := w.asIdeal.under (𝓞 F_in_C)
    have _ : Algebra.IsIntegral (𝓞 F_in_C) (𝓞 C) :=
      ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
    have hu_ne : u ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (R := 𝓞 F_in_C) w.ne_bot
    have _ : u.IsPrime := w.isPrime.under (𝓞 F_in_C)
    have _ : u.IsMaximal := HeightOneSpectrum.isMaximal ⟨u, inferInstance, hu_ne⟩
    have hI_bot : u.inertia Gal(F_in_C/E₀) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(F_in_C/E₀)) u).mp
        (hF_in_C_unr ⟨u, inferInstance, hu_ne⟩)
    have hmem_I : ρ σ ∈ u.inertia Gal(F_in_C/E₀) := by
      rw [Ideal.mem_inertia]; intro x
      change algebraMap (𝓞 F_in_C) (𝓞 C) ((ρ σ) • x - x) ∈ w.asIdeal
      rw [map_sub, show algebraMap (𝓞 F_in_C) (𝓞 C) ((ρ σ) • x) =
        σ • (algebraMap (𝓞 F_in_C) (𝓞 C) x) from
        Subtype.ext (AlgEquiv.restrictNormal_commutes (σ.restrictScalars E₀) F_in_C x.val)]
      exact (Ideal.mem_inertia.mp hσ) (algebraMap (𝓞 F_in_C) (𝓞 C) x)
    rwa [hI_bot, Subgroup.mem_bot] at hmem_I
  have hC_inf : IsUnramifiedAtInfinitePlaces E' C := ⟨fun w ↦ by
    rw [InfinitePlace.isUnramified_iff]
    by_cases hE_cplx : (w.comap (algebraMap E' C)).IsComplex
    · exact .inr hE_cplx
    · left
      have hE_real := InfinitePlace.not_isComplex_iff_isReal.mp hE_cplx
      let φ : C →+* ℂ := w.embedding
      have hE_real' : ComplexEmbedding.IsReal (φ.comp (algebraMap E' C)) := by
        rw [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        exact hE_real
      have hφ_E : ∀ x : E_in_C, star (φ (x : C)) = φ (x : C) := by
        rintro ⟨_, ⟨y, rfl⟩⟩; exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hE_real') y
      have hφ_E₀ : ComplexEmbedding.IsReal (φ.comp (algebraMap E₀ C)) := by
        rw [ComplexEmbedding.isReal_iff]; ext r
        exact hφ_E ⟨algebraMap E₀ C r, ⟨algebraMap E₀ E' r, rfl⟩⟩
      have hφ_F : ∀ x : F_in_C, star (φ (x : C)) = φ (x : C) := by
        have h1 := hF_in_C_inf.isUnramified (InfinitePlace.mk (φ.comp (algebraMap F_in_C C)))
        rw [InfinitePlace.isUnramified_iff] at h1
        have hwF : (InfinitePlace.mk (φ.comp (algebraMap F_in_C C))).IsReal :=
          h1.resolve_right (InfinitePlace.not_isComplex_iff_isReal.mpr (by
            rw [InfinitePlace.comap_mk, RingHom.comp_assoc,
              ← IsScalarTower.algebraMap_eq E₀ F_in_C C, InfinitePlace.isReal_mk_iff]
            exact hφ_E₀))
        exact RingHom.congr_fun
          (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp hwF))
      let RealSub : IntermediateField E₀ C :=
        { carrier := { x : C | star (φ x) = φ x }
          mul_mem' := fun {a b} ha hb ↦ by change star (φ _) = φ _; rw [map_mul, star_mul', ha, hb]
          add_mem' := fun {a b} ha hb ↦ by change star (φ _) = φ _; rw [map_add, star_add, ha, hb]
          zero_mem' := by change star (φ 0) = φ 0; simp
          inv_mem' := fun {a} ha ↦ by change star (φ _) = φ _; rw [map_inv₀, star_inv₀, ha]
          algebraMap_mem' := fun r ↦ hφ_E ⟨algebraMap E₀ C r, ⟨algebraMap E₀ E' r, rfl⟩⟩ }
      have htop : RealSub = ⊤ := eq_top_iff.mpr (hFE_sup ▸ sup_le
        (fun x hx ↦ hφ_F ⟨x, hx⟩) (fun x hx ↦ hφ_E ⟨x, hx⟩))
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      ext x; exact (htop.ge IntermediateField.mem_top : star (φ x) = φ x)⟩
  exact ⟨⟨⟩, hC_unr, hC_inf, hC_p⟩

private theorem compositum_of_algHoms {E₀ E H₂ F : Type} [Field E₀] [Field E] [Field H₂]
    [Field F] [NumberField E₀] [NumberField E] [NumberField F]
    [Algebra E₀ E] [Algebra E₀ H₂] [Algebra E H₂] [IsScalarTower E₀ E H₂]
    [Algebra E₀ F] [IsGalois E₀ E] [IsAbelianGalois E₀ F]
    (h_univ : ∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂))
    (hF_unr : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 E₀) w.asIdeal)
    (hF_inf : IsUnramifiedAtInfinitePlaces E₀ F) (hF_p : IsPGroup 2 Gal(F/E₀))
    (ιF : F →ₐ[E₀] SeparableClosure E₀) (ιE : E →ₐ[E₀] SeparableClosure E₀) :
    Nonempty (F →ₐ[E₀] H₂) := by
  let F' : IntermediateField E₀ (SeparableClosure E₀) := ιF.fieldRange
  let E' : IntermediateField E₀ (SeparableClosure E₀) := ιE.fieldRange
  let C : IntermediateField E₀ (SeparableClosure E₀) := F' ⊔ E'
  have _ : FiniteDimensional E₀ F' := Module.Finite.equiv ιF.equivFieldRange.toLinearEquiv
  have _ : FiniteDimensional E₀ E' := Module.Finite.equiv ιE.equivFieldRange.toLinearEquiv
  have _ : FiniteDimensional ℚ F' := Module.Finite.trans E₀ F'
  have _ : NumberField F' := ⟨⟩
  have _ : Normal E₀ F' := Normal.of_algEquiv ιF.equivFieldRange
  have _ : Normal E₀ E' := Normal.of_algEquiv ιE.equivFieldRange
  have hcommF' : (algebraMap E₀ F').comp (RingEquiv.refl E₀ : E₀ →+* E₀) =
      (ιF.equivFieldRange.toRingEquiv : F →+* F').comp (algebraMap E₀ F) :=
    RingHom.ext fun x ↦ (ιF.equivFieldRange.commutes x).symm
  have _ : IsAbelianGalois E₀ F' := isAbelianGalois_of_ringEquiv (RingEquiv.refl E₀)
    ιF.equivFieldRange.toRingEquiv hcommF'
    (finrank_eq_of_ringEquiv (RingEquiv.refl E₀) ιF.equivFieldRange.toRingEquiv)
  have hF'_unr := isUnramifiedAt_of_square_ringEquiv (RingEquiv.refl E₀)
    ιF.equivFieldRange.toRingEquiv hcommF' hF_unr
  have hF'_inf : IsUnramifiedAtInfinitePlaces E₀ F' := isUnramifiedAtInfinitePlaces_of_ringEquiv
    (RingEquiv.refl E₀) ιF.equivFieldRange.toRingEquiv hcommF' (h := hF_inf)
  have hF'_p : IsPGroup 2 Gal(F'/E₀) := by
    obtain ⟨n_p, hn_p⟩ := isPGroup_iff_card_dvd_pow.mp hF_p
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n_p, by
      rwa [← Nat.card_congr ιF.equivFieldRange.autCongr.toEquiv]⟩
  obtain ⟨_, hC'_unr, hC'_inf, hC'_p⟩ :=
    compositum_of_intermediateFields F' E' hF'_unr hF'_inf hF'_p
  let _ : Algebra E' C := (IntermediateField.inclusion (le_sup_right : E' ≤ C)).toAlgebra
  have _ : FiniteDimensional E₀ C := IntermediateField.finiteDimensional_sup F' E'
  have _ : FiniteDimensional ℚ E' := Module.Finite.trans E₀ E'
  have _ : FiniteDimensional ℚ C := Module.Finite.trans E₀ C
  have _ : NumberField E' := ⟨⟩
  have _ : NumberField C := ⟨⟩
  have _ : Normal E₀ C := IntermediateField.normal_sup E₀ (SeparableClosure E₀) F' E'
  have _ : IsGalois E₀ C := ⟨⟩
  have _ : IsScalarTower E₀ E' C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional E' C := Module.Finite.of_restrictScalars_finite E₀ E' C
  have _ : IsGalois E' C := IsGalois.tower_top_of_isGalois E₀ E' C
  let eEE' : E ≃ₐ[E₀] E' := ιE.equivFieldRange
  let _ : Algebra E C := ((algebraMap E' C).comp eEE'.toRingHom).toAlgebra
  have _ : IsScalarTower E₀ E C := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ by
    change algebraMap E₀ C r = algebraMap E' C (eEE' (algebraMap E₀ E r))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply E₀ E' C])
  have hcomm_EC : (algebraMap E C).comp (eEE'.symm.toRingEquiv : E' →+* E) =
      (RingEquiv.refl C : C →+* C).comp (algebraMap E' C) := by
    refine RingHom.ext fun x ↦ ?_
    change algebraMap E' C (eEE' (eEE'.symm x)) = algebraMap E' C x
    rw [eEE'.apply_symm_apply]
  have _ : FiniteDimensional E C := Module.Finite.of_restrictScalars_finite E₀ E C
  have _ : IsAbelianGalois E C := isAbelianGalois_of_ringEquiv eEE'.symm.toRingEquiv
    (RingEquiv.refl C) hcomm_EC (finrank_eq_of_ringEquiv eEE'.symm.toRingEquiv (RingEquiv.refl C))
  let e_EC : Gal(C/E') ≃* Gal(C/E) :=
    galEquivOfRingEquiv eEE'.symm.toRingEquiv (RingEquiv.refl C) hcomm_EC
  have hC_p : IsPGroup 2 Gal(C/E) := by
    obtain ⟨n_p, hn_p⟩ := isPGroup_iff_card_dvd_pow.mp hC'_p
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n_p, by rwa [← Nat.card_congr e_EC.toEquiv]⟩
  obtain ⟨ψ⟩ := h_univ C
    (isUnramifiedAt_of_square_ringEquiv eEE'.symm.toRingEquiv (RingEquiv.refl C) hcomm_EC hC'_unr)
    (isUnramifiedAtInfinitePlaces_of_ringEquiv eEE'.symm.toRingEquiv (RingEquiv.refl C) hcomm_EC
      (h := hC'_inf)) hC_p
  exact ⟨(ψ.restrictScalars E₀).comp
    ((IntermediateField.inclusion (le_sup_left : F' ≤ C)).comp ιF.equivFieldRange.toAlgHom)⟩

private theorem exists_compositum_twoHilbert_embedding_type (k₀ E H₂ : Type) [Field k₀] [Field E]
    [Field H₂] [NumberField k₀] [NumberField E] [Algebra k₀ E]
    [Algebra E H₂] [IsGalois k₀ E]
    (h_univ : ∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂))
    (E₀ : IntermediateField k₀ E) (F : Type) [Field F] [NumberField F] [Algebra E₀ F]
    [IsAbelianGalois E₀ F]
    (hF_unr : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 E₀) w.asIdeal)
    (hF_inf : IsUnramifiedAtInfinitePlaces E₀ F) (hF_p : IsPGroup 2 Gal(F/E₀)) :
    Nonempty (F →ₐ[E₀] H₂) := by
  have _ : FiniteDimensional ℚ E₀ := Module.Finite.trans k₀ E₀
  have _ : NumberField E₀ := ⟨⟩
  have _ : FiniteDimensional E₀ E := Module.Finite.of_restrictScalars_finite k₀ E₀ E
  have _ : IsGalois E₀ E := IsGalois.tower_top_of_isGalois k₀ E₀ E
  exact compositum_of_algHoms h_univ hF_unr hF_inf hF_p IsSepClosed.lift IsSepClosed.lift

private theorem exists_typeZero_tower (k₀ E H₂ : Type*) [Field k₀] [Field E] [Field H₂]
    [NumberField k₀] [NumberField E] [NumberField H₂] [Algebra k₀ E] [Algebra k₀ H₂]
    [Algebra E H₂] [IsScalarTower k₀ E H₂] [IsGalois k₀ E] [IsGalois k₀ H₂]
    [IsAbelianGalois E H₂] (E₀ : IntermediateField k₀ E) :
    ∃ (k₀' E' H₂' : Type) (_ : Field k₀') (_ : Field E') (_ : Field H₂')
      (_ : NumberField k₀') (_ : NumberField E') (_ : NumberField H₂')
      (_ : Algebra k₀' E') (_ : Algebra k₀' H₂') (_ : Algebra E' H₂')
      (_ : IsScalarTower k₀' E' H₂') (_ : IsGalois k₀' E') (_ : IsGalois k₀' H₂')
      (_ : IsAbelianGalois E' H₂') (E₀' : IntermediateField k₀' E')
      (e_E : E ≃+* E') (e_H : H₂ ≃+* H₂') (e_E₀ : E₀ ≃+* E₀'),
      (algebraMap E' H₂').comp (e_E : E →+* E') = (e_H : H₂ →+* H₂').comp (algebraMap E H₂) ∧
      (algebraMap E₀' E').comp (e_E₀ : E₀ →+* E₀') =
        (e_E : E →+* E').comp (algebraMap E₀ E) := by
  let ιH : H₂ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let H₂' : IntermediateField ℚ (AlgebraicClosure ℚ) := ιH.fieldRange
  let E' : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    (ιH.comp (IsScalarTower.toAlgHom ℚ E H₂)).fieldRange
  let k₀' : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    (ιH.comp (IsScalarTower.toAlgHom ℚ k₀ H₂)).fieldRange
  have _ : FiniteDimensional ℚ H₂' := Module.Finite.equiv ιH.equivFieldRange.toLinearEquiv
  have _ : FiniteDimensional ℚ E' :=
    Module.Finite.equiv (ιH.comp (IsScalarTower.toAlgHom ℚ E H₂)).equivFieldRange.toLinearEquiv
  have _ : FiniteDimensional ℚ k₀' :=
    Module.Finite.equiv (ιH.comp (IsScalarTower.toAlgHom ℚ k₀ H₂)).equivFieldRange.toLinearEquiv
  have _ : NumberField H₂' := ⟨⟩
  have _ : NumberField E' := ⟨⟩
  have _ : NumberField k₀' := ⟨⟩
  have hkE' : k₀' ≤ E' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨algebraMap k₀ E r, by simp [IsScalarTower.algebraMap_apply k₀ E H₂]⟩
  have hEH₂' : E' ≤ H₂' := by rintro _ ⟨x, rfl⟩; exact ⟨algebraMap E H₂ x, rfl⟩
  have hkH₂' : k₀' ≤ H₂' := hkE'.trans hEH₂'
  let _ : Algebra k₀' E' := (IntermediateField.inclusion hkE').toAlgebra
  let _ : Algebra E' H₂' := (IntermediateField.inclusion hEH₂').toAlgebra
  let _ : Algebra k₀' H₂' := (IntermediateField.inclusion hkH₂').toAlgebra
  have _ : IsScalarTower k₀' E' H₂' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e_k : k₀ ≃+* k₀' :=
    (ιH.comp (IsScalarTower.toAlgHom ℚ k₀ H₂)).equivFieldRange.toRingEquiv
  let e_E : E ≃+* E' :=
    (ιH.comp (IsScalarTower.toAlgHom ℚ E H₂)).equivFieldRange.toRingEquiv
  let e_H : H₂ ≃+* H₂' := ιH.equivFieldRange.toRingEquiv
  have hcomm_kE : (algebraMap k₀' E').comp (e_k : k₀ →+* k₀') =
      (e_E : E →+* E').comp (algebraMap k₀ E) :=
    RingHom.ext fun r ↦ Subtype.ext (by
      change ιH (algebraMap k₀ H₂ r) = ιH (algebraMap E H₂ (algebraMap k₀ E r))
      rw [← IsScalarTower.algebraMap_apply k₀ E H₂])
  have hcomm_kH : (algebraMap k₀' H₂').comp (e_k : k₀ →+* k₀') =
      (e_H : H₂ →+* H₂').comp (algebraMap k₀ H₂) := rfl
  have hcomm_EH : (algebraMap E' H₂').comp (e_E : E →+* E') =
      (e_H : H₂ →+* H₂').comp (algebraMap E H₂) := rfl
  have _ : FiniteDimensional k₀' E' :=
    Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv e_k e_E) ▸ Module.finrank_pos)
  have _ : FiniteDimensional k₀' H₂' :=
    Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv e_k e_H) ▸ Module.finrank_pos)
  have _ : FiniteDimensional E' H₂' :=
    Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv e_E e_H) ▸ Module.finrank_pos)
  have _ : IsGalois k₀' E' :=
    isGalois_of_ringEquiv e_k e_E hcomm_kE (finrank_eq_of_ringEquiv e_k e_E)
  have _ : IsGalois k₀' H₂' :=
    isGalois_of_ringEquiv e_k e_H hcomm_kH (finrank_eq_of_ringEquiv e_k e_H)
  have _ : IsAbelianGalois E' H₂' :=
    isAbelianGalois_of_ringEquiv e_E e_H hcomm_EH (finrank_eq_of_ringEquiv e_E e_H)
  let E₀' : IntermediateField k₀' E' :=
    { carrier := { x : E' | e_E.symm x ∈ E₀ }
      mul_mem' := fun {a b} ha hb ↦ by
        change e_E.symm (a * b) ∈ E₀; rw [map_mul]; exact E₀.mul_mem ha hb
      add_mem' := fun {a b} ha hb ↦ by
        change e_E.symm (a + b) ∈ E₀; rw [map_add]; exact E₀.add_mem ha hb
      zero_mem' := by change e_E.symm 0 ∈ E₀; rw [map_zero]; exact E₀.zero_mem
      inv_mem' := fun {a} ha ↦ by
        change e_E.symm a⁻¹ ∈ E₀; rw [map_inv₀]; exact E₀.inv_mem ha
      algebraMap_mem' := fun r ↦ by
        obtain ⟨r₀, hr₀⟩ := e_k.surjective r
        change e_E.symm (algebraMap k₀' E' r) ∈ E₀
        have h1 : algebraMap k₀' E' r = e_E (algebraMap k₀ E r₀) := by
          rw [← hr₀]; exact RingHom.congr_fun hcomm_kE r₀
        rw [h1, e_E.symm_apply_apply]
        exact E₀.algebraMap_mem r₀ }
  let e_E₀ : E₀ ≃+* E₀' :=
    { toFun := fun x ↦ ⟨e_E x.val, by change e_E.symm (e_E x.val) ∈ E₀; simp⟩
      invFun := fun y ↦ ⟨e_E.symm y.val, y.property⟩
      left_inv := fun x ↦ Subtype.ext (e_E.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e_E.apply_symm_apply y.val)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e_E _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e_E _ _) }
  exact ⟨k₀', E', H₂', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, E₀', e_E, e_H, e_E₀, hcomm_EH, rfl⟩

/-- If $E / k_0$ is Galois and $H_2 / E$ satisfies the universal property of the $2$-Hilbert class
field of $E$, then for any intermediate field $E_0$ between $k_0$ and $E$, any finite everywhere
unramified abelian $2$-extension $F / E_0$ embeds into $H_2$ over $E_0$. -/
theorem exists_compositum_twoHilbert_embedding (k₀ E H₂ : Type*) [Field k₀] [Field E]
    [Field H₂] [NumberField k₀] [NumberField E] [NumberField H₂] [Algebra k₀ E] [Algebra k₀ H₂]
    [Algebra E H₂] [IsScalarTower k₀ E H₂] [IsGalois k₀ E] [IsGalois k₀ H₂] [IsAbelianGalois E H₂]
    (h_univ : ∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂))
    (E₀ : IntermediateField k₀ E) (F : Type*) [Field F] [NumberField F] [Algebra E₀ F]
    [IsAbelianGalois E₀ F]
    (hF_unr : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 E₀) w.asIdeal)
    (hF_inf : IsUnramifiedAtInfinitePlaces E₀ F) (hF_p : IsPGroup 2 Gal(F/E₀)) :
    Nonempty (F →ₐ[E₀] H₂) := by
  obtain ⟨k₀', E', H₂', _, _, _, _, _, _, _, _, _, _, _, _, _, E₀', e_E, e_H, e_E₀,
    hcomm_EH, hcomm_E₀E⟩ := exists_typeZero_tower k₀ E H₂ E₀
  have _ : FiniteDimensional ℚ E₀ := Module.Finite.trans k₀ E₀
  have _ : NumberField E₀ := ⟨⟩
  obtain ⟨E₀_0, F₀, _, _, _, _, _, eE₀_0, eF_0, hcomm_F0, hfin_F0⟩ := exists_typeZero_extension E₀ F
  let _ : Algebra E₀' F₀ :=
    ((algebraMap E₀_0 F₀).comp (eE₀_0.toRingHom.comp e_E₀.symm.toRingHom)).toAlgebra
  let e_E₀F : E₀ ≃+* E₀' := e_E₀
  have hcomm_E₀F : (algebraMap E₀' F₀).comp (e_E₀F : E₀ →+* E₀') =
      (eF_0 : F →+* F₀).comp (algebraMap E₀ F) := by
    ext x
    change algebraMap E₀_0 F₀ (eE₀_0 (e_E₀.symm (e_E₀ x))) = eF_0 (algebraMap E₀ F x)
    rw [e_E₀.symm_apply_apply]
    exact RingHom.congr_fun hcomm_F0 x
  have hfin_F0' : Module.finrank E₀' F₀ = Module.finrank E₀ F := by
    have h1 := finrank_eq_of_ringEquiv e_E₀F eF_0
    rw [h1]
  have _ : FiniteDimensional ℚ E₀' := Module.Finite.trans k₀' E₀'
  have _ : NumberField E₀' := ⟨⟩
  have _ : FiniteDimensional E₀' F₀ :=
    Module.finite_of_finrank_pos (hfin_F0' ▸ Module.finrank_pos)
  have _ : IsAbelianGalois E₀' F₀ :=
    isAbelianGalois_of_ringEquiv e_E₀F eF_0 hcomm_E₀F hfin_F0'
  have hF₀_unr : ∀ w : HeightOneSpectrum (𝓞 F₀), Algebra.IsUnramifiedAt (𝓞 E₀') w.asIdeal :=
    isUnramifiedAt_of_square_ringEquiv e_E₀F eF_0 hcomm_E₀F hF_unr
  have hF₀_inf : IsUnramifiedAtInfinitePlaces E₀' F₀ :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv e_E₀F eF_0 hcomm_E₀F (h := hF_inf)
  let e_GalF : Gal(F/E₀) ≃* Gal(F₀/E₀') := galEquivOfRingEquiv e_E₀F eF_0 hcomm_E₀F
  have hF₀_p : IsPGroup 2 Gal(F₀/E₀') := by
    obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hF_p
    exact isPGroup_iff_card_dvd_pow.mpr ⟨n, by rwa [← Nat.card_congr e_GalF.toEquiv]⟩
  have h_univ' : ∀ (M : Type) [Field M] [NumberField M] [Algebra E' M] [IsAbelianGalois E' M],
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E') w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E' M → IsPGroup 2 Gal(M/E') → Nonempty (M →ₐ[E'] H₂') := by
    intro M _ _ _ _ hM_unr hM_inf hM_p
    let _ : Algebra E M := ((algebraMap E' M).comp (e_E : E →+* E')).toAlgebra
    have hcomm_ME : (algebraMap E M).comp (e_E.symm : E' →+* E) =
        (RingEquiv.refl M : M →+* M).comp (algebraMap E' M) := by
      refine RingHom.ext fun x ↦ ?_
      change algebraMap E' M (e_E (e_E.symm x)) = algebraMap E' M x
      rw [e_E.apply_symm_apply]
    have _ : FiniteDimensional E M :=
      Module.finite_of_finrank_pos ((finrank_eq_of_ringEquiv e_E.symm (RingEquiv.refl M)) ▸
        Module.finrank_pos)
    have _ : IsAbelianGalois E M :=
      isAbelianGalois_of_ringEquiv e_E.symm (RingEquiv.refl M)
        hcomm_ME (finrank_eq_of_ringEquiv e_E.symm (RingEquiv.refl M))
    have hM_unr_E : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal :=
      isUnramifiedAt_of_square_ringEquiv e_E.symm (RingEquiv.refl M) hcomm_ME hM_unr
    have hM_inf_E : IsUnramifiedAtInfinitePlaces E M :=
      isUnramifiedAtInfinitePlaces_of_ringEquiv e_E.symm (RingEquiv.refl M) hcomm_ME
        (h := hM_inf)
    let e_GalME : Gal(M/E') ≃* Gal(M/E) :=
      galEquivOfRingEquiv e_E.symm (RingEquiv.refl M) hcomm_ME
    have hM_p_E : IsPGroup 2 Gal(M/E) := by
      obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hM_p
      exact isPGroup_iff_card_dvd_pow.mpr ⟨n, by rwa [← Nat.card_congr e_GalME.toEquiv]⟩
    obtain ⟨φ⟩ := h_univ M hM_unr_E hM_inf_E hM_p_E
    exact ⟨{ toRingHom := e_H.toRingHom.comp φ.toRingHom
             commutes' := fun x ↦ by
               obtain ⟨y, hy⟩ := e_E.surjective x
               rw [← hy]
               change e_H (φ (algebraMap E' M (e_E y))) = algebraMap E' H₂' (e_E y)
               have h1 : algebraMap E' M (e_E y) = algebraMap E M y := rfl
               have h2 : algebraMap E' H₂' (e_E y) = e_H (algebraMap E H₂ y) :=
                 RingHom.congr_fun hcomm_EH y
               rw [h1, φ.commutes, h2] }⟩
  obtain ⟨ψ⟩ := exists_compositum_twoHilbert_embedding_type k₀' E' H₂' h_univ' E₀' F₀
    hF₀_unr hF₀_inf hF₀_p
  exact ⟨{ toRingHom := (e_H.symm.toRingHom.comp ψ.toRingHom).comp eF_0.toRingHom
           commutes' := fun x ↦ by
             change e_H.symm (ψ (eF_0 (algebraMap E₀ F x))) = algebraMap E₀ H₂ x
             have h1 : eF_0 (algebraMap E₀ F x) = algebraMap E₀' F₀ (e_E₀ x) :=
               (RingHom.congr_fun hcomm_E₀F x).symm
             rw [h1, ψ.commutes]
             have h2 : algebraMap E₀' H₂' (e_E₀ x) = e_H (algebraMap E₀ H₂ x) := by
               have hx' : algebraMap E₀' E' (e_E₀ x) = e_E (algebraMap E₀ E x) :=
                 RingHom.congr_fun hcomm_E₀E x
               rw [IsScalarTower.algebraMap_apply E₀' E' H₂',
                 IsScalarTower.algebraMap_apply E₀ E H₂, hx']
               exact RingHom.congr_fun hcomm_EH (algebraMap E₀ E x)
             rw [h2, e_H.symm_apply_apply] }⟩

end TwoHilbert

end Iwasawa
