module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.FieldTheory.Minpoly.Lifts

/-!
# $p$-Closed Fields and $p$-Closures

Let $p$ be a natural number. A field $K$ is *$p$-closed* (`Field.IsPClosed p K`) if every
finite-dimensional intermediate extension of $\overline{K} / K$ (`AlgebraicClosure K`) has degree a
power of $p$, and *separably $p$-closed* (`Field.IsSepPClosed p K`) if every finite normal
intermediate extension of $K^{\mathrm{sep}} / K$ (`SeparableClosure K`) has Galois group a
$p$-group.

This module develops characterizations of `Field.IsPClosed` via finite extensions and irreducible
polynomials, invariance across equivalences, polynomial descent and permanence along algebraic
extensions, pro-$p$ Galois characterizations of `Field.IsSepPClosed` together with the imperfect
counterexample $\mathbb{F}_q(T)^{\mathrm{sep}}$, prime-to-$p$ roots and commutative $K$-algebra
points, and the Zorn construction of `Field.pClosure` inside `AlgebraicClosure E`.

## Main declarations

* `Field.IsPClosed`, `Field.isPClosed_iff`, `Field.IsPClosed.exists_finrank_eq_pow`,
  `Field.isPClosed_iff_forall_finiteDimensional`, `Field.isPClosed_iff_irreducible_natDegree`:
  definition and finite-extension / irreducible-polynomial characterizations of $p$-closed fields.
* `IntermediateField.exists_fin_polynomial_map_eq`, `RingEquiv.isPClosed_iff`,
  `AlgEquiv.isPClosed_iff`, `Field.IsPClosed.of_finiteDimensional`,
  `Field.IsPClosed.of_isAlgebraic`: polynomial descent and permanence of `Field.IsPClosed`.
* `Field.IsSepPClosed`, `Field.isSepPClosed_iff`, `Field.isSepPClosed_iff_open_normal`,
  `Field.isSepPClosed_iff_forall_finiteDimensional_isSeparable`,
  `Field.isPClosed_iff_isSepPClosed_of_perfectField`,
  `Field.isPClosed_iff_isSepPClosed_of_charZero`, `Field.isPClosed_iff_isSepPClosed_of_charP`,
  `Field.not_isPClosed_separableClosure_ratFunc_zmod`: separably $p$-closed fields, pro-$p$ Galois
  characterizations, and imperfect counterexamples.
* `Field.IsPClosed.exists_isRoot_of_not_dvd_natDegree`, `Field.not_isPClosed_of_finite`,
  `Field.IsPClosed.infinite`, `Real.isPClosed_two`, `Real.not_isPClosed_of_ne_two`,
  `Ideal.IsMaximal.finrank_quotient_dvd_finrank_quotient_pow`,
  `Field.IsPClosed.nonempty_algHom_of_not_dvd_finrank`: root existence, infinitude, witnesses, and
  prime-to-$p$ finite commutative algebras.
* `IntermediateField.le_of_forall_basis_mem`,
  `Field.isSepPClosed_of_forall_adjoin_simple_not_dvd`,
  `Field.isPClosed_of_forall_adjoin_simple_not_dvd`, `Field.exists_isPClosed_intermediateField`,
  `Field.pClosure`, `Field.isPClosed_pClosure`, `Field.not_dvd_finrank_of_le_pClosure`,
  `Field.coprime_finrank_pClosure`: simple-extension criteria and $p$-closures.
-/

@[expose] public section

open scoped IntermediateField
open Polynomial IntermediateField

section IsPClosed

/-- Every polynomial over an algebraic extension $E / K$ descends to a finite intermediate field. -/
theorem IntermediateField.exists_fin_polynomial_map_eq {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Algebra.IsAlgebraic K E] (f : E[X]) :
    ∃ (E₀ : IntermediateField K E) (_ : FiniteDimensional K E₀) (f₀ : E₀[X]),
      f₀.map (algebraMap E₀ E) = f := by
  classical
  let S : Finset E := f.support.image f.coeff
  let E₀ : IntermediateField K E := IntermediateField.adjoin K (S : Set E)
  have hlifts : f ∈ lifts (algebraMap E₀ E) := (lifts_iff_coeff_lifts _).mpr fun n ↦ by
    by_cases hn : n ∈ f.support
    · exact ⟨⟨f.coeff n, IntermediateField.subset_adjoin K (S : Set E)
        (Finset.mem_image_of_mem f.coeff hn)⟩, rfl⟩
    · exact ⟨0, by simpa using (notMem_support_iff.mp hn).symm⟩
  obtain ⟨f₀, hf₀⟩ := (mem_lifts f).mp hlifts
  exact ⟨E₀, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, f₀, hf₀⟩

namespace Field

/-- A field $K$ is *$p$-closed* if every finite intermediate field of $\overline{K} / K$ has degree
$p^k$ for some $k \in \mathbb{N}$. -/
def IsPClosed (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
    ∃ k : ℕ, Module.finrank K L = p ^ k

/-- Definition unfolding lemma for `Field.IsPClosed`. -/
@[simp, grind =]
theorem isPClosed_iff (p : ℕ) (K : Type*) [Field K] :
    IsPClosed p K ↔ ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      ∃ k : ℕ, Module.finrank K L = p ^ k := Iff.rfl

/-- Over a $p$-closed field $K$, every finite field extension $L / K$ has degree a power of $p$. -/
theorem IsPClosed.exists_finrank_eq_pow {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ k : ℕ, Module.finrank K L = p ^ k := by
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  obtain ⟨k, hk⟩ := hK ι.fieldRange (Module.Finite.equiv e.toLinearEquiv)
  exact ⟨k, e.toLinearEquiv.finrank_eq.trans hk⟩

-- Universe `u` is named so quantification over `L : Type u` stays predicative in `Prop`.
/-- A field $K$ is $p$-closed iff every same-universe finite extension $L / K$ has degree $p^k$. -/
theorem isPClosed_iff_forall_finiteDimensional.{u} (p : ℕ) (K : Type u) [Field K] :
    IsPClosed p K ↔ ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      ∃ k : ℕ, Module.finrank K L = p ^ k :=
  ⟨fun hK L _ _ _ ↦ hK.exists_finrank_eq_pow L, fun h L _ ↦ h L⟩

/-- Over a $p$-closed field $K$, every irreducible $f \in K[X]$ has degree a power of $p$. -/
theorem IsPClosed.exists_natDegree_eq_pow_of_irreducible {p : ℕ} {K : Type*} [Field K]
    (hK : IsPClosed p K) {f : K[X]} (hf : Irreducible f) : ∃ k : ℕ, f.natDegree = p ^ k := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have : FiniteDimensional K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow (AdjoinRoot f)
  exact ⟨k, (AdjoinRoot.powerBasis hf.ne_zero).finrank.symm.trans hk⟩

/-- A field $K$ is $p$-closed iff every irreducible $f \in K[X]$ has degree a power of $p$. -/
theorem isPClosed_iff_irreducible_natDegree (p : ℕ) (K : Type*) [Field K] :
    IsPClosed p K ↔ ∀ f : K[X], Irreducible f → ∃ k : ℕ, f.natDegree = p ^ k := by
  refine ⟨fun hK f hf ↦ hK.exists_natDegree_eq_pow_of_irreducible hf, fun hirr L hL ↦ ?_⟩
  let S : IntermediateField K L := separableClosure K L
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K S
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  obtain ⟨a, ha⟩ := hirr (minpoly K α) (minpoly.irreducible hα_int)
  have hfinS : Module.finrank K S = p ^ a := by
    rw [← IntermediateField.finrank_top', ← hα, adjoin.finrank hα_int, ha]
  have : IsPurelyInseparable S L := (separableClosure.eq_bot_iff (F := S) (E := L)).mp
      (separableClosure.separableClosure_eq_bot K L)
  by_cases hperf : PerfectField K
  · have hS_top : S = ⊤ := (separableClosure.eq_top_iff K L).mpr inferInstance
    exact ⟨a, by rw [← Module.finrank_mul_finrank K S L, hfinS, hS_top,
      IntermediateField.finrank_top, mul_one]⟩
  · obtain ⟨q, hq_exp⟩ := ExpChar.exists K
    have := hq_exp
    rcases hq_exp with _ | ⟨hq_prime, _⟩
    · exact False.elim (hperf inferInstance)
    · have : ExpChar S q := expChar_of_injective_algebraMap (algebraMap K S).injective q
      obtain ⟨b, hb⟩ := IsPurelyInseparable.finrank_eq_pow (F := S) L q
      have ⟨c, hc⟩ : ∃ c : K, ∀ y : K, frobenius K q y ≠ c := by
        by_contra! hsurj
        have : PerfectRing K q := PerfectRing.ofSurjective K q hsurj
        exact hperf (PerfectRing.toPerfectField K q)
      obtain ⟨m, hm⟩ := hirr (X ^ q - C c)
        (irreducible_X_pow_sub_C_of_prime hq_prime fun y ↦ by simpa [frobenius_def] using hc y)
      rw [natDegree_X_pow_sub_C] at hm
      exact ⟨a + m * b, by rw [← Module.finrank_mul_finrank K S L, hfinS, hb, hm, ← pow_mul,
        ← pow_add]⟩

end Field

namespace RingEquiv

/-- Being $p$-closed transfers forward along a ring isomorphism of fields. -/
theorem isPClosed {p : ℕ} {K E : Type*} [Field K] [Field E] (e : K ≃+* E)
    (hK : Field.IsPClosed p K) : Field.IsPClosed p E := by
  rw [Field.isPClosed_iff_irreducible_natDegree] at hK ⊢
  intro f hf
  obtain ⟨k, hk⟩ := hK (f.map e.symm.toRingHom)
    ((MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm).toMulEquiv).mpr hf)
  exact ⟨k, (Polynomial.natDegree_map_eq_of_injective e.symm.injective f).symm.trans hk⟩

/-- Two ring-isomorphic fields are simultaneously $p$-closed. -/
theorem isPClosed_iff {p : ℕ} {K E : Type*} [Field K] [Field E] (e : K ≃+* E) :
    Field.IsPClosed p K ↔ Field.IsPClosed p E := ⟨e.isPClosed, e.symm.isPClosed⟩

end RingEquiv

namespace AlgEquiv

/-- Two algebra-isomorphic fields are simultaneously $p$-closed. -/
theorem isPClosed_iff {p : ℕ} {R K E : Type*} [CommSemiring R] [Field K] [Field E]
    [Algebra R K] [Algebra R E] (e : K ≃ₐ[R] E) : Field.IsPClosed p K ↔ Field.IsPClosed p E :=
  e.toRingEquiv.isPClosed_iff

end AlgEquiv

namespace Field

/-- For prime $p$, every finite extension $E / K$ of a $p$-closed field $K$ is $p$-closed. -/
theorem IsPClosed.of_finiteDimensional {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (hK : IsPClosed p K) (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E] :
    IsPClosed p E := by
  let ιE : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let eE : E ≃ₐ[K] ιE.fieldRange := AlgEquiv.ofInjectiveField ιE
  have : FiniteDimensional K ιE.fieldRange := Module.Finite.equiv eE.toLinearEquiv
  refine eE.symm.isPClosed_iff.mp (isPClosed_iff _ _ |>.mpr fun L hL ↦ ?_)
  let ιL : L →ₐ[ιE.fieldRange] AlgebraicClosure K := IsAlgClosed.lift
  let eL : L ≃ₐ[ιE.fieldRange] ιL.fieldRange := AlgEquiv.ofInjectiveField ιL
  have : FiniteDimensional ιE.fieldRange ιL.fieldRange := Module.Finite.equiv eL.toLinearEquiv
  let M : IntermediateField K (AlgebraicClosure K) := (ιL.fieldRange).restrictScalars K
  obtain ⟨m, hm⟩ := hK M (FiniteDimensional.trans K ιE.fieldRange ιL.fieldRange)
  have hm : Module.finrank K ιL.fieldRange = p ^ m := hm
  have hdvd : Module.finrank ιE.fieldRange L ∣ p ^ m := by
    rw [eL.toLinearEquiv.finrank_eq, ← hm,
      ← Module.finrank_mul_finrank K ιE.fieldRange ιL.fieldRange]
    exact dvd_mul_left _ _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
  exact ⟨k, hk⟩

/-- For prime $p$, every algebraic extension $E / K$ of a $p$-closed field $K$ is $p$-closed. -/
theorem IsPClosed.of_isAlgebraic {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (hK : IsPClosed p K) (E : Type*) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] :
    IsPClosed p E := by
  rw [isPClosed_iff_irreducible_natDegree]
  intro f hf
  obtain ⟨E₀, hfin, f₀, hf_map⟩ := IntermediateField.exists_fin_polynomial_map_eq (K := K) f
  have hf₀_irr : Irreducible f₀ := by
    refine ⟨fun hu ↦ hf.not_isUnit (hf_map ▸ hu.map (Polynomial.mapRingHom (algebraMap E₀ E))), ?_⟩
    rintro a b rfl
    rw [Polynomial.map_mul] at hf_map
    refine (hf.isUnit_or_isUnit hf_map.symm).imp (fun ha ↦ ?_) (fun hb ↦ ?_)
    · rw [Polynomial.isUnit_iff_degree_eq_zero] at ha ⊢
      rwa [Polynomial.degree_map_eq_of_injective (algebraMap E₀ E).injective] at ha
    · rw [Polynomial.isUnit_iff_degree_eq_zero] at hb ⊢
      rwa [Polynomial.degree_map_eq_of_injective (algebraMap E₀ E).injective] at hb
  obtain ⟨k, hk⟩ := (hK.of_finiteDimensional E₀).exists_natDegree_eq_pow_of_irreducible hf₀_irr
  exact ⟨k, by rw [← hf_map, natDegree_map_eq_of_injective (algebraMap E₀ E).injective, hk]⟩

end Field

end IsPClosed

section GaloisCharacterization

private lemma three_ne_two_pow : ∀ k : ℕ, 3 ≠ 2 ^ k
  | 0 | 1 => by decide
  | k + 2 => ne_of_lt (lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma two_ne_pow_of_ne_two {p : ℕ} (hp : p ≠ 2) : ∀ k : ℕ, 2 ≠ p ^ k
  | 0 => by simp
  | 1 => by simpa using hp.symm
  | k + 2 => by
    rcases p with _ | _ | _ | p
    · simp
    · simp
    · exact False.elim (hp rfl)
    · exact ne_of_lt (lt_of_lt_of_le (by decide : 2 < 3 ^ 2)
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))))

namespace Field

/-- A field $K$ is *separably $p$-closed* if every finite normal intermediate extension $L$ of
$K^{\mathrm{sep}} / K$ (`SeparableClosure K`) has Galois group $\mathrm{Gal}(L / K)$ a $p$-group. -/
def IsSepPClosed (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L → Normal K L →
    IsPGroup p Gal(L/K)

/-- Definition unfolding lemma for `Field.IsSepPClosed`. -/
@[simp, grind =]
theorem isSepPClosed_iff (p : ℕ) (K : Type*) [Field K] : IsSepPClosed p K ↔
      ∀ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L → Normal K L →
        IsPGroup p Gal(L/K) := Iff.rfl

/-- Over a separably $p$-closed field $K$, every finite Galois $L / K$ has $\mathrm{Gal}(L / K)$ a
$p$-group. -/
theorem IsSepPClosed.isPGroup_aut {p : ℕ} {K : Type*} [Field K] (hK : IsSepPClosed p K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    IsPGroup p Gal(L/K) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  exact (hK ι.fieldRange (Module.Finite.equiv e.toLinearEquiv) (Normal.of_algEquiv e)).of_equiv
    e.autCongr.symm

/-- A field $K$ is separably $p$-closed iff $\mathrm{Gal}(K^{\mathrm{sep}} / K) / H$ is a $p$-group
for every open normal subgroup $H$ of $\mathrm{Gal}(K^{\mathrm{sep}} / K)$. -/
theorem isSepPClosed_iff_open_normal (p : ℕ) (K : Type*) [Field K] : IsSepPClosed p K ↔
      ∀ (H : Subgroup Gal(SeparableClosure K/K)) [H.Normal],
        IsOpen (H : Set Gal(SeparableClosure K/K)) →
        IsPGroup p (Gal(SeparableClosure K/K) ⧸ H) := by
  refine ⟨fun hK H hnorm hopen ↦ ?_, fun h L hfin hnorm ↦ ?_⟩
  · let Hc : ClosedSubgroup Gal(SeparableClosure K/K) := ⟨H, H.isClosed_of_isOpen hopen⟩
    let L : IntermediateField K (SeparableClosure K) := IntermediateField.fixedField H
    have hfix : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
    have hL := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
      ⟨hfix.symm ▸ hopen, hfix.symm ▸ hnorm⟩
    have : IsGalois K L := hL.2
    exact (hK L hL.1 inferInstance).of_equiv (InfiniteGalois.normalAutEquivQuotient Hc).symm
  · have : Algebra.IsSeparable K L :=
      Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
    have : IsGalois K L := ⟨⟩
    obtain ⟨hopen, _⟩ :=
      (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mpr ⟨hfin, inferInstance⟩
    let Hc : ClosedSubgroup Gal(SeparableClosure K/K) :=
      ⟨L.fixingSubgroup, L.fixingSubgroup.isClosed_of_isOpen hopen⟩
    exact ((h L.fixingSubgroup hopen).of_equiv
      (InfiniteGalois.normalAutEquivQuotient Hc)).of_equiv
        (IntermediateField.equivOfEq (InfiniteGalois.fixedField_fixingSubgroup L)).autCongr

/-- Every $p$-closed field is unconditionally separably $p$-closed. -/
theorem IsPClosed.isSepPClosed {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K) :
    IsSepPClosed p K := by
  intro L hfin hnorm
  have := Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
  have : IsGalois K L := ⟨⟩
  obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow L
  exact IsPGroup.of_card ((IsGalois.card_aut_eq_finrank K L).trans hk)

/-- Every separably closed field is separably $p$-closed for every $p \in \mathbb{N}$. -/
theorem IsSepPClosed.of_isSepClosed (p : ℕ) (K : Type*) [Field K] [IsSepClosed K] :
    IsSepPClosed p K := by
  intro L _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
  let e : L ≃ₐ[K] K :=
    (IntermediateField.equivOfEq (IntermediateField.eq_bot_of_isSepClosed_of_isSeparable L)).trans
      (IntermediateField.botEquiv K (SeparableClosure K))
  exact (IsPGroup.of_subsingleton p Gal(K/K)).of_equiv e.autCongr.symm

/-- For prime $p$, every finite separable extension of a separably $p$-closed field has degree a
power of $p$. -/
theorem IsSepPClosed.exists_finrank_eq_pow_of_isSeparable {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] (hK : IsSepPClosed p K) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : ∃ k : ℕ, Module.finrank K L = p ^ k := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K ι.fieldRange := Module.Finite.equiv e.toLinearEquiv
  let N : IntermediateField K (SeparableClosure K) :=
    normalClosure K ι.fieldRange (SeparableClosure K)
  have : FiniteDimensional K N :=
    normalClosure.is_finiteDimensional K ι.fieldRange (SeparableClosure K)
  have : Normal K N := normalClosure.normal K ι.fieldRange (SeparableClosure K)
  have : Algebra.IsSeparable K N :=
    Algebra.isSeparable_tower_bot_of_isSeparable K N (SeparableClosure K)
  have : IsGalois K N := ⟨⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hK N inferInstance inferInstance)
  rw [IsGalois.card_aut_eq_finrank K N] at hm
  have hle : ι.fieldRange ≤ N := le_normalClosure ι.fieldRange
  let M : IntermediateField K N := IntermediateField.restrict hle
  have hLM : Module.finrank K L = Module.finrank K M :=
    e.toLinearEquiv.finrank_eq.trans
      (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finrank_eq
  have hmul : Module.finrank K L * Module.finrank M N = p ^ m := by
    rw [hLM, Module.finrank_mul_finrank K M N, hm]
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp ⟨Module.finrank M N, hmul.symm⟩
  exact ⟨k, hk⟩

/-- For prime $p$, $K$ is separably $p$-closed iff every finite intermediate extension of
$K^{\mathrm{sep}} / K$ has degree a power of $p$. -/
theorem isSepPClosed_iff_forall_isSeparable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] :
    IsSepPClosed p K ↔ ∀ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L →
        ∃ k : ℕ, Module.finrank K L = p ^ k := by
  refine ⟨fun hK L _ ↦ ?_, fun h L hfin hnorm ↦ ?_⟩
  · have := Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
    exact hK.exists_finrank_eq_pow_of_isSeparable L
  · have := Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
    have : IsGalois K L := ⟨⟩
    obtain ⟨k, hk⟩ := h L hfin
    exact IsPGroup.of_card ((IsGalois.card_aut_eq_finrank K L).trans hk)

-- Universe `u` is named so quantification over `L : Type u` stays predicative in `Prop`.
/-- For prime $p$, $K$ is separably $p$-closed iff every same-universe finite separable $L / K$ has
degree $p^k$. -/
theorem isSepPClosed_iff_forall_finiteDimensional_isSeparable.{u} {p : ℕ} [Fact p.Prime]
    (K : Type u) [Field K] :
    IsSepPClosed p K ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L],
        ∃ k : ℕ, Module.finrank K L = p ^ k := by
  refine ⟨fun hK L _ _ _ _ ↦ hK.exists_finrank_eq_pow_of_isSeparable L,
    fun h ↦ (isSepPClosed_iff_forall_isSeparable K).mpr fun L _ ↦ ?_⟩
  have : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
  exact h L

/-- Over a perfect field $K$ and prime $p$, separably $p$-closed implies $p$-closed. -/
theorem IsSepPClosed.isPClosed_of_perfectField {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [PerfectField K] (hK : IsSepPClosed p K) : IsPClosed p K :=
  fun L _ ↦ hK.exists_finrank_eq_pow_of_isSeparable L

/-- Over a perfect field $K$ and prime $p$, $K$ is $p$-closed iff $K$ is separably $p$-closed. -/
theorem isPClosed_iff_isSepPClosed_of_perfectField {p : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [PerfectField K] : IsPClosed p K ↔ IsSepPClosed p K :=
  ⟨IsPClosed.isSepPClosed, IsSepPClosed.isPClosed_of_perfectField⟩

/-- Over a field $K$ of characteristic zero and prime $p$, separably $p$-closed implies
$p$-closed. -/
theorem IsSepPClosed.isPClosed_of_charZero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (hK : IsSepPClosed p K) : IsPClosed p K := hK.isPClosed_of_perfectField

/-- In characteristic zero for prime $p$, $K$ is $p$-closed iff $K$ is separably $p$-closed. -/
theorem isPClosed_iff_isSepPClosed_of_charZero {p : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [CharZero K] : IsPClosed p K ↔ IsSepPClosed p K :=
  isPClosed_iff_isSepPClosed_of_perfectField K

/-- Over a field $K$ of prime characteristic $p$, separably $p$-closed implies $p$-closed. -/
theorem IsSepPClosed.isPClosed_of_charP {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (hK : IsSepPClosed p K) : IsPClosed p K := by
  intro L hL
  let S : IntermediateField K L := separableClosure K L
  obtain ⟨a, ha⟩ := hK.exists_finrank_eq_pow_of_isSeparable S
  have : IsPurelyInseparable S L := (separableClosure.eq_bot_iff (F := S) (E := L)).mp
      (separableClosure.separableClosure_eq_bot K L)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := IsPurelyInseparable.finrank_eq_pow (F := S) L p
  exact ⟨a + b, by rw [← Module.finrank_mul_finrank K S L, ha, hb, ← pow_add]⟩

/-- Over a field $K$ of prime characteristic $p$, $K$ is $p$-closed iff separably $p$-closed. -/
theorem isPClosed_iff_isSepPClosed_of_charP {p : ℕ} [Fact p.Prime] (K : Type*) [Field K]
    [CharP K p] : IsPClosed p K ↔ IsSepPClosed p K :=
  ⟨IsPClosed.isSepPClosed, IsSepPClosed.isPClosed_of_charP⟩

/-- For every prime $q$ and every $p \in \mathbb{N}$, $\mathbb{F}_q(T)^{\mathrm{sep}}$ is separably
$p$-closed. -/
theorem isSepPClosed_separableClosure_ratFunc_zmod (p q : ℕ) [Fact q.Prime] :
    IsSepPClosed p (SeparableClosure (RatFunc (ZMod q))) :=
  IsSepPClosed.of_isSepClosed p (SeparableClosure (RatFunc (ZMod q)))

/-- For prime $q$ not a power of $p$, $\mathbb{F}_q(T)^{\mathrm{sep}}$ is not $p$-closed. -/
theorem not_isPClosed_separableClosure_ratFunc_zmod (p q : ℕ) [hq : Fact q.Prime]
    (hpq : ∀ k : ℕ, q ≠ p ^ k) : ¬ IsPClosed p (SeparableClosure (RatFunc (ZMod q))) := by
  let F := RatFunc (ZMod q)
  let K := SeparableClosure F
  intro hK
  let t : K := algebraMap F K RatFunc.X
  have hirr : Irreducible (X ^ q - C t : K[X]) := by
    refine irreducible_X_pow_sub_C_of_prime hq.out fun b hb ↦ ?_
    have : CharP F q := charP_of_injective_algebraMap (algebraMap (ZMod q) F).injective q
    have : IsPurelyInseparable F F⟮b⟯ :=
      (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem F K q).mpr
        ⟨1, ⟨RatFunc.X, by simpa [pow_one, t] using hb.symm⟩⟩
    have : Algebra.IsSeparable F F⟮b⟯ := Algebra.isSeparable_tower_bot_of_isSeparable F F⟮b⟯ K
    have hb_mem : b ∈ (⊥ : IntermediateField F K) :=
      IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable F⟮b⟯ ▸
        mem_adjoin_simple_self F b
    obtain ⟨g, rfl⟩ := IntermediateField.mem_bot.mp hb_mem
    have hgq : g ^ q = RatFunc.X := (algebraMap F K).injective (by simpa [map_pow, t] using hb)
    have hg0 : g ≠ 0 := fun h0 ↦
      RatFunc.X_ne_zero ((zero_pow hq.out.ne_zero (M₀ := F)).symm.trans (h0 ▸ hgq)).symm
    have hdeg_pow : ∀ n : ℕ, (g ^ n).intDegree = (n : ℤ) * g.intDegree := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hg0) hg0, ih, Nat.cast_succ]
        ring
    have hdeg := hdeg_pow q
    rw [hgq, RatFunc.intDegree_X] at hdeg
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.out.two_le
    rcases le_or_gt g.intDegree 0 with hle | hgt <;> nlinarith
  obtain ⟨k, hk⟩ := hK.exists_natDegree_eq_pow_of_irreducible hirr
  rw [natDegree_X_pow_sub_C] at hk
  exact hpq k hk

/-- The separable closure $\mathbb{F}_3(T)^{\mathrm{sep}}$ is separably $2$-closed. -/
theorem isSepPClosed_two_separableClosure_ratFunc_zmod_three :
    IsSepPClosed 2 (SeparableClosure (RatFunc (ZMod 3))) :=
  isSepPClosed_separableClosure_ratFunc_zmod 2 3

/-- The separable closure $\mathbb{F}_3(T)^{\mathrm{sep}}$ is not $2$-closed. -/
theorem not_isPClosed_two_separableClosure_ratFunc_zmod_three :
    ¬ IsPClosed 2 (SeparableClosure (RatFunc (ZMod 3))) :=
  not_isPClosed_separableClosure_ratFunc_zmod 2 3 three_ne_two_pow

end Field

end GaloisCharacterization

section WitnessesAndRoots

namespace Field

/-- Every algebraically closed field is $p$-closed for all $p \in \mathbb{N}$. -/
theorem IsPClosed.of_isAlgClosed (p : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    IsPClosed p K :=
  (isPClosed_iff_irreducible_natDegree p K).mpr fun f hf ↦ ⟨0, (pow_zero p).symm ▸
    (degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mp
      ((IsAlgClosed.splits f).degree_eq_one_of_irreducible hf)⟩

/-- Over a $p$-closed field $K$, every $f \in K[X]$ with $p \nmid \deg(f)$ has a root in $K$. -/
theorem IsPClosed.exists_isRoot_of_not_dvd_natDegree {p : ℕ} {K : Type*} [Field K]
    (hK : IsPClosed p K) {f : K[X]} (hf : ¬ p ∣ f.natDegree) : ∃ x : K, f.IsRoot x := by
  suffices ∀ (n : ℕ) (g : K[X]), g.natDegree = n → ¬ p ∣ n → ∃ x : K, g.IsRoot x from
    this f.natDegree f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hdeg hndvd
    have hpos : 0 < g.natDegree := hdeg ▸ Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt hpos
    by_cases hgi : Irreducible g
    · obtain ⟨k, hk⟩ := hK.exists_natDegree_eq_pow_of_irreducible hgi
      rcases k with _ | k
      · exact exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mpr hk)
      · exact False.elim (hndvd (hdeg ▸ hk ▸ dvd_pow_self p (Nat.succ_ne_zero k)))
    · rw [irreducible_iff, not_and_or, not_not] at hgi
      rcases hgi with hgu' | hprod
      · exact False.elim (not_isUnit_of_natDegree_pos g hpos hgu')
      · push Not at hprod
        rcases hprod with ⟨a, b, rfl, hau, hbu⟩
        have ha0 : a ≠ 0 := left_ne_zero_of_mul hg0
        have hb0 : b ≠ 0 := right_ne_zero_of_mul hg0
        have hapos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit ha0 hau)
        have hbpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hb0 hbu)
        have hmul := natDegree_mul ha0 hb0
        by_cases hpa : p ∣ a.natDegree
        · obtain ⟨x, hx⟩ := ih b.natDegree (by omega) b rfl
            fun hpb ↦ hndvd (hdeg ▸ hmul ▸ dvd_add hpa hpb)
          exact ⟨x, by simp [IsRoot, hx.eq_zero]⟩
        · obtain ⟨x, hx⟩ := ih a.natDegree (by omega) a rfl hpa
          exact ⟨x, by simp [IsRoot, hx.eq_zero]⟩

/-- No finite field is $p$-closed for any $p \in \mathbb{N}$. -/
theorem not_isPClosed_of_finite (p : ℕ) (K : Type*) [Field K] [Finite K] : ¬ IsPClosed p K := by
  intro hK
  let q := ringChar K
  have : Fact q.Prime := ⟨CharP.char_is_prime K q⟩
  by_cases hp2 : p = 2
  · subst hp2
    have : NeZero 3 := ⟨by decide⟩
    obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow (FiniteField.Extension K q 3)
    exact three_ne_two_pow k ((FiniteField.finrank_extension K q 3).symm.trans hk)
  · have : NeZero 2 := ⟨by decide⟩
    obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow (FiniteField.Extension K q 2)
    exact two_ne_pow_of_ne_two hp2 k ((FiniteField.finrank_extension K q 2).symm.trans hk)

/-- Every $p$-closed field is infinite. -/
theorem IsPClosed.infinite {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K) : Infinite K :=
  not_finite_iff_infinite.mp fun _ ↦ not_isPClosed_of_finite p K hK

/-- Positive `[Nontrivial]` witness for `Field.IsPClosed`: $\mathbb{C}$ is $p$-closed. -/
theorem exists_isPClosed (p : ℕ) : ∃ (K : Type) (_ : Field K) (_ : Nontrivial K), IsPClosed p K :=
  ⟨ℂ, inferInstance, inferInstance, IsPClosed.of_isAlgClosed p ℂ⟩

/-- Negative `[Nontrivial]` witness for `Field.IsPClosed`: $\mathbb{F}_2$ is not $p$-closed. -/
theorem exists_not_isPClosed (p : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Nontrivial K), ¬ IsPClosed p K :=
  ⟨ZMod 2, inferInstance, inferInstance, not_isPClosed_of_finite p (ZMod 2)⟩

/-- Positive `[Nontrivial]` witness for `Field.IsSepPClosed`: $\mathbb{C}$ is separably
$p$-closed. -/
theorem exists_isSepPClosed (p : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Nontrivial K), IsSepPClosed p K :=
  ⟨ℂ, inferInstance, inferInstance, IsSepPClosed.of_isSepClosed p ℂ⟩

/-- Negative `[Nontrivial]` witness for `Field.IsSepPClosed` ($p$ prime): $\mathbb{F}_2$. -/
theorem exists_not_isSepPClosed (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : Nontrivial K), ¬ IsSepPClosed p K :=
  ⟨ZMod 2, inferInstance, inferInstance,
    fun hsep ↦ not_isPClosed_of_finite p (ZMod 2) hsep.isPClosed_of_perfectField⟩

end Field

/-- The field $\mathbb{R}$ of real numbers is $2$-closed. -/
theorem Real.isPClosed_two : Field.IsPClosed 2 ℝ := fun L _ ↦
  (Real.nonempty_algEquiv_or L).elim
    (fun ⟨e⟩ ↦ ⟨0, by rw [e.toLinearEquiv.finrank_eq, Module.finrank_self, pow_zero]⟩)
    (fun ⟨e⟩ ↦ ⟨1, by rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex, pow_one]⟩)

/-- For every $p \ne 2$, the field $\mathbb{R}$ of real numbers is not $p$-closed. -/
theorem Real.not_isPClosed_of_ne_two {p : ℕ} (hp : p ≠ 2) : ¬ Field.IsPClosed p ℝ := fun hR ↦
  let ⟨k, hk⟩ := hR.exists_finrank_eq_pow ℂ
  two_ne_pow_of_ne_two hp k (Complex.finrank_real_complex.symm.trans hk)

end WitnessesAndRoots

section PrimeToPAlgebras

attribute [local instance] Ideal.Quotient.field in
private lemma finrank_quotient_maximal_dvd_of_annihilator {K R M : Type*} [Field K] [CommRing R]
    [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    (m : Ideal R) [m.IsMaximal] (hm : ∀ a ∈ m, ∀ x : M, a • x = 0) :
    Module.finrank K (R ⧸ m) ∣ Module.finrank K M := by
  have htor : Submodule.torsionBySet R M m = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ hm a ha x
  rw [((LinearEquiv.ofTop (Submodule.torsionBySet R M m) htor).restrictScalars K).symm.finrank_eq]
  exact Module.finrank_dvd_finrank_right K (R ⧸ m) (Submodule.torsionBySet R M m)

/-- For maximal $\mathfrak{m}$ in a finite commutative $K$-algebra $R$, $[R / \mathfrak{m} : K]$
divides $\dim_K(R / \mathfrak{m}^n)$. -/
theorem Ideal.IsMaximal.finrank_quotient_dvd_finrank_quotient_pow {K R : Type*} [Field K]
    [CommRing R] [Algebra K R] [Module.Finite K R] (m : Ideal R) [m.IsMaximal] (n : ℕ) :
    Module.finrank K (R ⧸ m) ∣ Module.finrank K (R ⧸ m ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton (R := K) (M := R ⧸ (⊤ : Ideal R))]
    exact dvd_zero _
  | succ k ih =>
    let fR : (R ⧸ m ^ (k + 1)) →ₗ[R] (R ⧸ m ^ k) :=
      Submodule.mapQ (m ^ (k + 1)) (m ^ k) LinearMap.id (Ideal.pow_le_pow_right k.le_succ)
    let fK : (R ⧸ m ^ (k + 1)) →ₗ[K] (R ⧸ m ^ k) := fR.restrictScalars K
    have hsurj : Function.Surjective fK := Quot.ind fun r ↦ ⟨Ideal.Quotient.mk _ r, rfl⟩
    have hrn : Module.finrank K (R ⧸ m ^ (k + 1)) =
        Module.finrank K (R ⧸ m ^ k) + Module.finrank K (LinearMap.ker fK) := by
      rw [← LinearMap.finrank_range_add_finrank_ker fK, LinearMap.range_eq_top.mpr hsurj,
        Submodule.topEquiv.finrank_eq]
    have hdvd_W : Module.finrank K (R ⧸ m) ∣ Module.finrank K (LinearMap.ker fR) := by
      refine finrank_quotient_maximal_dvd_of_annihilator m fun a ha ⟨x, hx⟩ ↦ Subtype.ext ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r ∈ m ^ k := by simpa [fR, Ideal.Quotient.eq_zero_iff_mem] using hx
      rw [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_succ' m k ▸ Ideal.mul_mem_mul ha hr
    exact hrn ▸ dvd_add ih hdvd_W

attribute [local instance] Ideal.Quotient.field in
private lemma nonempty_algHom_quotient_maximal_of_not_dvd {p : ℕ} {K R : Type*} [Field K]
    (hK : Field.IsPClosed p K) [CommRing R] [Algebra K R] (m : Ideal R) [m.IsMaximal]
    [FiniteDimensional K (R ⧸ m)] (hm : ¬ p ∣ Module.finrank K (R ⧸ m)) :
    Nonempty ((R ⧸ m) →ₐ[K] K) := by
  obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow (R ⧸ m)
  have hk0 : k = 0 := Classical.not_not.mp fun hk_ne ↦ hm (hk ▸ dvd_pow_self p hk_ne)
  rw [hk0, pow_zero] at hk
  have hinj : Function.Injective (Algebra.linearMap K (R ⧸ m)) := (algebraMap K (R ⧸ m)).injective
  have htop : LinearMap.range (Algebra.linearMap K (R ⧸ m)) = ⊤ := Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj hinj).trans ((Module.finrank_self K).trans hk.symm))
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m))
    ⟨hinj, LinearMap.range_eq_top.mp htop⟩).symm.toAlgHom⟩

namespace Field

/-- Over a $p$-closed field $K$, every finite commutative $K$-algebra $R$ with $p \nmid \dim_K R$
has a $K$-point $R \to_K K$. -/
theorem IsPClosed.nonempty_algHom_of_not_dvd_finrank {p : ℕ} {K : Type*} [Field K]
    (hK : IsPClosed p K) (R : Type*) [CommRing R] [Algebra K R] [Module.Finite K R]
    (hR : ¬ p ∣ Module.finrank K R) : Nonempty (R →ₐ[K] K) := by
  classical
  have : IsArtinianRing R := isArtinian_of_tower K inferInstance
  obtain ⟨n, hn_bot : nilradical R ^ n = (⊥ : Ideal R)⟩ :=
    IsArtinianRing.isNilpotent_nilradical (R := R)
  let eK : R ≃ₐ[K] ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ n :=
    ((AlgEquiv.quotientBot R R).symm.trans ((Ideal.quotientEquivAlgOfEq R hn_bot.symm).trans
        (IsArtinianRing.quotNilradicalPowEquivPi R n))).restrictScalars K
  cases nonempty_fintype (MaximalSpectrum R)
  have hsum : Module.finrank K R =
      ∑ I : MaximalSpectrum R, Module.finrank K (R ⧸ I.asIdeal ^ n) :=
    eK.toLinearEquiv.finrank_eq.trans (Module.finrank_pi_fintype K)
  have ⟨I, hI_pow⟩ : ∃ I : MaximalSpectrum R, ¬ p ∣ Module.finrank K (R ⧸ I.asIdeal ^ n) := by
    by_contra! hall
    exact hR (hsum ▸ Finset.dvd_sum fun I _ ↦ hall I)
  have : I.asIdeal.IsMaximal := I.isMaximal
  have hI_res : ¬ p ∣ Module.finrank K (R ⧸ I.asIdeal) := fun hdvd ↦
    hI_pow (hdvd.trans (Ideal.IsMaximal.finrank_quotient_dvd_finrank_quotient_pow I.asIdeal n))
  have : FiniteDimensional K (R ⧸ I.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  obtain ⟨ψ⟩ := nonempty_algHom_quotient_maximal_of_not_dvd hK I.asIdeal hI_res
  exact ⟨ψ.comp (Ideal.Quotient.mkₐ K I.asIdeal)⟩

end Field

end PrimeToPAlgebras

section PClosure

/-- An intermediate field $M$ of $\Omega / E$ is contained in an intermediate field $F$ whenever
every element of a finite $E$-basis of $M$ lies in $F$. -/
theorem IntermediateField.le_of_forall_basis_mem {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
    {M F : IntermediateField E Ω} {ι : Type*} [Finite ι] (b : Module.Basis ι E M)
    (hb : ∀ i, (b i : Ω) ∈ F) : M ≤ F := fun x hx ↦ by
  cases nonempty_fintype ι
  have h1 : ((∑ i, b.repr ⟨x, hx⟩ i • b i : M) : Ω) = x :=
    congr_arg Subtype.val (b.sum_repr ⟨x, hx⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at h1
  refine h1 ▸ F.sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact F.mul_mem (F.algebraMap_mem _) (hb i)

namespace Field

/-- For prime $p$, if every $\alpha \in K^{\mathrm{sep}}$ with $p \nmid [K(\alpha) : K]$ lies in
$K$, then $K$ is separably $p$-closed. -/
theorem isSepPClosed_of_forall_adjoin_simple_not_dvd {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (hK : ∀ α : SeparableClosure K,
      ¬ p ∣ Module.finrank K K⟮α⟯ → α ∈ (⊥ : IntermediateField K (SeparableClosure K))) :
    IsSepPClosed p K := by
  intro N hN_fin hN_norm
  have : Algebra.IsSeparable K N :=
    Algebra.isSeparable_tower_bot_of_isSeparable K N (SeparableClosure K)
  have : IsGalois K N := ⟨⟩
  let P : Sylow p Gal(N/K) := Classical.arbitrary (Sylow p Gal(N/K))
  let F₀ : IntermediateField K N := IntermediateField.fixedField (P : Subgroup Gal(N/K))
  have : Algebra.IsSeparable K F₀ := Algebra.isSeparable_tower_bot_of_isSeparable K F₀ N
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K F₀
  let α : SeparableClosure K := ((β : N) : SeparableClosure K)
  have hfin_α : Module.finrank K K⟮α⟯ = (P : Subgroup Gal(N/K)).index := by
    have hmin : minpoly K α = minpoly K β :=
      minpoly.algHom_eq (N.val.comp F₀.val) (N.val.comp F₀.val).injective β
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin,
      ← adjoin.finrank (Algebra.IsIntegral.isIntegral β), hβ, IntermediateField.finrank_top',
      IntermediateField.finrank_eq_fixingSubgroup_index N F₀,
      IntermediateField.fixingSubgroup_fixedField]
  have hKα_bot : K⟮α⟯ = ⊥ :=
    eq_bot_iff.mpr (adjoin_simple_le_iff.mpr (hK α (hfin_α ▸ P.not_dvd_index)))
  have hP_top : (P : Subgroup Gal(N/K)) = ⊤ :=
    Subgroup.index_eq_one.mp (by rw [← hfin_α, hKα_bot, IntermediateField.finrank_bot])
  exact (P.isPGroup.of_equiv (MulEquiv.subgroupCongr hP_top)).of_equiv Subgroup.topEquiv

/-- For prime $p$, if every $\alpha \in \overline{K}$ with $p \nmid [K(\alpha) : K]$ lies in $K$,
then $K$ is $p$-closed. -/
theorem isPClosed_of_forall_adjoin_simple_not_dvd {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (hK : ∀ α : AlgebraicClosure K,
      ¬ p ∣ Module.finrank K K⟮α⟯ → α ∈ (⊥ : IntermediateField K (AlgebraicClosure K))) :
    IsPClosed p K := by
  have hsep : IsSepPClosed p K := by
    refine isSepPClosed_of_forall_adjoin_simple_not_dvd fun α hα ↦ ?_
    let j : SeparableClosure K →ₐ[K] AlgebraicClosure K :=
      IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)
    have hfin : Module.finrank K K⟮j α⟯ = Module.finrank K K⟮α⟯ := by
      rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (j α)), minpoly.algHom_eq j j.injective α,
        ← adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hK (j α) (hfin ▸ hα))
    exact IntermediateField.mem_bot.mpr ⟨c, j.injective (by simpa [j] using hc)⟩
  obtain ⟨q, hq_exp⟩ := ExpChar.exists K
  have := hq_exp
  rcases hq_exp with _ | ⟨hq_prime, _⟩
  · exact hsep.isPClosed_of_perfectField
  · by_cases hqp : q = p
    · subst hqp
      exact hsep.isPClosed_of_charP
    · have hsurj : Function.Surjective (frobenius K q) := fun a ↦ by
        have hdeg_ne : (X ^ q - C (algebraMap K (AlgebraicClosure K) a)).degree ≠ 0 := by
          rw [degree_X_pow_sub_C hq_prime.pos]
          exact Nat.cast_ne_zero.mpr hq_prime.ne_zero
        obtain ⟨α, hα_root⟩ :=
          IsAlgClosed.exists_root (X ^ q - C (algebraMap K (AlgebraicClosure K) a)) hdeg_ne
        have hα_pow : α ^ q = algebraMap K (AlgebraicClosure K) a := by
          simpa [IsRoot, sub_eq_zero] using hα_root
        have := (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem
          K (AlgebraicClosure K) q).mpr ⟨1, ⟨a, by simpa [pow_one] using hα_pow.symm⟩⟩
        have := adjoin.finiteDimensional (K := K) (Algebra.IsIntegral.isIntegral α)
        obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow (F := K) K⟮α⟯ q
        have hnot_dvd : ¬ p ∣ Module.finrank K K⟮α⟯ := hm ▸ fun hdvd ↦
          hqp ((hq_prime.eq_one_or_self_of_dvd p
            (Nat.Prime.dvd_of_dvd_pow Fact.out hdvd)).resolve_left
              (Nat.Prime.ne_one Fact.out)).symm
        obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp (hK α hnot_dvd)
        exact ⟨b, (algebraMap K (AlgebraicClosure K)).injective
          (by simpa [frobenius_def, map_pow, hb] using hα_pow)⟩
      have : PerfectRing K q := PerfectRing.ofSurjective K q hsurj
      have : PerfectField K := PerfectRing.toPerfectField K q
      exact hsep.isPClosed_of_perfectField

private lemma exists_maximal_primeToP {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] :
    ∃ L : IntermediateField E (AlgebraicClosure E), Maximal
      (fun F ↦ ∀ (M : IntermediateField E (AlgebraicClosure E)), M ≤ F →
        FiniteDimensional E M → ¬ p ∣ Module.finrank E M) L := by
  let Ω := AlgebraicClosure E
  let P : IntermediateField E Ω → Prop := fun F ↦
    ∀ (M : IntermediateField E Ω), M ≤ F → FiniteDimensional E M → ¬ p ∣ Module.finrank E M
  have hbot : P ⊥ := fun M hM _ ↦ by
    rw [le_antisymm hM bot_le, IntermediateField.finrank_bot]
    exact Nat.Prime.not_dvd_one Fact.out
  have hchain : ∀ c ⊆ {F : IntermediateField E Ω | P F}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {F : IntermediateField E Ω | P F}, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, fun M hM hfin ↦ ?_, fun z hz ↦ le_sSup hz⟩
    classical
    let b := Module.finBasis E M
    have hmem_c : ∀ i, ∃ F ∈ c, (b i : Ω) ∈ F := fun i ↦ by
      have hmem : (b i : Ω) ∈ (sSup c).toSubfield := hM (b i).property
      rw [sSup_toSubfield c ⟨y, hy⟩, Subfield.mem_sSup_of_directedOn
        (Set.Nonempty.image _ ⟨y, hy⟩) (hc.directedOn.mono_comp fun _ _ h ↦ h)] at hmem
      rcases hmem with ⟨_, ⟨F, hFc, rfl⟩, hbi⟩
      exact ⟨F, hFc, hbi⟩
    choose F hFc hbi using hmem_c
    have hfinset_ub : ∀ s : Finset (IntermediateField E Ω), (∀ z ∈ s, z ∈ c) →
        ∃ F₀ ∈ c, ∀ z ∈ s, z ≤ F₀ := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨y, hy, by simp⟩
      | insert a s _ ih =>
        obtain ⟨F₁, hF₁c, hF₁⟩ := ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)
        have hac : a ∈ c := hs a (Finset.mem_insert_self a s)
        rcases hc.total hac hF₁c with haF₁ | hF₁a
        · exact ⟨F₁, hF₁c, fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ haF₁) (hF₁ z)⟩
        · exact ⟨a, hac, fun z hz ↦
            (Finset.mem_insert.mp hz).elim le_of_eq fun hzs ↦ (hF₁ z hzs).trans hF₁a⟩
    obtain ⟨F₀, hF₀c, hF₀_ge⟩ := hfinset_ub (Finset.univ.image F) fun z hz ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hz; hi ▸ hFc i
    exact hcs hF₀c M (IntermediateField.le_of_forall_basis_mem b fun i ↦
      hF₀_ge (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i)) (hbi i)) hfin
  obtain ⟨L, -, hL⟩ := zorn_le_nonempty₀ {F : IntermediateField E Ω | P F} hchain ⊥ hbot
  exact ⟨L, hL⟩

private lemma mem_of_maximal_primeToP_of_not_dvd {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    {L : IntermediateField E (AlgebraicClosure E)}
    (hL : Maximal (fun F ↦ ∀ (M : IntermediateField E (AlgebraicClosure E)), M ≤ F →
        FiniteDimensional E M → ¬ p ∣ Module.finrank E M) L)
    {α : AlgebraicClosure E} (hα : ¬ p ∣ Module.finrank L L⟮α⟯) : α ∈ L := by
  classical
  let Ω := AlgebraicClosure E
  let Lα : IntermediateField E Ω := (L⟮α⟯).restrictScalars E
  have hL_le : L ≤ Lα := fun x hx ↦ L⟮α⟯.algebraMap_mem ⟨x, hx⟩
  have hLα_prop : ∀ M : IntermediateField E Ω, M ≤ Lα → FiniteDimensional E M →
      ¬ p ∣ Module.finrank E M := by
    intro M hM hfin
    let b := Module.finBasis E M
    have hb_mem : ∀ i, ∃ P : L[X], aeval α P = (b i : Ω) := fun i ↦ by
      have hi : (b i : Ω) ∈ L⟮α⟯.toSubalgebra := hM (b i).property
      rwa [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
        Algebra.adjoin_singleton_eq_range_aeval] at hi
    choose P hP using hb_mem
    let S₀ : Finset Ω := (minpoly L α).support.image fun n ↦ ((minpoly L α).coeff n : Ω)
    let S₁ : Finset Ω := Finset.univ.biUnion fun i ↦
      (P i).support.image fun n ↦ ((P i).coeff n : Ω)
    let E₁ : IntermediateField E Ω := IntermediateField.adjoin E ((S₀ ∪ S₁ : Finset Ω) : Set Ω)
    have hE₁_le : E₁ ≤ L := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx0 | hx1
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx0; exact ((minpoly L α).coeff n).property
      · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hxi; exact ((P i).coeff n).property
    have : FiniteDimensional E E₁ :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    have hE₁_not_dvd : ¬ p ∣ Module.finrank E E₁ := hL.prop E₁ hE₁_le inferInstance
    let _ : Algebra E₁ L := (IntermediateField.inclusion hE₁_le).toRingHom.toAlgebra
    have : IsScalarTower E₁ L Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hlifts : minpoly L α ∈ lifts (algebraMap E₁ L) := (lifts_iff_coeff_lifts _).mpr fun n ↦ by
      by_cases hn : n ∈ (minpoly L α).support
      · exact ⟨⟨((minpoly L α).coeff n : Ω), IntermediateField.subset_adjoin E _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))⟩, rfl⟩
      · exact ⟨0, by simpa using (notMem_support_iff.mp hn).symm⟩
    have hdeg_eq : Module.finrank E₁ E₁⟮α⟯ = Module.finrank L L⟮α⟯ :=
      IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts hlifts
    let E₁α : IntermediateField E Ω := (E₁⟮α⟯).restrictScalars E
    have hM_le_E₁α : M ≤ E₁α := IntermediateField.le_of_forall_basis_mem b fun i ↦ by
      rw [IntermediateField.mem_restrictScalars, ← hP i, aeval_eq_sum_range]
      refine E₁⟮α⟯.sum_mem fun n _ ↦ ?_
      by_cases hn0 : (P i).coeff n = 0
      · simp [hn0]
      · rw [Algebra.smul_def]
        have hcE₁ : (((P i).coeff n : L) : Ω) ∈ E₁ :=
          IntermediateField.subset_adjoin E _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_image_of_mem _ (mem_support_iff.mpr hn0)⟩))
        exact E₁⟮α⟯.mul_mem (E₁⟮α⟯.algebraMap_mem ⟨_, hcE₁⟩)
          (pow_mem (mem_adjoin_simple_self E₁ α) n)
    have := adjoin.finiteDimensional (K := E₁) (Algebra.IsIntegral.isIntegral α)
    have : FiniteDimensional E E₁α := FiniteDimensional.trans E E₁ E₁⟮α⟯
    have hfin_E₁α : Module.finrank E E₁α = Module.finrank E E₁ * Module.finrank L L⟮α⟯ := by
      change Module.finrank E E₁⟮α⟯ = _
      rw [← Module.finrank_mul_finrank E E₁ E₁⟮α⟯, hdeg_eq]
    have hnot_dvd_E₁α : ¬ p ∣ Module.finrank E E₁α := hfin_E₁α ▸ fun hdvd ↦
      ((Nat.Prime.dvd_mul Fact.out).mp hdvd).elim hE₁_not_dvd hα
    have hdvd_M : Module.finrank E M ∣ Module.finrank E E₁α := by
      rw [← (IntermediateField.restrictAlgEquiv hM_le_E₁α).symm.toLinearEquiv.finrank_eq,
        ← Module.finrank_mul_finrank E (IntermediateField.restrict hM_le_E₁α) E₁α]
      exact dvd_mul_right _ _
    exact fun hpM ↦ hnot_dvd_E₁α (hpM.trans hdvd_M)
  exact hL.eq_of_ge hLα_prop hL_le ▸ mem_adjoin_simple_self L α

/-- For every field $E$ and prime $p$, there exists a $p$-closed intermediate field $L$ of
$\overline{E} / E$ with $p \nmid [M : E]$ for every finite intermediate field $M$ of $L / E$. -/
theorem exists_isPClosed_intermediateField (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] :
    ∃ L : IntermediateField E (AlgebraicClosure E), IsPClosed p L ∧
        ∀ M : IntermediateField E L, FiniteDimensional E M → ¬ p ∣ Module.finrank E M := by
  obtain ⟨L, hL⟩ := exists_maximal_primeToP (p := p) (E := E)
  refine ⟨L, isPClosed_of_forall_adjoin_simple_not_dvd fun α hα ↦ ?_, fun M hM_fin ↦ ?_⟩
  · let ιL : AlgebraicClosure L →ₐ[L] AlgebraicClosure E := IsAlgClosed.lift
    have hfin : Module.finrank L L⟮ιL α⟯ = Module.finrank L L⟮α⟯ := by
      rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (ιL α)),
        minpoly.algHom_eq ιL ιL.injective α, ← adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    have hmem : ιL α ∈ L := mem_of_maximal_primeToP_of_not_dvd hL (hfin ▸ hα)
    exact IntermediateField.mem_bot.mpr ⟨⟨ιL α, hmem⟩, ιL.injective (ιL.commutes ⟨ιL α, hmem⟩)⟩
  · rw [(IntermediateField.liftAlgEquiv M).toLinearEquiv.finrank_eq]
    exact hL.prop (IntermediateField.lift M) (IntermediateField.lift_le M)
      (Module.Finite.equiv (IntermediateField.liftAlgEquiv M).toLinearEquiv)

/-- A chosen *$p$-closure* of a field $E$ inside `AlgebraicClosure E`, for a prime $p$. -/
noncomputable def pClosure (p : ℕ) (E : Type*) [Field E] [Fact p.Prime] :
    IntermediateField E (AlgebraicClosure E) :=
  (exists_isPClosed_intermediateField p E).choose

/-- Definition unfolding lemma for `Field.pClosure`. -/
theorem pClosure_def (p : ℕ) (E : Type*) [Field E] [Fact p.Prime] :
    pClosure p E = (exists_isPClosed_intermediateField p E).choose := rfl

/-- The $p$-closure `Field.pClosure p E` of a field $E$ is $p$-closed. -/
theorem isPClosed_pClosure (p : ℕ) (E : Type*) [Field E] [Fact p.Prime] :
    IsPClosed p (pClosure p E) :=
  (exists_isPClosed_intermediateField p E).choose_spec.1

/-- The $p$-closure `Field.pClosure p E` is algebraic over $E$. -/
theorem isAlgebraic_pClosure (p : ℕ) (E : Type*) [Field E] [Fact p.Prime] :
    Algebra.IsAlgebraic E (pClosure p E) := inferInstance

/-- Every finite intermediate field $M$ of `Field.pClosure p E` over $E$ has $p \nmid [M : E]$. -/
theorem not_dvd_finrank_of_le_pClosure (p : ℕ) {E : Type*} [Field E] [Fact p.Prime]
    (M : IntermediateField E (pClosure p E)) [hM : FiniteDimensional E M] :
    ¬ p ∣ Module.finrank E M := by
  delta pClosure at M hM
  exact (exists_isPClosed_intermediateField p E).choose_spec.2 M hM

/-- Every finite intermediate field $M$ of `Field.pClosure p E` has degree coprime to $p$. -/
theorem coprime_finrank_pClosure (p : ℕ) {E : Type*} [Field E] [Fact p.Prime]
    (M : IntermediateField E (pClosure p E)) [FiniteDimensional E M] :
    p.Coprime (Module.finrank E M) :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (not_dvd_finrank_of_le_pClosure p M)

end Field

end PClosure

end
