module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SylowMetacyclic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.FieldTheory.Galois.FiberProduct

import Mathlib.Algebra.Group.Shrink
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Permanence and Inductive Realization Infrastructure for Sonn's Proof

This module develops the field-theoretic permanence lemmas and the canonical inductive realization
predicates inside `IntermediateField ℚ (SeparableClosure ℚ)` bridging the steps of J. Sonn's proof
(*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983), 411–419):

1. **Universe reduction (`Type u → Type 0`)**:
   `isBrauerAdmissibleGroup_rat_of_type_zero` transports Sonn's rational solvable admissibility
   criterion across arbitrary universes via `Shrink.{0}`.
2. **Quotient permanence of Schacher's double-place criterion**:
   `isBrauerAdmissibleExtension_fixedField_normal` proves that every normal fixed subfield of a
   Brauer-admissible Galois extension of number fields remains Brauer-admissible, yielding quotient
   closure `isBrauerAdmissibleGroup_of_surjective` for admissible groups over number fields.
3. **Canonical inductive realization predicates inside `IntermediateField ℚ (SeparableClosure ℚ)`**:
   `IsUnramifiedAtPrime`, `IsTotallyReal`, `HasDoubleSylowPlace`, and `HasDoubleSylowPlaces`, with
   global admissibility bridges (`isBrauerAdmissibleExtension_of_hasDoubleSylowPlaces`,
   `isBrauerAdmissibleGroup_of_hasDoubleSylowPlaces`) and upward/downward subfield permanence
   (`hasDoubleSylowPlace_of_le_of_factorization_eq`, `hasDoubleSylowPlace_of_le`,
   `hasDoubleSylowPlaces_of_le`, `isUnramifiedAtPrime_of_le`, `isTotallyReal_of_le`).
4. **Coprime fiber-product compositum permanence**:
   intersection collapse (`inf_eq_of_coprime_finrank`, `inf_eq_of_coprime_relfinrank`), compositum
   finiteness, Galoisness, and degree formula (`finiteDimensional_sup`, `isGalois_sup`,
   `finrank_sup_mul_finrank_eq_of_inf_eq`, `finrank_sup_mul_finrank_eq_of_coprime`), canonical
   Galois fiber-product isomorphism (`galSupEquivFiberProd`), and preservation of unramifiedness,
   total reality, and double Sylow places (`isUnramifiedAtPrime_sup`, `isTotallyReal_sup`,
   `hasDoubleSylowPlace_sup_left`, `hasDoubleSylowPlace_sup_right`).
5. **Quotient-preserving Galois subfield extraction**:
   `exists_subfield_of_surjective` extracts the exact quotient subfield `L_Q ≤ L` inside
   `IntermediateField ℚ (SeparableClosure ℚ)` along any surjective homomorphism `π : G →* Q`,
   preserving `HasDoubleSylowPlaces`, `IsUnramifiedAtPrime`, and `IsTotallyReal`.
6. **Disjointness from prime-power cyclotomic extensions**:
   `inf_cyclotomic_eq_bot_of_isUnramifiedAtPrime` wraps
   `IsCyclotomicExtension.inf_eq_bot_prime_pow_of_unramified` for `adjoin ℚ {b | b ^ (p ^ m) = 1}`,
   yielding the direct-product Galois isomorphism `galSupCyclotomicEquivProd`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.isBrauerAdmissibleGroup_rat_of_type_zero`
- `TauCeti.Algebra.SchacherSonnProof.isBrauerAdmissibleExtension_fixedField_normal`,
  `TauCeti.Algebra.SchacherSonnProof.isBrauerAdmissibleGroup_of_surjective`
- `TauCeti.Algebra.SchacherSonnProof.IsUnramifiedAtPrime`,
  `TauCeti.Algebra.SchacherSonnProof.IsTotallyReal`,
  `TauCeti.Algebra.SchacherSonnProof.HasDoubleSylowPlace`,
  `TauCeti.Algebra.SchacherSonnProof.HasDoubleSylowPlaces`,
  `TauCeti.Algebra.SchacherSonnProof.isBrauerAdmissibleExtension_of_hasDoubleSylowPlaces`,
  `TauCeti.Algebra.SchacherSonnProof.isBrauerAdmissibleGroup_of_hasDoubleSylowPlaces`,
  `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlace_of_le_of_factorization_eq`,
  `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlace_of_le`,
  `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlaces_of_le`,
  `TauCeti.Algebra.SchacherSonnProof.isUnramifiedAtPrime_of_le`,
  `TauCeti.Algebra.SchacherSonnProof.isTotallyReal_of_le`
- `TauCeti.Algebra.SchacherSonnProof.inf_eq_of_coprime_finrank`,
  `TauCeti.Algebra.SchacherSonnProof.inf_eq_of_coprime_relfinrank`,
  `TauCeti.Algebra.SchacherSonnProof.finiteDimensional_sup`,
  `TauCeti.Algebra.SchacherSonnProof.isGalois_sup`,
  `TauCeti.Algebra.SchacherSonnProof.galFiberProdSubgroup`,
  `TauCeti.Algebra.SchacherSonnProof.galSupEquivFiberProd`,
  `TauCeti.Algebra.SchacherSonnProof.finrank_sup_mul_finrank_eq_of_inf_eq`,
  `TauCeti.Algebra.SchacherSonnProof.finrank_sup_mul_finrank_eq_of_coprime`,
  `TauCeti.Algebra.SchacherSonnProof.isUnramifiedAtPrime_sup`,
  `TauCeti.Algebra.SchacherSonnProof.isTotallyReal_sup`,
  `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlace_sup_left`,
  `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlace_sup_right`
- `TauCeti.Algebra.SchacherSonnProof.exists_subfield_of_surjective`
- `TauCeti.Algebra.SchacherSonnProof.inf_cyclotomic_eq_bot_of_isUnramifiedAtPrime`,
  `TauCeti.Algebra.SchacherSonnProof.galSupCyclotomicEquivProd`
-/

public section

open IntermediateField IsDedekindDomain Module
open scoped NumberField AdicCompletionExtension

namespace TauCeti.Algebra.SchacherSonnProof

universe u v

/-! ### 1. Universe reduction (`Type u → Type 0`) -/

/-- **Universe reduction for Sonn's rational admissibility theorem**: if every finite solvable
group in `Type 0` with metacyclic Sylow subgroups is `ℚ`-admissible, then every finite solvable
group in `Type u` with metacyclic Sylow subgroups is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_of_type_zero
    (h₀ : ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
      [Group.HasMetacyclicSylowSubgroups G], IsBrauerAdmissibleGroup ℚ G)
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    [Group.HasMetacyclicSylowSubgroups G] :
    IsBrauerAdmissibleGroup ℚ G := by
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  have _ : Finite (Shrink.{0} G) := Finite.of_equiv G e.symm.toEquiv
  have _ : Group.IsSolvable (Shrink.{0} G) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have _ : Group.HasMetacyclicSylowSubgroups (Shrink.{0} G) :=
    Group.HasMetacyclicSylowSubgroups.of_mulEquiv e.symm
  exact IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv (hG := h₀ (Shrink.{0} G))
    (RingEquiv.refl ℚ) e

/-! ### 2. Quotient permanence of Schacher's double-place criterion -/

private lemma prime_pow_factorization_dvd_adicCompletion_of_above
    {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field L] [NumberField L] [_root_.Algebra K F] [_root_.Algebra K L] [_root_.Algebra F L]
    [IsScalarTower K F L] [IsScalarTower (𝓞 K) (𝓞 F) (𝓞 L)] [IsGalois F L]
    {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hv : ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
      p ^ (finrank K L).factorization p ∣ finrank (v.adicCompletion K) (w.adicCompletion L))
    (u : HeightOneSpectrum (𝓞 F)) [u.asIdeal.LiesOver v.asIdeal] :
    p ^ (finrank K F).factorization p ∣ finrank (v.adicCompletion K) (u.adicCompletion F) := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) u
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  have _ : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w.asIdeal u.asIdeal v.asIdeal
  have _ : IsScalarTower (v.adicCompletion K) (u.adicCompletion F) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [v.algebraMap_eq_completionAlgHom u, u.algebraMap_eq_completionAlgHom w,
        v.algebraMap_eq_completionAlgHom w, ← v.completionAlgHom_comp u w]
      rfl
  have htop_dvd : finrank (u.adicCompletion F) (w.adicCompletion L) ∣ finrank F L := by
    rw [← u.card_stabilizer_eq_finrank_adicCompletion w, ← IsGalois.card_aut_eq_finrank F L]
    exact Subgroup.card_subgroup_dvd_card _
  have hKF : finrank K F ≠ 0 := finrank_pos.ne'
  have hFL : finrank F L ≠ 0 := finrank_pos.ne'
  have hKu : finrank (v.adicCompletion K) (u.adicCompletion F) ≠ 0 := finrank_pos.ne'
  have huw : finrank (u.adicCompletion F) (w.adicCompletion L) ≠ 0 := finrank_pos.ne'
  have hvw : finrank (v.adicCompletion K) (w.adicCompletion L) ≠ 0 := finrank_pos.ne'
  rw [hp.pow_dvd_iff_le_factorization hKu]
  have h1 := (hp.pow_dvd_iff_le_factorization hvw).mp (hv w)
  have h2 := (Nat.factorization_le_iff_dvd huw hFL).mpr htop_dvd p
  have hgf : (finrank K L).factorization p =
      (finrank K F).factorization p + (finrank F L).factorization p := by
    rw [← finrank_mul_finrank K F L, Nat.factorization_mul hKF hFL, add_apply]
  have hlf : (finrank (v.adicCompletion K) (w.adicCompletion L)).factorization p =
      (finrank (v.adicCompletion K) (u.adicCompletion F)).factorization p +
        (finrank (u.adicCompletion F) (w.adicCompletion L)).factorization p := by
    rw [← finrank_mul_finrank (v.adicCompletion K) (u.adicCompletion F) (w.adicCompletion L),
      Nat.factorization_mul hKu huw, add_apply]
  omega

/-- **Quotient permanence of Brauer-admissible extensions**: if `L/K` is a Brauer-admissible
Galois extension of number fields and `N` is a normal subgroup of `L ≃ₐ[K] L`, then the fixed
field `IntermediateField.fixedField N` is Brauer-admissible over `K`. -/
theorem isBrauerAdmissibleExtension_fixedField_normal
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra K L] [IsGalois K L] [hL : IsBrauerAdmissibleExtension K L]
    (N : Subgroup (L ≃ₐ[K] L)) [N.Normal] :
    IsBrauerAdmissibleExtension K (IntermediateField.fixedField N) := by
  let F := IntermediateField.fixedField N
  have _ : NumberField F := NumberField.of_tower ℚ L F
  have _ : IsGalois K F := inferInstance
  have _ : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
  rw [isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver K F]
  intro p hp hpF
  have hpL : p ∣ finrank K L := by
    rw [← finrank_mul_finrank K F L]
    exact dvd_mul_of_dvd_left hpF _
  obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ :=
    (isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver K L).mp hL p hp hpL
  exact ⟨v₁, v₂, hne,
    fun u₁ _ ↦ prime_pow_factorization_dvd_adicCompletion_of_above hp v₁ hv₁ u₁,
    fun u₂ _ ↦ prime_pow_factorization_dvd_adicCompletion_of_above hp v₂ hv₂ u₂⟩

/-- **Quotient permanence of global admissible groups**: over a number field `K`, if `G` is
`K`-admissible and `f : G →* H` is surjective, then `H` is `K`-admissible. -/
theorem isBrauerAdmissibleGroup_of_surjective
    {K : Type} [Field K] [NumberField K] {G : Type u} {H : Type v} [Group G] [Group H]
    [hG : IsBrauerAdmissibleGroup K G] (f : G →* H) (hf : Function.Surjective f) :
    IsBrauerAdmissibleGroup K H := by
  obtain ⟨L, hLf, hLa, hL, ⟨eG⟩⟩ := hG.exists_extension
  let _ := hLf; let _ := hLa
  have _ : FiniteDimensional K L := hL.finiteDimensional
  have _ : IsGalois K L := hL.isGalois
  have _ : NumberField L := NumberField.of_module_finite K L
  let φ : (L ≃ₐ[K] L) →* H := f.comp eG.toMonoidHom
  let N : Subgroup (L ≃ₐ[K] L) := φ.ker
  have _ : N.Normal := φ.normal_ker
  have hF : IsBrauerAdmissibleExtension K (IntermediateField.fixedField N) :=
    isBrauerAdmissibleExtension_fixedField_normal K L N
  let eGal : (IntermediateField.fixedField N ≃ₐ[K] IntermediateField.fixedField N) ≃* H :=
    (IsGalois.normalAutEquivQuotient N).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ (hf.comp eG.surjective))
  exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension (hL := hF) eGal

/-! ### 3. Inductive realization predicates in `IntermediateField ℚ (SeparableClosure ℚ)` -/

/-- A finite subextension `L` of `SeparableClosure ℚ / ℚ` is **unramified at `p`** if the rational
prime ideal `(p)` of `ℤ` is unramified in `𝓞 L`. -/
def IsUnramifiedAtPrime (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L]
    (p : ℕ) : Prop :=
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  _root_.Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})

@[simp, grind =]
theorem isUnramifiedAtPrime_iff (L : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ L] (p : ℕ) :
    IsUnramifiedAtPrime L p ↔
      (let _ : NumberField L := NumberField.of_module_finite ℚ L
       _root_.Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})) :=
  Iff.rfl

/-- A finite subextension `L` of `SeparableClosure ℚ / ℚ` is **totally real** if every infinite
place of `L` is real. -/
def IsTotallyReal (L : IntermediateField ℚ (SeparableClosure ℚ)) : Prop :=
  ∀ v : _root_.NumberField.InfinitePlace L, v.IsReal

@[simp, grind =]
theorem isTotallyReal_iff (L : IntermediateField ℚ (SeparableClosure ℚ)) :
    IsTotallyReal L ↔ ∀ v : _root_.NumberField.InfinitePlace L, v.IsReal :=
  Iff.rfl

/-- Equivalence between `SchacherSonnProof.IsTotallyReal` and Mathlib's
`NumberField.IsTotallyReal`. -/
theorem isTotallyReal_iff_numberField (L : IntermediateField ℚ (SeparableClosure ℚ)) :
    IsTotallyReal L ↔ _root_.NumberField.IsTotallyReal L :=
  (_root_.NumberField.isTotallyReal_iff (K := L)).symm

/-- A finite subextension `L` of `SeparableClosure ℚ / ℚ` satisfies **Schacher's double Sylow
place condition at `p`** if there exist two distinct finite places `v₁ ≠ v₂` of `ℚ` such that
`p ^ ([L : ℚ].factorization p)` divides `[L_w : ℚ_{vᵢ}]` at all primes `w` of `𝓞 L` above `vᵢ`
(`i = 1, 2`). -/
def HasDoubleSylowPlace (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L]
    (p : ℕ) : Prop :=
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  ∃ v₁ v₂ : HeightOneSpectrum (𝓞 ℚ), v₁ ≠ v₂ ∧
    (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
      p ^ (Module.finrank ℚ L).factorization p ∣
        Module.finrank (v₁.adicCompletion ℚ) (w₁.adicCompletion L)) ∧
    (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
      p ^ (Module.finrank ℚ L).factorization p ∣
        Module.finrank (v₂.adicCompletion ℚ) (w₂.adicCompletion L))

@[simp, grind =]
theorem hasDoubleSylowPlace_iff (L : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ L] (p : ℕ) :
    HasDoubleSylowPlace L p ↔
      (let _ : NumberField L := NumberField.of_module_finite ℚ L
       ∃ v₁ v₂ : HeightOneSpectrum (𝓞 ℚ), v₁ ≠ v₂ ∧
         (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
           p ^ (Module.finrank ℚ L).factorization p ∣
             Module.finrank (v₁.adicCompletion ℚ) (w₁.adicCompletion L)) ∧
         (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
           p ^ (Module.finrank ℚ L).factorization p ∣
             Module.finrank (v₂.adicCompletion ℚ) (w₂.adicCompletion L))) :=
  Iff.rfl

/-- A finite subextension `L` of `SeparableClosure ℚ / ℚ` satisfies **Schacher's double Sylow
places condition** if `HasDoubleSylowPlace L p` holds for every prime divisor `p ∣ [L : ℚ]`. -/
def HasDoubleSylowPlaces (L : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ L] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L → HasDoubleSylowPlace L p

@[simp, grind =]
theorem hasDoubleSylowPlaces_iff (L : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ L] :
    HasDoubleSylowPlaces L ↔
      ∀ p : ℕ, p.Prime → p ∣ Module.finrank ℚ L → HasDoubleSylowPlace L p :=
  Iff.rfl

/-- Any finite Galois subextension `L` of `SeparableClosure ℚ / ℚ` satisfying
`HasDoubleSylowPlaces L` is a Brauer-admissible extension of `ℚ`. -/
theorem isBrauerAdmissibleExtension_of_hasDoubleSylowPlaces
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (h : HasDoubleSylowPlaces L) :
    IsBrauerAdmissibleExtension ℚ L := by
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  exact (isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver ℚ L).mpr h

/-- Any group `G` isomorphic to `L ≃ₐ[ℚ] L` for a finite Galois subextension `L` satisfying
`HasDoubleSylowPlaces L` is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_of_hasDoubleSylowPlaces
    {L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {G : Type u} [Group G] (e : G ≃* (L ≃ₐ[ℚ] L)) (h : HasDoubleSylowPlaces L) :
    IsBrauerAdmissibleGroup ℚ G :=
  IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension
    (hL := isBrauerAdmissibleExtension_of_hasDoubleSylowPlaces L h) e.symm

private lemma dvd_finrank_adicCompletion_tower_of_dvd_bot
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    [IsScalarTower ℚ K L] [IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L)]
    {m : ℕ} (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ∀ (u : HeightOneSpectrum (𝓞 K)) [u.asIdeal.LiesOver v.asIdeal],
      m ∣ finrank (v.adicCompletion ℚ) (u.adicCompletion K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    m ∣ finrank (v.adicCompletion ℚ) (w.adicCompletion L) := by
  let u : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have _ : u.asIdeal.LiesOver v.asIdeal := ⟨by
    change v.asIdeal = (w.asIdeal.under (𝓞 K)).under (𝓞 ℚ)
    rw [Ideal.under_under]
    exact Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)⟩
  have _ : IsScalarTower (v.adicCompletion ℚ) (u.adicCompletion K) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [v.algebraMap_eq_completionAlgHom u, u.algebraMap_eq_completionAlgHom w,
        v.algebraMap_eq_completionAlgHom w, ← v.completionAlgHom_comp u w]
      rfl
  rw [← finrank_mul_finrank (v.adicCompletion ℚ) (u.adicCompletion K) (w.adicCompletion L)]
  exact dvd_mul_of_dvd_left (hv u) _

/-- **Upward Sylow-place persistence under unchanged `p`-valuation**: if `K ≤ L` are finite
subextensions of `SeparableClosure ℚ / ℚ` with `(finrank ℚ K).factorization p =
(finrank ℚ L).factorization p`, then `HasDoubleSylowPlace K p` implies `HasDoubleSylowPlace L p`. -/
theorem hasDoubleSylowPlace_of_le_of_factorization_eq
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] (hle : K ≤ L) {p : ℕ} (hK : HasDoubleSylowPlace K p)
    (hfac : (Module.finrank ℚ K).factorization p = (Module.finrank ℚ L).factorization p) :
    HasDoubleSylowPlace L p := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
  obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := hK
  refine ⟨v₁, v₂, hne, fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩ <;> rw [← hfac]
  · exact dvd_finrank_adicCompletion_tower_of_dvd_bot v₁ hv₁ w₁
  · exact dvd_finrank_adicCompletion_tower_of_dvd_bot v₂ hv₂ w₂

/-- **Downward Sylow-place descent to normal subfields**: if `K ≤ L` are finite Galois
subextensions of `SeparableClosure ℚ / ℚ`, then `HasDoubleSylowPlace L p` implies
`HasDoubleSylowPlace K p`. -/
theorem hasDoubleSylowPlace_of_le
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (hle : K ≤ L) {p : ℕ}
    (hL : HasDoubleSylowPlace L p) :
    HasDoubleSylowPlace K p := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  by_cases hp : p.Prime
  · let _ : _root_.Algebra K L := (IntermediateField.inclusion hle).toAlgebra
    have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
    have _ : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
    obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := hL
    exact ⟨v₁, v₂, hne,
      fun u₁ _ ↦ prime_pow_factorization_dvd_adicCompletion_of_above hp v₁ hv₁ u₁,
      fun u₂ _ ↦ prime_pow_factorization_dvd_adicCompletion_of_above hp v₂ hv₂ u₂⟩
  · obtain ⟨v₁, v₂, hne, -, -⟩ := hL
    have hfacK : (Module.finrank ℚ K).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_prime _ hp
    refine ⟨v₁, v₂, hne, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [hfacK]

/-- Downward descent of `HasDoubleSylowPlaces` to finite Galois subextensions. -/
theorem hasDoubleSylowPlaces_of_le
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (hle : K ≤ L) (hL : HasDoubleSylowPlaces L) :
    HasDoubleSylowPlaces K := fun p hp hpK ↦
  hasDoubleSylowPlace_of_le hle
    (hL p hp (hpK.trans (IntermediateField.finrank_dvd_of_le_right hle)))

/-- **Unramifiedness descends to subfields**: if `K ≤ L` are finite subextensions of
`SeparableClosure ℚ / ℚ` and `L` is unramified at `p`, then `K` is unramified at `p`. -/
theorem isUnramifiedAtPrime_of_le
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] (hle : K ≤ L) {p : ℕ} (hL : IsUnramifiedAtPrime L p) :
    IsUnramifiedAtPrime K p := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower (𝓞 K) (𝓞 K) (𝓞 L) := IsScalarTower.left (𝓞 K)
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun n ↦ by simp
  intro P _ _
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn
    (A := ℤ) (R := 𝓞 K) (S := 𝓞 L) hL P

/-- **Total reality descends to subfields**: if `K ≤ L` are finite subextensions of
`SeparableClosure ℚ / ℚ` and `L` is totally real, then `K` is totally real. -/
theorem isTotallyReal_of_le
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L] (hle : K ≤ L) (hL : IsTotallyReal L) :
    IsTotallyReal K := by
  rw [isTotallyReal_iff_numberField] at hL ⊢
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  exact _root_.NumberField.IsTotallyReal.of_algebra K L

/-! ### 4. Coprime fiber-product compositum permanence -/

section CoprimeCompositum

/-- **Intersection collapse for coprime extensions over a common base**: if `F ≤ L₁` and `F ≤ L₂`
are extensions in `IntermediateField ℚ (SeparableClosure ℚ)` (`FiniteDimensional ℚ L₁`) with
`Nat.Coprime (finrank ℚ L₁ / finrank ℚ F) (finrank ℚ L₂ / finrank ℚ F)`, then `L₁ ⊓ L₂ = F`. -/
theorem inf_eq_of_coprime_finrank
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁]
    (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂)
    (hcop : Nat.Coprime (Module.finrank ℚ L₁ / Module.finrank ℚ F)
      (Module.finrank ℚ L₂ / Module.finrank ℚ F)) :
    L₁ ⊓ L₂ = F := by
  have _ : FiniteDimensional ℚ F :=
    Module.Finite.of_injective (IntermediateField.inclusion hF₁).toLinearMap
      (IntermediateField.inclusion hF₁).injective
  have hle : F ≤ L₁ ⊓ L₂ := le_inf hF₁ hF₂
  have hposF : 0 < finrank ℚ F := finrank_pos
  rw [← IntermediateField.finrank_bot_mul_relfinrank hF₁, Nat.mul_div_right _ hposF,
    ← IntermediateField.finrank_bot_mul_relfinrank hF₂, Nat.mul_div_right _ hposF] at hcop
  have hdvd₁ : F.relfinrank (L₁ ⊓ L₂) ∣ F.relfinrank L₁ :=
    ⟨(L₁ ⊓ L₂).relfinrank L₁, (IntermediateField.relfinrank_mul_relfinrank hle inf_le_left).symm⟩
  have hdvd₂ : F.relfinrank (L₁ ⊓ L₂) ∣ F.relfinrank L₂ :=
    ⟨(L₁ ⊓ L₂).relfinrank L₂, (IntermediateField.relfinrank_mul_relfinrank hle inf_le_right).symm⟩
  have hrel_eq : F.relfinrank (L₁ ⊓ L₂) = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd₁ hdvd₂)
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp hrel_eq) hle

/-- Variant of `inf_eq_of_coprime_finrank` phrased via `IntermediateField.relfinrank`. -/
theorem inf_eq_of_coprime_relfinrank
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁]
    (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂) (hcop : Nat.Coprime (F.relfinrank L₁) (F.relfinrank L₂)) :
    L₁ ⊓ L₂ = F := by
  have _ : FiniteDimensional ℚ F :=
    Module.Finite.of_injective (IntermediateField.inclusion hF₁).toLinearMap
      (IntermediateField.inclusion hF₁).injective
  have hposF : 0 < finrank ℚ F := finrank_pos
  refine inf_eq_of_coprime_finrank hF₁ hF₂ ?_
  rwa [← IntermediateField.finrank_bot_mul_relfinrank hF₁, Nat.mul_div_right _ hposF,
    ← IntermediateField.finrank_bot_mul_relfinrank hF₂, Nat.mul_div_right _ hposF]

/-- Finite-dimensionality of the compositum `L₁ ⊔ L₂` of two finite extensions of `ℚ`. -/
theorem finiteDimensional_sup (L₁ L₂ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂] : FiniteDimensional ℚ ↥(L₁ ⊔ L₂) :=
  inferInstance

/-- Galoisness of the compositum `L₁ ⊔ L₂` of two finite Galois extensions of `ℚ`. -/
theorem isGalois_sup (L₁ L₂ : IntermediateField ℚ (SeparableClosure ℚ))
    [IsGalois ℚ L₁] [IsGalois ℚ L₂] : IsGalois ℚ ↥(L₁ ⊔ L₂) :=
  inferInstance

/-- The fiber-product subgroup of `(L₁ ≃ₐ[ℚ] L₁) × (L₂ ≃ₐ[ℚ] L₂)` consisting of pairs whose
restrictions to `F` coincide. -/
noncomputable def galFiberProdSubgroup
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [Normal ℚ F] (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂) :
    Subgroup ((L₁ ≃ₐ[ℚ] L₁) × (L₂ ≃ₐ[ℚ] L₂)) where
  carrier := { p | (IntermediateField.inclusion hF₁).restrictNormalHom p.1 =
    (IntermediateField.inclusion hF₂).restrictNormalHom p.2 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [Prod.fst_inv, Prod.snd_inv, map_inv, map_inv, ha]

@[simp, grind =]
theorem mem_galFiberProdSubgroup_iff
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [Normal ℚ F] (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂) (p : (L₁ ≃ₐ[ℚ] L₁) × (L₂ ≃ₐ[ℚ] L₂)) :
    p ∈ galFiberProdSubgroup hF₁ hF₂ ↔
      (IntermediateField.inclusion hF₁).restrictNormalHom p.1 =
        (IntermediateField.inclusion hF₂).restrictNormalHom p.2 :=
  Iff.rfl

/-- **Canonical Galois fiber-product isomorphism**: for finite Galois intermediate fields
`L₁, L₂, F` with `F ≤ L₁`, `F ≤ L₂`, and `L₁ ⊓ L₂ = F`, joint restriction induces a multiplicative
isomorphism from `Gal((L₁ ⊔ L₂)/ℚ)` onto `galFiberProdSubgroup hF₁ hF₂`. -/
@[expose] noncomputable def galSupEquivFiberProd
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    [IsGalois ℚ L₁] [IsGalois ℚ L₂] [Normal ℚ F]
    (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂) (hinf : L₁ ⊓ L₂ = F) :
    (↥(L₁ ⊔ L₂) ≃ₐ[ℚ] ↥(L₁ ⊔ L₂)) ≃* galFiberProdSubgroup hF₁ hF₂ := by
  have hrange : (IntermediateField.restrictNormalHomSupProd L₁ L₂).range =
      galFiberProdSubgroup hF₁ hF₂ := by
    ext ⟨σ, τ⟩
    rw [IntermediateField.mem_range_restrictNormalHomSupProd_iff L₁ L₂ σ τ,
      mem_galFiberProdSubgroup_iff]
    subst hinf
    rfl
  exact (MulEquiv.ofBijective (IntermediateField.restrictNormalHomSupProd L₁ L₂).rangeRestrict
    ⟨(IntermediateField.restrictNormalHomSupProd L₁ L₂).rangeRestrict_injective_iff.mpr
      (IntermediateField.restrictNormalHomSupProd_injective L₁ L₂),
     (IntermediateField.restrictNormalHomSupProd L₁ L₂).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr hrange)

@[simp]
theorem coe_galSupEquivFiberProd_apply
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    [IsGalois ℚ L₁] [IsGalois ℚ L₂] [Normal ℚ F]
    (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂) (hinf : L₁ ⊓ L₂ = F) (σ : ↥(L₁ ⊔ L₂) ≃ₐ[ℚ] ↥(L₁ ⊔ L₂)) :
    (galSupEquivFiberProd hF₁ hF₂ hinf σ : (L₁ ≃ₐ[ℚ] L₁) × (L₂ ≃ₐ[ℚ] L₂)) =
      IntermediateField.restrictNormalHomSupProd L₁ L₂ σ :=
  rfl

/-- **Degree product formula for Galois composita over their intersection**: if `L₁, L₂, F` are
finite Galois over `ℚ` with `F ≤ L₁`, `F ≤ L₂`, and `L₁ ⊓ L₂ = F`, then
`finrank ℚ (L₁ ⊔ L₂) * finrank ℚ F = finrank ℚ L₁ * finrank ℚ L₂`. -/
theorem finrank_sup_mul_finrank_eq_of_inf_eq
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    [IsGalois ℚ L₁] [IsGalois ℚ L₂] [IsGalois ℚ F]
    (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂) (hinf : L₁ ⊓ L₂ = F) :
    Module.finrank ℚ ↥(L₁ ⊔ L₂) * Module.finrank ℚ F =
      Module.finrank ℚ L₁ * Module.finrank ℚ L₂ := by
  have _ : FiniteDimensional ℚ F :=
    Module.Finite.of_injective (IntermediateField.inclusion hF₁).toLinearMap
      (IntermediateField.inclusion hF₁).injective
  let r₁ : (L₁ ≃ₐ[ℚ] L₁) →* (F ≃ₐ[ℚ] F) := (IntermediateField.inclusion hF₁).restrictNormalHom
  let r₂ : (L₂ ≃ₐ[ℚ] L₂) →* (F ≃ₐ[ℚ] F) := (IntermediateField.inclusion hF₂).restrictNormalHom
  have hr₁_surj : Function.Surjective r₁ :=
    AlgHom.restrictNormalHom_surjective (IntermediateField.inclusion hF₁)
  let s : (F ≃ₐ[ℚ] F) → (L₁ ≃ₐ[ℚ] L₁) := Function.surjInv hr₁_surj
  have hs (γ : F ≃ₐ[ℚ] F) : r₁ (s γ) = γ := Function.surjInv_eq hr₁_surj γ
  let eqv : ((L₁ ≃ₐ[ℚ] L₁) × (L₂ ≃ₐ[ℚ] L₂)) ≃ galFiberProdSubgroup hF₁ hF₂ × (F ≃ₐ[ℚ] F) :=
    { toFun := fun p ↦
        (⟨(p.1 * (s ((r₂ p.2)⁻¹ * r₁ p.1))⁻¹, p.2), by
          rw [mem_galFiberProdSubgroup_iff]
          change r₁ (p.1 * (s ((r₂ p.2)⁻¹ * r₁ p.1))⁻¹) = r₂ p.2
          rw [map_mul, map_inv, hs, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩,
         (r₂ p.2)⁻¹ * r₁ p.1)
      invFun := fun q ↦ (q.1.val.1 * s q.2, q.1.val.2)
      left_inv := fun p ↦ Prod.ext (inv_mul_cancel_right _ _) rfl
      right_inv := fun ⟨⟨⟨σ, τ⟩, hστ⟩, γ⟩ ↦ by
        have hEq : r₁ σ = r₂ τ := hστ
        have hγ : (r₂ τ)⁻¹ * r₁ (σ * s γ) = γ := by rw [map_mul, hs, hEq, inv_mul_cancel_left]
        refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) hγ
        dsimp only
        rw [hγ, mul_inv_cancel_right] }
  rw [← IsGalois.card_aut_eq_finrank ℚ ↥(L₁ ⊔ L₂), ← IsGalois.card_aut_eq_finrank ℚ F,
    ← IsGalois.card_aut_eq_finrank ℚ L₁, ← IsGalois.card_aut_eq_finrank ℚ L₂,
    Nat.card_congr (galSupEquivFiberProd hF₁ hF₂ hinf).toEquiv,
    ← Nat.card_prod, ← Nat.card_congr eqv, Nat.card_prod]

/-- **Degree product formula for coprime extensions over a common base**: if `L₁, L₂, F` are finite
Galois over `ℚ` with `F ≤ L₁`, `F ≤ L₂`, and coprime relative degrees over `F`, then
`finrank ℚ (L₁ ⊔ L₂) * finrank ℚ F = finrank ℚ L₁ * finrank ℚ L₂`. -/
theorem finrank_sup_mul_finrank_eq_of_coprime
    {L₁ L₂ F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂]
    [IsGalois ℚ L₁] [IsGalois ℚ L₂] [IsGalois ℚ F]
    (hF₁ : F ≤ L₁) (hF₂ : F ≤ L₂)
    (hcop : Nat.Coprime (Module.finrank ℚ L₁ / Module.finrank ℚ F)
      (Module.finrank ℚ L₂ / Module.finrank ℚ F)) :
    Module.finrank ℚ ↥(L₁ ⊔ L₂) * Module.finrank ℚ F =
      Module.finrank ℚ L₁ * Module.finrank ℚ L₂ :=
  finrank_sup_mul_finrank_eq_of_inf_eq hF₁ hF₂ (inf_eq_of_coprime_finrank hF₁ hF₂ hcop)

/-- **Unramifiedness in a compositum**: if `L₁` and `L₂` are finite over `ℚ` and both unramified
at `q`, then `L₁ ⊔ L₂` is unramified at `q`. -/
theorem isUnramifiedAtPrime_sup
    {L₁ L₂ : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂] {q : ℕ}
    (h₁ : IsUnramifiedAtPrime L₁ q) (h₂ : IsUnramifiedAtPrime L₂ q) :
    IsUnramifiedAtPrime (L₁ ⊔ L₂) q := by
  let _ : NumberField L₁ := NumberField.of_module_finite ℚ L₁
  let _ : NumberField L₂ := NumberField.of_module_finite ℚ L₂
  let _ : NumberField ↥(L₁ ⊔ L₂) := NumberField.of_module_finite ℚ ↥(L₁ ⊔ L₂)
  by_cases hq : q.Prime
  · have hmem₁ : q ∉ _root_.NumberField.ramifiedPrimes L₁ := by
      rw [_root_.NumberField.mem_ramifiedPrimes_iff, not_and, not_not]
      exact fun _ ↦ h₁
    have hmem₂ : q ∉ _root_.NumberField.ramifiedPrimes L₂ := by
      rw [_root_.NumberField.mem_ramifiedPrimes_iff, not_and, not_not]
      exact fun _ ↦ h₂
    let E : Bool → IntermediateField ℚ ↥(L₁ ⊔ L₂) := fun b ↦
      cond b (L₁.restrict le_sup_left) (L₂.restrict le_sup_right)
    have hsupE : (⨆ b, E b) = (⊤ : IntermediateField ℚ ↥(L₁ ⊔ L₂)) := by
      rw [iSup_bool_eq]
      dsimp only [E, Bool.cond_true, Bool.cond_false]
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
        IntermediateField.lift_restrict, IntermediateField.lift_top]
    have htop_eq := (IntermediateField.topEquiv (F := ℚ) (E := ↥(L₁ ⊔ L₂))).ramifiedPrimes_eq
    have hq_not_sup : q ∉ _root_.NumberField.ramifiedPrimes ↥(L₁ ⊔ L₂) := by
      rw [← htop_eq, ← hsupE, _root_.NumberField.ramifiedPrimes_iSup, Set.mem_iUnion]
      rintro ⟨b, hb⟩
      cases b
      · dsimp only [E, Bool.cond_false] at hb
        rw [← (IntermediateField.restrictAlgEquiv (le_sup_right : L₂ ≤ L₁ ⊔ L₂)).ramifiedPrimes_eq]
          at hb
        exact hmem₂ hb
      · dsimp only [E, Bool.cond_true] at hb
        rw [← (IntermediateField.restrictAlgEquiv (le_sup_left : L₁ ≤ L₁ ⊔ L₂)).ramifiedPrimes_eq]
          at hb
        exact hmem₁ hb
    rw [_root_.NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hq_not_sup
    exact hq_not_sup hq
  · rcases eq_or_ne q 0 with rfl | hq0
    · simpa using _root_.Algebra.isUnramifiedIn_bot (R := ℤ) (S := 𝓞 ↥(L₁ ⊔ L₂))
    · rcases eq_or_ne q 1 with rfl | hq1
      · intro P hP hPover
        have hover := hPover.over
        rw [show Ideal.span {((1 : ℕ) : ℤ)} = ⊤ by simp] at hover
        exact absurd hover.symm (hP.under ℤ).ne_top
      · intro P hP hPover
        have hpr : (Ideal.span {(q : ℤ)}).IsPrime := hPover.over ▸ hP.under ℤ
        have hqp : Prime (q : ℤ) :=
          (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq0)).mp hpr
        exact absurd (Nat.prime_iff_prime_int.mpr hqp) hq

/-- **Total reality in a compositum**: if `L₁` and `L₂` are both totally real, then `L₁ ⊔ L₂` is
totally real. -/
theorem isTotallyReal_sup
    {L₁ L₂ : IntermediateField ℚ (SeparableClosure ℚ)}
    (h₁ : IsTotallyReal L₁) (h₂ : IsTotallyReal L₂) :
    IsTotallyReal (L₁ ⊔ L₂) := by
  rw [isTotallyReal_iff_numberField] at h₁ h₂ ⊢
  have _ : _root_.Algebra.IsAlgebraic ℚ (SeparableClosure ℚ) := inferInstance
  have hS₁ : _root_.NumberField.IsTotallyReal L₁.toSubfield := h₁
  have hS₂ : _root_.NumberField.IsTotallyReal L₂.toSubfield := h₂
  have hle :
      (L₁ ⊔ L₂).toSubfield ≤ _root_.NumberField.maximalRealSubfield (SeparableClosure ℚ) := by
    rw [IntermediateField.sup_toSubfield]
    exact sup_le (_root_.NumberField.IsTotallyReal.le_maximalRealSubfield L₁.toSubfield)
      (_root_.NumberField.IsTotallyReal.le_maximalRealSubfield L₂.toSubfield)
  exact (_root_.NumberField.isTotallyReal_iff_le_maximalRealSubfield
    (E := (L₁ ⊔ L₂).toSubfield)).mpr hle

/-- **Left Sylow-place persistence into a compositum**: if `HasDoubleSylowPlace L₁ p` and
`(finrank ℚ L₁).factorization p = (finrank ℚ (L₁ ⊔ L₂)).factorization p`, then
`HasDoubleSylowPlace (L₁ ⊔ L₂) p`. -/
theorem hasDoubleSylowPlace_sup_left
    {L₁ L₂ : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂] {p : ℕ}
    (h₁ : HasDoubleSylowPlace L₁ p)
    (hfac : (Module.finrank ℚ L₁).factorization p =
      (Module.finrank ℚ ↥(L₁ ⊔ L₂)).factorization p) :
    HasDoubleSylowPlace (L₁ ⊔ L₂) p :=
  hasDoubleSylowPlace_of_le_of_factorization_eq le_sup_left h₁ hfac

/-- **Right Sylow-place persistence into a compositum**: if `HasDoubleSylowPlace L₂ p` and
`(finrank ℚ L₂).factorization p = (finrank ℚ (L₁ ⊔ L₂)).factorization p`, then
`HasDoubleSylowPlace (L₁ ⊔ L₂) p`. -/
theorem hasDoubleSylowPlace_sup_right
    {L₁ L₂ : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ L₁] [FiniteDimensional ℚ L₂] {p : ℕ}
    (h₂ : HasDoubleSylowPlace L₂ p)
    (hfac : (Module.finrank ℚ L₂).factorization p =
      (Module.finrank ℚ ↥(L₁ ⊔ L₂)).factorization p) :
    HasDoubleSylowPlace (L₁ ⊔ L₂) p :=
  hasDoubleSylowPlace_of_le_of_factorization_eq le_sup_right h₂ hfac

end CoprimeCompositum

/-! ### 5. Quotient-preserving Galois subfield extraction -/

private lemma restrictNormalHom_lift_eq
    {L : IntermediateField ℚ (SeparableClosure ℚ)}
    (F : IntermediateField ℚ L) [Normal ℚ F] [Normal ℚ (IntermediateField.lift F)]
    (σ : L ≃ₐ[ℚ] L) :
    (IntermediateField.liftAlgEquiv F).autCongr ((AlgEquiv.restrictNormalHom F) σ) =
      (IntermediateField.inclusion (IntermediateField.lift_le F)).restrictNormalHom σ := by
  let eqFL : F ≃ₐ[ℚ] IntermediateField.lift F := IntermediateField.liftAlgEquiv F
  symm
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  have hcomm := AlgEquiv.restrictNormal_commutes σ F (eqFL.symm x)
  have hinc (y : IntermediateField.lift F) :
      IntermediateField.inclusion (IntermediateField.lift_le F) y = F.val (eqFL.symm y) := by
    apply Subtype.ext
    change (y : SeparableClosure ℚ) = ((eqFL.symm y : F) : SeparableClosure ℚ)
    exact (congrArg Subtype.val (eqFL.apply_symm_apply y)).symm
  have hval : (algebraMap F L (eqFL.symm x) : L) = F.val (eqFL.symm x) := rfl
  have hval' : (algebraMap F L ((σ.restrictNormal F) (eqFL.symm x)) : L) =
      F.val ((σ.restrictNormal F) (eqFL.symm x)) := rfl
  rw [hval, hval'] at hcomm
  rw [hinc x, ← hcomm, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    hinc, eqFL.symm_apply_apply, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]

/-- **Quotient-preserving Galois subfield extraction**: given a finite Galois extension
`L : IntermediateField ℚ (SeparableClosure ℚ)`, a Galois group identification
`e : G ≃* (L ≃ₐ[ℚ] L)`, and a surjective homomorphism `π : G →* Q`, there exists a finite Galois
subfield `L_Q ≤ L` inside `IntermediateField ℚ (SeparableClosure ℚ)` together with an isomorphism
`e_Q : Q ≃* (L_Q ≃ₐ[ℚ] L_Q)` intertwining `π` with Galois restriction and inheriting
`HasDoubleSylowPlaces`, `IsUnramifiedAtPrime`, and `IsTotallyReal` from `L`. -/
theorem exists_subfield_of_surjective
    {L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {G : Type u} {Q : Type v} [Group G] [Group Q]
    (e : G ≃* (L ≃ₐ[ℚ] L)) (π : G →* Q) (hπ : Function.Surjective π) :
    ∃ (L_Q : IntermediateField ℚ (SeparableClosure ℚ)) (hle : L_Q ≤ L)
      (_ : FiniteDimensional ℚ L_Q) (_ : IsGalois ℚ L_Q)
      (e_Q : Q ≃* (L_Q ≃ₐ[ℚ] L_Q)),
      (∀ g : G, e_Q (π g) = (IntermediateField.inclusion hle).restrictNormalHom (e g)) ∧
      (HasDoubleSylowPlaces L → HasDoubleSylowPlaces L_Q) ∧
      (∀ p : ℕ, IsUnramifiedAtPrime L p → IsUnramifiedAtPrime L_Q p) ∧
      (IsTotallyReal L → IsTotallyReal L_Q) := by
  let φ : (L ≃ₐ[ℚ] L) →* Q := π.comp e.symm.toMonoidHom
  let N : Subgroup (L ≃ₐ[ℚ] L) := φ.ker
  have _ : N.Normal := φ.normal_ker
  let F : IntermediateField ℚ L := fixedField N
  let eqFL : F ≃ₐ[ℚ] IntermediateField.lift F := IntermediateField.liftAlgEquiv F
  have hfd : FiniteDimensional ℚ (IntermediateField.lift F) := eqFL.toLinearEquiv.finiteDimensional
  have hgal : IsGalois ℚ (IntermediateField.lift F) := IsGalois.of_algEquiv eqFL
  let eQuotQ : ((L ≃ₐ[ℚ] L) ⧸ N) ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective φ (hπ.comp e.symm.surjective)
  let eQuotF : ((L ≃ₐ[ℚ] L) ⧸ N) ≃* (F ≃ₐ[ℚ] F) := IsGalois.normalAutEquivQuotient N
  refine ⟨IntermediateField.lift F, IntermediateField.lift_le F, hfd, hgal,
    (eQuotQ.symm.trans eQuotF).trans eqFL.autCongr, ?_,
    hasDoubleSylowPlaces_of_le (IntermediateField.lift_le F),
    fun _ ↦ isUnramifiedAtPrime_of_le (IntermediateField.lift_le F),
    isTotallyReal_of_le (IntermediateField.lift_le F)⟩
  intro g
  have hquot : eQuotQ.symm (π g) = QuotientGroup.mk (s := N) (e g) := by
    apply eQuotQ.injective
    rw [eQuotQ.apply_symm_apply]
    change π g = φ (e g)
    simp [φ]
  change eqFL.autCongr (eQuotF (eQuotQ.symm (π g))) = _
  rw [hquot]
  exact restrictNormalHom_lift_eq F (e g)

/-! ### 6. Disjointness from prime-power cyclotomic extensions -/

private theorem isCyclotomicExtension_adjoin_prime_pow {p m : ℕ} (hp : p.Prime) :
    IsCyclotomicExtension {p ^ m} ℚ
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) := by
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have _ : NeZero ((p ^ m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) (p ^ m)
  exact hζ.isCyclotomicExtension_adjoin_nth_roots

/-- Finite-dimensionality of `ℚ(ζ_{p^m})` inside `SeparableClosure ℚ`. -/
instance instFiniteDimensionalAdjoinPrimePowRoots {p m : ℕ} [Fact p.Prime] :
    FiniteDimensional ℚ
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) := by
  have _ : IsCyclotomicExtension {p ^ m} ℚ
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) :=
    isCyclotomicExtension_adjoin_prime_pow Fact.out
  exact IsCyclotomicExtension.finiteDimensional {p ^ m} ℚ _

/-- Galoisness of `ℚ(ζ_{p^m})` over `ℚ` inside `SeparableClosure ℚ`. -/
instance instIsGaloisAdjoinPrimePowRoots {p m : ℕ} [Fact p.Prime] :
    IsGalois ℚ
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) := by
  have _ : NeZero ((p ^ m : ℕ) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)⟩
  have _ : IsCyclotomicExtension {p ^ m} ℚ
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) :=
    isCyclotomicExtension_adjoin_prime_pow Fact.out
  exact IsCyclotomicExtension.isGalois {p ^ m} ℚ _

/-- **Disjointness of an unramified extension from `ℚ(ζ_{p^m})`**: if `K` is a finite extension
of `ℚ` inside `SeparableClosure ℚ` unramified at a prime `p`, then `K` meets
`adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}` trivially (`= ⊥`). -/
theorem inf_cyclotomic_eq_bot_of_isUnramifiedAtPrime
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    {p : ℕ} (hp : p.Prime) (m : ℕ) (hunr : IsUnramifiedAtPrime K p) :
    K ⊓ IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1} = ⊥ := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  rcases m with _ | k
  · have hset : {b : SeparableClosure ℚ | b ^ (p ^ 0) = 1} = {(1 : SeparableClosure ℚ)} := by
      ext b; simp
    rw [hset, IntermediateField.adjoin_one, inf_bot_eq]
  · have _ : Fact p.Prime := ⟨hp⟩
    have _ : IsCyclotomicExtension {p ^ (k + 1)} ℚ
        (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ (k + 1)) = 1}) :=
      isCyclotomicExtension_adjoin_prime_pow hp
    exact IsCyclotomicExtension.inf_eq_bot_prime_pow_of_unramified p k K _
      (fun P _ _ ↦ hunr P inferInstance inferInstance)

private theorem restrictNormalHomSupProd_bijective_cyclotomic
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hunr : IsUnramifiedAtPrime K p) :
    Function.Bijective (IntermediateField.restrictNormalHomSupProd K
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1})) := by
  set Z := IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}
  have hinf : K ⊓ Z = ⊥ := inf_cyclotomic_eq_bot_of_isUnramifiedAtPrime K Fact.out m hunr
  have hlin : K.LinearDisjoint Z := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
  have hrank : finrank ℚ ↥(K ⊔ Z) = finrank ℚ K * finrank ℚ Z := hlin.finrank_sup
  have hinj := IntermediateField.restrictNormalHomSupProd_injective K Z
  have hcard : Nat.card ((K ≃ₐ[ℚ] K) × (Z ≃ₐ[ℚ] Z)) ≤
      Nat.card (↥(K ⊔ Z) ≃ₐ[ℚ] ↥(K ⊔ Z)) := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank ℚ ↥(K ⊔ Z),
      IsGalois.card_aut_eq_finrank ℚ K, IsGalois.card_aut_eq_finrank ℚ Z, hrank]
  exact hinj.bijective_of_nat_card_le hcard

/-- **Direct-product Galois isomorphism for `K ⊔ ℚ(ζ_{p^m})`**: when `K` is finite Galois over `ℚ`
and unramified at the prime `p`, joint restriction induces a canonical multiplicative isomorphism
`Gal((K ⊔ Z)/ℚ) ≃* Gal(K/ℚ) × Gal(Z/ℚ)` where `Z = adjoin ℚ {b | b ^ (p ^ m) = 1}`. -/
noncomputable def galSupCyclotomicEquivProd
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hunr : IsUnramifiedAtPrime K p) :
    let Z := IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}
    (↥(K ⊔ Z) ≃ₐ[ℚ] ↥(K ⊔ Z)) ≃* (K ≃ₐ[ℚ] K) × (Z ≃ₐ[ℚ] Z) :=
  MulEquiv.ofBijective _ (restrictNormalHomSupProd_bijective_cyclotomic K m hunr)

@[simp]
theorem galSupCyclotomicEquivProd_apply
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hunr : IsUnramifiedAtPrime K p)
    (σ : ↥(K ⊔ IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) ≃ₐ[ℚ]
      ↥(K ⊔ IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1})) :
    galSupCyclotomicEquivProd K m hunr σ =
      IntermediateField.restrictNormalHomSupProd K
        (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ (p ^ m) = 1}) σ := by
  simp [galSupCyclotomicEquivProd]

end TauCeti.Algebra.SchacherSonnProof
