module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.DisjointSum
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Homogeneous Prime Avoidance, Mayer–Vietoris Depth, and Codimension-1 Depth Bounds

This module establishes foundational grade and depth infrastructure for homogeneous ideals over
graded rings and multivariate polynomial rings `MvPolynomial V K` over a field `K` and finite
variable set `V` in arbitrary distinct universes `K : Type u`, `V : Type v`:

- **Homogeneous prime avoidance**
  (`Ideal.exists_homogeneous_notMem_of_isHomogeneous_le_irrelevant`): if a homogeneous ideal `J`
  contained in `𝒜₊` avoids every prime in a nonempty finite family of homogeneous primes, then
  `J` contains a positive-degree homogeneous element avoiding all of them.
- **Mayer–Vietoris quotient depth equality** (`Ideal.exact_mayerVietorisQuotient`,
  `Ideal.depth_inf_quotient_eq_succ_of_lt`): Kaplansky's sharp depth equality applied to the
  Mayer–Vietoris short exact sequence `0 → R ⧸ (I ⊓ J) → (R ⧸ I) × (R ⧸ J) → R ⧸ (I ⊔ J) → 0`.
- **Variable-extension and ideal depth laws** (`MvPolynomial.depth_idealOfVars_self`,
  `MvPolynomial.depth_idealOfVars_quotient_lt_card`,
  `MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one`,
  `MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val`,
  `MvPolynomial.depth_idealOfVars_ideal_map_rename_subtype_val`,
  `MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val_sup_X`): arbitrary-universe
  grade identities for homogeneous ideals and flat variable extensions via universe-lift transport.
- **Codimension-1 depth bound**
  (`MvPolynomial.depth_idealOfVars_quotient_le_coordVarIdeal_ne_add_one`): for any homogeneous
  ideal `H` and variable `v : V`, `depth_𝔪 (S ⧸ H) ≤ depth_{𝔪'} (S ⧸ H) + 1`, where
  `𝔪' = coordVarIdeal K {u | u ≠ v}`.

## Main declarations

* `Ideal.exists_homogeneous_notMem_of_isHomogeneous_le_irrelevant`
* `Ideal.mayerVietorisQuotientLeft`, `Ideal.mayerVietorisQuotientRight`,
  `Ideal.injective_mayerVietorisQuotientLeft`, `Ideal.surjective_mayerVietorisQuotientRight`,
  `Ideal.exact_mayerVietorisQuotient`, `Ideal.depth_inf_quotient_eq_succ_of_lt`
* `MvPolynomial.isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade`,
  `MvPolynomial.irrelevant_homogeneousSubmodule_eq_idealOfVars`,
  `MvPolynomial.depth_idealOfVars_self`, `MvPolynomial.depth_idealOfVars_quotient_lt_card`,
  `MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one`,
  `MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val`,
  `MvPolynomial.depth_idealOfVars_ideal_map_rename_subtype_val`,
  `MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val_sup_X`
* `MvPolynomial.depth_idealOfVars_quotient_le_coordVarIdeal_ne_add_one`

## References

* Dorin Popescu, *Depth and minimal number of generators of square free monomial ideals*,
  arXiv:1107.2621 (2011) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped BigOperators DirectSum Pointwise

universe u v

/-! ### 1. Homogeneous prime avoidance -/

namespace Ideal

section HomogeneousPrimeAvoidance

private lemma exists_homogeneous_notMem_singleton {σ A : Type*} [CommRing A]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {J p : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hJ_irr : J ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) (hp_not : ¬ J ≤ p) :
    ∃ d : ℕ, 0 < d ∧ ∃ a ∈ 𝒜 d, a ∈ J ∧ a ∉ p := by
  classical
  obtain ⟨y, hyJ, hyp⟩ := not_le_iff_exists_mem_notMem.mp hp_not
  have hex : ∃ d ∈ (DirectSum.decompose 𝒜 y).support, (DirectSum.decompose 𝒜 y d : A) ∉ p := by
    by_contra hall; push Not at hall
    exact hyp (by rw [← DirectSum.sum_support_decompose 𝒜 y]; exact p.sum_mem hall)
  obtain ⟨d, _, hdp⟩ := hex
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hdp <| by
    subst hd0
    have hproj0 : GradedRing.proj 𝒜 0 y = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff 𝒜 y).mp (hJ_irr hyJ)
    rw [GradedRing.proj_apply] at hproj0
    simp [hproj0]
  exact ⟨d, hd_pos, (DirectSum.decompose 𝒜 y d : A), SetLike.coe_mem _, hJ d hyJ, hdp⟩

private lemma finset_prod_id_le_finset_inf_id {A : Type*} [CommSemiring A] (s : Finset (Ideal A)) :
    s.prod id ≤ s.inf id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s' hp ih =>
    rw [Finset.prod_insert hp, Finset.inf_insert, id_eq]
    exact Ideal.mul_le_inf.trans (inf_le_inf_left p ih)

private lemma isPrime_finset_prod_le_iff {A : Type*} [CommSemiring A]
    {p : Ideal A} (hp : p.IsPrime) {s : Finset (Ideal A)} :
    s.prod id ≤ p → ∃ q ∈ s, q ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro htop; rw [Finset.prod_empty, Ideal.one_eq_top] at htop
    exact absurd (top_unique htop) hp.ne_top
  | insert q s' hq ih =>
    intro hmul; rw [Finset.prod_insert hq, id_eq] at hmul
    rcases hp.mul_le.mp hmul with hqp | hs'
    · exact ⟨q, Finset.mem_insert_self q s', hqp⟩
    · obtain ⟨r, hr, hrp⟩ := ih hs'; exact ⟨r, Finset.mem_insert_of_mem hr, hrp⟩

/-- **Homogeneous prime avoidance.** Over an `ℕ`-graded commutative ring `A`, if a homogeneous
ideal `J` contained in the irrelevant ideal `𝒜₊` is not contained in any prime of a nonempty finite
set `s` of homogeneous primes, then `J` contains a homogeneous element of positive degree avoiding
every prime in `s`. -/
theorem exists_homogeneous_notMem_of_isHomogeneous_le_irrelevant {σ A : Type*} [CommRing A]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {J : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hJ_irr : J ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
    {s : Finset (Ideal A)} (hs_ne : s.Nonempty)
    (hs_prime : ∀ p ∈ s, p.IsPrime ∧ p.IsHomogeneous 𝒜) (hs_not : ∀ p ∈ s, ¬ J ≤ p) :
    ∃ d : ℕ, 0 < d ∧ ∃ a ∈ 𝒜 d, a ∈ J ∧ ∀ p ∈ s, a ∉ p := by
  classical
  suffices h : ∀ (n : ℕ) (s : Finset (Ideal A)), s.card = n → s.Nonempty →
      (∀ p ∈ s, p.IsPrime ∧ p.IsHomogeneous 𝒜) → (∀ p ∈ s, ¬ J ≤ p) →
      ∃ d : ℕ, 0 < d ∧ ∃ a ∈ 𝒜 d, a ∈ J ∧ ∀ p ∈ s, a ∉ p from
    h s.card s rfl hs_ne hs_prime hs_not
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hs_ne hs_prime hs_not
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hs_ne)) with h1 | _
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1.symm
      obtain ⟨d, hd, a, ha_deg, haJ, hap⟩ :=
        exists_homogeneous_notMem_singleton hJ hJ_irr (hs_not p (Finset.mem_singleton_self p))
      exact ⟨d, hd, a, ha_deg, haJ, fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hap⟩
    · by_cases hcomp : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ≤ q
      · obtain ⟨p, hp, q, hq, hpq, hle⟩ := hcomp
        have hs'_ne : (s.erase p).Nonempty := ⟨q, Finset.mem_erase.mpr ⟨hpq.symm, hq⟩⟩
        have hs'_card : (s.erase p).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hp
        obtain ⟨d, hd, a, ha_deg, haJ, ha_not⟩ := ih _ hs'_card (s.erase p) rfl hs'_ne
          (fun r hr ↦ hs_prime r (Finset.erase_subset p s hr))
          (fun r hr ↦ hs_not r (Finset.erase_subset p s hr))
        refine ⟨d, hd, a, ha_deg, haJ, fun r hr ↦ ?_⟩
        by_cases hrp : r = p
        · exact fun hap ↦ ha_not q (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩) (hle (hrp ▸ hap))
        · exact ha_not r (Finset.mem_erase.mpr ⟨hrp, hr⟩)
      · obtain ⟨p, hp⟩ := hs_ne
        let s' := s.erase p
        have hs'_card : s'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hp
        have hs'_ne : s'.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hp, hcard]; omega
        obtain ⟨d₁, hd₁, a, ha_deg, haJ, ha_not'⟩ := ih _ hs'_card s' rfl hs'_ne
          (fun r hr ↦ hs_prime r (Finset.erase_subset p s hr))
          (fun r hr ↦ hs_not r (Finset.erase_subset p s hr))
        by_cases hap : a ∈ p
        · let J' : Ideal A := J ⊓ s'.inf id
          have hJ'_hom : J'.IsHomogeneous 𝒜 := hJ.inf <| by
            rw [Finset.inf_eq_iInf]
            exact Ideal.IsHomogeneous.iInf₂ fun q hq ↦ (hs_prime q (Finset.erase_subset p s hq)).2
          have hp_prime : p.IsPrime := (hs_prime p hp).1
          have hJ'_not : ¬ J' ≤ p := fun hle ↦ by
            have hmul : J * s'.prod id ≤ p :=
              (Ideal.mul_le_inf.trans
                (inf_le_inf_left J (finset_prod_id_le_finset_inf_id s'))).trans hle
            rcases hp_prime.mul_le.mp hmul with hJp | hs'p
            · exact hs_not p hp hJp
            · obtain ⟨q, hq, hqp⟩ := isPrime_finset_prod_le_iff hp_prime hs'p
              exact hcomp ⟨q, Finset.erase_subset p s hq, p, hp, (Finset.mem_erase.mp hq).1, hqp⟩
          obtain ⟨d₂, hd₂, b, hb_deg, hbJ', hbp⟩ :=
            exists_homogeneous_notMem_singleton hJ'_hom (inf_le_left.trans hJ_irr) hJ'_not
          have ha_pow : a ^ d₂ ∈ 𝒜 (d₁ * d₂) := by
            rw [mul_comm, ← smul_eq_mul]; exact SetLike.pow_mem_graded d₂ ha_deg
          have hb_pow : b ^ d₁ ∈ 𝒜 (d₁ * d₂) := by
            rw [← smul_eq_mul]; exact SetLike.pow_mem_graded d₁ hb_deg
          refine ⟨d₁ * d₂, Nat.mul_pos hd₁ hd₂, a ^ d₂ + b ^ d₁, add_mem ha_pow hb_pow,
            J.add_mem (J.pow_mem_of_mem haJ d₂ hd₂) (J.pow_mem_of_mem hbJ'.1 d₁ hd₁),
            fun q hq hmem ↦ ?_⟩
          by_cases hqp : q = p
          · subst hqp
            exact hbp (hp_prime.mem_of_pow_mem d₁ (by
              simpa using q.sub_mem hmem (q.pow_mem_of_mem hap d₂ hd₂)))
          · have hq' : q ∈ s' := Finset.mem_erase.mpr ⟨hqp, hq⟩
            exact ha_not' q hq' ((hs_prime q hq).1.mem_of_pow_mem d₂ (by
              simpa using q.sub_mem hmem (q.pow_mem_of_mem
                ((Submodule.mem_finsetInf.mp hbJ'.2) q hq') d₁ hd₁)))
        · exact ⟨d₁, hd₁, a, ha_deg, haJ, fun q hq ↦
            if hqp : q = p then hqp ▸ hap else ha_not' q (Finset.mem_erase.mpr ⟨hqp, hq⟩)⟩

end HomogeneousPrimeAvoidance

/-! ### 2. Mayer–Vietoris short exact sequence and quotient depth equality -/

section MayerVietorisDepth

variable {R : Type*} [CommRing R]

/-- Left linear map `R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J)` in the Mayer–Vietoris sequence,
sending `r + (I ⊓ J)` to `(r + I, r + J)`. -/
noncomputable def mayerVietorisQuotientLeft (I J : Ideal R) :
    R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
  LinearMap.prod (Submodule.factor (inf_le_left : I ⊓ J ≤ I))
    (Submodule.factor (inf_le_right : I ⊓ J ≤ J))

/-- Definitional unfolding of `Ideal.mayerVietorisQuotientLeft`. -/
theorem mayerVietorisQuotientLeft_def (I J : Ideal R) :
    mayerVietorisQuotientLeft I J =
      LinearMap.prod (Submodule.factor (inf_le_left : I ⊓ J ≤ I))
        (Submodule.factor (inf_le_right : I ⊓ J ≤ J)) := rfl

/-- Evaluation formula for `Ideal.mayerVietorisQuotientLeft` on residue classes. -/
@[simp, grind =]
theorem mayerVietorisQuotientLeft_apply (I J : Ideal R) (r : R) :
    mayerVietorisQuotientLeft I J (Ideal.Quotient.mk (I ⊓ J) r) =
      (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r) := rfl

/-- Right linear map `(R ⧸ I) × (R ⧸ J) →ₗ[R] R ⧸ (I ⊔ J)` in the Mayer–Vietoris sequence,
sending `(x + I, y + J)` to `(x - y) + (I ⊔ J)`. -/
noncomputable def mayerVietorisQuotientRight (I J : Ideal R) :
    (R ⧸ I) × (R ⧸ J) →ₗ[R] R ⧸ (I ⊔ J) :=
  (Submodule.factor (le_sup_left : I ≤ I ⊔ J)).comp (LinearMap.fst R (R ⧸ I) (R ⧸ J)) -
    (Submodule.factor (le_sup_right : J ≤ I ⊔ J)).comp (LinearMap.snd R (R ⧸ I) (R ⧸ J))

/-- Definitional unfolding of `Ideal.mayerVietorisQuotientRight`. -/
theorem mayerVietorisQuotientRight_def (I J : Ideal R) :
    mayerVietorisQuotientRight I J =
      (Submodule.factor (le_sup_left : I ≤ I ⊔ J)).comp (LinearMap.fst R (R ⧸ I) (R ⧸ J)) -
        (Submodule.factor (le_sup_right : J ≤ I ⊔ J)).comp (LinearMap.snd R (R ⧸ I) (R ⧸ J)) :=
  rfl

/-- Evaluation formula for `Ideal.mayerVietorisQuotientRight` on residue classes. -/
@[simp, grind =]
theorem mayerVietorisQuotientRight_apply (I J : Ideal R) (a b : R) :
    mayerVietorisQuotientRight I J (Ideal.Quotient.mk I a, Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I ⊔ J) (a - b) := by
  change Submodule.factor (le_sup_left : I ≤ I ⊔ J) (Submodule.mkQ I a) -
      Submodule.factor (le_sup_right : J ≤ I ⊔ J) (Submodule.mkQ J b) =
    Submodule.Quotient.mk (a - b)
  rw [Submodule.factor_mk, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    ← Submodule.Quotient.mk_sub]

/-- Injectivity of `Ideal.mayerVietorisQuotientLeft I J`. -/
theorem injective_mayerVietorisQuotientLeft (I J : Ideal R) :
    Function.Injective (mayerVietorisQuotientLeft I J) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with | H r =>
  change mayerVietorisQuotientLeft I J (Ideal.Quotient.mk (I ⊓ J) r) = 0 at hx
  rw [mayerVietorisQuotientLeft_apply, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem] at hx
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx

/-- Surjectivity of `Ideal.mayerVietorisQuotientRight I J`. -/
theorem surjective_mayerVietorisQuotientRight (I J : Ideal R) :
    Function.Surjective (mayerVietorisQuotientRight I J) := by
  intro z
  induction z using Submodule.Quotient.induction_on with | H r =>
  refine ⟨(Ideal.Quotient.mk I r, 0), ?_⟩
  change mayerVietorisQuotientRight I J (Ideal.Quotient.mk I r, Ideal.Quotient.mk J 0) =
    Ideal.Quotient.mk (I ⊔ J) r
  rw [mayerVietorisQuotientRight_apply, sub_zero]

/-- Exactness of the Mayer–Vietoris short exact sequence
`0 → R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J) →ₗ[R] R ⧸ (I ⊔ J) → 0`. -/
theorem exact_mayerVietorisQuotient (I J : Ideal R) :
    Function.Exact (mayerVietorisQuotientLeft I J) (mayerVietorisQuotientRight I J) := by
  intro ⟨x, y⟩
  induction x using Submodule.Quotient.induction_on with | H a =>
  induction y using Submodule.Quotient.induction_on with | H b =>
  change mayerVietorisQuotientRight I J (Ideal.Quotient.mk I a, Ideal.Quotient.mk J b) = 0 ↔
    (Ideal.Quotient.mk I a, Ideal.Quotient.mk J b) ∈ Set.range (mayerVietorisQuotientLeft I J)
  rw [mayerVietorisQuotientRight_apply, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
  refine ⟨fun ⟨i, hi, j, hj, hij⟩ ↦ ⟨Ideal.Quotient.mk (I ⊓ J) (a - i), ?_⟩,
    fun ⟨z, hz⟩ ↦ ?_⟩
  · rw [mayerVietorisQuotientLeft_apply]; ext1
    · rw [Ideal.Quotient.eq]; simpa using I.neg_mem hi
    · rw [Ideal.Quotient.eq]
      have hsub : a - i - b = j := by
        calc a - i - b = (a - b) - i := by ring
          _ = (i + j) - i := by rw [← hij]
          _ = j := by ring
      exact hsub ▸ hj
  · induction z using Submodule.Quotient.induction_on with | H c =>
    change mayerVietorisQuotientLeft I J (Ideal.Quotient.mk (I ⊓ J) c) = _ at hz
    rw [mayerVietorisQuotientLeft_apply, Prod.mk.injEq, Ideal.Quotient.eq,
      Ideal.Quotient.eq] at hz
    exact ⟨a - c, I.neg_mem_iff.mp (by simpa using hz.1), c - b, hz.2, by ring⟩

/-- **Mayer–Vietoris quotient depth equality.** For any commutative ring `R` and ideals
`K, I, J : Ideal R`, if `K.depth (R ⧸ (I ⊔ J)) < K.depth (R ⧸ I) ⊓ K.depth (R ⧸ J)`, then
`K.depth (R ⧸ (I ⊓ J)) = K.depth (R ⧸ (I ⊔ J)) + 1`. -/
theorem depth_inf_quotient_eq_succ_of_lt (K I J : Ideal R)
    (hlt : K.depth (ModuleCat.of R (R ⧸ (I ⊔ J))) <
      K.depth (ModuleCat.of R (R ⧸ I)) ⊓ K.depth (ModuleCat.of R (R ⧸ J))) :
    K.depth (ModuleCat.of R (R ⧸ (I ⊓ J))) = K.depth (ModuleCat.of R (R ⧸ (I ⊔ J))) + 1 := by
  rw [← Ideal.depth_prod K (R ⧸ I) (R ⧸ J)] at hlt
  exact Ideal.depth_fst_eq_succ_of_lt_of_exact K (mayerVietorisQuotientLeft I J)
    (mayerVietorisQuotientRight I J) (exact_mayerVietorisQuotient I J)
    (injective_mayerVietorisQuotientLeft I J) (surjective_mayerVietorisQuotientRight I J) hlt

end MayerVietorisDepth

end Ideal

/-! ### 3. Homogeneous ideals in `MvPolynomial V K` and variable-extension depth laws -/

namespace MvPolynomial

section GradingComparison

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over any commutative ring `K`, an ideal `H` of `MvPolynomial V K` is homogeneous for
`MvPolynomial.homogeneousSubmodule V K` if and only if it is homogeneous for
`TauCeti.mvPolynomialGrade V K`. -/
theorem isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade {K : Type*} {V : Type*}
    [CommRing K] {H : Ideal (MvPolynomial V K)} :
    H.IsHomogeneous (homogeneousSubmodule V K) ↔
      H.IsHomogeneous (TauCeti.mvPolynomialGrade V K) := by
  refine ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩
  · obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (homogeneousSubmodule V K) H).mp hH
    rw [hS]
    refine Ideal.homogeneous_span (TauCeti.mvPolynomialGrade V K) _ ?_
    rintro _ ⟨a, _, rfl⟩; obtain ⟨d, hd⟩ := a.property
    exact ⟨(d : ℤ), (TauCeti.mvPolynomialGrade_natCast V K d).symm ▸ hd⟩
  · obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (TauCeti.mvPolynomialGrade V K) H).mp hH
    rw [hS]
    refine Ideal.homogeneous_span (homogeneousSubmodule V K) _ ?_
    rintro _ ⟨a, _, rfl⟩; obtain ⟨q, hq⟩ := a.property
    rcases lt_or_ge q 0 with hneg | hnonneg
    · rw [TauCeti.mvPolynomialGrade_of_neg V K hneg, Submodule.mem_bot] at hq
      exact ⟨0, hq ▸ (homogeneousSubmodule V K 0).zero_mem⟩
    · lift q to ℕ using hnonneg
      rw [TauCeti.mvPolynomialGrade_natCast V K q] at hq; exact ⟨q, hq⟩

/-- Over any commutative semiring `K`, the irrelevant ideal of
`MvPolynomial.homogeneousSubmodule V K` equals `MvPolynomial.idealOfVars V K`. -/
theorem irrelevant_homogeneousSubmodule_eq_idealOfVars (V : Type*) (K : Type*) [CommSemiring K] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule V K)).toIdeal = idealOfVars V K := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X K a))
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi p hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hp1 : p ∈ homogeneousSubmodule V K 1 ^ (k + 1) := by
    rw [homogeneousSubmodule_one_pow]; exact hp
  rw [_root_.pow_succ] at hp1
  refine Submodule.mul_induction_on hp1 (fun u _ v hv ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
  rw [homogeneousSubmodule_one_eq_span_X] at hv
  refine Ideal.mul_mem_left _ u ?_
  induction hv using Submodule.span_induction with
  | mem _ hx => exact Ideal.subset_span hx
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul r _ _ ha => rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha

end GradingComparison

section UniverseTransport

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private noncomputable def ringEquivULift {K : Type u} {V : Type v} [CommSemiring K] :
    MvPolynomial V K ≃+* MvPolynomial (ULift.{u} V) (ULift.{v} K) :=
  (MvPolynomial.mapEquiv V (ULift.ringEquiv (R := K)).symm).trans
    (MvPolynomial.renameEquiv (ULift.{v} K) Equiv.ulift.symm).toRingEquiv

private theorem ringEquivULift_X {K : Type u} {V : Type v} [CommSemiring K] (w : V) :
    ringEquivULift (K := K) (V := V) (X w) = X (ULift.up w) := by
  dsimp [ringEquivULift]
  simp

private theorem map_idealOfVars_ringEquivULift {K : Type u} {V : Type v} [CommSemiring K] :
    (idealOfVars V K).map (ringEquivULift (K := K) (V := V)).toRingHom =
      idealOfVars (ULift.{u} V) (ULift.{v} K) := by
  rw [idealOfVars, Ideal.map_span, idealOfVars]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact ⟨fun ⟨_, ⟨w, rfl⟩, h⟩ ↦ ⟨ULift.up w, h ▸ (ringEquivULift_X w).symm⟩,
    fun ⟨⟨w⟩, h⟩ ↦ ⟨X w, ⟨w, rfl⟩, h ▸ ringEquivULift_X w⟩⟩

private theorem isHomogeneous_map_ringEquiv {A B V₁ V₂ : Type*} [CommRing A] [CommRing B]
    (e : MvPolynomial V₁ A ≃+* MvPolynomial V₂ B)
    (he : ∀ ⦃d : ℕ⦄ ⦃g : MvPolynomial V₁ A⦄, g.IsHomogeneous d → (e g).IsHomogeneous d)
    {H : Ideal (MvPolynomial V₁ A)} (hH : H.IsHomogeneous (homogeneousSubmodule V₁ A)) :
    (H.map e.toRingHom).IsHomogeneous (homogeneousSubmodule V₂ B) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (homogeneousSubmodule V₁ A) H).mp hH
  rw [hS, Ideal.map_span]
  refine Ideal.homogeneous_span (homogeneousSubmodule V₂ B) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; obtain ⟨d, hd⟩ := a.property
  exact ⟨d, (mem_homogeneousSubmodule d _).mpr (he ((mem_homogeneousSubmodule d a.val).mp hd))⟩

private theorem isHomogeneous_rename_of_isHomogeneous {R V₁ V₂ : Type*} [CommSemiring R]
    (f : V₁ → V₂) {d : ℕ} {g : MvPolynomial V₁ R} (hg : g.IsHomogeneous d) :
    (rename f g).IsHomogeneous d := by
  rw [← homogeneousComponent_eq_self hg, rename_homogeneousComponent]
  exact homogeneousComponent_isHomogeneous d (rename f g)

private theorem isHomogeneous_map_ringEquivULift {K : Type u} {V : Type v} [CommRing K]
    {H : Ideal (MvPolynomial V K)} (hH : H.IsHomogeneous (homogeneousSubmodule V K)) :
    (H.map (ringEquivULift (K := K) (V := V)).toRingHom).IsHomogeneous
      (homogeneousSubmodule (ULift.{u} V) (ULift.{v} K)) := by
  let e := ringEquivULift (K := K) (V := V)
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (homogeneousSubmodule V K) H).mp hH
  rw [hS, Ideal.map_span]
  refine Ideal.homogeneous_span (homogeneousSubmodule (ULift.{u} V) (ULift.{v} K)) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := a.property
  refine ⟨d, (mem_homogeneousSubmodule d _).mpr ?_⟩
  change (e a.val).IsHomogeneous d
  dsimp [e, ringEquivULift]
  change (rename (Equiv.ulift.symm : V → ULift.{u} V)
    ((MvPolynomial.mapEquiv V (ULift.ringEquiv (R := K)).symm) a.val)).IsHomogeneous d
  rw [mapEquiv_apply]
  exact isHomogeneous_rename_of_isHomogeneous _
    (((mem_homogeneousSubmodule d a.val).mp hd).map (ULift.ringEquiv (R := K)).symm.toRingHom)

private lemma depth_map_ringEquiv.{w} {A B M N : Type w} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (e : A ≃+* B) (I : Ideal A)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module.Finite B N]
    (φ : M ≃+ N) (hsmul : ∀ (a : A) (m : M), φ (a • m) = e a • φ m) :
    Ideal.depth I (ModuleCat.of A M) =
      Ideal.depth (I.map e.toRingHom) (ModuleCat.of B N) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  let _ : Module A N := Module.compHom N e.toRingHom
  let _ : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : M ≃ₗ[A] N := { φ with map_smul' := hsmul }
  exact (Ideal.depth_eq_of_linearEquiv I φL).trans (Ideal.depth_restrictScalars_eq_map I)

private theorem depth_idealOfVars_quotient_eq_lift {K : Type u} {V : Type v} [Field K] [Finite V]
    (H : Ideal (MvPolynomial V K)) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) =
      (idealOfVars (ULift.{u} V) (ULift.{v} K)).depth
        (ModuleCat.of (MvPolynomial (ULift.{u} V) (ULift.{v} K))
          (MvPolynomial (ULift.{u} V) (ULift.{v} K) ⧸
            H.map (ringEquivULift (K := K) (V := V)).toRingHom)) := by
  let e := ringEquivULift (K := K) (V := V)
  let qEquiv := Ideal.quotientEquiv H (H.map e.toRingHom) e rfl
  rw [← map_idealOfVars_ringEquivULift]
  exact depth_map_ringEquiv e (idealOfVars V K) qEquiv.toAddEquiv fun a m ↦ by
    change qEquiv ((Ideal.Quotient.mk H a) * m) = e a • qEquiv m
    exact map_mul qEquiv (Ideal.Quotient.mk H a) m

private lemma enat_depth_add_of_polyPd_add {V : Type u} {k : Type u} [Field k] [Fintype V]
    {M₁ : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M₁] [Nontrivial M₁]
    {V' : Type u} [Fintype V']
    {M₂ : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V' k)}
    [Module.Finite (MvPolynomial V' k) M₂] [Nontrivial M₂]
    (a b : ℕ) (hpd : TauCeti.polyPd M₁ + (a : WithBot ℕ) = TauCeti.polyPd M₂ + (b : WithBot ℕ))
    (hcard : Fintype.card V = Fintype.card V' + 1) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) M₁) + b =
      (idealOfVars V' k).depth (ModuleCat.of (MvPolynomial V' k) M₂) + a + 1 := by
  have hab₁ := TauCeti.polyPd_add_depth_eq_card M₁
  have hab₂ := TauCeti.polyPd_add_depth_eq_card M₂
  cases hp₁ : TauCeti.polyPd M₁ with
  | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M₁).mp hp₁) (not_subsingleton M₁)
  | coe p₁ =>
    cases hp₂ : TauCeti.polyPd M₂ with
    | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M₂).mp hp₂) (not_subsingleton M₂)
    | coe p₂ =>
      rw [hp₁] at hpd hab₁; rw [hp₂] at hpd hab₂
      have hp_eq : p₁ + a = p₂ + b := by
        rw [show (a : WithBot ℕ) = WithBot.some a from rfl,
          show (b : WithBot ℕ) = WithBot.some b from rfl,
          ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_eq_coe] at hpd
        exact hpd
      rw [hcard] at hab₁
      have h₁ : (p₁ : ℕ∞) + (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) M₁) =
          Fintype.card V' + 1 := WithBot.coe_eq_coe.mp hab₁
      have h₂ : (p₂ : ℕ∞) + (idealOfVars V' k).depth (ModuleCat.of (MvPolynomial V' k) M₂) =
          Fintype.card V' := WithBot.coe_eq_coe.mp hab₂
      cases hd₁ : (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) M₁) with
      | top => rw [hd₁, add_top] at h₁; exact absurd h₁ (ENat.top_ne_natCast _)
      | coe d₁ =>
        cases hd₂ : (idealOfVars V' k).depth (ModuleCat.of (MvPolynomial V' k) M₂) with
        | top => rw [hd₂, add_top] at h₂; exact absurd h₂ (ENat.top_ne_natCast _)
        | coe d₂ =>
          have hn₁ : p₁ + d₁ = Fintype.card V' + 1 := by
            have h' : (p₁ : ℕ∞) + (d₁ : ℕ∞) = (Fintype.card V' : ℕ∞) + 1 := by
              simpa [hd₁] using h₁
            exact ENat.natCast_inj.mp (by norm_cast at h' ⊢)
          have hn₂ : p₂ + d₂ = Fintype.card V' := by
            have h' : (p₂ : ℕ∞) + (d₂ : ℕ∞) = (Fintype.card V' : ℕ∞) := by simpa [hd₂] using h₂
            exact ENat.natCast_inj.mp (by norm_cast at h' ⊢)
          norm_cast
          omega

private lemma card_subtype_ne {α : Type*} [Fintype α] (v : α) [Fintype {u : α // u ≠ v}] :
    Fintype.card α = Fintype.card {u : α // u ≠ v} + 1 := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
  have h := Fintype.card_subtype_compl (fun u : α ↦ u = v)
  rw [show Fintype.card {u : α // u = v} = 1 from Fintype.card_unique] at h
  rw [Fintype.card_congr (Equiv.refl {u : α // u ≠ v}), h]
  omega

end UniverseTransport

section IdealDepthLaws

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over any field `K` and finite variable type `V`, the grade of `MvPolynomial V K` at
`idealOfVars V K` equals `Fintype.card V`. -/
theorem depth_idealOfVars_self {K : Type u} {V : Type v} [Field K] [Fintype V] :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K)) =
      (Fintype.card V : ℕ∞) := by
  let S := MvPolynomial V K
  let SLift := MvPolynomial (ULift.{u} V) (ULift.{v} K)
  let e := ringEquivULift (K := K) (V := V)
  have htr : (idealOfVars V K).depth (ModuleCat.of S S) =
      (idealOfVars (ULift.{u} V) (ULift.{v} K)).depth (ModuleCat.of SLift SLift) := by
    rw [← map_idealOfVars_ringEquivULift]
    exact depth_map_ringEquiv e (idealOfVars V K) e.toAddEquiv fun a m ↦ map_mul e a m
  rw [htr]
  let M :=
    TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade (ULift.{u} V) (ULift.{v} K))
  have hab := TauCeti.polyPd_add_depth_eq_card M
  rw [TauCeti.polyPd_regular, Fintype.card_ulift] at hab
  change (0 : WithBot ℕ∞) +
      ((idealOfVars (ULift.{u} V) (ULift.{v} K)).depth (ModuleCat.of SLift SLift) : WithBot ℕ∞) =
    (Fintype.card V : WithBot ℕ∞) at hab
  simpa using WithBot.coe_eq_coe.mp hab

/-- For any nonzero proper homogeneous ideal `H` of `S = MvPolynomial V K`, the depth of `S ⧸ H`
with respect to `idealOfVars V K` is strictly less than `Fintype.card V`. -/
theorem depth_idealOfVars_quotient_lt_card {K : Type u} {V : Type v} [Field K] [Fintype V]
    {H : Ideal (MvPolynomial V K)} (hH : H.IsHomogeneous (homogeneousSubmodule V K))
    (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) <
      (Fintype.card V : ℕ∞) := by
  rw [depth_idealOfVars_quotient_eq_lift]
  let e := ringEquivULift (K := K) (V := V)
  let HLift := H.map e.toRingHom
  have hHLift : HLift.IsHomogeneous (TauCeti.mvPolynomialGrade (ULift.{u} V) (ULift.{v} K)) :=
    isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade.mp
      (isHomogeneous_map_ringEquivULift hH)
  have hHLift_bot : HLift ≠ ⊥ := fun hb ↦ hH_bot <| by
    have hcm := Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := H)
    rw [show Ideal.map e.toRingHom H = ⊥ from hb,
      Ideal.comap_bot_of_injective e.toRingHom e.injective] at hcm
    exact hcm.symm
  have hHLift_top : HLift ≠ ⊤ := fun ht ↦ hH_top <| by
    have hcm := Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := H)
    rw [show Ideal.map e.toRingHom H = ⊤ from ht, Ideal.comap_top] at hcm; exact hcm.symm
  let M_Q := TauCeti.quotientIdealObj (ULift.{u} V) (ULift.{v} K) HLift hHLift
  let M_I := TauCeti.ofIdealObj (ULift.{u} V) (ULift.{v} K) HLift hHLift
  have : Nontrivial M_Q := Ideal.Quotient.nontrivial_iff.mpr hHLift_top
  have hntI : Nontrivial M_I := nontrivial_iff.mpr <| by
    obtain ⟨f, hfH, hf0⟩ : ∃ f ∈ HLift, f ≠ 0 := by
      by_contra h; push Not at h; exact hHLift_bot ((Submodule.eq_bot_iff _).mpr h)
    exact ⟨⟨f, hfH⟩, 0, fun heq ↦ hf0 (congrArg Subtype.val heq)⟩
  have hpd_add := TauCeti.polyPd_ofIdealObj_add_one hHLift hHLift_bot hHLift_top
  have hab := TauCeti.polyPd_add_depth_eq_card M_Q
  cases hpI : TauCeti.polyPd M_I with
  | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M_I).mp hpI) (not_subsingleton M_I)
  | coe p =>
    rw [hpI] at hpd_add
    rw [← hpd_add, Fintype.card_ulift] at hab
    have hsum : ((p + 1 : ℕ) : ℕ∞) +
        (idealOfVars (ULift.{u} V) (ULift.{v} K)).depth (ModuleCat.of _ M_Q) =
      (Fintype.card V : ℕ∞) := WithBot.coe_eq_coe.mp hab
    cases hd : (idealOfVars (ULift.{u} V) (ULift.{v} K)).depth (ModuleCat.of _ M_Q) with
    | top => rw [hd, add_top] at hsum; exact absurd hsum (ENat.top_ne_natCast _)
    | coe d =>
      rw [hd] at hsum
      have hn : p + 1 + d = Fintype.card V := ENat.natCast_inj.mp hsum
      exact ENat.natCast_lt_natCast.mpr (by omega)

/-- For any nonzero proper homogeneous ideal `H` of `S = MvPolynomial V K`,
`depth_𝔪 H = depth_𝔪 (S ⧸ H) + 1`. -/
theorem depth_idealOfVars_ideal_eq_depth_quotient_add_one {K : Type u} {V : Type v} [Field K]
    [Finite V] {H : Ideal (MvPolynomial V K)}
    (hH : H.IsHomogeneous (homogeneousSubmodule V K)) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) H) =
      (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) + 1 := by
  have : Fintype V := Fintype.ofFinite V
  have hlt : (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) <
      (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K)) :=
    (depth_idealOfVars_quotient_lt_card hH hH_bot hH_top).trans_eq depth_idealOfVars_self.symm
  exact Ideal.depth_fst_eq_succ_of_lt_of_exact (idealOfVars V K) H.subtype H.mkQ
    (LinearMap.exact_subtype_mkQ H) Subtype.val_injective H.mkQ_surjective hlt

private lemma le_idealOfVars_of_isHomogeneous_ne_top {K : Type u} {V : Type v} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    (hItop : I ≠ ⊤) : I ≤ idealOfVars V K := by
  classical
  intro f hf
  rw [← ker_constantCoeff, RingHom.mem_ker]
  let f0 : MvPolynomial V K := DirectSum.decompose (homogeneousSubmodule V K) f 0
  have hcc : constantCoeff f0 = constantCoeff f := by
    conv_rhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule V K) f, map_sum]
    rw [Finset.sum_eq_single 0]
    · intro p _ hp0
      have hdeg := (mem_homogeneousSubmodule p _).mp
        (DirectSum.decompose (homogeneousSubmodule V K) f p).property
      rw [constantCoeff_eq]; exact hdeg.coeff_eq_zero (by simpa using hp0.symm)
    · intro h0
      have hz : DirectSum.decompose (homogeneousSubmodule V K) f 0 = 0 :=
        DFinsupp.notMem_support_iff.mp h0
      dsimp [f0]; rw [hz]; simp
  have hC : f0 = C (constantCoeff f) := by
    have hf0_deg : f0.totalDegree = 0 :=
      (totalDegree_zero_iff_isHomogeneous (p := f0)).mpr
        ((mem_homogeneousSubmodule 0 f0).mp
          (DirectSum.decompose (homogeneousSubmodule V K) f 0).property)
    calc f0 = C (f0.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hf0_deg
      _ = C (constantCoeff f0) := by rw [constantCoeff_eq]
      _ = C (constantCoeff f) := by rw [hcc]
  exact by_contra fun hne ↦ hItop (Ideal.eq_top_of_isUnit_mem I (hC ▸ hI 0 hf)
    (IsUnit.map C (isUnit_iff_ne_zero.mpr hne)))

private lemma map_rename_subtype_val_ne_top {K : Type u} {V : Type v} [Field K] (v : V)
    {I' : Ideal (MvPolynomial {u : V // u ≠ v} K)}
    (hI' : I'.IsHomogeneous (homogeneousSubmodule {u : V // u ≠ v} K)) (hI'top : I' ≠ ⊤) :
    I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom ⊔
      Ideal.span {(X v : MvPolynomial V K)} ≠ ⊤ := by
  have hle' := le_idealOfVars_of_isHomogeneous_ne_top hI' hI'top
  refine ne_top_of_le_ne_top (isMaximal_idealOfVars V K).ne_top (sup_le ?_ (Ideal.span_le.mpr ?_))
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have hf' := hle' hf
    rw [← ker_constantCoeff, RingHom.mem_ker] at hf'
    rw [Ideal.mem_comap, ← ker_constantCoeff, RingHom.mem_ker]
    simpa [constantCoeff_rename] using hf'
  · rintro _ rfl; exact Ideal.subset_span (Set.mem_range_self v)

private lemma depth_subtype_lift_bridge {K : Type u} {V : Type v} [Field K] [Finite V] (v : V)
    {I' : Ideal (MvPolynomial {u : V // u ≠ v} K)}
    (hI' : I'.IsHomogeneous (homogeneousSubmodule {u : V // u ≠ v} K)) (hI'top : I' ≠ ⊤) :
    let VLift := ULift.{u} V
    let KLift := ULift.{v} K
    let vLift : VLift := ULift.up v
    ∃ (ILift' : Ideal (MvPolynomial {w : VLift // w ≠ vLift} KLift)),
      ILift'.IsHomogeneous (TauCeti.mvPolynomialGrade {w : VLift // w ≠ vLift} KLift) ∧
      ILift' ≠ ⊤ ∧
      (I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom).map
          (ringEquivULift (K := K) (V := V)).toRingHom =
        ILift'.map (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom ∧
      (I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom ⊔
          Ideal.span {(X v : MvPolynomial V K)}).map
          (ringEquivULift (K := K) (V := V)).toRingHom =
        ILift'.map (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom ⊔
          Ideal.span {(X vLift : MvPolynomial VLift KLift)} ∧
      (idealOfVars {u : V // u ≠ v} K).depth
          (ModuleCat.of _ (MvPolynomial {u : V // u ≠ v} K ⧸ I')) =
        (idealOfVars {w : VLift // w ≠ vLift} KLift).depth
          (ModuleCat.of _ (MvPolynomial {w : VLift // w ≠ vLift} KLift ⧸ ILift')) := by
  classical
  let V' := {u : V // u ≠ v}; let VLift := ULift.{u} V; let KLift := ULift.{v} K
  let vLift : VLift := ULift.up v
  let eV : ULift.{u} V' ≃ {w : VLift // w ≠ vLift} :=
    { toFun := fun ⟨⟨u, hu⟩⟩ ↦ ⟨ULift.up u, fun h ↦ hu (congrArg ULift.down h)⟩
      invFun := fun ⟨⟨u⟩, hu⟩ ↦ ULift.up ⟨u, fun h ↦ hu (congrArg ULift.up h)⟩
      left_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  let e' := (ringEquivULift (K := K) (V := V')).trans (renameEquiv KLift eV).toRingEquiv
  let ILift' := I'.map e'.toRingHom
  have hI'hom_sub : ILift'.IsHomogeneous (homogeneousSubmodule {w : VLift // w ≠ vLift} KLift) := by
    have h1 := isHomogeneous_map_ringEquivULift hI'
    rw [show ILift' = (I'.map (ringEquivULift (K := K) (V := V')).toRingHom).map
        (renameEquiv KLift eV).toRingEquiv.toRingHom from by
      dsimp [ILift', e']; rw [← Ideal.map_map]]
    refine isHomogeneous_map_ringEquiv (renameEquiv KLift eV).toRingEquiv (fun d g hg ↦ ?_) h1
    change (rename eV g).IsHomogeneous d
    exact isHomogeneous_rename_of_isHomogeneous eV hg
  have hILift' : ILift'.IsHomogeneous (TauCeti.mvPolynomialGrade {w : VLift // w ≠ vLift} KLift) :=
    isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade.mp hI'hom_sub
  have hILift'top : ILift' ≠ ⊤ := fun ht ↦ hI'top <| by
    have hcm := Ideal.comap_map_of_bijective e'.toRingHom e'.bijective (I := I')
    rw [show Ideal.map e'.toRingHom I' = ⊤ from ht, Ideal.comap_top] at hcm; exact hcm.symm
  let e := ringEquivULift (K := K) (V := V)
  have hcomm : e.toRingHom.comp (rename (Subtype.val : V' → V)).toRingHom =
      (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom.comp e'.toRingHom :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp [e, e', ringEquivULift])
      fun u ↦ by simp [e, e', eV, ringEquivULift_X]
  have hmapI : (I'.map (rename (Subtype.val : V' → V)).toRingHom).map e.toRingHom =
      ILift'.map (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom := by
    dsimp [ILift']; rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (fun φ ↦ I'.map φ) hcomm
  have hmapJ : (I'.map (rename (Subtype.val : V' → V)).toRingHom ⊔
        Ideal.span {(X v : MvPolynomial V K)}).map e.toRingHom =
      ILift'.map (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom ⊔
        Ideal.span {(X vLift : MvPolynomial VLift KLift)} := by
    rw [Ideal.map_sup, hmapI, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, ringEquivULift_X]
  have htr' : (idealOfVars V' K).depth (ModuleCat.of _ (MvPolynomial V' K ⧸ I')) =
      (idealOfVars {w : VLift // w ≠ vLift} KLift).depth
        (ModuleCat.of _ (MvPolynomial _ KLift ⧸ ILift')) := by
    have hmap_id : (idealOfVars V' K).map e'.toRingHom =
        idealOfVars {w : VLift // w ≠ vLift} KLift := by
      rw [idealOfVars, Ideal.map_span, idealOfVars]
      congr 1; ext p
      simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨eV (ULift.up a), by dsimp [e']; simp [ringEquivULift_X]⟩
      · rintro ⟨b, rfl⟩
        exact ⟨X (eV.symm b).down, ⟨(eV.symm b).down, rfl⟩, by
          dsimp [e']; simp [ringEquivULift_X, eV.apply_symm_apply]⟩
    let qEquiv' := Ideal.quotientEquiv I' ILift' e' rfl
    rw [← hmap_id]
    exact depth_map_ringEquiv e' (idealOfVars V' K) qEquiv'.toAddEquiv fun a m ↦ by
      change qEquiv' (Ideal.Quotient.mk I' a * m) = e' a • qEquiv' m
      exact map_mul qEquiv' (Ideal.Quotient.mk I' a) m
  exact ⟨ILift', hILift', hILift'top, hmapI, hmapJ, htr'⟩

/-- Extending a homogeneous ideal `I'` from `{u : V // u ≠ v}` to `V` increases the
`idealOfVars`-depth of its quotient by `1`. -/
theorem depth_idealOfVars_quotient_map_rename_subtype_val {K : Type u} {V : Type v} [Field K]
    [Finite V] (v : V) {I' : Ideal (MvPolynomial {u : V // u ≠ v} K)}
    (hI' : I'.IsHomogeneous (homogeneousSubmodule {u : V // u ≠ v} K)) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom)) =
      (idealOfVars {u : V // u ≠ v} K).depth
        (ModuleCat.of (MvPolynomial {u : V // u ≠ v} K)
          (MvPolynomial {u : V // u ≠ v} K ⧸ I')) + 1 := by
  by_cases hI'top : I' = ⊤
  · subst hI'top; rw [Ideal.map_top]
    have : Subsingleton (MvPolynomial V K ⧸ (⊤ : Ideal (MvPolynomial V K))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton (MvPolynomial {u : V // u ≠ v} K ⧸
        (⊤ : Ideal (MvPolynomial {u : V // u ≠ v} K))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Ideal.depth_eq_top_of_subsingleton, Ideal.depth_eq_top_of_subsingleton, top_add]
  · classical
    have : Fintype V := Fintype.ofFinite V
    obtain ⟨ILift', hILift', hILift'top, hmapI, _, htr'⟩ := depth_subtype_lift_bridge v hI' hI'top
    let VLift := ULift.{u} V; let KLift := ULift.{v} K; let vLift : VLift := ULift.up v
    have hILift'sub := isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade.mpr hILift'
    have hItop : (I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom).map
        (ringEquivULift (K := K) (V := V)).toRingHom ≠ ⊤ := by
      rw [hmapI]
      exact fun h ↦ map_rename_subtype_val_ne_top vLift hILift'sub hILift'top
        (top_le_iff.mp (h ▸ le_sup_left))
    let M₁ := TauCeti.quotientIdealObj VLift KLift
      (Ideal.map (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom ILift')
      (TauCeti.isHomogeneous_map_rename Subtype.val hILift')
    let M₂ := TauCeti.quotientIdealObj {w : VLift // w ≠ vLift} KLift ILift' hILift'
    have : Nontrivial M₁ := Ideal.Quotient.nontrivial_iff.mpr (hmapI ▸ hItop)
    have : Nontrivial M₂ := Ideal.Quotient.nontrivial_iff.mpr hILift'top
    have h_eq := enat_depth_add_of_polyPd_add (M₁ := M₁) (M₂ := M₂) 0 0
      (congrArg (· + (0 : WithBot ℕ))
        (TauCeti.polyPd_quotientIdealObj_rename_subtype_val vLift ILift' hILift'))
      (card_subtype_ne vLift)
    rw [Nat.cast_zero, add_zero, add_zero] at h_eq
    rw [depth_idealOfVars_quotient_eq_lift, htr']
    exact (congrArg (fun J ↦ (idealOfVars VLift KLift).depth
      (ModuleCat.of (MvPolynomial VLift KLift) (MvPolynomial VLift KLift ⧸ J))) hmapI).trans h_eq

/-- Extending any homogeneous ideal `I'` from `{u : V // u ≠ v}` to `V` increases its
`idealOfVars`-depth as a module by `1`. -/
theorem depth_idealOfVars_ideal_map_rename_subtype_val {K : Type u} {V : Type v} [Field K]
    [Finite V] (v : V) {I' : Ideal (MvPolynomial {u : V // u ≠ v} K)}
    (hI' : I'.IsHomogeneous (homogeneousSubmodule {u : V // u ≠ v} K)) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K)
        (I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom :
          Ideal (MvPolynomial V K))) =
      (idealOfVars {u : V // u ≠ v} K).depth
        (ModuleCat.of (MvPolynomial {u : V // u ≠ v} K) I') + 1 := by
  classical
  let S := MvPolynomial V K; let S' := MvPolynomial {u : V // u ≠ v} K
  let I : Ideal S := I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
  by_cases hI'bot : I' = ⊥
  · subst hI'bot
    have hIbot : I = ⊥ := by simp [I]
    have : Subsingleton I := hIbot ▸ inferInstanceAs (Subsingleton (⊥ : Ideal S))
    have : Subsingleton (⊥ : Ideal S') := inferInstance
    rw [Ideal.depth_eq_top_of_subsingleton, Ideal.depth_eq_top_of_subsingleton, top_add]
  · by_cases hI'top : I' = ⊤
    · subst hI'top
      have hItop : I = ⊤ := Ideal.map_top _
      have : Fintype V := Fintype.ofFinite V
      let eS : I ≃ₗ[S] S := (LinearEquiv.ofEq I ⊤ hItop).trans Submodule.topEquiv
      let eS' : (⊤ : Ideal S') ≃ₗ[S'] S' := Submodule.topEquiv
      rw [Ideal.depth_eq_of_linearEquiv _ eS, Ideal.depth_eq_of_linearEquiv _ eS',
        depth_idealOfVars_self, depth_idealOfVars_self, card_subtype_ne v, Nat.cast_add,
        Nat.cast_one]
    · have hIbot : I ≠ ⊥ := fun hb ↦ hI'bot <| by
        rw [Submodule.eq_bot_iff] at hb ⊢
        exact fun x hx ↦ MvPolynomial.rename_injective Subtype.val Subtype.val_injective
          (hb _ (Ideal.mem_map_of_mem _ hx))
      have hItop : I ≠ ⊤ := fun ht ↦
        map_rename_subtype_val_ne_top v hI' hI'top (top_le_iff.mp (ht ▸ le_sup_left))
      have hIhom : I.IsHomogeneous (homogeneousSubmodule V K) := by
        rw [isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade]
        exact TauCeti.isHomogeneous_map_rename Subtype.val
          (isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade.mp hI')
      rw [depth_idealOfVars_ideal_eq_depth_quotient_add_one hIhom hIbot hItop,
        depth_idealOfVars_ideal_eq_depth_quotient_add_one hI' hI'bot hI'top,
        depth_idealOfVars_quotient_map_rename_subtype_val v hI']

/-- Extending a homogeneous ideal `I'` from `{u : V // u ≠ v}` to `V` and adjoining `(X v)` leaves
the `idealOfVars`-depth of the quotient unchanged. -/
theorem depth_idealOfVars_quotient_map_rename_subtype_val_sup_X {K : Type u} {V : Type v} [Field K]
    [Finite V] (v : V) {I' : Ideal (MvPolynomial {u : V // u ≠ v} K)}
    (hI' : I'.IsHomogeneous (homogeneousSubmodule {u : V // u ≠ v} K)) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸
          (I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom ⊔
            Ideal.span {X v}))) =
      (idealOfVars {u : V // u ≠ v} K).depth
        (ModuleCat.of (MvPolynomial {u : V // u ≠ v} K)
          (MvPolynomial {u : V // u ≠ v} K ⧸ I')) := by
  by_cases hI'top : I' = ⊤
  · subst hI'top; rw [Ideal.map_top, top_sup_eq]
    have : Subsingleton (MvPolynomial V K ⧸ (⊤ : Ideal (MvPolynomial V K))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton (MvPolynomial {u : V // u ≠ v} K ⧸
        (⊤ : Ideal (MvPolynomial {u : V // u ≠ v} K))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Ideal.depth_eq_top_of_subsingleton, Ideal.depth_eq_top_of_subsingleton]
  · classical
    have : Fintype V := Fintype.ofFinite V
    obtain ⟨ILift', hILift', hILift'top, _, hmapJ, htr'⟩ := depth_subtype_lift_bridge v hI' hI'top
    let VLift := ULift.{u} V; let KLift := ULift.{v} K; let vLift : VLift := ULift.up v
    have hILift'sub := isHomogeneous_homogeneousSubmodule_iff_mvPolynomialGrade.mpr hILift'
    have hJtop : (I'.map (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom ⊔
        Ideal.span {(X v : MvPolynomial V K)}).map
        (ringEquivULift (K := K) (V := V)).toRingHom ≠ ⊤ := by
      rw [hmapJ]; exact map_rename_subtype_val_ne_top vLift hILift'sub hILift'top
    let M₁ := TauCeti.quotientIdealObj VLift KLift
      (Ideal.map (rename (Subtype.val : {w : VLift // w ≠ vLift} → VLift)).toRingHom ILift' ⊔
        Ideal.span {(X vLift : MvPolynomial VLift KLift)})
      ((TauCeti.isHomogeneous_map_rename Subtype.val hILift').sup
        (TauCeti.isHomogeneous_span_X vLift))
    let M₂ := TauCeti.quotientIdealObj {w : VLift // w ≠ vLift} KLift ILift' hILift'
    have : Nontrivial M₁ := Ideal.Quotient.nontrivial_iff.mpr (hmapJ ▸ hJtop)
    have : Nontrivial M₂ := Ideal.Quotient.nontrivial_iff.mpr hILift'top
    have h_eq := enat_depth_add_of_polyPd_add (M₁ := M₁) (M₂ := M₂) 0 1
      (by
        rw [Nat.cast_zero, add_zero]
        exact TauCeti.polyPd_quotientIdealObj_rename_subtype_val_sup_X vLift ILift' hILift')
      (card_subtype_ne vLift)
    rw [Nat.cast_zero, Nat.cast_one, add_zero] at h_eq
    have h_ne_top {W : Type (max u v)} [Fintype W]
        (M : TauCeti.GradedModuleCat.{max u v} (TauCeti.mvPolynomialGrade W KLift))
        [Module.Finite (MvPolynomial W KLift) M] [Nontrivial M] :
        (idealOfVars W KLift).depth (ModuleCat.of (MvPolynomial W KLift) M) ≠ ⊤ := by
      have hab := TauCeti.polyPd_add_depth_eq_card M
      intro htop
      change WithBot.map Nat.cast (TauCeti.polyPd M) +
          ((idealOfVars W KLift).depth (ModuleCat.of (MvPolynomial W KLift) M) :
            WithBot ℕ∞) = _ at hab
      rw [htop] at hab
      cases hp : TauCeti.polyPd M with
      | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M).mp hp) (not_subsingleton M)
      | coe p =>
        rw [hp] at hab
        have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((Fintype.card W : ℕ∞) : WithBot ℕ∞) := by
          simpa using hab
        exact ENat.top_ne_natCast _ (WithBot.coe_eq_coe.mp h1)
    have hne₁ := h_ne_top M₁
    have hne₂ := h_ne_top M₂
    have h_eq' : (idealOfVars VLift KLift).depth (ModuleCat.of (MvPolynomial VLift KLift) M₁) =
        (idealOfVars {w : VLift // w ≠ vLift} KLift).depth
          (ModuleCat.of (MvPolynomial {w : VLift // w ≠ vLift} KLift) M₂) := by
      cases hd₁ : (idealOfVars VLift KLift).depth (ModuleCat.of (MvPolynomial VLift KLift) M₁) with
      | top => exact absurd hd₁ hne₁
      | coe d₁ =>
        cases hd₂ : (idealOfVars {w : VLift // w ≠ vLift} KLift).depth
            (ModuleCat.of (MvPolynomial {w : VLift // w ≠ vLift} KLift) M₂) with
        | top => exact absurd hd₂ hne₂
        | coe d₂ =>
          rw [hd₁, hd₂] at h_eq
          exact congrArg Nat.cast (by
            have h : ((d₁ + 1 : ℕ) : ℕ∞) = ((d₂ + 1 : ℕ) : ℕ∞) := by simpa using h_eq
            have h' := ENat.natCast_inj.mp h
            omega)
    rw [depth_idealOfVars_quotient_eq_lift, htr']
    exact (congrArg (fun J ↦ (idealOfVars VLift KLift).depth
      (ModuleCat.of (MvPolynomial VLift KLift) (MvPolynomial VLift KLift ⧸ J))) hmapJ).trans h_eq'

end IdealDepthLaws

/-! ### 4. Codimension-1 depth bound -/

section CodimensionOneBound

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def quotSMulTopQuotientEquiv {R : Type*} [CommRing R]
    (H : Ideal R) (a : R) :
    QuotSMulTop a (R ⧸ H) ≃ₗ[R] R ⧸ (H ⊔ Ideal.span {a}) := by
  let π : R ⧸ H →ₗ[R] R ⧸ (H ⊔ Ideal.span {a}) :=
    Submodule.factor (le_sup_left : H ≤ H ⊔ Ideal.span {a})
  have hsurj : Function.Surjective π := Submodule.factor_surjective _
  have hker : LinearMap.ker π = a • (⊤ : Submodule R (R ⧸ H)) := by
    ext x
    induction x using Submodule.Quotient.induction_on with | H r =>
    rw [LinearMap.mem_ker]
    change Submodule.mkQ (H ⊔ Ideal.span {a}) r = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨h, hh, b, hb, hbr⟩ ↦ ?_, fun ⟨y, _, hy⟩ ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨Submodule.Quotient.mk s, trivial, ?_⟩
      change Submodule.Quotient.mk (a * s) = (Submodule.Quotient.mk r : R ⧸ H)
      rw [Submodule.Quotient.eq]
      exact (show a * s - r = -h by rw [← hbr]; ring) ▸ H.neg_mem hh
    · induction y using Submodule.Quotient.induction_on with | H s =>
      change Submodule.Quotient.mk (a * s) = (Submodule.Quotient.mk r : R ⧸ H) at hy
      rw [Submodule.Quotient.eq] at hy
      have hmem : r - a * s ∈ H := (show r - a * s = -(a * s - r) by ring) ▸ H.neg_mem hy
      exact ⟨r - a * s, hmem, a * s, Ideal.mem_span_singleton'.mpr ⟨s, mul_comm s a⟩, by ring⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)

private noncomputable def aevalNePolynomial {K : Type u} {V : Type v} [CommRing K] (v : V) :
    MvPolynomial V K →+* Polynomial K :=
  (aeval fun u : V ↦ by classical exact if u = v then Polynomial.X else 0).toRingHom

private lemma ker_aevalNePolynomial {K : Type u} {V : Type v} [CommRing K] (v : V) :
    Function.Surjective (aevalNePolynomial (K := K) v) ∧
      RingHom.ker (aevalNePolynomial (K := K) v) = coordVarIdeal K {u : V | u ≠ v} := by
  classical
  let φ := aevalNePolynomial (K := K) v
  let ψ : Polynomial K →+* MvPolynomial V K := Polynomial.eval₂RingHom C (X v)
  have hφψ : ∀ f : Polynomial K, φ (ψ f) = f := fun f ↦ by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c =>
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
        φ, aevalNePolynomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X,
        ↓reduceIte]
      rw [Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
  have hsub : ∀ g : MvPolynomial V K, g - ψ (φ g) ∈ coordVarIdeal K {u : V | u ≠ v} := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C c =>
      have hc : ψ (φ (C c)) = C c := by simp [ψ, φ, aevalNePolynomial]
      rw [hc, sub_self]; exact Submodule.zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hp hq
    | mul_X p u hp =>
      by_cases huv : u = v
      · subst huv
        have hmul : ψ (φ (p * X u)) = ψ (φ p) * X u := by
          simp only [φ, aevalNePolynomial, ψ, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            aeval_X, ↓reduceIte, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [hmul, ← sub_mul]; exact Ideal.mul_mem_right _ _ hp
      · have hzero : φ (p * X u) = 0 := by simp [φ, aevalNePolynomial, huv]
        rw [hzero, map_zero, sub_zero, coordVarIdeal_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨u, huv, rfl⟩)
  refine ⟨fun f ↦ ⟨ψ f, hφψ f⟩, le_antisymm ?_ ?_⟩
  · intro g hg
    rw [RingHom.mem_ker] at hg
    have h := hsub g
    rwa [hg, map_zero, sub_zero] at h
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp [aevalNePolynomial, RingHom.mem_ker, Set.mem_ofPred_eq.mp hu]

private lemma ringKrullDim_quotient_localization_le_one {K : Type u} {V : Type v} [Field K]
    (v : V) {p : Ideal (MvPolynomial V K)} (hp : p.IsPrime)
    (hm' : coordVarIdeal K {u : V | u ≠ v} ≤ p) (hp_le : p ≤ idealOfVars V K) :
    ringKrullDim (Localization.AtPrime (idealOfVars V K) ⧸
      p.map (algebraMap (MvPolynomial V K) (Localization.AtPrime (idealOfVars V K)))) ≤ 1 := by
  classical
  let S := MvPolynomial V K; let 𝔪 := idealOfVars V K; let Rₘ := Localization.AtPrime 𝔪
  let pₘ := p.map (algebraMap S Rₘ)
  obtain ⟨hφ_surj, hφ_ker⟩ := ker_aevalNePolynomial (K := K) v
  let φ := aevalNePolynomial (K := K) v
  change ringKrullDim (Rₘ ⧸ pₘ) ≤ 1
  rw [ringKrullDim]
  refine iSup_le fun l ↦ ?_
  let f₁ : PrimeSpectrum (Rₘ ⧸ pₘ) → PrimeSpectrum Rₘ := PrimeSpectrum.comap (Ideal.Quotient.mk pₘ)
  let f₂ : PrimeSpectrum Rₘ → PrimeSpectrum S := PrimeSpectrum.comap (algebraMap S Rₘ)
  have hf₁ : StrictMono f₁ := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
  have hf₂ : StrictMono f₂ := fun q₁ q₂ hlt ↦ by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hlt ⊢
    change q₁.asIdeal.under S < q₂.asIdeal.under S
    exact lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦
      hlt.ne ((IsLocalization.orderEmbedding 𝔪.primeCompl Rₘ).inj' heq)
  have hp_under : pₘ.under S = p :=
    IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl Rₘ hp
      (Set.disjoint_compl_left_iff_subset.mpr hp_le)
  have hker_le (i : Fin (l.length + 1)) : RingHom.ker φ ≤ (f₂ (f₁ (l i))).asIdeal := by
    rw [hφ_ker]
    refine hm'.trans ?_
    rw [← hp_under]
    exact Ideal.comap_mono (by
      have h := Ideal.ker_le_comap (Ideal.Quotient.mk pₘ) (K := (l i).asIdeal)
      rwa [Ideal.mk_ker] at h)
  let g : PrimeSpectrum S → PrimeSpectrum (Polynomial K) := fun q ↦
    if hq : RingHom.ker φ ≤ q.asIdeal then
      ⟨q.asIdeal.map φ, Ideal.map_isPrime_of_surjective hφ_surj hq⟩
    else ⊥
  have hg_mono : ∀ i j : Fin (l.length + 1), i < j → g (f₂ (f₁ (l i))) < g (f₂ (f₁ (l j))) := by
    intro i j hij
    have hlt := hf₂ (hf₁ (l.strictMono hij))
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hlt
    have hi : (g (f₂ (f₁ (l i)))).asIdeal = (f₂ (f₁ (l i))).asIdeal.map φ := by
      simp [g, hker_le i]
    have hj : (g (f₂ (f₁ (l j)))).asIdeal = (f₂ (f₁ (l j))).asIdeal.map φ := by
      simp [g, hker_le j]
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal, hi, hj]
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
    have h1 := Ideal.comap_map_of_surjective φ hφ_surj (f₂ (f₁ (l i))).asIdeal
    have h2 := Ideal.comap_map_of_surjective φ hφ_surj (f₂ (f₁ (l j))).asIdeal
    rw [heq, ← RingHom.ker_eq_comap_bot, sup_of_le_left (hker_le i)] at h1
    rw [← RingHom.ker_eq_comap_bot, sup_of_le_left (hker_le j)] at h2
    exact h1.symm.trans h2
  let l' : LTSeries (PrimeSpectrum (Polynomial K)) :=
    RelSeries.mk l.length (fun i ↦ g (f₂ (f₁ (l i)))) fun _ ↦ hg_mono _ _ Fin.castSucc_lt_succ
  have hdim1 : ringKrullDim (Polynomial K) ≤ 1 := by
    rw [← Nat.cast_one, ← Ring.krullDimLE_iff]; infer_instance
  exact (Order.LTSeries.length_le_krullDim l').trans hdim1

/-- **Codimension-1 depth bound.** Over a field `K` and finite variable type `V`, for any
homogeneous ideal `H` of `S = MvPolynomial V K` and any variable `v : V`,
`depth_𝔪 (S ⧸ H) ≤ depth_{𝔪'} (S ⧸ H) + 1`, where `𝔪 = idealOfVars V K` and
`𝔪' = coordVarIdeal K {u : V | u ≠ v}`. -/
theorem depth_idealOfVars_quotient_le_coordVarIdeal_ne_add_one {K : Type u} {V : Type v}
    [Field K] [Finite V] (v : V) {H : Ideal (MvPolynomial V K)}
    (hH : H.IsHomogeneous (homogeneousSubmodule V K)) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) ≤
      (coordVarIdeal K {u : V | u ≠ v}).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) + 1 := by
  let S := MvPolynomial V K; let 𝔪 := idealOfVars V K; let 𝔪' := coordVarIdeal K {u : V | u ≠ v}
  change 𝔪.depth (ModuleCat.of S (S ⧸ H)) ≤ 𝔪'.depth (ModuleCat.of S (S ⧸ H)) + 1
  by_cases htop : 𝔪'.depth (ModuleCat.of S (S ⧸ H)) = ⊤
  · rw [htop, top_add]; exact le_top
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
  suffices key : ∀ (k : ℕ) (H : Ideal S), H.IsHomogeneous (homogeneousSubmodule V K) →
      𝔪'.depth (ModuleCat.of S (S ⧸ H)) = (k : ℕ∞) →
      𝔪.depth (ModuleCat.of S (S ⧸ H)) ≤ (k : ℕ∞) + 1 from ht ▸ key t H hH ht.symm
  intro k
  induction k with
  | zero =>
    intro H hH h0
    rw [Nat.cast_zero] at h0
    obtain ⟨p, hp_ass, hm'p⟩ :=
      (𝔪'.depth_eq_zero_iff_exists_associatedPrimes (ModuleCat.of S (S ⧸ H))).mp h0
    have hp_prime : p.IsPrime := hp_ass.isPrime
    have hp_le : p ≤ 𝔪 := le_idealOfVars_of_isHomogeneous_ne_top
      (hH.isHomogeneous_of_mem_associatedPrimes_quotient hp_ass) hp_prime.ne_top
    let Rₘ := Localization.AtPrime 𝔪
    let Mₘ := LocalizedModule 𝔪.primeCompl (S ⧸ H)
    let pₘ := p.map (algebraMap S Rₘ)
    have hp_under : pₘ.comap (algebraMap S Rₘ) = p :=
      IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl Rₘ hp_prime
        (Set.disjoint_compl_left_iff_subset.mpr hp_le)
    have hpₘ_ass : pₘ ∈ associatedPrimes Rₘ Mₘ := by
      open Module.associatedPrimes in
      exact mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
        𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl (S ⧸ H)) pₘ
        (hp_under ▸ hp_ass)
    have hdepth_le_loc : 𝔪.depth (ModuleCat.of S (S ⧸ H)) ≤
        IsLocalRing.depth (ModuleCat.of Rₘ Mₘ) := by
      have : 𝔪.IsPrime := (isMaximal_idealOfVars V K).isPrime
      exact (Ideal.le_depth_iff_forall_prime 𝔪 (ModuleCat.of S (S ⧸ H))).mp le_rfl 𝔪 le_rfl
    have hloc_le_dim : (IsLocalRing.depth (ModuleCat.of Rₘ Mₘ) : WithBot ℕ∞) ≤
        ringKrullDim (Rₘ ⧸ pₘ) :=
      IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime hpₘ_ass
    have hdim_le : ringKrullDim (Rₘ ⧸ pₘ) ≤ 1 :=
      ringKrullDim_quotient_localization_le_one v hp_prime hm'p hp_le
    simpa only [Nat.cast_zero, zero_add] using
      WithBot.coe_le_coe.mp ((WithBot.coe_le_coe.mpr hdepth_le_loc).trans
        (hloc_le_dim.trans hdim_le))
  | succ k ih =>
    intro H hH hk
    have hH_top : H ≠ ⊤ := fun htop_H ↦ by
      subst htop_H
      have : Subsingleton (S ⧸ (⊤ : Ideal S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      rw [Ideal.depth_eq_top_of_subsingleton] at hk; exact ENat.top_ne_natCast (k + 1) hk
    have : Nontrivial (S ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr hH_top
    have hfin : (associatedPrimes S (S ⧸ H)).Finite := associatedPrimes.finite S (S ⧸ H)
    let s : Finset (Ideal S) := hfin.toFinset
    have hs_ne : s.Nonempty := let ⟨p, hp⟩ := associatedPrimes.nonempty S (S ⧸ H)
      ⟨p, hfin.mem_toFinset.mpr hp⟩
    have hs_prime : ∀ p ∈ s, p.IsPrime ∧ p.IsHomogeneous (homogeneousSubmodule V K) := by
      intro p hp; have hpass := hfin.mem_toFinset.mp hp
      exact ⟨hpass.isPrime, hH.isHomogeneous_of_mem_associatedPrimes_quotient hpass⟩
    have hs_not : ∀ p ∈ s, ¬ 𝔪' ≤ p := by
      intro p hp hle
      have h0 : 𝔪'.depth (ModuleCat.of S (S ⧸ H)) = 0 :=
        (𝔪'.depth_eq_zero_iff_exists_associatedPrimes _).mpr ⟨p, hfin.mem_toFinset.mp hp, hle⟩
      rw [hk] at h0
      exact Nat.succ_ne_zero k (ENat.natCast_inj.mp h0)
    have hm'_irr : 𝔪' ≤ (HomogeneousIdeal.irrelevant (homogeneousSubmodule V K)).toIdeal := by
      rw [irrelevant_homogeneousSubmodule_eq_idealOfVars]
      exact (coordVarIdeal_mono K (Set.subset_univ _)).trans_eq (coordVarIdeal_univ K)
    obtain ⟨d, _, a, ha_deg, ha_mem, ha_not⟩ :=
      Ideal.exists_homogeneous_notMem_of_isHomogeneous_le_irrelevant
        (isSquarefreeMonomialIdeal_coordVarIdeal K {u : V | u ≠ v}).isHomogeneous hm'_irr
        hs_ne hs_prime hs_not
    have ha_reg : IsSMulRegular (S ⧸ H) a := by
      by_contra hnot
      have ha_u : a ∈ ⋃ p ∈ associatedPrimes S (S ⧸ H), (p : Set S) := by
        rw [biUnion_associatedPrimes_eq_compl_regular S (S ⧸ H)]; exact hnot
      rw [Set.mem_iUnion₂] at ha_u; obtain ⟨p, hp_ass, hap⟩ := ha_u
      exact ha_not p (hfin.mem_toFinset.mpr hp_ass) hap
    let eQ := quotSMulTopQuotientEquiv H a
    have hH'_hom : (H ⊔ Ideal.span {a}).IsHomogeneous (homogeneousSubmodule V K) :=
      hH.sup (Ideal.homogeneous_span _ {a} fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ ⟨d, ha_deg⟩)
    have hm'_red := 𝔪'.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S (S ⧸ H)) ha_mem ha_reg
    rw [Ideal.depth_eq_of_linearEquiv 𝔪' eQ, hk] at hm'_red
    have hk' : 𝔪'.depth (ModuleCat.of S (S ⧸ (H ⊔ Ideal.span {a}))) = (k : ℕ∞) := by
      cases hd_q : 𝔪'.depth (ModuleCat.of S (S ⧸ (H ⊔ Ideal.span {a}))) with
      | top => rw [hd_q, top_add] at hm'_red; exact absurd hm'_red (ENat.top_ne_natCast _)
      | coe t =>
        rw [hd_q] at hm'_red
        rw [← Nat.cast_one, ← Nat.cast_add, ENat.natCast_inj] at hm'_red
        exact congrArg Nat.cast (by omega)
    have ha_m : a ∈ 𝔪 :=
      (coordVarIdeal_mono K (Set.subset_univ _) |>.trans_eq (coordVarIdeal_univ K)) ha_mem
    have hm_red := 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S (S ⧸ H)) ha_m ha_reg
    rw [Ideal.depth_eq_of_linearEquiv 𝔪 eQ] at hm_red
    rw [← hm_red]
    gcongr
    exact ih (H ⊔ Ideal.span {a}) hH'_hom hk'

end CodimensionOneBound

end MvPolynomial
