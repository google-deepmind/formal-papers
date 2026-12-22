/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Algebra.Polynomial.Map.ZMod

/-!
# Intrinsic Field Index and Hensel's Common Index Divisor Criterion

For any number field $K$, the set of integral primitive elements
$\{\theta \in \mathcal{O}_K : K = \mathbb{Q}(\theta)\}$ is nonempty, and the **field index**
$$
i(K) = \gcd\bigl\{ [\mathcal{O}_K : \mathbb{Z}[\theta]] \bigm|
  \theta \in \mathcal{O}_K,\, K = \mathbb{Q}(\theta) \bigr\}
$$
is a positive natural number dividing every primitive-element index. A rational prime $p$ is a
common index divisor of $K$ if and only if $p \mid i(K)$, and the $p$-adic valuation of $i(K)$ is
the minimum of $v_p([\mathcal{O}_K : \mathbb{Z}[\theta]])$ over all integral primitive elements
$\theta$ of $K$. Monogenic number fields satisfy $i(K) = 1$ (in particular $i(\mathbb{Q}) = 1$ and
$i(\mathbb{Q}(i)) = 1$).

By **Hensel's criterion**, a rational prime $p$ is a common index divisor of $K$ if and only if
for some residue degree $d > 0$ there are strictly more prime ideals of $\mathcal{O}_K$ above $p$
with residue degree $d$ than there are monic irreducible polynomials of degree $d$ over
$\mathbb{F}_p$. Equivalently, $p \nmid i(K)$ if and only if the prime count above $p$ at every
positive residue degree $d$ is bounded by the number of monic irreducibles of degree $d$ over
$\mathbb{F}_p$.

## Main declarations

* `PaperLib.NumberField.nonempty_integralPrimitiveElement`: every number field admits an integral
  primitive element.
* `PaperLib.NumberField.fieldIndex`, `PaperLib.NumberField.fieldIndex_def`: the intrinsic field
  index $i(K)$ as the positive generator of the ideal spanned by all primitive-element indices.
* `PaperLib.NumberField.fieldIndex_pos`, `PaperLib.NumberField.fieldIndex_ne_zero`: positivity
  and nonvanishing of $i(K)$.
* `PaperLib.NumberField.dvd_fieldIndex_iff`, `PaperLib.NumberField.fieldIndex_dvd_index`:
  universal divisibility characterization of $i(K)$.
* `PaperLib.NumberField.isCommonIndexDivisor_iff_dvd_fieldIndex`,
  `PaperLib.NumberField.fieldIndex_eq_one_iff`: $p$ is a common index divisor of $K$ if and only
  if $p \mid i(K)$, and $i(K) = 1$ if and only if $K$ has no prime common index divisor.
* `PaperLib.NumberField.padicValNat_fieldIndex_le`,
  `PaperLib.NumberField.exists_padicValNat_index_eq_fieldIndex`,
  `PaperLib.NumberField.padicValNat_fieldIndex_eq_iff`: $p$-adic valuation characterization of
  $i(K)$ as the minimum $p$-adic valuation of $[\mathcal{O}_K : \mathbb{Z}[\theta]]$.
* `PaperLib.NumberField.fieldIndex_eq_one_of_isMonogenic`,
  `PaperLib.NumberField.not_isMonogenic_of_fieldIndex_ne_one`: monogenicity forces $i(K) = 1$.
* `PaperLib.NumberField.fieldIndex_rat`, `PaperLib.NumberField.fieldIndex_cyclotomicField_four`:
  concrete evaluations $i(\mathbb{Q}) = 1$ and $i(\mathbb{Q}(i)) = 1$.
* `PaperLib.NumberField.isCommonIndexDivisor_iff_exists_ncard_lt_ncard`,
  `PaperLib.NumberField.not_isCommonIndexDivisor_of_forall_ncard_le`: Hensel's common index
  divisor criterion and its sufficiency direction.
* `PaperLib.NumberField.not_dvd_fieldIndex_iff_forall_ncard_le`,
  `PaperLib.NumberField.dvd_fieldIndex_iff_exists_ncard_lt`: field-index formulations of
  Hensel's criterion.

## References

* Lhoussain El Fadil, István Gaál, *On the monogenity of quartic number fields defined by
  $x^4+ax^2+b$*, arXiv:2204.03226 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped NumberField nonZeroDivisors
open Ideal Polynomial TauCeti.NumberField

namespace PaperLib.NumberField

/-! ### Nonemptiness of integral primitive elements and definition of `fieldIndex` -/

/-- Every number field `K` admits at least one integral primitive element, obtained by clearing
rational denominators of a primitive element of `K / ℚ`. -/
theorem nonempty_integralPrimitiveElement (K : Type*) [Field K] [_root_.NumberField K] :
    Nonempty (IntegralPrimitiveElement K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨⟨θ, ⟨m, ⟨n, hn0, rfl⟩⟩⟩, hθm⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) α
  have hmne : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn0)
  have hcoe : (θ : K) = α * algebraMap ℚ K (n : ℚ) := by
    simpa [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap,
      IsScalarTower.algebraMap_eq ℤ (𝓞 K) K] using hθm.symm
  have hadj : IntermediateField.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [hcoe, IntermediateField.adjoin_simple_mul_algebraMap α (n : ℚ) hmne]
    exact hα
  exact ⟨⟨θ, (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp hadj⟩⟩

/-- The intrinsic **field index** `i(K)` of a number field `K`, defined as the greatest common
divisor of the indices `[𝓞 K : ℤ[θ]]` as `θ` ranges over all integral primitive elements of
`K`. -/
noncomputable def fieldIndex (K : Type*) [Field K] [_root_.NumberField K] : ℕ :=
  (Submodule.IsPrincipal.generator
    (Ideal.span { n : ℤ | ∃ θ : IntegralPrimitiveElement K, (θ.index : ℤ) = n })).natAbs

/-- The defining formula for `fieldIndex K` as the nonnegative generator of the ideal in `ℤ`
spanned by all primitive-element indices. -/
theorem fieldIndex_def (K : Type*) [Field K] [_root_.NumberField K] :
    fieldIndex K =
      (Submodule.IsPrincipal.generator
        (Ideal.span { n : ℤ | ∃ θ : IntegralPrimitiveElement K, (θ.index : ℤ) = n })).natAbs := by
  rfl

section FieldIndexAPI

variable {K : Type*} [Field K] [_root_.NumberField K]

/-- A natural number `d` divides `fieldIndex K` if and only if `d` divides `θ.index` for every
integral primitive element `θ` of `K`. -/
theorem dvd_fieldIndex_iff {d : ℕ} :
    d ∣ fieldIndex K ↔ ∀ θ : IntegralPrimitiveElement K, d ∣ θ.index := by
  let S : Set ℤ := { n : ℤ | ∃ θ : IntegralPrimitiveElement K, (θ.index : ℤ) = n }
  let g : ℤ := Submodule.IsPrincipal.generator (Ideal.span S)
  have hspan : Ideal.span S = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator (Ideal.span S)).symm
  calc
    d ∣ fieldIndex K ↔ (d : ℤ) ∣ g := by
      rw [fieldIndex_def, ← Int.natCast_dvd]
    _ ↔ Ideal.span {g} ≤ Ideal.span {(d : ℤ)} :=
      Ideal.span_singleton_le_span_singleton.symm
    _ ↔ Ideal.span S ≤ Ideal.span {(d : ℤ)} := by rw [hspan]
    _ ↔ S ⊆ Ideal.span {(d : ℤ)} := Ideal.span_le
    _ ↔ ∀ n ∈ S, (d : ℤ) ∣ n := by
      simp only [Set.subset_def, SetLike.mem_coe, Ideal.mem_span_singleton]
    _ ↔ ∀ θ : IntegralPrimitiveElement K, d ∣ θ.index := by
      refine ⟨fun h θ ↦ Int.natCast_dvd_natCast.mp (h _ ⟨θ, rfl⟩), ?_⟩
      rintro h n ⟨θ, rfl⟩
      exact Int.natCast_dvd_natCast.mpr (h θ)

/-- The intrinsic field index `fieldIndex K` divides the index `θ.index` of every integral
primitive element `θ` of `K`. -/
theorem fieldIndex_dvd_index (θ : IntegralPrimitiveElement K) : fieldIndex K ∣ θ.index :=
  dvd_fieldIndex_iff.mp dvd_rfl θ

/-- The intrinsic field index `fieldIndex K` is strictly positive. -/
theorem fieldIndex_pos : 0 < fieldIndex K := by
  obtain ⟨θ₀⟩ := nonempty_integralPrimitiveElement K
  exact Nat.pos_of_dvd_of_pos (fieldIndex_dvd_index θ₀) θ₀.index_pos

/-- The intrinsic field index `fieldIndex K` is nonzero. -/
theorem fieldIndex_ne_zero : fieldIndex K ≠ 0 :=
  fieldIndex_pos.ne'

/-- A natural number `p` is a common index divisor of `K` if and only if `p` divides
`fieldIndex K`. -/
theorem isCommonIndexDivisor_iff_dvd_fieldIndex {p : ℕ} :
    IsCommonIndexDivisor p K ↔ p ∣ fieldIndex K := by
  rw [isCommonIndexDivisor_iff, dvd_fieldIndex_iff]

/-- The field index equals `1` if and only if `K` has no prime common index divisor. -/
theorem fieldIndex_eq_one_iff :
    fieldIndex K = 1 ↔ ∀ p : ℕ, p.Prime → ¬ IsCommonIndexDivisor p K := by
  constructor
  · intro h1 p hp hcid
    exact hp.ne_one (Nat.dvd_one.mp (h1 ▸ isCommonIndexDivisor_iff_dvd_fieldIndex.mp hcid))
  · intro hno
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hno p hp (isCommonIndexDivisor_iff_dvd_fieldIndex.mpr hdvd)

/-- For every prime `p` and every integral primitive element `θ`, the `p`-adic valuation of
`fieldIndex K` is at most the `p`-adic valuation of `θ.index`. -/
theorem padicValNat_fieldIndex_le {p : ℕ} (hp : p.Prime) (θ : IntegralPrimitiveElement K) :
    padicValNat p (fieldIndex K) ≤ padicValNat p θ.index := by
  simp only [Nat.padicValNat_def]
  rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne_one θ.index_pos.ne']
  exact (pow_multiplicity_dvd p (fieldIndex K)).trans (fieldIndex_dvd_index θ)

/-- For every prime `p`, there exists an integral primitive element `θ` of `K` whose index achieves
the exact `p`-adic valuation of `fieldIndex K`. -/
theorem exists_padicValNat_index_eq_fieldIndex {p : ℕ} (hp : p.Prime) :
    ∃ θ : IntegralPrimitiveElement K, padicValNat p θ.index = padicValNat p (fieldIndex K) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ^ (padicValNat p (fieldIndex K) + 1) ∣ fieldIndex K := by
    rw [Nat.padicValNat_def]
    exact pow_succ_multiplicity_not_dvd fieldIndex_ne_zero
  have hex : ∃ θ : IntegralPrimitiveElement K,
      ¬ p ^ (padicValNat p (fieldIndex K) + 1) ∣ θ.index := by
    by_contra h
    push Not at h
    exact hndvd (dvd_fieldIndex_iff.mpr h)
  obtain ⟨θ, hθ⟩ := hex
  refine ⟨θ, le_antisymm ?_ (padicValNat_fieldIndex_le hp θ)⟩
  by_contra hlt
  rw [not_le] at hlt
  apply hθ
  simp only [Nat.padicValNat_def] at hlt ⊢
  exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one θ.index_pos.ne').mpr (Nat.succ_le_of_lt hlt)

/-- For a prime `p` and `k : ℕ`, `padicValNat p (fieldIndex K) = k` if and only if `p ^ k` divides
every primitive-element index and some primitive-element index is not divisible by `p ^ (k + 1)`. -/
theorem padicValNat_fieldIndex_eq_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicValNat p (fieldIndex K) = k ↔
      (∀ θ : IntegralPrimitiveElement K, p ^ k ∣ θ.index) ∧
        ∃ θ : IntegralPrimitiveElement K, ¬ p ^ (k + 1) ∣ θ.index := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro rfl
    refine ⟨fun θ ↦ dvd_fieldIndex_iff.mp ?_ θ, ?_⟩
    · rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (fieldIndex K)
    · have hndvd : ¬ p ^ (padicValNat p (fieldIndex K) + 1) ∣ fieldIndex K := by
        rw [Nat.padicValNat_def]
        exact pow_succ_multiplicity_not_dvd fieldIndex_ne_zero
      by_contra h
      push Not at h
      exact hndvd (dvd_fieldIndex_iff.mpr h)
  · rintro ⟨hdvd, ⟨θ, hndvd⟩⟩
    have hk_le : k ≤ padicValNat p (fieldIndex K) := by
      rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one fieldIndex_ne_zero]
      exact dvd_fieldIndex_iff.mpr hdvd
    have hlt : padicValNat p θ.index < k + 1 := by
      by_contra hge
      rw [not_lt, Nat.padicValNat_def,
        ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one θ.index_pos.ne'] at hge
      exact hndvd hge
    have hle : padicValNat p (fieldIndex K) ≤ k :=
      Nat.le_of_lt_succ ((padicValNat_fieldIndex_le hp θ).trans_lt hlt)
    exact le_antisymm hle hk_le

/-- If a number field `K` is monogenic, then `fieldIndex K = 1`. -/
theorem fieldIndex_eq_one_of_isMonogenic (h : IsMonogenic K) : fieldIndex K = 1 := by
  obtain ⟨θ, hθ⟩ := isMonogenic_iff_exists_index_eq_one.mp h
  exact Nat.dvd_one.mp (hθ ▸ fieldIndex_dvd_index θ)

/-- If `fieldIndex K ≠ 1`, then `K` is not monogenic. -/
theorem not_isMonogenic_of_fieldIndex_ne_one (h : fieldIndex K ≠ 1) : ¬ IsMonogenic K :=
  fun hm ↦ h (fieldIndex_eq_one_of_isMonogenic hm)

end FieldIndexAPI

/-- The field index of `ℚ` is `1`. -/
@[simp, grind =]
theorem fieldIndex_rat : fieldIndex ℚ = 1 :=
  fieldIndex_eq_one_of_isMonogenic isMonogenic_rat

/-- The field index of `ℚ(i) = CyclotomicField 4 ℚ` is `1`. -/
@[simp, grind =]
theorem fieldIndex_cyclotomicField_four : fieldIndex (CyclotomicField 4 ℚ) = 1 :=
  fieldIndex_eq_one_of_isMonogenic isMonogenic_cyclotomicField_four

/-! ### Hensel's Common Index Divisor Criterion -/

section HenselCriterion

private lemma exists_nat_primitive_add_mul {K : Type*} [Field K] [_root_.NumberField K]
    (β : 𝓞 K) {γ : 𝓞 K} (hγ : Algebra.adjoin ℚ {(γ : K)} = ⊤) {c : ℤ} (hc : c ≠ 0) :
    ∃ m : ℕ, Algebra.adjoin ℚ {((β + (c : 𝓞 K) * (m : 𝓞 K) * γ : 𝓞 K) : K)} = ⊤ := by
  have hfin : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K
      (Field.exists_primitive_element ℚ K)
  let f : ℕ → IntermediateField ℚ K := fun m ↦
    IntermediateField.adjoin ℚ {((β + (c : 𝓞 K) * (m : 𝓞 K) * γ : 𝓞 K) : K)}
  obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  let E := f m₁
  have h1 : ((β + (c : 𝓞 K) * (m₁ : 𝓞 K) * γ : 𝓞 K) : K) ∈ E :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have h2 : ((β + (c : 𝓞 K) * (m₂ : 𝓞 K) * γ : 𝓞 K) : K) ∈ E := by
    change _ ∈ f m₁
    rw [heq]
    exact IntermediateField.mem_adjoin_simple_self ℚ _
  have hdiff : ((c : K) * ((m₁ : K) - (m₂ : K))) * (γ : K) ∈ E := by
    have hsub : ((β + (c : 𝓞 K) * (m₁ : 𝓞 K) * γ : 𝓞 K) : K) -
        ((β + (c : 𝓞 K) * (m₂ : 𝓞 K) * γ : 𝓞 K) : K) =
        ((c : K) * ((m₁ : K) - (m₂ : K))) * (γ : K) := by
      simp only [map_add, map_mul, _root_.NumberField.RingOfIntegers.coe_eq_algebraMap,
        map_intCast, map_natCast]
      ring
    rw [← hsub]
    exact E.sub_mem h1 h2
  let q : ℚ := (c : ℚ) * ((m₁ : ℚ) - (m₂ : ℚ))
  have hq0 : q ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hc) (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  have hsmul : q • (γ : K) ∈ E := by
    simpa [q, Algebra.smul_def] using hdiff
  have hγE : (γ : K) ∈ E := by
    have hinv := E.mul_mem (E.algebraMap_mem q⁻¹) hsmul
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul] at hinv
    exact hinv
  have htop : E = ⊤ := by
    apply top_unique
    have hγtop : IntermediateField.adjoin ℚ {(γ : K)} = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr hγ
    rw [← hγtop, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hγE
  exact ⟨m₁, (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp htop⟩

private lemma exists_monic_map_zmod_eq {p : ℕ} {g : (ZMod p)[X]} (hg : g.Monic) :
    ∃ G : ℤ[X], G.Monic ∧ G.map (Int.castRingHom (ZMod p)) = g := by
  obtain ⟨G, hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts g).mpr fun n ↦ by
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (g.coeff n)
      exact ⟨a, by simpa only [eq_intCast] using ha⟩) hg
  exact ⟨G, hmon, hmap⟩

private lemma aeval_add_eq_add_mul_add_sq {R : Type*} [CommRing R] (F : ℤ[X]) (a h : R) :
    ∃ q : R, aeval (a + h) F = aeval a F + aeval a F.derivative * h + h ^ 2 * q := by
  let G : R[X] := F.map (algebraMap ℤ R)
  let T : R[X] := Polynomial.taylor a G
  have hT : T = C (T.coeff 0) + C (T.coeff 1) * X + X ^ 2 * T.divX.divX := by
    have h1 := (Polynomial.X_mul_divX_add T).symm
    have h2 := (Polynomial.X_mul_divX_add T.divX).symm
    rw [Polynomial.coeff_divX, zero_add] at h2
    have hT1 : T = X * (X * T.divX.divX + C (T.coeff 1)) + C (T.coeff 0) := by
      rw [← h2, ← h1]
    conv_lhs => rw [hT1]
    ring
  refine ⟨T.divX.divX.eval h, ?_⟩
  have heval := congrArg (eval h) hT
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow] at heval
  rw [Polynomial.taylor_eval, add_comm h a] at heval
  have hc0 : T.coeff 0 = aeval a F := by
    rw [Polynomial.taylor_coeff_zero]
    simp [G, aeval_def, eval₂_eq_eval_map]
  have hc1 : T.coeff 1 = aeval a F.derivative := by
    rw [Polynomial.taylor_coeff_one]
    simp [G, aeval_def, eval₂_eq_eval_map, Polynomial.derivative_map]
  have hLHS : G.eval (a + h) = aeval (a + h) F := by
    simp [G, aeval_def, eval₂_eq_eval_map]
  rw [hLHS, hc0, hc1] at heval
  exact heval

private lemma natCast_mem_of_mem_primesOver {K : Type*} [Field K]
    {p : ℕ} (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : (p : 𝓞 K) ∈ P.val := by
  have hover := P.property.2
  have hmem : (p : ℤ) ∈ Ideal.under ℤ P.val := by
    rw [← P.val.over_def (Ideal.span {(p : ℤ)})]
    exact Ideal.mem_span_singleton_self (p : ℤ)
  simpa [Ideal.mem_under] using hmem

private lemma charP_quotient_of_liesOver {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    CharP (𝓞 K ⧸ P.val) p := by
  have hP0 : P.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property
  have hmax : P.val.IsMaximal := P.property.1.isMaximal hP0
  have hnt : Nontrivial (𝓞 K ⧸ P.val) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr (natCast_mem_of_mem_primesOver P)

private lemma finrank_quotient_eq_inertiaDeg {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    let _ : CharP (𝓞 K ⧸ P.val) p := charP_quotient_of_liesOver P
    let _ : Algebra (ZMod p) (𝓞 K ⧸ P.val) := ZMod.algebra (𝓞 K ⧸ P.val) p
    Module.finrank (ZMod p) (𝓞 K ⧸ P.val) = P.val.inertiaDeg ℤ := by
  classical
  have hP0 : P.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property
  have hfin : Finite (𝓞 K ⧸ P.val) := Ideal.finiteQuotientOfFreeOfNeBot P.val hP0
  let _ : CharP (𝓞 K ⧸ P.val) p := charP_quotient_of_liesOver P
  let _ : Algebra (ZMod p) (𝓞 K ⧸ P.val) := ZMod.algebra (𝓞 K ⧸ P.val) p
  let _ : Module.Finite (ZMod p) (𝓞 K ⧸ P.val) := Module.Finite.of_finite
  have hover := P.property.2
  have hcard1 : Nat.card (𝓞 K ⧸ P.val) = p ^ P.val.inertiaDeg ℤ := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.pow_inertiaDeg p P.val]
  have hcard2 : Nat.card (𝓞 K ⧸ P.val) = p ^ Module.finrank (ZMod p) (𝓞 K ⧸ P.val) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact (Nat.pow_right_injective hp.out.one_lt (hcard2.symm.trans hcard1))

private lemma exists_root_and_notMem_sq {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    {φ : (ZMod p)[X]} (hφirr : Irreducible φ)
    (hφdeg : φ.natDegree = P.val.inertiaDeg ℤ) {Φ : ℤ[X]}
    (hΦmap : Φ.map (Int.castRingHom (ZMod p)) = φ) :
    ∃ α : 𝓞 K, aeval α Φ ∈ P.val ∧ aeval α Φ ∉ P.val ^ 2 := by
  classical
  have hP0 : P.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property
  have hmax : P.val.IsMaximal := P.property.1.isMaximal hP0
  let _ : Field (𝓞 K ⧸ P.val) := Ideal.Quotient.field P.val
  let _ : CharP (𝓞 K ⧸ P.val) p := charP_quotient_of_liesOver P
  let _ : Algebra (ZMod p) (𝓞 K ⧸ P.val) := ZMod.algebra (𝓞 K ⧸ P.val) p
  let _ : Fact (Irreducible φ) := ⟨hφirr⟩
  have hfinQ : Finite (𝓞 K ⧸ P.val) := Ideal.finiteQuotientOfFreeOfNeBot P.val hP0
  have hfinL : Finite (AdjoinRoot φ) := by
    let pb := AdjoinRoot.powerBasis (K := ZMod p) hφirr.ne_zero
    exact Finite.of_equiv _ pb.basis.equivFun.toEquiv.symm
  let _ : Fintype (𝓞 K ⧸ P.val) := Fintype.ofFinite _
  let _ : Fintype (AdjoinRoot φ) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot φ) = Fintype.card (𝓞 K ⧸ P.val) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    have hL : Nat.card (AdjoinRoot φ) = p ^ φ.natDegree := by
      have hdim : Module.finrank (ZMod p) (AdjoinRoot φ) = φ.natDegree :=
        finrank_quotient_span_eq_natDegree
      have hmodfin : Module.Finite (ZMod p) (AdjoinRoot φ) := Module.Finite.of_finite
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hdim]
    have hQ : Nat.card (𝓞 K ⧸ P.val) = p ^ P.val.inertiaDeg ℤ := by
      have hover := P.property.2
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.pow_inertiaDeg p P.val]
    rw [hL, hQ, hφdeg]
  let e : AdjoinRoot φ ≃ₐ[ZMod p] (𝓞 K ⧸ P.val) := FiniteField.algEquivOfCardEq p hcard
  let x₀ : 𝓞 K ⧸ P.val := e (AdjoinRoot.root φ)
  obtain ⟨α₀, hα₀⟩ := Ideal.Quotient.mk_surjective x₀
  have hrootφ : aeval x₀ φ = 0 := by
    have h0 : aeval (AdjoinRoot.root φ) φ = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hev := Polynomial.aeval_algHom_apply
      (e : AdjoinRoot φ →ₐ[ZMod p] 𝓞 K ⧸ P.val) (AdjoinRoot.root φ) φ
    rw [h0, map_zero] at hev
    simpa [x₀] using hev
  have hrootΦ : aeval x₀ Φ = 0 := by
    have hcomp : (algebraMap (ZMod p) (𝓞 K ⧸ P.val)).comp (Int.castRingHom (ZMod p)) =
        algebraMap ℤ (𝓞 K ⧸ P.val) := RingHom.ext_int _ _
    have haev : aeval x₀ Φ = aeval x₀ (Φ.map (Int.castRingHom (ZMod p))) := by
      rw [aeval_def, aeval_def, eval₂_map, hcomp]
    rw [haev, hΦmap, hrootφ]
  have hmem0 : aeval α₀ Φ ∈ P.val := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hhom := Polynomial.hom_eval₂ Φ (algebraMap ℤ (𝓞 K)) (Ideal.Quotient.mk P.val) α₀
    have hcomp : (Ideal.Quotient.mk P.val).comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ (𝓞 K ⧸ P.val) :=
      RingHom.ext_int _ _
    rw [aeval_def, hhom, hcomp, hα₀]
    exact hrootΦ
  by_cases hmem2 : aeval α₀ Φ ∈ P.val ^ 2
  · obtain ⟨π, hπP, hπP2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.val hP0 hmax.ne_top 1
    rw [pow_one] at hπP
    refine ⟨α₀ + π, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := aeval_add_eq_add_mul_add_sq Φ α₀ π
      rw [hq]
      refine P.val.add_mem (P.val.add_mem hmem0 (P.val.mul_mem_left _ hπP)) ?_
      rw [sq, mul_assoc]
      exact P.val.mul_mem_right _ hπP
    · obtain ⟨q, hq⟩ := aeval_add_eq_add_mul_add_sq Φ α₀ π
      rw [hq]
      have hderiv_notMem : aeval α₀ Φ.derivative ∉ P.val := by
        have hsep : φ.Separable := PerfectField.separable_of_irreducible hφirr
        rw [Polynomial.separable_def] at hsep
        obtain ⟨A, B, hAB⟩ := hsep
        have hABeval := congrArg (aeval x₀) hAB
        simp only [map_add, map_mul, map_one, hrootφ, mul_zero, zero_add] at hABeval
        have hcomp : (algebraMap (ZMod p) (𝓞 K ⧸ P.val)).comp (Int.castRingHom (ZMod p)) =
            algebraMap ℤ (𝓞 K ⧸ P.val) := RingHom.ext_int _ _
        have hderiv_eq : Ideal.Quotient.mk P.val (aeval α₀ Φ.derivative) =
            aeval x₀ (derivative φ) := by
          have hhom := Polynomial.hom_eval₂ Φ.derivative (algebraMap ℤ (𝓞 K))
            (Ideal.Quotient.mk P.val) α₀
          have hcomp' : (Ideal.Quotient.mk P.val).comp (algebraMap ℤ (𝓞 K)) =
              algebraMap ℤ (𝓞 K ⧸ P.val) := RingHom.ext_int _ _
          rw [aeval_def, hhom, hcomp', hα₀, ← hΦmap, Polynomial.derivative_map,
            aeval_def, eval₂_map, hcomp]
        intro hmemd
        rw [← Ideal.Quotient.eq_zero_iff_mem, hderiv_eq] at hmemd
        rw [hmemd, mul_zero] at hABeval
        exact zero_ne_one hABeval
      have hmid : aeval α₀ Φ.derivative * π ∉ P.val ^ 2 := by
        intro hmul
        rcases Ideal.IsPrime.mul_mem_pow P.val hmul with hd | hpi
        · exact hderiv_notMem hd
        · exact hπP2 hpi
      have hsq : π ^ 2 * q ∈ P.val ^ 2 := Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hπP 2)
      intro htot
      apply hmid
      have hdiff := (P.val ^ 2).sub_mem ((P.val ^ 2).sub_mem htot hsq) hmem2
      convert hdiff using 1
      ring
  · exact ⟨α₀, hmem0, hmem2⟩

private lemma exists_sub_mem_of_aeval_mem {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    {φ : (ZMod p)[X]} (hφm : φ.Monic) (hφirr : Irreducible φ)
    (hφdeg : φ.natDegree = P.val.inertiaDeg ℤ) {Φ : ℤ[X]}
    (hΦmap : Φ.map (Int.castRingHom (ZMod p)) = φ)
    {θ : 𝓞 K} (hθ : aeval θ Φ ∈ P.val) :
    ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)), x - a ∈ P.val := by
  classical
  have hP0 : P.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property
  have hmax : P.val.IsMaximal := P.property.1.isMaximal hP0
  let _ : Field (𝓞 K ⧸ P.val) := Ideal.Quotient.field P.val
  let _ : CharP (𝓞 K ⧸ P.val) p := charP_quotient_of_liesOver P
  let _ : Algebra (ZMod p) (𝓞 K ⧸ P.val) := ZMod.algebra (𝓞 K ⧸ P.val) p
  let xBar : 𝓞 K ⧸ P.val := Ideal.Quotient.mk P.val θ
  have hcomp : (algebraMap (ZMod p) (𝓞 K ⧸ P.val)).comp (Int.castRingHom (ZMod p)) =
      algebraMap ℤ (𝓞 K ⧸ P.val) := RingHom.ext_int _ _
  have hroot : aeval xBar φ = 0 := by
    have h0 : Ideal.Quotient.mk P.val (aeval θ Φ) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hθ
    have hhom := Polynomial.hom_eval₂ Φ (algebraMap ℤ (𝓞 K)) (Ideal.Quotient.mk P.val) θ
    have hcomp' : (Ideal.Quotient.mk P.val).comp (algebraMap ℤ (𝓞 K)) =
        algebraMap ℤ (𝓞 K ⧸ P.val) := RingHom.ext_int _ _
    rw [aeval_def, hhom, hcomp'] at h0
    rwa [← hΦmap, aeval_def, eval₂_map, hcomp]
  have hmin : minpoly (ZMod p) xBar = φ :=
    (minpoly.eq_of_irreducible_of_monic hφirr hroot hφm).symm
  have hfin : Module.Finite (ZMod p) (𝓞 K ⧸ P.val) := by
    have hfinQ : Finite (𝓞 K ⧸ P.val) := Ideal.finiteQuotientOfFreeOfNeBot P.val hP0
    exact Module.Finite.of_finite
  have hadj_fin : Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) ({xBar} : Set (𝓞 K ⧸ P.val))) =
      Module.finrank (ZMod p) (𝓞 K ⧸ P.val) := by
    have hpb := (Algebra.adjoin.powerBasis' (IsIntegral.of_finite (ZMod p) xBar)).finrank
    simp only [Algebra.adjoin.powerBasis'_dim] at hpb
    rw [hmin, hφdeg] at hpb
    exact hpb.trans (finrank_quotient_eq_inertiaDeg P).symm
  have hadj_top : Algebra.adjoin (ZMod p) ({xBar} : Set (𝓞 K ⧸ P.val)) = ⊤ := by
    rw [← Algebra.toSubmodule_eq_top]
    exact Submodule.eq_top_of_finrank_eq hadj_fin
  intro x
  have hxmem : Ideal.Quotient.mk P.val x ∈ Algebra.adjoin (ZMod p) ({xBar} : Set (𝓞 K ⧸ P.val)) :=
    hadj_top ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hxmem
  obtain ⟨g, hg⟩ := hxmem
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective g
  refine ⟨aeval θ G, ?_, ?_⟩
  · rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
    exact ⟨G, rfl⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hhom := Polynomial.hom_eval₂ G (algebraMap ℤ (𝓞 K)) (Ideal.Quotient.mk P.val) θ
    have hcomp' : (Ideal.Quotient.mk P.val).comp (algebraMap ℤ (𝓞 K)) =
        algebraMap ℤ (𝓞 K ⧸ P.val) := RingHom.ext_int _ _
    have heq : Ideal.Quotient.mk P.val (aeval θ G) =
        aeval xBar (G.map (Int.castRingHom (ZMod p))) := by
      rw [aeval_def, hhom, hcomp', aeval_def, eval₂_map, hcomp]
    rw [heq, hg, sub_self]

private lemma pow_notMem_pow_succ {K : Type*} [Field K] [_root_.NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hPp : P.IsPrime) {ϖ : 𝓞 K}
    (hmem : ϖ ∈ P) (hnot : ϖ ∉ P ^ 2) (k : ℕ) :
    ϖ ^ k ∉ P ^ (k + 1) := by
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    apply hnot
    rw [h0]
    exact Submodule.zero_mem _
  have hle : v.intValuation ϖ ≤ WithZero.exp (-1 : ℤ) :=
    (v.intValuation_le_pow_iff_mem ϖ 1).mpr (by simpa using hmem)
  have hgt : ¬ v.intValuation ϖ ≤ WithZero.exp (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, v.intValuation_le_pow_iff_mem ϖ 2]
    exact hnot
  have hv1 : v.intValuation ϖ = WithZero.exp (-1 : ℤ) := by
    rw [v.intValuation_if_neg hϖ0] at hle hgt ⊢
    rw [WithZero.exp_le_exp] at hle hgt
    have hn : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {ϖ})).factors = 1 := by
      omega
    rw [hn, Int.ofNat_one]
  intro hpow
  have hle_k := (v.intValuation_le_pow_iff_mem (ϖ ^ k) (k + 1)).mpr hpow
  rw [map_pow, hv1, ← WithZero.exp_nsmul, smul_neg, nsmul_one, WithZero.exp_le_exp] at hle_k
  omega

private lemma exists_sub_mem_pow {K : Type*} [Field K] [_root_.NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hPp : P.IsPrime) {θ ϖ : 𝓞 K}
    (hϖA : ϖ ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) (hϖP : ϖ ∈ P) (hϖP2 : ϖ ∉ P ^ 2)
    (h1 : ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)), x - a ∈ P) :
    ∀ k : ℕ, ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)), x - a ∈ P ^ k := by
  intro k
  induction k with
  | zero =>
    intro x
    exact ⟨0, Subalgebra.zero_mem _, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨a₀, ha₀A, hc⟩ := ih x
    obtain ⟨d, e, he, hcd⟩ := Ideal.exists_mul_add_mem_pow_succ hP0 (ϖ ^ k) (x - a₀)
      (Ideal.pow_mem_pow hϖP k) (pow_notMem_pow_succ hP0 hPp hϖP hϖP2 k) hc
    obtain ⟨b, hbA, hdb⟩ := h1 d
    refine ⟨a₀ + ϖ ^ k * b, ?_, ?_⟩
    · exact (Algebra.adjoin ℤ {θ}).add_mem ha₀A
        ((Algebra.adjoin ℤ {θ}).mul_mem ((Algebra.adjoin ℤ {θ}).pow_mem hϖA k) hbA)
    · have hsub : x - (a₀ + ϖ ^ k * b) = ϖ ^ k * (d - b) + e := by
        linear_combination -hcd
      rw [hsub]
      refine (P ^ (k + 1)).add_mem ?_ he
      rw [pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖP k) hdb

private lemma exists_sub_mem_span_natCast {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] {θ : 𝓞 K}
    {Φ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → ℤ[X]}
    (hφirr : ∀ P, Irreducible ((Φ P).map (Int.castRingHom (ZMod p))))
    (hφm : ∀ P, ((Φ P).map (Int.castRingHom (ZMod p))).Monic)
    (hinj : Function.Injective fun P ↦ (Φ P).map (Int.castRingHom (ZMod p)))
    (hmemP : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), aeval θ (Φ P) ∈ P.val)
    (hnotP2 : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), aeval θ (Φ P) ∉ P.val ^ 2)
    (h1 : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)), x - a ∈ P.val) :
    ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)), x - a ∈ Ideal.span {(p : 𝓞 K)} := by
  classical
  have hpZ : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have hnot_other : ∀ P Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Q ≠ P → aeval θ (Φ Q) ∉ P.val := by
    intro P Q hQP hmem
    have hP0 : P.val ≠ ⊥ :=
        Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property
    have hmax : P.val.IsMaximal := P.property.1.isMaximal hP0
    have hdvd := Polynomial.map_zmod_dvd_map_of_aeval_mem θ hmax.ne_top
      (natCast_mem_of_mem_primesOver P) (hφirr P) (hmemP P) hmem
    exact hQP (hinj (eq_of_monic_of_associated (hφm P) (hφm Q)
      ((hφirr P).associated_of_dvd (hφirr Q) hdvd)).symm)
  have haeval_mem : ∀ G : ℤ[X], aeval θ G ∈ A := fun G ↦ by
    change aeval θ G ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨G, rfl⟩
  let t : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → 𝓞 K := fun P ↦
    ∏ Q ∈ Finset.univ.erase P, aeval θ (Φ Q) ^ Q.val.ramificationIdx ℤ
  have htA : ∀ P, t P ∈ A := fun P ↦
    Subalgebra.prod_mem A fun Q _ ↦ Subalgebra.pow_mem A (haeval_mem (Φ Q)) _
  have ht_notMem : ∀ P, t P ∉ P.val := by
    intro P hmem
    obtain ⟨Q, hQ, hQP⟩ := P.property.1.prod_mem_iff.mp hmem
    exact hnot_other P Q (Finset.mem_erase.mp hQ).1 (P.property.1.mem_of_pow_mem _ hQP)
  have ht_mem_other : ∀ P Q, Q ≠ P → t P ∈ Q.val ^ Q.val.ramificationIdx ℤ := by
    intro P Q hQP
    have hQmem : Q ∈ Finset.univ.erase P := Finset.mem_erase.mpr ⟨hQP, Finset.mem_univ Q⟩
    dsimp only [t]
    rw [← Finset.mul_prod_erase (Finset.univ.erase P) _ hQmem]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hmemP Q) _)
  have exists_E : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ∃ E ∈ A, 1 - E ∈ P.val ^ P.val.ramificationIdx ℤ ∧
        ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          Q ≠ P → E ∈ Q.val ^ Q.val.ramificationIdx ℤ := by
    intro P
    have hP0 : P.val ≠ ⊥ :=
        Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property
    have hmax : P.val.IsMaximal := P.property.1.isMaximal hP0
    let _ : Field (𝓞 K ⧸ P.val) := Ideal.Quotient.field P.val
    have ht0 : Ideal.Quotient.mk P.val (t P) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact ht_notMem P
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk P.val (t P))⁻¹
    have hzt : 1 - z * t P ∈ P.val := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hz,
        inv_mul_cancel₀ ht0, sub_self]
    obtain ⟨u, huA, hzu⟩ := h1 P z
    let r := 1 - u * t P
    have hrA : r ∈ A := A.sub_mem A.one_mem (A.mul_mem huA (htA P))
    have hrP : r ∈ P.val := by
      have hrewrite : r = (1 - z * t P) + (z - u) * t P := by
        simp only [r]
        ring
      rw [hrewrite]
      exact P.val.add_mem hzt (P.val.mul_mem_right (t P) hzu)
    let e := P.val.ramificationIdx ℤ
    refine ⟨1 - r ^ e, A.sub_mem A.one_mem (A.pow_mem hrA e), ?_, fun Q hQP ↦ ?_⟩
    · simpa only [sub_sub_cancel] using Ideal.pow_mem_pow hrP e
    · have hdvd : u * t P ∣ 1 - r ^ e := by
        have hsub : 1 - r = u * t P := by
          simp only [r]
          ring
        simpa only [hsub, one_pow] using sub_dvd_pow_sub_pow (1 : 𝓞 K) r e
      obtain ⟨w, hw⟩ := hdvd
      rw [hw, mul_assoc]
      exact Ideal.mul_mem_left _ u (Ideal.mul_mem_right w _ (ht_mem_other P Q hQP))
  choose E hEA hEP hEQ using exists_E
  intro x
  have ha_each : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ∃ a ∈ A, x - a ∈ P.val ^ P.val.ramificationIdx ℤ := fun P ↦
    exists_sub_mem_pow (Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.property)
      P.property.1 (haeval_mem (Φ P)) (hmemP P) (hnotP2 P) (h1 P) (P.val.ramificationIdx ℤ) x
  choose a haA haP using ha_each
  refine ⟨∑ P, a P * E P, Subalgebra.sum_mem A fun P _ ↦ A.mul_mem (haA P) (hEA P), ?_⟩
  have hspan_eq : Ideal.span {(p : 𝓞 K)} =
      ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val ^ P.val.ramificationIdx ℤ := by
    have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 K)} := by
      simp [Ideal.map_span]
    rw [← hmap, Ideal.map_algebraMap_eq_finsetProd_pow hpZ]
    refine (Finset.prod_coe_sort _ _).symm.trans ?_
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset) _ _ fun _ ↦ rfl
  have hprod_inf : (∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.val ^ P.val.ramificationIdx ℤ) =
      ⨅ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val ^ P.val.ramificationIdx ℤ := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [Finset.mem_univ, iInf_pos]
    · intro P _ Q _ hPQ
      exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top
        (Ideal.IsMaximal.coprime_of_ne
          (P.property.1.isMaximal (Ideal.ne_bot_of_mem_primesOver
              (by simpa using hp.out.ne_zero) P.property))
          (Q.property.1.isMaximal (Ideal.ne_bot_of_mem_primesOver
              (by simpa using hp.out.ne_zero) Q.property))
          (Subtype.coe_injective.ne hPQ)))
  rw [hspan_eq, hprod_inf, Ideal.mem_iInf]
  intro Q
  have hsplit : x - ∑ P, a P * E P =
      (x - a Q) + a Q * (1 - E Q) - ∑ P ∈ Finset.univ.erase Q, a P * E P := by
    rw [← Finset.add_sum_erase Finset.univ (fun P ↦ a P * E P) (Finset.mem_univ Q)]
    ring
  rw [hsplit]
  refine (Q.val ^ Q.val.ramificationIdx ℤ).sub_mem
    ((Q.val ^ Q.val.ramificationIdx ℤ).add_mem (haP Q) (Ideal.mul_mem_left _ (a Q) (hEP Q))) ?_
  exact Ideal.sum_mem _ fun P hP ↦
    Ideal.mul_mem_left _ (a P) (hEQ P Q (Finset.mem_erase.mp hP).1.symm)

private lemma not_dvd_index_of_adjoin_sup_span_eq_top {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (θ : IntegralPrimitiveElement K)
    (h : ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ.val} : Set (𝓞 K)), x - a ∈ Ideal.span {(p : 𝓞 K)}) :
    ¬ p ∣ θ.index := by
  classical
  intro hdvd
  have hfin : Finite θ.Quotient := θ.finite_quotient
  let _ : Fintype θ.Quotient := Fintype.ofFinite _
  rw [θ.index_def, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨q₀, hq₀⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hq₀
    exact hp.out.ne_one hq₀.symm
  have hpq₀ : p • q₀ = 0 := hq₀ ▸ addOrderOf_nsmul_eq_zero q₀
  have hsurj : Function.Surjective (fun q : θ.Quotient ↦ p • q) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, haA, hxa⟩ := h x
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hxa
    refine ⟨θ.adjoin.toSubmodule.mkQ z, ?_⟩
    have hx_eq : x = a + p • z := by
      rw [nsmul_eq_mul]
      linear_combination -hz
    rw [hx_eq, map_add, map_nsmul]
    have ha0 : θ.adjoin.toSubmodule.mkQ a = 0 := by
      rw [θ.mkQ_eq_zero_iff, θ.adjoin_def]
      exact haA
    rw [ha0, zero_add]
  have hinj : Function.Injective (fun q : θ.Quotient ↦ p • q) :=
    Finite.injective_iff_surjective.mpr hsurj
  apply hq₀_ne
  exact hinj (hpq₀.trans (smul_zero p).symm)

/-- **Hensel's common index divisor criterion.** A rational prime `p` is a common index divisor of
a number field `K` if and only if for some positive residue degree `d` there are strictly more
primes of `𝓞 K` above `p` of residue degree `d` than there are monic irreducible polynomials of
degree `d` over `𝔽_p`. -/
theorem isCommonIndexDivisor_iff_exists_ncard_lt_ncard
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [_root_.NumberField K] :
    IsCommonIndexDivisor p K ↔
      ∃ d : ℕ, 0 < d ∧
        (monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (primesOverOfInertiaDeg K p d).ncard := by
  classical
  constructor
  · intro hcid
    by_contra hno
    push Not at hno
    have hle : ∀ d : ℕ,
        (primesOverOfInertiaDeg K p d).ncard ≤
          (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
      intro d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hempty : primesOverOfInertiaDeg K p 0 = ∅ := by
          ext Q
          simp only [mem_primesOverOfInertiaDeg_iff, Set.mem_empty_iff_false, iff_false]
          exact (Ideal.inertiaDeg_pos Q.val ℤ).ne'
        rw [hempty, Set.ncard_empty]
        exact Nat.zero_le _
      · exact hno d hd
    have hex_inj : ∀ d : ℕ, ∃ f : primesOverOfInertiaDeg K p d →
        monicIrreduciblesOfDegree (ZMod p) d, Function.Injective f := by
      intro d
      have hcard : Nat.card (primesOverOfInertiaDeg K p d) ≤
          Nat.card (monicIrreduciblesOfDegree (ZMod p) d) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact hle d
      have hfin_dom : Finite (primesOverOfInertiaDeg K p d) := Subtype.finite
      have hfin_cod : Finite (monicIrreduciblesOfDegree (ZMod p) d) :=
        (finite_monicIrreduciblesOfDegree (ZMod p) d).to_subtype
      let _ : Fintype (primesOverOfInertiaDeg K p d) := Fintype.ofFinite _
      let _ : Fintype (monicIrreduciblesOfDegree (ZMod p) d) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
      exact ⟨emb, emb.injective⟩
    choose f hf_inj using hex_inj
    let φ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → (ZMod p)[X] :=
      fun P ↦ (f (P.val.inertiaDeg ℤ) ⟨P, by simp⟩).val
    have hφ_prop : ∀ P, (φ P).Monic ∧ Irreducible (φ P) ∧ (φ P).natDegree = P.val.inertiaDeg ℤ :=
      fun P ↦ (mem_monicIrreduciblesOfDegree_iff).mp (f (P.val.inertiaDeg ℤ) ⟨P, by simp⟩).property
    have hφ_inj : Function.Injective φ := by
      intro P Q hPQ
      have hdeg : P.val.inertiaDeg ℤ = Q.val.inertiaDeg ℤ := by
        rw [← (hφ_prop P).2.2, ← (hφ_prop Q).2.2, hPQ]
      have hinj_aux : ∀ d₁ d₂ : ℕ, d₁ = d₂ →
          ∀ (x : primesOverOfInertiaDeg K p d₁) (y : primesOverOfInertiaDeg K p d₂),
            (f d₁ x).val = (f d₂ y).val → x.val = y.val := by
        rintro d _ rfl x y hxy
        exact congrArg Subtype.val (hf_inj d (Subtype.ext hxy))
      exact hinj_aux _ _ hdeg ⟨P, by simp⟩ ⟨Q, by simp⟩ hPQ
    have hΦ_ex : ∀ P, ∃ Φ : ℤ[X], Φ.Monic ∧ Φ.map (Int.castRingHom (ZMod p)) = φ P :=
      fun P ↦ exists_monic_map_zmod_eq (hφ_prop P).1
    choose Φ _hΦm hΦmap using hΦ_ex
    have hα_ex : ∀ P, ∃ α : 𝓞 K, aeval α (Φ P) ∈ P.val ∧ aeval α (Φ P) ∉ P.val ^ 2 :=
      fun P ↦ exists_root_and_notMem_sq P (hφ_prop P).2.1 (hφ_prop P).2.2 (hΦmap P)
    choose α hαP hαP2 using hα_ex
    let s := ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
    obtain ⟨β, hβ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
      (R := 𝓞 K) (s := s) (fun P ↦ P) (fun _ ↦ 2)
      (fun P hP ↦ Ideal.prime_of_mem_primesOver (by simpa using hp.out.ne_zero)
        (Set.mem_toFinset.mp hP))
      (fun P _ Q _ hPQ ↦ hPQ)
      (fun P ↦ α ⟨P.val, Set.mem_toFinset.mp P.property⟩)
    obtain ⟨γ⟩ := nonempty_integralPrimitiveElement K
    have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    obtain ⟨m, hm⟩ := exists_nat_primitive_add_mul β γ.property hp2_ne
    let θ : IntegralPrimitiveElement K :=
      ⟨β + (((p : ℤ) ^ 2 : ℤ) : 𝓞 K) * (m : 𝓞 K) * γ.val, hm⟩
    have hθ_sub : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        θ.val - α P ∈ P.val ^ 2 := by
      intro P
      have hPs : P.val ∈ s := Set.mem_toFinset.mpr P.property
      have hβP : β - α P ∈ P.val ^ 2 := by
        simpa using hβ P.val hPs
      have hp2P : (((p : ℤ) ^ 2 : ℤ) : 𝓞 K) * (m : 𝓞 K) * γ.val ∈ P.val ^ 2 := by
        have h1 : (((p : ℤ) ^ 2 : ℤ) : 𝓞 K) ∈ P.val ^ 2 := by
          simpa using Ideal.pow_mem_pow (natCast_mem_of_mem_primesOver P) 2
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h1)
      have heq : θ.val - α P = (β - α P) + (((p : ℤ) ^ 2 : ℤ) : 𝓞 K) * (m : 𝓞 K) * γ.val := by
        simp only [θ]
        ring
      rw [heq]
      exact (P.val ^ 2).add_mem hβP hp2P
    have hθP : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), aeval θ.val (Φ P) ∈ P.val := by
      intro P
      obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub θ.val (α P) ((Φ P).map (algebraMap ℤ (𝓞 K)))
      have hdiff : aeval θ.val (Φ P) - aeval (α P) (Φ P) ∈ P.val := by
        have hsub : aeval θ.val (Φ P) - aeval (α P) (Φ P) = (θ.val - α P) * q := by
          simpa [aeval_def, eval₂_eq_eval_map] using hq
        rw [hsub]
        have hle1 : P.val ^ 2 ≤ P.val := by
          simpa only [pow_one] using Ideal.pow_le_pow_right (I := P.val) (by decide : 1 ≤ 2)
        exact P.val.mul_mem_right q (hle1 (hθ_sub P))
      simpa using P.val.add_mem hdiff (hαP P)
    have hθP2 : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), aeval θ.val (Φ P) ∉ P.val ^ 2 := by
      intro P hmem
      obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub θ.val (α P) ((Φ P).map (algebraMap ℤ (𝓞 K)))
      have hdiff : aeval θ.val (Φ P) - aeval (α P) (Φ P) ∈ P.val ^ 2 := by
        have hsub : aeval θ.val (Φ P) - aeval (α P) (Φ P) = (θ.val - α P) * q := by
          simpa [aeval_def, eval₂_eq_eval_map] using hq
        rw [hsub]
        exact (P.val ^ 2).mul_mem_right q (hθ_sub P)
      apply hαP2 P
      simpa using (P.val ^ 2).sub_mem hmem hdiff
    have h1 : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        ∀ x : 𝓞 K, ∃ a ∈ Algebra.adjoin ℤ ({θ.val} : Set (𝓞 K)), x - a ∈ P.val :=
      fun P x ↦ exists_sub_mem_of_aeval_mem P (hφ_prop P).1 (hφ_prop P).2.1 (hφ_prop P).2.2
        (hΦmap P) (hθP P) x
    have hspan := exists_sub_mem_span_natCast
      (fun P ↦ (hΦmap P).symm ▸ (hφ_prop P).2.1)
      (fun P ↦ (hΦmap P).symm ▸ (hφ_prop P).1)
      (fun P Q hPQ ↦ hφ_inj (by simpa [hΦmap P, hΦmap Q] using hPQ))
      hθP hθP2 h1
    have hndvd := not_dvd_index_of_adjoin_sup_span_eq_top θ hspan
    exact hndvd (hcid.dvd_index θ)
  · rintro ⟨d, -, hlt⟩
    exact isCommonIndexDivisor_of_ncard_lt_ncard p hlt

/-- **Hensel's criterion for the field index.** A rational prime `p` does not divide `fieldIndex K`
if and only if at every positive residue degree `d`, `𝓞 K` has at most as many primes above `p` of
residue degree `d` as there are monic irreducible polynomials of degree `d` over `𝔽_p`. -/
theorem not_dvd_fieldIndex_iff_forall_ncard_le
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [_root_.NumberField K] :
    ¬ p ∣ fieldIndex K ↔
      ∀ d : ℕ, 0 < d →
        (primesOverOfInertiaDeg K p d).ncard ≤
          (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  rw [← isCommonIndexDivisor_iff_dvd_fieldIndex,
    isCommonIndexDivisor_iff_exists_ncard_lt_ncard]
  push Not
  rfl

/-- **Hensel's criterion (sufficiency direction).** If for every positive integer `d`, the number of
primes of `𝓞 K` above `p` of residue degree `d` is at most the number of monic irreducible
polynomials of degree `d` over `𝔽_p`, then `p` is not a common index divisor of `K`. -/
theorem not_isCommonIndexDivisor_of_forall_ncard_le
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [_root_.NumberField K]
    (h : ∀ d : ℕ, 0 < d →
      (primesOverOfInertiaDeg K p d).ncard ≤
        (monicIrreduciblesOfDegree (ZMod p) d).ncard) :
    ¬ IsCommonIndexDivisor p K :=
  isCommonIndexDivisor_iff_dvd_fieldIndex.not.mpr
    ((not_dvd_fieldIndex_iff_forall_ncard_le p K).mpr h)

/-- **Hensel's criterion for divisibility of the field index.** A rational prime `p` divides
`fieldIndex K` if and only if for some positive residue degree `d`, `𝓞 K` has strictly more primes
above `p` of residue degree `d` than there are monic irreducible polynomials of degree `d` over
`𝔽_p`. -/
theorem dvd_fieldIndex_iff_exists_ncard_lt
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [_root_.NumberField K] :
    p ∣ fieldIndex K ↔
      ∃ d : ℕ, 0 < d ∧
        (monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (primesOverOfInertiaDeg K p d).ncard :=
  isCommonIndexDivisor_iff_dvd_fieldIndex.symm.trans
    (isCommonIndexDivisor_iff_exists_ncard_lt_ncard p K)

end HenselCriterion

end PaperLib.NumberField
