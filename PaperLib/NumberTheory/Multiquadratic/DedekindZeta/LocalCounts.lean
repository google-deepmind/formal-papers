module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character

import PaperLib.NumberTheory.Multiquadratic.Signature
import TauCeti.NumberTheory.Multiquadratic.Dyadic.Inertia
import TauCeti.NumberTheory.Multiquadratic.RamificationIndex
import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rational
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Basic

/-!
# Quadratic Subfield Characters and Local Decomposition Counts in Multiquadratic Fields

For an arbitrary finite Galois number field $K / \mathbb{Q}$ whose Galois group
$\mathrm{Gal}(K / \mathbb{Q})$ has exponent dividing $2$, this module constructs the primitive
complex quadratic Dirichlet character $\chi_{D_F}$ (`TauCeti.Multiquadratic.quadFieldChar`)
attached to each quadratic subfield $F \subseteq K$, establishes intrinsic ramification-index and
residue-degree bounds at all rational primes (including $e_2 \mid 4$ above $p = 2$), counts
unramified, split, inert, and ramified quadratic subfields via $\mathbb{F}_2$-hyperplanes in
$\mathrm{Gal}(K / \mathbb{Q})$, and derives the formal local Euler-factor identities in
`PowerSeries ℂ`.

## Main declarations

- `TauCeti.Multiquadratic.quadFieldChar`, `TauCeti.Multiquadratic.quadFieldChar_def`,
  `TauCeti.Multiquadratic.quadFieldChar_eq_fundamentalDiscriminantCharCast`,
  `TauCeti.Multiquadratic.quadFieldChar_apply`, `TauCeti.Multiquadratic.quadFieldChar_ne_one`,
  `TauCeti.Multiquadratic.quadFieldChar_isQuadratic`,
  `TauCeti.Multiquadratic.isPrimitive_quadFieldChar`,
  `TauCeti.Multiquadratic.conductor_quadFieldChar`,
  `TauCeti.Multiquadratic.quadFieldChar_prime_eq_zero_iff`,
  `TauCeti.Multiquadratic.quadFieldChar_prime_eq_one_iff`,
  `TauCeti.Multiquadratic.quadFieldChar_prime_eq_neg_one_iff`: primitive complex quadratic
  Dirichlet characters and their prime splitting criteria.
- `TauCeti.Multiquadratic.instFintypeQuadraticSubfield`,
  `TauCeti.Multiquadratic.quadraticSubfieldEquivIndexTwoSubgroup`,
  `TauCeti.Multiquadratic.card_quadraticSubfield`,
  `TauCeti.Multiquadratic.ramificationIdx_dvd_four_of_liesOver_two`,
  `TauCeti.Multiquadratic.ramificationIdx_mem_finset_of_liesOver_two`,
  `TauCeti.Multiquadratic.inertiaDeg_mem_finset_of_exponent_dvd_two`,
  `TauCeti.Multiquadratic.ramificationIdx_dvd_two_of_ne_two`,
  `TauCeti.Multiquadratic.ramificationIdx_mem_finset_of_ne_two`,
  `TauCeti.Multiquadratic.card_quadraticSubfield_unramified`,
  `TauCeti.Multiquadratic.card_quadraticSubfield_split`,
  `TauCeti.Multiquadratic.card_quadraticSubfield_inert`,
  `TauCeti.Multiquadratic.card_quadraticSubfield_ramified`: Galois hyperplane correspondence,
  intrinsic ramification/inertia bounds, and local decomposition counts.
- `TauCeti.Multiquadratic.one_sub_X_pow_inertiaDeg_pow_eq`,
  `TauCeti.Multiquadratic.inv_one_sub_X_pow_inertiaDeg_pow_eq`: formal local Euler-factor
  identities in `PowerSeries ℂ`.
-/

public section

open Ideal IntermediateField Module MulAction NumberField
open TauCeti.Multiquadratic
open scoped NumberField Pointwise PowerSeries

namespace TauCeti.Multiquadratic

/-! ### Quadratic subfields and their primitive complex characters -/

section QuadFieldChar

/-- The primitive complex quadratic Dirichlet character `χ_{D_F}` of conductor `|D_F|` attached to
a quadratic number field `F` (`[F : ℚ] = 2`), defined as the complex scalar realization of
`TauCeti.Multiquadratic.fundamentalDiscriminantChar`. -/
noncomputable def quadFieldChar {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) : DirichletCharacter ℂ (discr F).natAbs :=
  (fundamentalDiscriminantChar (discr F)
    (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)).ringHomComp
      (Int.castRingHom ℂ)

/-- Unfolded definition of `TauCeti.Multiquadratic.quadFieldChar` as
`ringHomComp (Int.castRingHom ℂ)` of `fundamentalDiscriminantChar`. -/
theorem quadFieldChar_def {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    quadFieldChar hF =
      (fundamentalDiscriminantChar (discr F)
        (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)).ringHomComp
          (Int.castRingHom ℂ) := by
  rw [quadFieldChar]

/-- `quadFieldChar` agrees with `fundamentalDiscriminantCharCast ℂ`. -/
theorem quadFieldChar_eq_fundamentalDiscriminantCharCast {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) :
    quadFieldChar hF =
      fundamentalDiscriminantCharCast ℂ (discr F)
        (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩) := by
  ext a
  simp [quadFieldChar]

/-- Pointwise evaluation of `quadFieldChar` casts the integer-valued fundamental-discriminant
character to `ℂ`. -/
@[simp, grind =]
theorem quadFieldChar_apply {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2)
    (a : ZMod (discr F).natAbs) :
    quadFieldChar hF a =
      ((fundamentalDiscriminantChar (discr F)
        (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩) a : ℤ) : ℂ) := by
  rw [quadFieldChar, MulChar.ringHomComp_apply, Int.coe_castRingHom]

/-- `quadFieldChar hF` is a nontrivial Dirichlet character. -/
theorem quadFieldChar_ne_one {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    quadFieldChar hF ≠ 1 :=
  ringHomComp_fundamentalDiscriminantChar_discr_ne_one hF

/-- `quadFieldChar hF` is quadratic (`χ ^ 2 = 1` away from the modulus). -/
theorem quadFieldChar_isQuadratic {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    (quadFieldChar hF).IsQuadratic :=
  (fundamentalDiscriminantChar_isQuadratic
    (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)).comp (Int.castRingHom ℂ)

/-- `quadFieldChar hF` is primitive of conductor `|discr F|`. -/
theorem isPrimitive_quadFieldChar {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    (quadFieldChar hF).IsPrimitive := by
  rw [quadFieldChar_eq_fundamentalDiscriminantCharCast]
  exact isPrimitive_fundamentalDiscriminantCharCast
    (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)

/-- The conductor of `quadFieldChar hF` is `(discr F).natAbs`. -/
@[simp]
theorem conductor_quadFieldChar {F : Type*} [Field F] [NumberField F] (hF : finrank ℚ F = 2) :
    (quadFieldChar hF).conductor = (discr F).natAbs := by
  rw [quadFieldChar_eq_fundamentalDiscriminantCharCast]
  exact conductor_fundamentalDiscriminantCharCast
    (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)

/-- At a rational prime `p`, `quadFieldChar hF p = 0` iff `p` ramifies in `F`. -/
theorem quadFieldChar_prime_eq_zero_iff {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) (p : ℕ) [Fact p.Prime] :
    quadFieldChar hF p = 0 ↔ p ∈ ramifiedPrimes F := by
  rw [quadFieldChar_apply, Int.cast_eq_zero]
  exact fundamentalDiscriminantChar_discr_eq_zero_iff hF p

/-- At a rational prime `p`, `quadFieldChar hF p = 1` iff `p` splits completely in `F`. -/
theorem quadFieldChar_prime_eq_one_iff {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) (p : ℕ) [Fact p.Prime] :
    quadFieldChar hF p = 1 ↔ (primesOver (span {(p : ℤ)}) (𝓞 F)).ncard = 2 := by
  rw [quadFieldChar_apply, ← Int.cast_one, Int.cast_inj]
  exact fundamentalDiscriminantChar_discr_eq_one_iff hF p

/-- At a rational prime `p`, `quadFieldChar hF p = -1` iff `p` is inert in `F`. -/
theorem quadFieldChar_prime_eq_neg_one_iff {F : Type*} [Field F] [NumberField F]
    (hF : finrank ℚ F = 2) (p : ℕ) [Fact p.Prime] :
    quadFieldChar hF p = -1 ↔
      p ∉ ramifiedPrimes F ∧ (primesOver (span {(p : ℤ)}) (𝓞 F)).ncard = 1 := by
  rw [quadFieldChar_apply, ← Int.cast_one, ← Int.cast_neg, Int.cast_inj]
  exact fundamentalDiscriminantChar_discr_eq_neg_one_iff hF p

end QuadFieldChar

/-! ### Local decomposition counts in exponent-two Galois number fields -/

private lemma one_le_ncard_primesOver {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [hp : Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    1 ≤ (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard := by
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  have hfin : ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).Finite := by
    rw [← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K)]
    exact Finset.finite_toSet _
  exact Set.ncard_pos hfin |>.mpr ⟨Q, ‹_›, ‹_›⟩

section LocalCounts

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Noncomputable `Fintype` instance on quadratic intermediate fields of a finite Galois number
field `K / ℚ`, enabling direct `∏ F : ...` product syntax. -/
noncomputable instance instFintypeQuadraticSubfield :
    Fintype {F : IntermediateField ℚ K // finrank ℚ F = 2} :=
  have : Finite (IntermediateField ℚ K) :=
    Finite.of_equiv _ (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).toEquiv.symm
  Fintype.ofFinite _

/-- Galois correspondence between quadratic intermediate fields of `K / ℚ` and index-two subgroups
of `Gal(K/ℚ)`. -/
noncomputable def quadraticSubfieldEquivIndexTwoSubgroup :
    {F : IntermediateField ℚ K // finrank ℚ F = 2} ≃
      {H : Subgroup (K ≃ₐ[ℚ] K) // H.index = 2} :=
  Equiv.subtypeEquiv
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).toEquiv.trans OrderDual.ofDual)
    fun F ↦ by
      have himg : (((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).toEquiv.trans
          OrderDual.ofDual) F : Subgroup (K ≃ₐ[ℚ] K)) = F.fixingSubgroup := rfl
      rw [himg, ← IntermediateField.finrank_eq_fixingSubgroup_index K F]

/-- Unfolded definition of `quadraticSubfieldEquivIndexTwoSubgroup` via Galois correspondence. -/
theorem quadraticSubfieldEquivIndexTwoSubgroup_def :
    quadraticSubfieldEquivIndexTwoSubgroup (K := K) =
      Equiv.subtypeEquiv
        ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).toEquiv.trans OrderDual.ofDual)
        fun F ↦ by
          have himg : (((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).toEquiv.trans
              OrderDual.ofDual) F : Subgroup (K ≃ₐ[ℚ] K)) = F.fixingSubgroup := rfl
          rw [himg, ← IntermediateField.finrank_eq_fixingSubgroup_index K F] := by
  rw [quadraticSubfieldEquivIndexTwoSubgroup]

/-- Forward evaluation of `quadraticSubfieldEquivIndexTwoSubgroup` yields `F.fixingSubgroup`. -/
@[simp]
theorem quadraticSubfieldEquivIndexTwoSubgroup_apply_coe
    (F : {F : IntermediateField ℚ K // finrank ℚ F = 2}) :
    (quadraticSubfieldEquivIndexTwoSubgroup F : Subgroup (K ≃ₐ[ℚ] K)) = F.val.fixingSubgroup := by
  rw [quadraticSubfieldEquivIndexTwoSubgroup]
  rfl

/-- Inverse evaluation of `quadraticSubfieldEquivIndexTwoSubgroup` sends `H` to `fixedField H`. -/
@[simp]
theorem quadraticSubfieldEquivIndexTwoSubgroup_symm_apply_coe
    (H : {H : Subgroup (K ≃ₐ[ℚ] K) // H.index = 2}) :
    (quadraticSubfieldEquivIndexTwoSubgroup.symm H : IntermediateField ℚ K) =
      IntermediateField.fixedField H.val := by
  rw [quadraticSubfieldEquivIndexTwoSubgroup]
  rfl

/-- An exponent-two Galois number field `K / ℚ` has `[K : ℚ] - 1` quadratic subfields. -/
theorem card_quadraticSubfield (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} = finrank ℚ K - 1 := by
  rw [Nat.card_congr quadraticSubfieldEquivIndexTwoSubgroup,
    card_subgroup_index_eq_two hexp, IsGalois.card_aut_eq_finrank]

/-- In an exponent-two Galois number field `K / ℚ`, the ramification index of any prime ideal `Q`
of `𝓞 K` above `2` divides `4` (refining `e₂ ∣ 8` to `e₂ ∣ 4`). -/
theorem ramificationIdx_dvd_four_of_liesOver_two
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    Q.ramificationIdx ℤ ∣ 4 := by
  obtain ⟨n, d, r, hsf, hr, -, htop, hfinrank⟩ := exists_squarefree_root_adjoin_range_eq_top hexp
  have hr' : ∀ i, r i ^ 2 = algebraMap ℤ K (d i) := fun i ↦ by simpa using hr i
  have hd : ∀ i, ¬ (4 : ℤ) ∣ d i := fun i ↦ TauCeti.Int.not_four_dvd_of_squarefree (hsf i)
  have hle : Q.ramificationIdx ℤ ≤ 4 := ramificationIdx_le_four hr' htop hd Q
  have hdvd_pow : Q.ramificationIdx ℤ ∣ 2 ^ n := by
    rw [← hfinrank, ← IsGalois.card_aut_eq_finrank,
      ← Ideal.card_inertia_eq_ramificationIdx ℤ (K ≃ₐ[ℚ] K) Q]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  rcases k with _ | _ | _ | k
  · rw [hk]; decide
  · rw [hk]; decide
  · rw [hk]; decide
  · exfalso
    have h8 : 8 ≤ Q.ramificationIdx ℤ := by
      rw [hk]
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- In an exponent-two Galois number field `K / ℚ`, the ramification index of any prime ideal `Q`
of `𝓞 K` above `2` belongs to `{1, 2, 4}`. -/
theorem ramificationIdx_mem_finset_of_liesOver_two
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    Q.ramificationIdx ℤ ∈ ({1, 2, 4} : Finset ℕ) := by
  have hdvd := ramificationIdx_dvd_four_of_liesOver_two hexp Q
  have hpos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
  have hle : Q.ramificationIdx ℤ ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases Q.ramificationIdx ℤ
  · simp
  · simp
  · exfalso; norm_num at hdvd
  · simp

variable {p : ℕ} [hp : Fact p.Prime]

/-- In an exponent-two Galois number field `K / ℚ`, a rational prime `p` is unramified in a
quadratic subfield `F` (`χ_{D_F}(p) ≠ 0`) iff the inertia group of `Q` above `p` fixes `F`. -/
theorem quadFieldChar_prime_ne_zero_iff_inertia_le
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (F : {F : IntermediateField ℚ K // finrank ℚ F = 2}) :
    quadFieldChar F.property p ≠ 0 ↔ Q.inertia (K ≃ₐ[ℚ] K) ≤ F.val.fixingSubgroup := by
  have := isAbelianGalois_of_exponent_dvd_two hexp
  let H : Subgroup (K ≃ₐ[ℚ] K) := _root_.fixingSubgroup (K ≃ₐ[ℚ] K) (F.val : Set K)
  have hH : H = F.val.fixingSubgroup := by
    ext σ
    simp [H, _root_.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
      AlgEquiv.smul_def]
  rw [ne_eq, quadFieldChar_prime_eq_zero_iff F.property p,
    NumberField.notMem_ramifiedPrimes_iff_inertia_le H hp.out Q ‹_› ‹_›, hH]

/-- In a Galois number field `K / ℚ`, a rational prime `p` splits in a quadratic subfield `F`
(`χ_{D_F}(p) = 1`) iff the decomposition group `stabilizer (K ≃ₐ[ℚ] K) Q` of a prime `Q` above `p`
fixes `F`. -/
theorem quadFieldChar_prime_eq_one_iff_stabilizer_le
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (F : {F : IntermediateField ℚ K // finrank ℚ F = 2}) :
    quadFieldChar F.property p = 1 ↔ stabilizer (K ≃ₐ[ℚ] K) Q ≤ F.val.fixingSubgroup := by
  let _ : Algebra.IsQuadraticExtension ℚ F.val := ⟨F.property⟩
  let H : Subgroup (K ≃ₐ[ℚ] K) := _root_.fixingSubgroup (K ≃ₐ[ℚ] K) (F.val : Set K)
  have hH : H = F.val.fixingSubgroup := by
    ext σ
    simp [H, _root_.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
      AlgEquiv.smul_def]
  have : IsGaloisGroup H (𝓞 F.val) (𝓞 K) :=
      IsGaloisGroup.of_isFractionRing H (𝓞 F.val) (𝓞 K) F.val K
  have : Q.IsMaximal := ‹Q.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)}) (by simpa using hp.out.ne_zero) Q)
  have hsplit := NumberField.ncard_primesOver_eq_finrank_iff F.val p
  rw [F.property] at hsplit
  rw [quadFieldChar_prime_eq_one_iff F.property p, hsplit,
    Ideal.ramificationIdxIn_eq_ramificationIdx (span {(p : ℤ)}) (Q.under (𝓞 F.val))
        (F.val ≃ₐ[ℚ] F.val),
    Ideal.inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) (Q.under (𝓞 F.val)) (F.val ≃ₐ[ℚ] F.val),
    ← mul_eq_one,
    Q.ramificationIdx_mul_inertiaDeg_under_eq_relIndex (A := ℤ) H (𝓞 F.val),
    Subgroup.relIndex_eq_one, hH]

/-- In an exponent-two Galois number field `K / ℚ`, a rational prime `p` is inert in a quadratic
subfield `F` (`χ_{D_F}(p) = -1`) iff the inertia group of `Q` fixes `F` while its decomposition
group does not. -/
theorem quadFieldChar_prime_eq_neg_one_iff_inertia_le_and_not_stabilizer_le
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (F : {F : IntermediateField ℚ K // finrank ℚ F = 2}) :
    quadFieldChar F.property p = -1 ↔
      Q.inertia (K ≃ₐ[ℚ] K) ≤ F.val.fixingSubgroup ∧
        ¬ stabilizer (K ≃ₐ[ℚ] K) Q ≤ F.val.fixingSubgroup := by
  constructor
  · intro h
    have h0 : quadFieldChar F.property p ≠ 0 := by rw [h]; norm_num
    have h1 : quadFieldChar F.property p ≠ 1 := by rw [h]; norm_num
    exact ⟨(quadFieldChar_prime_ne_zero_iff_inertia_le hexp Q F).mp h0,
      mt (quadFieldChar_prime_eq_one_iff_stabilizer_le Q F).mpr h1⟩
  · rintro ⟨hI, hD⟩
    have h0 : quadFieldChar F.property p ≠ 0 :=
      (quadFieldChar_prime_ne_zero_iff_inertia_le hexp Q F).mpr hI
    have h1 : quadFieldChar F.property p ≠ 1 :=
      mt (quadFieldChar_prime_eq_one_iff_stabilizer_le Q F).mp hD
    rcases quadFieldChar_isQuadratic F.property p with hz | ho | hn
    · exact absurd hz h0
    · exact absurd ho h1
    · exact hn

/-- In an exponent-two Galois number field `K / ℚ`, the number of quadratic subfields in which a
rational prime `p` is unramified (`χ_{D_F}(p) ≠ 0`) is `g * f - 1`, where `g` is the number of
primes of `𝓞 K` above `p` and `f` is their common residue degree. -/
theorem card_quadraticSubfield_unramified
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    Nat.card {F : {F : IntermediateField ℚ K // finrank ℚ F =
        2} // quadFieldChar F.property p ≠ 0} =
      (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * Q.inertiaDeg ℤ - 1 := by
  have hbij : {F : {F : IntermediateField ℚ K // finrank ℚ F =
      2} // quadFieldChar F.property p ≠ 0} ≃
      {H : Subgroup (K ≃ₐ[ℚ] K) // Q.inertia (K ≃ₐ[ℚ] K) ≤ H ∧ H.index = 2} :=
    { toFun := fun ⟨F, hF⟩ ↦
        ⟨F.val.fixingSubgroup,
          (quadFieldChar_prime_ne_zero_iff_inertia_le hexp Q F).mp hF,
          (quadraticSubfieldEquivIndexTwoSubgroup F).property⟩
      invFun := fun ⟨H, hIH, hH⟩ ↦
        let F := quadraticSubfieldEquivIndexTwoSubgroup.symm ⟨H, hH⟩
        ⟨F, (quadFieldChar_prime_ne_zero_iff_inertia_le hexp Q F).mpr <| by
          have heq : F.val.fixingSubgroup = H :=
            (quadraticSubfieldEquivIndexTwoSubgroup_apply_coe F).symm.trans
              (congrArg Subtype.val
                (quadraticSubfieldEquivIndexTwoSubgroup.apply_symm_apply ⟨H, hH⟩))
          rwa [heq]⟩
      left_inv := fun ⟨F, _⟩ ↦
        Subtype.ext (quadraticSubfieldEquivIndexTwoSubgroup.symm_apply_apply F)
      right_inv := fun ⟨H, _, hH⟩ ↦ Subtype.ext <| by
        dsimp only
        exact (quadraticSubfieldEquivIndexTwoSubgroup_apply_coe _).symm.trans
          (congrArg Subtype.val
            (quadraticSubfieldEquivIndexTwoSubgroup.apply_symm_apply ⟨H, hH⟩)) }
  rw [Nat.card_congr hbij, card_subgroup_le_and_index_eq_two hexp]
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p : ℤ)}) (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ Q (K ≃ₐ[ℚ] K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ Q (K ≃ₐ[ℚ] K),
    ← Ideal.card_inertia_eq_ramificationIdx ℤ (K ≃ₐ[ℚ] K) Q,
    ← Subgroup.index_mul_card (Q.inertia (K ≃ₐ[ℚ] K))] at hfund
  have hgf : (Q.inertia (K ≃ₐ[ℚ] K)).index =
      (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * Q.inertiaDeg ℤ := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Q.inertia (K ≃ₐ[ℚ] K))) ?_
    rw [← hfund]
    ring
  rw [hgf]

/-- In an exponent-two Galois number field `K / ℚ`, the number of quadratic subfields in which a
rational prime `p` splits (`χ_{D_F}(p) = 1`) is `g - 1`, where `g` is the number of primes of
`𝓞 K` above `p`. -/
theorem card_quadraticSubfield_split (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    Nat.card {F : {F : IntermediateField ℚ K // finrank ℚ F = 2} // quadFieldChar F.property p =
        1} =
      (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard - 1 := by
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ :=
    (inferInstance : Nonempty ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
  let _ := hQp
  let _ := hQlo
  have hbij : {F : {F : IntermediateField ℚ K // finrank ℚ F =
      2} // quadFieldChar F.property p = 1} ≃
      {H : Subgroup (K ≃ₐ[ℚ] K) // stabilizer (K ≃ₐ[ℚ] K) Q ≤ H ∧ H.index = 2} :=
    { toFun := fun ⟨F, hF⟩ ↦
        ⟨F.val.fixingSubgroup,
          (quadFieldChar_prime_eq_one_iff_stabilizer_le Q F).mp hF,
          (quadraticSubfieldEquivIndexTwoSubgroup F).property⟩
      invFun := fun ⟨H, hDH, hH⟩ ↦
        let F := quadraticSubfieldEquivIndexTwoSubgroup.symm ⟨H, hH⟩
        ⟨F, (quadFieldChar_prime_eq_one_iff_stabilizer_le Q F).mpr <| by
          have heq : F.val.fixingSubgroup = H :=
            (quadraticSubfieldEquivIndexTwoSubgroup_apply_coe F).symm.trans
              (congrArg Subtype.val
                (quadraticSubfieldEquivIndexTwoSubgroup.apply_symm_apply ⟨H, hH⟩))
          rwa [heq]⟩
      left_inv := fun ⟨F, _⟩ ↦
        Subtype.ext (quadraticSubfieldEquivIndexTwoSubgroup.symm_apply_apply F)
      right_inv := fun ⟨H, _, hH⟩ ↦ Subtype.ext <| by
        dsimp only
        exact (quadraticSubfieldEquivIndexTwoSubgroup_apply_coe _).symm.trans
          (congrArg Subtype.val
            (quadraticSubfieldEquivIndexTwoSubgroup.apply_symm_apply ⟨H, hH⟩)) }
  rw [Nat.card_congr hbij, card_subgroup_le_and_index_eq_two hexp,
    index_stabilizer,
    Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 K) (K ≃ₐ[ℚ] K) (span {(p : ℤ)}) Q]

/-- In an exponent-two Galois number field `K / ℚ`, the number of quadratic subfields in which a
rational prime `p` is inert (`χ_{D_F}(p) = -1`) is `g * (f - 1)` (`0` when `f = 1` and `g` when
`f = 2`). -/
theorem card_quadraticSubfield_inert
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    Nat.card {F : {F : IntermediateField ℚ K // finrank ℚ F = 2} // quadFieldChar F.property p =
        -1} =
      (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * (Q.inertiaDeg ℤ - 1) := by
  classical
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  set g := (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard
  set f := Q.inertiaDeg ℤ
  have hgpos : 1 ≤ g := one_le_ncard_primesOver (p := p) Q
  have hfpos : 1 ≤ f := Ideal.inertiaDeg_pos Q ℤ
  have hunr := card_quadraticSubfield_unramified (p := p) hexp Q
  have hspl := card_quadraticSubfield_split (K := K) (p := p) hexp
  let sUnr := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p ≠ 0)
  let sSpl := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = 1)
  let sInert := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = -1)
  have hpart : sUnr = sSpl ∪ sInert := by
    ext F
    simp only [sUnr, sSpl, sInert, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases quadFieldChar_isQuadratic F.property p with hz | ho | hn
    · simp [hz]
    · simp [ho]
    · simp [hn]
  have hdisj : Disjoint sSpl sInert := by
    rw [Finset.disjoint_left]
    intro F h1 h2
    simp only [sSpl, sInert, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    norm_num at h2
  have hcardU : sUnr.card = g * f - 1 := by
    rw [← Fintype.card_coe]
    simpa [sUnr, Nat.card_eq_fintype_card, g, f] using hunr
  have hcardS : sSpl.card = g - 1 := by
    rw [← Fintype.card_coe]
    simpa [sSpl, Nat.card_eq_fintype_card, g] using hspl
  have hcardI : Nat.card {F : Φ // quadFieldChar F.property p = -1} = sInert.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun F ↦ by simp [sInert])
  have hsum : sUnr.card = sSpl.card + sInert.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  rw [hcardI]
  have hgf_pos : 1 ≤ g * f := Nat.mul_le_mul hgpos hfpos
  zify [hgf_pos, hgpos, hfpos] at hcardU hcardS ⊢
  linarith

/-- In an exponent-two Galois number field `K / ℚ`, the number of quadratic subfields in which a
rational prime `p` ramifies (`χ_{D_F}(p) = 0`) is `[K : ℚ] - g * f`. -/
theorem card_quadraticSubfield_ramified
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    Nat.card {F : {F : IntermediateField ℚ K // finrank ℚ F = 2} // quadFieldChar F.property p =
        0} =
      finrank ℚ K - (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * Q.inertiaDeg ℤ := by
  classical
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  set g := (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard
  set f := Q.inertiaDeg ℤ
  have hgpos : 1 ≤ g := one_le_ncard_primesOver (p := p) Q
  have hfpos : 1 ≤ f := Ideal.inertiaDeg_pos Q ℤ
  have hgf_pos : 1 ≤ g * f := Nat.mul_le_mul hgpos hfpos
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p : ℤ)}) (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ Q (K ≃ₐ[ℚ] K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ Q (K ≃ₐ[ℚ] K),
    IsGalois.card_aut_eq_finrank] at hfund
  have hgf_le : g * f ≤ finrank ℚ K := by
    rw [← hfund]
    have he : 1 ≤ Q.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ Q
    calc g * f = g * (1 * f) := by ring
      _ ≤ g * (Q.ramificationIdx ℤ * f) :=
          Nat.mul_le_mul_left g (Nat.mul_le_mul_right f he)
  have htot : Fintype.card Φ = finrank ℚ K - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_quadraticSubfield hexp
  have hunr : Fintype.card {F : Φ // quadFieldChar F.property p ≠ 0} = g * f - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_quadraticSubfield_unramified hexp Q
  have hcompl : Fintype.card {F : Φ // quadFieldChar F.property p = 0} +
      Fintype.card {F : Φ // quadFieldChar F.property p ≠ 0} = Fintype.card Φ := by
    have hc := Fintype.card_subtype_compl (fun F : Φ ↦ quadFieldChar F.property p = 0)
    have hle := Fintype.card_subtype_le (fun F : Φ ↦ quadFieldChar F.property p = 0)
    change Fintype.card {F : Φ // quadFieldChar F.property p = 0} +
      Fintype.card {F : Φ // ¬ quadFieldChar F.property p = 0} = Fintype.card Φ
    omega
  have hposK : 1 ≤ finrank ℚ K := finrank_pos
  rw [Nat.card_eq_fintype_card]
  zify [hgf_pos, hgf_le, hposK] at htot hunr hcompl ⊢
  linarith

/-- In an exponent-two Galois number field `K / ℚ`, the residue degree of any prime ideal `Q` of
`𝓞 K` above any rational prime `p` belongs to `{1, 2}`. -/
theorem inertiaDeg_mem_finset_of_exponent_dvd_two
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    Q.inertiaDeg ℤ ∈ ({1, 2} : Finset ℕ) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp
      (inertiaDeg_dvd_two_of_exponent_dvd_two (p := p) hexp Q) with hf | hf <;> simp [hf]

/-- In an exponent-two Galois number field `K / ℚ`, the ramification index of any prime ideal `Q`
of `𝓞 K` above an odd rational prime `p ≠ 2` divides `2`. -/
theorem ramificationIdx_dvd_two_of_ne_two (hodd : p ≠ 2)
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    Q.ramificationIdx ℤ ∣ 2 := by
  obtain ⟨_, d, r, hsf, hr, -, htop, -⟩ := exists_squarefree_root_adjoin_range_eq_top hexp
  have hr' : ∀ i, r i ^ 2 = algebraMap ℤ K (d i) := fun i ↦ by simpa using hr i
  have hd : ∀ i, ¬ (p : ℤ) ^ 2 ∣ d i := fun i h ↦
    (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hsf i _ (by rwa [← pow_two]))
  have hle : Q.ramificationIdx ℤ ≤ 2 := ramificationIdx_le_two hr' htop hodd hd Q
  have hpos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
  interval_cases Q.ramificationIdx ℤ <;> decide

/-- In an exponent-two Galois number field `K / ℚ`, the ramification index of any prime ideal `Q`
of `𝓞 K` above an odd rational prime `p ≠ 2` belongs to `{1, 2}`. -/
theorem ramificationIdx_mem_finset_of_ne_two (hodd : p ≠ 2)
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    Q.ramificationIdx ℤ ∈ ({1, 2} : Finset ℕ) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp
      (ramificationIdx_dvd_two_of_ne_two hodd hexp Q) with he | he <;> simp [he]

private lemma inv_prod_powerSeries {ι : Type*} (s : Finset ι) (g : ι → ℂ⟦X⟧) :
    (∏ i ∈ s, g i)⁻¹ = ∏ i ∈ s, (g i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      exact (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (by simp)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

private lemma prod_quadFieldChar_partition {M : Type*} [CommMonoid M]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (A : {F : IntermediateField ℚ K // finrank ℚ F = 2} → M) :
    ∃ s0 s1 sm1 : Finset {F : IntermediateField ℚ K // finrank ℚ F = 2},
      (∀ F ∈ s0, quadFieldChar F.property p = 0) ∧
      (∀ F ∈ s1, quadFieldChar F.property p = 1) ∧
      (∀ F ∈ sm1, quadFieldChar F.property p = -1) ∧
      s1.card = (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard - 1 ∧
      sm1.card = (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * (Q.inertiaDeg ℤ - 1) ∧
      (∏ F, A F) = (∏ F ∈ s0, A F) * ((∏ F ∈ s1, A F) * (∏ F ∈ sm1, A F)) := by
  classical
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  let s0 := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = 0)
  let s1 := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = 1)
  let sm1 := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = -1)
  have hs_disj01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun F h0 h1 ↦ by
    simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; norm_num at h1
  have hs_disj0m : Disjoint s0 sm1 := Finset.disjoint_left.mpr fun F h0 hm ↦ by
    simp only [s0, sm1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hm
    rw [h0] at hm; norm_num at hm
  have hs_disj1m : Disjoint s1 sm1 := Finset.disjoint_left.mpr fun F h1 hm ↦ by
    simp only [s1, sm1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hm
    rw [h1] at hm; norm_num at hm
  have huniv : (Finset.univ : Finset Φ) = s0 ∪ (s1 ∪ sm1) := by
    ext F
    simp only [s0, s1, sm1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases quadFieldChar_isQuadratic F.property p with hz | ho | hn
    · simp [hz]
    · simp [ho]
    · simp [hn]
  refine ⟨s0, s1, sm1,
    fun F hF ↦ (Finset.mem_filter.mp hF).2,
    fun F hF ↦ (Finset.mem_filter.mp hF).2,
    fun F hF ↦ (Finset.mem_filter.mp hF).2, ?_, ?_, ?_⟩
  · have hspl := card_quadraticSubfield_split (K := K) (p := p) hexp
    rw [← Fintype.card_coe]
    simpa [s1, Nat.card_eq_fintype_card] using hspl
  · have hinert := card_quadraticSubfield_inert (p := p) hexp Q
    rw [← Fintype.card_coe]
    simpa [sm1, Nat.card_eq_fintype_card] using hinert
  · rw [huniv, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hs_disj01, hs_disj0m⟩),
      Finset.prod_union hs_disj1m]

/-- **Formal local Euler-factor denominator identity in `PowerSeries ℂ`.** For any rational prime
`p` and any prime `Q` of `𝓞 K` above `p` in an exponent-two Galois number field `K / ℚ`, with
residue degree `f = Q.inertiaDeg ℤ` and `g` primes above `p`,
`(1 - X ^ f) ^ g = (1 - X) * ∏_F (1 - χ_{D_F}(p) X)` in `ℂ⟦X⟧`. -/
theorem one_sub_X_pow_inertiaDeg_pow_eq
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    ((1 : ℂ⟦X⟧) - PowerSeries.X ^ Q.inertiaDeg ℤ) ^
        (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard =
      (1 - PowerSeries.X) *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
          (1 - PowerSeries.C (quadFieldChar F.property p) * PowerSeries.X) := by
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  set g := (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard
  set f := Q.inertiaDeg ℤ
  have hg_pos : 1 ≤ g := one_le_ncard_primesOver (p := p) Q
  let P : Φ → ℂ⟦X⟧ := fun F ↦ 1 - PowerSeries.C (quadFieldChar F.property p) * PowerSeries.X
  obtain ⟨s0, s1, sm1, hs0, hs1, hsm1, hs1_card, hsm1_card, hprod_split⟩ :=
    prod_quadFieldChar_partition (p := p) hexp Q P
  have hs0_prod : (∏ F ∈ s0, P F) = 1 := by
    refine Finset.prod_eq_one fun F hF ↦ ?_
    have hz := hs0 F hF
    dsimp only [P]; rw [hz]; simp
  have hs1_prod : (∏ F ∈ s1, P F) = (1 - PowerSeries.X) ^ (g - 1) := by
    have hcongr : (∏ F ∈ s1, P F) = ∏ _ ∈ s1, ((1 : ℂ⟦X⟧) - PowerSeries.X) := by
      refine Finset.prod_congr rfl fun F hF ↦ ?_
      have ho := hs1 F hF
      dsimp only [P]; rw [ho]; simp
    rw [hcongr, Finset.prod_const, hs1_card]
  have hsm1_prod : (∏ F ∈ sm1, P F) = (1 + PowerSeries.X) ^ (g * (f - 1)) := by
    have hcongr : (∏ F ∈ sm1, P F) = ∏ _ ∈ sm1, ((1 : ℂ⟦X⟧) + PowerSeries.X) := by
      refine Finset.prod_congr rfl fun F hF ↦ ?_
      have hn := hsm1 F hF
      dsimp only [P]; rw [hn]; simp
    rw [hcongr, Finset.prod_const, hsm1_card]
  change (1 - (PowerSeries.X : ℂ⟦X⟧) ^ f) ^ g = (1 - PowerSeries.X) * ∏ F : Φ, P F
  rw [hprod_split, hs0_prod, one_mul, hs1_prod, hsm1_prod, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hg_pos]
  rcases (Nat.dvd_prime Nat.prime_two).mp
      (inertiaDeg_dvd_two_of_exponent_dvd_two (p := p) hexp Q) with hf1 | hf2
  · have hf1' : f = 1 := hf1
    rw [hf1']; simp
  · have hf2' : f = 2 := hf2
    rw [hf2']
    have hmul : ((1 : ℂ⟦X⟧) - PowerSeries.X) * (1 + PowerSeries.X) = 1 - PowerSeries.X ^ 2 := by
      ring
    rw [show g * (2 - 1) = g by omega, ← mul_pow, hmul]

/-- **Formal local Euler-factor identity in `PowerSeries ℂ`.** For any rational prime `p` and any
prime `Q` of `𝓞 K` above `p` in an exponent-two Galois number field `K / ℚ`,
`((1 - X ^ f) ^ g)⁻¹ = (1 - X)⁻¹ * ∏_F (1 - χ_{D_F}(p) X)⁻¹` in `ℂ⟦X⟧`. -/
theorem inv_one_sub_X_pow_inertiaDeg_pow_eq
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    (((1 : ℂ⟦X⟧) - PowerSeries.X ^ Q.inertiaDeg ℤ) ^
        (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard)⁻¹ =
      (1 - PowerSeries.X)⁻¹ *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
          (1 - PowerSeries.C (quadFieldChar F.property p) * PowerSeries.X)⁻¹ := by
  rw [one_sub_X_pow_inertiaDeg_pow_eq hexp Q, PowerSeries.mul_inv_rev, inv_prod_powerSeries,
    mul_comm]

end LocalCounts

end TauCeti.Multiquadratic

end
