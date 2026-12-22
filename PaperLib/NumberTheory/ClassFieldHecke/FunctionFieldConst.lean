/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldNorm
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldWeil
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Character
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Cyclic

/-!
# Constant-Field Layers and the Constant-Field Invariant for Global Function Fields

Canonical constant-field layers inside `AbsoluteGaloisGroup K` for a global function field `K / Fq`,
and the invariant map `constInv : H²(constLayer hK W n hn, ffGlobalFormation hK) →+ AddCircle 1`
compatible with inflation, restriction, and conjugation.
-/

public section
noncomputable section
open CategoryTheory IntermediateField TauCeti.ClassFieldTheory

namespace TauCeti.FunctionField

/-! ### 1. Idele degree and idele-class degree -/
section IdeleDegreeProps

variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]

private theorem place_degree_map (e : F ≃ₐ[k] L) (P : Place k F) :
    (P.map e).degree = P.degree := by
  rw [Place.degree_eq_finrank, Place.degree_eq_finrank]
  exact (Place.residueFieldEquivMap e P).toLinearEquiv.finrank_eq.symm

/-- Global idele degree is invariant under `k`-algebra isomorphisms of function fields. -/
theorem ideleDegree_ffIdeleEquiv (e : F ≃ₐ[k] L) (a : FunctionFieldIdeleGroup k F) :
    ideleDegree (ffIdeleEquiv k e a) = ideleDegree a := by
  have he : Function.Bijective (Place.map e) := Function.bijective_iff_has_inverse.2
    ⟨Place.map e.symm, fun P ↦ Place.map_symm_map e P, fun Q ↦ Place.map_map_symm e Q⟩
  rw [ideleDegree_def, ideleDegree_def, ← finsum_comp_equiv (Equiv.ofBijective (Place.map e) he)]
  refine finsum_congr fun P ↦ ?_
  rw [Equiv.ofBijective_apply, place_degree_map e P, coe_ffIdeleEquiv, ffAdeleEquiv_apply,
    Place.ord_def, Place.ord_def, Place.completionPlace_valuation,
    Place.completionPlace_valuation, Place.valuation_completionCongr, Place.map_symm_map]

/-- Extending an idele along a finite extension `L / F` multiplies `ideleDegree` by `[L : F]`. -/
theorem ideleDegree_ffIdeleExtension [Finite k] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] (hF : IsFunctionField k F) (a : FunctionFieldIdeleGroup k F) :
    ideleDegree (ffIdeleExtension k F L a) = (Module.finrank F L : ℤ) * ideleDegree a := by
  rw [← ideleDegree_ffIdeleNorm k F L hF, ffIdeleNorm_ffIdeleExtension, ideleDegree_pow]

/-- The degree of the exact constant field divides `ideleDegree` of every idele. -/
theorem finrank_algebraicClosure_dvd_ideleDegree (a : FunctionFieldIdeleGroup k F) :
    (Module.finrank k (algebraicClosure k F) : ℤ) ∣ ideleDegree a := by
  rw [ideleDegree_def, finsum_eq_sum _ (hasFiniteSupport_completionOrd_mul_degree a)]
  refine Finset.dvd_sum fun P _ ↦ dvd_mul_of_dvd_left ?_ _
  exact_mod_cast Place.finrank_algebraicClosure_dvd_degree P

/-- Over a finite field `k`, there is an idele of `F` of degree `[algebraicClosure k F : k]`. -/
theorem exists_ideleDegree_eq_finrank_algebraicClosure [Finite k] (hF : IsFunctionField k F) :
    ∃ a : FunctionFieldIdeleGroup k F,
      ideleDegree a = (Module.finrank k (algebraicClosure k F) : ℤ) := by
  classical
  have _ : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure k F) := Module.finite_of_finite k
  obtain ⟨D₁, hD₁⟩ := exists_divisor_degree_one hF.algebraicClosure inferInstance
  let toBasePlace : Place (algebraicClosure k F) F → Place k F := fun P ↦
    { valuation := P.valuation, valuation_surjective := P.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        rw [IsScalarTower.algebraMap_apply k (algebraicClosure k F) F]
        exact P.isTrivialOn.eq_one _
          ((map_ne_zero_iff _ (algebraMap k (algebraicClosure k F)).injective).2 hc)⟩ }
  have hdeg (P : Place (algebraicClosure k F) F) :
      (toBasePlace P).degree = Module.finrank k (algebraicClosure k F) * P.degree := by
    have _ : FiniteDimensional k (toBasePlace P).ResidueField :=
      (toBasePlace P).finiteDimensional_residueField hF
    have _ : FiniteDimensional (algebraicClosure k F) P.ResidueField :=
      P.finiteDimensional_residueField hF.algebraicClosure
    have h1 := Module.natCard_eq_pow_finrank (K := k) (V := (toBasePlace P).ResidueField)
    have h2 := Module.natCard_eq_pow_finrank (K := algebraicClosure k F) (V := P.ResidueField)
    have h3 := Module.natCard_eq_pow_finrank (K := k) (V := algebraicClosure k F)
    have hint : (toBasePlace P).integers = P.integers := by
      ext x; rw [Place.mem_integers_iff, Place.mem_integers_iff]
    have hcard : Nat.card (toBasePlace P).ResidueField = Nat.card P.ResidueField :=
      congrArg (fun R : ValuationSubring F ↦ Nat.card (IsLocalRing.ResidueField R)) hint
    rw [hcard, h2, h3, ← pow_mul, ← (toBasePlace P).degree_eq_finrank, ← P.degree_eq_finrank] at h1
    exact Nat.pow_right_injective (Finite.one_lt_card (α := k)) h1.symm
  choose zP hzP using fun P : Place (algebraicClosure k F) F ↦
    exists_ideleDegree_eq_degree (toBasePlace P)
  refine ⟨∏ P ∈ D₁.support, (zP P) ^ (D₁ P), ?_⟩
  rw [← ideleDegreeHom_ofMul, ofMul_prod, map_sum]
  simp only [ofMul_zpow, map_zsmul, ideleDegreeHom_ofMul, hzP, hdeg, zsmul_eq_mul, Int.cast_id]
  have hsum : ∑ P ∈ D₁.support, D₁ P * ((Module.finrank k (algebraicClosure k F) * P.degree : ℕ) :
      ℤ) = (Module.finrank k (algebraicClosure k F) : ℤ) *
        ∑ P ∈ D₁.support, D₁ P * (P.degree : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun P _ ↦ by push_cast; ring
  rw [hsum, ← Divisor.degree_eq_sum_support, hD₁, mul_one]

/-- The global idele-class degree `C_F →+ ℤ`, induced by `ideleDegree` via the product formula. -/
def ideleClassDegree (hF : IsFunctionField k F) :
    Additive (FunctionFieldIdeleClassGroup hF) →+ ℤ :=
  MonoidHom.toAdditive <| QuotientGroup.lift (principalIdeleSubgroup hF)
    (AddMonoidHom.toMultiplicative (ideleDegreeHom k F)) fun _ ⟨x, hx⟩ ↦
      hx ▸ Multiplicative.toAdd.injective (ideleDegree_principal hF x)

@[simp]
theorem ideleClassDegree_mk (hF : IsFunctionField k F) (a : FunctionFieldIdeleGroup k F) :
    ideleClassDegree hF (.ofMul (a : FunctionFieldIdeleClassGroup hF)) = ideleDegree a := by
  unfold ideleClassDegree; rfl

theorem ideleClassDegree_ffIdeleClassNorm [Finite k] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] (hF : IsFunctionField k F)
    (c : FunctionFieldIdeleClassGroup (hF.finite_extension (E := L))) :
    ideleClassDegree hF (.ofMul (ffIdeleClassNorm (L := L) hF c)) =
      ideleClassDegree (hF.finite_extension (E := L)) (.ofMul c) := by
  induction c using QuotientGroup.induction_on with | H a =>
  rw [ffIdeleClassNorm_mk, ideleClassDegree_mk, ideleClassDegree_mk, ideleDegree_ffIdeleNorm]

theorem ideleClassDegree_ffIdeleClassExtension [Finite k] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] (hF : IsFunctionField k F) (c : FunctionFieldIdeleClassGroup hF) :
    ideleClassDegree (hF.finite_extension (E := L))
        (.ofMul (ffIdeleClassExtension (L := L) hF c)) =
      (Module.finrank F L : ℤ) * ideleClassDegree hF (.ofMul c) := by
  induction c using QuotientGroup.induction_on with | H a =>
  rw [ffIdeleClassExtension_mk, ideleClassDegree_mk, ideleClassDegree_mk,
    ideleDegree_ffIdeleExtension hF]

theorem ideleClassDegree_ffIdeleClassEquiv (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    (e : F ≃ₐ[k] L) (c : FunctionFieldIdeleClassGroup hF) :
    ideleClassDegree hL (.ofMul (ffIdeleClassEquiv hF hL e c)) =
      ideleClassDegree hF (.ofMul c) := by
  induction c using QuotientGroup.induction_on with | H a =>
  rw [ffIdeleClassEquiv_mk, ideleClassDegree_mk, ideleClassDegree_mk, ideleDegree_ffIdeleEquiv]

end IdeleDegreeProps

/-! ### 2. Constant subfields, subgroups, and cyclic constant-field layers -/

private theorem ringChar_prime (Fq : Type*) [Field Fq] [Finite Fq] : (ringChar Fq).Prime := by
  let _ := Fintype.ofFinite Fq; obtain ⟨_, hp, _⟩ := FiniteField.card Fq (ringChar Fq); exact hp

/-- The exponent `e₀` with `|Fq| = (ringChar Fq) ^ e₀`. -/
def constExp (Fq : Type*) [Field Fq] : ℕ := Nat.log (ringChar Fq) (Nat.card Fq)

theorem ringChar_pow_constExp (Fq : Type*) [Field Fq] [Finite Fq] :
    (ringChar Fq) ^ constExp Fq = Nat.card Fq := by
  let _ := Fintype.ofFinite Fq; obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  rw [constExp, Nat.card_eq_fintype_card, hcard, Nat.log_pow hp.one_lt]

theorem constExp_pos (Fq : Type*) [Field Fq] [Finite Fq] : 0 < constExp Fq := by
  let _ := Fintype.ofFinite Fq; obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  rw [constExp, Nat.card_eq_fintype_card, hcard, Nat.log_pow hp.one_lt]; exact n.pos

theorem constExp_ne_zero (Fq : Type*) [Field Fq] [Finite Fq] : constExp Fq ≠ 0 :=
  (constExp_pos Fq).ne'

private theorem charP_sepClosure (Fq K : Type) [Field Fq] [Field K]
    [Algebra Fq (SeparableClosure K)] : CharP (SeparableClosure K) (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq (SeparableClosure K)).injective _

section ConstSubfield

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq (SeparableClosure K)]

variable (Fq K) in
/-- The finite subfield `𝔽_{q^m}` inside `SeparableClosure K`. -/
def constSubfield (m : ℕ) : Subfield (SeparableClosure K) :=
  let _ : Fact (ringChar Fq).Prime := ⟨ringChar_prime Fq⟩
  let _ : CharP (SeparableClosure K) (ringChar Fq) := charP_sepClosure Fq K
  frobeniusFixedSubfield (SeparableClosure K) (ringChar Fq) (constExp Fq * m)

@[simp]
theorem mem_constSubfield_iff {m : ℕ} {x : SeparableClosure K} :
    x ∈ constSubfield Fq K m ↔ x ^ (Nat.card Fq ^ m) = x := by
  let _ : Fact (ringChar Fq).Prime := ⟨ringChar_prime Fq⟩
  let _ : CharP (SeparableClosure K) (ringChar Fq) := charP_sepClosure Fq K
  rw [constSubfield, mem_frobeniusFixedSubfield, pow_mul, ringChar_pow_constExp]

theorem finite_constSubfield {m : ℕ} (hm : m ≠ 0) : Finite (constSubfield Fq K m) := by
  let _ : Fact (ringChar Fq).Prime := ⟨ringChar_prime Fq⟩
  let _ : CharP (SeparableClosure K) (ringChar Fq) := charP_sepClosure Fq K
  exact finite_frobeniusFixedSubfield _ (ringChar Fq) _ (mul_ne_zero (constExp_ne_zero Fq) hm)

theorem natCard_constSubfield {m : ℕ} (hm : m ≠ 0) :
    Nat.card (constSubfield Fq K m) = Nat.card Fq ^ m := by
  let _ : Fact (ringChar Fq).Prime := ⟨ringChar_prime Fq⟩
  let _ : CharP (SeparableClosure K) (ringChar Fq) := charP_sepClosure Fq K
  rw [constSubfield, card_frobeniusFixedSubfield _ (ringChar Fq) _
    (mul_ne_zero (constExp_ne_zero Fq) hm), pow_mul, ringChar_pow_constExp]

private theorem pow_pow_eq_self {M : Type*} [Monoid M] {x : M} {a : ℕ} (hx : x ^ a = x) :
    ∀ {k : ℕ}, k ≠ 0 → x ^ (a ^ k) = x
  | 0, hk => absurd rfl hk
  | 1, _ => by simpa using hx
  | k + 2, _ => by rw [pow_succ, pow_mul, pow_pow_eq_self hx (Nat.succ_ne_zero k), hx]

theorem algebraMap_mem_constSubfield {m : ℕ} (hm : m ≠ 0) (c : Fq) :
    algebraMap Fq (SeparableClosure K) c ∈ constSubfield Fq K m := by
  let _ := Fintype.ofFinite Fq; rw [mem_constSubfield_iff, ← map_pow]
  have hc : c ^ Nat.card Fq = c := by rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card c
  rw [pow_pow_eq_self hc hm]

theorem constSubfield_mono_dvd {m n : ℕ} (h : m ∣ n) :
    constSubfield Fq K m ≤ constSubfield Fq K n := by
  rcases h with ⟨k, rfl⟩; intro x hx; rw [mem_constSubfield_iff] at hx ⊢
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [pow_mul]; exact pow_pow_eq_self hx hk

theorem apply_mem_constSubfield (g : AbsoluteGaloisGroup K) {m : ℕ} {x : SeparableClosure K}
    (hx : x ∈ constSubfield Fq K m) : g x ∈ constSubfield Fq K m := by
  rw [mem_constSubfield_iff] at hx ⊢; rw [← map_pow, hx]

variable (Fq K) in
/-- The constant-field extension `K(𝔽_{q^m})` inside `SeparableClosure K`. -/
def constField (m : ℕ) : IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K (constSubfield Fq K m : Set (SeparableClosure K))

theorem mem_constField_of_mem_constSubfield {m : ℕ} {x : SeparableClosure K}
    (hx : x ∈ constSubfield Fq K m) : x ∈ constField Fq K m :=
  IntermediateField.subset_adjoin K _ hx

theorem finiteDimensional_constField {m : ℕ} (hm : m ≠ 0) :
    FiniteDimensional K (constField Fq K m) := by
  have _ : Finite (constSubfield Fq K m : Set (SeparableClosure K)) := finite_constSubfield hm
  refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ⟨Polynomial.X ^ (Nat.card Fq ^ m) -
    Polynomial.X, Polynomial.monic_X_pow_sub (p := Polynomial.X) ?_, by
      simp [mem_constSubfield_iff.1 hx]⟩
  rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_pow hm (Finite.one_lt_card (α := Fq))

variable [Algebra Fq K]

theorem normal_constField {m : ℕ} (hm : m ≠ 0) : Normal K (constField Fq K m) := by
  let _ : Fact (ringChar Fq).Prime := ⟨ringChar_prime Fq⟩
  let _ : CharP K (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq K).injective _
  let _ : CharP (SeparableClosure K) (ringChar Fq) := charP_sepClosure Fq K
  let p : Polynomial K := Polynomial.X ^ (Nat.card Fq ^ m) - Polynomial.X
  have hp_ne : p ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hm (Finite.one_lt_card))
  have hsep : p.Separable := _root_.galois_poly_separable (ringChar Fq) (Nat.card Fq ^ m) <|
    (ringChar_pow_constExp Fq ▸ pow_mul (ringChar Fq) (constExp Fq) m ▸
      dvd_pow_self _ (mul_ne_zero (constExp_ne_zero Fq) hm))
  have hsplit : (p.map (algebraMap K (SeparableClosure K))).Splits :=
    IsSepClosed.splits_of_separable _ hsep.map
  have hroot : (constSubfield Fq K m : Set (SeparableClosure K)) = p.rootSet _ := by
    ext x; simp [p, Polynomial.mem_rootSet, hp_ne, sub_eq_zero]
  have hsf : Polynomial.IsSplittingField K (constField Fq K m) p := by
    rw [constField, hroot]; exact IntermediateField.adjoin_rootSet_isSplittingField hsplit
  exact Normal.of_isSplittingField p

variable (Fq K) in
/-- The open normal subgroup of `AbsoluteGaloisGroup K` fixing `𝔽_{q^m}`. -/
def constSubgroup (m : ℕ) (hm : m ≠ 0) :
    OpenNormalSubgroup (AbsoluteGaloisGroup K) :=
  let _ := finiteDimensional_constField (Fq := Fq) (K := K) hm
  let _ := normal_constField (Fq := Fq) (K := K) hm
  galoisOpenNormalSubgroup K (constField Fq K m) (constField Fq K m).val

@[simp]
theorem mem_constSubgroup_iff {m : ℕ} (hm : m ≠ 0) {g : AbsoluteGaloisGroup K} :
    g ∈ constSubgroup Fq K m hm ↔ ∀ x ∈ constSubfield Fq K m, g x = x := by
  let _ := finiteDimensional_constField (Fq := Fq) (K := K) hm
  let _ := normal_constField (Fq := Fq) (K := K) hm
  change g ∈ (galoisOpenNormalSubgroup K _ (constField Fq K m).val).toSubgroup ↔ _
  rw [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val,
    IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun hg x hx ↦ hg x (mem_constField_of_mem_constSubfield hx), fun hg x hx ↦ ?_⟩
  have hle : constField Fq K m ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    IntermediateField.adjoin_le_iff.2 fun y hy ↦
      (IntermediateField.mem_fixedField_zpowers_iff g y).2 (hg y hy)
  exact (IntermediateField.mem_fixedField_zpowers_iff g x).1 (hle hx)

theorem fixedField_constSubgroup {m : ℕ} (hm : m ≠ 0) :
    fixedField (constSubgroup Fq K m hm).toSubgroup = constField Fq K m := by
  let _ := finiteDimensional_constField (Fq := Fq) (K := K) hm
  let _ := normal_constField (Fq := Fq) (K := K) hm
  change fixedField (galoisOpenNormalSubgroup K _ (constField Fq K m).val).toSubgroup = _
  rw [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val]
  exact InfiniteGalois.fixedField_fixingSubgroup (constField Fq K m)

theorem constSubgroup_anti_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m ∣ n) :
    constSubgroup Fq K n hn ≤ constSubgroup Fq K m hm := fun _ hg ↦
  (mem_constSubgroup_iff hm).2 fun x hx ↦
    (mem_constSubgroup_iff hn).1 hg x (constSubfield_mono_dvd h hx)

variable [IsScalarTower Fq K (SeparableClosure K)]

/-- The degree of the exact constant field of `fixedField W` over `Fq`. -/
def constDeg (_hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K)) : ℕ :=
  Module.finrank Fq (algebraicClosure Fq (fixedField W.toSubgroup))

omit [Finite Fq] in
theorem constDeg_pos (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K)) :
    0 < constDeg hK W := by
  have hF := hK.finite_extension (E := fixedField W.toSubgroup)
  have _ := hF.finiteDimensional_algebraicClosure
  exact Module.finrank_pos

omit [Finite Fq] in
theorem constDeg_ne_zero (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K)) :
    constDeg hK W ≠ 0 :=
  (constDeg_pos hK W).ne'

/-- The image of the exact constant field of `fixedField W` in `SeparableClosure K` is
`constSubfield Fq K (constDeg hK W)`. -/
theorem mem_constSubfield_constDeg_iff (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (x : SeparableClosure K) :
    x ∈ constSubfield Fq K (constDeg hK W) ↔
      ∃ y : algebraicClosure Fq (fixedField W.toSubgroup),
        ((y : fixedField W.toSubgroup) : SeparableClosure K) = x := by
  let _ : Fact (ringChar Fq).Prime := ⟨ringChar_prime Fq⟩
  let _ : CharP (SeparableClosure K) (ringChar Fq) := charP_sepClosure Fq K
  let F := fixedField W.toSubgroup
  have hF : IsFunctionField Fq F := hK.finite_extension (E := F)
  have _ : FiniteDimensional Fq (algebraicClosure Fq F) := hF.finiteDimensional_algebraicClosure
  let S : Subfield (SeparableClosure K) :=
    (algebraicClosure Fq F).toSubfield.map F.val.toRingHom
  have hcard : Nat.card S = (ringChar Fq) ^ (constExp Fq * constDeg hK W) := by
    have he : algebraicClosure Fq F ≃ S :=
      Equiv.ofBijective (fun y ↦ ⟨(y : F), y.val, y.property, rfl⟩)
        ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : S → SeparableClosure K)
            hab)),
          fun ⟨_, a, ha, hax⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩
    rw [← Nat.card_congr he, Module.natCard_eq_pow_finrank (K := Fq), pow_mul,
      ringChar_pow_constExp]
    rfl
  have hS : S = constSubfield Fq K (constDeg hK W) :=
    eq_frobeniusFixedSubfield_of_natCard (SeparableClosure K) (ringChar Fq) _ hcard
  rw [← hS]
  exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨⟨a, ha⟩, hx⟩, fun ⟨y, hx⟩ ↦ ⟨y.val, y.property, hx⟩⟩

theorem constSubfield_constDeg_le_fixedField (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) :
    constSubfield Fq K (constDeg hK W) ≤ (fixedField W.toSubgroup).toSubfield := fun x hx ↦ by
  obtain ⟨y, rfl⟩ := (mem_constSubfield_constDeg_iff hK W x).1 hx
  exact y.val.property

theorem constSubfield_le_fixedField_iff (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) {m : ℕ} (hm : m ≠ 0) :
    constSubfield Fq K m ≤ (fixedField W.toSubgroup).toSubfield ↔ m ∣ constDeg hK W := by
  constructor
  · intro hle
    have hsub : constSubfield Fq K m ≤ constSubfield Fq K (constDeg hK W) := by
      intro x hx
      refine (mem_constSubfield_constDeg_iff hK W x).2 ?_
      have hxF : x ∈ fixedField W.toSubgroup := hle hx
      have halg : IsAlgebraic Fq (⟨x, hxF⟩ : fixedField W.toSubgroup) := by
        have hlt : 1 < Nat.card Fq ^ m := Nat.one_lt_pow hm (Finite.one_lt_card (α := Fq))
        refine ⟨Polynomial.X ^ (Nat.card Fq ^ m) - Polynomial.X,
          Polynomial.X_pow_sub_X_ne_zero hlt, Subtype.ext ?_⟩
        simpa [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X] using sub_eq_zero.2 (mem_constSubfield_iff.1 hx)
      exact ⟨⟨⟨x, hxF⟩, mem_algebraicClosure_iff.2 halg⟩, rfl⟩
    let _ : Algebra (constSubfield Fq K m) (constSubfield Fq K (constDeg hK W)) :=
      (Subfield.inclusion hsub).toAlgebra
    have _ : Finite (constSubfield Fq K (constDeg hK W)) :=
      finite_constSubfield (constDeg_ne_zero hK W)
    have hcard := Module.natCard_eq_pow_finrank (K := constSubfield Fq K m)
      (V := constSubfield Fq K (constDeg hK W))
    rw [natCard_constSubfield hm, natCard_constSubfield (constDeg_ne_zero hK W), ← pow_mul] at hcard
    have heq := Nat.pow_right_injective (Finite.one_lt_card (α := Fq)) hcard
    exact ⟨Module.finrank (constSubfield Fq K m) (constSubfield Fq K (constDeg hK W)), heq⟩
  · intro hdvd
    exact (constSubfield_mono_dvd hdvd).trans (constSubfield_constDeg_le_fixedField hK W)

theorem constDeg_dvd_of_le (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W) :
    constDeg hK W ∣ constDeg hK W' := by
  rw [← constSubfield_le_fixedField_iff hK W' (constDeg_ne_zero hK W)]
  exact (constSubfield_constDeg_le_fixedField hK W).trans
    fun _ hx ↦ fixedField_le (OpenSubgroup.toSubgroup_le.2 h) hx

/-- The conjugate open subgroup `g W g⁻¹` as the comap along `x ↦ g⁻¹ x g`. -/
def conjOpenSubgroup (W : OpenSubgroup (AbsoluteGaloisGroup K)) (g : AbsoluteGaloisGroup K) :
    OpenSubgroup (AbsoluteGaloisGroup K) :=
  W.comap ((MulAut.conj g).symm : AbsoluteGaloisGroup K ≃* AbsoluteGaloisGroup K)
    ((continuous_mul_const g).comp (continuous_const_mul g⁻¹))

@[simp]
theorem mem_conjOpenSubgroup {W : OpenSubgroup (AbsoluteGaloisGroup K)}
    {g x : AbsoluteGaloisGroup K} :
    x ∈ conjOpenSubgroup W g ↔ g⁻¹ * x * g ∈ W :=
  Iff.rfl

/-- Conjugation by `g` induces a `K`-isomorphism `fixedField W ≃ₐ[K] fixedField (g W g⁻¹)`. -/
def conjFixedFieldEquiv (W : OpenSubgroup (AbsoluteGaloisGroup K)) (g : AbsoluteGaloisGroup K) :
    fixedField W.toSubgroup ≃ₐ[K] fixedField (conjOpenSubgroup W g).toSubgroup where
  toFun x := ⟨g x.val, fun ⟨u, hu⟩ ↦ by
    have hx : (g⁻¹ * u * g) x.val = x.val := x.property ⟨g⁻¹ * u * g, hu⟩
    change u (g x.val) = g x.val
    rw [show u (g x.val) = g ((g⁻¹ * u * g) x.val) by simp [AlgEquiv.mul_apply], hx]⟩
  invFun y := ⟨g⁻¹ y.val, fun ⟨w, hw⟩ ↦ by
    have hmem : g * w * g⁻¹ ∈ (conjOpenSubgroup W g).toSubgroup := by
      change g⁻¹ * (g * w * g⁻¹) * g ∈ W; simpa [mul_assoc] using hw
    have hy : (g * w * g⁻¹) y.val = y.val := y.property ⟨g * w * g⁻¹, hmem⟩
    change w (g⁻¹ y.val) = g⁻¹ y.val
    rw [show w (g⁻¹ y.val) = g⁻¹ ((g * w * g⁻¹) y.val) by simp [AlgEquiv.mul_apply], hy]⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)
  map_add' _ _ := Subtype.ext (map_add g _ _)
  map_smul' c x := Subtype.ext (map_smul g c x.val)

@[simp]
theorem coe_conjFixedFieldEquiv (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (g : AbsoluteGaloisGroup K) (x : fixedField W.toSubgroup) :
    ((conjFixedFieldEquiv W g x : fixedField (conjOpenSubgroup W g).toSubgroup) :
      SeparableClosure K) = g x.val := by
  unfold conjFixedFieldEquiv; rfl

omit [Finite Fq] in
theorem constDeg_conj (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (g : AbsoluteGaloisGroup K) : constDeg hK (conjOpenSubgroup W g) = constDeg hK W := by
  let e := (conjFixedFieldEquiv W g).restrictScalars Fq
  let eC : algebraicClosure Fq (fixedField W.toSubgroup) ≃ₐ[Fq]
      algebraicClosure Fq (fixedField (conjOpenSubgroup W g).toSubgroup) :=
    { toFun := fun c ↦ ⟨e c.val, mem_algebraicClosure_iff.2
        ((isAlgebraic_algHom_iff e.toAlgHom e.injective).2 (mem_algebraicClosure_iff.1 c.property))⟩
      invFun := fun c ↦ ⟨e.symm c.val, mem_algebraicClosure_iff.2
        ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).2
          (mem_algebraicClosure_iff.1 c.property))⟩
      left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.val)
      right_inv := fun c ↦ Subtype.ext (e.apply_symm_apply c.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e a.val b.val)
      map_add' := fun a b ↦ Subtype.ext (map_add e a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (map_smul e c a.val) }
  exact eC.toLinearEquiv.finrank_eq.symm

/-- The canonical cyclic constant-field extension layer of degree `n` over an open subgroup `W`. -/
@[expose]
def constLayer (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : NormalLayer (AbsoluteGaloisGroup K) where
  ground := W
  top := W ⊓ (constSubgroup Fq K (constDeg hK W * n)
    (mul_ne_zero (constDeg_ne_zero hK W) hn)).toOpenSubgroup
  top_le_ground := inf_le_left
  normal := ⟨fun ⟨u, hu⟩ hmem ⟨w, hw⟩ ↦ Subgroup.mem_subgroupOf.2
    ⟨W.mul_mem (W.mul_mem hw hu) (W.inv_mem hw),
      (constSubgroup Fq K (constDeg hK W * n)
        (mul_ne_zero (constDeg_ne_zero hK W) hn)).isNormal'.conj_mem u
        (Subgroup.mem_subgroupOf.1 hmem).2 w⟩⟩

@[simp]
theorem ground_constLayer (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : (constLayer hK W n hn).ground = W := rfl

@[simp]
theorem top_constLayer (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) :
    (constLayer hK W n hn).top = W ⊓ (constSubgroup Fq K (constDeg hK W * n)
      (mul_ne_zero (constDeg_ne_zero hK W) hn)).toOpenSubgroup := rfl

private theorem fixedField_inf_open (U V : OpenSubgroup (AbsoluteGaloisGroup K)) :
    fixedField (U ⊓ V).toSubgroup = fixedField U.toSubgroup ⊔ fixedField V.toSubgroup := by
  have h1 : (fixedField U.toSubgroup ⊔ fixedField V.toSubgroup).fixingSubgroup =
      (U ⊓ V).toSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup,
      ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := U) rfl,
      ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := V) rfl]; rfl
  rw [← h1]
  have _ : FiniteDimensional K (fixedField U.toSubgroup ⊔ fixedField V.toSubgroup :
      IntermediateField K (SeparableClosure K)) :=
    IntermediateField.finiteDimensional_sup (fixedField U.toSubgroup) (fixedField V.toSubgroup)
  exact InfiniteGalois.fixedField_fixingSubgroup _

/-- The top field of `constLayer hK W n hn` is `fixedField W ⊔ constField Fq K (d(W) * n)`. -/
theorem fixedField_top_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    fixedField (constLayer hK W n hn).top.toSubgroup =
      fixedField W.toSubgroup ⊔ constField Fq K (constDeg hK W * n) := by
  rw [top_constLayer, fixedField_inf_open,
    fixedField_constSubgroup (mul_ne_zero (constDeg_ne_zero hK W) hn)]

private theorem relfinrank_eq_finrank_of_alg {F E : IntermediateField K (SeparableClosure K)}
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)] (hFE : F ≤ E) :
    F.relfinrank E = Module.finrank F E := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le hFE]
  let e : IntermediateField.extendScalars hFE ≃ₗ[F] E :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ Subtype.ext (by
        change (r : SeparableClosure K) * x.val =
            ((r • (⟨x.val, x.property⟩ : E) : E) : SeparableClosure K)
        rw [Algebra.smul_def]
        change (r : SeparableClosure K) * x.val =
          ((algebraMap F E r : E) : SeparableClosure K) * x.val
        congr 1
        simpa using IsScalarTower.algebraMap_apply F E (SeparableClosure K) r) }
  exact e.finrank_eq

omit [Algebra Fq K] [IsScalarTower Fq K (SeparableClosure K)] in
private theorem finrank_constSubfield_mul {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0)
    [Algebra (constSubfield Fq K d) (constSubfield Fq K (d * n))] :
    Module.finrank (constSubfield Fq K d) (constSubfield Fq K (d * n)) = n := by
  have _ := finite_constSubfield (Fq := Fq) (K := K) hd
  have _ := finite_constSubfield (Fq := Fq) (K := K) (mul_ne_zero hd hn)
  have _ : FiniteDimensional (constSubfield Fq K d) (constSubfield Fq K (d * n)) :=
    Module.Finite.of_finite
  have hc := Module.natCard_eq_pow_finrank (K := constSubfield Fq K d)
    (V := constSubfield Fq K (d * n))
  rw [natCard_constSubfield hd, natCard_constSubfield (mul_ne_zero hd hn), ← pow_mul] at hc
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
    (Nat.pow_right_injective (Finite.one_lt_card (α := Fq)) hc).symm

omit [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
private theorem finrank_and_constDeg_of_constantCompositum (hK : IsFunctionField Fq K)
    {kF kE F E : Type} [Field kF] [Field kE] [Field F] [Field E] [Finite kF] [Finite kE]
    [Algebra Fq kE] [Algebra Fq E] [Algebra K E]
    [Algebra kF kE] [Algebra kF F] [Algebra kF E] [Algebra kE E] [Algebra F E]
    [IsScalarTower Fq K E] [IsScalarTower Fq kE E]
    [IsScalarTower kF kE E] [IsScalarTower kF F E] [FiniteDimensional K E] {d n : ℕ} (hd : d ≠ 0)
    (hkcard : Nat.card kF = Nat.card Fq ^ d ∧ Nat.card kE = Nat.card Fq ^ (d * n))
    (hexF : IsIntegrallyClosedIn kF F) (hcomp : constantCompositum F kE E = ⊤) :
    Module.finrank F E = n ∧ Module.finrank Fq (algebraicClosure Fq E) = d * n := by
  have _ : FiniteDimensional kF kE := Module.Finite.of_finite
  have _ : Algebra.IsSeparable kF kE := inferInstance
  have hfr : Module.finrank F E = Module.finrank kF kE :=
    (Module.finrank_eq_card_basis (constantBasis hexF hcomp (Module.finBasis kF kE))).trans
      (Fintype.card_fin _)
  have hkfr : Module.finrank kF kE = n := by
    have hc := Module.natCard_eq_pow_finrank (K := kF) (V := kE)
    rw [hkcard.1, hkcard.2, ← pow_mul] at hc
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
      (Nat.pow_right_injective (Finite.one_lt_card (α := Fq)) hc).symm
  have hexE := IsIntegrallyClosedIn.of_constantCompositum_eq_top hexF hcomp
  have hE_ff := hK.finite_extension (E := E)
  have hEq := hE_ff.algebraicClosure_eq_restrictScalars_bot (k' := kE) (hE_ff.of_isAlgebraic) hexE
  have hcard_alg : Nat.card (algebraicClosure Fq E) = Nat.card Fq ^ (d * n) := by
    have h1 : kE ≃ algebraicClosure Fq E := Equiv.ofBijective
      (fun y ↦ ⟨algebraMap kE E y, by rw [hEq]; exact IntermediateField.mem_bot.2 ⟨y, rfl⟩⟩)
      ⟨fun _ _ hab ↦ (algebraMap kE E).injective (congrArg Subtype.val hab), fun ⟨_, hz⟩ ↦ by
        rw [hEq] at hz; obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hz; exact ⟨y, Subtype.ext hy⟩⟩
    rw [← Nat.card_congr h1, hkcard.2]
  have _ := hE_ff.finiteDimensional_algebraicClosure
  have hc2 := Module.natCard_eq_pow_finrank (K := Fq) (V := algebraicClosure Fq E)
  exact ⟨hfr.trans hkfr, Nat.pow_right_injective (Finite.one_lt_card (α := Fq))
    (hcard_alg ▸ hc2).symm⟩

omit [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
theorem constantCompositum_eq_top_of_sup {F E : IntermediateField K (SeparableClosure K)}
    [Algebra F E] [IsScalarTower K F E] [IsScalarTower F E (SeparableClosure K)]
    {kE : Subfield (SeparableClosure K)} [Algebra kE E]
    (hkE : ∀ x : kE, ((algebraMap kE E x : E) : SeparableClosure K) = x.val)
    {C : IntermediateField K (SeparableClosure K)}
    (hC : C = IntermediateField.adjoin K (kE : Set (SeparableClosure K)))
    (hE_eq : E = F ⊔ C) : constantCompositum F kE E = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ ?_
  let M : IntermediateField K (SeparableClosure K) :=
    ((constantCompositum F kE E).restrictScalars K).map E.val
  have hFM : F ≤ M := fun x hx ↦ ⟨algebraMap F E ⟨x, hx⟩,
    (constantCompositum F kE E).algebraMap_mem ⟨x, hx⟩,
    (IsScalarTower.algebraMap_apply F E (SeparableClosure K) ⟨x, hx⟩).symm⟩
  have hCM : C ≤ M := by
    rw [hC, IntermediateField.adjoin_le_iff]
    exact fun x hx ↦ ⟨algebraMap kE E ⟨x, hx⟩,
      algebraMap_mem_constantCompositum F kE E ⟨x, hx⟩, hkE ⟨x, hx⟩⟩
  obtain ⟨w, hw, hwz⟩ := sup_le hFM hCM (by rw [← hE_eq]; exact z.property)
  exact (Subtype.ext hwz : w = z) ▸ (hw : w ∈ constantCompositum F kE E)

private theorem finrank_and_constDeg_sup_constField (hK : IsFunctionField Fq K)
    (F E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    [Algebra F E] [IsScalarTower K F E] [IsScalarTower F E (SeparableClosure K)]
    (hFE : F ≤ E) {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0)
    (hkFF : constSubfield Fq K d ≤ F.toSubfield)
    (hFalg : ∀ z : F, IsAlgebraic Fq z → (z : SeparableClosure K) ∈ constSubfield Fq K d)
    (hE_eq : E = F ⊔ constField Fq K (d * n)) :
    F.relfinrank E = n ∧ Module.finrank Fq (algebraicClosure Fq E) = d * n := by
  have hdn : d * n ≠ 0 := mul_ne_zero hd hn
  let kF := constSubfield Fq K d; let kE := constSubfield Fq K (d * n)
  have hkFkE : kF ≤ kE := constSubfield_mono_dvd (dvd_mul_right d n)
  have hkFE : kF ≤ E.toSubfield := fun _ hx ↦ hFE (hkFF hx)
  have hkEE : kE ≤ E.toSubfield := fun x hx ↦ (hE_eq ▸ (le_sup_right : constField Fq K (d * n) ≤
    F ⊔ constField Fq K (d * n)) (mem_constField_of_mem_constSubfield hx))
  let _ : Algebra Fq kF := ((algebraMap Fq (SeparableClosure K)).codRestrict kF
    (algebraMap_mem_constSubfield hd)).toAlgebra
  let _ : Algebra Fq kE := ((algebraMap Fq (SeparableClosure K)).codRestrict kE
    (algebraMap_mem_constSubfield hdn)).toAlgebra
  let _ : Algebra kF kE := (Subfield.inclusion hkFkE).toAlgebra
  let _ : Algebra kF F := (Subfield.inclusion hkFF).toAlgebra
  let _ : Algebra kF E := (Subfield.inclusion hkFE).toAlgebra
  let _ : Algebra kE E := (Subfield.inclusion hkEE).toAlgebra
  have _ : Finite kF := finite_constSubfield hd; have _ : Finite kE := finite_constSubfield hdn
  have _ : IsScalarTower Fq kF F := .of_algebraMap_eq fun c ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply Fq F (SeparableClosure K) c).symm
  have _ : IsScalarTower Fq kE E := .of_algebraMap_eq fun c ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply Fq E (SeparableClosure K) c).symm
  have _ : IsScalarTower kF kE E := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower kF F E := .of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply F E (SeparableClosure K) ⟨x.val, hkFF x.property⟩)
  have _ : Algebra.IsIntegral Fq kF := (Algebra.IsAlgebraic.of_finite Fq kF).isIntegral
  have hexF : IsIntegrallyClosedIn kF F := isIntegrallyClosedIn_iff_forall_isAlgebraic.2 fun z hz ↦
    ⟨⟨z.val, hFalg z (isIntegral_trans (R := Fq) z hz.isIntegral).isAlgebraic⟩, Subtype.ext rfl⟩
  have hres := finrank_and_constDeg_of_constantCompositum hK (kF := kF) (kE := kE) (F := F) (E := E)
    hd ⟨natCard_constSubfield hd, natCard_constSubfield hdn⟩ hexF
    (constantCompositum_eq_top_of_sup (fun _ ↦ rfl) rfl hE_eq)
  exact ⟨(relfinrank_eq_finrank_of_alg hFE).trans hres.1, hres.2⟩

private theorem degree_and_constDeg_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constLayer hK W n hn).degree = n ∧
      constDeg hK (constLayer hK W n hn).top = constDeg hK W * n := by
  have htop : (constLayer hK W n hn).top ≤ W :=
    ground_constLayer hK W n hn ▸ (constLayer hK W n hn).top_le_ground
  have hFE : fixedField W.toSubgroup ≤ fixedField (constLayer hK W n hn).top.toSubgroup :=
    fixedField_le (OpenSubgroup.toSubgroup_le.2 htop)
  let _ := ffInclAlg hFE
  have _ : IsScalarTower K (fixedField W.toSubgroup)
      (fixedField (constLayer hK W n hn).top.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ : IsScalarTower (fixedField W.toSubgroup)
      (fixedField (constLayer hK W n hn).top.toSubgroup) (SeparableClosure K) :=
    ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have hmain := finrank_and_constDeg_sup_constField hK (fixedField W.toSubgroup)
    (fixedField (constLayer hK W n hn).top.toSubgroup) hFE
    (constDeg_ne_zero hK W) hn (constSubfield_constDeg_le_fixedField hK W)
    (fun z hz ↦ (mem_constSubfield_constDeg_iff hK W z.val).2 ⟨⟨z, mem_algebraicClosure_iff.2 hz⟩,
      rfl⟩)
    (fixedField_top_constLayer hK W n hn)
  refine ⟨?_, hmain.2⟩
  have hrel := IntermediateField.relfinrank_fixedField_eq_relIndex
    (V := (constLayer hK W n hn).top.toSubgroup) (U := W.toSubgroup)
    (OpenSubgroup.toSubgroup_le.2 htop)
    (toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := (constLayer hK W n hn).top) rfl).symm
  rw [NormalLayer.degree_eq_relIndex, ground_constLayer, ← hrel]; exact hmain.1

theorem degree_constLayer (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : (constLayer hK W n hn).degree = n :=
  (degree_and_constDeg_constLayer hK W n hn).1

theorem constDeg_top_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    constDeg hK (constLayer hK W n hn).top = constDeg hK W * n :=
  (degree_and_constDeg_constLayer hK W n hn).2

theorem constLayer_top_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    (constLayer hK (constLayer hK W n hn).top m hm).top =
      (constLayer hK W (n * m) (mul_ne_zero hn hm)).top := by
  ext g
  set W₁ := (constLayer hK W n hn).top
  have h1 : g ∈ (constSubgroup Fq K (constDeg hK W₁ * m)
      (mul_ne_zero (constDeg_ne_zero hK W₁) hm)).toOpenSubgroup ↔
      g ∈ (constSubgroup Fq K (constDeg hK W * (n * m))
        (mul_ne_zero (constDeg_ne_zero hK W) (mul_ne_zero hn hm))).toOpenSubgroup := by
    change g ∈ constSubgroup Fq K _ _ ↔ g ∈ constSubgroup Fq K _ _
    rw [mem_constSubgroup_iff, mem_constSubgroup_iff, constDeg_top_constLayer, mul_assoc]
  rw [top_constLayer, top_constLayer, OpenSubgroup.mem_inf, OpenSubgroup.mem_inf, h1]
  simp only [W₁, top_constLayer, OpenSubgroup.mem_inf]
  refine ⟨fun ⟨⟨hW, _⟩, hnm⟩ ↦ ⟨hW, hnm⟩, fun ⟨hW, hnm⟩ ↦ ⟨⟨hW, ?_⟩, hnm⟩⟩
  exact (mem_constSubgroup_iff _).2 fun x hx ↦
    (mem_constSubgroup_iff _).1 hnm x (constSubfield_mono_dvd ⟨m, by ring⟩ hx)

theorem constLayer_conjugate (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) (g : AbsoluteGaloisGroup K) :
    (constLayer hK W n hn).conjugate g = constLayer hK (conjOpenSubgroup W g) n hn := by
  ext x
  · exact (constLayer hK W n hn).mem_ground_conjugate g
  · simp only [NormalLayer.mem_top_conjugate, top_constLayer, OpenSubgroup.mem_inf,
      mem_conjOpenSubgroup]
    refine and_congr_right fun _ ↦ ?_
    change g⁻¹ * x * g ∈ constSubgroup Fq K _ _ ↔ x ∈ constSubgroup Fq K _ _
    rw [mem_constSubgroup_iff, mem_constSubgroup_iff, constDeg_conj]
    constructor
    · intro hx z hz
      have h := hx (g⁻¹ z) (apply_mem_constSubfield g⁻¹ hz)
      have h1 : x z = g ((g⁻¹ * x * g) (g⁻¹ z)) := by simp [AlgEquiv.mul_apply]
      rw [h1, h]; exact g.apply_symm_apply z
    · intro hx z hz
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx (g z) (apply_mem_constSubfield g hz)]
      exact g.symm_apply_apply z

/-- Refinement between constant-field layers over the same ground when `n ∣ m`. -/
theorem constLayer_refinement (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdvd : n ∣ m) :
    LayerRefinement (constLayer hK W n hn) (constLayer hK W m hm) where
  same_ground := rfl
  top_le := inf_le_inf_left W (constSubgroup_anti_dvd _ _ (mul_dvd_mul_left _ hdvd))

/-! ### 3. Arithmetic Frobenius generator of `constLayer` -/

/-- Subfield inclusion algebra structure from `𝔽_{q^{d_W}}` to `𝔽_{q^{d_W n}}`. -/
@[instance_reducible]
def constSubfieldAlg (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) : Algebra (constSubfield Fq K (constDeg hK W))
      (constSubfield Fq K (constDeg hK W * n)) :=
  (Subfield.inclusion (constSubfield_mono_dvd (dvd_mul_right _ n))).toAlgebra

private def constAutOfGround (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (u : W) :
    let _ := constSubfieldAlg hK W n
    constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
      constSubfield Fq K (constDeg hK W * n) :=
  let _ := constSubfieldAlg hK W n
  AlgEquiv.ofCommutes
    { toFun := fun x ↦
        ⟨(u : AbsoluteGaloisGroup K) x.val, apply_mem_constSubfield u.val x.property⟩
      invFun := fun x ↦
        ⟨(u⁻¹ : AbsoluteGaloisGroup K) x.val, apply_mem_constSubfield u⁻¹.val x.property⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul (u : AbsoluteGaloisGroup K) _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (u : AbsoluteGaloisGroup K) _ _) }
    fun c ↦ Subtype.ext (constSubfield_constDeg_le_fixedField hK W c.property u)

/-- Isomorphism `(constLayer hK W n hn).Gal ≃* Gal(𝔽_{q^{d n}} / 𝔽_{q^d})`. -/
def constGalEquiv (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) :
    let _ := constSubfieldAlg hK W n
    (constLayer hK W n hn).Gal ≃*
      (constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
        constSubfield Fq K (constDeg hK W * n)) := by
  let _ := constSubfieldAlg hK W n
  let φ : W →* (constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
      constSubfield Fq K (constDeg hK W * n)) :=
    { toFun := constAutOfGround hK W n
      map_one' := AlgEquiv.ext fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ Subtype.ext rfl }
  have hker : (constLayer hK W n hn).relativeTop ≤ φ.ker := fun u hu ↦ by
    have huN : (u : AbsoluteGaloisGroup K) ∈ constSubgroup Fq K (constDeg hK W * n)
        (mul_ne_zero (constDeg_ne_zero hK W) hn) := (Subgroup.mem_subgroupOf.1 hu).2
    exact AlgEquiv.ext fun x ↦ Subtype.ext ((mem_constSubgroup_iff _).1 huN x.val x.property)
  let ψ : (constLayer hK W n hn).Gal →* _ := QuotientGroup.lift _ φ hker
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]; intro γ hγ
    induction γ using QuotientGroup.induction_on with | H u =>
    refine (QuotientGroup.eq_one_iff u).2 (Subgroup.mem_subgroupOf.2 ⟨u.property, ?_⟩)
    exact (mem_constSubgroup_iff _).2 fun x hx ↦
      congrArg Subtype.val (AlgEquiv.congr_fun hγ ⟨x, hx⟩)
  have _ := finite_constSubfield (Fq := Fq) (K := K) (constDeg_ne_zero hK W)
  have _ := finite_constSubfield (Fq := Fq) (K := K) (mul_ne_zero (constDeg_ne_zero hK W) hn)
  have _ : FiniteDimensional (constSubfield Fq K (constDeg hK W))
      (constSubfield Fq K (constDeg hK W * n)) := Module.Finite.of_finite
  have _ : IsGalois (constSubfield Fq K (constDeg hK W))
      (constSubfield Fq K (constDeg hK W * n)) := inferInstance
  let _ : Fintype (constLayer hK W n hn).Gal := Fintype.ofFinite _
  let _ : Fintype (constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
      constSubfield Fq K (constDeg hK W * n)) := Fintype.ofFinite _
  have hcard : Fintype.card (constLayer hK W n hn).Gal =
      Fintype.card (constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
        constSubfield Fq K (constDeg hK W * n)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← NormalLayer.degree_eq_natCard_gal, degree_constLayer, IsGalois.card_aut_eq_finrank]
    exact (finrank_constSubfield_mul (Fq := Fq) (K := K) (constDeg_ne_zero hK W) hn).symm
  exact MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).2 ⟨hinj, hcard⟩)

theorem coe_constGalEquiv_mk (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) (u : W) (x : constSubfield Fq K (constDeg hK W * n)) :
    let _ := constSubfieldAlg hK W n
    ((constGalEquiv hK W n hn (QuotientGroup.mk u) x :
      constSubfield Fq K (constDeg hK W * n)) : SeparableClosure K) =
      (u : AbsoluteGaloisGroup K) x.val := by
  unfold constGalEquiv; rfl

private def constSubfieldFrob (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) :
    let _ := constSubfieldAlg hK W n
    constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
      constSubfield Fq K (constDeg hK W * n) :=
  let _ := constSubfieldAlg hK W n
  have _ := finite_constSubfield (Fq := Fq) (K := K) (constDeg_ne_zero hK W)
  have _ := finite_constSubfield (Fq := Fq) (K := K) (mul_ne_zero (constDeg_ne_zero hK W) hn)
  let _ := Fintype.ofFinite (constSubfield Fq K (constDeg hK W))
  have _ := Algebra.IsAlgebraic.of_finite (constSubfield Fq K (constDeg hK W))
    (constSubfield Fq K (constDeg hK W * n))
  FiniteField.frobeniusAlgEquivOfAlgebraic _ _

private theorem coe_constSubfieldFrob_apply (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (x : constSubfield Fq K (constDeg hK W * n)) :
    let _ := constSubfieldAlg hK W n
    ((constSubfieldFrob hK W n hn x : constSubfield Fq K (constDeg hK W * n)) :
      SeparableClosure K) = x.val ^ (Nat.card Fq ^ constDeg hK W) := by
  let _ := constSubfieldAlg hK W n
  have _ := finite_constSubfield (Fq := Fq) (K := K) (constDeg_ne_zero hK W)
  have _ := finite_constSubfield (Fq := Fq) (K := K) (mul_ne_zero (constDeg_ne_zero hK W) hn)
  let _ := Fintype.ofFinite (constSubfield Fq K (constDeg hK W))
  have _ := Algebra.IsAlgebraic.of_finite (constSubfield Fq K (constDeg hK W))
    (constSubfield Fq K (constDeg hK W * n))
  rw [constSubfieldFrob, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, SubmonoidClass.coe_pow,
    ← Nat.card_eq_fintype_card, natCard_constSubfield (constDeg_ne_zero hK W)]

/-- Canonical arithmetic `q^{d(W)}`-power Frobenius generator of `(constLayer hK W n hn).Gal`. -/
def constFrob (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : (constLayer hK W n hn).Gal :=
  let _ := constSubfieldAlg hK W n; (constGalEquiv hK W n hn).symm (constSubfieldFrob hK W n hn)

/-- On `constSubfield Fq K (constDeg hK W * n)`, `constFrob` acts as `x ↦ x^(q^{d(W)})`. -/
theorem constFrob_apply_constSubfield (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    {u : W} (hu : (QuotientGroup.mk u : (constLayer hK W n hn).Gal) = constFrob hK W n hn)
    {x : SeparableClosure K} (hx : x ∈ constSubfield Fq K (constDeg hK W * n)) :
    (u : AbsoluteGaloisGroup K) x = x ^ (Nat.card Fq ^ constDeg hK W) := by
  let _ := constSubfieldAlg hK W n
  have h1 := congrArg (fun σ ↦ ((constGalEquiv hK W n hn σ ⟨x, hx⟩ :
    constSubfield Fq K (constDeg hK W * n)) : SeparableClosure K)) hu
  rw [coe_constGalEquiv_mk] at h1
  exact h1.trans <| by rw [constFrob, MulEquiv.apply_symm_apply, coe_constSubfieldFrob_apply]

theorem eq_constFrob_of_apply (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    {u : W} (hu : ∀ x ∈ constSubfield Fq K (constDeg hK W * n),
      (u : AbsoluteGaloisGroup K) x = x ^ (Nat.card Fq ^ constDeg hK W)) :
    (QuotientGroup.mk u : (constLayer hK W n hn).Gal) = constFrob hK W n hn := by
  let _ := constSubfieldAlg hK W n
  apply (constGalEquiv hK W n hn).injective; rw [constFrob, MulEquiv.apply_symm_apply]
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  rw [coe_constGalEquiv_mk, coe_constSubfieldFrob_apply]; exact hu x.val x.property

/-- `constFrob hK W n hn` generates `(constLayer hK W n hn).Gal`. -/
theorem mem_zpowers_constFrob (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (γ : (constLayer hK W n hn).Gal) : γ ∈ Subgroup.zpowers (constFrob hK W n hn) := by
  let _ := constSubfieldAlg hK W n
  have _ := finite_constSubfield (Fq := Fq) (K := K) (constDeg_ne_zero hK W)
  have _ := finite_constSubfield (Fq := Fq) (K := K) (mul_ne_zero (constDeg_ne_zero hK W) hn)
  let _ := Fintype.ofFinite (constSubfield Fq K (constDeg hK W))
  let _ := Fintype.ofFinite (constSubfield Fq K (constDeg hK W * n))
  have _ := Algebra.IsAlgebraic.of_finite (constSubfield Fq K (constDeg hK W))
    (constSubfield Fq K (constDeg hK W * n))
  have hgen : constGalEquiv hK W n hn γ ∈ Subgroup.zpowers (constSubfieldFrob hK W n hn) := by
    have hcard : Nat.card (Subgroup.zpowers (constSubfieldFrob hK W n hn)) =
        Nat.card (constSubfield Fq K (constDeg hK W * n) ≃ₐ[constSubfield Fq K (constDeg hK W)]
          constSubfield Fq K (constDeg hK W * n)) := by
      rw [Nat.card_zpowers, IsGalois.card_aut_eq_finrank]
      exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _
    rw [Subgroup.eq_top_of_card_eq _ hcard]; exact Subgroup.mem_top _
  rcases Subgroup.mem_zpowers_iff.1 hgen with ⟨k, hk⟩
  refine Subgroup.mem_zpowers_iff.2 ⟨k, (constGalEquiv hK W n hn).injective ?_⟩
  rw [map_zpow, constFrob, MulEquiv.apply_symm_apply, hk]

instance isCyclic_constLayer_gal (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    IsCyclic (constLayer hK W n hn).Gal :=
  ⟨constFrob hK W n hn, fun γ ↦ Subgroup.mem_zpowers_iff.1 (mem_zpowers_constFrob hK W n hn γ)⟩

/-- Along a refinement `n ∣ m` of constant layers, `galHom` preserves `constFrob`. -/
theorem galHom_constFrob_refinement (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hdvd : n ∣ m) :
    (constLayer_refinement hK W hn hm hdvd).galHom (constFrob hK W m hm) =
      constFrob hK W n hn := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (constFrob hK W m hm)
  rw [← hu, LayerRefinement.galHom_mk]
  exact eq_constFrob_of_apply hK W n hn fun _ hx ↦
    constFrob_apply_constSubfield hK W m hm hu (constSubfield_mono_dvd (mul_dvd_mul_left _ hdvd) hx)

theorem constLayer_ground_le (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W) {n m : ℕ} (hn : n ≠ 0)
    (hm : m ≠ 0) : (constLayer hK W' m hm).ground ≤ (constLayer hK W n hn).ground := by
  rw [ground_constLayer, ground_constLayer]; exact hW

theorem constLayer_top_le_of_le (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W) {n m : ℕ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n) :
    (constLayer hK W' m hm).top ≤ (constLayer hK W n hn).top := fun _ hg ↦
  ⟨hW hg.1, (mem_constSubgroup_iff _).2 fun x hx ↦
    (mem_constSubgroup_iff _).1 hg.2 x (hdeg ▸ hx)⟩

/-- The canonical Galois-group inclusion `Gal(constLayer W' m) →* Gal(constLayer W n)` when
`W' ≤ W` and `d(W') * m = d(W) * n`. -/
def constRestrictGalHom (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n) :
    (constLayer hK W' m hm).Gal →* (constLayer hK W n hn).Gal :=
  @QuotientGroup.quotientMapSubgroupOfOfLe (AbsoluteGaloisGroup K) _
    (constLayer hK W' m hm).top.toSubgroup (constLayer hK W' m hm).ground.toSubgroup
    (constLayer hK W n hn).top.toSubgroup (constLayer hK W n hn).ground.toSubgroup
    (constLayer hK W' m hm).normal (constLayer hK W n hn).normal
    (OpenSubgroup.toSubgroup_le.2 (constLayer_top_le_of_le hK hW hn hm hdeg))
    (OpenSubgroup.toSubgroup_le.2 hW)

@[simp]
theorem constRestrictGalHom_mk (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n)
    (u : (constLayer hK W' m hm).ground) :
    constRestrictGalHom hK hW hn hm hdeg (QuotientGroup.mk u) =
      QuotientGroup.mk
        (⟨u.val, constLayer_ground_le hK hW hn hm u.property⟩ : (constLayer hK W n hn).ground) := by
  unfold constRestrictGalHom; rfl

/-- Under `constRestrictGalHom`, `constFrob W' m` maps to `(constFrob W n) ^ (d(W') / d(W))`. -/
theorem constRestrictGalHom_constFrob (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n) :
    constRestrictGalHom hK hW hn hm hdeg (constFrob hK W' m hm) =
      (constFrob hK W n hn) ^ (constDeg hK W' / constDeg hK W) := by
  let _ := constSubfieldAlg hK W n
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (constFrob hK W' m hm)
  rw [← hu, constRestrictGalHom_mk]
  apply (constGalEquiv hK W n hn).injective
  rw [map_pow, constFrob, MulEquiv.apply_symm_apply]
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  have hlhs : ((constGalEquiv hK W n hn
      (QuotientGroup.mk (⟨u.val, constLayer_ground_le hK hW hn hm u.property⟩ : W)) x :
      constSubfield Fq K (constDeg hK W * n)) : SeparableClosure K) =
      (u : AbsoluteGaloisGroup K) x.val := coe_constGalEquiv_mk hK W n hn _ x
  change ((constGalEquiv hK W n hn
      (QuotientGroup.mk (⟨u.val, constLayer_ground_le hK hW hn hm u.property⟩ : W)) x : _) :
      SeparableClosure K) = _
  rw [hlhs, constFrob_apply_constSubfield hK W' m hm hu (x := x.val) (hdeg.symm ▸ x.property)]
  have hpow_alg (k : ℕ) :
      (((constSubfieldFrob hK W n hn ^ k) x :
        constSubfield Fq K (constDeg hK W * n)) : SeparableClosure K) =
        x.val ^ (Nat.card Fq ^ (constDeg hK W * k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, coe_constSubfieldFrob_apply, ih, ← pow_mul, ← pow_add,
        Nat.mul_succ]
  rw [hpow_alg, Nat.mul_div_cancel' (constDeg_dvd_of_le hK hW)]

/-- Equivariant inclusion of top levels along `constRestrictGalHom`. -/
def constRestrictRepHom (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n) :
    Rep.res (constRestrictGalHom hK hW hn hm hdeg)
        ((constLayer hK W n hn).rep (ffGlobalFormation hK)) ⟶
      (constLayer hK W' m hm).rep (ffGlobalFormation hK) :=
  let hle := (ffGlobalFormation hK).level_antitone (constLayer_top_le_of_le hK hW hn hm hdeg)
  Rep.ofHom
    { toLinearMap := Submodule.inclusion hle
      isIntertwining' := fun γ ↦ by
        induction γ using QuotientGroup.induction_on with | H u =>
        ext x
        change ((Submodule.inclusion hle
            (((constLayer hK W n hn).rep (ffGlobalFormation hK)).ρ
              (constRestrictGalHom hK hW hn hm hdeg (QuotientGroup.mk u)) x) : _) :
              (ffGlobalFormation hK).toRep.V) =
          ((((constLayer hK W' m hm).rep (ffGlobalFormation hK)).ρ (QuotientGroup.mk u)
            (Submodule.inclusion hle x) : _) : (ffGlobalFormation hK).toRep.V)
        rw [constRestrictGalHom_mk, Submodule.coe_inclusion, NormalLayer.rep_ρ_mk_apply_coe,
          NormalLayer.rep_ρ_mk_apply_coe, Submodule.coe_inclusion] }

theorem constRestrictRepHom_apply_coe (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n)
    (x : (ffGlobalFormation hK).level (constLayer hK W n hn).top) :
    ((constRestrictRepHom hK hW hn hm hdeg).hom x : (ffGlobalFormation hK).toRep.V) = x :=
  Submodule.coe_inclusion ((ffGlobalFormation hK).level_antitone
    (constLayer_top_le_of_le hK hW hn hm hdeg)) x

end ConstSubfield

/-! ### 4. Level idele-class degree and the constant-field invariant `constInv` -/

section ConstInv

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

/-- Global idele-class degree on the level `(ffGlobalFormation hK).level W`. -/
def levelIdeleClassDegree (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) : (ffGlobalFormation hK).level W →+ ℤ :=
  (ideleClassDegree (hK.finite_extension (E := fixedField W.toSubgroup))).comp
    (ffIdeleClassLevelEquiv hK (U := W) rfl).symm.toAddMonoidHom

omit [Finite Fq] in
@[simp]
theorem levelIdeleClassDegree_ffIdeleClassLevelEquiv (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := fixedField W.toSubgroup))) :
    levelIdeleClassDegree hK W (ffIdeleClassLevelEquiv hK (U := W) rfl (.ofMul c)) =
      ideleClassDegree (hK.finite_extension (E := fixedField W.toSubgroup)) (.ofMul c) := by
  simp [levelIdeleClassDegree]

omit [Finite Fq] in
theorem constDeg_dvd_levelIdeleClassDegree (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (x : (ffGlobalFormation hK).level W) :
    (constDeg hK W : ℤ) ∣ levelIdeleClassDegree hK W x := by
  obtain ⟨c, rfl⟩ := (ffIdeleClassLevelEquiv hK (U := W) rfl).surjective x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hc : c = .ofMul (a : FunctionFieldIdeleClassGroup
      (hK.finite_extension (E := fixedField W.toSubgroup))) := by rw [← ofMul_toMul c, ← ha]
  rw [hc, levelIdeleClassDegree_ffIdeleClassLevelEquiv, ideleClassDegree_mk]
  exact finrank_algebraicClosure_dvd_ideleDegree a

theorem exists_levelIdeleClassDegree_eq_constDeg (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) :
    ∃ x : (ffGlobalFormation hK).level W, levelIdeleClassDegree hK W x = (constDeg hK W : ℤ) := by
  obtain ⟨a, ha⟩ := exists_ideleDegree_eq_finrank_algebraicClosure
    (hK.finite_extension (E := fixedField W.toSubgroup))
  refine ⟨ffIdeleClassLevelEquiv hK (U := W) rfl (.ofMul (a : FunctionFieldIdeleClassGroup
    (hK.finite_extension (E := fixedField W.toSubgroup)))), ?_⟩
  rw [levelIdeleClassDegree_ffIdeleClassLevelEquiv, ideleClassDegree_mk]
  exact ha

theorem levelIdeleClassDegree_levelNorm (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    (x : (ffGlobalFormation hK).level W') :
    levelIdeleClassDegree hK W ((ffGlobalFormation hK).levelNorm h x) =
      levelIdeleClassDegree hK W' x := by
  have hle := fixedField_le (OpenSubgroup.toSubgroup_le.2 h)
  let _ := ffInclAlg hle
  have _ : IsScalarTower K (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ : IsScalarTower (fixedField W.toSubgroup) (fixedField W'.toSubgroup)
      (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : IsScalarTower Fq (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ := Module.Finite.of_restrictScalars_finite K (fixedField W.toSubgroup)
    (fixedField W'.toSubgroup)
  obtain ⟨c, rfl⟩ := (ffIdeleClassLevelEquiv hK (U := W') rfl).surjective x
  rw [← ofMul_toMul c, levelNorm_ffIdeleClassLevelEquiv hK h rfl rfl,
    levelIdeleClassDegree_ffIdeleClassLevelEquiv, levelIdeleClassDegree_ffIdeleClassLevelEquiv,
    ideleClassDegree_ffIdeleClassNorm]

omit [Finite Fq] in
private theorem levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq (hK : IsFunctionField Fq K)
    {W : OpenSubgroup (AbsoluteGaloisGroup K)} {F : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] (hF : fixedField W.toSubgroup = F)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F))) :
    levelIdeleClassDegree hK W (ffIdeleClassLevelEquiv hK hF (.ofMul c)) =
      ideleClassDegree (hK.finite_extension (E := F)) (.ofMul c) := by
  subst hF; exact levelIdeleClassDegree_ffIdeleClassLevelEquiv hK W c

private theorem levelIdeleClassDegree_inclusion_aux (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    {F E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F] [FiniteDimensional K E]
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
    [IsScalarTower Fq F E] [FiniteDimensional F E]
    (hF : fixedField W.toSubgroup = F) (hE : fixedField W'.toSubgroup = E)
    (x : (ffGlobalFormation hK).level W) :
    levelIdeleClassDegree hK W' (Submodule.inclusion ((ffGlobalFormation hK).level_antitone h) x) =
      (W'.toSubgroup.relIndex W.toSubgroup : ℤ) * levelIdeleClassDegree hK W x := by
  obtain ⟨c, rfl⟩ := (ffIdeleClassLevelEquiv hK hF).surjective x
  have hinc : Submodule.inclusion ((ffGlobalFormation hK).level_antitone h)
      (ffIdeleClassLevelEquiv hK hF (.ofMul c.toMul)) =
      ffIdeleClassLevelEquiv hK hE (.ofMul (ffIdeleClassExtension (L := E)
        (hK.finite_extension (E := F)) c.toMul)) := Subtype.ext (by
    rw [Submodule.coe_inclusion]
    exact (coe_ffIdeleClassLevelEquiv_ffIdeleClassExtension hK hF hE c.toMul).symm)
  rw [← ofMul_toMul c, hinc, levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq hK hF,
    levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq hK hE,
    ideleClassDegree_ffIdeleClassExtension]
  refine congrArg (· * _) (congrArg Nat.cast ?_)
  have hFE : F ≤ E := hF ▸ hE ▸ fixedField_le (OpenSubgroup.toSubgroup_le.2 h)
  rw [← relfinrank_eq_finrank_of_alg hFE, ← hF, ← hE]
  exact IntermediateField.relfinrank_fixedField_eq_relIndex (OpenSubgroup.toSubgroup_le.2 h)
    (toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := W') rfl).symm

theorem levelIdeleClassDegree_inclusion (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    (x : (ffGlobalFormation hK).level W) :
    levelIdeleClassDegree hK W' (Submodule.inclusion ((ffGlobalFormation hK).level_antitone h) x) =
      (W'.toSubgroup.relIndex W.toSubgroup : ℤ) * levelIdeleClassDegree hK W x := by
  let _ := ffInclAlg (fixedField_le (OpenSubgroup.toSubgroup_le.2 h))
  have _ : IsScalarTower K (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ : IsScalarTower (fixedField W.toSubgroup) (fixedField W'.toSubgroup)
      (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : IsScalarTower Fq (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ := Module.Finite.of_restrictScalars_finite K (fixedField W.toSubgroup)
    (fixedField W'.toSubgroup)
  exact levelIdeleClassDegree_inclusion_aux hK h rfl rfl x

omit [Finite Fq] in
private theorem levelIdeleClassDegree_conj_normal (hK : IsFunctionField Fq K)
    (WN : OpenSubgroup (AbsoluteGaloisGroup K))
    {E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K E]
    (hE : fixedField WN.toSubgroup = E) (g : AbsoluteGaloisGroup K)
    (hNconj : ∀ u : AbsoluteGaloisGroup K, g * u * g⁻¹ ∈ WN ↔ u ∈ WN)
    (xN : (ffGlobalFormation hK).level WN) :
    levelIdeleClassDegree hK WN ((ffGlobalFormation hK).levelConjEquiv g hNconj xN) =
      levelIdeleClassDegree hK WN xN := by
  have hmem : ∀ x ∈ E, g x ∈ E := fun x hx ↦ hE ▸ fun u ↦ by
    have hfix : (g⁻¹ * u.val * g) x = x :=
      (hE.symm ▸ hx) ⟨g⁻¹ * u.val * g, (hNconj _).1 (by simp [mul_assoc])⟩
    change u.val (g x) = g x
    simpa [mul_assoc] using (show (g * (g⁻¹ * u.val * g)) x = g x by rw [AlgEquiv.mul_apply, hfix])
  have hmem' : ∀ x ∈ E, g⁻¹ x ∈ E := fun x hx ↦ hE ▸ fun u ↦ by
    have hfix : (g * u.val * g⁻¹) x = x := (hE.symm ▸ hx) ⟨g * u.val * g⁻¹, (hNconj _).2 u.property⟩
    change u.val (g⁻¹ x) = g⁻¹ x
    simpa [mul_assoc] using (show (g⁻¹ * (g * u.val * g⁻¹)) x = g⁻¹ x by
      rw [AlgEquiv.mul_apply, hfix])
  let e : E ≃ₐ[Fq] E := AlgEquiv.ofCommutes
    { toFun := fun x ↦ ⟨g x.val, hmem x.val x.property⟩
      invFun := fun x ↦ ⟨g⁻¹ x.val, hmem' x.val x.property⟩
      left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (g.apply_symm_apply x.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul g x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add g x.val y.val) }
    fun c ↦ Subtype.ext (by
      change g (algebraMap Fq (SeparableClosure K) c) = algebraMap Fq (SeparableClosure K) c
      rw [IsScalarTower.algebraMap_apply Fq K (SeparableClosure K), g.commutes])
  obtain ⟨c, hc⟩ := (ffIdeleClassLevelEquiv hK hE).surjective xN
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hxN : xN = ffIdeleClassLevelEquiv hK hE (.ofMul (a : FunctionFieldIdeleClassGroup
      (hK.finite_extension (E := E)))) := by rw [← hc, ← ofMul_toMul c, ← ha]
  have hact : (ffGlobalFormation hK).levelConjEquiv g hNconj xN =
      ffIdeleClassLevelEquiv hK hE (.ofMul ((ffIdeleEquiv Fq e a :
        FunctionFieldIdeleGroup Fq E) : FunctionFieldIdeleClassGroup
          (hK.finite_extension (E := E)))) := Subtype.ext (by
    rw [Formation.levelConjEquiv_apply_coe, hxN]
    exact (ffIdeleClassLevelEquiv_ffIdeleEquiv hK hE g e (fun _ ↦ rfl) a).symm)
  rw [hact, hxN, levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq hK hE,
    levelIdeleClassDegree_ffIdeleClassLevelEquiv_of_eq hK hE, ideleClassDegree_mk,
    ideleClassDegree_mk, ideleDegree_ffIdeleEquiv]

theorem levelIdeleClassDegree_conj (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (g : AbsoluteGaloisGroup K)
    (h : ∀ x : AbsoluteGaloisGroup K, g * x * g⁻¹ ∈ conjOpenSubgroup W g ↔ x ∈ W)
    (x : (ffGlobalFormation hK).level W) :
    levelIdeleClassDegree hK (conjOpenSubgroup W g) ((ffGlobalFormation hK).levelConjEquiv g h x) =
      levelIdeleClassDegree hK W x := by
  let M : FiniteGaloisIntermediateField K (SeparableClosure K) :=
    FiniteGaloisIntermediateField.normalClosure K (fixedField W.toSubgroup)
  let N := galoisOpenNormalSubgroup K M M.val; let WN := N.toOpenSubgroup
  have hNW : WN ≤ W := fun u hu ↦ by
    have huM : u ∈ M.toIntermediateField.fixingSubgroup := by
      change u ∈ N.toSubgroup at hu
      rwa [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val] at hu
    change u ∈ W.toSubgroup; rw [toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := W) rfl]
    exact IntermediateField.fixingSubgroup_antitone
      (FiniteGaloisIntermediateField.le_normalClosure K (fixedField W.toSubgroup)) huM
  have hNWg : WN ≤ conjOpenSubgroup W g := fun u hu ↦
    hNW (by simpa [mul_assoc] using N.isNormal'.conj_mem u hu g⁻¹)
  have hNconj : ∀ u : AbsoluteGaloisGroup K, g * u * g⁻¹ ∈ WN ↔ u ∈ WN := fun u ↦
    ⟨fun hu ↦ by simpa [mul_assoc] using N.isNormal'.conj_mem _ hu g⁻¹,
      fun hu ↦ N.isNormal'.conj_mem _ hu g⟩
  let xN := Submodule.inclusion ((ffGlobalFormation hK).level_antitone hNW) x
  have hcomm : Submodule.inclusion ((ffGlobalFormation hK).level_antitone hNWg)
      ((ffGlobalFormation hK).levelConjEquiv g h x) = (ffGlobalFormation hK).levelConjEquiv
      g hNconj xN := Subtype.ext (by simp [xN, Formation.levelConjEquiv_apply_coe])
  have h1 := levelIdeleClassDegree_inclusion hK hNWg ((ffGlobalFormation hK).levelConjEquiv g h x)
  have h2 := levelIdeleClassDegree_inclusion hK hNW x
  rw [hcomm, levelIdeleClassDegree_conj_normal hK WN rfl g hNconj xN] at h1
  have hmul : ∀ {U : OpenSubgroup (AbsoluteGaloisGroup K)} (hNU : WN ≤ U),
      Module.finrank K (fixedField U.toSubgroup) * WN.toSubgroup.relIndex U.toSubgroup =
        Module.finrank K (fixedField WN.toSubgroup) := fun {U} hNU ↦ by
    rw [← IntermediateField.relfinrank_fixedField_eq_relIndex (OpenSubgroup.toSubgroup_le.2 hNU)
      (toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := WN) rfl).symm]
    exact IntermediateField.finrank_bot_mul_relfinrank
      (fixedField_le (OpenSubgroup.toSubgroup_le.2 hNU))
  have hind : WN.toSubgroup.relIndex (conjOpenSubgroup W g).toSubgroup =
      WN.toSubgroup.relIndex W.toSubgroup := by
    have hWg := hmul hNWg; rw [(conjFixedFieldEquiv W g).toLinearEquiv.finrank_eq.symm] at hWg
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hWg.trans (hmul hNW).symm)
  have hpos : (WN.toSubgroup.relIndex W.toSubgroup : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hmul hNW ▸ Module.finrank_pos.ne'))
  rw [hind] at h1; exact mul_left_cancel₀ hpos (h1.symm.trans h2)

@[instance_reducible]
private def constLayerCommGroup (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    CommGroup (constLayer hK W n hn).Gal := IsCyclic.commGroup

/-- Level equivalence between `W` and the ground of `constLayer hK W n hn`. -/
@[expose] def constGroundCast (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (ffGlobalFormation hK).level W ≃ₗ[ℤ]
      (ffGlobalFormation hK).level (constLayer hK W n hn).ground :=
  LinearEquiv.ofEq _ _ (congrArg (ffGlobalFormation hK).level (ground_constLayer hK W n hn).symm)

private def constClassKer (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) :
    let _ := constLayerCommGroup hK W n hn
    let A := (constLayer hK W n hn).rep (ffGlobalFormation hK)
    (ffGlobalFormation hK).level W →+
      LinearMap.ker (Rep.applyAsHom A (constFrob hK W n hn) - 𝟙 A).hom.toLinearMap :=
  let _ := constLayerCommGroup hK W n hn
  let A := (constLayer hK W n hn).rep (ffGlobalFormation hK)
  let f : (ffGlobalFormation hK).level W →ₗ[ℤ] A.V :=
    (Submodule.subtype _).comp
      (((constLayer hK W n hn).groundLevelEquiv (ffGlobalFormation hK)).symm.toLinearMap.comp
        (constGroundCast hK W n hn).toLinearMap)
  { toFun := fun x ↦ ⟨f x, by
      rw [LinearMap.mem_ker]
      simp only [Rep.sub_hom, Representation.IntertwiningMap.sub_toLinearMap, LinearMap.sub_apply,
        sub_eq_zero]
      exact (((constLayer hK W n hn).groundLevelEquiv (ffGlobalFormation hK)).symm
        (constGroundCast hK W n hn x)).property (constFrob hK W n hn)⟩
    map_zero' := Subtype.ext (map_zero f)
    map_add' := fun x y ↦ Subtype.ext (map_add f x y) }

/-- The periodicity homomorphism `C_F →+ H²(constLayer hK W n hn, C)` via `constFrob`. -/
def constClass (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) :
    (ffGlobalFormation hK).level W →+ (constLayer hK W n hn).H (ffGlobalFormation hK) 2 :=
  let _ := constLayerCommGroup hK W n hn
  (Rep.FiniteCyclicGroup.groupCohomologyπEven ((constLayer hK W n hn).rep (ffGlobalFormation hK))
    (constFrob hK W n hn) (mem_zpowers_constFrob hK W n hn) 2 even_two).hom.toAddMonoidHom.comp
    (constClassKer hK W n hn)

private theorem normalLayer_artinCharacterCup_eq_groupCohomologyπEven
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (F : Formation G) (L : NormalLayer G) [IsCyclic L.Gal]
    {g : L.Gal} (hg : ∀ γ, γ ∈ Subgroup.zpowers g)
    (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ))
    (hχ : χ (Additive.ofMul (Group.Abelianization.of g)) =
      ((1 / (orderOf g : ℚ) : ℚ) : AddCircle (1 : ℚ))) (a : F.level L.ground) :
    let _ : CommGroup L.Gal := IsCyclic.commGroup
    ∀ (z : LinearMap.ker (Rep.applyAsHom (L.rep F) g - 𝟙 (L.rep F)).hom.toLinearMap),
      z.val = ((L.groundLevelEquiv F).symm a).val →
      L.artinCharacterCup F a χ =
        Rep.FiniteCyclicGroup.groupCohomologyπEven (L.rep F) g hg 2 even_two z := by
  have h1 : L.artinCharacterCup F a χ = ((_root_.TateCohomology.isoGroupCohomology 2).app
      (L.rep F)).hom ((tateCohomologyFunctor 2).map (MonoidalCategory.rightUnitor (L.rep F)).hom
        (TateCohomology.cup (L.rep F) (Rep.trivial ℤ L.Gal ℤ) 0 2 2 (zero_add 2)
          (TateCohomology.H0π (L.rep F) ((L.groundLevelEquiv F).symm a))
          (TauCeti.TateCohomology.characterConnectingClass L.Gal χ))) := by
    have hz0 := L.zeroTateClass_groundLevelEquiv F ((L.groundLevelEquiv F).symm a)
    rw [LinearEquiv.apply_symm_apply] at hz0
    rw [NormalLayer.artinCharacterCup_apply, hz0, NormalLayer.characterConnectingClass_def,
      NormalLayer.tateHIsoH_def]
  intro _ z hz
  exact h1.trans <| (congrArg ((_root_.TateCohomology.isoGroupCohomology 2).app (L.rep F)).hom
    (TauCeti.TateCohomology.cup_characterConnectingClass_eq_groupCohomologyπEven hg χ hχ (L.rep F)
      ((L.groundLevelEquiv F).symm a) z hz)).trans (Iso.inv_hom_id_apply _ _)

/-- The Tate character cup for a character sending `constFrob` to `1 / n` equals `constClass`. -/
theorem constLayer_artinCharacterCup_eq_constClass (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (χ : Additive (Group.Abelianization (constLayer hK W n hn).Gal) →+ AddCircle (1 : ℚ))
    (hχ : χ (Additive.ofMul (Group.Abelianization.of (constFrob hK W n hn))) =
      ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))) (x : (ffGlobalFormation hK).level W) :
    (constLayer hK W n hn).artinCharacterCup (ffGlobalFormation hK)
      (constGroundCast hK W n hn x) χ = constClass hK W n hn x := by
  have hord : orderOf (constFrob hK W n hn) = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (mem_zpowers_constFrob hK W n hn),
      ← NormalLayer.degree_eq_natCard_gal, degree_constLayer]
  exact normalLayer_artinCharacterCup_eq_groupCohomologyπEven (ffGlobalFormation hK)
    (constLayer hK W n hn) (mem_zpowers_constFrob hK W n hn) χ (hord.symm ▸ hχ)
    (constGroundCast hK W n hn x) (constClassKer hK W n hn x) rfl

theorem constClass_surjective (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (constClass hK W n hn) := by
  let _ := constLayerCommGroup hK W n hn; let A := (constLayer hK W n hn).rep (ffGlobalFormation hK)
  intro y; obtain ⟨z, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective A
    (constFrob hK W n hn) (mem_zpowers_constFrob hK W n hn) 2 even_two y
  have hz_inv : z.val ∈ A.ρ.invariants :=
    (Representation.mem_invariants_iff_of_forall_mem_zpowers A.ρ (constFrob hK W n hn)
      (mem_zpowers_constFrob hK W n hn) z.val).2 (Rep.ρ_apply_of_mem_ker A _ z)
  refine ⟨(constGroundCast hK W n hn).symm
    (((constLayer hK W n hn).groundLevelEquiv (ffGlobalFormation hK)) ⟨z.val, hz_inv⟩), ?_⟩
  change Rep.FiniteCyclicGroup.groupCohomologyπEven A _ _ 2 even_two (constClassKer hK W n hn _) = _
  congr 1; refine Subtype.ext ?_
  change (((constLayer hK W n hn).groundLevelEquiv (ffGlobalFormation hK)).symm
    (constGroundCast hK W n hn ((constGroundCast hK W n hn).symm _))).val = z.val
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

theorem constClass_eq_zero_iff (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (x : (ffGlobalFormation hK).level W) :
    constClass hK W n hn x = 0 ↔
      constGroundCast hK W n hn x ∈ (constLayer hK W n hn).normSubgroup (ffGlobalFormation hK) := by
  let _ := constLayerCommGroup hK W n hn; let A := (constLayer hK W n hn).rep (ffGlobalFormation hK)
  change Rep.FiniteCyclicGroup.groupCohomologyπEven A _ _ 2 even_two
    (constClassKer hK W n hn x) = 0 ↔ _
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
  change (((constLayer hK W n hn).groundLevelEquiv (ffGlobalFormation hK)).symm
      (constGroundCast hK W n hn x)).val ∈ LinearMap.range A.ρ.norm ↔ _
  rw [NormalLayer.mem_normSubgroup]
  have hnorm_coe (a : (ffGlobalFormation hK).level (constLayer hK W n hn).top) :
      ((A.ρ.norm a : _) : (ffGlobalFormation hK).toRep.V) =
        ((constLayer hK W n hn).norm (ffGlobalFormation hK) a : _) := by
    rw [NormalLayer.norm_apply_coe, Representation.norm, LinearMap.sum_apply]
    exact map_sum (Submodule.subtype _) _ _
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, Subtype.ext ?_⟩
  · have h1 := congrArg Subtype.val ha
    rwa [hnorm_coe, NormalLayer.groundLevelEquiv_symm_apply_coe] at h1
  · rw [hnorm_coe, NormalLayer.groundLevelEquiv_symm_apply_coe]; exact congrArg Subtype.val ha

private def constLevelInv (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) : (ffGlobalFormation hK).level W →+ AddCircle (1 : ℚ) where
  toFun x := (((levelIdeleClassDegree hK W x : ℚ) / ((constDeg hK W * n : ℕ) : ℚ) : ℚ) :
    AddCircle (1 : ℚ))
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Int.cast_add, add_div, QuotientAddGroup.mk_add]

private theorem constLevelInv_eq_zero_of_constClass_eq_zero (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    {x : (ffGlobalFormation hK).level W} (hx : constClass hK W n hn x = 0) :
    constLevelInv hK W n x = 0 := by
  rw [constClass_eq_zero_iff, NormalLayer.mem_normSubgroup] at hx; obtain ⟨y, hy⟩ := hx
  have htop : (constLayer hK W n hn).top ≤ W := (constLayer hK W n hn).top_le_ground
  have h1 := DFunLike.congr_fun
    ((constLayer hK W n hn).toAddMonoidHom_norm (ffGlobalFormation hK)) y
  have hx_eq : x = (ffGlobalFormation hK).levelNorm htop y :=
    Subtype.ext ((congrArg Subtype.val hy).symm.trans (congrArg Subtype.val h1))
  rw [hx_eq, constLevelInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, levelIdeleClassDegree_levelNorm]
  obtain ⟨k, hk⟩ := constDeg_dvd_levelIdeleClassDegree hK (constLayer hK W n hn).top y
  rw [constDeg_top_constLayer] at hk; rw [hk]
  have hne : ((constDeg hK W : ℚ) * (n : ℚ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (constDeg_ne_zero hK W)) (Nat.cast_ne_zero.2 hn)
  push_cast; rw [mul_div_cancel_left₀ _ hne]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨k, by simp⟩

/-- **The invariant map on a constant-field layer**, `H²(constLayer hK W n hn, C) →+ ℚ/ℤ`. -/
def constInv (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : (constLayer hK W n hn).H (ffGlobalFormation hK) 2 →+ AddCircle (1 : ℚ) :=
  (QuotientAddGroup.lift (constClass hK W n hn).ker (constLevelInv hK W n) fun _ hx ↦
    AddMonoidHom.mem_ker.2 (constLevelInv_eq_zero_of_constClass_eq_zero hK W n hn
      (AddMonoidHom.mem_ker.1 hx))).comp (QuotientAddGroup.quotientKerEquivOfSurjective
        (constClass hK W n hn) (constClass_surjective hK W n hn)).symm.toAddMonoidHom

@[simp]
theorem constInv_constClass (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) (x : (ffGlobalFormation hK).level W) :
    constInv hK W n hn (constClass hK W n hn x) =
      (((levelIdeleClassDegree hK W x : ℚ) / ((constDeg hK W * n : ℕ) : ℚ) : ℚ) :
        AddCircle (1 : ℚ)) := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective (constClass hK W n hn)
      (constClass_surjective hK W n hn)).symm (constClass hK W n hn x) =
      (x : (ffGlobalFormation hK).level W ⧸ (constClass hK W n hn).ker) := by
    rw [AddEquiv.symm_apply_eq, TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk]
  rw [constInv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, h, QuotientAddGroup.lift_mk]
  rfl

/-- The image of `constInv hK W n hn` is the `n`-torsion subgroup of `ℚ/ℤ`. -/
theorem range_constInv (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : Set.range (constInv hK W n hn) =
      (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n : Set (AddCircle (1 : ℚ))) := by
  have hd : ((constDeg hK W : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (constDeg_ne_zero hK W)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext t; simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.torsionBy.nsmul_iff]; constructor
  · rintro ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := constClass_surjective hK W n hn y
    obtain ⟨k, hk⟩ := constDeg_dvd_levelIdeleClassDegree hK W x
    rw [constInv_constClass, hk, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      show (n : ℚ) * (((constDeg hK W : ℤ) * k : ℤ) / ((constDeg hK W * n : ℕ) : ℚ)) = (k : ℚ)
        by push_cast; field_simp]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨k, by simp⟩
  · intro ht; obtain ⟨x₀, hx₀⟩ := exists_levelIdeleClassDegree_eq_constDeg hK W
    have h1 : constInv hK W n hn (constClass hK W n hn x₀) =
        ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
      rw [constInv_constClass, hx₀]; congr 1; push_cast; field_simp
    have hgen : AddSubgroup.zmultiples (((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))) =
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
      AddCircle.eq_torsionBy_of_natCard_eq (1 : ℚ) (Nat.cast_ne_zero.2 hn)
        (by rw [Nat.card_zmultiples, AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hn)])
    obtain ⟨m, rfl⟩ :=
      AddSubgroup.mem_zmultiples_iff.1 (hgen ▸ AddSubgroup.torsionBy.nsmul_iff.2 ht)
    exact ⟨m • constClass hK W n hn x₀, by rw [map_zsmul, h1]⟩

/-- `constInv hK W n hn` is injective. -/
theorem constInv_injective (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : Function.Injective (constInv hK W n hn) := by
  let H2 := (constLayer hK W n hn).H (ffGlobalFormation hK) 2
  let T := AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n
  have hdvd : Nat.card H2 ∣ n :=
    degree_constLayer hK W n hn ▸ natCard_H2_ffGlobalFormation_dvd_degree hK (constLayer hK W n hn)
  have _ : Finite H2 := Nat.finite_of_card_ne_zero fun h ↦ hn (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
  have hcard_t : Nat.card T = n := AddCircle.natCard_torsionBy (p := (1 : ℚ))
  have _ : Finite T := Nat.finite_of_card_ne_zero (hcard_t.symm ▸ hn)
  let _ := Fintype.ofFinite H2; let _ := Fintype.ofFinite T
  let f : H2 → T := fun y ↦ ⟨constInv hK W n hn y, (Set.ext_iff.1 (range_constInv hK W n hn) _).1
    ⟨y, rfl⟩⟩
  have hsurj : Function.Surjective f := fun ⟨t, ht⟩ ↦
    let ⟨y, hy⟩ := (Set.ext_iff.1 (range_constInv hK W n hn) t).2 ht; ⟨y, Subtype.ext hy⟩
  have hle : Fintype.card H2 ≤ Fintype.card T := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_t]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  exact fun _ _ h ↦ ((Fintype.bijective_iff_surjective_and_card f).2
    ⟨hsurj, le_antisymm hle (Fintype.card_le_of_surjective f hsurj)⟩).1 (Subtype.ext h)

private theorem map_constClass (hK : IsFunctionField Fq K)
    {W₁ W₂ : OpenSubgroup (AbsoluteGaloisGroup K)} {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (φ : (constLayer hK W₂ n₂ hn₂).Gal →* (constLayer hK W₁ n₁ hn₁).Gal)
    (ψ : Rep.res φ ((constLayer hK W₁ n₁ hn₁).rep (ffGlobalFormation hK)) ⟶
      (constLayer hK W₂ n₂ hn₂).rep (ffGlobalFormation hK))
    (d m : ℕ) (hφ : φ (constFrob hK W₂ n₂ hn₂) = (constFrob hK W₁ n₁ hn₁) ^ d)
    (hcard : d * n₂ = m * n₁)
    (x : (ffGlobalFormation hK).level W₁) (y : (ffGlobalFormation hK).level W₂)
    (hxy : (y : (ffGlobalFormation hK).toRep.V) =
      ((m • ψ.hom (((constLayer hK W₁ n₁ hn₁).groundLevelEquiv (ffGlobalFormation hK)).symm
          (constGroundCast hK W₁ n₁ hn₁ x)).val :
        (ffGlobalFormation hK).level (constLayer hK W₂ n₂ hn₂).top) :
          (ffGlobalFormation hK).toRep.V)) :
    groupCohomology.map φ ψ 2 (constClass hK W₁ n₁ hn₁ x) = constClass hK W₂ n₂ hn₂ y := by
  let _ := constLayerCommGroup hK W₁ n₁ hn₁; let _ := constLayerCommGroup hK W₂ n₂ hn₂
  exact Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
    (A := (constLayer hK W₂ n₂ hn₂).rep (ffGlobalFormation hK))
    (B := (constLayer hK W₁ n₁ hn₁).rep (ffGlobalFormation hK))
    (constFrob hK W₂ n₂ hn₂) (mem_zpowers_constFrob hK W₂ n₂ hn₂)
    φ (mem_zpowers_constFrob hK W₁ n₁ hn₁) d hφ ψ m
    (by simp only [← NormalLayer.degree_eq_natCard_gal, degree_constLayer]; exact hcard)
    (constClassKer hK W₁ n₁ hn₁ x) (constClassKer hK W₂ n₂ hn₂ y)
    (Subtype.ext (by
      change ((((constLayer hK W₂ n₂ hn₂).groundLevelEquiv (ffGlobalFormation hK)).symm
          (constGroundCast hK W₂ n₂ hn₂ y)).val : (ffGlobalFormation hK).toRep.V) = _
      rw [NormalLayer.groundLevelEquiv_symm_apply_coe]; exact hxy))

/-- Inflation between constant-field layers preserves `constInv`. -/
theorem constInv_infl (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdvd : n ∣ m)
    (y : (constLayer hK W n hn).H (ffGlobalFormation hK) 2) :
    constInv hK W m hm
        ((constLayer_refinement hK W hn hm hdvd).cohomologyInfl (ffGlobalFormation hK) 2 y) =
      constInv hK W n hn y := by
  obtain ⟨x, rfl⟩ := constClass_surjective hK W n hn y
  let T := constLayer_refinement hK W hn hm hdvd
  have hmap : T.cohomologyInfl (ffGlobalFormation hK) 2 (constClass hK W n hn x) =
      constClass hK W m hm ((m / n) • x) := by
    rw [LayerRefinement.cohomologyInfl_def]
    refine map_constClass hK hn hm T.galHom (T.repHom (ffGlobalFormation hK)) 1 (m / n)
      (by rw [pow_one]; exact galHom_constFrob_refinement hK W hn hm hdvd)
      (by rw [one_mul, Nat.div_mul_cancel hdvd]) x ((m / n) • x) ?_
    rw [AddSubgroupClass.coe_nsmul, AddSubgroupClass.coe_nsmul, T.repHom_hom_apply_coe,
      NormalLayer.groundLevelEquiv_symm_apply_coe]; rfl
  rw [hmap, constInv_constClass, constInv_constClass, map_nsmul, nsmul_eq_mul]; congr 1
  have hd : ((constDeg hK W : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (constDeg_ne_zero hK W)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn; have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hdiv : ((m / n : ℕ) : ℚ) * (n : ℚ) = (m : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Nat.cast_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; field_simp; rw [← hdiv]; ring

/-- Base-change between constant-field layers along `W' ≤ W` multiplies `constInv` by `[W : W']`. -/
theorem constInv_restrict (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n)
    (y : (constLayer hK W n hn).H (ffGlobalFormation hK) 2) :
    constInv hK W' m hm (groupCohomology.map (constRestrictGalHom hK hW hn hm hdeg)
        (constRestrictRepHom hK hW hn hm hdeg) 2 y) =
      (W'.toSubgroup.relIndex W.toSubgroup) • constInv hK W n hn y := by
  obtain ⟨x, rfl⟩ := constClass_surjective hK W n hn y
  have hmap : groupCohomology.map (constRestrictGalHom hK hW hn hm hdeg)
      (constRestrictRepHom hK hW hn hm hdeg) 2 (constClass hK W n hn x) =
      constClass hK W' m hm (Submodule.inclusion ((ffGlobalFormation hK).level_antitone hW) x) := by
    refine map_constClass hK hn hm (constRestrictGalHom hK hW hn hm hdeg)
      (constRestrictRepHom hK hW hn hm hdeg) (constDeg hK W' / constDeg hK W) 1
      (constRestrictGalHom_constFrob hK hW hn hm hdeg) ?_ x _ ?_
    · rw [one_mul]; exact Nat.eq_of_mul_eq_mul_left (constDeg_pos hK W)
        (by rw [← mul_assoc, Nat.mul_div_cancel' (constDeg_dvd_of_le hK hW), hdeg])
    · rw [one_smul, constRestrictRepHom_apply_coe,
        NormalLayer.groundLevelEquiv_symm_apply_coe, Submodule.coe_inclusion]; rfl
  rw [hmap, constInv_constClass, constInv_constClass, levelIdeleClassDegree_inclusion hK hW x,
    ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, hdeg]; congr 1; push_cast; ring

private theorem conjugateCohomologyIso_eq_map {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (F : Formation G) (L₁ : NormalLayer G) (g : G) {L' : NormalLayer G} (h : L₁.conjugate g = L')
    (z : L₁.H F 2) :
    ∃ (φ : L'.Gal →* L₁.Gal) (ψ : Rep.res φ (L₁.rep F) ⟶ L'.rep F),
      (h ▸ ((L₁.conjugateCohomologyIso F g 2).hom z)) = groupCohomology.map φ ψ 2 z ∧
      (∀ (u : L'.ground) (v : L₁.ground), (v : G) = g⁻¹ * u * g →
        φ (QuotientGroup.mk u) = QuotientGroup.mk v) ∧
      (∀ (a : F.level L₁.top), ((ψ.hom a : F.level L'.top) : F.toRep.V) = F.toRep.ρ g a) := by
  subst h
  refine ⟨(L₁.conjugateGalEquiv g).symm.toMonoidHom, Rep.ofHom
    { toLinearMap := (L₁.conjugateCoefficientEquiv F g).toLinearMap
      isIntertwining' := fun γ ↦ LinearMap.ext fun a ↦ by
        have hrep := L₁.conjugateCoefficientEquiv_rep_apply F g ((L₁.conjugateGalEquiv g).symm γ) a
        rwa [MulEquiv.apply_symm_apply] at hrep },
    by rw [NormalLayer.conjugateCohomologyIso_def, groupCohomology.mapIso_hom]; rfl,
    fun u v huv ↦ (L₁.conjugateGalEquiv g).injective (by
      rw [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, NormalLayer.conjugateGalEquiv_mk]
      exact congrArg QuotientGroup.mk (Subtype.ext (by
        rw [NormalLayer.conjugateGroundEquiv_apply_coe, huv]; group))),
    fun a ↦ L₁.conjugateCoefficientEquiv_apply_coe F g a⟩

/-- Conjugation by `g` preserves `constInv`. -/
theorem constInv_conj (hK : IsFunctionField Fq K) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) (g : AbsoluteGaloisGroup K)
    (y : (constLayer hK W n hn).H (ffGlobalFormation hK) 2) :
    constInv hK (conjOpenSubgroup W g) n hn
        (constLayer_conjugate hK W n hn g ▸
          (((constLayer hK W n hn).conjugateCohomologyIso (ffGlobalFormation hK) g 2).hom y)) =
      constInv hK W n hn y := by
  obtain ⟨x, rfl⟩ := constClass_surjective hK W n hn y; let L₁ := constLayer hK W n hn
  obtain ⟨φ, ψ, hmap_eq, hφ, hψ⟩ := conjugateCohomologyIso_eq_map (ffGlobalFormation hK) L₁ g
    (constLayer_conjugate hK W n hn g) (constClass hK W n hn x); rw [hmap_eq]
  have hφ_frob : φ (constFrob hK (conjOpenSubgroup W g) n hn) = constFrob hK W n hn := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (constFrob hK (conjOpenSubgroup W g) n hn)
    have hvmem : g⁻¹ * (u : AbsoluteGaloisGroup K) * g ∈ L₁.ground :=
        mem_conjOpenSubgroup.1 u.property
    rw [← hu, hφ u ⟨g⁻¹ * u * g, hvmem⟩ rfl]; refine eq_constFrob_of_apply hK W n hn fun z hz ↦ ?_
    have huact := constFrob_apply_constSubfield hK (conjOpenSubgroup W g) n hn hu
      ((constDeg_conj hK W g).symm ▸ apply_mem_constSubfield g hz)
    rw [constDeg_conj] at huact; change (g⁻¹ * (u : AbsoluteGaloisGroup K) * g) z = _
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, huact, map_pow]
    congr 1; exact g.symm_apply_apply z
  have hh : ∀ a : AbsoluteGaloisGroup K, g * a * g⁻¹ ∈ conjOpenSubgroup W g ↔ a ∈ W := fun a ↦ by
    rw [mem_conjOpenSubgroup]; simp [mul_assoc]
  have heval : groupCohomology.map φ ψ 2 (constClass hK W n hn x) =
      constClass hK (conjOpenSubgroup W g) n hn ((ffGlobalFormation hK).levelConjEquiv g hh x) := by
    refine map_constClass hK hn hn φ ψ 1 1 (by rw [pow_one]; exact hφ_frob) rfl x
      ((ffGlobalFormation hK).levelConjEquiv g hh x) ?_
    rw [one_smul, hψ, NormalLayer.groundLevelEquiv_symm_apply_coe,
      Formation.levelConjEquiv_apply_coe]; rfl
  rw [heval, constInv_constClass, constInv_constClass, constDeg_conj,
    levelIdeleClassDegree_conj hK W g hh x]

end ConstInv

end TauCeti.FunctionField
