/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Data.Nat.Choose.Vandermonde
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Classification
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity

/-!
# Fiberwise Burnside Mass Identity for Elliptic Curves over Finite Fields

This module defines `F`-isomorphism classes `IsoClass F` of elliptic curves over a finite field `F`,
proves that every `j₀ : F` is realized by an elliptic curve over `F`, constructs the Galois
extensions `finiteSubfield F d` with Frobenius generator `frobAut F d`, and proves the
**Fiberwise Burnside Mass Identity**:
- for every `j₀ : F`, `∑_{c : IsoClass F, c.j = j₀} 2 / c.autCard = 2`,
- summing over `j₀ : F`, `∑_{c : IsoClass F} 2 / c.autCard = 2 * |F|`.
-/

open WeierstrassCurve TauCeti Polynomial
open scoped BigOperators Polynomial

namespace TauCeti.BurnsideMass

/-! ### 1. Elliptic Isomorphism Classes and Basic Invariants -/

/-- Elliptic Weierstrass curves over a field `F`. -/
public abbrev EllipticCurveF (F : Type*) [Field F] :=
  {W : WeierstrassCurve F // W.IsElliptic}

/-- Admissible variable-change equivalence on elliptic Weierstrass curves over `F`. -/
@[expose]
public def isoSetoid (F : Type*) [Field F] : Setoid (EllipticCurveF F) where
  r E₁ E₂ := ∃ C : VariableChange F, C • E₁.val = E₂.val
  iseqv :=
    ⟨fun _ ↦ ⟨1, one_smul _ _⟩,
     fun ⟨C, hC⟩ ↦ ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩,
     fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩⟩

/-- `F`-isomorphism classes of elliptic curves over `F`. -/
public abbrev IsoClass (F : Type*) [Field F] := Quotient (isoSetoid F)

/-- Finiteness of `IsoClass F` over any finite field `F`. -/
public theorem finite_isoClass (F : Type*) [Field F] [Finite F] : Finite (IsoClass F) := by
  let e : WeierstrassCurve F ≃ F × F × F × F × F :=
    { toFun := fun W ↦ (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun W ↦ by cases W; rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have : Finite (WeierstrassCurve F) := Finite.of_equiv _ e.symm
  have : Finite (EllipticCurveF F) := Subtype.finite
  exact Quotient.finite (isoSetoid F)

/-- The `j`-invariant of an isomorphism class. -/
public noncomputable def IsoClass.j {F : Type*} [Field F] : IsoClass F → F :=
  Quotient.lift (fun E : EllipticCurveF F ↦ let _ := E.property; E.val.j) fun E₁ E₂ ⟨C, hC⟩ ↦ by
    rcases E₁ with ⟨W₁, h₁⟩; rcases E₂ with ⟨W₂, h₂⟩
    dsimp only at hC ⊢
    subst hC
    exact (variableChange_j W₁ C).symm

@[simp]
public theorem IsoClass.j_mk {F : Type*} [Field F] (E : EllipticCurveF F) :
    let _ := E.property
    IsoClass.j (Quotient.mk (isoSetoid F) E) = E.val.j := by
  simp only [IsoClass.j, Quotient.lift_mk]

/-- The Frobenius trace of an isomorphism class over a finite field. -/
public noncomputable def IsoClass.frobeniusTrace {F : Type*} [Field F] [Finite F] :
    IsoClass F → ℤ :=
  Quotient.lift (fun E : EllipticCurveF F ↦ E.val.frobeniusTrace) fun _ _ ⟨C, hC⟩ ↦ by
    rw [← hC, variableChange_frobeniusTrace]

@[simp]
public theorem IsoClass.frobeniusTrace_mk {F : Type*} [Field F] [Finite F] (E : EllipticCurveF F) :
    IsoClass.frobeniusTrace (Quotient.mk (isoSetoid F) E) = E.val.frobeniusTrace := by
  simp only [IsoClass.frobeniusTrace, Quotient.lift_mk]

/-- The size `|Aut_F(E)|` of the `F`-automorphism group of an isomorphism class. -/
public noncomputable def IsoClass.autCard {F : Type*} [Field F] : IsoClass F → ℕ :=
  Quotient.lift (fun E : EllipticCurveF F ↦ Nat.card E.val.autGroup) fun _ _ ⟨C, hC⟩ ↦ by
    rw [← hC]
    refine Nat.card_congr
      { toFun := fun ⟨A, hA⟩ ↦ ⟨C * A * C⁻¹, by
          rw [MulAction.mem_stabilizer_iff] at hA ⊢
          rw [mul_smul, mul_smul, inv_smul_smul, hA]⟩
        invFun := fun ⟨B, hB⟩ ↦ ⟨C⁻¹ * B * C, by
          rw [MulAction.mem_stabilizer_iff] at hB ⊢
          rw [mul_smul, mul_smul, hB, inv_smul_smul]⟩
        left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (by group)
        right_inv := fun ⟨B, _⟩ ↦ Subtype.ext (by group) }

@[simp]
public theorem IsoClass.autCard_mk {F : Type*} [Field F] (E : EllipticCurveF F) :
    IsoClass.autCard (Quotient.mk (isoSetoid F) E) = Nat.card E.val.autGroup := by
  simp only [IsoClass.autCard, Quotient.lift_mk]

public theorem IsoClass.autCard_pos {F : Type*} [Field F] (c : IsoClass F) : 0 < c.autCard := by
  refine Quotient.inductionOn c fun E ↦ ?_
  have := E.property
  rw [IsoClass.autCard_mk]
  exact Nat.card_pos

/-- Supersingularity at `p` descended to `IsoClass F`. -/
public def IsoClass.IsSupersingular {F : Type*} [Field F] (p : ℕ) : IsoClass F → Prop :=
  Quotient.lift (fun E : EllipticCurveF F ↦ E.val.IsSupersingular p) fun _ _ ⟨C, hC⟩ ↦ by
    exact propext (by rw [← hC, isSupersingular_variableChange_iff])

@[simp]
public theorem IsoClass.isSupersingular_mk {F : Type*} [Field F] (p : ℕ) (E : EllipticCurveF F) :
    IsoClass.IsSupersingular p (Quotient.mk (isoSetoid F) E) ↔ E.val.IsSupersingular p := Iff.rfl

/-- Every element `j₀` of a field `F` is the `j`-invariant of an elliptic curve over `F`. -/
public theorem exists_curve_with_j {F : Type*} [Field F] (j₀ : F) :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.j = j₀ := by
  by_cases hj0 : j₀ = 0
  · subst hj0
    by_cases h2 : (2 : F) = 0
    · let W : WeierstrassCurve F := ⟨0, 0, 1, 0, 0⟩
      have hΔ : W.Δ = 1 := by
        simp only [W, Δ, b₂, b₄, b₆, b₈]
        linear_combination -14 * h2
      have hE : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [hΔ]; exact one_ne_zero)⟩
      refine ⟨W, hE, ?_⟩
      simp [j, c₄, b₂, b₄, W]
    · by_cases h3 : (3 : F) = 0
      · let W : WeierstrassCurve F := ⟨0, 0, 0, -1, 0⟩
        have hΔ : W.Δ = 1 := by
          simp only [W, Δ, b₂, b₄, b₆, b₈]
          linear_combination 21 * h3
        have hE : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [hΔ]; exact one_ne_zero)⟩
        refine ⟨W, hE, ?_⟩
        have hc4 : W.c₄ = 0 := by simp only [W, c₄, b₂, b₄]; linear_combination 16 * h3
        simp [j, hc4]
      · let W : WeierstrassCurve F := ⟨0, 0, 0, 0, 1⟩
        have hΔ : W.Δ = -432 := by simp [W, Δ, b₂, b₄, b₆, b₈]; ring
        have h432 : (-432 : F) ≠ 0 := by
          rw [show (-432 : F) = -(2 ^ 4 * 3 ^ 3) by norm_num]
          exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3))
        have hE : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [hΔ]; exact h432)⟩
        refine ⟨W, hE, ?_⟩
        simp [j, c₄, b₂, b₄, W]
  · by_cases hj1728 : j₀ = 1728
    · subst hj1728
      have h2 : (2 : F) ≠ 0 := fun h2 ↦ hj0 (by linear_combination 864 * h2)
      let W : WeierstrassCurve F := ⟨0, 0, 0, 1, 0⟩
      have hΔ : W.Δ = -64 := by simp [W, Δ, b₂, b₄, b₆, b₈]; ring
      have h64' : (64 : F) ≠ 0 := by
        rw [show (64 : F) = 2 ^ 6 by norm_num]; exact pow_ne_zero 6 h2
      have h64 : (-64 : F) ≠ 0 := neg_ne_zero.mpr h64'
      have hE : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [hΔ]; exact h64)⟩
      refine ⟨W, hE, ?_⟩
      have hc4 : W.c₄ = -48 := by simp [W, c₄, b₂, b₄]; ring
      rw [j, Units.val_inv_eq_inv_val, W.coe_Δ', hc4, hΔ]
      field_simp [h64']; norm_num
    · set u := (j₀ - 1728)⁻¹
      have hu : u ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hj1728)
      have h1728 : 1 + 1728 * u = j₀ * u := by
        simp only [u]; field_simp [sub_ne_zero.mpr hj1728]; ring
      let W : WeierstrassCurve F := ⟨1, 0, 0, -36 * u, -u⟩
      have hc4 : W.c₄ = j₀ * u := by
        have h : W.c₄ = 1 + 1728 * u := by simp [W, c₄, b₂, b₄]; ring
        rw [h, h1728]
      have hΔ : W.Δ = j₀ ^ 2 * u ^ 3 := by
        have h : W.Δ = u * (1 + 1728 * u) ^ 2 := by simp [W, Δ, b₂, b₄, b₆, b₈]; ring
        rw [h, h1728]; ring
      have hΔ0 : W.Δ ≠ 0 := by
        rw [hΔ]; exact mul_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hu)
      have hE : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ0⟩
      refine ⟨W, hE, ?_⟩
      rw [j, Units.val_inv_eq_inv_val, W.coe_Δ', hc4, hΔ]
      field_simp [hj0, hu]

/-! ### 2. Fiberwise Burnside Mass via Finite Galois Cohomology -/

private lemma pow_card_mul_eq_self {F Ω : Type*} [Fintype F] [Field Ω]
    {x : Ω} {d : ℕ} (hx : x ^ (Fintype.card F) ^ d = x) (k : ℕ) :
    x ^ (Fintype.card F) ^ (k * d) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_add, pow_mul, ih, hx]

/-- The finite subfield `{x ∈ Ω | x ^ (q ^ d) = x}` of `Ω = AlgebraicClosure F`. -/
private noncomputable def finiteSubfield (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (_hd : 1 ≤ d) : IntermediateField F (AlgebraicClosure F) := by
  classical
  set q := Fintype.card F
  let p := ringChar F
  have hp : CharP F p := ringChar.charP F
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right fun h0 ↦ by
    rw [h0] at hp
    let _ : CharZero F := CharP.charP_to_charZero F
    let _ : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact _root_.not_finite F
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcardF : ∃ r : ℕ+, q = p ^ (r : ℕ) := by
    obtain ⟨r, -, hr⟩ := FiniteField.card F p; exact ⟨r, hr⟩
  have hcharΩ : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective F (AlgebraicClosure F)) p
  have hqd_pos : 0 < q ^ d := pow_pos Fintype.card_pos d
  have hadd_pow : ∀ a b : AlgebraicClosure F,
      (a + b) ^ (q ^ d) = a ^ (q ^ d) + b ^ (q ^ d) := fun a b ↦ by
    obtain ⟨r, hqr⟩ := hcardF
    have hqd : q ^ d = p ^ ((r : ℕ) * d) := by rw [hqr, ← pow_mul]
    rw [hqd, add_pow_char_pow]
  exact
    { carrier := {x : AlgebraicClosure F | x ^ (q ^ d) = x}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [hadd_pow, ha, hb]
      zero_mem' := by simp [zero_pow hqd_pos.ne']
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [inv_pow, ha]
      algebraMap_mem' := fun a ↦ by
        simp only [Set.mem_ofPred_eq, ← map_pow]
        congr 1
        have ha1 : a ^ q ^ 1 = a := by simpa [q] using FiniteField.pow_card a
        have h := pow_card_mul_eq_self (F := F) (Ω := F) ha1 d
        simpa [mul_one] using h }

private lemma mem_finiteSubfield_iff {F : Type*} [Field F] [Fintype F] {d : ℕ} {hd : 1 ≤ d}
    {x : AlgebraicClosure F} :
    x ∈ finiteSubfield F d hd ↔ x ^ (Fintype.card F) ^ d = x := Iff.rfl

private lemma card_finiteSubfield (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    Nat.card (finiteSubfield F d hd) = (Fintype.card F) ^ d := by
  classical
  set Ω := AlgebraicClosure F
  set q := Fintype.card F
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right fun h0 ↦ by
    subst h0
    let _ : CharZero F := CharP.charP_to_charZero F
    let _ : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact _root_.not_finite F
  obtain ⟨r, -, hqr⟩ := FiniteField.card F p
  have hqr' : q = p ^ (r : ℕ) := hqr
  have hcharΩ : CharP Ω p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective F Ω) p
  set P : Polynomial Ω := X ^ (q ^ d) - X
  have hqd_gt1 : 1 < q ^ d := one_lt_pow₀ (Fintype.one_lt_card (α := F)) (by omega)
  have hdeg : P.natDegree = q ^ d := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqd_gt1
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hderiv : Polynomial.derivative P = -1 := by
    simp only [P, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hqd_cast : ((q ^ d : ℕ) : Ω) = 0 := by
      rw [CharP.cast_eq_zero_iff Ω p, hqr', ← pow_mul]
      exact dvd_pow_self p (mul_ne_zero r.ne_zero (by omega))
    simp [hqd_cast]
  have hsep : P.Separable := by
    rw [Polynomial.Separable, hderiv]
    exact isCoprime_one_right.neg_right
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hroots_card : P.roots.toFinset.card = q ^ d := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm, hdeg]
  let e : finiteSubfield F d hd ≃ P.roots.toFinset :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        exact sub_eq_zero.mpr (mem_finiteSubfield_iff.mp hx)⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def] at hx
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at hx
        exact mem_finiteSubfield_iff.mpr (sub_eq_zero.mp hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hroots_card]

private lemma isGalois_finiteSubfield (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    IsGalois F (finiteSubfield F d hd) := by
  classical
  set L := finiteSubfield F d hd
  set q := Fintype.card F
  have hcard : Nat.card L = q ^ d := card_finiteSubfield F d hd
  have hfin : Finite L := Nat.finite_of_card_ne_zero
    (by rw [hcard]; exact (pow_pos Fintype.card_pos d).ne')
  let _ : Fintype L := Fintype.ofFinite L
  have hfd : FiniteDimensional F L := Module.Finite.of_finite
  have hsep : Algebra.IsSeparable F L := inferInstance
  have hqd_gt1 : 1 < q ^ d := one_lt_pow₀ (Fintype.one_lt_card (α := F)) (by omega)
  have hF0 : (X ^ (q ^ d) - X : F[X]) ≠ 0 := by
    intro h
    have hdeg : (X ^ (q ^ d) - X : F[X]).natDegree = q ^ d := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqd_gt1
    rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hsplit : Polynomial.IsSplittingField F L (X ^ (q ^ d) - X : F[X]) := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.splits_iff_card_roots]
      set Q : L[X] := Polynomial.map (algebraMap F L) (X ^ (q ^ d) - X)
      have hQ : Q = X ^ (q ^ d) - X := by simp [Q]
      have hdeg : Q.natDegree = q ^ d := by
        rw [hQ, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow _
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqd_gt1
      have hQ0 : Q ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
      have hsub : (Finset.univ : Finset L) ⊆ Q.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, hQ]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero]
        exact Subtype.ext (by simpa using mem_finiteSubfield_iff.mp x.property)
      have hle : q ^ d ≤ Q.roots.card := by
        calc q ^ d = Fintype.card L := by rw [← Nat.card_eq_fintype_card, hcard]
          _ = (Finset.univ : Finset L).card := rfl
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      exact le_antisymm (Polynomial.card_roots' Q) (by rw [hdeg]; exact hle)
    · rw [eq_top_iff]
      intro x _
      apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne hF0]
      simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
      exact Subtype.ext (by simpa using mem_finiteSubfield_iff.mp x.property)
  have hnorm : Normal F L := Normal.of_isSplittingField (X ^ (q ^ d) - X : F[X])
  exact { to_isSeparable := hsep, to_normal := hnorm }

/-- The `q`-power Frobenius automorphism on `finiteSubfield F d hd`. -/
private noncomputable def frobAut (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    Gal((finiteSubfield F d hd)/F) := by
  classical
  set L := finiteSubfield F d hd
  set q := Fintype.card F
  let p := ringChar F
  have hp : CharP F p := ringChar.charP F
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right fun h0 ↦ by
    rw [h0] at hp
    let _ : CharZero F := CharP.charP_to_charZero F
    let _ : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact _root_.not_finite F
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcardF : ∃ r : ℕ+, q = p ^ (r : ℕ) := by
    obtain ⟨r, -, hr⟩ := FiniteField.card F p; exact ⟨r, hr⟩
  have hcharL : CharP L p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective F L) p
  have hfin : Finite L := Nat.finite_of_card_ne_zero
    (by rw [card_finiteSubfield]; exact (pow_pos Fintype.card_pos d).ne')
  let f : L →ₐ[F] L :=
    { toFun := fun x ↦ x ^ q
      map_one' := one_pow q
      map_mul' := fun x y ↦ mul_pow x y q
      map_zero' := zero_pow Fintype.card_pos.ne'
      map_add' := fun x y ↦ by
        obtain ⟨r, hqr⟩ := hcardF
        rw [hqr, add_pow_char_pow]
      commutes' := fun a ↦ by
        rw [← map_pow]; congr 1; exact FiniteField.pow_card a }
  exact AlgEquiv.ofBijective f
    ⟨f.toRingHom.injective, Finite.injective_iff_surjective.mp f.toRingHom.injective⟩

private lemma frobAut_apply (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d)
    (x : finiteSubfield F d hd) :
    (frobAut F d hd) x = x ^ (Fintype.card F) := rfl

private lemma frobAut_pow_apply (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d)
    (k : ℕ) (x : finiteSubfield F d hd) :
    ((frobAut F d hd) ^ k) x = x ^ (Fintype.card F) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, frobAut_apply, ← pow_mul, pow_succ]

private lemma orderOf_frobAut (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    orderOf (frobAut F d hd) = d := by
  classical
  set L := finiteSubfield F d hd
  set q := Fintype.card F
  have hpowd : (frobAut F d hd) ^ d = 1 := by
    ext x
    rw [frobAut_pow_apply]
    simpa using mem_finiteSubfield_iff.mp x.property
  refine orderOf_eq_of_pow_and_pow_div_prime hpowd fun l hl hldvd ↦ ?_
  intro h1
  set k := d / l
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hldvd) hl.pos
  have hk_lt : k < d := Nat.div_lt_self (by omega) hl.one_lt
  have hq_gt1 : 1 < q := Fintype.one_lt_card (α := F)
  have hqk_lt : q ^ k < q ^ d := Nat.pow_lt_pow_right hq_gt1 hk_lt
  have hfin : Finite L := Nat.finite_of_card_ne_zero
    (by rw [card_finiteSubfield]; exact (pow_pos Fintype.card_pos d).ne')
  let _ : Fintype L := Fintype.ofFinite L
  set Q : L[X] := X ^ (q ^ k) - X
  have hQ0 : Q ≠ 0 := by
    intro hQ
    have hgt : 1 < q ^ k := one_lt_pow₀ hq_gt1 (by omega)
    have hdeg : Q.natDegree = q ^ k := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt
    rw [hQ, Polynomial.natDegree_zero] at hdeg; omega
  have hsub : (Finset.univ : Finset L) ⊆ Q.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    have hx := congrArg (fun σ : Gal(L/F) ↦ σ x) h1
    rw [frobAut_pow_apply, AlgEquiv.one_apply] at hx
    exact hx
  have hle : q ^ d ≤ q ^ k := by
    calc q ^ d = Fintype.card L := by rw [← Nat.card_eq_fintype_card, card_finiteSubfield]
      _ = (Finset.univ : Finset L).card := rfl
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ q ^ k := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) ?_)
        rw [Polynomial.natDegree_X]; exact Nat.one_le_pow _ _ Fintype.card_pos
  omega

private lemma finrank_finiteSubfield (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    Module.finrank F (finiteSubfield F d hd) = d := by
  classical
  set L := finiteSubfield F d hd
  have hcard : Nat.card L = (Fintype.card F) ^ d := card_finiteSubfield F d hd
  have hfin : Finite L := Nat.finite_of_card_ne_zero
    (by rw [hcard]; exact (pow_pos Fintype.card_pos d).ne')
  let _ : Fintype L := Fintype.ofFinite L
  have hfd : Module.Finite F L := Module.Finite.of_finite
  have h2 := Module.card_eq_pow_finrank (K := F) (V := L)
  rw [← Nat.card_eq_fintype_card (α := L), hcard] at h2
  exact Nat.pow_right_injective (Fintype.one_lt_card (α := F)) h2.symm

private lemma zpowers_frobAut_eq_top (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    Subgroup.zpowers (frobAut F d hd) = ⊤ := by
  classical
  set L := finiteSubfield F d hd
  let _ : IsGalois F L := isGalois_finiteSubfield F d hd
  have hfinL : Finite L := Nat.finite_of_card_ne_zero
    (by rw [card_finiteSubfield]; exact (pow_pos Fintype.card_pos d).ne')
  have hfd : FiniteDimensional F L := Module.Finite.of_finite
  have hcardG : Nat.card Gal(L/F) = d := by
    rw [IsGalois.card_aut_eq_finrank, finrank_finiteSubfield]
  have hfinG : Finite Gal(L/F) := Nat.finite_of_card_ne_zero (by rw [hcardG]; omega)
  have hcardZ : Nat.card (Subgroup.zpowers (frobAut F d hd)) = d := by
    rw [Nat.card_zpowers, orderOf_frobAut]
  exact Subgroup.eq_top_of_card_eq _ (by rw [hcardZ, hcardG])

private lemma exists_unique_pow_frobAut (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d)
    (σ : Gal((finiteSubfield F d hd)/F)) :
    ∃! k : ℕ, k < d ∧ (frobAut F d hd) ^ k = σ := by
  have hmem : σ ∈ Subgroup.zpowers (frobAut F d hd) := by
    rw [zpowers_frobAut_eq_top]; trivial
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨z, rfl⟩ := hmem
  have hord := orderOf_frobAut F d hd
  set k := (z % (d : ℤ)).toNat
  have hk_lt : k < d := by
    have h1 := Int.emod_nonneg z (by omega : (d : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < d)
    omega
  have hk_eq : (frobAut F d hd) ^ k = (frobAut F d hd) ^ z := by
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
    have h1 := Int.emod_nonneg z (by omega : (d : ℤ) ≠ 0)
    have : (k : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg h1
    rw [this]; exact Int.mod_modEq z d
  refine ⟨k, ⟨hk_lt, hk_eq⟩, fun k' ⟨hk'_lt, hk'_eq⟩ ↦ ?_⟩
  have heq : (frobAut F d hd) ^ k' = (frobAut F d hd) ^ k := hk'_eq.trans hk_eq.symm
  have hmod := (pow_eq_pow_iff_modEq (x := frobAut F d hd)).mp heq
  rw [hord, Nat.ModEq, Nat.mod_eq_of_lt hk'_lt, Nat.mod_eq_of_lt hk_lt] at hmod
  exact hmod

/-- Twisted norm product `c_a(k) = a * (φ • a) * ... * (φ^{k-1} • a)` in a `G`-group. -/
private def twistedProd {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]
    (φ : G) (a : A) : ℕ → A
  | 0 => 1
  | k + 1 => twistedProd φ a k * (φ ^ k • a)

private lemma twistedProd_add {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]
    (φ : G) (a : A) (k₁ k₂ : ℕ) :
    twistedProd φ a (k₁ + k₂) =
      twistedProd φ a k₁ * (φ ^ k₁ • twistedProd φ a k₂) := by
  induction k₂ with
  | zero => simp [twistedProd]
  | succ k₂ ih =>
    rw [← Nat.add_assoc, twistedProd, twistedProd, ih, smul_mul', mul_assoc, ← mul_smul,
      ← pow_add]

private lemma twistedProd_mul_of_fixed {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]
    (φ : G) (a : A) {m : ℕ} (hm : ∀ x : A, φ ^ m • x = x) (j : ℕ) :
    twistedProd φ a (j * m) = (twistedProd φ a m) ^ j := by
  induction j with
  | zero => simp [twistedProd]
  | succ j ih =>
    rw [Nat.succ_mul, add_comm, twistedProd_add, hm, ih, pow_succ']

private lemma cocycle_pow_eq_twistedProd {G A : Type*} [Group G] [TopologicalSpace G]
    [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
    (f : NonabelianH1.Cocycle G A) (φ : G) (k : ℕ) :
    f (φ ^ k) = twistedProd φ (f φ) k := by
  induction k with
  | zero => simp [twistedProd]
  | succ k ih =>
    rw [pow_succ, f.apply_mul, ih, twistedProd]

/-- Wrapper type carrying a non-standard `MulAction` without clashing with `Monoid.toMulAction`. -/
private structure TwistedObj (A : Type*) where
  val : A

private lemma card_stabilizer_eq_of_orbitRel {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (h : MulAction.orbitRel G X x y) :
    (Nat.card (MulAction.stabilizer G x) : ℚ) = (Nat.card (MulAction.stabilizer G y) : ℚ) := by
  obtain ⟨g, hg⟩ := h
  rw [← hg]
  congr 1
  refine Nat.card_congr
    { toFun := fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h * g, by
        rw [MulAction.mem_stabilizer_iff] at hh ⊢
        rw [mul_smul, mul_smul, hh, inv_smul_smul]⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨g * h * g⁻¹, by
        rw [MulAction.mem_stabilizer_iff] at hh ⊢
        rw [mul_smul, mul_smul, inv_smul_smul, hh]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group) }

/-- Orbit–stabilizer mass identity for a finite group acting on a finite type of equal size:
`∑_{q ∈ orbits} 1 / |Stab(q)| = 1`. -/
private lemma sum_inv_card_stabilizer_eq_one {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [Fintype (MulAction.orbitRel.Quotient G X)]
    (hcard : Fintype.card X = Fintype.card G) :
    ∑ q : MulAction.orbitRel.Quotient G X,
      (1 : ℚ) / (Quotient.liftOn q (fun x ↦ (Nat.card (MulAction.stabilizer G x) : ℚ))
        fun _ _ h ↦ card_stabilizer_eq_of_orbitRel h) = 1 := by
  classical
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ q : MulAction.orbitRel.Quotient G X,
      (1 : ℚ) / (Quotient.liftOn q (fun x ↦ (Nat.card (MulAction.stabilizer G x) : ℚ))
        fun _ _ h ↦ card_stabilizer_eq_of_orbitRel h) =
      ((Finset.univ.filter (fun x : X ↦ Quotient.mk (MulAction.orbitRel G X) x = q)).card : ℚ) /
        (Fintype.card G : ℚ) := by
    intro q
    refine Quotient.inductionOn q fun x ↦ ?_
    change (1 : ℚ) / (Nat.card (MulAction.stabilizer G x) : ℚ) = _
    have horb : (Finset.univ.filter (fun y : X ↦
        Quotient.mk (MulAction.orbitRel G X) y = Quotient.mk (MulAction.orbitRel G X) x)).card =
        Nat.card (MulAction.orbit G x) := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        MulAction.mem_orbit_iff, Quotient.eq]
      exact Iff.rfl
    rw [horb]
    have hmul : Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
        Fintype.card G := by
      have he := MulAction.orbitEquivQuotientStabilizer G x
      rw [Nat.card_congr he, ← Subgroup.card_eq_card_quotient_mul_card_subgroup
        (MulAction.stabilizer G x), Nat.card_eq_fintype_card]
    have hstab_pos : (0 : ℚ) < (Nat.card (MulAction.stabilizer G x) : ℚ) :=
      Nat.cast_pos.mpr Nat.card_pos
    rw [div_eq_div_iff hstab_pos.ne' hGpos.ne', one_mul]
    exact_mod_cast hmul.symm
  rw [Finset.sum_congr rfl (fun q _ ↦ hterm q), ← Finset.sum_div, ← Nat.cast_sum]
  have hpart : ∑ q : MulAction.orbitRel.Quotient G X,
      (Finset.univ.filter (fun x : X ↦ Quotient.mk (MulAction.orbitRel G X) x = q)).card =
      Fintype.card G := by
    rw [← Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    have hun : Finset.univ.biUnion (fun q : MulAction.orbitRel.Quotient G X ↦
        Finset.univ.filter (fun x : X ↦ Quotient.mk (MulAction.orbitRel G X) x = q)) =
        Finset.univ := by
      ext x; simp
    rw [hun, Finset.card_univ, hcard]
  rw [hpart, div_self hGpos.ne']

/-- Twisted-conjugation action `b • ⟨a⟩ = ⟨b * a * (φ • b)⁻¹⟩` on `TwistedObj A`. -/
@[instance_reducible]
private def twistedConjAction {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]
    (φ : G) : MulAction A (TwistedObj A) where
  smul b x := ⟨b * x.val * (φ • b)⁻¹⟩
  one_smul x := by
    cases x
    change TwistedObj.mk (1 * _ * (φ • (1 : A))⁻¹) = _
    simp [smul_one]
  mul_smul b₁ b₂ x := by
    cases x
    change TwistedObj.mk (b₁ * b₂ * _ * (φ • (b₁ * b₂))⁻¹) =
      TwistedObj.mk (b₁ * (b₂ * _ * (φ • b₂)⁻¹) * (φ • b₁)⁻¹)
    rw [smul_mul', mul_inv_rev]; congr 1; group

/-- Conjugating by a trivialization `C' : V_L ≃ W₀_L` identifies `V.autGroup` with the
twisted-conjugation stabilizer of the cocycle value `a = C' * (φ • C')⁻¹`. -/
private lemma card_autGroup_eq_card_twistedStab {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] (W₀ V : WeierstrassCurve F) (φ : Gal(L/F)) (C' : VariableChange L)
    (htriv : C' • V.baseChange L = W₀.baseChange L)
    (hfix_iff : ∀ D : VariableChange L,
      D.map (φ : L →+* L) = D ↔ ∃ B : VariableChange F, B.baseChange L = D) :
    let _ := twistedConjAction (A := W₀.AutCoeff L) φ
    Nat.card V.autGroup =
      Nat.card (MulAction.stabilizer (W₀.AutCoeff L)
        (TwistedObj.mk (VariableChange.twistCocycle C' htriv φ))) := by
  let _ := twistedConjAction (A := W₀.AutCoeff L) φ
  set a := VariableChange.twistCocycle C' htriv φ
  let descendFix (D : VariableChange L) (hD : D.map (φ : L →+* L) = D) : VariableChange F :=
    ((hfix_iff D).mp hD).choose
  have hdescendFix {D : VariableChange L} {hD : D.map (φ : L →+* L) = D} :
      (descendFix D hD).baseChange L = D :=
    ((hfix_iff D).mp hD).choose_spec
  let toStab : V.autGroup → MulAction.stabilizer (W₀.AutCoeff L) (TwistedObj.mk a) :=
    fun ⟨B, hB⟩ ↦
      ⟨W₀.autCoeffEquiv L ⟨C' * B.baseChange L * C'⁻¹, by
          rw [MulAction.mem_stabilizer_iff] at hB ⊢
          rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr htriv.symm,
            baseChange_smul_baseChange, hB, htriv]⟩, by
        rw [MulAction.mem_stabilizer_iff]
        apply congrArg TwistedObj.mk
        apply AutCoeff.ext
        change ((W₀.autCoeffEquiv L).symm
            (W₀.autCoeffEquiv L ⟨C' * B.baseChange L * C'⁻¹, _⟩ * a *
              (φ • W₀.autCoeffEquiv L ⟨C' * B.baseChange L * C'⁻¹, _⟩)⁻¹)).val =
          ((W₀.autCoeffEquiv L).symm a).val
        simp only [_root_.map_mul, _root_.map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
          MulEquiv.symm_apply_apply, autCoeffEquiv_symm_smul,
          VariableChange.autCoeffEquiv_symm_twistCocycle, a, VariableChange.map_mul,
          VariableChange.map_inv]
        have hBfix : (B.baseChange L).map (φ : L →+* L) = B.baseChange L :=
          (hfix_iff _).mpr ⟨B, rfl⟩
        rw [hBfix]; group⟩
  have hfix_of_stab : ∀ (b : W₀.AutCoeff L),
      b ∈ MulAction.stabilizer (W₀.AutCoeff L) (TwistedObj.mk a) →
      (C'⁻¹ * ((W₀.autCoeffEquiv L).symm b).val * C').map (φ : L →+* L) =
        C'⁻¹ * ((W₀.autCoeffEquiv L).symm b).val * C' := by
    intro b hb
    set bV := ((W₀.autCoeffEquiv L).symm b).val
    have hb' : b * a * (φ • b)⁻¹ = a := congrArg TwistedObj.val hb
    have hstab : bV * (C' * (C'.map (φ : L →+* L))⁻¹) * (bV.map (φ : L →+* L))⁻¹ =
        C' * (C'.map (φ : L →+* L))⁻¹ := by
      have h := congrArg (fun u ↦ ((W₀.autCoeffEquiv L).symm u).val) hb'
      simp only [_root_.map_mul, _root_.map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        autCoeffEquiv_symm_smul, VariableChange.autCoeffEquiv_symm_twistCocycle, a] at h
      exact h
    rw [VariableChange.map_mul, VariableChange.map_mul, VariableChange.map_inv]
    have h1 : bV.map (φ : L →+* L) =
        (C'.map (φ : L →+* L)) * C'⁻¹ * bV * C' * (C'.map (φ : L →+* L))⁻¹ := by
      have h2 := congrArg
        (fun z ↦ (C'.map (φ : L →+* L)) * C'⁻¹ * z * bV.map (φ : L →+* L)) hstab
      simpa [mul_assoc] using h2.symm
    rw [h1]; group
  have hdescendFix_map {D : VariableChange L} {hD : D.map (φ : L →+* L) = D} :
      (descendFix D hD).map (algebraMap F L) = D :=
    hdescendFix (hD := hD)
  let fromStab : MulAction.stabilizer (W₀.AutCoeff L) (TwistedObj.mk a) → V.autGroup :=
    fun ⟨b, hb⟩ ↦
      ⟨descendFix (C'⁻¹ * ((W₀.autCoeffEquiv L).symm b).val * C') (hfix_of_stab b hb), by
        rw [MulAction.mem_stabilizer_iff]
        apply WeierstrassCurve.map_injective (FaithfulSMul.algebraMap_injective F L)
        dsimp only
        rw [← WeierstrassCurve.map_variableChange,
          hdescendFix_map (hD := hfix_of_stab b hb), mul_smul, mul_smul]
        have htriv' : C' • V.map (algebraMap F L) = W₀.map (algebraMap F L) := htriv
        have hb2 : ((W₀.autCoeffEquiv L).symm b).val • W₀.map (algebraMap F L) =
            W₀.map (algebraMap F L) := ((W₀.autCoeffEquiv L).symm b).property
        rw [htriv', hb2, inv_smul_eq_iff.mpr htriv'.symm]⟩
  refine Nat.card_congr
    { toFun := toStab
      invFun := fromStab
      left_inv := fun ⟨B, hB⟩ ↦ Subtype.ext <| by
        apply VariableChange.map_injective (FaithfulSMul.algebraMap_injective F L)
        dsimp only [toStab, fromStab]
        rw [hdescendFix_map (hD := hfix_of_stab _ (toStab ⟨B, hB⟩).property),
          MulEquiv.symm_apply_apply]
        dsimp only [VariableChange.baseChange]
        group
      right_inv := fun ⟨b, hb⟩ ↦ Subtype.ext <| by
        apply (W₀.autCoeffEquiv L).symm.injective
        apply Subtype.ext
        dsimp only [toStab, fromStab]
        rw [MulEquiv.symm_apply_apply]
        dsimp only
        rw [hdescendFix (hD := hfix_of_stab b hb)]
        group }

/-- **Fiberwise Burnside Mass Identity**: over any finite field `F` and for every `j₀ : F`,
the `F`-isomorphism classes of elliptic curves with `j`-invariant `j₀` have total weighted mass
`∑_{c.j = j₀} 2 / |Aut_F(c)| = 2`. -/
public theorem sum_two_div_autCard_j_eq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype (IsoClass F)] (j₀ : F) :
    ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.j = j₀),
      (2 : ℚ) / (c.autCard : ℚ) = 2 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨W₀, hW₀, hjW₀⟩ := exists_curve_with_j j₀
  set Ω := AlgebraicClosure F
  have hW₀Ω : (W₀.baseChange Ω).IsElliptic := inferInstanceAs (W₀.map _).IsElliptic
  have hfinAut : Finite (W₀.baseChange Ω).autGroup := WeierstrassCurve.finite_autGroup _
  -- Collect a finite set `S ⊆ Ω` with all coordinates of trivialisations and automorphisms.
  let fiber : Type _ := {c : IsoClass F // c.j = j₀}
  have hfinFib : Finite fiber := Subtype.finite
  let _ : Fintype fiber := Fintype.ofFinite fiber
  let _ : Fintype (W₀.baseChange Ω).autGroup := Fintype.ofFinite (W₀.baseChange Ω).autGroup
  have hrep : ∀ x : fiber, ∃ E : EllipticCurveF F,
      Quotient.mk (isoSetoid F) E = x.val ∧
      ∃ C : VariableChange Ω, C • E.val.baseChange Ω = W₀.baseChange Ω := by
    intro x
    obtain ⟨E, hE⟩ := Quotient.exists_rep x.val
    have hE_ell : E.val.IsElliptic := E.property
    have hEj : E.val.j = W₀.j := by rw [hjW₀, ← x.property, ← hE]; rfl
    have hEΩ : (E.val.baseChange Ω).IsElliptic := inferInstanceAs (E.val.map _).IsElliptic
    have hjΩ : (E.val.baseChange Ω).j = (W₀.baseChange Ω).j := by
      change (E.val.map (algebraMap F Ω)).j = (W₀.map (algebraMap F Ω)).j
      rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, hEj]
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
      (E.val.baseChange Ω) (W₀.baseChange Ω) hjΩ
    exact ⟨E, hE, C, hC⟩
  let repE (x : fiber) : EllipticCurveF F := (hrep x).choose
  let repC (x : fiber) : VariableChange Ω := (hrep x).choose_spec.2.choose
  have hrepE (x : fiber) : Quotient.mk (isoSetoid F) (repE x) = x.val := (hrep x).choose_spec.1
  have hrepC (x : fiber) : repC x • (repE x).val.baseChange Ω = W₀.baseChange Ω :=
    (hrep x).choose_spec.2.choose_spec
  let coords (C : VariableChange Ω) : Finset Ω := {C.u.val, C.u⁻¹.val, C.r, C.s, C.t}
  let S : Finset Ω :=
    (Finset.univ.biUnion fun x : fiber ↦ coords (repC x)) ∪
    (Finset.univ.biUnion fun A : (W₀.baseChange Ω).autGroup ↦ coords A.val)
  have hdeg_ex : ∀ x : Ω, ∃ dx : ℕ, 1 ≤ dx ∧ x ^ (Fintype.card F) ^ dx = x := by
    intro x
    have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    let Kx := IntermediateField.adjoin F ({x} : Set Ω)
    have hfd : FiniteDimensional F Kx := IntermediateField.adjoin.finiteDimensional hint
    have hfinK : Finite Kx := Module.finite_of_finite F
    let _ : Fintype Kx := Fintype.ofFinite Kx
    have hcardK := Module.card_eq_pow_finrank (K := F) (V := Kx)
    set dx := Module.finrank F Kx
    have hdx_pos : 1 ≤ dx := Module.finrank_pos (R := F) (M := Kx)
    refine ⟨dx, hdx_pos, ?_⟩
    have hxmem : x ∈ Kx := IntermediateField.mem_adjoin_simple_self F x
    have hxpow : (⟨x, hxmem⟩ : Kx) ^ Fintype.card Kx = ⟨x, hxmem⟩ := FiniteField.pow_card _
    have hcard_eq : Fintype.card Kx = (Fintype.card F) ^ dx := by
      simpa [Nat.card_eq_fintype_card] using hcardK
    rw [hcard_eq] at hxpow
    exact congrArg Subtype.val hxpow
  let m : ℕ := ∏ x ∈ S, (hdeg_ex x).choose
  have hm_pos : 1 ≤ m := Finset.one_le_prod fun x _ ↦ (hdeg_ex x).choose_spec.1
  have hm_fix : ∀ x ∈ S, x ^ (Fintype.card F) ^ m = x := by
    intro x hx
    have hdvd : (hdeg_ex x).choose ∣ m := Finset.dvd_prod_of_mem _ hx
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, mul_comm]
    exact pow_card_mul_eq_self (hdeg_ex x).choose_spec.2 k
  set n := Nat.card (W₀.baseChange Ω).autGroup
  have hn_pos : 1 ≤ n := Nat.card_pos
  set d := m * n
  have hd_pos : 1 ≤ d := Nat.mul_pos hm_pos hn_pos
  set L := finiteSubfield F d hd_pos
  let _ : IsGalois F L := isGalois_finiteSubfield F d hd_pos
  have hfinL : Finite L := Nat.finite_of_card_ne_zero
    (by rw [card_finiteSubfield]; exact (pow_pos Fintype.card_pos d).ne')
  have hfdL : FiniteDimensional F L := Module.Finite.of_finite
  have hS_sub_L : ∀ x ∈ S, x ∈ L := fun x hx ↦ by
    rw [mem_finiteSubfield_iff, show d = n * m by exact mul_comm m n]
    exact pow_card_mul_eq_self (hm_fix x hx) n
  -- Helper to descend a `VariableChange Ω` with coordinates in `S` to `VariableChange L`.
  have descendVC : ∀ C : VariableChange Ω, coords C ⊆ S →
      ∃ C' : VariableChange L, C'.map L.val.toRingHom = C := fun C hCS ↦ by
    have hu : (C.u : Ω) ∈ L := hS_sub_L _ (hCS (by simp [coords]))
    have huinv : (C.u⁻¹.val : Ω) ∈ L := hS_sub_L _ (hCS (by simp [coords]))
    have hr : C.r ∈ L := hS_sub_L _ (hCS (by simp [coords]))
    have hs : C.s ∈ L := hS_sub_L _ (hCS (by simp [coords]))
    have ht : C.t ∈ L := hS_sub_L _ (hCS (by simp [coords]))
    let uL : Lˣ := ⟨⟨C.u.val, hu⟩, ⟨C.u⁻¹.val, huinv⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
    refine ⟨⟨uL, ⟨C.r, hr⟩, ⟨C.s, hs⟩, ⟨C.t, ht⟩⟩, ?_⟩
    ext <;> rfl
  set A := W₀.AutCoeff L
  -- `A = W₀.AutCoeff L` has the same cardinality `n` as `(W₀.baseChange Ω).autGroup`.
  have hcardA : Nat.card A = n := by
    let ι : L →+* Ω := L.val.toRingHom
    have hι : Function.Injective ι := L.val.injective
    have hmapW : (W₀.baseChange L).map ι = W₀.baseChange Ω := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; rfl
    let toΩ : A → (W₀.baseChange Ω).autGroup := fun a ↦
      ⟨((W₀.autCoeffEquiv L).symm a).val.map ι, by
        rw [MulAction.mem_stabilizer_iff, ← hmapW, WeierstrassCurve.map_variableChange,
          ((W₀.autCoeffEquiv L).symm a).property]⟩
    have hbij : Function.Bijective toΩ := by
      refine ⟨fun a₁ a₂ h ↦ ?_, fun B ↦ ?_⟩
      · apply AutCoeff.ext
        exact VariableChange.map_injective hι (congrArg Subtype.val h)
      · have hBS : coords B.val ⊆ S :=
          (Finset.subset_biUnion_of_mem (fun B : (W₀.baseChange Ω).autGroup ↦ coords B.val)
            (Finset.mem_univ B)).trans Finset.subset_union_right
        obtain ⟨C', hC'⟩ := descendVC B.val hBS
        have hC'mem : C' ∈ (W₀.baseChange L).autGroup := by
          rw [MulAction.mem_stabilizer_iff]
          apply WeierstrassCurve.map_injective hι
          dsimp only
          rw [← WeierstrassCurve.map_variableChange, hC', hmapW]
          exact B.property
        exact ⟨W₀.autCoeffEquiv L ⟨C', hC'mem⟩,
          Subtype.ext (by simp only [toΩ, MulEquiv.symm_apply_apply]; exact hC')⟩
    exact Nat.card_congr (Equiv.ofBijective toΩ hbij)
  have hfinA : Finite A := Nat.finite_of_card_ne_zero (by rw [hcardA]; omega)
  let _ : Fintype A := Fintype.ofFinite A
  set φ := frobAut F d hd_pos
  have hφm_fix : ∀ a : A, φ ^ m • a = a := by
    intro a
    let ι : L →+* Ω := L.val.toRingHom
    have hmapW : (W₀.baseChange L).map ι = W₀.baseChange Ω := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; rfl
    let B : (W₀.baseChange Ω).autGroup :=
      ⟨((W₀.autCoeffEquiv L).symm a).val.map ι, by
        rw [MulAction.mem_stabilizer_iff, ← hmapW, WeierstrassCurve.map_variableChange,
          ((W₀.autCoeffEquiv L).symm a).property]⟩
    have hBS : coords B.val ⊆ S :=
      (Finset.subset_biUnion_of_mem (fun B : (W₀.baseChange Ω).autGroup ↦ coords B.val)
        (Finset.mem_univ B)).trans Finset.subset_union_right
    have hfix_el : ∀ z : L, (z : Ω) ∈ S → (φ ^ m) z = z := fun z hz ↦ by
      rw [frobAut_pow_apply]
      exact Subtype.ext (by simpa using hm_fix z.val hz)
    apply AutCoeff.ext
    rw [autCoeffEquiv_symm_smul]
    set C := ((W₀.autCoeffEquiv L).symm a).val
    have hB_eq : B.val = C.map ι := rfl
    apply VariableChange.ext
    · exact Units.ext (hfix_el C.u.val (hBS (by simp [coords, hB_eq, ι])))
    · exact hfix_el C.r (hBS (by simp [coords, hB_eq, ι]))
    · exact hfix_el C.s (hBS (by simp [coords, hB_eq, ι]))
    · exact hfix_el C.t (hBS (by simp [coords, hB_eq, ι]))
  -- Bijection between `A` and `NonabelianH1.Cocycle Gal(L/F) A`.
  have hnorm_d : ∀ a : A, twistedProd φ a d = 1 := fun a ↦ by
    have h1 : twistedProd φ a d = twistedProd φ a (n * m) := by
      congr 1; exact mul_comm m n
    rw [h1, twistedProd_mul_of_fixed φ a hφm_fix n, ← hcardA,
      Nat.card_eq_fintype_card, pow_card_eq_one]
  let expOf (σ : Gal(L/F)) : ℕ := (exists_unique_pow_frobAut F d hd_pos σ).choose
  have hexpOf_lt (σ : Gal(L/F)) : expOf σ < d :=
    (exists_unique_pow_frobAut F d hd_pos σ).choose_spec.1.1
  have hexpOf_eq (σ : Gal(L/F)) : φ ^ (expOf σ) = σ :=
    (exists_unique_pow_frobAut F d hd_pos σ).choose_spec.1.2
  have htwisted_mod : ∀ (a : A) (k : ℕ), twistedProd φ a (k % d) = twistedProd φ a k := by
    intro a k
    have hdiv : k = k % d + (k / d) * d := by rw [mul_comm]; exact (Nat.mod_add_div k d).symm
    conv_rhs => rw [hdiv, twistedProd_add]
    have hd_fix : ∀ x : A, φ ^ d • x = x := fun x ↦ by
      have hpow : φ ^ d = 1 := by
        have h := pow_orderOf_eq_one φ
        rwa [orderOf_frobAut F d hd_pos] at h
      rw [hpow, one_smul]
    rw [twistedProd_mul_of_fixed φ a hd_fix (k / d), hnorm_d a, one_pow, smul_one, mul_one]
  let cocycleOf (a : A) : NonabelianH1.Cocycle Gal(L/F) A :=
    { toFun := fun σ ↦ twistedProd φ a (expOf σ)
      continuous_toFun := continuous_of_discreteTopology
      map_mul' := fun σ τ ↦ by
        have hmul : φ ^ ((expOf σ + expOf τ) % d) = σ * τ := by
          have hord := orderOf_frobAut F d hd_pos
          conv_rhs => rw [← hexpOf_eq σ, ← hexpOf_eq τ]
          rw [← pow_add, pow_eq_pow_iff_modEq, hord]
          exact Nat.mod_modEq _ _
        have huniq : expOf (σ * τ) = (expOf σ + expOf τ) % d :=
          (exists_unique_pow_frobAut F d hd_pos (σ * τ)).unique
            ⟨hexpOf_lt _, hexpOf_eq _⟩ ⟨Nat.mod_lt _ hd_pos, hmul⟩
        rw [huniq, htwisted_mod, twistedProd_add, hexpOf_eq σ] }
  have hcocycleOf_φ (a : A) : cocycleOf a φ = a := by
    change twistedProd φ a (expOf φ) = a
    by_cases hd1 : d = 1
    · have hn1 : n = 1 := by have : m * n = 1 := hd1; nlinarith
      have hsub : Subsingleton A :=
        (Nat.card_eq_one_iff_unique.mp (by rw [hcardA, hn1])).1
      exact Subsingleton.elim _ _
    · have h1 : expOf φ = 1 :=
        (exists_unique_pow_frobAut F d hd_pos φ).unique
          ⟨hexpOf_lt φ, hexpOf_eq φ⟩ ⟨by omega, pow_one φ⟩
      rw [h1, twistedProd, twistedProd, pow_zero, one_smul, one_mul]
  -- Twisted-conjugation action `b • ⟨a⟩ = ⟨b * a * (φ • b)⁻¹⟩` on `TwistedObj A`.
  let _ : MulAction A (TwistedObj A) := twistedConjAction φ
  let eTw : A ≃ TwistedObj A :=
    { toFun := TwistedObj.mk, invFun := TwistedObj.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let _ : Fintype (TwistedObj A) := Fintype.ofEquiv A eTw
  have hfinOrb : Finite (MulAction.orbitRel.Quotient A (TwistedObj A)) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient A (TwistedObj A)) :=
    Fintype.ofFinite (MulAction.orbitRel.Quotient A (TwistedObj A))
  -- Cohomology classes of `cocycleOf` coincide with `twAct`-orbits.
  have hmk_eq_iff (a₁ a₂ : A) :
      NonabelianH1.mk (cocycleOf a₁) = NonabelianH1.mk (cocycleOf a₂) ↔
      Quotient.mk (MulAction.orbitRel A (TwistedObj A)) ⟨a₁⟩ =
        Quotient.mk (MulAction.orbitRel A (TwistedObj A)) ⟨a₂⟩ := by
    rw [NonabelianH1.mk_eq_mk_iff, Quotient.eq]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      change TwistedObj.mk (b * a₂ * (φ • b)⁻¹) = TwistedObj.mk a₁
      have hφ := hb φ
      rw [hcocycleOf_φ, hcocycleOf_φ] at hφ
      congr 1; rw [hφ]; group
    · rintro ⟨b, hb⟩
      have hb' : b * a₂ * (φ • b)⁻¹ = a₁ := congrArg TwistedObj.val hb
      refine ⟨b, fun σ ↦ ?_⟩
      have hstep : ∀ k : ℕ,
          twistedProd φ a₂ k = b⁻¹ * twistedProd φ a₁ k * (φ ^ k • b) := by
        intro k
        induction k with
        | zero => simp [twistedProd]
        | succ k ih =>
          rw [twistedProd, twistedProd, ih]
          have ha2 : a₂ = b⁻¹ * a₁ * (φ • b) := by rw [← hb']; group
          rw [ha2, smul_mul', smul_mul', smul_inv', ← mul_smul, ← pow_succ]
          group
      simpa only [cocycleOf, NonabelianH1.Cocycle.coe_mk, hexpOf_eq σ] using hstep (expOf σ)
  -- Equivalence `fiber ≃ MulAction.orbitRel.Quotient A (TwistedObj A)`.
  let toPT : fiber → PointedTwist W₀ L := fun x ↦ by
    have hCS : coords (repC x) ⊆ S :=
      (Finset.subset_biUnion_of_mem (fun y : fiber ↦ coords (repC y))
        (Finset.mem_univ x)).trans Finset.subset_union_left
    let C' := (descendVC (repC x) hCS).choose
    have hC' : C'.map L.val.toRingHom = repC x := (descendVC (repC x) hCS).choose_spec
    have htriv : C' • (repE x).val.baseChange L = W₀.baseChange L := by
      apply WeierstrassCurve.map_injective L.val.injective
      dsimp only
      have hcomp : L.val.toRingHom.comp (algebraMap F L) = algebraMap F Ω :=
        RingHom.ext fun a ↦ L.val.commutes a
      rw [← WeierstrassCurve.map_variableChange, hC', WeierstrassCurve.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map, hcomp]
      exact hrepC x
    exact PointedTwist.mk W₀ L (repE x).val C' htriv
  have htoPT_bij : Function.Bijective toPT := by
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext ?_, fun T ↦ ?_⟩
    · dsimp only [toPT] at h
      rw [PointedTwist.mk_eq_mk_iff] at h
      rw [← hrepE x₁, ← hrepE x₂]
      exact Quotient.sound h
    · refine PointedTwist.induction_on T fun V C hC ↦ ?_
      have hV_ell : V.IsElliptic := by
        have hVL : (V.baseChange L).IsElliptic := by
          have hCW : (C • V.baseChange L).IsElliptic :=
            hC.symm ▸ inferInstanceAs (W₀.map _).IsElliptic
          rw [WeierstrassCurve.isElliptic_iff] at hCW ⊢
          rw [WeierstrassCurve.variableChange_Δ] at hCW
          exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hCW
        rw [WeierstrassCurve.isElliptic_iff] at hVL ⊢
        exact isUnit_iff_ne_zero.mpr fun h0 ↦
          hVL.ne_zero (by simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0])
      have hVj : (let _ := hV_ell; V.j) = j₀ := by
        apply FaithfulSMul.algebraMap_injective F L
        have h1 := WeierstrassCurve.map_j V (algebraMap F L)
        have h2 := WeierstrassCurve.map_j W₀ (algebraMap F L)
        rw [← hjW₀, ← h1, ← h2]
        change (V.baseChange L).j = (W₀.baseChange L).j
        have hj_eq : ∀ (W₁ W₂ : WeierstrassCurve L) [W₁.IsElliptic] [W₂.IsElliptic],
            W₁ = W₂ → W₁.j = W₂.j := by
          rintro W _ _ _ rfl; rfl
        exact (WeierstrassCurve.variableChange_j (W := V.baseChange L) C).symm.trans
          (hj_eq _ _ hC)
      let x : fiber := ⟨Quotient.mk (isoSetoid F) ⟨V, hV_ell⟩, hVj⟩
      refine ⟨x, ?_⟩
      have hsame : Quotient.mk (isoSetoid F) (repE x) = Quotient.mk (isoSetoid F) ⟨V, hV_ell⟩ :=
        hrepE x
      dsimp only [toPT]
      exact PointedTwist.mk_eq_mk_iff.mpr (Quotient.exact hsame)
  have hcocycle_recover (f : NonabelianH1.Cocycle Gal(L/F) A) : cocycleOf (f φ) = f := by
    apply NonabelianH1.Cocycle.ext; intro σ
    change twistedProd φ (f φ) (expOf σ) = f σ
    rw [← cocycle_pow_eq_twistedProd, hexpOf_eq]
  let eOrbInv : MulAction.orbitRel.Quotient A (TwistedObj A) ≃ NonabelianH1 Gal(L/F) A :=
    Equiv.ofBijective
      (Quotient.lift (fun x : TwistedObj A ↦ NonabelianH1.mk (cocycleOf x.val))
        fun x₁ x₂ h ↦ (hmk_eq_iff x₁.val x₂.val).mpr (Quotient.sound h))
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun x₁ x₂ h ↦
          (hmk_eq_iff x₁.val x₂.val).mp h) h,
       fun c ↦ NonabelianH1.induction_on c fun f ↦
         ⟨Quotient.mk (MulAction.orbitRel A (TwistedObj A)) ⟨f φ⟩,
           by change NonabelianH1.mk (cocycleOf (f φ)) = NonabelianH1.mk f
              rw [hcocycle_recover]⟩⟩
  let eFib : fiber ≃ MulAction.orbitRel.Quotient A (TwistedObj A) :=
    (Equiv.ofBijective toPT htoPT_bij).trans
      ((WeierstrassCurve.pointedTwistEquivNonabelianH1 W₀ L).trans eOrbInv.symm)
  have hfix_iff : ∀ D : VariableChange L,
      D.map (φ : L →+* L) = D ↔ ∃ B : VariableChange F, B.baseChange L = D := by
    intro D
    have hmem : (∃ B : VariableChange F, B.baseChange L = D) ↔
        ∀ σ : Gal(L/F), D.map (σ : L →+* L) = D :=
      VariableChange.mem_range_baseChange_iff_fixed (K := F) (L := L) D
    rw [hmem]
    constructor
    · intro hφD σ
      rw [← hexpOf_eq σ]
      induction expOf σ with
      | zero => simp [AlgEquiv.aut_one]
      | succ k ih =>
        rw [pow_succ', AlgEquiv.aut_mul, AlgEquiv.toRingHom_trans, ← VariableChange.map_map,
          ih, hφD]
    · intro hall; exact hall φ
  -- For every `x : fiber`, `x.1.autCard` equals the stabilizer cardinality of `eFib x`.
  have hstab_eq : ∀ x : fiber,
      (x.val.autCard : ℚ) =
      Quotient.liftOn (eFib x) (fun y ↦ (Nat.card (MulAction.stabilizer A y) : ℚ))
        (fun _ _ h ↦ card_stabilizer_eq_of_orbitRel h) := by
    intro x
    have hCS : coords (repC x) ⊆ S :=
      (Finset.subset_biUnion_of_mem (fun y : fiber ↦ coords (repC y))
        (Finset.mem_univ x)).trans Finset.subset_union_left
    set C' := (descendVC (repC x) hCS).choose
    have hC' : C'.map L.val.toRingHom = repC x := (descendVC (repC x) hCS).choose_spec
    have htriv : C' • (repE x).val.baseChange L = W₀.baseChange L := by
      apply WeierstrassCurve.map_injective L.val.injective
      dsimp only
      have hcomp : L.val.toRingHom.comp (algebraMap F L) = algebraMap F Ω :=
        RingHom.ext fun a ↦ L.val.commutes a
      rw [← WeierstrassCurve.map_variableChange, hC', WeierstrassCurve.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map, hcomp]
      exact hrepC x
    set a := VariableChange.twistCocycle C' htriv φ
    have heval : eFib x = Quotient.mk (MulAction.orbitRel A (TwistedObj A)) ⟨a⟩ := by
      apply eOrbInv.injective
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.ofBijective_apply, WeierstrassCurve.pointedTwistEquivNonabelianH1_apply]
      change PointedTwist.toCohomologyClass (toPT x) = NonabelianH1.mk (cocycleOf a)
      dsimp only [toPT]
      rw [PointedTwist.toCohomologyClass_mk, VariableChange.twistCohomologyClass_def,
        hcocycle_recover]
    rw [heval, ← hrepE x, IsoClass.autCard_mk]
    exact congrArg (Nat.cast : ℕ → ℚ)
      (card_autGroup_eq_card_twistedStab W₀ (repE x).val φ C' htriv hfix_iff)
  -- Combine with `sum_inv_card_stabilizer_eq_one`.
  have hcardTw : Fintype.card (TwistedObj A) = Fintype.card A := Fintype.card_congr eTw.symm
  have hsum1 := sum_inv_card_stabilizer_eq_one (G := A) (X := TwistedObj A) hcardTw
  have hrewrite :
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.j = j₀),
        (2 : ℚ) / (c.autCard : ℚ) =
      2 * ∑ x : fiber, (1 : ℚ) / (x.val.autCard : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun c hc ↦ (⟨c, (Finset.mem_filter.mp hc).2⟩ : fiber))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ by ring)
  let gOrb : MulAction.orbitRel.Quotient A (TwistedObj A) → ℚ := fun q ↦
    (1 : ℚ) / Quotient.liftOn q (fun y ↦ (Nat.card (MulAction.stabilizer A y) : ℚ))
      (fun _ _ h ↦ card_stabilizer_eq_of_orbitRel h)
  rw [hrewrite, Finset.sum_congr rfl fun x _ ↦ by rw [hstab_eq x],
    Equiv.sum_comp eFib gOrb, hsum1, mul_one]

/-- **Total Burnside Mass Identity**: over any finite field `F`,
`∑_{c : IsoClass F} 2 / |Aut_F(c)| = 2 * |F|`. -/
public theorem sum_two_div_autCard_eq {F : Type*} [Field F] [Fintype F] [Fintype (IsoClass F)] :
    ∑ c : IsoClass F, (2 : ℚ) / (c.autCard : ℚ) = 2 * (Fintype.card F : ℚ) := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (IsoClass F)))
    (t := (Finset.univ : Finset F)) (g := IsoClass.j) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun c ↦ (2 : ℚ) / (c.autCard : ℚ))
  rw [← hfib]
  have hconst : ∑ j₀ : F, ∑ c ∈ Finset.univ.filter (fun c : IsoClass F ↦ c.j = j₀),
      (2 : ℚ) / (c.autCard : ℚ) = ∑ _j₀ : F, (2 : ℚ) :=
    Finset.sum_congr rfl fun j₀ _ ↦ sum_two_div_autCard_j_eq j₀
  rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end TauCeti.BurnsideMass
