/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinSchreierLocal
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.ArtinSchreier
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Displacement
import TauCeti.NumberTheory.LocalField.Herbrand.Basic
import TauCeti.NumberTheory.LocalField.Norm.Surjectivity
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Artin-Schreier Existence Step for Global Function Fields

This module proves the characteristic-`p` prime-index existence step
`exists_artinSchreier_norm_le_avoiding`: given an open subgroup `H ≤ 𝔸_Fˣ` containing `Fˣ`,
`(𝔸_Fˣ)^p`, and the local unit groups at a finite set `T` of places, there exists a finite
abelian Galois extension `M / F` inside `SeparableClosure F`, unramified at every place in `T`,
whose idele-class norm group is contained in `H̄ = H / Fˣ`.

## Structure

1. **Riemann-Roch Artin-Schreier count**: exact cardinality
   `|L(D') / (L(D') ∩ ℘(F))| = p · |Fq|^(∑_{P ∈ S} (r_P - ⌊r_P/p⌋) deg P)`
   and a `ℤ/pℤ`-basis.
2. **Artin-Schreier compositum degree, conductor bound, and index pinch**: the compositum `M` of
   a `ℤ/pℤ`-basis of `L(D') / (L(D') ∩ ℘(F))` has degree `[M : F] = [C_F : Ē_{S,r}]`, is
   unramified outside `S`, and satisfies `Ē_{S,r} ≤ N_{M/F}(C_M)`, forcing
   `N_{M/F}(C_M) = Ē_{S,r} ≤ H̄`.
-/

public section

noncomputable section

open Filter Topology Polynomial TauCeti.AlgebraicGeometry TauCeti.LocalFieldsRamification
open scoped BigOperators IntermediateField ValuativeRel WithZero

namespace TauCeti.FunctionField

open TauCeti.ClassFieldTheory

/-! ### 1. Riemann-Roch Artin-Schreier count -/

/-- The additive Artin-Schreier endomorphism `℘(x) = x ^ p - x` on a characteristic-`p` field. -/
@[expose] def artinSchreierHom (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    F →+ F where
  toFun x := x ^ p - x
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self]
  map_add' x y := by rw [add_pow_char]; ring

@[simp]
theorem artinSchreierHom_apply {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (x : F) :
    artinSchreierHom F p x = x ^ p - x := rfl

section ArtinSchreierRR

variable {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]

omit [Finite Fq] in
private theorem place_ord_eq_valuation_ord' (P : Place Fq F) (x : F) :
    P.ord x = P.valuation.ord x := by
  rw [Place.ord_def, Valuation.ord_def]

omit [Finite Fq] in
private theorem mem_riemannRochSpace_artinSchreier_iff (p : ℕ) [Fact p.Prime] [CharP F p]
    (S : Finset (Place Fq F)) (r : Place Fq F → ℕ) (x : F) :
    artinSchreierHom F p x ∈ riemannRochSpace (rayModulus S r) ↔
      x ∈ riemannRochSpace (rayModulus S (fun P ↦ r P / p)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  have hp0 : 0 < p := hp_prime.pos
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  constructor
  · intro h
    rw [mem_riemannRochSpace_iff_neg_le_ord hx0]
    intro P
    rw [coeff_rayModulus]
    by_cases hneg : P.ord x < 0
    · have hneg' : P.valuation.ord x < 0 := by rwa [← place_ord_eq_valuation_ord']
      have hord_as : P.ord (x ^ p - x) = (p : ℤ) * P.ord x := by
        rw [place_ord_eq_valuation_ord', place_ord_eq_valuation_ord']
        exact P.valuation.ord_pow_sub_self_of_ord_neg hp1 hneg'
      have has0 : x ^ p - x ≠ 0 := fun hz ↦ by
        rw [hz, P.ord_zero] at hord_as
        have : (p : ℤ) * P.ord x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hp0) hneg
        omega
      have hmemP := (mem_riemannRochSpace_iff_neg_le_ord has0).mp h P
      rw [coeff_rayModulus, hord_as] at hmemP
      split_ifs at hmemP ⊢ with hPS
      · have hdiv :
            (p : ℤ) * ((r P / p : ℕ) : ℤ) + ((r P % p : ℕ) : ℤ) = (r P : ℤ) := by
          exact_mod_cast Nat.div_add_mod (r P) p
        have hmod : ((r P % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt (r P) hp0
        have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0
        by_contra hlt
        push Not at hlt
        have hle : P.ord x ≤ -((r P / p : ℕ) : ℤ) - 1 := by omega
        nlinarith
      · have : (p : ℤ) * P.ord x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hp0) hneg
        omega
    · have h0 : (0 : ℤ) ≤ ((r P / p : ℕ) : ℤ) := Nat.cast_nonneg _
      split_ifs <;> omega
  · intro h
    rw [mem_riemannRochSpace_iff, artinSchreierHom_apply]
    intro P
    rcases eq_or_ne (x ^ p - x) 0 with hz | has0
    · simp [hz]
    · rw [P.valuation_eq_exp_neg_ord has0, WithZero.exp_le_exp, coeff_rayModulus]
      have hxP := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp h P
      rw [coeff_rayModulus] at hxP
      by_cases hneg : P.ord x < 0
      · have hneg' : P.valuation.ord x < 0 := by rwa [← place_ord_eq_valuation_ord']
        have hord_as : P.ord (x ^ p - x) = (p : ℤ) * P.ord x := by
          rw [place_ord_eq_valuation_ord', place_ord_eq_valuation_ord']
          exact P.valuation.ord_pow_sub_self_of_ord_neg hp1 hneg'
        rw [hord_as]
        split_ifs at hxP ⊢ with hPS
        · have hdiv :
              (p : ℤ) * ((r P / p : ℕ) : ℤ) + ((r P % p : ℕ) : ℤ) = (r P : ℤ) := by
            exact_mod_cast Nat.div_add_mod (r P) p
          have hmod0 : (0 : ℤ) ≤ ((r P % p : ℕ) : ℤ) := Nat.cast_nonneg _
          have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0
          nlinarith
        · omega
      · have hxint : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
        have hasint : x ^ p - x ∈ P.integers := sub_mem (pow_mem hxint p) hxint
        have hord0 : 0 ≤ P.ord (x ^ p - x) := P.mem_integers_iff_ord_nonneg.mp hasint
        have hr0 : (0 : ℤ) ≤ (r P : ℤ) := Nat.cast_nonneg _
        split_ifs <;> omega

private theorem exists_zmod_basis_of_module (p : ℕ) [Fact p.Prime] (A : Type*)
    [AddCommGroup A] [Module (ZMod p) A] [Finite A] :
    ∃ (n : ℕ) (b : Fin n → A),
      Nat.card A = p ^ n ∧
      ∀ c : Fin n → ZMod p, (∑ i, (c i).val • b i = 0) → c = 0 := by
  have _ : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have _ : Module.Free (ZMod p) A := Module.Free.of_divisionRing (ZMod p) A
  let B := Module.finBasis (ZMod p) A
  refine ⟨Module.finrank (ZMod p) A, fun i ↦ B i, ?_, fun c hc ↦ ?_⟩
  · have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)
    rwa [Nat.card_zmod p] at h
  · have hsmul : ∀ i, c i • B i = (c i).val • B i := fun i ↦ by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    have hc' : ∑ i, c i • B i = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hsmul i]
      exact hc
    exact funext (Fintype.linearIndependent_iff.mp B.linearIndependent c hc')

/-- Existence of a `ℤ/pℤ`-basis of `L(D') / (L(D') ∩ ℘(F))` of exact size
`p ^ n = p · |Fq|^(∑_{P ∈ S} (r_P - ⌊r_P/p⌋) deg P)` once `deg D₀ ≥ d₀`. -/
theorem exists_artinSchreier_basis (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {S : Finset (Place Fq F)} {r : Place Fq F → ℕ}
    {γ₀ d₀ : ℤ} (hRR : ∀ D : Divisor Fq F, d₀ ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D - γ₀)
    (hdeg : d₀ ≤ Divisor.degree (rayModulus S (fun P ↦ r P / p))) :
    ∃ (n : ℕ) (u : Fin n → F),
      p ^ n = p * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) ∧
      (∀ i : Fin n, u i ∈ riemannRochSpace (rayModulus S r)) ∧
      (∀ c : Fin n → ZMod p,
        (∑ i : Fin n, (ZMod.cast (c i) : F) * u i) ∈ (artinSchreierHom F p).range →
          c = 0) := by
  classical
  let D' := rayModulus S r
  let D₀ := rayModulus S (fun P ↦ r P / p)
  have hdeg_le : Divisor.degree D₀ ≤ Divisor.degree D' := by
    rw [degree_rayModulus, degree_rayModulus]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self (r P) p)
      (Nat.cast_nonneg _)
  have hdim₀ : (Divisor.dim D₀ : ℤ) = Divisor.degree D₀ - γ₀ := hRR D₀ hdeg
  have hdim' : (Divisor.dim D' : ℤ) = Divisor.degree D' - γ₀ := hRR D' (hdeg.trans hdeg_le)
  have hdiff_int : (Divisor.dim D' : ℤ) - (Divisor.dim D₀ : ℤ) =
      ∑ P ∈ S, ((r P - r P / p : ℕ) : ℤ) * (P.degree : ℤ) := by
    rw [hdim', hdim₀, sub_sub_sub_cancel_right, degree_rayModulus, degree_rayModulus,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hle : r P / p ≤ r P := Nat.div_le_self (r P) p
    rw [Nat.cast_sub hle, sub_mul]
  have hdiff : Divisor.dim D' - Divisor.dim D₀ = ∑ P ∈ S, (r P - r P / p) * P.degree := by
    have hle_dim : Divisor.dim D₀ ≤ Divisor.dim D' := by omega
    have h1 : ((Divisor.dim D' - Divisor.dim D₀ : ℕ) : ℤ) =
        ((∑ P ∈ S, (r P - r P / p) * P.degree : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle_dim, hdiff_int, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P _ ↦ by push_cast; rfl
    exact Int.ofNat.inj h1
  let ψ : riemannRochSpace D₀ →+ riemannRochSpace D' :=
    { toFun := fun x ↦ ⟨artinSchreierHom F p x.val,
        (mem_riemannRochSpace_artinSchreier_iff p S r x.val).mpr x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.val b.val) }
  have _ : FiniteDimensional Fq (riemannRochSpace D₀) :=
    TauCeti.finiteDimensional_riemannRochSpace hF D₀
  have _ : FiniteDimensional Fq (riemannRochSpace D') :=
    TauCeti.finiteDimensional_riemannRochSpace hF D'
  have _ : Finite (riemannRochSpace D₀) := Module.finite_of_finite Fq
  have _ : Finite (riemannRochSpace D') := Module.finite_of_finite Fq
  have hcard_D₀ : Nat.card (riemannRochSpace D₀) = (Nat.card Fq) ^ Divisor.dim D₀ := by
    rw [Divisor.dim_def]; exact Module.natCard_eq_pow_finrank
  have hcard_D' : Nat.card (riemannRochSpace D') = (Nat.card Fq) ^ Divisor.dim D' := by
    rw [Divisor.dim_def]; exact Module.natCard_eq_pow_finrank
  have hcast_pow (c : ZMod p) : (ZMod.cast c : F) ^ p = (ZMod.cast c : F) := by
    rw [← ZMod.castHom_apply (h := dvd_rfl) (R := F) c, ← map_pow, ZMod.pow_card]
  have hker_card : Nat.card ψ.ker = p := by
    let e : ZMod p ≃ ψ.ker :=
      { toFun := fun c ↦
          ⟨⟨(ZMod.cast c : F), by
            rw [mem_riemannRochSpace_iff]
            intro P
            rcases eq_or_ne (ZMod.cast c : F) 0 with hc0 | hc0
            · simp [hc0]
            · have halg : IsAlgebraic Fq (ZMod.cast c : F) := by
                have hcast_eq : (ZMod.cast c : F) = algebraMap Fq F (c.val : Fq) := by
                  rw [ZMod.cast_eq_val, map_natCast]
                rw [hcast_eq]
                exact isAlgebraic_algebraMap _
              have hval1 : P.valuation (ZMod.cast c : F) = 1 :=
                P.valuation_eq_one_of_isAlgebraic halg hc0
              have h0 : (0 : ℤ) ≤ ((r P / p : ℕ) : ℤ) := Nat.cast_nonneg _
              rw [hval1, ← WithZero.exp_zero, WithZero.exp_le_exp, coeff_rayModulus]
              split_ifs <;> omega⟩,
            by
              rw [AddMonoidHom.mem_ker]
              apply Subtype.ext
              change (ZMod.cast c : F) ^ p - (ZMod.cast c : F) = 0
              rw [hcast_pow c, sub_self]⟩
        invFun := fun x ↦ by
          have hpow : x.val.val ^ p = x.val.val := sub_eq_zero.mp (congrArg Subtype.val x.property)
          rw [← Subfield.mem_bot_iff_pow_eq_self F p,
            ← ZMod.fieldRange_castHom_eq_bot p] at hpow
          exact hpow.choose
        left_inv := fun c ↦ by
          have hpow : (ZMod.cast c : F) ^ p = (ZMod.cast c : F) := hcast_pow c
          rw [← Subfield.mem_bot_iff_pow_eq_self F p,
            ← ZMod.fieldRange_castHom_eq_bot p] at hpow
          exact (ZMod.castHom (m := p) dvd_rfl F).injective hpow.choose_spec
        right_inv := fun x ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hpow : x.val.val ^ p = x.val.val := sub_eq_zero.mp (congrArg Subtype.val x.property)
          rw [← Subfield.mem_bot_iff_pow_eq_self F p,
            ← ZMod.fieldRange_castHom_eq_bot p] at hpow
          exact hpow.choose_spec }
    rw [← Nat.card_congr e, Nat.card_zmod]
  let Q := riemannRochSpace D' ⧸ ψ.range
  have hcard_Q : Nat.card Q = p * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := by
    have h1 : Nat.card ψ.range * Nat.card Q = Nat.card (riemannRochSpace D') := by
      rw [← AddSubgroup.index_eq_card]
      exact AddSubgroup.card_mul_index ψ.range
    have h2 : Nat.card ψ.ker * Nat.card ψ.range = Nat.card (riemannRochSpace D₀) := by
      rw [← AddSubgroup.index_ker, mul_comm]
      exact AddSubgroup.index_mul_card ψ.ker
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    have hle_dim : Divisor.dim D₀ ≤ Divisor.dim D' := by omega
    have hpow_eq : (Nat.card Fq) ^ Divisor.dim D' =
        (Nat.card Fq) ^ Divisor.dim D₀ * (Nat.card Fq) ^ (Divisor.dim D' - Divisor.dim D₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hle_dim]
    rw [hker_card, hcard_D₀] at h2
    rw [hcard_D', hpow_eq, hdiff] at h1
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc Nat.card ψ.range * Nat.card Q
        = (Nat.card Fq) ^ Divisor.dim D₀ *
            (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := h1
      _ = (p * Nat.card ψ.range) * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := by
            rw [h2]
      _ = Nat.card ψ.range * (p * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree)) := by
            ring
  have hp_smul : ∀ q : Q, p • q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective ψ.range q
    rw [← map_nsmul]
    have hx0 : p • x = 0 := Subtype.ext (by simp [nsmul_eq_mul, CharP.cast_eq_zero])
    rw [hx0, map_zero]
  obtain ⟨n, b, hb_card, hb_ind⟩ :=
    @exists_zmod_basis_of_module p _ Q _ (AddCommGroup.zmodModule hp_smul) (Quotient.finite _)
  choose lift hlift using fun i : Fin n ↦ QuotientAddGroup.mk'_surjective ψ.range (b i)
  refine ⟨n, fun i ↦ (lift i).val, ?_, fun i ↦ (lift i).property, fun c hc ↦ ?_⟩
  · rw [← hb_card, hcard_Q]
  · obtain ⟨y, hy⟩ := hc
    have hsum_mem : ∑ i : Fin n, (c i).val • lift i ∈ ψ.range := by
      have hcast (i : Fin n) : (((c i).val • lift i : riemannRochSpace D') : F) =
          (ZMod.cast (c i) : F) * (lift i).val := by
        change ((c i).val • (lift i).val : F) = _
        rw [nsmul_eq_mul, ZMod.cast_eq_val]
      have hy_val : artinSchreierHom F p y =
          ((∑ i : Fin n, (c i).val • lift i : riemannRochSpace D') : F) := by
        rw [hy, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hcast i).symm
      have hy_D₀ : y ∈ riemannRochSpace D₀ :=
        (mem_riemannRochSpace_artinSchreier_iff p S r y).mp
          (hy_val ▸ (∑ i, (c i).val • lift i).property)
      exact ⟨⟨y, hy_D₀⟩, Subtype.ext hy_val⟩
    have hq0 : ∑ i : Fin n, (c i).val • b i = 0 := by
      have hmap : QuotientAddGroup.mk' ψ.range (∑ i : Fin n, (c i).val • lift i) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hsum_mem
      rw [map_sum] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hlift i, map_nsmul]
    exact hb_ind c hq0

end ArtinSchreierRR

/-! ### 2. Artin-Schreier compositum degree, conductor bound, and main theorem -/

section ArtinSchreierCompositum

variable {Fq F : Type} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
  [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)]

private theorem monic_X_pow_sub_X_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} (hp : 1 < p) (u : R) :
    (X ^ p - X - C u : R[X]).Monic := by
  have h1 : (X ^ p - X : R[X]).Monic :=
    (monic_X_pow p).sub_of_left (by
      rw [degree_X_pow, degree_X]
      exact WithBot.coe_lt_coe.mpr hp)
  have hdeg : (C u : R[X]).degree < (X ^ p - X : R[X]).degree := by
    have hdeg1 : (X ^ p - X : R[X]).degree = (p : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt]
      · exact degree_X_pow p
      · rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hp
    rw [hdeg1]
    exact lt_of_le_of_lt degree_C_le
      (WithBot.coe_lt_coe.mpr (show (0 : ℕ) < p by omega))
  exact h1.sub_of_left hdeg

/-- Every Artin-Schreier equation `X ^ p - X = u` has a root in `SeparableClosure F`. -/
private theorem exists_artinSchreier_root (p : ℕ) [Fact p.Prime] [CharP F p] (u : F) :
    ∃ α : SeparableClosure F, α ^ p - α = algebraMap F (SeparableClosure F) u := by
  have hp_prime : p.Prime := Fact.out
  have _ : CharP (SeparableClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective p
  let f : (SeparableClosure F)[X] := X ^ p - X - C (algebraMap F (SeparableClosure F) u)
  have hsep : f.Separable := by
    simpa [f, sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : SeparableClosure F) (-1)
        (-algebraMap F (SeparableClosure F) u) dvd_rfl (by simp)
  have hdeg : f.degree ≠ 0 := by
    have hnat : f.natDegree = p := by
      rw [natDegree_sub_C, natDegree_X_pow_sub_X hp_prime.one_lt]
    have hne : f ≠ 0 := (monic_X_pow_sub_X_sub_C hp_prime.one_lt
      (algebraMap F (SeparableClosure F) u)).ne_zero
    rw [degree_eq_natDegree hne, hnat, Nat.cast_ne_zero]
    exact hp_prime.ne_zero
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root f hdeg hsep
  refine ⟨α, sub_eq_zero.mp ?_⟩
  simpa [f] using hα

/-- Single-step Artin-Schreier Galois descent for a degree-`p` Artin-Schreier step `M = M'(yM)`
over a tower `F ⊆ M' ⊆ M`. -/
private theorem artinSchreier_descent_step {F' M' M : Type*} [Field F'] [Field M'] [Field M]
    [Algebra F' M'] [Algebra F' M] [Algebra M' M] [FiniteDimensional M' M]
    (p : ℕ) [Fact p.Prime] [CharP F' p]
    {u₀ a : F'} {yM wM : M}
    (hyM : yM ^ p - yM = algebraMap M' M (algebraMap F' M' u₀))
    (hgen : M'⟮yM⟯ = ⊤)
    (hu_nontriv : ∀ w : M', w ^ p - w ≠ algebraMap F' M' u₀)
    (hwM : wM ^ p - wM = algebraMap M' M (algebraMap F' M' a)) :
    ∃ (d : ZMod p) (w'0 : M'),
      w'0 ^ p - w'0 = algebraMap F' M' (a - (ZMod.cast d : F') * u₀) := by
  have _ : CharP M' p := charP_of_injective_algebraMap (algebraMap F' M').injective p
  have _ : CharP M p := charP_of_injective_algebraMap (algebraMap F' M).injective p
  have _ : IsGalois M' M := ArtinSchreier.isGalois hyM hgen
  let eAut := ArtinSchreier.autEquivZmod hyM hgen hu_nontriv
  let σ : M ≃ₐ[M'] M := eAut.symm (Multiplicative.ofAdd (1 : ZMod p))
  have hσy : σ yM = yM + 1 := by
    have h1 := ArtinSchreier.autEquivZmod_symm_apply hyM hgen hu_nontriv
      (Multiplicative.ofAdd (1 : ZMod p))
    rw [toAdd_ofAdd, ZMod.cast_one'] at h1
    exact h1
  have hdiff_pow : (σ wM - wM) ^ p = σ wM - wM := by
    rw [sub_pow_char]
    have hσ_eq : (σ wM) ^ p - σ wM = wM ^ p - wM := by
      rw [← map_pow, ← map_sub, hwM, AlgEquiv.commutes]
    linear_combination hσ_eq
  rw [← Subfield.mem_bot_iff_pow_eq_self M p, ← ZMod.fieldRange_castHom_eq_bot p] at hdiff_pow
  obtain ⟨d, hd⟩ := hdiff_pow
  have hd_val : (ZMod.cast d : M) = σ wM - wM := by simpa using hd
  let w'M : M := wM - (ZMod.cast d : M) * yM
  have hσw' : σ w'M = w'M := by
    have hσd : σ (ZMod.cast d : M) = (ZMod.cast d : M) := by
      rw [ZMod.cast_eq_val]; exact map_natCast σ d.val
    simp only [w'M, map_sub, map_mul, hσd, hσy]
    linear_combination -hd_val
  have hpow_fix : ∀ k : ℕ, (σ ^ k) w'M = w'M := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ', AlgEquiv.mul_apply, ihk, hσw']
  have hfix : w'M ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[M'] M)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    have hpow : ∃ k : ℕ, σ ^ k = τ := by
      refine ⟨(eAut τ).toAdd.val, eAut.injective ?_⟩
      rw [map_pow]
      apply Multiplicative.toAdd.injective
      simp [σ, eAut]
    obtain ⟨k, hk⟩ := hpow
    rw [← hk]
    exact hpow_fix k
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
  obtain ⟨w'0, hw'0⟩ := hfix
  refine ⟨d, w'0, (algebraMap M' M).injective ?_⟩
  rw [map_sub, map_pow, hw'0]
  have hd_pow : (ZMod.cast d : M) ^ p = (ZMod.cast d : M) := by
    rw [← ZMod.castHom_apply (h := dvd_rfl) (R := M) d, ← map_pow, ZMod.pow_card]
  have hdF : algebraMap M' M (algebraMap F' M' (ZMod.cast d : F')) = (ZMod.cast d : M) := by
    rw [ZMod.cast_eq_val, ZMod.cast_eq_val, map_natCast, map_natCast]
  rw [show w'M = wM - (ZMod.cast d : M) * yM from rfl, sub_pow_char, mul_pow, hd_pow,
    map_sub, map_sub, map_mul, map_mul, hdF, ← hwM, ← hyM]
  ring

/-- Degree and Artin-Schreier descent of an `n`-fold Artin-Schreier compositum. -/
private theorem finrank_biSup_artinSchreier (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∀ (n : ℕ) (u : Fin n → F) (α : Fin n → SeparableClosure F),
      (∀ i, (α i) ^ p - α i = algebraMap F (SeparableClosure F) (u i)) →
      (∀ c : Fin n → ZMod p,
        (∑ i, (ZMod.cast (c i) : F) * u i) ∈ (artinSchreierHom F p).range → c = 0) →
      let M : IntermediateField F (SeparableClosure F) := ⨆ i : Fin n, F⟮α i⟯
      Module.finrank F M = p ^ n ∧
      ∀ w ∈ M, ∀ a : F, w ^ p - w = algebraMap F (SeparableClosure F) a →
        ∃ (c : Fin n → ZMod p) (f : F),
          a = ∑ i, (ZMod.cast (c i) : F) * u i + (f ^ p - f) := by
  intro n
  induction n with
  | zero =>
    intro u α _ _
    have hbot : (⨆ i : Fin 0, F⟮α i⟯) = ⊥ := by simp
    refine ⟨by rw [hbot, IntermediateField.finrank_bot, pow_zero], fun w hw a ha ↦ ?_⟩
    rw [hbot, IntermediateField.mem_bot] at hw
    obtain ⟨f, rfl⟩ := hw
    refine ⟨Fin.elim0, f, (algebraMap F (SeparableClosure F)).injective ?_⟩
    simpa [map_sub, map_pow] using ha.symm
  | succ n ih =>
    intro u α hα hind
    let u' : Fin n → F := fun i ↦ u i.castSucc
    let α' : Fin n → SeparableClosure F := fun i ↦ α i.castSucc
    have hind' : ∀ c : Fin n → ZMod p,
        (∑ i, (ZMod.cast (c i) : F) * u' i) ∈ (artinSchreierHom F p).range → c = 0 :=
      fun c hc ↦ by
      let cext : Fin (n + 1) → ZMod p := Fin.snoc c 0
      have hsum : ∑ i : Fin (n + 1), (ZMod.cast (cext i) : F) * u i =
          ∑ i : Fin n, (ZMod.cast (c i) : F) * u' i := by
        rw [Fin.sum_univ_castSucc]
        simp [cext, u']
      have h0 := hind cext (hsum.symm ▸ hc)
      exact funext fun i ↦ by simpa [cext] using congrFun h0 i.castSucc
    obtain ⟨hrank', hdesc'⟩ := ih u' α' (fun i ↦ hα i.castSucc) hind'
    let M' : IntermediateField F (SeparableClosure F) := ⨆ i : Fin n, F⟮α' i⟯
    let M : IntermediateField F (SeparableClosure F) := ⨆ i : Fin (n + 1), F⟮α i⟯
    have hM_eq : M = M' ⊔ F⟮α (Fin.last n)⟯ := by
      change (⨆ i : Fin (n + 1), F⟮α i⟯) =
        (⨆ i : Fin n, F⟮α i.castSucc⟯) ⊔ F⟮α (Fin.last n)⟯
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        refine Fin.lastCases le_sup_right (fun j ↦ ?_) i
        exact le_trans (le_iSup (fun j : Fin n ↦ F⟮α j.castSucc⟯) j) le_sup_left
      · exact sup_le (iSup_le fun j ↦ le_iSup (fun i : Fin (n + 1) ↦ F⟮α i⟯) j.castSucc)
          (le_iSup (fun i : Fin (n + 1) ↦ F⟮α i⟯) (Fin.last n))
    have hle : M' ≤ M := hM_eq.symm ▸ le_sup_left
    let _ : Algebra M' M := (IntermediateField.inclusion hle).toAlgebra
    have _ : IsScalarTower F M' M :=
      IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hle).commutes x).symm
    have _ : CharP M' p :=
      charP_of_injective_algebraMap (algebraMap F M').injective p
    have _ : CharP M p :=
      charP_of_injective_algebraMap (algebraMap F M).injective p
    let yM : M := ⟨α (Fin.last n), hM_eq.symm ▸
      (le_sup_right : F⟮α (Fin.last n)⟯ ≤ M' ⊔ F⟮α (Fin.last n)⟯)
        (IntermediateField.mem_adjoin_simple_self F _)⟩
    let uM' : M' := algebraMap F M' (u (Fin.last n))
    have hyM : yM ^ p - yM = algebraMap M' M uM' := Subtype.ext (by
      have halg : (algebraMap M' M uM' : SeparableClosure F) =
          algebraMap F (SeparableClosure F) (u (Fin.last n)) := by
        change ((IntermediateField.inclusion hle) (algebraMap F M' (u (Fin.last n))) :
          SeparableClosure F) = _
        rw [(IntermediateField.inclusion hle).commutes]
        rfl
      rw [halg]
      exact hα (Fin.last n))
    have hgen : M'⟮yM⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx_mem : x.val ∈ (M'⟮yM⟯.restrictScalars F).map M.val := by
        have hsup_le : M ≤ (M'⟮yM⟯.restrictScalars F).map M.val := by
          conv_lhs => rw [hM_eq]
          refine sup_le (fun z hz ↦ ?_) ?_
          · exact ⟨algebraMap M' M ⟨z, hz⟩, IntermediateField.algebraMap_mem M'⟮yM⟯ ⟨z, hz⟩, rfl⟩
          · rw [IntermediateField.adjoin_simple_le_iff]
            exact ⟨yM, IntermediateField.mem_adjoin_simple_self M' yM, rfl⟩
        exact hsup_le x.property
      obtain ⟨z, hz, hzx⟩ := hx_mem
      have : z = x := Subtype.ext hzx
      exact this ▸ hz
    have hu_nontriv : ∀ w : M', w ^ p - w ≠ uM' := fun w hw ↦ by
      have hw_val : w.val ^ p - w.val = algebraMap F (SeparableClosure F) (u (Fin.last n)) :=
        congrArg Subtype.val hw
      obtain ⟨c, f, hf⟩ := hdesc' w.val w.property (u (Fin.last n)) hw_val
      let cext : Fin (n + 1) → ZMod p := Fin.snoc c (-1)
      have hsum : ∑ i : Fin (n + 1), (ZMod.cast (cext i) : F) * u i = -(f ^ p - f) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (ZMod.cast (-1 : ZMod p) : F) = -1 := by
          rw [← ZMod.castHom_apply (h := dvd_rfl) (R := F) (-1), map_neg, map_one]
        simp only [cext, Fin.snoc_castSucc, Fin.snoc_last, hlast, neg_one_mul]
        have : ∑ i : Fin n, (ZMod.cast (c i) : F) * u' i = u (Fin.last n) - (f ^ p - f) := by
          linear_combination -hf
        change (∑ i : Fin n, (ZMod.cast (c i) : F) * u' i) + -u (Fin.last n) = _
        rw [this]; ring
      have hmem_range : -(f ^ p - f) ∈ (artinSchreierHom F p).range := by
        refine ⟨-f, ?_⟩
        change (-f) ^ p - (-f) = -(f ^ p - f)
        have h1 : ((-f) + f) ^ p = 0 := by
          rw [neg_add_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
        rw [add_pow_char] at h1
        linear_combination h1
      have h0 := hind cext (hsum.symm ▸ hmem_range)
      have hlast0 : (-1 : ZMod p) = 0 := by simpa [cext] using congrFun h0 (Fin.last n)
      exact one_ne_zero (neg_eq_zero.mp hlast0)
    have hstep_rank : Module.finrank M' M = p :=
      ArtinSchreier.finrank_eq hyM hgen hu_nontriv
    have _ : Module.Free F M' := Module.Free.of_divisionRing F M'
    have _ : Module.Free M' M := Module.Free.of_divisionRing M' M
    have _ : Module.Finite F M' :=
      Module.finite_of_finrank_pos (by rw [hrank']; exact pow_pos (Fact.out : p.Prime).pos n)
    have _ : Module.Finite M' M :=
      Module.finite_of_finrank_pos (by rw [hstep_rank]; exact (Fact.out : p.Prime).pos)
    have hrank_M : Module.finrank F M = p ^ (n + 1) := by
      rw [← Module.finrank_mul_finrank F M' M, hrank', hstep_rank, pow_succ]
    refine ⟨hrank_M, fun w hw a ha ↦ ?_⟩
    let wM : M := ⟨w, hw⟩
    have hwM : wM ^ p - wM = algebraMap M' M (algebraMap F M' a) := Subtype.ext (by
      have halg : (algebraMap M' M (algebraMap F M' a) : SeparableClosure F) =
          algebraMap F (SeparableClosure F) a := by
        change ((IntermediateField.inclusion hle) (algebraMap F M' a) : SeparableClosure F) = _
        rw [(IntermediateField.inclusion hle).commutes]; rfl
      rw [halg]; exact ha)
    obtain ⟨d, w'0, hw'0⟩ :=
      artinSchreier_descent_step (F' := F) (M' := M') (M := M) p hyM hgen hu_nontriv hwM
    have hw'0_pow : w'0.val ^ p - w'0.val =
        algebraMap F (SeparableClosure F) (a - (ZMod.cast d : F) * u (Fin.last n)) :=
      congrArg Subtype.val hw'0
    obtain ⟨c', f, hf⟩ :=
        hdesc' w'0.val w'0.property (a - (ZMod.cast d : F) * u (Fin.last n)) hw'0_pow
    refine ⟨Fin.snoc c' d, f, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    change a = (∑ i : Fin n, (ZMod.cast (c' i) : F) * u' i) +
      (ZMod.cast d : F) * u (Fin.last n) + (f ^ p - f)
    linear_combination hf

omit [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)] in
/-- A simple Artin-Schreier extension `E = F(β)` with `β ^ p - β = u' ∈ 𝒪_P` is unramified
at `P`. -/
private theorem artinSchreier_unramified_of_mem_integers (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {E : Type*} [Field E] [Algebra Fq E] [Algebra F E]
    [IsScalarTower Fq F E] [FiniteDimensional F E] (P : Place Fq F) {u' : F}
    (hu' : u' ∈ P.integers) {β : E} (hβ : β ^ p - β = algebraMap F E u')
    (hgen : F⟮β⟯ = ⊤) : P.IsUnramified (k' := Fq) (F' := E) := by
  have _ : CharP P.integers p :=
    (ValuationSubring.subtype P.integers).charP Subtype.val_injective p
  have _ : CharP P.ResidueField p := by
    apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    rw [← map_natCast (IsLocalRing.residue P.integers), CharP.cast_eq_zero, map_zero]
  let φ : P.integers[X] := X ^ p - X - C (⟨u', hu'⟩ : P.integers)
  have hmonic : φ.Monic :=
    monic_X_pow_sub_X_sub_C (Fact.out : p.Prime).one_lt (⟨u', hu'⟩ : P.integers)
  have hroot : Polynomial.aeval β (φ.map (algebraMap P.integers F)) = 0 := by
    simp [φ, hβ]
  have hsep : (φ.map (IsLocalRing.residue P.integers)).Separable := by
    have hmap : φ.map (IsLocalRing.residue P.integers) =
        X ^ p - X - C (IsLocalRing.residue P.integers ⟨u', hu'⟩) := by simp [φ]
    rw [hmap]
    simpa [sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : P.ResidueField) (-1)
        (-IsLocalRing.residue P.integers ⟨u', hu'⟩) dvd_rfl (by simp)
  exact isUnramified_of_separable_reduction hF P hgen hmonic hroot hsep

omit [Finite Fq] [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)] in
/-- For a simple Artin-Schreier extension `E = F(α)` of degree dividing `p`, every local
`p`-th power in `F_Pˣ` is a norm from `E_Qˣ`. -/
private theorem artinSchreier_pow_le_normGroup
    (p : ℕ) [Fact p.Prime] [CharP F p] {E : Type*} [Field E] [Algebra Fq E] [Algebra F E]
    [IsScalarTower Fq F E] [FiniteDimensional F E] [IsGalois F E]
    {u : F} {αE : E} (hαE : αE ^ p - αE = algebraMap F E u) (hgenE : F⟮αE⟯ = ⊤)
    (P : Place Fq F) (Q : Place Fq E) (hQ : Q.restrict Fq F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    let _ := P.finiteDimensional_completion Q hQ
    (powMonoidHom (α := P.Completionˣ) p).range ≤
      TauCeti.normGroup P.Completion Q.Completion := by
  dsimp only
  let _ := P.completionExtensionAlgebra Q hQ
  let _ := P.finiteDimensional_completion Q hQ
  rintro _ ⟨x, rfl⟩
  have hfin_div : Module.finrank P.Completion Q.Completion ∣ p := by
    have hd1 : Module.finrank P.Completion Q.Completion ∣ Module.finrank F E := by
      rw [← card_decompositionSubgroup_eq_finrank_completion P Q hQ,
        ← IsGalois.card_aut_eq_finrank F E]
      exact Subgroup.card_subgroup_dvd_card _
    have hd2 : Module.finrank F E ∣ p := by
      by_cases htriv : ∀ w : F, w ^ p - w ≠ u
      · rw [ArtinSchreier.finrank_eq hαE hgenE htriv]
      · push Not at htriv
        obtain ⟨w, hw⟩ := htriv
        have hE1 : Module.finrank F E = 1 := by
          have _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
          have hpow : (αE - algebraMap F E w) ^ p = αE - algebraMap F E w := by
            rw [sub_pow_char]
            have hwe : algebraMap F E w ^ p - algebraMap F E w = algebraMap F E u := by
              rw [← map_pow, ← map_sub, hw]
            linear_combination hαE - hwe
          rw [← Subfield.mem_bot_iff_pow_eq_self E p,
            ← ZMod.fieldRange_castHom_eq_bot p] at hpow
          obtain ⟨c, hc⟩ := hpow
          have hα_mem : αE ∈ (⊥ : IntermediateField F E) := by
            rw [IntermediateField.mem_bot]
            refine ⟨w + (ZMod.cast c : F), ?_⟩
            have hcE : (ZMod.cast c : E) = αE - algebraMap F E w := by simpa using hc
            rw [map_add, ZMod.cast_eq_val, map_natCast, ← ZMod.cast_eq_val, hcE]
            ring
          have htop_bot : (⊤ : IntermediateField F E) = ⊥ := by
            rw [← hgenE, IntermediateField.adjoin_simple_eq_bot_iff]
            exact hα_mem
          rw [← IntermediateField.finrank_top', htop_bot, IntermediateField.finrank_bot]
        rw [hE1]; exact one_dvd p
    exact hd1.trans hd2
  obtain ⟨k, hk⟩ := hfin_div
  rw [powMonoidHom_apply, hk, pow_mul]
  refine Subgroup.pow_mem _ ?_ k
  exact TauCeti.mem_normGroup_iff.mpr
    ⟨Units.map (algebraMap P.Completion Q.Completion : P.Completion →* Q.Completion) x, by
      simp [Algebra.norm_algebraMap]⟩

omit [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)] in
private theorem completion_localField_instances (hF : IsFunctionField Fq F)
    {E : Type*} [Field E] [Algebra Fq E] [Algebra F E] [IsScalarTower Fq F E]
    [FiniteDimensional F E] (P : Place Fq F) (Q : Place Fq E) (hQ : Q.restrict Fq F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    FiniteDimensional P.Completion Q.Completion ∧ IsNonarchimedeanLocalField P.Completion ∧
      IsNonarchimedeanLocalField Q.Completion ∧ ValuativeExtension P.Completion Q.Completion :=
  ⟨P.finiteDimensional_completion Q hQ, isNonarchimedeanLocalField_completion hF P,
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := E)) Q,
    completionValuativeExtension P Q hQ⟩

omit [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)] in
/-- From a global uniformizer `z ∈ E` with `ord_Q(σ z - z) = m + 1` for all `σ ≠ 1`, the
`(m + 1)`-st lower ramification group of `E_Q / F_P` is trivial. -/
private theorem lowerRamificationGroup_eq_bot_of_uniformizer_disp (hF : IsFunctionField Fq F)
    {E : Type*} [Field E] [Algebra Fq E] [Algebra F E] [IsScalarTower Fq F E]
    [FiniteDimensional F E] [IsGalois F E]
    (P : Place Fq F) (Q : Place Fq E) (hQ : Q.restrict Fq F = P)
    {m : ℕ} {z : E} (hz_ord : Q.ord z = 1)
    (hz_disp : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 → Q.ord (σ z - z) = (m : ℤ) + 1) :
    let _ := P.completionExtensionAlgebra Q hQ
    let _ := P.finiteDimensional_completion Q hQ
    have _ := isNonarchimedeanLocalField_completion hF P
    have _ := isNonarchimedeanLocalField_completion (hF.finite_extension (E := E)) Q
    have _ := completionValuativeExtension P Q hQ
    lowerRamificationGroup P.Completion Q.Completion (m + 1 : ℕ) = ⊥ := by
  dsimp only
  let _ := P.completionExtensionAlgebra Q hQ
  obtain ⟨hFin, hLocP, hLocQ, hVal⟩ := completion_localField_instances hF P Q hQ
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  obtain ⟨g, rfl⟩ := completionDecompositionHom_surjective P Q hQ σ
  by_contra hne
  have hgne : (g : E ≃ₐ[F] E) ≠ 1 := fun h1 ↦ hne (by
    have hg1 : g = 1 := Subtype.ext h1
    rw [hg1, map_one])
  have hdisp := hz_disp (g : E ≃ₐ[F] E) hgne
  have hz_int : Q.completionEmbedding z ∈ 𝒪[Q.Completion] := by
    rw [integer_eq_completionIntegers, ValuationSubring.mem_toSubring,
      Place.mem_integers_iff_ord_nonneg, Place.ord_completionEmbedding, hz_ord]
    omega
  let zO : 𝒪[Q.Completion] := ⟨Q.completionEmbedding z, hz_int⟩
  have hmem_ideal := (mem_lowerRamificationGroup_iff.mp hσ) zO
  have hpow_nat : ((m + 1 : ℕ) + 1 : ℤ).toNat = m + 2 := by omega
  rw [hpow_nat] at hmem_ideal
  let eInt := integerEquivCompletionIntegers Q
  have hmap_max : Ideal.map (eInt : 𝒪[Q.Completion] →+* Q.completionPlace.integers)
      (IsLocalRing.maximalIdeal 𝒪[Q.Completion]) =
      IsLocalRing.maximalIdeal Q.completionPlace.integers := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective (eInt : 𝒪[Q.Completion] →+* Q.completionPlace.integers)
      eInt.surjective]
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun hu ↦ ha (by simpa using hu.map eInt.symm.toRingHom)
    · intro hy
      exact ⟨eInt.symm y, fun hu ↦ hy (by simpa using hu.map eInt.toRingHom),
        eInt.apply_symm_apply y⟩
  have hmem_int : eInt (completionDecompositionHom P Q hQ g • zO - zO) ∈
      (IsLocalRing.maximalIdeal Q.completionPlace.integers) ^ (m + 2) := by
    rw [← hmap_max, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hmem_ideal
  have hfilt := (Q.completionPlace.mem_maximalIdeal_pow_iff_coe_mem_filtration
    (m + 2) _).mp hmem_int
  have hcoe : (eInt (completionDecompositionHom P Q hQ g • zO - zO) : Q.Completion) =
      Q.completionEmbedding ((g : E ≃ₐ[F] E) z - z) := by
    rw [coe_integerEquivCompletionIntegers, AddSubgroupClass.coe_sub,
      AlgEquiv.coe_smul_integerRing, map_sub]
    exact congrArg (· - Q.completionEmbedding z)
      (completionDecompositionHom_completionEmbedding P Q hQ g z)
  rw [hcoe] at hfilt
  have hgz0 : (g : E ≃ₐ[F] E) z - z ≠ 0 := fun h0 ↦ by
    rw [h0, Q.ord_zero] at hdisp; omega
  have hord_ge := (Q.completionPlace.mem_filtration_iff_le_ord
    ((map_ne_zero_iff Q.completionEmbedding Q.completionEmbedding.injective).mpr hgz0)).mp hfilt
  rw [Place.ord_completionEmbedding, hdisp] at hord_ge
  omega

omit [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)] in
/-- Local conductor bound at `P ∈ S` for a simple Artin-Schreier extension with
`u ∈ L(rayModulus S r)`: `U_P(r_P + 1) ≤ N_{E_Q / F_P}(E_Qˣ)`. -/
private theorem artinSchreier_unitFiltration_le_normGroup (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {E : Type*} [Field E] [Algebra Fq E] [Algebra F E]
    [IsScalarTower Fq F E] [FiniteDimensional F E] [IsGalois F E]
    {S : Finset (Place Fq F)} {r : Place Fq F → ℕ}
    {u : F} (hu : u ∈ riemannRochSpace (rayModulus S r))
    {αE : E} (hαE : αE ^ p - αE = algebraMap F E u) (hgenE : F⟮αE⟯ = ⊤)
    {P : Place Fq F} (hPS : P ∈ S) (Q : Place Fq E) (hQ : Q.restrict Fq F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    let _ := P.finiteDimensional_completion Q hQ
    have _ := isNonarchimedeanLocalField_completion hF P
    have _ := isNonarchimedeanLocalField_completion (hF.finite_extension (E := E)) Q
    have _ := completionValuativeExtension P Q hQ
    TauCeti.unitFiltration P.Completion (r P + 1) ≤
      TauCeti.normGroup P.Completion Q.Completion := by
  classical
  dsimp only
  let _ := P.completionExtensionAlgebra Q hQ
  obtain ⟨hFin, hLocP, hLocQ, hVal⟩ := completion_localField_instances hF P Q hQ
  have _ : IsGalois P.Completion Q.Completion := isGalois_completion P Q hQ
  have _ : FiniteDimensional Fq P.ResidueField := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite Fq
  obtain ⟨w, hw⟩ := P.exists_reduced_artinSchreier_representative p u
  let u' : F := u - (w ^ p - w)
  let β : E := αE - algebraMap F E w
  have hβ : β ^ p - β = algebraMap F E u' := by
    have _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    simp only [β, u', sub_pow_char, map_sub, map_pow]
    linear_combination hαE
  have hgenβ : F⟮β⟯ = ⊤ := by
    rw [← hgenE]
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self F αE)
        (IntermediateField.algebraMap_mem _ w)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hα_eq : αE = β + algebraMap F E w := by simp [β]
      rw [hα_eq]
      exact add_mem (IntermediateField.mem_adjoin_simple_self F β)
        (IntermediateField.algebraMap_mem _ w)
  rcases hw with hu'_int | ⟨hu'_neg, hu'_ndvd⟩
  · have hunramP : P.IsUnramified (k' := Fq) (F' := E) :=
      artinSchreier_unramified_of_mem_integers hF p P hu'_int hβ hgenβ
    have _ : TauCeti.IsUnramified P.Completion Q.Completion :=
      (isUnramified_completion_iff P Q hQ).mpr (hunramP.ramificationIdx_eq_one hQ)
    intro x hx
    rw [TauCeti.mem_normGroup_iff_dvd_normalizedValuation]
    have hx0 : x ∈ TauCeti.unitFiltration P.Completion 0 :=
      TauCeti.unitFiltration_antitone (Nat.zero_le _) hx
    have hnv : (TauCeti.normalizedValuation P.Completion x).toAdd = 0 := by
      rw [toAdd_normalizedValuation_completion,
        (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp hx0]
    rw [hnv]; exact dvd_zero _
  · have hu'_neg' : P.ord u' < 0 := hu'_neg
    have hu'_ndvd' : ¬(p : ℤ) ∣ P.ord u' := hu'_ndvd
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hu'eq : u' = -(w ^ p - w) := by simp [u', h0]
      have hord' : P.ord u' = P.ord (w ^ p - w) := by rw [hu'eq, P.ord_neg]
      have hw_neg' : P.valuation.ord (w ^ p - w) < 0 := by
        rw [← place_ord_eq_valuation_ord', ← hord']; exact hu'_neg'
      have hw_neg : P.valuation.ord w < 0 :=
        (P.valuation.ord_pow_sub_self_neg_iff (Fact.out : p.Prime).one_lt w).mp hw_neg'
      have hord_pow : P.ord (w ^ p - w) = (p : ℤ) * P.valuation.ord w := by
        rw [place_ord_eq_valuation_ord']
        exact P.valuation.ord_pow_sub_self_of_ord_neg (Fact.out : p.Prime).one_lt hw_neg
      rw [hord', hord_pow] at hu'_ndvd'
      exact hu'_ndvd' (dvd_mul_right _ _)
    have hord_u_le_u' : P.ord u ≤ P.ord u' := by
      have hnegw : (-w) ^ p - (-w) = -(w ^ p - w) := by
        have h1 : ((-w) + w) ^ p = 0 := by
          rw [neg_add_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
        rw [add_pow_char] at h1
        linear_combination h1
      have hu_sub : u = u' - ((-w) ^ p - (-w)) := by
        rw [hnegw]; dsimp only [u']; ring
      rw [hu_sub, place_ord_eq_valuation_ord', place_ord_eq_valuation_ord']
      exact TauCeti.ord_sub_pow_sub_self_le_of_ord_neg_of_not_dvd
        (Fact.out : p.Prime).one_lt
        (place_ord_eq_valuation_ord' P u' ▸ hu'_neg')
        (place_ord_eq_valuation_ord' P u' ▸ hu'_ndvd') (-w)
    have hord_u_ge : -(r P : ℤ) ≤ P.ord u := by
      have h := (mem_riemannRochSpace_iff_neg_le_ord hu_ne).mp hu P
      rw [coeff_rayModulus] at h
      simpa only [hPS, ↓reduceIte] using h
    let m : ℕ := (-P.ord u').toNat
    have hm_eq : (m : ℤ) = -P.ord u' := Int.toNat_of_nonneg (by omega)
    have hm_le : m ≤ r P := by omega
    have hcop : Int.gcd p ((Q.restrict Fq F).ord u') = 1 := by
      rw [hQ]
      have hnat : Nat.gcd p (P.ord u').natAbs = 1 :=
        (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h ↦ hu'_ndvd' (Int.natCast_dvd.mpr h)
      simpa [Int.gcd] using hnat
    obtain ⟨z, -, hz_ord, hz_disp⟩ :=
      Place.exists_uniformizer_ord_aut_sub_of_artinSchreier_pole Fq F (P' := Q) p hgenβ hβ
        (hQ.symm ▸ hu'_neg') hcop
    have hz_disp' : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 → Q.ord (σ z - z) = (m : ℤ) + 1 :=
      fun σ hσ ↦ by
        have h := hz_disp σ hσ
        rw [hQ] at h
        omega
    have hlow_bot : lowerRamificationGroup P.Completion Q.Completion (m + 1 : ℕ) = ⊥ :=
      lowerRamificationGroup_eq_bot_of_uniformizer_disp hF P Q hQ hz_ord hz_disp'
    have hup_bot : upperRamificationGroup P.Completion Q.Completion
        ⟨((r P + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (r P + 1)⟩ = ⊥ := by
      rw [upperRamificationGroup_natCast, eq_bot_iff, ← hlow_bot]
      have hle_psi : ((m + 1 : ℕ) : ℤ) ≤
          (psiNat P.Completion Q.Completion (r P + 1) : ℤ) := by
        have := self_le_psiNat P.Completion Q.Completion (r P + 1)
        omega
      exact lowerRamificationGroup_antitone P.Completion Q.Completion hle_psi
    exact TauCeti.unitFiltration_le_normGroup_of_upperRamificationGroup_eq_bot hup_bot

/-- A single Artin-Schreier extension `F(α) / F` with `α ^ p - α = u ∈ L(rayModulus S r)` is
unramified outside `S`, and at each `P ∈ S` its local norm group contains
`(F_Pˣ)^p ⊔ U_P(r_P + 1)`. -/
private theorem artinSchreier_unramified_and_conductor (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {S : Finset (Place Fq F)} {r : Place Fq F → ℕ}
    {u : F} (hu : u ∈ riemannRochSpace (rayModulus S r))
    {α : SeparableClosure F} (hα : α ^ p - α = algebraMap F (SeparableClosure F) u) :
    let E : IntermediateField F (SeparableClosure F) := F⟮α⟯
    have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (∀ P ∉ S, P.IsUnramified (k' := Fq) (F' := E)) ∧
    ∀ P ∈ S, ∀ (Q : Place Fq E) (hQ : Q.restrict Fq F = P),
      let _ := P.completionExtensionAlgebra Q hQ
      let _ := P.finiteDimensional_completion Q hQ
      have _ := isNonarchimedeanLocalField_completion hF P
      have _ := isNonarchimedeanLocalField_completion (hF.finite_extension (E := E)) Q
      have _ := completionValuativeExtension P Q hQ
      (powMonoidHom (α := P.Completionˣ) p).range ⊔
        TauCeti.unitFiltration P.Completion (r P + 1) ≤
        TauCeti.normGroup P.Completion Q.Completion := by
  classical
  dsimp only
  let E : IntermediateField F (SeparableClosure F) := F⟮α⟯
  have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let αE : E := ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  have hαE : αE ^ p - αE = algebraMap F E u := Subtype.ext hα
  have hgenE : F⟮αE⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.val ∈ F⟮αE⟯.map E.val := by
      have hle : E ≤ F⟮αE⟯.map E.val := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact ⟨αE, IntermediateField.mem_adjoin_simple_self F αE, rfl⟩
      exact hle x.property
    obtain ⟨z, hz, hzx⟩ := hx
    exact (Subtype.ext hzx : z = x) ▸ hz
  have _ : IsSplittingField F E (X ^ p - X - C u) := ArtinSchreier.isSplittingField hαE hgenE
  have _ : FiniteDimensional F E := IsSplittingField.finiteDimensional E (X ^ p - X - C u)
  have _ : IsGalois F E := ArtinSchreier.isGalois hαE hgenE
  refine ⟨fun P hPS ↦ ?_, fun P hPS Q hQ ↦ ?_⟩
  · have hu_int : u ∈ P.integers := by
      rw [Place.mem_integers_iff]
      have h := mem_riemannRochSpace_iff.mp hu P
      rw [coeff_rayModulus] at h
      simp only [hPS, ↓reduceIte, WithZero.exp_zero] at h
      exact h
    exact artinSchreier_unramified_of_mem_integers hF p P hu_int hαE hgenE
  · let _ := P.completionExtensionAlgebra Q hQ
    obtain ⟨hFin, hLocP, hLocQ, hVal⟩ := completion_localField_instances hF P Q hQ
    exact sup_le (artinSchreier_pow_le_normGroup p hαE hgenE P Q hQ)
      (artinSchreier_unitFiltration_le_normGroup hF p hu hαE hgenE hPS Q hQ)

/-- A finite compositum of finite Galois extensions unramified at `P` is unramified at `P`. -/
private theorem isUnramified_biSup_of_forall {ι : Type*} (hF : IsFunctionField Fq F)
    (s : Finset ι) (E : ι → IntermediateField F (SeparableClosure F))
    [∀ i, FiniteDimensional F (E i)] [∀ i, IsGalois F (E i)]
    (P : Place Fq F)
    (hE : ∀ i ∈ s,
      have _ : IsScalarTower Fq Fq ↥(E i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      P.IsUnramified (k' := Fq) (F' := E i)) :
    have _hScSup : IsScalarTower Fq Fq ↥(⨆ i ∈ s, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    P.IsUnramified (k' := Fq) (F' := ↥(⨆ i ∈ s, E i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    have hScBot : IsScalarTower Fq Fq ↥(⨆ i ∈ (∅ : Finset ι), E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let ebot := (IntermediateField.equivOfEq hbot).trans
      (IntermediateField.botEquiv F (SeparableClosure F))
    exact (Place.isUnramified_iff_of_algEquiv P ebot).mpr
      ((isUnramified_iff_forall_ramificationIdx_eq_one hF P).mpr fun Q _ ↦ Q.ramificationIdx_self)
  | insert a t _ ih =>
    have hEq : (⨆ i ∈ insert a t, E i) = E a ⊔ ⨆ i ∈ t, E i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hScIns : IsScalarTower Fq Fq ↥(⨆ i ∈ insert a t, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hScEaSup : IsScalarTower Fq Fq ↥(E a ⊔ ⨆ i ∈ t, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hScEa : IsScalarTower Fq Fq ↥(E a) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hScTail : IsScalarTower Fq Fq ↥(⨆ i ∈ t, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ := finiteDimensional_biSup t E
    have _ := isGalois_biSup t E
    rw [Place.isUnramified_iff_of_algEquiv P (IntermediateField.equivOfEq hEq),
      Place.isUnramified_sup_iff hF P (E a) (⨆ i ∈ t, E i)]
    exact ⟨hE a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)⟩

/-- Each `E_{S,r}` idele class lies in the idele-class norm range of `F(α)` for
`α ^ p - α = u ∈ L(rayModulus S r)`. -/
private theorem powMulFiltrationIdele_le_range_ffIdeleClassNorm (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {S : Finset (Place Fq F)} {r : Place Fq F → ℕ}
    {u : F} (hu : u ∈ riemannRochSpace (rayModulus S r))
    {α : SeparableClosure F} (hα : α ^ p - α = algebraMap F (SeparableClosure F) u)
    [FiniteDimensional F (F⟮α⟯ : IntermediateField F (SeparableClosure F))] :
    (powMulFiltrationIdele hF p S r).map
        (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range) ≤
      (ffIdeleClassNorm (L := (F⟮α⟯ : IntermediateField F (SeparableClosure F)))
        hF).toMonoidHom.range := by
  rintro _ ⟨x, hx, rfl⟩
  let E : IntermediateField F (SeparableClosure F) := F⟮α⟯
  have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcond := artinSchreier_unramified_and_conductor hF p hu hα
  have hL_i : IsFunctionField Fq E := hF.finite_extension (E := E)
  choose qP hqP using fun P : Place Fq F ↦
    Place.restrict_surjective_of_finiteDimensional (k' := Fq) hF hL_i P
  have hx_idele : x ∈ (ffIdeleNorm Fq F E hF).toMonoidHom.range :=
    mem_range_ffIdeleNorm_of_local_norms hF (fun P ↦ ⟨qP P, hqP P⟩)
      (fun Q hQ ↦ (hcond.1 (Q.restrict Fq F) hQ).ramificationIdx_eq_one rfl)
      (fun P hPS ↦ by
        have hle := hcond.2 P hPS (qP P) (hqP P)
        let _ := P.completionExtensionAlgebra (qP P) (hqP P)
        let _ := P.finiteDimensional_completion (qP P) (hqP P)
        have _ := isNonarchimedeanLocalField_completion hF P
        have _ := isNonarchimedeanLocalField_completion hL_i (qP P)
        have _ := completionValuativeExtension P (qP P) (hqP P)
        obtain ⟨y, hy⟩ := TauCeti.mem_normGroup_iff.mp (hle (hx.2 P hPS))
        exact ⟨y, Units.ext (by simpa using hy)⟩)
      (fun P hPS ↦ hx.1 P hPS)
  obtain ⟨y, hy⟩ := hx_idele
  refine ⟨QuotientGroup.mk' (functionFieldPrincipalIdeleHom hL_i).range y, ?_⟩
  change ffIdeleClassNorm (L := E) hF (QuotientGroup.mk y) = QuotientGroup.mk x
  rw [ffIdeleClassNorm_mk, ← hy]
  rfl

/-- Basic Galois properties of a single Artin-Schreier intermediate field `F(α)`. -/
private theorem artinSchreier_field_props (p : ℕ) [CharP F p]
    {u : F} {α : SeparableClosure F} (hα : α ^ p - α = algebraMap F (SeparableClosure F) u) :
    let E : IntermediateField F (SeparableClosure F) := F⟮α⟯
    FiniteDimensional F E ∧ IsGalois F E ∧ IsMulCommutative (E ≃ₐ[F] E) := by
  let E : IntermediateField F (SeparableClosure F) := F⟮α⟯
  let αE : E := ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  have hαE : αE ^ p - αE = algebraMap F E u := Subtype.ext hα
  have hgenE : F⟮αE⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.val ∈ F⟮αE⟯.map E.val := by
      have hle : E ≤ F⟮αE⟯.map E.val := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact ⟨αE, IntermediateField.mem_adjoin_simple_self F αE, rfl⟩
      exact hle x.property
    obtain ⟨z, hz, hzx⟩ := hx
    exact (Subtype.ext hzx : z = x) ▸ hz
  have _ : IsSplittingField F E (X ^ p - X - C u) := ArtinSchreier.isSplittingField hαE hgenE
  have hfin : FiniteDimensional F E := IsSplittingField.finiteDimensional E (X ^ p - X - C u)
  have hgal : IsGalois F E := ArtinSchreier.isGalois hαE hgenE
  have _ : IsCyclic (E ≃ₐ[F] E) := ArtinSchreier.isCyclic hαE hgenE
  exact ⟨hfin, hgal, inferInstance⟩

/-- **Characteristic-`p` Artin-Schreier existence step** avoiding an unramified place set `T`:
given an open subgroup `H ≤ 𝔸_Fˣ` containing `Fˣ`, `(𝔸_Fˣ)^p`, and
`localUnitIdeleSubgroup P` for all `P ∈ T`, there exists a finite abelian Galois extension
`M / F` inside `SeparableClosure F`, unramified at all `P ∈ T`, with
`N_{M/F}(C_M) ≤ H / Fˣ`. -/
theorem exists_artinSchreier_norm_le_avoiding (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {H : Subgroup (FunctionFieldIdeleGroup Fq F)}
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq F)))
    (hH_pow : (powMonoidHom (α := FunctionFieldIdeleGroup Fq F) p).range ≤ H)
    (T : Finset (Place Fq F)) (hT : ∀ P ∈ T, localUnitIdeleSubgroup P ≤ H) :
    ∃ (M : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F M),
      IsGalois F M ∧ IsMulCommutative (M ≃ₐ[F] M) ∧
      (have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        ∀ P ∈ T, P.IsUnramified (k' := Fq) (F' := M)) ∧
      (ffIdeleClassNorm (L := M) hF).toMonoidHom.range ≤
        H.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range) := by
  classical
  obtain ⟨S₀, m₀, hS₀T, _, hopen⟩ := exists_open_nhd_disjoint hH_open T hT
  obtain ⟨S, hS₀S, hSne, hST, hsup⟩ := exists_finset_disjoint_sup_eq_top hF S₀ T hS₀T
  obtain ⟨γ₀, d₀, hRR⟩ := exists_forall_dim_eq_degree_sub hF
  have ⟨P₀, hP₀⟩ := hSne
  let m₁ : Place Fq F → ℕ := fun P ↦
    max (m₀ P) (if P = P₀ then p * (d₀.toNat + 1) else 0)
  obtain ⟨r, hr_ge, hinf⟩ := exists_modulus_sUnit_inf_eq_pow hF p hSne m₁
  have hdeg_D₀ : d₀ ≤ Divisor.degree (rayModulus S (fun P ↦ r P / p)) := by
    rw [degree_rayModulus]
    have hP₀_le : d₀ ≤ ((r P₀ / p : ℕ) : ℤ) * (P₀.degree : ℤ) := by
      have hrP₀ : p * (d₀.toNat + 1) ≤ r P₀ :=
        le_trans (by simp [m₁]) (hr_ge P₀ hP₀)
      have hdiv : d₀.toNat + 1 ≤ r P₀ / p :=
        (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mpr (by linarith)
      have hdeg_pos : 1 ≤ (P₀.degree : ℤ) := by
        exact_mod_cast P₀.one_le_degree_of_isFunctionField hF
      have h1 : d₀ ≤ ((r P₀ / p : ℕ) : ℤ) := by omega
      nlinarith
    have hterm : ((r P₀ / p : ℕ) : ℤ) * (P₀.degree : ℤ) ≤
        ∑ P ∈ S, ((r P / p : ℕ) : ℤ) * (P.degree : ℤ) :=
      Finset.single_le_sum (f := fun P ↦ ((r P / p : ℕ) : ℤ) * (P.degree : ℤ))
        (fun P _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hP₀
    exact hP₀_le.trans hterm
  obtain ⟨n, u, hpn, hu_mem, hu_ind⟩ := exists_artinSchreier_basis hF p hRR hdeg_D₀
  choose α hα using fun i : Fin n ↦ exists_artinSchreier_root p (u i)
  let E : Fin n → IntermediateField F (SeparableClosure F) := fun i ↦ F⟮α i⟯
  have _ : ∀ i : Fin n, FiniteDimensional F (E i) :=
    fun i ↦ (artinSchreier_field_props p (hα i)).1
  have _ : ∀ i : Fin n, IsGalois F (E i) :=
    fun i ↦ (artinSchreier_field_props p (hα i)).2.1
  have _ : ∀ i : Fin n, IsMulCommutative (E i ≃ₐ[F] E i) :=
    fun i ↦ (artinSchreier_field_props p (hα i)).2.2
  let M : IntermediateField F (SeparableClosure F) :=
    ⨆ i ∈ (Finset.univ : Finset (Fin n)), E i
  have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional F M := finiteDimensional_biSup Finset.univ E
  have _ : IsGalois F M := isGalois_biSup Finset.univ E
  have _ : IsMulCommutative (M ≃ₐ[F] M) := isMulCommutative_aut_biSup Finset.univ E
  have hM_eq : M = ⨆ i : Fin n, E i := by simp [M]
  have hM_rank : Module.finrank F M = p ^ n := by
    rw [(IntermediateField.equivOfEq hM_eq).toLinearEquiv.finrank_eq]
    exact (finrank_biSup_artinSchreier p n u α hα hu_ind).1
  have hM_unram : ∀ P ∉ S, P.IsUnramified (k' := Fq) (F' := M) := fun P hPS ↦
    isUnramified_biSup_of_forall hF Finset.univ E P fun i _ ↦
      (artinSchreier_unramified_and_conductor hF p (hu_mem i) (hα i)).1 P hPS
  let q := QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range
  let Esr := powMulFiltrationIdele hF p S r
  have hEsr_le_norm : Esr.map q ≤ (ffIdeleClassNorm (L := M) hF).toMonoidHom.range := by
    rw [range_ffIdeleClassNorm_biSup_eq_biInf hF (Finset.univ : Finset (Fin n)) E]
    exact le_iInf fun i ↦ le_iInf fun _ ↦
      powMulFiltrationIdele_le_range_ffIdeleClassNorm hF p (hu_mem i) (hα i)
  have hidx_norm : (ffIdeleClassNorm (L := M) hF).toMonoidHom.range.index = p ^ n := by
    rw [index_range_ffIdeleClassNorm_eq_finrank_of_isAbelian hF, hM_rank]
  have hidx_Esr : (Esr.map q).index = p ^ n := by
    rw [index_map_mk_powMulFiltrationIdele hF p hSne hsup r hinf, ← hpn]
  have hnorm_eq : (ffIdeleClassNorm (L := M) hF).toMonoidHom.range = Esr.map q := by
    have hmul := Subgroup.relIndex_mul_index hEsr_le_norm
    rw [hidx_norm, hidx_Esr] at hmul
    have hrel1 : (Esr.map q).relIndex (ffIdeleClassNorm (L := M) hF).toMonoidHom.range = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) (by linarith)
    exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hEsr_le_norm
  have hEsr_le_H : Esr ≤ H :=
    powMulFiltrationIdele_le_of_open_nhd hF p hH_pow hS₀S
      (fun P hP₀ ↦
        le_trans (le_trans (le_max_left _ _) (hr_ge P (hS₀S hP₀))) (Nat.le_succ _))
      hopen
  refine ⟨M, inferInstance, inferInstance, inferInstance,
    fun P hPT ↦ hM_unram P (Finset.disjoint_right.mp hST hPT), ?_⟩
  rw [hnorm_eq]
  exact Subgroup.map_mono hEsr_le_H

end ArtinSchreierCompositum

end TauCeti.FunctionField

end
