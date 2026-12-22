module

public import PaperLib.NumberTheory.Diophantine.PosExistentialUndecidability
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

import PaperLib.FieldTheory.IsAlgClosed.QuantifierElimination
import PaperLib.NumberTheory.Diophantine.Shlapentokh.ValuationDescent
import PaperLib.NumberTheory.Diophantine.Shlapentokh.IntegerDef

/-!
# Shlapentokh's $S$-Integer Definability Theorem and Number-Field Corollaries

This module proves unconditionally under standard Lean axioms Shlapentokh's theorem on the
parameter-free positive-existential definability of $\mathbb{Z}$ in rings of $S$-integers
$\mathcal{O}_{K,S}$ of number fields $K$ having at most one complex place
(`NumberField.InfinitePlace.nrComplexPlaces K ≤ 1`) and finite sets $S$ of non-archimedean places,
together with its undecidability corollaries, the base case `(K = ℚ, S = ∅)`, and an algebraically
closed sharpness obstruction:

1. **Shlapentokh's $S$-integer definability theorem**:
   `NumberField.shlapentokh_posExistDefinable_int_sInteger`, formalizing Shlapentokh (2007, Ch. 7,
   Theorem 7.3.1 / Corollary 7.3.3, and Ch. 4, Theorem 4.2.4) by combining
   `PaperLib.Shlapentokh.posExistDefinable₁_int_ringOfIntegers` with
   `PaperLib.Shlapentokh.posExistDefinable₁_int_sInteger_of_ringOfIntegers`.
2. **Number-field specializations and undecidability corollaries**: totally real and imaginary
   quadratic specializations (`NumberField.isTotallyReal_posExistDefinable_int_sInteger`,
   `NumberField.isTotallyComplex_finrank_two_posExistDefinable_int_sInteger`) and
   positive-existential, complete-theory, and linear equation–divisibility undecidability transfer
   (`NumberField.not_computablePred_posExistTheory_ring_sInteger`,
   `NumberField.isUndecidable_completeTheory_ring_sInteger`,
   `NumberField.not_computablePred_posExistTheory_addDvd_sInteger_of_sq`,
   `NumberField.isUndecidable_completeTheory_addDvd_sInteger_of_sq`,
   `NumberField.not_computablePred_linearDivTheory_sInteger_of_sq`,
   `NumberField.not_computablePred_isSolvable_linearDivSystem_sInteger_of_sq`).
3. **Direct base case and sharpness witness**: the base case `(K = ℚ, S = ∅)`
   (`NumberField.rat_empty_posExistDefinable_int_sInteger`) and the algebraically closed sharpness
   counterexample (`FirstOrder.Ring.not_posExistDefinable₁_int_of_isAlgClosed` and
   `FirstOrder.Ring.complex_not_posExistDefinable₁_int`).

## Main declarations

- `NumberField.shlapentokh_posExistDefinable_int_sInteger`.
- `NumberField.isTotallyReal_posExistDefinable_int_sInteger`,
  `NumberField.isTotallyComplex_finrank_two_posExistDefinable_int_sInteger`,
  `NumberField.not_computablePred_posExistTheory_ring_sInteger`,
  `NumberField.isUndecidable_completeTheory_ring_sInteger`,
  `NumberField.not_computablePred_posExistTheory_addDvd_sInteger_of_sq`,
  `NumberField.isUndecidable_completeTheory_addDvd_sInteger_of_sq`,
  `NumberField.not_computablePred_linearDivTheory_sInteger_of_sq`,
  `NumberField.not_computablePred_isSolvable_linearDivSystem_sInteger_of_sq`.
- `NumberField.rat_empty_posExistDefinable_int_sInteger`,
  `FirstOrder.Ring.not_posExistDefinable₁_int_of_isAlgClosed`,
  `FirstOrder.Ring.complex_not_posExistDefinable₁_int`.

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder FirstOrder.Language

/-! ### 1. Shlapentokh's $S$-Integer Definability Theorem and Corollaries -/

namespace NumberField

open IsDedekindDomain

/-- **Shlapentokh's $S$-Integer Definability Theorem** (Shlapentokh 2007, *Hilbert's Tenth Problem —
Diophantine Classes and Extensions to Global Fields*, New Mathematical Monographs **7**, Cambridge
University Press, Ch. 7, Theorem 7.3.1 / Corollary 7.3.3; see also Ch. 4, Theorem 4.2.4): for any
number field `K` with at most one pair of non-real complex embeddings
(`NumberField.InfinitePlace.nrComplexPlaces K ≤ 1`) and any finite set `S` of height-one prime
ideals of `𝓞 K`, the subring `Set.range (Int.cast : ℤ → S.integer K)` is parameter-free
positive-existentially definable in `(S.integer K, FirstOrder.Language.ring)` equipped with any
compatible ring structure. -/
theorem shlapentokh_posExistDefinable_int_sInteger
    {K : Type*} [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    (∅ : Set (S.integer K)).PosExistDefinable₁ FirstOrder.Language.ring
      (Set.range (Int.cast : ℤ → S.integer K)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (𝓞 K)
  exact PaperLib.Shlapentokh.posExistDefinable₁_int_sInteger_of_ringOfIntegers hS
    (PaperLib.Shlapentokh.posExistDefinable₁_int_ringOfIntegers hK)

/-- Specialization of `NumberField.shlapentokh_posExistDefinable_int_sInteger` to totally real
number fields (`IsTotallyReal K`). -/
theorem isTotallyReal_posExistDefinable_int_sInteger
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    (∅ : Set (S.integer K)).PosExistDefinable₁ FirstOrder.Language.ring
      (Set.range (Int.cast : ℤ → S.integer K)) :=
  shlapentokh_posExistDefinable_int_sInteger
    (by rw [IsTotallyReal.nrComplexPlaces_eq_zero]; exact Nat.zero_le 1) hS

/-- Specialization of `NumberField.shlapentokh_posExistDefinable_int_sInteger` to imaginary
quadratic fields (`IsTotallyComplex K` with `Module.finrank ℚ K = 2`). -/
theorem isTotallyComplex_finrank_two_posExistDefinable_int_sInteger
    {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    (hdeg : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    (∅ : Set (S.integer K)).PosExistDefinable₁ FirstOrder.Language.ring
      (Set.range (Int.cast : ℤ → S.integer K)) :=
  shlapentokh_posExistDefinable_int_sInteger
    (by rw [InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hdeg]) hS

/-- Undecidability of the positive-existential `Language.ring`-theory of `S.integer K` when
`nrComplexPlaces K ≤ 1` and `S` is finite. -/
theorem not_computablePred_posExistTheory_ring_sInteger
    (K : Type*) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    ¬ ComputablePred (theoryCodes Language.ring (Language.ring.posExistTheory (S.integer K))) :=
  FirstOrder.Ring.not_computablePred_posExistTheory_ring (S.integer K)
    (shlapentokh_posExistDefinable_int_sInteger hK hS)

/-- Undecidability of the complete `Language.ring`-theory of `S.integer K` when
`nrComplexPlaces K ≤ 1` and `S` is finite. -/
theorem isUndecidable_completeTheory_ring_sInteger
    (K : Type*) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    (Language.ring.completeTheory (S.integer K)).IsUndecidable :=
  FirstOrder.Ring.isUndecidable_completeTheory_ring (S.integer K)
    (shlapentokh_posExistDefinable_int_sInteger hK hS)

/-- If squaring is parameter-free positive-existentially definable in
`(S.integer K, Language.addDvd)` for a number field `K` with `nrComplexPlaces K ≤ 1` and finite
`S`, then `Language.addDvd.posExistTheory (S.integer K)` is not computable. -/
theorem not_computablePred_posExistTheory_addDvd_sInteger_of_sq
    (K : Type*) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hsq : (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | p.2 = p.1 ^ 2}) :
    ¬ ComputablePred
        (theoryCodes Language.addDvd (Language.addDvd.posExistTheory (S.integer K))) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (S.integer K)
  exact FirstOrder.AddDvd.not_computablePred_posExistTheory_addDvd_of_sq (S.integer K)
    (shlapentokh_posExistDefinable_int_sInteger hK hS) hsq

/-- Complete-theory undecidability companion to
`NumberField.not_computablePred_posExistTheory_addDvd_sInteger_of_sq`. -/
theorem isUndecidable_completeTheory_addDvd_sInteger_of_sq
    (K : Type*) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hsq : (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | p.2 = p.1 ^ 2}) :
    (Language.addDvd.completeTheory (S.integer K)).IsUndecidable :=
  Theory.isUndecidable_completeTheory_of_not_computablePred_posExistTheory Language.addDvd
    (S.integer K) (not_computablePred_posExistTheory_addDvd_sInteger_of_sq K hK hS hsq)

/-- Linear divisibility theory undecidability companion to
`NumberField.not_computablePred_posExistTheory_addDvd_sInteger_of_sq`. -/
theorem not_computablePred_linearDivTheory_sInteger_of_sq
    (K : Type*) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hsq : (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | p.2 = p.1 ^ 2}) :
    ¬ ComputablePred
        (theoryCodes Language.addDvd (FirstOrder.AddDvd.linearDivTheory (S.integer K))) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (S.integer K)
  exact FirstOrder.AddDvd.not_computablePred_linearDivTheory_of_sq (S.integer K)
    (shlapentokh_posExistDefinable_int_sInteger hK hS) hsq

/-- `LinearDivSystem.IsSolvable` undecidability companion to
`NumberField.not_computablePred_posExistTheory_addDvd_sInteger_of_sq`. -/
theorem not_computablePred_isSolvable_linearDivSystem_sInteger_of_sq
    (K : Type*) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hsq : (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | p.2 = p.1 ^ 2}) :
    ¬ ComputablePred (FirstOrder.AddDvd.LinearDivSystem.IsSolvable (S.integer K)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (S.integer K)
  exact FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable_of_sq (S.integer K)
    (shlapentokh_posExistDefinable_int_sInteger hK hS) hsq

/-! ### 2. Unconditional Base Case and Algebraically Closed Sharpness Witness -/

/-- **Unconditional base case (`K = ℚ`, `S = ∅`) under standard Lean axioms**: every element of
`(∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ` is an integer cast, so
`Set.range (Int.cast : ℤ → _)` equals `Set.univ` and is parameter-free positive-existentially
definable in `Language.ring`. -/
theorem rat_empty_posExistDefinable_int_sInteger :
    let _ := FirstOrder.Ring.compatibleRingOfRing
      ((∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)
    (∅ : Set ((∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)).PosExistDefinable₁
      FirstOrder.Language.ring
      (Set.range (Int.cast : ℤ →
        (∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) := by
  intro _
  have hrange : Set.range (Int.cast : ℤ → (∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) =
      Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    have hx_bot : (x : ℚ) ∈ (⊥ : Subalgebra (𝓞 ℚ) ℚ) := by
      rw [← IsDedekindDomain.integer_empty (R := 𝓞 ℚ) (K := ℚ)]
      exact x.property
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx_bot
    refine ⟨Rat.ringOfIntegersEquiv r, Subtype.ext ?_⟩
    have h1 : ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) =
        ((Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv r) : 𝓞 ℚ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_symm_apply_coe (Rat.ringOfIntegersEquiv r)).symm
    have h2 : (Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv r) : 𝓞 ℚ) = r :=
      Rat.ringOfIntegersEquiv.symm_apply_apply r
    rw [← hr]
    change ((Rat.ringOfIntegersEquiv r : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ r
    rw [h1, h2]
  rw [hrange]
  exact Set.posExistDefinable_univ.congr (by ext v; simp)

end NumberField

namespace FirstOrder.Ring

open Language BoundedFormula

private noncomputable def polyOfUnaryRingTerm {R : Type*} [CommRing R] :
    Language.ring.Term (Fin 1 ⊕ Fin 0) → Polynomial R
  | .var (.inl _) => Polynomial.X
  | .var (.inr j) => j.elim0
  | .func .zero _ => 0
  | .func .one _ => 1
  | .func .neg ts => -polyOfUnaryRingTerm (ts 0)
  | .func .add ts => polyOfUnaryRingTerm (ts 0) + polyOfUnaryRingTerm (ts 1)
  | .func .mul ts => polyOfUnaryRingTerm (ts 0) * polyOfUnaryRingTerm (ts 1)

private lemma eval_polyOfUnaryRingTerm {R : Type*} [CommRing R] [CompatibleRing R]
    (t : Language.ring.Term (Fin 1 ⊕ Fin 0)) (x : R) :
    (polyOfUnaryRingTerm t).eval x = t.realize (Sum.elim ![x] Fin.elim0) := by
  induction t with
  | var s =>
    rcases s with i | j
    · fin_cases i; simp [polyOfUnaryRingTerm]
    · exact j.elim0
  | func f ts ih =>
    cases f with
    | zero =>
      have hr : (Term.func (L := Language.ring) ringFunc.zero ts).realize
          (Sum.elim ![x] Fin.elim0) = 0 := CompatibleRing.funMap_zero _
      simp [polyOfUnaryRingTerm, hr]
    | one =>
      have hr : (Term.func (L := Language.ring) ringFunc.one ts).realize
          (Sum.elim ![x] Fin.elim0) = 1 := CompatibleRing.funMap_one _
      simp [polyOfUnaryRingTerm, hr]
    | neg =>
      have hr : (Term.func (L := Language.ring) ringFunc.neg ts).realize
          (Sum.elim ![x] Fin.elim0) = -((ts 0).realize (Sum.elim ![x] Fin.elim0)) :=
        CompatibleRing.funMap_neg _
      simp [polyOfUnaryRingTerm, hr, ih 0]
    | add =>
      have hr : (Term.func (L := Language.ring) ringFunc.add ts).realize
          (Sum.elim ![x] Fin.elim0) =
          (ts 0).realize (Sum.elim ![x] Fin.elim0) +
            (ts 1).realize (Sum.elim ![x] Fin.elim0) :=
        CompatibleRing.funMap_add _
      simp [polyOfUnaryRingTerm, hr, ih 0, ih 1]
    | mul =>
      have hr : (Term.func (L := Language.ring) ringFunc.mul ts).realize
          (Sum.elim ![x] Fin.elim0) =
          (ts 0).realize (Sum.elim ![x] Fin.elim0) *
            (ts 1).realize (Sum.elim ![x] Fin.elim0) :=
        CompatibleRing.funMap_mul _
      simp [polyOfUnaryRingTerm, hr, ih 0, ih 1]

private lemma finite_or_cofinite_compl {K : Type*} {A : Set K}
    (hA : A.Finite ∨ Aᶜ.Finite) : Aᶜ.Finite ∨ (Aᶜ)ᶜ.Finite := by
  rw [compl_compl]; exact hA.symm

private lemma finite_or_cofinite_union {K : Type*} {A B : Set K}
    (hA : A.Finite ∨ Aᶜ.Finite) (hB : B.Finite ∨ Bᶜ.Finite) :
    (A ∪ B).Finite ∨ (A ∪ B)ᶜ.Finite := by
  rcases hA with hAf | hAc
  · rcases hB with hBf | hBc
    · exact Or.inl (hAf.union hBf)
    · right; rw [Set.compl_union]; exact hBc.subset Set.inter_subset_right
  · right; rw [Set.compl_union]; exact hAc.subset Set.inter_subset_left

private lemma finite_or_cofinite_of_isQF {K : Type*} [Field K] [CompatibleRing K]
    {ψ : Language.ring.BoundedFormula (Fin 1) 0} (hψ : ψ.IsQF) :
    let S : Set K := {x : K | ψ.Realize ![x] default}
    S.Finite ∨ Sᶜ.Finite := by
  classical
  have hdef : ∀ x : K, (Sum.elim ![x] (default : Fin 0 → K)) = Sum.elim ![x] Fin.elim0 := fun x ↦
    funext fun s ↦ match s with | .inl _ => rfl | .inr j => j.elim0
  induction hψ with
  | falsum =>
    left
    have he : {x : K | (⊥ : Language.ring.BoundedFormula (Fin 1) 0).Realize ![x] default} =
        ∅ := by
      ext x; simp
    change ({x : K | (⊥ : Language.ring.BoundedFormula (Fin 1) 0).Realize ![x] default}).Finite
    rw [he]; exact Set.finite_empty
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      let p : Polynomial K := polyOfUnaryRingTerm t₁ - polyOfUnaryRingTerm t₂
      have hS_eq : {x : K | (t₁ =' t₂).Realize ![x] default} = {x : K | p.eval x = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, BoundedFormula.realize_bdEqual, hdef,
          ← eval_polyOfUnaryRingTerm, Polynomial.eval_sub, sub_eq_zero, p]
      change ({x : K | (t₁ =' t₂).Realize ![x] default}).Finite ∨
        ({x : K | (t₁ =' t₂).Realize ![x] default})ᶜ.Finite
      rw [hS_eq]
      by_cases hp : p = 0
      · right
        have hSc : ({x : K | p.eval x = 0})ᶜ = ∅ := by ext x; simp [hp]
        rw [hSc]; exact Set.finite_empty
      · left
        refine p.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
        rw [Set.mem_ofPred_eq] at hx
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx))
    | rel r _ => exact r.elim
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    have heq : {x : K | (φ₁ ⟹ φ₂).Realize ![x] default} =
        ({x : K | φ₁.Realize ![x] default})ᶜ ∪ {x : K | φ₂.Realize ![x] default} := by
      ext x; simp [BoundedFormula.realize_imp, imp_iff_not_or]
    change ({x : K | (φ₁ ⟹ φ₂).Realize ![x] default}).Finite ∨
      ({x : K | (φ₁ ⟹ φ₂).Realize ![x] default})ᶜ.Finite
    rw [heq]
    exact finite_or_cofinite_union (finite_or_cofinite_compl ih₁) ih₂

/-- **Hypothesis-sharpness counterexample (`IsAlgClosed`, characteristic zero) under standard Lean
axioms**: over any algebraically closed field `K` of characteristic zero equipped with a compatible
`Language.ring`-structure, quantifier elimination implies every definable subset of `K` is finite
or cofinite, so `Set.range (Int.cast : ℤ → K)` is not positive-existentially definable (or even
first-order definable) in `(K, Language.ring)`. This demonstrates that the `[NumberField K]`
hypothesis in Shlapentokh's theorem cannot be dropped to arbitrary characteristic-zero algebraic
extensions such as `AlgebraicClosure ℚ` or `ℂ`. -/
theorem not_posExistDefinable₁_int_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [CompatibleRing K] :
    ¬ (∅ : Set K).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → K)) := by
  intro hZ
  obtain ⟨φ, _, hφ_set⟩ := Set.empty_posExistDefinable₁_iff.mp hZ
  have hQE := Structure.hasQuantifierElimination_iff.mp (IsAlgClosed.hasQuantifierElimination K)
  obtain ⟨ψ, hψ_qf, hψ_iff⟩ := hQE (Fin 1) 0 φ
  have hS_eq : Set.range (Int.cast : ℤ → K) = {x : K | ψ.Realize ![x] default} := by
    ext x
    exact (hφ_set x).trans (hψ_iff ![x] default)
  have hfc := finite_or_cofinite_of_isQF (K := K) hψ_qf
  rw [← hS_eq] at hfc
  rcases hfc with hfin | hcofin
  · exact (Set.infinite_range_of_injective (Int.cast_injective (α := K))) hfin
  · let f : ℕ → K := fun n ↦ ((n + 2 : ℕ) : K)⁻¹
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hcast : ((a + 2 : ℕ) : K) = ((b + 2 : ℕ) : K) := inv_injective hab
      exact Nat.add_right_cancel (Nat.cast_injective hcast)
    have hf_range : Set.range f ⊆ (Set.range (Int.cast : ℤ → K))ᶜ := by
      rintro _ ⟨n, rfl⟩ ⟨z, hz⟩
      have hne : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : (((((n + 2 : ℕ) : ℤ) * z : ℤ) : K)) = ((1 : ℤ) : K) := by
        calc (((((n + 2 : ℕ) : ℤ) * z : ℤ) : K))
            = ((n + 2 : ℕ) : K) * (z : K) := by push_cast; rfl
          _ = ((n + 2 : ℕ) : K) * f n := by rw [hz]
          _ = 1 := mul_inv_cancel₀ hne
          _ = ((1 : ℤ) : K) := by norm_num
      have hz1 : ((n + 2 : ℕ) : ℤ) * z = 1 := Int.cast_injective hmul
      have hdvd : ((n + 2 : ℕ) : ℤ) ∣ 1 := ⟨z, hz1.symm⟩
      have hle : (n + 2 : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
      omega
    exact (Set.infinite_range_of_injective hf_inj).mono hf_range hcofin

/-- Concrete complex-field sharpness instance under standard Lean axioms: `ℤ` is not
positive-existentially definable in `(ℂ, Language.ring)`. -/
theorem complex_not_posExistDefinable₁_int :
    let _ := compatibleRingOfRing ℂ
    ¬ (∅ : Set ℂ).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → ℂ)) := by
  intro _
  exact not_posExistDefinable₁_int_of_isAlgClosed ℂ

end FirstOrder.Ring

end
