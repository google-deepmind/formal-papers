/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.RegularChainGroup
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Circuit Assignings, Homogeneous Chains, and Kochol's Assigning Polynomial

Develops the theory (under standard Lean axioms) of `ℤ/2ℤ`-valued circuit assignings on matroids
(`Matroid.CircuitAssigning`), compatibility indicators (`Matroid.compatIndicator`), deletion and
contraction assignings (`Matroid.deleteElemAssigning`, `Matroid.contractElemAssigning`),
homogeneous assignings on regular chain groups (`Matroid.homCircuitAssigning`,
`Matroid.IsHomogeneousAssigning`), proper `(N, ψ)`-chains (`Matroid.properHomChainSet`,
`Matroid.IsProperAssigning`), and Kochol's `α`-assigning polynomial (`Matroid.assigningPoly`)
  with its enumeration, deletion--contraction, degree, and properness theorems.

## Main declarations

- Circuit assignings and minors: `Matroid.CircuitAssigning`, `Matroid.compatIndicator`,
  `Matroid.deleteElemAssigning`, `Matroid.contractElemAssigning`.
- Homogeneous and proper assignings: `Matroid.homCircuitAssigning`,
  `Matroid.IsHomogeneousAssigning`, `Matroid.IsHomogeneousAssigning.of_hom`,
  `Matroid.IsHomogeneousAssigning.deleteElem`, `Matroid.IsHomogeneousAssigning.contractElem`,
  `Matroid.properHomChainSet`, `Matroid.IsProperAssigning`.
- Assigning polynomial and Kochol's Theorems 1 & 3: `Matroid.assigningPoly`,
  `Matroid.assigningPoly_zero_eq_charPoly`,
  `Matroid.assigningPoly_eval_eq_ncard_properHomChainSet`, `Matroid.assigningPoly_emptyOn`,
  `Matroid.IsColoop.assigningPoly_eq`, `Matroid.IsLoop.assigningPoly_eq`,
  `Matroid.IsHomogeneousAssigning.assigningPoly_eq_delete_sub_contract`,
  `Matroid.IsProperAssigning.natDegree_assigningPoly`,
  `Matroid.IsProperAssigning.leadingCoeff_assigningPoly`,
  `Matroid.IsProperAssigning.exists_nonempty_properHomChainSet`,
  `Matroid.assigningPoly_eq_zero_of_not_isProperAssigning`,
  `Matroid.properHomChainSet_eq_empty_of_not_isProperAssigning`.

## References

* Houshan Fu, *Polynomials counting group colorings in graphs*, arXiv:2409.12404 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe u

open Set Function

namespace Matroid

/-! ### 1. Circuit Assignings, Compatibility Indicator, and Minor Assignings -/

section CircuitAssigning

variable {α : Type u} {M : Matroid α} {e : α} {X Y : Set α}

/-- A `ℤ/2ℤ`-valued circuit assigning on a matroid `M : Matroid α`. -/
abbrev CircuitAssigning (M : Matroid α) : Type u :=
  {C : Set α // M.IsCircuit C} → Fin 2

/-- Compatibility indicator of a subset `X : Set α` with respect to a circuit assigning `α₀`:
equals `1` if `α₀ C = 0` for every circuit `C ⊆ X`, and `0` otherwise. -/
noncomputable def compatIndicator (M : Matroid α) (α₀ : CircuitAssigning M)
    (X : Set α) : ℤ := by
  classical
  exact if (∀ C : {C : Set α // M.IsCircuit C}, C.val ⊆ X → α₀ C = 0) then 1 else 0

/-- Unfolded definition of `Matroid.compatIndicator`. -/
theorem compatIndicator_def (M : Matroid α) (α₀ : CircuitAssigning M) (X : Set α) :
    compatIndicator M α₀ X =
      @ite ℤ (∀ C : {C : Set α // M.IsCircuit C}, C.val ⊆ X → α₀ C = 0)
        (Classical.propDecidable _) 1 0 := by rfl

/-- Characterization of `compatIndicator M α₀ X = 1`. -/
@[simp]
theorem compatIndicator_eq_one_iff (M : Matroid α) (α₀ : CircuitAssigning M) (X : Set α) :
    compatIndicator M α₀ X = 1 ↔ ∀ C : {C : Set α // M.IsCircuit C}, C.val ⊆ X → α₀ C = 0 := by
  classical
  rw [compatIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of `compatIndicator M α₀ X = 0`. -/
@[simp]
theorem compatIndicator_eq_zero_iff (M : Matroid α) (α₀ : CircuitAssigning M) (X : Set α) :
    compatIndicator M α₀ X = 0 ↔ ∃ C : {C : Set α // M.IsCircuit C}, C.val ⊆ X ∧ α₀ C ≠ 0 := by
  classical
  rw [compatIndicator_def]; split_ifs with h
  · exact iff_of_false one_ne_zero fun ⟨C, hCX, hne⟩ ↦ hne (h C hCX)
  · exact iff_of_true rfl (by push Not at h; exact h)

/-- Every value of `compatIndicator` lies in `{0, 1}`. -/
theorem compatIndicator_eq_zero_or_one (M : Matroid α) (α₀ : CircuitAssigning M) (X : Set α) :
    compatIndicator M α₀ X = 0 ∨ compatIndicator M α₀ X = 1 := by
  classical
  rw [compatIndicator_def]; split_ifs <;> simp

/-- For the zero assigning `0`, `compatIndicator M 0 X` is identically `1`. -/
@[simp]
theorem compatIndicator_zero (M : Matroid α) (X : Set α) : compatIndicator M 0 X = 1 :=
  (compatIndicator_eq_one_iff M 0 X).mpr fun _ _ ↦ rfl

/-- On the empty set, `compatIndicator M α₀ ∅` is always `1`. -/
@[simp]
theorem compatIndicator_empty (M : Matroid α) (α₀ : CircuitAssigning M) :
    compatIndicator M α₀ ∅ = 1 :=
  (compatIndicator_eq_one_iff M α₀ ∅).mpr fun ⟨_, hC⟩ hsub ↦
    (hC.nonempty.ne_empty (subset_empty_iff.mp hsub)).elim

/-- Downward monotonicity of `compatIndicator = 1`. -/
theorem compatIndicator_eq_one_of_subset {α₀ : CircuitAssigning M} (hXY : X ⊆ Y)
    (hY : compatIndicator M α₀ Y = 1) : compatIndicator M α₀ X = 1 :=
  (compatIndicator_eq_one_iff M α₀ X).mpr fun C hCX ↦
    (compatIndicator_eq_one_iff M α₀ Y).mp hY C (hCX.trans hXY)

/-- Restriction of a circuit assigning `α₀` on `M` to the deletion `M ＼ {e}`. -/
def deleteElemAssigning (M : Matroid α) (e : α) (α₀ : CircuitAssigning M) :
    CircuitAssigning (M ＼ {e}) :=
  fun C ↦ α₀ ⟨C.val, C.property.of_delete⟩

/-- Unfolded definition of `Matroid.deleteElemAssigning`. -/
theorem deleteElemAssigning_def (M : Matroid α) (e : α) (α₀ : CircuitAssigning M) :
    deleteElemAssigning M e α₀ = fun C ↦ α₀ ⟨C.val, C.property.of_delete⟩ := by rfl

/-- Evaluation of `deleteElemAssigning` on a circuit of `M ＼ {e}`. -/
@[simp]
theorem deleteElemAssigning_apply (M : Matroid α) (e : α) (α₀ : CircuitAssigning M)
    (C : {C : Set α // (M ＼ {e}).IsCircuit C}) :
    deleteElemAssigning M e α₀ C = α₀ ⟨C.val, C.property.of_delete⟩ := by rfl

private lemma isCircuit_insert_of_contractElem_not_isCircuit
    {C : Set α} (hC : (M ／ {e}).IsCircuit C) (hnot : ¬ M.IsCircuit C) :
    M.IsCircuit (insert e C) := by
  obtain ⟨C', hC', hCC', hC'ss⟩ := hC.exists_subset_isCircuit_of_contract
  have heC : e ∉ C := fun he ↦ (hC.subset_ground he).2 rfl
  have heC' : e ∈ C' := by
    by_contra he
    exact hnot ((Subset.antisymm (fun x hx ↦ (hC'ss hx).elim id
      fun hxe ↦ (he (hxe ▸ hx)).elim) hCC') ▸ hC')
  exact (Subset.antisymm (fun x hx ↦ (hC'ss hx).elim (fun h ↦ mem_insert_of_mem e h)
    fun hxe ↦ hxe ▸ mem_insert e C) (insert_subset heC' hCC')) ▸ hC'

/-- Induced circuit assigning on the contraction `M ／ {e}`: a circuit `C` of `M ／ {e}` receives
`α₀ ⟨C, h⟩` if `C` is already a circuit of `M`, and `α₀ ⟨insert e C, ...⟩` otherwise. -/
noncomputable def contractElemAssigning (M : Matroid α) (e : α) (α₀ : CircuitAssigning M) :
    CircuitAssigning (M ／ {e}) := by
  classical
  exact fun C ↦ if h : M.IsCircuit C.val then α₀ ⟨C.val, h⟩
    else α₀ ⟨insert e C.val, isCircuit_insert_of_contractElem_not_isCircuit C.property h⟩

/-- Unfolded definition of `Matroid.contractElemAssigning`. -/
theorem contractElemAssigning_def (M : Matroid α) (e : α) (α₀ : CircuitAssigning M)
    (C : {C : Set α // (M ／ {e}).IsCircuit C}) :
    contractElemAssigning M e α₀ C =
      @dite (Fin 2) (M.IsCircuit C.val) (Classical.propDecidable _)
        (fun h ↦ α₀ ⟨C.val, h⟩)
        (fun h ↦ α₀ ⟨insert e C.val, by
          obtain ⟨C', hC', hCC', hC'ss⟩ := C.property.exists_subset_isCircuit_of_contract
          have heC' : e ∈ C' := by
            by_contra he
            exact h ((Subset.antisymm (fun x hx ↦ (hC'ss hx).elim id
              fun hxe ↦ (he (hxe ▸ hx)).elim) hCC') ▸ hC')
          exact (Subset.antisymm (fun x hx ↦ (hC'ss hx).elim (fun hxC ↦ mem_insert_of_mem e hxC)
            fun hxe ↦ hxe ▸ mem_insert e C.val) (insert_subset heC' hCC')) ▸ hC'⟩) := by
  rfl

/-- Evaluation of `contractElemAssigning` when `C` is a circuit of `M`. -/
@[simp]
theorem contractElemAssigning_of_isCircuit (M : Matroid α) (e : α) (α₀ : CircuitAssigning M)
    {C : {C : Set α // (M ／ {e}).IsCircuit C}} (h : M.IsCircuit C.val) :
    contractElemAssigning M e α₀ C = α₀ ⟨C.val, h⟩ := by
  classical
  rw [contractElemAssigning_def]; split_ifs; rfl

/-- Evaluation of `contractElemAssigning` when `insert e C` is a circuit of `M`. -/
@[simp]
theorem contractElemAssigning_of_insert_isCircuit (M : Matroid α) (e : α)
    (α₀ : CircuitAssigning M) {C : {C : Set α // (M ／ {e}).IsCircuit C}}
    (h : M.IsCircuit (insert e C.val)) :
    contractElemAssigning M e α₀ C = α₀ ⟨insert e C.val, h⟩ := by
  classical
  have hnot : ¬ M.IsCircuit C.val := fun hC ↦ (C.property.subset_ground
    (hC.eq_of_subset_isCircuit h (subset_insert e C.val) ▸ mem_insert e C.val)).2 rfl
  rw [contractElemAssigning_def]; split_ifs; rfl

/-- Compatibility indicator on `S ⊆ M.E \ {e}` agrees between `M` and `M ＼ {e}`. -/
theorem compatIndicator_deleteElem_eq (M : Matroid α) (e : α) (α₀ : CircuitAssigning M)
    {S : Set α} (hSe : e ∉ S) :
    compatIndicator (M ＼ {e}) (deleteElemAssigning M e α₀) S = compatIndicator M α₀ S := by
  rw [eq_comm]; rcases compatIndicator_eq_zero_or_one M α₀ S with h0 | h1
  · rw [h0, eq_comm, compatIndicator_eq_zero_iff]
    obtain ⟨⟨C, hC⟩, hCS, hne⟩ := (compatIndicator_eq_zero_iff M α₀ S).mp h0
    exact ⟨⟨C, delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr fun h ↦ hSe (hCS h)⟩⟩,
      hCS, hne⟩
  · rw [h1, eq_comm, compatIndicator_eq_one_iff]
    exact fun ⟨C, hC⟩ hCS ↦ (compatIndicator_eq_one_iff M α₀ S).mp h1 ⟨C, hC.of_delete⟩ hCS

end CircuitAssigning

/-! ### 2. Homogeneous Assignings, Proper Chains, and Minor Permanence -/

section HomogeneousAndProper

variable {α : Type u}

private lemma isCircuit_cast {M₁ M₂ : Matroid α} (hM : M₁ = M₂) {C : Set α}
    (hC : M₂.IsCircuit C) : M₁.IsCircuit C := hM ▸ hC

private lemma not_isLoop_cast {M₁ M₂ : Matroid α} (hM : M₁ = M₂) {e : α}
    (hl : ¬ M₂.IsLoop e) : ¬ M₁.IsLoop e := hM ▸ hl

private lemma prim_mem {N : AddSubgroup (α → ℤ)} {c : α → ℤ} (hc : IsPrimitiveChain N c) :
    c ∈ N := (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp hc).1).1

private lemma prim_ne {N : AddSubgroup (α → ℤ)} {c : α → ℤ} (hc : IsPrimitiveChain N c) :
    c ≠ 0 := (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp hc).1).2.1

/-- The homogeneous circuit assigning on `chainGroupMatroid E N` induced by an additive group
homomorphism `ψ : N →+ A`: for a circuit `C`, pick any primitive chain `c ∈ N` with support `C`
and assign `0` if `ψ ⟨c, _⟩ = 0` and `1` otherwise. -/
noncomputable def homCircuitAssigning {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (ψ : N →+ A) : CircuitAssigning (chainGroupMatroid E N) := by
  classical
  exact fun C ↦
    let hex := (hN.chainGroupMatroid_isCircuit_iff hE C.val).mp C.property
    if ψ ⟨Classical.choose hex, prim_mem (Classical.choose_spec hex).1⟩ = 0 then 0 else 1

/-- Unfolded definition of `Matroid.homCircuitAssigning`. -/
theorem homCircuitAssigning_def {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (ψ : N →+ A) (C : {C : Set α // (chainGroupMatroid E N).IsCircuit C}) :
    homCircuitAssigning hN hE ψ C =
      @ite (Fin 2)
        (ψ ⟨Classical.choose ((hN.chainGroupMatroid_isCircuit_iff hE C.val).mp C.property),
          (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp
            (Classical.choose_spec
                ((hN.chainGroupMatroid_isCircuit_iff hE C.val).mp C.property)).1).1).1⟩
          = 0)
        (Classical.propDecidable _) 0 1 := by rfl

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma fin2_eq_iff_eq_zero {x y : Fin 2} : x = y ↔ (x = 0 ↔ y = 0) := by
  fin_cases x <;> fin_cases y <;> simp

/-- Sign-independence of `homCircuitAssigning`: `homCircuitAssigning hN hE ψ C = 0` holds if and
only if `ψ` vanishes on any primitive chain `c ∈ N` having support `C`. -/
theorem homCircuitAssigning_eq_zero_iff {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (ψ : N →+ A) (C : {C : Set α // (chainGroupMatroid E N).IsCircuit C})
    {c : α → ℤ} (hc : IsPrimitiveChain N c) (hsupp : Function.support c = C.val) :
    homCircuitAssigning hN hE ψ C = 0 ↔
      ψ ⟨c, (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp hc).1).1⟩ = 0 := by
  classical
  let hex := (hN.chainGroupMatroid_isCircuit_iff hE C.val).mp C.property
  let c₀ := Classical.choose hex
  have hc₀ := Classical.choose_spec hex
  have hvan : ψ ⟨c₀, prim_mem hc₀.1⟩ = 0 ↔ ψ ⟨c, prim_mem hc⟩ = 0 := by
    rcases hN.eq_or_eq_neg_of_isPrimitiveChain_of_support_eq hc₀.1 hc (hc₀.2.trans hsupp.symm)
      with heq | hneg
    · rw [show (⟨c₀, prim_mem hc₀.1⟩ : N) = ⟨c, prim_mem hc⟩ from Subtype.ext heq]
    · rw [show (⟨c₀, prim_mem hc₀.1⟩ : N) = -⟨c, prim_mem hc⟩ from Subtype.ext hneg,
        map_neg, neg_eq_zero]
  rw [homCircuitAssigning_def]; split_ifs with h0
  · simp [hvan.mp h0]
  · simp [hvan.not.mp h0]

/-- Characterization of `homCircuitAssigning hN hE ψ C = 1`. -/
theorem homCircuitAssigning_eq_one_iff {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (ψ : N →+ A) (C : {C : Set α // (chainGroupMatroid E N).IsCircuit C})
    {c : α → ℤ} (hc : IsPrimitiveChain N c) (hsupp : Function.support c = C.val) :
    homCircuitAssigning hN hE ψ C = 1 ↔
      ψ ⟨c, (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp hc).1).1⟩ ≠ 0 := by
  have h0 := homCircuitAssigning_eq_zero_iff hN hE ψ C hc hsupp
  rcases fin2_eq_zero_or_one (homCircuitAssigning hN hE ψ C) with h | h <;> rw [h] at h0 ⊢
  · exact ⟨fun h10 ↦ absurd h10 zero_ne_one, fun hne ↦ (hne (h0.mp rfl)).elim⟩
  · exact ⟨fun _ h00 ↦ one_ne_zero (h0.mpr h00), fun _ ↦ rfl⟩

/-- The zero homomorphism induces the zero circuit assigning. -/
@[simp]
theorem homCircuitAssigning_zero {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) (A : Type*) [AddCommGroup A] :
    homCircuitAssigning hN hE (0 : N →+ A) = 0 := by
  funext C; obtain ⟨c, hc, hsupp⟩ := (hN.chainGroupMatroid_isCircuit_iff hE C.val).mp C.property
  rw [Pi.zero_apply, homCircuitAssigning_eq_zero_iff hN hE (0 : N →+ A) C hc hsupp]; rfl

/-- A circuit assigning `α₀` on `M : Matroid α` is *homogeneous* if `M` is realized by a finite
regular chain group `(M.E, N)` and `α₀` agrees with `homCircuitAssigning` for some homomorphism
`ψ : N →+ A` into a finite additive abelian group `A : Type u`. -/
def IsHomogeneousAssigning (M : Matroid α) (α₀ : CircuitAssigning M) : Prop :=
  ∃ (N : AddSubgroup (α → ℤ)) (hN : IsRegularChainGroup M.E N) (hE : M.E.Finite)
    (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (ψ : N →+ A)
    (hM : chainGroupMatroid M.E N = M),
    ∀ C : {C : Set α // M.IsCircuit C},
      homCircuitAssigning hN hE ψ ⟨C.val, (congr_arg (fun K : Matroid α ↦ K.IsCircuit C.val) hM).mpr
        C.property⟩ = α₀ C

/-- Unfolded definition of `Matroid.IsHomogeneousAssigning`. -/
theorem isHomogeneousAssigning_def (M : Matroid α) (α₀ : CircuitAssigning M) :
    IsHomogeneousAssigning M α₀ =
      (∃ (N : AddSubgroup (α → ℤ)) (hN : IsRegularChainGroup M.E N) (hE : M.E.Finite)
        (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (ψ : N →+ A)
        (hM : chainGroupMatroid M.E N = M),
        ∀ C : {C : Set α // M.IsCircuit C},
          homCircuitAssigning hN hE ψ
            ⟨C.val, (congr_arg (fun K : Matroid α ↦ K.IsCircuit C.val) hM).mpr C.property⟩ =
                α₀ C) := by
  rfl

/-- Characterization of `Matroid.IsHomogeneousAssigning`. -/
theorem isHomogeneousAssigning_iff {M : Matroid α} {α₀ : CircuitAssigning M} :
    IsHomogeneousAssigning M α₀ ↔
      ∃ (N : AddSubgroup (α → ℤ)) (hN : IsRegularChainGroup M.E N) (hE : M.E.Finite)
        (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (ψ : N →+ A)
        (hM : chainGroupMatroid M.E N = M),
        ∀ C : {C : Set α // M.IsCircuit C},
          homCircuitAssigning hN hE ψ
            ⟨C.val, (congr_arg (fun K : Matroid α ↦ K.IsCircuit C.val) hM).mpr C.property⟩ =
                α₀ C := Iff.rfl

/-- Universe-polymorphic constructor for `IsHomogeneousAssigning` from any finite additive abelian
group `A : Type*` and homomorphism `ψ : N →+ A`, quotienting through `N ⧸ ψ.ker : Type u`. -/
theorem IsHomogeneousAssigning.of_hom_eq {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A] [Finite A]
    (ψ : N →+ A) {M : Matroid α} (hM : chainGroupMatroid E N = M) {α₀ : CircuitAssigning M}
    (hα : ∀ C : {C : Set α // M.IsCircuit C},
      homCircuitAssigning hN hE ψ
        ⟨C.val, (congr_arg (fun K : Matroid α ↦ K.IsCircuit C.val) hM).mpr C.property⟩ = α₀ C) :
    IsHomogeneousAssigning M α₀ := by
  obtain rfl : E = M.E := by rw [← hM, chainGroupMatroid_ground]
  let A' : Type u := N ⧸ ψ.ker
  let _ : Finite A' :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange ψ).symm.toEquiv
  let φ : N →+ A' := QuotientAddGroup.mk' ψ.ker
  refine ⟨N, hN, hE, A', inferInstance, inferInstance, φ, hM, fun C ↦ ?_⟩
  have hC' := isCircuit_cast hM C.property
  rw [← hα C, fin2_eq_iff_eq_zero]
  obtain ⟨c, hc, hsupp⟩ := (hN.chainGroupMatroid_isCircuit_iff hE C.val).mp hC'
  rw [homCircuitAssigning_eq_zero_iff hN hE φ ⟨C.val, hC'⟩ hc hsupp,
    homCircuitAssigning_eq_zero_iff hN hE ψ ⟨C.val, hC'⟩ hc hsupp,
    ← AddMonoidHom.mem_ker (f := φ), QuotientAddGroup.ker_mk', AddMonoidHom.mem_ker]

/-- Every `homCircuitAssigning` induced by a finite additive abelian group `A : Type*` in any
universe is homogeneous. -/
theorem IsHomogeneousAssigning.of_hom {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A] [Finite A]
    (ψ : N →+ A) :
    IsHomogeneousAssigning (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ) :=
  IsHomogeneousAssigning.of_hom_eq hN hE ψ rfl fun _ ↦ rfl

/-- The zero circuit assigning on the matroid of a finite regular chain group is homogeneous. -/
theorem IsRegularChainGroup.isHomogeneousAssigning_zero {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) :
    IsHomogeneousAssigning (chainGroupMatroid E N) 0 := by
  rw [← homCircuitAssigning_zero hN hE (ZMod 1)]
  exact IsHomogeneousAssigning.of_hom hN hE (0 : N →+ ZMod 1)

/-- If `M` is realized by a finite regular chain group `N`, the zero assigning on `M` is
homogeneous. -/
theorem IsHomogeneousAssigning.zero_of_isRegularChainGroup {M : Matroid α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup M.E N) (hE : M.E.Finite)
    (hM : chainGroupMatroid M.E N = M) : IsHomogeneousAssigning M 0 :=
  IsHomogeneousAssigning.of_hom_eq hN hE (0 : N →+ ZMod 1) hM fun _ ↦ by
    rw [homCircuitAssigning_zero]; rfl

private lemma isPrimitiveChain_of_isCircuit {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) {C : Set α} (hC : (chainGroupMatroid E N).IsCircuit C)
    {c : α → ℤ} (hcN : c ∈ N) (hne : c ≠ 0) (hsupp : Function.support c = C)
    (hsign : ∀ x, c x = 0 ∨ c x = 1 ∨ c x = -1) : IsPrimitiveChain N c := by
  rw [isPrimitiveChain_iff, isElementaryChain_iff]
  refine ⟨⟨hcN, hne, fun g hgN hgne hgc ↦ ?_⟩, hsign⟩
  have hdep : (chainGroupMatroid E N).Dep (Function.support g) := by
    rw [dep_iff, chainGroupMatroid_ground, chainGroupMatroid_indep_iff hN]
    exact ⟨fun hI ↦ hgne (hI.2 g hgN Subset.rfl), hN.support_subset hgN⟩
  exact hsupp.symm ▸ hC.eq_of_dep_subset hdep (hsupp ▸ hgc)

private lemma isHomogeneousAssigning_congr {M₁ M₂ : Matroid α} (hM : M₁ = M₂)
    {α₁ : CircuitAssigning M₁} {α₂ : CircuitAssigning M₂}
    (hα : ∀ C : {C : Set α // M₂.IsCircuit C}, α₁ ⟨C.val, isCircuit_cast hM C.property⟩ = α₂ C) :
    IsHomogeneousAssigning M₁ α₁ → IsHomogeneousAssigning M₂ α₂ := by
  subst hM; intro h; convert h using 1; exact (funext hα).symm

private noncomputable def contractElemChainGroupEquiv {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (e : α) (heNL : ¬ (chainGroupMatroid E N).IsLoop e) :
    N ≃+ contractElemChainGroup E N e :=
  let toHom : N →+ contractElemChainGroup E N e :=
    { toFun := fun f ↦ ⟨(E \ {e}).indicator f.val,
        (mem_contractElemChainGroup_iff E N e _).mpr ⟨f.val, f.property, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun f g ↦ Subtype.ext <| funext fun x ↦ by
        by_cases hx : x ∈ E \ {e} <;> simp [hx] }
  AddEquiv.ofBijective toHom
    ⟨fun f₁ f₂ h ↦ by
      have hsupp : Function.support (f₁.val - f₂.val) ⊆ {e} := fun x hx ↦ by
        by_contra hxe
        have hxE : x ∈ E \ {e} := ⟨hN.support_subset (N.sub_mem f₁.property f₂.property) hx, hxe⟩
        have hx0 := congr_fun (congr_arg Subtype.val h) x
        simp only [toHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Set.indicator_of_mem hxE] at hx0
        exact hx (sub_eq_zero.mpr hx0)
      by_cases heE : e ∈ E
      · have heNL' : (chainGroupMatroid E N).IsNonloop e :=
          isNonloop_of_not_isLoop (by simpa [chainGroupMatroid_ground] using heE) heNL
        exact Subtype.ext <| sub_eq_zero.mp <|
          ((chainGroupMatroid_indep_iff hN {e}).mp heNL'.indep).2 _
              (N.sub_mem f₁.property f₂.property) hsupp
      · exact Subtype.ext <| sub_eq_zero.mp <| funext fun x ↦ Function.notMem_support.mp fun hx ↦
          heE (hsupp hx ▸ hN.support_subset (N.sub_mem f₁.property f₂.property) hx),
    fun g ↦ by
      obtain ⟨f, hf, hgf⟩ := (mem_contractElemChainGroup_iff E N e g.val).mp g.property
      exact ⟨⟨f, hf⟩, Subtype.ext hgf.symm⟩⟩

private lemma contractElemChainGroupEquiv_apply {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (e : α) (heNL : ¬ (chainGroupMatroid E N).IsLoop e) (f : N) :
    (contractElemChainGroupEquiv hN e heNL f).val = (E \ {e}).indicator f.val := rfl

private lemma support_sdiff_indicator_eq {E : Set α} {e : α} {f : α → ℤ}
    (hfE : Function.support f ⊆ E) :
    Function.support ((E \ {e}).indicator f) = Function.support f \ {e} := by
  ext x; rw [Function.mem_support, mem_sdiff, Function.mem_support, mem_singleton_iff]
  by_cases hxe : x = e
  · subst hxe; simp
  · by_cases hxE : x ∈ E
    · simp [Set.indicator_of_mem (s := E \ {e}) ⟨hxE, hxe⟩ f, hxe]
    · simp [Function.notMem_support.mp fun hs ↦ hxE (hfE hs), hxe,
        Set.indicator_of_notMem (s := E \ {e}) (fun h ↦ hxE h.1) f]

/-- Element deletion preserves homogeneity of a circuit assigning. -/
theorem IsHomogeneousAssigning.deleteElem {M : Matroid α} {α₀ : CircuitAssigning M}
    (hα : IsHomogeneousAssigning M α₀) (e : α) :
    IsHomogeneousAssigning (M ＼ {e}) (deleteElemAssigning M e α₀) := by
  obtain ⟨N, hN, hE, A, _, _, ψ, hM, h_eq⟩ := hα
  let N' := deleteElemChainGroup N e
  have hN' : IsRegularChainGroup (M.E \ {e}) N' := hN.deleteElem e
  have hM' : chainGroupMatroid (M.E \ {e}) N' = M ＼ {e} :=
    (hN.chainGroupMatroid_deleteElem e).trans (congr_arg (· ＼ {e}) hM)
  let ψ' : N' →+ A := ψ.comp (AddSubgroup.inclusion fun f hf ↦
    (mem_deleteElemChainGroup_iff N e f).mp hf |>.1)
  refine IsHomogeneousAssigning.of_hom_eq hN' hE.sdiff ψ' hM' fun C ↦ ?_
  rw [fin2_eq_iff_eq_zero, deleteElemAssigning_apply, ← h_eq ⟨C.val, C.property.of_delete⟩]
  have hC' := isCircuit_cast hM' C.property
  have hCM := isCircuit_cast hM C.property.of_delete
  obtain ⟨c, hc', hsupp⟩ := (hN'.chainGroupMatroid_isCircuit_iff hE.sdiff C.val).mp hC'
  have hc : IsPrimitiveChain N c :=
    isPrimitiveChain_of_isCircuit hN hCM ((mem_deleteElemChainGroup_iff N e c).mp (prim_mem hc')).1
      (prim_ne hc') hsupp (isPrimitiveChain_iff.mp hc').2
  rw [homCircuitAssigning_eq_zero_iff hN' hE.sdiff ψ' ⟨C.val, hC'⟩ hc' hsupp,
    homCircuitAssigning_eq_zero_iff hN hE ψ ⟨C.val, hCM⟩ hc hsupp]; rfl

private lemma contractElem_hom_eq {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (ψ : N →+ A) {M : Matroid α} (hM : chainGroupMatroid E N = M) {α₀ : CircuitAssigning M}
    (h_eq : ∀ C : {C : Set α // M.IsCircuit C},
      homCircuitAssigning hN hE ψ ⟨C.val, isCircuit_cast hM C.property⟩ = α₀ C)
    (e : α) (heLoop : ¬ M.IsLoop e) (C : {C : Set α // (M ／ {e}).IsCircuit C}) :
    homCircuitAssigning (hN.contractElem hE e) hE.sdiff
      (ψ.comp (contractElemChainGroupEquiv hN e (not_isLoop_cast hM heLoop)).symm.toAddMonoidHom)
      ⟨C.val, isCircuit_cast ((hN.chainGroupMatroid_contractElem hE e).trans
        (congr_arg (· ／ {e}) hM)) C.property⟩ = contractElemAssigning M e α₀ C := by
  let Φ := contractElemChainGroupEquiv hN e (not_isLoop_cast hM heLoop)
  let ψ' : contractElemChainGroup E N e →+ A := ψ.comp Φ.symm.toAddMonoidHom
  let hN' := hN.contractElem hE e
  let hM' : chainGroupMatroid (E \ {e}) (contractElemChainGroup E N e) = M ／ {e} :=
    (hN.chainGroupMatroid_contractElem hE e).trans (congr_arg (· ／ {e}) hM)
  rw [fin2_eq_iff_eq_zero]
  have heC : e ∉ C.val := fun he ↦ (C.property.subset_ground he).2 rfl
  have hC' := isCircuit_cast hM' C.property
  by_cases hCM : M.IsCircuit C.val
  · rw [contractElemAssigning_of_isCircuit M e α₀ hCM, ← h_eq ⟨C.val, hCM⟩]
    obtain ⟨c, hc, hsupp⟩ :=
        (hN.chainGroupMatroid_isCircuit_iff hE C.val).mp (isCircuit_cast hM hCM)
    have hΦc : (Φ ⟨c, prim_mem hc⟩).val = c := Set.indicator_eq_self.mpr fun x hx ↦
      ⟨hN.support_subset (prim_mem hc) hx, fun h ↦ heC (hsupp ▸ h ▸ hx)⟩
    have hc' : IsPrimitiveChain (contractElemChainGroup E N e) (Φ ⟨c, prim_mem hc⟩).val :=
      isPrimitiveChain_of_isCircuit hN' hC' (Φ ⟨c, prim_mem hc⟩).property
        (hΦc.symm ▸ prim_ne hc) (hΦc.symm ▸ hsupp) (hΦc.symm ▸ (isPrimitiveChain_iff.mp hc).2)
    rw [homCircuitAssigning_eq_zero_iff hN' hE.sdiff ψ' ⟨C.val, hC'⟩ hc' (hΦc.symm ▸ hsupp),
      homCircuitAssigning_eq_zero_iff hN hE ψ ⟨C.val, isCircuit_cast hM hCM⟩ hc hsupp]; simp [ψ']
  · have hCins : M.IsCircuit (insert e C.val) :=
      isCircuit_insert_of_contractElem_not_isCircuit C.property hCM
    rw [contractElemAssigning_of_insert_isCircuit M e α₀ hCins, ← h_eq ⟨insert e C.val, hCins⟩]
    obtain ⟨c, hc, hsupp⟩ :=
      (hN.chainGroupMatroid_isCircuit_iff hE (insert e C.val)).mp (isCircuit_cast hM hCins)
    have hΦ_supp : Function.support (Φ ⟨c, prim_mem hc⟩).val = C.val := by
      rw [contractElemChainGroupEquiv_apply,
        support_sdiff_indicator_eq (hN.support_subset (prim_mem hc)),
        hsupp, insert_sdiff_self_of_notMem heC]
    have hΦ_ne : (Φ ⟨c, prim_mem hc⟩).val ≠ 0 := fun h0 ↦
      C.property.nonempty.ne_empty
        (hΦ_supp ▸ Function.support_zero (ι := α) (M := ℤ) ▸ congr_arg Function.support h0)
    have hc' : IsPrimitiveChain (contractElemChainGroup E N e) (Φ ⟨c, prim_mem hc⟩).val :=
      isPrimitiveChain_of_isCircuit hN' hC' (Φ ⟨c, prim_mem hc⟩).property hΦ_ne hΦ_supp fun x ↦ by
        by_cases hx : x ∈ E \ {e}
        · rw [contractElemChainGroupEquiv_apply, Set.indicator_of_mem hx]
          exact (isPrimitiveChain_iff.mp hc).2 x
        · rw [contractElemChainGroupEquiv_apply, Set.indicator_of_notMem hx]; left; rfl
    rw [homCircuitAssigning_eq_zero_iff hN' hE.sdiff ψ' ⟨C.val, hC'⟩ hc' hΦ_supp,
      homCircuitAssigning_eq_zero_iff hN hE ψ ⟨insert e C.val, isCircuit_cast hM hCins⟩ hc hsupp]
    simp [ψ']

/-- Element contraction preserves homogeneity of a circuit assigning. -/
theorem IsHomogeneousAssigning.contractElem {M : Matroid α} {α₀ : CircuitAssigning M}
    (hα : IsHomogeneousAssigning M α₀) (e : α) :
    IsHomogeneousAssigning (M ／ {e}) (contractElemAssigning M e α₀) := by
  by_cases heLoop : M.IsLoop e
  · have hcon_del : M ／ {e} = M ＼ {e} :=
      contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr heLoop)
    refine isHomogeneousAssigning_congr hcon_del.symm (fun C ↦ ?_) (hα.deleteElem e)
    rw [deleteElemAssigning_apply, contractElemAssigning_of_isCircuit M e α₀
      (isCircuit_cast hcon_del.symm C.property).of_delete]
  · obtain ⟨N, hN, hE, A, _, _, ψ, hM, h_eq⟩ := hα
    exact IsHomogeneousAssigning.of_hom_eq (hN.contractElem hE e) hE.sdiff
      (ψ.comp (contractElemChainGroupEquiv hN e (not_isLoop_cast hM heLoop)).symm.toAddMonoidHom)
      ((hN.chainGroupMatroid_contractElem hE e).trans (congr_arg (· ／ {e}) hM))
      (contractElem_hom_eq hN hE ψ hM h_eq e heLoop)

/-- The set of proper `(N, ψ)`-chains in `α → A`: functions `g` with `Function.support g = E`
satisfying `∑ᶠ e, f.1 e • g e = ψ f` for all `f ∈ N`. -/
noncomputable def properHomChainSet (E : Set α) (N : AddSubgroup (α → ℤ))
    {A : Type*} [AddCommGroup A] (ψ : N →+ A) : Set (α → A) :=
  {g : α → A | Function.support g = E ∧ ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f}

/-- Unfolded definition of `Matroid.properHomChainSet`. -/
theorem properHomChainSet_def (E : Set α) (N : AddSubgroup (α → ℤ))
    {A : Type*} [AddCommGroup A] (ψ : N →+ A) :
    properHomChainSet E N ψ =
      {g : α → A | Function.support g = E ∧ ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f} := by rfl

/-- Membership characterization for `Matroid.properHomChainSet`. -/
@[simp]
theorem mem_properHomChainSet_iff (E : Set α) (N : AddSubgroup (α → ℤ))
    {A : Type*} [AddCommGroup A] (ψ : N →+ A) (g : α → A) :
    g ∈ properHomChainSet E N ψ ↔
      Function.support g = E ∧ ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f := Iff.rfl

/-- A circuit assigning `α₀` on `M` is *proper* if it is homogeneous and assigns `1` to every
loop `{e}` of `M`. -/
def IsProperAssigning (M : Matroid α) (α₀ : CircuitAssigning M) : Prop :=
  IsHomogeneousAssigning M α₀ ∧
    ∀ e : α, (hl : M.IsLoop e) → α₀ ⟨{e}, singleton_isCircuit.mpr hl⟩ = 1

/-- Unfolded definition of `Matroid.IsProperAssigning`. -/
theorem isProperAssigning_def (M : Matroid α) (α₀ : CircuitAssigning M) :
    IsProperAssigning M α₀ =
      (IsHomogeneousAssigning M α₀ ∧
        ∀ e : α, (hl : M.IsLoop e) → α₀ ⟨{e}, singleton_isCircuit.mpr hl⟩ = 1) := by rfl

/-- Characterization of `Matroid.IsProperAssigning`. -/
theorem isProperAssigning_iff {M : Matroid α} {α₀ : CircuitAssigning M} :
    IsProperAssigning M α₀ ↔
      IsHomogeneousAssigning M α₀ ∧
        ∀ e : α, (hl : M.IsLoop e) → α₀ ⟨{e}, singleton_isCircuit.mpr hl⟩ = 1 := Iff.rfl

end HomogeneousAndProper

/-! ### 3. The α-Assigning Polynomial and Kochol (2024) Theorems 1 and 3 -/

section AssigningPoly

variable {α : Type u}

/-- Kochol's `α`-assigning polynomial `p(M, α₀; X) ∈ ℤ[X]` of a matroid `M` and circuit assigning
`α₀ : CircuitAssigning M`. -/
noncomputable def assigningPoly (M : Matroid α) (α₀ : CircuitAssigning M) : Polynomial ℤ :=
  ∑ᶠ S : {S : Set α // S ⊆ M.E},
    compatIndicator M α₀ S.val • (-1 : Polynomial ℤ) ^ S.val.ncard * Polynomial.X ^ M.corank S.val

/-- Unfolded definition of `Matroid.assigningPoly`. -/
theorem assigningPoly_def (M : Matroid α) (α₀ : CircuitAssigning M) :
    assigningPoly M α₀ = ∑ᶠ S : {S : Set α // S ⊆ M.E},
      compatIndicator M α₀ S.val • (-1 : Polynomial ℤ) ^ S.val.ncard *
        Polynomial.X ^ M.corank S.val := by rfl

private lemma assigningPoly_eq_finsum_powerset (M : Matroid α) (α₀ : CircuitAssigning M) :
    assigningPoly M α₀ = ∑ᶠ S ∈ 𝒫 M.E,
      compatIndicator M α₀ S • (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ M.corank S :=
  (assigningPoly_def M α₀).trans <| finsum_subtype_eq_finsum_cond
    (f := fun S ↦
      compatIndicator M α₀ S • (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ M.corank S)
    (· ⊆ M.E)

private lemma assigningPoly_eq_of_hom {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (ψ : N →+ A) {M : Matroid α} (hM : chainGroupMatroid E N = M) {α₀ : CircuitAssigning M}
    (hα : ∀ C : {C : Set α // M.IsCircuit C},
      homCircuitAssigning hN hE ψ ⟨C.val, hM ▸ C.property⟩ = α₀ C) :
    assigningPoly M α₀ = assigningPoly (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ) := by
  subst hM; rw [show homCircuitAssigning hN hE ψ = α₀ from funext hα]

/-- Specialization at the zero assigning: `assigningPoly M 0` equals the characteristic polynomial
`M.charPoly`. -/
theorem assigningPoly_zero_eq_charPoly (M : Matroid α) :
    assigningPoly M 0 = M.charPoly := by simp [assigningPoly_def, charPoly_def]

/-- On any matroid with empty ground set, `assigningPoly M α₀ = 1`. -/
theorem assigningPoly_eq_one_of_ground_empty {M : Matroid α} (hE : M.E = ∅)
    (α₀ : CircuitAssigning M) : assigningPoly M α₀ = 1 := by
  have hrk : M.rank = 0 := by rw [← rk_ground, hE, rk_empty]
  rw [assigningPoly_eq_finsum_powerset, hE, powerset_empty, finsum_mem_singleton,
    compatIndicator_empty, one_zsmul, ncard_empty, pow_zero, one_mul, corank_empty, hrk,
    pow_zero]

/-- On the empty matroid `emptyOn α`, `assigningPoly (emptyOn α) α₀ = 1`. -/
@[simp]
theorem assigningPoly_emptyOn (α₀ : CircuitAssigning (emptyOn α)) :
    assigningPoly (emptyOn α) α₀ = 1 :=
  assigningPoly_eq_one_of_ground_empty rfl α₀

private lemma compatIndicator_homCircuitAssigning_eq_one_iff
    {E : Set α} {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) (hE : E.Finite)
    {A : Type*} [AddCommGroup A] (ψ : N →+ A) {S : Set α} (hSE : S ⊆ E) :
    compatIndicator (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ) S = 1 ↔
      ∀ f : α → ℤ, (hf : f ∈ N) → Function.support f ⊆ S → ψ ⟨f, hf⟩ = 0 := by
  rw [compatIndicator_eq_one_iff]
  refine ⟨fun h f hf hfS ↦ ?_, fun h ⟨C, hC⟩ hCS ↦ ?_⟩
  · obtain ⟨r, U, hU, rfl⟩ := isRegularChainGroup_iff.mp hN
    have hNS := isRegularChainGroup_of_isTotallyUnimodular hU S
    have hSfin := hE.subset hSE
    have hfS_mem : f ∈ U.chainGroup S := (Matrix.mem_chainGroup_iff_of_finite U hSfin f).mpr
      ⟨hfS, ((Matrix.mem_chainGroup_iff U E f).mp hf).2.2⟩
    have hcl := hNS.closure_isPrimitiveChain_eq hSfin
    have hle : U.chainGroup S ≤ U.chainGroup E := U.chainGroup_mono_set hSE
    have key : ∀ g ∈ AddSubgroup.closure {c : α → ℤ | IsPrimitiveChain (U.chainGroup S) c},
        ∀ (hg : g ∈ U.chainGroup S), ψ ⟨g, hle hg⟩ = 0 := by
      intro g hg_cl
      induction hg_cl using AddSubgroup.closure_induction with
      | mem c hc =>
        intro _
        have hcS_supp : Function.support c ⊆ S :=
          ((Matrix.mem_chainGroup_iff U S c).mp (prim_mem hc)).1
        have hcE_prim : IsPrimitiveChain (U.chainGroup E) c := by
          rw [isPrimitiveChain_iff, isElementaryChain_iff]
          refine ⟨⟨hle (prim_mem hc), prim_ne hc, fun g' hg' hg'0 hgc ↦ ?_⟩,
            (isPrimitiveChain_iff.mp hc).2⟩
          exact (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp hc).1).2.2 g'
            ((Matrix.mem_chainGroup_iff_of_finite U hSfin g').mpr
              ⟨hgc.trans hcS_supp, ((Matrix.mem_chainGroup_iff U E g').mp hg').2.2⟩) hg'0 hgc
        have hcirc :=
          (isRegularChainGroup_of_isTotallyUnimodular hU E).isCircuit_of_isElementaryChain
            (isPrimitiveChain_iff.mp hcE_prim).1
        rw [← homCircuitAssigning_eq_zero_iff _ hE ψ ⟨Function.support c, hcirc⟩ hcE_prim rfl]
        exact h ⟨Function.support c, hcirc⟩ hcS_supp
      | zero => intro _; exact map_zero ψ
      | add x y hx hy ihx ihy =>
        intro _
        rw [show (⟨x + y, hle (AddSubgroup.add_mem _ (hcl ▸ hx) (hcl ▸ hy))⟩ : U.chainGroup E) =
          ⟨x, hle (hcl ▸ hx)⟩ + ⟨y, hle (hcl ▸ hy)⟩ from rfl, map_add, ihx (hcl ▸ hx),
          ihy (hcl ▸ hy), add_zero]
      | neg x hx ihx =>
        intro _
        rw [show (⟨-x, hle (AddSubgroup.neg_mem _ (hcl ▸ hx))⟩ : U.chainGroup E) =
          -⟨x, hle (hcl ▸ hx)⟩ from rfl, map_neg, ihx (hcl ▸ hx), neg_zero]
    exact key f (hcl.symm ▸ hfS_mem) hfS_mem
  · obtain ⟨c, hc, hsupp⟩ := (hN.chainGroupMatroid_isCircuit_iff hE C).mp hC
    rw [homCircuitAssigning_eq_zero_iff hN hE ψ ⟨C, hC⟩ hc hsupp]
    exact h c (prim_mem hc) (hsupp.symm ▸ hCS)

private lemma map_finsum_mem_of_finite' {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma finsum_powerset_neg_one_pow_ncard' {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    ∑ᶠ T ∈ 𝒫 s, (-1 : ℤ) ^ T.ncard = 0 := by
  obtain ⟨x, hx⟩ := hne
  have h1 : ∀ T ∈ 𝒫 (s \ {x}), (-1 : ℤ) ^ (insert x T).ncard = (-1 : ℤ) * (-1 : ℤ) ^ T.ncard :=
    fun T hT ↦ by
      rw [ncard_insert_of_notMem (fun h ↦ (hT h).2 rfl) (hs.sdiff.subset hT), pow_succ']
  rw [finsum_mem_powerset_sdiff_elem hs hx, finsum_mem_congr rfl h1, ← mul_finsum_mem, neg_one_mul,
    add_neg_cancel]

private lemma finsum_mem_ite_one_eq_ncard' {γ : Type*} {s : Set γ} (hs : s.Finite)
    (P : γ → Prop) [DecidablePred P] :
    (∑ᶠ x ∈ s, (if P x then (1 : ℤ) else 0)) = (({x ∈ s | P x}).ncard : ℤ) := by
  have h1 : (∑ᶠ x ∈ {x ∈ s | P x}, (if P x then (1 : ℤ) else 0)) =
      (({x ∈ s | P x}).ncard : ℤ) := by
    have hc : (∑ᶠ x ∈ {x ∈ s | P x}, (if P x then (1 : ℤ) else 0)) =
        ∑ᶠ _ ∈ {x ∈ s | P x}, (1 : ℤ) :=
      finsum_mem_congr rfl fun _ hx ↦ ite_eq_left_iff.mpr fun hn ↦ (hn (mem_sep_iff.mp hx).2).elim
    rw [hc, finsum_mem_eq_finite_toFinset_sum _ (hs.sep P), Finset.sum_const, nsmul_eq_mul,
      mul_one, ncard_eq_toFinset_card _ (hs.sep P)]
  have h2 : (∑ᶠ x ∈ s \ {x ∈ s | P x}, (if P x then (1 : ℤ) else 0)) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun _ hx ↦
      ite_eq_right_iff.mpr fun hP ↦ (((mem_sdiff _).mp hx).2 ⟨((mem_sdiff _).mp hx).1, hP⟩).elim
  rw [← finsum_mem_add_sdiff (fun _ hx ↦ (mem_sep_iff.mp hx).1) hs, h1, h2, add_zero]

private lemma finite_fun_support_subset {E : Set α} (hE : E.Finite)
    {A : Type*} [Zero A] [Finite A] : {g : α → A | Function.support g ⊆ E}.Finite := by
  classical
  let f : {g : α → A // Function.support g ⊆ E} → (E → A) := fun g x ↦ g.val x.val
  have hinj : Function.Injective f := fun g₁ g₂ h ↦ Subtype.ext <| funext fun x ↦ by
    by_cases hx : x ∈ E
    · exact congr_fun h ⟨x, hx⟩
    · rw [Function.notMem_support.mp fun hs ↦ hx (g₁.property hs),
        Function.notMem_support.mp fun hs ↦ hx (g₂.property hs)]
  have : Finite E := hE.to_subtype
  have : Finite {g : α → A // Function.support g ⊆ E} := Finite.of_injective f hinj
  exact Set.finite_coe_iff.mp inferInstance

private lemma basis_extension_corank_card {M : Matroid α} [M.Finite] {S : Set α}
    (hSE : S ⊆ M.E) :
    ∃ B_S B : Set α, M.IsBasis B_S S ∧ M.IsBase B ∧ B_S ⊆ B ∧ B ∩ S = B_S ∧
      (B \ B_S).ncard = M.corank S := by
  obtain ⟨B_S, hB_S⟩ := M.exists_isBasis S hSE
  obtain ⟨B, hB, hBS⟩ := hB_S.indep.exists_isBase_superset
  refine ⟨B_S, B, hB_S, hB, hBS,
    (hB_S.eq_of_subset_indep (hB.indep.inter_right S) (subset_inter hBS hB_S.subset)
      inter_subset_right).symm, ?_⟩
  rw [ncard_sdiff hBS ((M.set_finite B hB.subset_ground).subset hBS), hB.ncard_eq_rank,
    ← hB_S.rk_eq_ncard, corank_def]

private lemma reduced_matrix_vanish_on_subset
    {m : Type*} {U : Matrix m α ℤ} {E S B_S B : Set α} (hSE : S ⊆ E)
    (hB_S : (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).IsBasis B_S S)
    (hB : (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).IsBase B)
    (hBS : B_S ⊆ B) (hinter : B ∩ S = B_S)
    {W : Matrix B α ℤ} (hW_off : ∀ b b' : B, b ≠ b' → W b b'.val = 0)
    (hfund_supp : ∀ j ∈ E \ B, Function.support (W.fundChain j) =
      (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).fundCircuit j B) :
    (∀ j ∈ S \ B, Function.support (W.fundChain j) ⊆ S) ∧
    (∀ b : B, b.val ∉ B_S → ∀ x ∈ S, W b x = 0) := by
  let M := vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E
  have hfund_sub : ∀ j ∈ S \ B, Function.support (W.fundChain j) ⊆ S := by
    intro j ⟨hjS, hjB⟩
    have hcirc : M.IsCircuit (M.fundCircuit j B_S) :=
      hB_S.indep.fundCircuit_isCircuit (hB_S.subset_closure hjS) fun h ↦ hjB (hBS h)
    have hfc_eq : M.fundCircuit j B_S = M.fundCircuit j B := hcirc.eq_fundCircuit_of_subset
      hB.indep ((M.fundCircuit_subset_insert j B_S).trans (insert_subset_insert hBS))
    rw [hfund_supp j ⟨hSE hjS, hjB⟩, ← hfc_eq]
    exact (M.fundCircuit_subset_insert j B_S).trans (insert_subset hjS hB_S.subset)
  refine ⟨hfund_sub, fun b hb x hxS ↦ ?_⟩
  by_cases hxB : x ∈ B
  · exact hW_off b ⟨x, hxB⟩ fun h ↦ hb (congr_arg Subtype.val h ▸ hinter ▸ ⟨hxB, hxS⟩)
  · have h0 : W.fundChain x b.val = 0 :=
      Function.notMem_support.mp fun hs ↦ hb (hinter ▸ ⟨b.property, hfund_sub x ⟨hxS, hxB⟩ hs⟩)
    rwa [Matrix.fundChain_of_mem W (fun (h : b.val =
        x) ↦ hxB (h ▸ b.property)) b.property, neg_eq_zero] at h0

private lemma subtype_finset_sum_apply {ι : Type*} (s : Finset ι) {N : AddSubgroup (α → ℤ)}
    (f : ι → N) : (∑ i ∈ s, f i : N).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ih]

private lemma hasFiniteSupport_smul {E : Set α} (hE : E.Finite) {A : Type*} [AddCommGroup A]
    (f : α → ℤ) {g : α → A} (hg : Function.support g ⊆ E) :
    (fun e ↦ f e • g e).HasFiniteSupport :=
  (hE.subset hg).subset fun _ he h0 ↦ he (by simp [h0])

private lemma finsum_smul_eq_zero_of_disjoint {E S : Set α} {A : Type*} [AddCommGroup A]
    {f : α → ℤ} {g : α → A} (hf : Function.support f ⊆ S) (hg : Function.support g ⊆ E \ S) :
    (∑ᶠ e : α, f e • g e) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun e ↦ by
    by_cases heS : e ∈ S
    · rw [Function.notMem_support.mp fun hs ↦ (hg hs).2 heS, smul_zero]
    · rw [Function.notMem_support.mp fun hs ↦ heS (hf hs), zero_smul]

private lemma solSet_ncard_eq {E S : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) (hSE : S ⊆ E)
    {A : Type*} [AddCommGroup A] [Finite A] (ψ : N →+ A) :
    ({g : α → A | Function.support g ⊆ E \ S ∧ ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f}.ncard :
      ℤ) = compatIndicator (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ) S *
        (Nat.card A : ℤ) ^ (chainGroupMatroid E N).corank S := by
  classical
  let solS := {g : α → A | Function.support g ⊆ E \ S ∧ ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f}
  have hsol_fin : solS.Finite :=
    (finite_fun_support_subset hE).subset fun _ hg ↦ hg.1.trans sdiff_subset
  rcases compatIndicator_eq_zero_or_one (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ) S
    with h0 | h1
  · rw [h0, zero_mul, Nat.cast_eq_zero, Set.ncard_eq_zero hsol_fin]
    ext g; simp only [mem_empty_iff_false, iff_false]; rintro ⟨hg_supp, hg_eq⟩
    have h1' : compatIndicator (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ) S = 1 :=
      (compatIndicator_homCircuitAssigning_eq_one_iff hN hE ψ hSE).mpr fun f hf hfS ↦ by
        rw [← hg_eq ⟨f, hf⟩]; exact finsum_smul_eq_zero_of_disjoint hfS hg_supp
    omega
  · rw [h1, one_mul]
    have hψ_van := (compatIndicator_homCircuitAssigning_eq_one_iff hN hE ψ hSE).mp h1
    obtain ⟨r, U, hU, rfl⟩ := isRegularChainGroup_iff.mp hN
    let M := vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E
    have hMeq : chainGroupMatroid E (U.chainGroup E) = M := chainGroupMatroid_eq_vectorMatroid hU E
    have : M.Finite := ⟨by simpa [M] using hE⟩
    obtain ⟨B_S, B, hB_S, hB, hBS, hinter, hcard⟩ :=
      basis_extension_corank_card (M := M) (by simpa [M] using hSE)
    obtain ⟨W, _, hW_diag, hW_off, _, _, hW_rowSpan, hfund_mem, hfund_supp, hfund_basis⟩ :=
      hU.exists_reduced_basis_matrix hE hB
    obtain ⟨hfund_sub, hW_van⟩ :=
      reduced_matrix_vanish_on_subset hSE hB_S hB hBS hinter hW_off hfund_supp
    let : Fintype B := (hE.subset hB.subset_ground).fintype
    let res : solS → (↥(B \ B_S) → A) := fun g x ↦ g.val x.val
    have hres_inj : Function.Injective res := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h ↦ Subtype.ext <|
      funext fun e ↦ sub_eq_zero.mp <| by
        let d : α → A := g₁ - g₂
        have hd_supp : Function.support d ⊆ E \ S :=
          (Function.support_sub g₁ g₂).trans (union_subset hg₁.1 hg₂.1)
        have hd_ortho : ∀ f ∈ U.chainGroup E, (∑ᶠ x : α, f x • d x) = 0 := fun f hf ↦ by
          simp_rw [d, Pi.sub_apply, smul_sub,
            finsum_sub_distrib (hasFiniteSupport_smul hE f (hg₁.1.trans sdiff_subset))
              (hasFiniteSupport_smul hE f (hg₂.1.trans sdiff_subset)),
            hg₁.2 ⟨f, hf⟩, hg₂.2 ⟨f, hf⟩, sub_self]
        have hd_B : ∀ b ∈ B, d b = 0 := fun b hb ↦ by
          by_cases hbS : b ∈ B_S
          · exact Function.notMem_support.mp fun hs ↦ (hd_supp hs).2 (hB_S.subset hbS)
          · exact sub_eq_zero.mpr (congr_fun h ⟨b, hb, hbS⟩)
        by_cases heB : e ∈ B
        · exact hd_B e heB
        · by_cases heE : e ∈ E
          · have hsum := hd_ortho (W.fundChain e) (hfund_mem e ⟨heE, heB⟩)
            rw [finsum_eq_single _ e (fun x hne ↦ by
              by_cases hxB : x ∈ B
              · rw [hd_B x hxB, smul_zero]
              · rw [Matrix.fundChain_of_notMem W hne hxB, zero_smul]),
              Matrix.fundChain_self, one_smul] at hsum; exact hsum
          · exact Function.notMem_support.mp fun hs ↦ heE (hd_supp hs).1
    have hres_surj : Function.Surjective res := fun v ↦ by
      let g₀ : α → A := fun j ↦
        if hj : j ∈ (E \ S) \ B then ψ ⟨W.fundChain j, hfund_mem j ⟨hj.1.1, hj.2⟩⟩ else 0
      let vFull : B → A := fun b ↦ if hb : b.val ∈ B \ B_S then v ⟨b.val, hb⟩ else 0
      let gh : α → A := fun e ↦ ∑ b : B, E.indicator (W b) e • vFull b
      have hg₀_supp : Function.support g₀ ⊆ E \ S := fun j hj ↦ by
        by_contra hjES; exact hj (dite_eq_right_iff.mpr fun h ↦ (hjES h.1).elim)
      have hgh_supp : Function.support gh ⊆ E \ S := fun e he ↦ by
        by_contra heES; refine he (Finset.sum_eq_zero fun b _ ↦ ?_)
        by_cases heE : e ∈ E
        · have heS : e ∈ S := by by_contra h; exact heES ⟨heE, h⟩
          by_cases hb : b.val ∈ B \ B_S
          · rw [Set.indicator_of_mem heE, hW_van b hb.2 e heS, zero_smul]
          · dsimp only [vFull]; rw [dite_eq_right_iff.mpr fun h ↦ (hb h).elim, smul_zero]
        · rw [Set.indicator_of_notMem heE, zero_smul]
      have hg₀_eq : ∀ f : U.chainGroup E, (∑ᶠ e : α, f.val e • g₀ e) = ψ f := fun ⟨f, hf⟩ ↦ by
        have hEB : (E \ B).Finite := hE.sdiff
        let sEB := hEB.toFinset
        let c₀ : sEB → U.chainGroup E := fun j ↦
          ⟨W.fundChain j.val, hfund_mem j.val (hEB.mem_toFinset.mp j.property)⟩
        have hf_sub : (⟨f, hf⟩ : U.chainGroup E) = ∑ j : sEB, f j.val • c₀ j := by
          apply Subtype.ext; rw [subtype_finset_sum_apply]
          change f = ∑ j : sEB, f j.val • W.fundChain j.val
          rw [Finset.sum_coe_sort sEB (fun j ↦ f j • W.fundChain j),
            ← finsum_mem_eq_finite_toFinset_sum _ hEB]
          exact hfund_basis f hf
        have hterm : ∀ j : sEB, (∑ᶠ e : α, (c₀ j).val e • g₀ e) = ψ (c₀ j) := fun j ↦ by
          have hjEB := hEB.mem_toFinset.mp j.property
          by_cases hjS : j.val ∈ S
          · rw [finsum_smul_eq_zero_of_disjoint (hfund_sub j.val ⟨hjS, hjEB.2⟩) hg₀_supp,
              hψ_van _ (c₀ j).property (hfund_sub j.val ⟨hjS, hjEB.2⟩)]
          · dsimp only [c₀]
            rw [finsum_eq_single _ j.val (fun e hne ↦ by
              by_cases heB : e ∈ B
              · dsimp only [g₀]; rw [dite_eq_right_iff.mpr fun h ↦ (h.2 heB).elim, smul_zero]
              · rw [Matrix.fundChain_of_notMem W hne heB, zero_smul]),
              Matrix.fundChain_self, one_smul]
            dsimp only [g₀]; split_ifs with h1; · rfl
            exact (h1 ⟨⟨hjEB.1, hjS⟩, hjEB.2⟩).elim
        have hsum_apply : ∀ e : α, f e = ∑ j : sEB, f j.val * (c₀ j).val e := fun e ↦ by
          simpa [subtype_finset_sum_apply, smul_eq_mul] using
            congr_fun (congr_arg Subtype.val hf_sub) e
        calc (∑ᶠ e : α, f e • g₀ e)
            = ∑ᶠ e : α, ∑ j : sEB, (f j.val • (c₀ j).val e) • g₀ e := finsum_congr fun e ↦ by
                rw [hsum_apply e, Finset.sum_smul]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]
          _ = ∑ j : sEB, ∑ᶠ e : α, (f j.val • (c₀ j).val e) • g₀ e :=
                (sum_finsum_comm Finset.univ _ fun j _ ↦
                  hasFiniteSupport_smul hE _ (hg₀_supp.trans sdiff_subset)).symm
          _ = ∑ j : sEB, f j.val • ∑ᶠ e : α, (c₀ j).val e • g₀ e :=
                Finset.sum_congr rfl fun j _ ↦ by
                  simpa [mul_smul] using (AddMonoidHom.map_finsum
                    (zsmulAddGroupHom (f j.val) : A →+ A)
                    (hasFiniteSupport_smul hE (c₀ j).val (hg₀_supp.trans sdiff_subset))).symm
          _ = ∑ j : sEB, f j.val • ψ (c₀ j) := Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
          _ = ψ ⟨f, hf⟩ := by
                conv_rhs => rw [hf_sub]
                rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_zsmul ψ _ _).symm
      have hgh_ortho : ∀ f ∈ U.chainGroup E, (∑ᶠ e : α, f e • gh e) = 0 := fun f hf ↦ by
        have hfin : ∀ b : B, (fun e ↦ E.indicator (W b) e * f e).HasFiniteSupport := fun b ↦
          ((Matrix.mem_chainGroup_iff U E f).mp hf).2.1.subset fun e he ↦ by
            by_contra hf0; exact he (by simp [Function.notMem_support.mp hf0])
        simp_rw [gh, Finset.smul_sum, smul_smul, mul_comm (f _)]
        rw [← sum_finsum_comm Finset.univ
          (fun b e ↦ (E.indicator (W b) e * f e) • vFull b) fun b _ ↦
          (hfin b).subset fun e he h0 ↦ he (by simp [h0])]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hortho := (Matrix.mem_orthoChainGroup_iff _ _ _).mp
          (U.rowSpanChainGroup_le_orthoChainGroup hE (hW_rowSpan b))
        rw [← finsum_smul' (hfin b), hortho.2.2 f hf, zero_smul]
      refine ⟨⟨g₀ + gh, (Function.support_add g₀ gh).trans (union_subset hg₀_supp hgh_supp),
        fun f ↦ by simp_rw [Pi.add_apply, smul_add,
          finsum_add_distrib (hasFiniteSupport_smul hE f.val (hg₀_supp.trans sdiff_subset))
            (hasFiniteSupport_smul hE f.val (hgh_supp.trans sdiff_subset)),
          hg₀_eq f, hgh_ortho f.val f.property, add_zero]⟩, funext fun x ↦ ?_⟩
      have hxE : x.val ∈ E := hB.subset_ground x.property.1
      have hg₀x : g₀ x.val = 0 := dite_eq_right_iff.mpr fun h ↦ (h.2 x.property.1).elim
      have hghx : gh x.val = v x := by
        dsimp only [gh]
        rw [Finset.sum_eq_single ⟨x.val, x.property.1⟩
          (fun b _ hne ↦ by rw [Set.indicator_of_mem hxE, hW_off b ⟨x.val, x.property.1⟩ hne,
              zero_smul])
          (fun h ↦ (h (Finset.mem_univ _)).elim), Set.indicator_of_mem hxE, hW_diag, one_smul]
        dsimp only [vFull]; split_ifs with hx'; · rfl
        exact (hx' x.property).elim
      change g₀ x.val + gh x.val = v x; rw [hg₀x, zero_add, hghx]
    rw [← Nat.card_coe_set_eq solS, Nat.card_congr (Equiv.ofBijective res ⟨hres_inj, hres_surj⟩),
      Nat.card_fun, Nat.card_coe_set_eq (B \ B_S), hcard, hMeq]; simp

/-- **Kochol (2024) Theorem 1 (Enumeration)**: evaluating `assigningPoly` of a regular chain-group
matroid `chainGroupMatroid E N` with homogeneous assigning `homCircuitAssigning hN hE ψ` at
`Nat.card A` equals the number of proper `(N, ψ)`-chains `properHomChainSet E N ψ`. -/
theorem assigningPoly_eval_eq_ncard_properHomChainSet {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*} [AddCommGroup A] [Finite A]
    (ψ : N →+ A) :
    (assigningPoly (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ)).eval (Nat.card A : ℤ) =
      ((properHomChainSet E N ψ).ncard : ℤ) := by
  classical
  let M := chainGroupMatroid E N; let α₀ := homCircuitAssigning hN hE ψ
  let G := {g : α → A | Function.support g ⊆ E ∧ ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f}
  have hG_fin : G.Finite := (finite_fun_support_subset hE).subset fun _ hg ↦ hg.1
  have hev : (assigningPoly M α₀).eval (Nat.card A : ℤ) =
      ∑ᶠ S ∈ 𝒫 E, (-1 : ℤ) ^ S.ncard *
        (compatIndicator M α₀ S * (Nat.card A : ℤ) ^ M.corank S) := by
    rw [assigningPoly_eq_finsum_powerset, chainGroupMatroid_ground]
    change Polynomial.evalRingHom (Nat.card A : ℤ) _ = _
    rw [map_finsum_mem_of_finite' _ hE.powerset]
    exact finsum_mem_congr rfl fun S _ ↦ by simp [zsmul_eq_mul]; ring
  have hstep : (∑ᶠ S ∈ 𝒫 E, (-1 : ℤ) ^ S.ncard *
      (compatIndicator M α₀ S * (Nat.card A : ℤ) ^ M.corank S)) =
      ∑ᶠ S ∈ 𝒫 E, ∑ᶠ g ∈ G, (-1 : ℤ) ^ S.ncard *
        (if S ⊆ E \ Function.support g then (1 : ℤ) else 0) := by
    refine finsum_mem_congr rfl fun S hS ↦ ?_
    have hset : {g : α → A | Function.support g ⊆ E \ S ∧
        ∀ f : N, (∑ᶠ e : α, f.val e • g e) = ψ f} =
        {g ∈ G | S ⊆ E \ Function.support g} := by
      ext g; simp only [G, Set.mem_ofPred_eq, subset_sdiff]
      exact ⟨fun ⟨⟨hgE, hg_disj⟩, hg_eq⟩ ↦ ⟨⟨hgE, hg_eq⟩, hS, hg_disj.symm⟩,
        fun ⟨⟨hgE, hg_eq⟩, _, hg_disj⟩ ↦ ⟨⟨hgE, hg_disj.symm⟩, hg_eq⟩⟩
    rw [← solSet_ncard_eq hN hE hS ψ, hset, ← finsum_mem_ite_one_eq_ncard' hG_fin, mul_finsum_mem]
  rw [hev, hstep, finsum_mem_eq_finite_toFinset_sum _ hE.powerset]
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hG_fin]
  rw [Finset.sum_comm]
  have hinner : ∀ g ∈ hG_fin.toFinset,
      (∑ S ∈ hE.powerset.toFinset, (-1 : ℤ) ^ S.ncard *
        (if S ⊆ E \ Function.support g then (1 : ℤ) else 0)) =
      if Function.support g = E then (1 : ℤ) else 0 := fun g hg ↦ by
    have hgE : Function.support g ⊆ E := (hG_fin.mem_toFinset.mp hg).1
    have h1 : (∑ᶠ S ∈ 𝒫 (E \ Function.support g), (-1 : ℤ) ^ S.ncard *
        (if S ⊆ E \ Function.support g then (1 : ℤ) else 0)) =
        ∑ᶠ S ∈ 𝒫 (E \ Function.support g), (-1 : ℤ) ^ S.ncard :=
      finsum_mem_congr rfl fun S hS ↦ by simp [show S ⊆ E \ Function.support g from hS]
    have h2 : (∑ᶠ S ∈ 𝒫 E \ 𝒫 (E \ Function.support g), (-1 : ℤ) ^ S.ncard *
        (if S ⊆ E \ Function.support g then (1 : ℤ) else 0)) = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero fun S hS ↦ by
        simp [show ¬ S ⊆ E \ Function.support g from hS.2]
    rw [← finsum_mem_eq_finite_toFinset_sum _ hE.powerset,
      ← finsum_mem_add_sdiff (powerset_mono.mpr (sdiff_subset (s := E) (t := Function.support g)))
        hE.powerset, h1, h2, add_zero]
    by_cases hne : (E \ Function.support g).Nonempty
    · rw [finsum_powerset_neg_one_pow_ncard' hE.sdiff hne]
      exact (ite_eq_right fun hEq ↦ by
        rw [hEq, Set.sdiff_self] at hne; exact Set.not_nonempty_empty hne).symm
    · rw [not_nonempty_iff_eq_empty] at hne
      have hEq : Function.support g = E := Subset.antisymm hgE (sdiff_eq_empty.mp hne)
      rw [hne, powerset_empty, finsum_mem_singleton, ncard_empty, pow_zero]; simp [hEq]
  rw [Finset.sum_congr rfl hinner, ← finsum_mem_eq_finite_toFinset_sum _ hG_fin,
    finsum_mem_ite_one_eq_ncard' hG_fin]
  have hset : {g ∈ G | Function.support g = E} = properHomChainSet E N ψ := by
    ext g; simp only [G, properHomChainSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hg⟩, hsupp⟩ ↦ ⟨hsupp, hg⟩, fun ⟨hsupp, hg⟩ ↦ ⟨⟨hsupp.subset, hg⟩, hsupp⟩⟩
  rw [hset]

private lemma compatIndicator_congr_matroid {M₁ M₂ : Matroid α} (hM : M₁ = M₂)
    {α₁ : CircuitAssigning M₁} {α₂ : CircuitAssigning M₂}
    (hα : ∀ C : {C : Set α // M₂.IsCircuit C}, α₁ ⟨C.val, isCircuit_cast hM C.property⟩ = α₂ C)
    (S : Set α) : M₂.compatIndicator α₂ S = M₁.compatIndicator α₁ S := by
  subst hM; exact congr_arg (fun a ↦ M₁.compatIndicator a S) (funext hα).symm

private lemma compatIndicator_insert_eq_of_circuit_vanish {M : Matroid α} {α₀ : CircuitAssigning M}
    {e : α} {S : Set α} (hvan : ∀ C : {C : Set α // M.IsCircuit C}, C.val ⊆ insert e S →
      e ∈ C.val → α₀ C = 0) :
    compatIndicator M α₀ (insert e S) = compatIndicator M α₀ S := by
  rcases compatIndicator_eq_zero_or_one M α₀ S with h0 | h1
  · obtain ⟨C, hCS, hne⟩ := (compatIndicator_eq_zero_iff M α₀ S).mp h0
    rw [h0, (compatIndicator_eq_zero_iff M α₀ (insert e S)).mpr
      ⟨C, hCS.trans (subset_insert e S), hne⟩]
  · rw [h1, (compatIndicator_eq_one_iff M α₀ (insert e S)).mpr fun C hCS ↦ by
      by_cases heC : e ∈ C.val
      · exact hvan C hCS heC
      · exact (compatIndicator_eq_one_iff M α₀ S).mp h1 C fun x hx ↦
          (hCS hx).resolve_left fun hxe ↦ heC (hxe ▸ hx)]

private lemma corank_deleteElem_of_not_isColoop' {M : Matroid α} {e : α} (hc : ¬ M.IsColoop e)
    {S : Set α} (hS : S ⊆ M.E \ {e}) : (M ＼ {e}).corank S = M.corank S := by
  rw [corank_def, corank_def, deleteElem_rank_eq_of_not_isColoop hc, delete_rk_eq,
    sdiff_singleton_eq_self fun h ↦ (hS h).2 rfl]

private lemma corank_insert_eq_contractElem' {M : Matroid α} [M.Finite] {e : α}
    (hnl : M.IsNonloop e) (S : Set α) : (M ／ {e}).corank S = M.corank (insert e S) := by
  have h1 := M.contract_rk_add_rk_eq {e} S
  rw [union_singleton, hnl.indep.rk_eq_ncard, ncard_singleton] at h1
  have h2 := hnl.contractElem_rank_add_one_eq
  have h3 := (M ／ {e}).rk_add_corank S; have h4 := M.rk_add_corank (insert e S); omega

private lemma rk_insert_coloop_eq' {M : Matroid α} [M.Finite] {e : α} (hc : M.IsColoop e)
    {S : Set α} (heS : e ∉ S) : M.rk (insert e S) = M.rk S + 1 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' S
  have hb : M.IsBasis' (insert e I) (insert e S) := by
    rw [isBasis'_iff_isBasis_inter_ground, insert_inter_of_mem hc.mem_ground]
    exact hI.isBasis_inter_ground.insert_isBasis_insert (hc.insert_indep_of_indep hI.indep)
  rw [hb.rk_eq_ncard, hI.rk_eq_ncard,
    ncard_insert_of_notMem (fun h ↦ heS (hI.subset h)) hI.indep.finite]

private lemma corank_eq_deleteElem_add_one_of_isColoop {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsColoop e) {S : Set α} (heS : e ∉ S) :
    M.corank S = (M ＼ {e}).corank S + 1 := by
  have hle : (M ＼ {e}).rk S ≤ (M ＼ {e}).rank := (M ＼ {e}).rk_le_rank S
  rw [delete_rk_eq, sdiff_singleton_eq_self heS] at hle
  rw [corank_def, corank_def, ← he.deleteElem_rank_add_one_eq, delete_rk_eq,
    sdiff_singleton_eq_self heS]; omega

/-- **Kochol (2024) Theorem 1 (Coloop recurrence)**: for a coloop `e` of `M`,
`assigningPoly M α₀ = (X - 1) * assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀)`. -/
theorem IsColoop.assigningPoly_eq {M : Matroid α} [M.Finite] {e : α} (he : M.IsColoop e)
    (α₀ : CircuitAssigning M) :
    assigningPoly M α₀ =
      (Polynomial.X - 1) * assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀) := by
  rw [assigningPoly_eq_finsum_powerset, assigningPoly_eq_finsum_powerset, delete_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset, mul_finsum_mem]
  refine finsum_mem_congr rfl fun S hS ↦ ?_
  have heS : e ∉ S := fun h ↦ (hS h).2 rfl
  have hci : compatIndicator M α₀ (insert e S) = compatIndicator M α₀ S :=
    compatIndicator_insert_eq_of_circuit_vanish fun C _ heC ↦
        (he.notMem_isCircuit C.property heC).elim
  have hcr2 : M.corank (insert e S) = (M ＼ {e}).corank S := by
    rw [corank_def, corank_def, rk_insert_coloop_eq' he heS, ← he.deleteElem_rank_add_one_eq,
      delete_rk_eq, sdiff_singleton_eq_self heS]; omega
  rw [hci, ← compatIndicator_deleteElem_eq M e α₀ heS,
    corank_eq_deleteElem_add_one_of_isColoop he heS, hcr2,
    ncard_insert_of_notMem heS (M.ground_finite.subset (hS.trans sdiff_subset)),
    pow_succ, pow_succ']
  simp only [zsmul_eq_mul]; ring

/-- **Kochol (2024) Theorem 1 (Loop recurrence)**: for a loop `e` of `M`,
`assigningPoly M α₀ = ((α₀ ⟨{e}, _⟩ : ℕ) : ℤ) • assigningPoly (M ＼ {e}) ...`. -/
theorem IsLoop.assigningPoly_eq {M : Matroid α} [M.Finite] {e : α} (he : M.IsLoop e)
    (α₀ : CircuitAssigning M) :
    assigningPoly M α₀ = ((α₀ ⟨{e}, singleton_isCircuit.mpr he⟩ : ℕ) : ℤ) •
      assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀) := by
  rw [assigningPoly_eq_finsum_powerset, assigningPoly_eq_finsum_powerset, delete_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset,
    smul_finsum_mem M.ground_finite.sdiff.powerset]
  refine finsum_mem_congr rfl fun S hS ↦ ?_
  have heS : e ∉ S := fun h ↦ (hS h).2 rfl
  have hcr1 : M.corank S = (M ＼ {e}).corank S :=
    (corank_deleteElem_of_not_isColoop' he.not_isColoop hS).symm
  have hcr2 : M.corank (insert e S) = (M ＼ {e}).corank S := by
    rw [corank_def, (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set S) he.mem_ground).mp
      (he.mem_closure S), ← corank_def, corank_deleteElem_of_not_isColoop' he.not_isColoop hS]
  rw [hcr1, hcr2, ncard_insert_of_notMem heS (M.ground_finite.subset (hS.trans sdiff_subset)),
    pow_succ', ← compatIndicator_deleteElem_eq M e α₀ heS]
  rcases fin2_eq_zero_or_one (α₀ ⟨{e}, singleton_isCircuit.mpr he⟩) with h0 | h1
  · have hci : compatIndicator M α₀ (insert e S) = compatIndicator M α₀ S :=
      compatIndicator_insert_eq_of_circuit_vanish fun C _ heC ↦ by
        rw [show C = ⟨{e}, singleton_isCircuit.mpr he⟩ from Subtype.ext
          ((singleton_isCircuit.mpr he).eq_of_subset_isCircuit C.property
            (singleton_subset_iff.mpr heC)).symm, h0]
    rw [hci, compatIndicator_deleteElem_eq M e α₀ heS, h0]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zsmul_eq_mul]; ring
  · have hci0 : compatIndicator M α₀ (insert e S) = 0 :=
      (compatIndicator_eq_zero_iff M α₀ (insert e S)).mpr
        ⟨⟨{e}, singleton_isCircuit.mpr he⟩, singleton_subset_iff.mpr (mem_insert e S), by simp [h1]⟩
    rw [hci0, h1]; simp only [Fin.val_one, Nat.cast_one, one_zsmul, zero_zsmul, zero_mul, add_zero]

/-- If `e` is a loop of `M` with `α₀ ⟨{e}, _⟩ = 0`, then `assigningPoly M α₀ = 0`. -/
theorem IsLoop.assigningPoly_eq_zero {M : Matroid α} [M.Finite] {e : α} (he : M.IsLoop e)
    {α₀ : CircuitAssigning M} (h0 : α₀ ⟨{e}, singleton_isCircuit.mpr he⟩ = 0) :
    assigningPoly M α₀ = 0 := by rw [he.assigningPoly_eq α₀, h0]; simp

/-- Contraction compatibility indicator: when `M` has a homogeneous assigning `α₀` and `e` is not
a loop, `compatIndicator M α₀ (insert e S)` equals
`compatIndicator (M ／ {e}) (contractElemAssigning M e α₀) S` for `S ⊆ M.E \ {e}`. -/
theorem compatIndicator_insert_eq_contractElem {M : Matroid α} {e : α}
    (heNL : ¬ M.IsLoop e) {α₀ : CircuitAssigning M} (hα : IsHomogeneousAssigning M α₀)
    {S : Set α} (hS : S ⊆ M.E \ {e}) :
    compatIndicator M α₀ (insert e S) =
      compatIndicator (M ／ {e}) (contractElemAssigning M e α₀) S := by
  obtain ⟨N, hN, hE, A, _, _, ψ, hM, h_eq⟩ := hα
  by_cases heE : e ∈ M.E
  · let Φ := contractElemChainGroupEquiv hN e (not_isLoop_cast hM heNL)
    let ψ' := ψ.comp Φ.symm.toAddMonoidHom; let hN' := hN.contractElem hE e
    let hM' : chainGroupMatroid (M.E \ {e}) (contractElemChainGroup M.E N e) = M ／ {e} :=
      (hN.chainGroupMatroid_contractElem hE e).trans (congr_arg (· ／ {e}) hM)
    rw [compatIndicator_congr_matroid hM h_eq,
      compatIndicator_congr_matroid hM' (contractElem_hom_eq hN hE ψ hM h_eq e heNL)]
    have hiff : compatIndicator (chainGroupMatroid M.E N) (homCircuitAssigning hN hE ψ)
        (insert e S) = 1 ↔
        compatIndicator (chainGroupMatroid (M.E \ {e}) (contractElemChainGroup M.E N e))
          (homCircuitAssigning hN' hE.sdiff ψ') S = 1 := by
      rw [compatIndicator_homCircuitAssigning_eq_one_iff hN hE ψ
          (insert_subset heE (hS.trans sdiff_subset)),
        compatIndicator_homCircuitAssigning_eq_one_iff hN' hE.sdiff ψ' hS]
      refine ⟨fun h g hg hgS ↦ ?_, fun h f hf hfS ↦ ?_⟩
      · obtain ⟨f, hfg⟩ := Φ.surjective ⟨g, hg⟩
        have hgs : g = (Φ f).val := (congr_arg Subtype.val hfg).symm
        have hfS : Function.support f.val ⊆ insert e S := by
          rw [hgs, contractElemChainGroupEquiv_apply,
            support_sdiff_indicator_eq (hN.support_subset f.property)] at hgS
          exact sdiff_subset_iff.mp hgS
        rw [← hfg]; simpa [ψ'] using h f.val f.property hfS
      · have hΦS : Function.support (Φ ⟨f, hf⟩).val ⊆ S := by
          rw [contractElemChainGroupEquiv_apply, support_sdiff_indicator_eq (hN.support_subset hf)]
          exact fun x ⟨hx1, hx2⟩ ↦ (hfS hx1).resolve_left hx2
        simpa [ψ'] using h (Φ ⟨f, hf⟩).val (Φ ⟨f, hf⟩).property hΦS
    have h_eq' :
        compatIndicator (chainGroupMatroid (M.E \ {e}) (contractElemChainGroup M.E N e))
          (homCircuitAssigning hN' hE.sdiff ψ') S =
        compatIndicator (chainGroupMatroid (M.E \ {e}) (contractElemChainGroup M.E N e))
          (homCircuitAssigning (hN.contractElem hE e) hE.sdiff
            (ψ.comp (contractElemChainGroupEquiv hN e
              (not_isLoop_cast hM heNL)).symm.toAddMonoidHom)) S := rfl
    rw [← h_eq']
    rcases compatIndicator_eq_zero_or_one (chainGroupMatroid M.E N)
        (homCircuitAssigning hN hE ψ) (insert e S) with h | h <;>
      rcases compatIndicator_eq_zero_or_one
          (chainGroupMatroid (M.E \ {e}) (contractElemChainGroup M.E N e))
          (homCircuitAssigning hN' hE.sdiff ψ') S with h' | h' <;>
      simp [h, h'] at hiff ⊢
  · have hcon_self : M ／ {e} = M := contractElem_eq_self heE
    have hci : compatIndicator M α₀ (insert e S) = compatIndicator M α₀ S :=
      compatIndicator_insert_eq_of_circuit_vanish fun C _ heC ↦
        (heE (C.property.subset_ground heC)).elim
    rw [hci]
    exact (compatIndicator_congr_matroid hcon_self.symm (fun C ↦ by
      rw [contractElemAssigning_of_isCircuit M e α₀
          (isCircuit_cast hcon_self.symm C.property)]) S).symm

/-- **Kochol (2024) Theorem 1 (Deletion–contraction)**: for a homogeneous assigning `α₀` on a
finite matroid `M` and an ordinary element `e ∈ M.E`,
`assigningPoly M α₀ = assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀) -
  assigningPoly (M ／ {e}) (contractElemAssigning M e α₀)`. -/
theorem IsHomogeneousAssigning.assigningPoly_eq_delete_sub_contract {M : Matroid α} [M.Finite]
    {e : α} (he : e ∈ M.E) (hnl : ¬ M.IsLoop e) (hnc : ¬ M.IsColoop e)
    {α₀ : CircuitAssigning M} (hα : IsHomogeneousAssigning M α₀) :
    assigningPoly M α₀ =
      assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀) -
        assigningPoly (M ／ {e}) (contractElemAssigning M e α₀) := by
  have heNL : M.IsNonloop e := isNonloop_of_not_isLoop he hnl
  rw [assigningPoly_eq_finsum_powerset, assigningPoly_eq_finsum_powerset,
    assigningPoly_eq_finsum_powerset, delete_ground, contract_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he, sub_eq_add_neg]
  refine congr_arg₂ (· + ·) (finsum_mem_congr rfl fun S hS ↦ ?_) ?_
  · rw [compatIndicator_deleteElem_eq M e α₀ (fun h ↦ (hS h).2 rfl),
      corank_deleteElem_of_not_isColoop' hnc hS]
  · conv_rhs => rw [← neg_one_mul, mul_finsum_mem]
    refine finsum_mem_congr rfl fun S hS ↦ ?_
    have heS : e ∉ S := fun h ↦ (hS h).2 rfl
    rw [compatIndicator_insert_eq_contractElem hnl hα hS, corank_insert_eq_contractElem' heNL S,
      ncard_insert_of_notMem heS (M.ground_finite.subset (hS.trans sdiff_subset)), pow_succ']
    simp only [zsmul_eq_mul]; ring

private lemma coeff_assigningPoly_of_proper {M : Matroid α} [M.Finite]
    {α₀ : CircuitAssigning M} (hp : IsProperAssigning M α₀) :
    (assigningPoly M α₀).coeff M.rank = 1 ∧
      ∀ d : ℕ, M.rank < d → (assigningPoly M α₀).coeff d = 0 := by
  let term : Set α → Polynomial ℤ := fun S ↦
    compatIndicator M α₀ S • (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ M.corank S
  have hsplit : assigningPoly M α₀ = Polynomial.X ^ M.rank + ∑ᶠ S ∈ 𝒫 M.E \ {∅}, term S := by
    rw [assigningPoly_eq_finsum_powerset,
      ← finsum_mem_add_sdiff (singleton_subset_iff.mpr (empty_subset M.E)) M.ground_finite.powerset,
      finsum_mem_singleton]
    simp [term, corank_empty]
  have hterm_coeff : ∀ S ∈ 𝒫 M.E \ {∅}, ∀ d : ℕ, M.rank ≤ d → (term S).coeff d = 0 := by
    intro S ⟨_, hSne⟩ d hd
    change (compatIndicator M α₀ S • (-1 : Polynomial ℤ) ^ S.ncard *
      Polynomial.X ^ M.corank S).coeff d = 0
    by_cases hrk : M.rk S = 0
    · obtain ⟨e, heS⟩ := ne_empty_iff_nonempty.mp hSne
      obtain ⟨B, hB⟩ := M.exists_isBasis S
      have hB0 : B = ∅ := (ncard_eq_zero (M.set_finite B (hB.subset.trans hB.subset_ground))).mp
        (hB.rk_eq_ncard.symm.trans hrk)
      have heL : M.IsLoop e :=
        M.isLoop_iff.mpr (by rw [← closure_empty, ← hB0]; exact hB.subset_closure heS)
      have hci0 : compatIndicator M α₀ S = 0 := (compatIndicator_eq_zero_iff M α₀ S).mpr
        ⟨⟨{e}, singleton_isCircuit.mpr heL⟩, singleton_subset_iff.mpr heS,
          by rw [hp.2 e heL]; decide⟩
      simp [hci0]
    · have hlt : M.corank S < d := by have := M.rk_le_rank S; rw [corank_def]; omega
      rw [zsmul_eq_mul, ← Polynomial.C_eq_intCast,
        show (-1 : Polynomial ℤ) ^ S.ncard = Polynomial.C ((-1 : ℤ) ^ S.ncard) by simp,
        ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro heq; omega
  rw [hsplit, finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset.sdiff]
  constructor
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero fun S hS ↦
        hterm_coeff S (M.ground_finite.powerset.sdiff.mem_toFinset.mp hS) M.rank le_rfl, add_zero]
  · intro d hd
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ (ne_of_gt hd h).elim), Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero fun S hS ↦
        hterm_coeff S (M.ground_finite.powerset.sdiff.mem_toFinset.mp hS) d hd.le, zero_add]

/-- **Kochol (2024) Theorem 1 (Degree)**: for a proper assigning `α₀` on a finite matroid `M`,
`natDegree (assigningPoly M α₀) = M.rank`. -/
theorem IsProperAssigning.natDegree_assigningPoly {M : Matroid α} [M.Finite]
    {α₀ : CircuitAssigning M} (hp : IsProperAssigning M α₀) :
    (assigningPoly M α₀).natDegree = M.rank :=
  le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (coeff_assigningPoly_of_proper hp).2)
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [(coeff_assigningPoly_of_proper hp).1]; exact one_ne_zero))

/-- **Kochol (2024) Theorem 1 (Leading coefficient)**: for a proper assigning `α₀` on a finite
matroid `M`, `assigningPoly M α₀` is monic of leading coefficient `1`. -/
theorem IsProperAssigning.leadingCoeff_assigningPoly {M : Matroid α} [M.Finite]
    {α₀ : CircuitAssigning M} (hp : IsProperAssigning M α₀) :
    (assigningPoly M α₀).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, hp.natDegree_assigningPoly, (coeff_assigningPoly_of_proper hp).1]

private lemma finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Kochol (2024) Theorem 3 (Properness implies existence of proper chains)**: every proper
assigning `α₀` on a finite matroid `M` is realized by a finite abelian group `A : Type u` and
homomorphism `ψ : N →+ A` admitting at least one proper `(N, ψ)`-chain. -/
theorem IsProperAssigning.exists_nonempty_properHomChainSet {M : Matroid α} [M.Finite]
    {α₀ : CircuitAssigning M} (hp : IsProperAssigning M α₀) :
    ∃ (N : AddSubgroup (α → ℤ)) (hN : IsRegularChainGroup M.E N) (hE : M.E.Finite)
      (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (ψ : N →+ A)
      (hM : chainGroupMatroid M.E N = M),
      (∀ C : {C : Set α // M.IsCircuit C},
        homCircuitAssigning hN hE ψ
          ⟨C.val, (congr_arg (fun K : Matroid α ↦ K.IsCircuit C.val) hM).mpr C.property⟩ = α₀ C) ∧
      (properHomChainSet M.E N ψ).Nonempty := by
  obtain ⟨N, hN, hE, A₀, _, _, ψ₀, hM, h_eq⟩ := hp.1
  let p := assigningPoly M α₀; have hdeg := hp.natDegree_assigningPoly
  have hlead := hp.leadingCoeff_assigningPoly
  let B₀ : ℕ := (∑ i ∈ Finset.range M.rank, (p.coeff i).natAbs) + 1
  have hq_pos : 0 < B₀ := Nat.succ_pos _; have : NeZero B₀ := ⟨Nat.ne_of_gt hq_pos⟩
  let A : Type u := A₀ × ZMod B₀; let ψ : N →+ A := ψ₀.prod (0 : N →+ ZMod B₀)
  have hψ_eq : ∀ C : {C : Set α // M.IsCircuit C},
      homCircuitAssigning hN hE ψ ⟨C.val, isCircuit_cast hM C.property⟩ = α₀ C := fun C ↦ by
    rw [← h_eq C, fin2_eq_iff_eq_zero]; have hC' := isCircuit_cast hM C.property
    obtain ⟨c, hc, hsupp⟩ := (hN.chainGroupMatroid_isCircuit_iff hE C.val).mp hC'
    rw [homCircuitAssigning_eq_zero_iff hN hE ψ ⟨C.val, hC'⟩ hc hsupp,
      homCircuitAssigning_eq_zero_iff hN hE ψ₀ ⟨C.val, hC'⟩ hc hsupp]
    change (ψ₀ ⟨c, _⟩, (0 : ZMod B₀)) = (0, 0) ↔ _; simp
  have hx_ge : B₀ ≤ Nat.card A := by
    rw [Nat.card_prod, Nat.card_zmod]; exact Nat.le_mul_of_pos_left B₀ Nat.card_pos
  have hev_pos : 0 < p.eval (Nat.card A : ℤ) := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
    by_cases hr0 : M.rank = 0
    · rw [hr0, Finset.sum_range_one, pow_zero, mul_one]
      have h0 : p.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hdeg, hr0] using hlead
      omega
    · have hrpos : 0 < M.rank := Nat.pos_of_ne_zero hr0
      rw [Finset.sum_range_succ, show p.coeff M.rank = 1 from by
        simpa [Polynomial.leadingCoeff, hdeg] using hlead, one_mul]
      have hlt_nat : ∑ i ∈ Finset.range M.rank, (p.coeff i * (Nat.card A : ℤ) ^ i).natAbs <
          (Nat.card A) ^ M.rank :=
        calc ∑ i ∈ Finset.range M.rank, (p.coeff i * (Nat.card A : ℤ) ^ i).natAbs
            ≤ ∑ i ∈ Finset.range M.rank, (p.coeff i).natAbs * (Nat.card A) ^ (M.rank - 1) :=
                Finset.sum_le_sum fun i hi ↦ by
                  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
                  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hq_pos.trans_le hx_ge)
                    (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
          _ = (∑ i ∈ Finset.range M.rank, (p.coeff i).natAbs) * (Nat.card A) ^ (M.rank - 1) := by
                rw [Finset.sum_mul]
          _ < B₀ * (Nat.card A) ^ (M.rank - 1) :=
                Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
                  (pow_pos (hq_pos.trans_le hx_ge) _)
          _ ≤ (Nat.card A) ^ M.rank := by
                conv_rhs => rw [← Nat.sub_add_cancel hrpos, pow_succ']
                exact Nat.mul_le_mul_right _ hx_ge
      have hlt_int : |(∑ i ∈ Finset.range M.rank, p.coeff i * (Nat.card A : ℤ) ^ i)| <
          ((Nat.card A : ℤ) ^ M.rank) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast (finset_natAbs_sum_le _ _).trans_lt hlt_nat
      linarith [neg_lt_of_abs_lt hlt_int]
  have hncard_pos : 0 < ((properHomChainSet M.E N ψ).ncard : ℤ) := by
    rw [← assigningPoly_eval_eq_ncard_properHomChainSet hN hE ψ,
      ← assigningPoly_eq_of_hom hN hE ψ hM hψ_eq]; exact hev_pos
  exact ⟨N, hN, hE, A, inferInstance, inferInstance, ψ, hM, hψ_eq,
    Set.nonempty_of_ncard_ne_zero (by omega)⟩

/-- **Kochol (2024) Theorems 1 & 3 (Converse vanishing of polynomial)**: if a homogeneous
assigning `α₀` on a finite matroid `M` is not proper, then `assigningPoly M α₀ = 0`. -/
theorem assigningPoly_eq_zero_of_not_isProperAssigning {M : Matroid α} [M.Finite]
    {α₀ : CircuitAssigning M} (hα : IsHomogeneousAssigning M α₀)
    (hnot : ¬ IsProperAssigning M α₀) : assigningPoly M α₀ = 0 := by
  have hex : ∃ e : α, ∃ hl : M.IsLoop e, α₀ ⟨{e}, singleton_isCircuit.mpr hl⟩ ≠ 1 := by
    by_contra h; exact hnot ⟨hα, fun e hl ↦ by_contra fun hne ↦ h ⟨e, hl, hne⟩⟩
  obtain ⟨e, hl, hne⟩ := hex
  exact hl.assigningPoly_eq_zero ((fin2_eq_zero_or_one _).resolve_right hne)

/-- **Kochol (2024) Theorem 3 (Converse emptiness of proper chains)**: if a homogeneous
assigning `homCircuitAssigning hN hE ψ` is not proper, then `properHomChainSet E N ψ = ∅`. -/
theorem properHomChainSet_eq_empty_of_not_isProperAssigning {E : Set α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) (hE : E.Finite) {A : Type*}
    [AddCommGroup A] [Finite A] (ψ : N →+ A)
    (hnot : ¬ IsProperAssigning (chainGroupMatroid E N) (homCircuitAssigning hN hE ψ)) :
    properHomChainSet E N ψ = ∅ := by
  have : (chainGroupMatroid E N).Finite := ⟨by simpa [chainGroupMatroid_ground] using hE⟩
  have hpoly0 := assigningPoly_eq_zero_of_not_isProperAssigning
    (IsHomogeneousAssigning.of_hom hN hE ψ) hnot
  have hncard0 : (properHomChainSet E N ψ).ncard = 0 := by
    have h := assigningPoly_eval_eq_ncard_properHomChainSet hN hE ψ
    rw [hpoly0, Polynomial.eval_zero] at h; exact Int.ofNat.inj h.symm
  exact (Set.ncard_eq_zero ((finite_fun_support_subset hE).subset fun _ hg ↦
    ((mem_properHomChainSet_iff E N ψ _).mp hg).1.subset)).mp hncard0

end AssigningPoly

end Matroid
