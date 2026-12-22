/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Data.Sym.Basic

import Mathlib.Data.Sym.NatCard
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Separating Sets of Polynomial Invariants and Finite-Field Bounds

This module develops separating and minimal separating sets for group actions, symmetric
separating sets over Noetherian rings via Hilbert's basis theorem, Vieta separation by elementary
symmetric polynomials, symmetric-group orbit counts over finite fields, and the
Kemper–Lopatin–Reimers (2022) exact minimum cardinality formula over finite fields.

## Main declarations

* `MulAction.IsSeparating`, `MulAction.isSeparating_def`, `MulAction.isSeparating_iff`,
  `MulAction.isSeparating_mono`, `MulAction.IsMinimalSeparating`,
  `MulAction.isMinimalSeparating_def`, `MulAction.isMinimalSeparating_iff`,
  `MulAction.isMinimalSeparating_iff_sdiff_singleton`,
  `MulAction.exists_isMinimalSeparating_subset_of_finite`,
  `MulAction.card_orbitRelQuotient_le_of_isSeparating`,
  `MulAction.clog_card_orbitRelQuotient_le_ncard_of_isSeparating`
* `MvPolynomial.IsSymmSeparating`, `MvPolynomial.isSymmSeparating_def`,
  `MvPolynomial.isSymmSeparating_iff`, `MvPolynomial.isSymmSeparating_iff_isSeparating`,
  `MvPolynomial.isSymmSeparating_mono`, `MvPolynomial.IsSymmMinimalSeparating`,
  `MvPolynomial.isSymmMinimalSeparating_def`, `MvPolynomial.isSymmMinimalSeparating_iff`,
  `MvPolynomial.isSymmMinimalSeparating_iff_sdiff_singleton`,
  `MvPolynomial.exists_finite_subset_forall_aeval_eq`,
  `MvPolynomial.exists_finite_isSymmSeparating_subset`,
  `MvPolynomial.exists_isSymmMinimalSeparating_subset`,
  `MvPolynomial.IsSymmMinimalSeparating.finite`,
  `MvPolynomial.isSymmSeparating_esymm_Icc_of_isDomain`, `MvPolynomial.isSymmSeparating_esymm_Icc`
* `Equiv.Perm.orbitRelQuotientDomMulActEquivSym`, `Equiv.Perm.natCard_orbitRelQuotient_domMulAct`,
  `Equiv.Perm.orbitRelQuotientEquivSym`, `Equiv.Perm.natCard_orbitRelQuotient_perm`,
  `FiniteField.natCard_orbitRelQuotient_domMulAct_fin`,
  `FiniteField.natCard_orbitRelQuotient_domMulAct_fin_one`,
  `FiniteField.natCard_orbitRelQuotient_perm_fin`,
  `FiniteField.natCard_orbitRelQuotient_perm_fin_one`,
  `FiniteField.natCard_orbitRelQuotient_perm_prod_fin`
* `FiniteField.card_orbitRelQuotient_le_pow_ncard`,
  `FiniteField.clog_card_orbitRelQuotient_le_ncard`, `FiniteField.orbitLagrangePoly`,
  `FiniteField.orbitInvariantIndicator`, `FiniteField.exists_isSeparating_invariants_card_eq_clog`,
  `FiniteField.sInf_ncard_isSeparating_eq_clog`,
  `MvPolynomial.isSymmMinimalSeparating_esymm_zmod_two_two`,
  `MvPolynomial.not_isSymmSeparating_coord_zmod_two`,
  `FiniteField.sInf_ncard_isSeparating_perm_zmod_three_two`,
  `FiniteField.sInf_ncard_isSeparating_perm_zmod_two_three`,
  `FiniteField.orbitSeparation_zmod_three_two`

## References

* Mátyás Domokos, Botond Miklósi, *Symmetric polynomials over finite fields*, arXiv:2211.08124
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. General Separating and Minimal Separating Sets -/

namespace MulAction

section Separating

/-- A subset `T : Set A` is `G`-separating with respect to `eval : V → A → R` if any two points
`v, w : V` on which every `f ∈ T` takes the same value lie in the same `G`-orbit. -/
def IsSeparating (G : Type*) {V A R : Type*} [Monoid G] [MulAction G V] (eval : V → A → R)
    (T : Set A) : Prop :=
  ∀ v w : V, (∀ f ∈ T, eval v f = eval w f) → ∃ g : G, g • v = w

/-- Definitional unfolding of `MulAction.IsSeparating`. -/
theorem isSeparating_def (G : Type*) {V A R : Type*} [Monoid G] [MulAction G V]
    (eval : V → A → R) (T : Set A) :
    IsSeparating G eval T = ∀ v w : V, (∀ f ∈ T, eval v f = eval w f) → ∃ g : G, g • v = w := rfl

@[simp, grind =]
theorem isSeparating_iff {G V A R : Type*} [Monoid G] [MulAction G V] {eval : V → A → R}
    {T : Set A} :
    IsSeparating G eval T ↔ ∀ v w : V, (∀ f ∈ T, eval v f = eval w f) → ∃ g : G, g • v = w :=
  Iff.rfl

/-- Enlarging a `G`-separating set preserves separation. -/
theorem isSeparating_mono {G V A R : Type*} [Monoid G] [MulAction G V] {eval : V → A → R}
    {T₁ T₂ : Set A} (hsub : T₁ ⊆ T₂) (hsep : IsSeparating G eval T₁) : IsSeparating G eval T₂ :=
  fun v w heq ↦ hsep v w fun f hf ↦ heq f (hsub hf)

/-- A subset `T : Set A` is minimal `G`-separating with respect to `eval : V → A → R` if it is
`G`-separating and no proper subset `T' ⊂ T` is `G`-separating. -/
def IsMinimalSeparating (G : Type*) {V A R : Type*} [Monoid G] [MulAction G V]
    (eval : V → A → R) (T : Set A) : Prop :=
  IsSeparating G eval T ∧ ∀ T' : Set A, T' ⊂ T → ¬ IsSeparating G eval T'

/-- Definitional unfolding of `MulAction.IsMinimalSeparating`. -/
theorem isMinimalSeparating_def (G : Type*) {V A R : Type*} [Monoid G] [MulAction G V]
    (eval : V → A → R) (T : Set A) :
    IsMinimalSeparating G eval T =
      (IsSeparating G eval T ∧ ∀ T' : Set A, T' ⊂ T → ¬ IsSeparating G eval T') := rfl

theorem isMinimalSeparating_iff {G V A R : Type*} [Monoid G] [MulAction G V] {eval : V → A → R}
    {T : Set A} :
    IsMinimalSeparating G eval T ↔
      IsSeparating G eval T ∧ ∀ T' : Set A, T' ⊂ T → ¬ IsSeparating G eval T' := Iff.rfl

/-- A `G`-separating set `T` is minimal separating if and only if removing any single element
`f ∈ T` destroys separation. -/
theorem isMinimalSeparating_iff_sdiff_singleton {G V A R : Type*} [Monoid G] [MulAction G V]
    {eval : V → A → R} {T : Set A} :
    IsMinimalSeparating G eval T ↔
      IsSeparating G eval T ∧ ∀ f ∈ T, ¬ IsSeparating G eval (T \ {f}) := by
  refine ⟨fun ⟨hsep, hmin⟩ ↦ ⟨hsep, fun f hf ↦ hmin (T \ {f}) ⟨Set.sdiff_subset,
      fun hsub ↦ (hsub hf).2 rfl⟩⟩, fun ⟨hsep, hsdiff⟩ ↦ ⟨hsep, fun T' hsub hsep' ↦ ?_⟩⟩
  obtain ⟨f, hfT, hfT'⟩ := Set.not_subset.mp hsub.2
  exact hsdiff f hfT (isSeparating_mono (Set.subset_sdiff_singleton hsub.1 hfT') hsep')

/-- Every finite `G`-separating set contains a minimal `G`-separating subset. -/
theorem exists_isMinimalSeparating_subset_of_finite {G V A R : Type*} [Monoid G] [MulAction G V]
    (eval : V → A → R) {T : Set A} (hT : T.Finite) (hsep : IsSeparating G eval T) :
    ∃ T' : Set A, T' ⊆ T ∧ IsMinimalSeparating G eval T' := by
  classical
  have key : ∀ (n : ℕ) (S : Finset A), S.card = n → IsSeparating G eval (S : Set A) →
      ∃ S' : Finset A, S' ⊆ S ∧ IsMinimalSeparating G eval (S' : Set A) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hS
      by_cases hmin : ∀ f ∈ S, ¬ IsSeparating G eval ((S.erase f : Finset A) : Set A)
      · refine ⟨S, Finset.Subset.refl S,
          (isMinimalSeparating_iff_sdiff_singleton (G := G)).mpr ⟨hS, fun f hf ↦ ?_⟩⟩
        have hcoe : ((S.erase f : Finset A) : Set A) = (S : Set A) \ {f} := by simp
        exact hcoe ▸ hmin f hf
      · push Not at hmin; obtain ⟨f, hfS, hSf⟩ := hmin
        obtain ⟨S', hS'sub, hS'min⟩ :=
          ih (S.erase f).card (hcard ▸ Finset.card_erase_lt_of_mem hfS) (S.erase f) rfl hSf
        exact ⟨S', hS'sub.trans (Finset.erase_subset f S), hS'min⟩
  obtain ⟨S', hS'sub, hS'min⟩ := key hT.toFinset.card hT.toFinset rfl (by simpa using hsep)
  exact ⟨(S' : Set A), fun x hx ↦ hT.mem_toFinset.mp (hS'sub hx), hS'min⟩

end Separating

section OrbitLowerBound

/-- If `T : Set A` is constant on `G`-orbits under `eval : V → A → R` and `G`-separating, then
evaluation on `T` induces an injection from `Quotient (MulAction.orbitRel G V)` into `T → R`. -/
theorem orbitRelQuotient_eval_injective_of_isSeparating {G V A R : Type*} [Group G] [MulAction G V]
    {eval : V → A → R} {T : Set A}
    (hinv : ∀ (g : G) (v : V) (f : A), f ∈ T → eval (g • v) f = eval v f)
    (hsep : IsSeparating G eval T) :
    Function.Injective (Quotient.lift (fun (v : V) (f : T) ↦ eval v f.val) fun v w h ↦
      funext fun f ↦ by
        obtain ⟨g, rfl⟩ := (orbitRel_apply (G := G)).mp h; exact hinv g w f.val f.property) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h v =>
    induction q₂ using Quotient.inductionOn with
    | h w =>
      obtain ⟨g, hgv⟩ := hsep v w fun f hf ↦ congrFun hq ⟨f, hf⟩
      refine Quotient.sound ((orbitRel_apply (G := G)).mpr ⟨g⁻¹, ?_⟩)
      change g⁻¹ • w = v; rw [← hgv, inv_smul_smul]

/-- **Orbit-counting lower bound for finite separating sets**: if `T : Set A` is finite,
constant on `G`-orbits, and `G`-separating into a finite codomain `R`, then
`Nat.card (Quotient (MulAction.orbitRel G V)) ≤ (Nat.card R) ^ T.ncard`. -/
theorem card_orbitRelQuotient_le_of_isSeparating {G V A R : Type*} [Group G] [MulAction G V]
    [Finite R] {eval : V → A → R} {T : Set A} (hT : T.Finite)
    (hinv : ∀ (g : G) (v : V) (f : A), f ∈ T → eval (g • v) f = eval v f)
    (hsep : IsSeparating G eval T) :
    Nat.card (Quotient (orbitRel G V)) ≤ (Nat.card R) ^ T.ncard := by
  have _ : Finite T := hT.to_subtype
  simpa only [Nat.card_fun, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ (orbitRelQuotient_eval_injective_of_isSeparating hinv hsep)

/-- **Ceiling-logarithm lower bound for finite separating sets**: under the hypotheses of
`MulAction.card_orbitRelQuotient_le_of_isSeparating`,
`Nat.clog (Nat.card R) (Nat.card (Quotient (MulAction.orbitRel G V))) ≤ T.ncard`. -/
theorem clog_card_orbitRelQuotient_le_ncard_of_isSeparating {G V A R : Type*} [Group G]
    [MulAction G V] [Finite R] {eval : V → A → R} {T : Set A} (hT : T.Finite)
    (hinv : ∀ (g : G) (v : V) (f : A), f ∈ T → eval (g • v) f = eval v f)
    (hsep : IsSeparating G eval T) :
    Nat.clog (Nat.card R) (Nat.card (Quotient (orbitRel G V))) ≤ T.ncard :=
  Nat.clog_le_of_le_pow (card_orbitRelQuotient_le_of_isSeparating hT hinv hsep)

end OrbitLowerBound
end MulAction

/-! ### 2. Symmetric Separating Sets, Noetherian Finiteness, and Vieta's Theorem -/

namespace Equiv.Perm.CoordAction

/-- Left coordinate-permutation action `(π • v) i = v (π⁻¹ i)`, scoped to avoid diamonds. -/
scoped instance instMulActionCoord (σ α : Type*) : MulAction (Equiv.Perm σ) (σ → α) where
  smul π v := v ∘ ⇑π⁻¹
  one_smul _ := rfl
  mul_smul π₁ π₂ v := by
    ext i; change v ((π₁ * π₂)⁻¹ i) = v (π₂⁻¹ (π₁⁻¹ i)); rw [mul_inv_rev]; rfl

@[simp]
theorem smul_apply {σ α : Type*} (π : Equiv.Perm σ) (v : σ → α) (i : σ) :
    (π • v) i = v (π⁻¹ i) := rfl

end Equiv.Perm.CoordAction

namespace MvPolynomial

namespace PermAction

/-- Domain-action `MulSemiringAction` of `(Equiv.Perm σ)ᵈᵐᵃ` on `MvPolynomial σ R`. -/
noncomputable scoped instance instMulSemiringActionDomMulActPerm (σ R : Type*) [CommSemiring R] :
    MulSemiringAction (Equiv.Perm σ)ᵈᵐᵃ (MvPolynomial σ R) where
  smul g f := rename (⇑((DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹)) f
  one_smul f := by
    have h1 : (DomMulAct.mk.symm (1 : (Equiv.Perm σ)ᵈᵐᵃ) : Equiv.Perm σ)⁻¹ = 1 := by simp
    change rename (⇑((DomMulAct.mk.symm (1 : (Equiv.Perm σ)ᵈᵐᵃ) : Equiv.Perm σ)⁻¹)) f = f
    rw [h1]; simp
  mul_smul g₁ g₂ f := by
    let π₁ : Equiv.Perm σ := DomMulAct.mk.symm g₁; let π₂ : Equiv.Perm σ := DomMulAct.mk.symm g₂
    have hm : (DomMulAct.mk.symm (g₁ * g₂) : Equiv.Perm σ)⁻¹ = π₁⁻¹ * π₂⁻¹ := by
      simp [π₁, π₂, DomMulAct.symm_mk_mul, mul_inv_rev]
    change rename (⇑((DomMulAct.mk.symm (g₁ * g₂) : Equiv.Perm σ)⁻¹)) f =
      rename (⇑π₁⁻¹) (rename (⇑π₂⁻¹) f)
    rw [hm, rename_rename]; rfl
  smul_zero g := map_zero (rename (⇑((DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹)))
  smul_add g := map_add (rename (⇑((DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹)))
  smul_one g := map_one (rename (⇑((DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹)))
  smul_mul g := map_mul (rename (⇑((DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹)))

/-- Scalar commutation of `MvPolynomial.PermAction.instMulSemiringActionDomMulActPerm` with `R`. -/
scoped instance instSMulCommClassDomMulActPerm (σ R : Type*) [CommSemiring R] :
    SMulCommClass (Equiv.Perm σ)ᵈᵐᵃ R (MvPolynomial σ R) where
  smul_comm g r f := map_smul (rename (⇑((DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹))) r f

/-- Evaluation compatibility for `(Equiv.Perm σ)ᵈᵐᵃ` acting on `σ → R` and `MvPolynomial σ R`. -/
theorem aeval_domMulAct_smul {σ R : Type*} [CommSemiring R] (g : (Equiv.Perm σ)ᵈᵐᵃ)
    (v : σ → R) (f : MvPolynomial σ R) : aeval v (g • f) = aeval (g⁻¹ • v) f :=
  aeval_rename _ _ _

/-- Fixed points of `instMulSemiringActionDomMulActPerm` are symmetric polynomials. -/
theorem mem_fixedPoints_subalgebra_domMulAct_iff {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    f ∈ FixedPoints.subalgebra R (MvPolynomial σ R) (Equiv.Perm σ)ᵈᵐᵃ ↔ f.IsSymmetric := by
  rw [FixedPoints.mem_subalgebra]
  refine ⟨fun h π ↦ ?_, fun h g ↦ h (DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹⟩
  have hsm : (DomMulAct.mk π⁻¹ : (Equiv.Perm σ)ᵈᵐᵃ) • f = rename π f := by
    change rename (⇑((DomMulAct.mk.symm (DomMulAct.mk π⁻¹) : Equiv.Perm σ)⁻¹)) f = rename π f; simp
  exact hsm ▸ h (DomMulAct.mk π⁻¹)

end PermAction

section SymmSeparating

/-- A subset `T : Set (MvPolynomial σ R)` is symmetric separating if every `f ∈ T` is symmetric
and agreeing on all `f ∈ T` implies `∃ π : Equiv.Perm σ, v ∘ ⇑π = w`. -/
def IsSymmSeparating (σ R : Type*) [CommSemiring R] (T : Set (MvPolynomial σ R)) : Prop :=
  (∀ f ∈ T, f.IsSymmetric) ∧
    ∀ v w : σ → R, (∀ f ∈ T, aeval v f = aeval w f) → ∃ π : Equiv.Perm σ, v ∘ ⇑π = w

/-- Definitional unfolding of `MvPolynomial.IsSymmSeparating`. -/
theorem isSymmSeparating_def (σ R : Type*) [CommSemiring R] (T : Set (MvPolynomial σ R)) :
    IsSymmSeparating σ R T =
      ((∀ f ∈ T, f.IsSymmetric) ∧
        ∀ v w : σ → R, (∀ f ∈ T, aeval v f = aeval w f) → ∃ π : Equiv.Perm σ, v ∘ ⇑π = w) := rfl

@[simp, grind =]
theorem isSymmSeparating_iff {σ R : Type*} [CommSemiring R] {T : Set (MvPolynomial σ R)} :
    IsSymmSeparating σ R T ↔
      (∀ f ∈ T, f.IsSymmetric) ∧
        ∀ v w : σ → R, (∀ f ∈ T, aeval v f = aeval w f) → ∃ π : Equiv.Perm σ, v ∘ ⇑π = w := Iff.rfl

/-- Bridge between `MvPolynomial.IsSymmSeparating` and `MulAction.IsSeparating` under
`(Equiv.Perm σ)ᵈᵐᵃ`. -/
theorem isSymmSeparating_iff_isSeparating {σ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial σ R)} :
    IsSymmSeparating σ R T ↔ (∀ f ∈ T, f.IsSymmetric) ∧
      MulAction.IsSeparating (Equiv.Perm σ)ᵈᵐᵃ
        (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T := by
  refine and_congr_right fun _ ↦ ?_; rw [MulAction.isSeparating_iff]
  refine forall₂_congr fun v w ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨π, hπ⟩
    exact ⟨DomMulAct.mk π, funext fun i ↦ by simpa [DomMulAct.smul_apply] using congrFun hπ i⟩
  · rintro ⟨g, hg⟩
    exact ⟨DomMulAct.mk.symm g, funext fun i ↦ by simpa [DomMulAct.smul_apply] using congrFun hg i⟩

/-- Enlarging a symmetric separating set by symmetric polynomials preserves symmetric
separation. -/
theorem isSymmSeparating_mono {σ R : Type*} [CommSemiring R] {T₁ T₂ : Set (MvPolynomial σ R)}
    (hsub : T₁ ⊆ T₂) (hsym : ∀ f ∈ T₂, f.IsSymmetric) (hsep : IsSymmSeparating σ R T₁) :
    IsSymmSeparating σ R T₂ :=
  ⟨hsym, fun v w heq ↦ hsep.2 v w fun f hf ↦ heq f (hsub hf)⟩

/-- A subset `T : Set (MvPolynomial σ R)` is minimal symmetric separating if it is symmetric
separating and no proper subset `T' ⊂ T` is symmetric separating. -/
def IsSymmMinimalSeparating (σ R : Type*) [CommSemiring R] (T : Set (MvPolynomial σ R)) : Prop :=
  IsSymmSeparating σ R T ∧ ∀ T' : Set (MvPolynomial σ R), T' ⊂ T → ¬ IsSymmSeparating σ R T'

/-- Definitional unfolding of `MvPolynomial.IsSymmMinimalSeparating`. -/
theorem isSymmMinimalSeparating_def (σ R : Type*) [CommSemiring R] (T : Set (MvPolynomial σ R)) :
    IsSymmMinimalSeparating σ R T = (IsSymmSeparating σ R T ∧
      ∀ T' : Set (MvPolynomial σ R), T' ⊂ T → ¬ IsSymmSeparating σ R T') := rfl

theorem isSymmMinimalSeparating_iff {σ R : Type*} [CommSemiring R] {T : Set (MvPolynomial σ R)} :
    IsSymmMinimalSeparating σ R T ↔ IsSymmSeparating σ R T ∧
      ∀ T' : Set (MvPolynomial σ R), T' ⊂ T → ¬ IsSymmSeparating σ R T' := Iff.rfl

/-- A symmetric separating set `T` is minimal symmetric separating if and only if removing any
single element `f ∈ T` destroys symmetric separation. -/
theorem isSymmMinimalSeparating_iff_sdiff_singleton {σ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial σ R)} :
    IsSymmMinimalSeparating σ R T ↔
      IsSymmSeparating σ R T ∧ ∀ f ∈ T, ¬ IsSymmSeparating σ R (T \ {f}) := by
  refine ⟨fun ⟨hsep, hmin⟩ ↦ ⟨hsep, fun f hf ↦ hmin (T \ {f}) ⟨Set.sdiff_subset,
      fun hsub ↦ (hsub hf).2 rfl⟩⟩, fun ⟨hsep, hsdiff⟩ ↦ ⟨hsep, fun T' hsub hsep' ↦ ?_⟩⟩
  obtain ⟨f, hfT, hfT'⟩ := Set.not_subset.mp hsub.2
  exact hsdiff f hfT (isSymmSeparating_mono (Set.subset_sdiff_singleton hsub.1 hfT')
    (fun g hg ↦ hsep.1 g hg.1) hsep')

/-- Equivalence between `MvPolynomial.IsSymmMinimalSeparating` and
`MulAction.IsMinimalSeparating` for symmetric polynomials under `(Equiv.Perm σ)ᵈᵐᵃ`. -/
theorem isSymmMinimalSeparating_iff_isMinimalSeparating {σ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial σ R)} :
    IsSymmMinimalSeparating σ R T ↔ (∀ f ∈ T, f.IsSymmetric) ∧
      MulAction.IsMinimalSeparating (Equiv.Perm σ)ᵈᵐᵃ
        (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T := by
  rw [isSymmMinimalSeparating_iff, MulAction.isMinimalSeparating_iff,
    isSymmSeparating_iff_isSeparating]
  exact ⟨fun ⟨⟨hsym, hsep⟩, hmin⟩ ↦ ⟨hsym, hsep, fun T' hsub hsep' ↦ hmin T' hsub
      (isSymmSeparating_iff_isSeparating.mpr ⟨fun g hg ↦ hsym g (hsub.1 hg), hsep'⟩)⟩,
    fun ⟨hsym, hsep, hmin⟩ ↦ ⟨⟨hsym, hsep⟩, fun T' hsub hsep' ↦ hmin T' hsub
      (isSymmSeparating_iff_isSeparating.mp hsep').2⟩⟩

end SymmSeparating

section NoetherianFiniteness

/-- **Hilbert basis finite-fiber extraction**: over any Noetherian commutative ring `R` and
finite variable type `σ`, every set `T : Set (MvPolynomial σ R)` has a finite subset `T' ⊆ T`
with the same evaluation fibers on `σ → R` (proved via the diagonal difference ideal
`Ideal.span {rename Sum.inl f - rename Sum.inr f | f ∈ T}` in `MvPolynomial (σ ⊕ σ) R`). -/
theorem exists_finite_subset_forall_aeval_eq {σ R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] (T : Set (MvPolynomial σ R)) :
    ∃ T' : Set (MvPolynomial σ R), T'.Finite ∧ T' ⊆ T ∧
      ∀ v w : σ → R, (∀ f ∈ T', aeval v f = aeval w f) → ∀ f ∈ T, aeval v f = aeval w f := by
  classical
  let diffMap : MvPolynomial σ R → MvPolynomial (σ ⊕ σ) R :=
    fun f ↦ rename Sum.inl f - rename Sum.inr f
  let S : Set (MvPolynomial (σ ⊕ σ) R) := {p | ∃ f ∈ T, diffMap f = p}
  obtain ⟨s', hs'S, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).mp (IsNoetherian.noetherian (Ideal.span S))
  choose g hgT hgd using fun p : s' ↦ hs'S p.property
  refine ⟨Set.range g, Set.finite_range g, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact hgT p
  · intro v w heq f hfT
    let φ : MvPolynomial (σ ⊕ σ) R →ₐ[R] R := aeval (Sum.elim v w)
    have hker_sub : (s' : Set (MvPolynomial (σ ⊕ σ) R)) ⊆ RingHom.ker φ.toRingHom := fun p hp ↦ by
      have hp_eq : diffMap (g ⟨p, hp⟩) = p := hgd ⟨p, hp⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hp_eq]
      simp only [diffMap, map_sub, φ, aeval_rename]
      change aeval v (g ⟨p, hp⟩) - aeval w (g ⟨p, hp⟩) = 0
      rw [heq (g ⟨p, hp⟩) ⟨⟨p, hp⟩, rfl⟩, sub_self]
    have hker : Ideal.span S ≤ RingHom.ker φ.toRingHom :=
      hspan.le.trans (Ideal.span_le.mpr hker_sub)
    have hzero : φ (diffMap f) = 0 := by
      simpa [RingHom.mem_ker] using hker (Ideal.subset_span ⟨f, hfT, rfl⟩)
    simp only [diffMap, map_sub, φ, aeval_rename] at hzero; exact sub_eq_zero.mp hzero

/-- **Finite separating subset theorem (general actions)**: over a Noetherian commutative ring `R`
and finite variable type `σ`, every `G`-separating set `T` contains a finite separating subset. -/
theorem exists_finite_isSeparating_subset {G σ R : Type*} [Monoid G] [MulAction G (σ → R)]
    [CommRing R] [IsNoetherianRing R] [Finite σ] {T : Set (MvPolynomial σ R)}
    (hT : MulAction.IsSeparating G (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T) :
    ∃ T' : Set (MvPolynomial σ R), T'.Finite ∧ T' ⊆ T ∧
      MulAction.IsSeparating G (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T' :=
  let ⟨T', hfin, hsub, heq⟩ := exists_finite_subset_forall_aeval_eq T
  ⟨T', hfin, hsub, fun v w hvw ↦ hT v w (heq v w hvw)⟩

/-- **Minimal separating subset theorem (general actions)**: over a Noetherian commutative ring `R`
and finite variable type `σ`, every `G`-separating set `T` contains a minimal separating subset. -/
theorem exists_isMinimalSeparating_subset {G σ R : Type*} [Monoid G] [MulAction G (σ → R)]
    [CommRing R] [IsNoetherianRing R] [Finite σ] {T : Set (MvPolynomial σ R)}
    (hT : MulAction.IsSeparating G (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T) :
    ∃ T' : Set (MvPolynomial σ R), T' ⊆ T ∧
      MulAction.IsMinimalSeparating G (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T' :=
  let ⟨_, hfin, hsub, hsep₀⟩ := exists_finite_isSeparating_subset hT
  let ⟨T', hT'sub, hmin⟩ := MulAction.exists_isMinimalSeparating_subset_of_finite (G := G)
    (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) hfin hsep₀
  ⟨T', hT'sub.trans hsub, hmin⟩

/-- Every minimal `G`-separating set in `MvPolynomial σ R` over a Noetherian commutative ring `R`
and finite variable type `σ` is finite. -/
theorem finite_of_isMinimalSeparating {G σ R : Type*} [Monoid G] [MulAction G (σ → R)]
    [CommRing R] [IsNoetherianRing R] [Finite σ] {T : Set (MvPolynomial σ R)}
    (hT : MulAction.IsMinimalSeparating G
      (fun (v : σ → R) (f : MvPolynomial σ R) ↦ aeval v f) T) : T.Finite := by
  obtain ⟨T', hfin, hsub, hsep'⟩ := exists_finite_isSeparating_subset hT.1
  exact if heq : T' = T then heq ▸ hfin
    else False.elim (hT.2 T' (ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩) hsep')

/-- **Hilbert finite separating subset theorem (symmetric case)**: over any Noetherian commutative
ring `R` and finite variable type `σ`, every symmetric separating set contains a finite one. -/
theorem exists_finite_isSymmSeparating_subset {σ R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] {T : Set (MvPolynomial σ R)} (hT : IsSymmSeparating σ R T) :
    ∃ T' : Set (MvPolynomial σ R), T'.Finite ∧ T' ⊆ T ∧ IsSymmSeparating σ R T' :=
  let ⟨T', hfin, hsub, heq⟩ := exists_finite_subset_forall_aeval_eq T
  ⟨T', hfin, hsub, ⟨fun f hf ↦ hT.1 f (hsub hf), fun v w hvw ↦ hT.2 v w (heq v w hvw)⟩⟩

/-- **Existence of minimal symmetric separating subsets** over any Noetherian commutative ring `R`
and finite variable type `σ`. -/
theorem exists_isSymmMinimalSeparating_subset {σ R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] {T : Set (MvPolynomial σ R)} (hT : IsSymmSeparating σ R T) :
    ∃ T' : Set (MvPolynomial σ R), T' ⊆ T ∧ IsSymmMinimalSeparating σ R T' :=
  let ⟨hsym, hsep⟩ := isSymmSeparating_iff_isSeparating.mp hT
  let ⟨T', hsub, hmin⟩ := exists_isMinimalSeparating_subset hsep
  ⟨T', hsub, isSymmMinimalSeparating_iff_isMinimalSeparating.mpr
    ⟨fun f hf ↦ hsym f (hsub hf), hmin⟩⟩

/-- **Finiteness of minimal symmetric separating sets** over any Noetherian commutative ring `R`
and finite variable type `σ`. -/
theorem IsSymmMinimalSeparating.finite {σ R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] {T : Set (MvPolynomial σ R)} (hT : IsSymmMinimalSeparating σ R T) : T.Finite :=
  finite_of_isMinimalSeparating (isSymmMinimalSeparating_iff_isMinimalSeparating.mp hT).2
end NoetherianFiniteness

section ElementarySymmetric

/-- Over any commutative integral domain `R`, the elementary symmetric polynomials
`{esymm (Fin n) R k | k ∈ Set.Icc 1 n}` form a separating set of symmetric polynomials. -/
theorem isSymmSeparating_esymm_Icc_of_isDomain {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) :
    IsSymmSeparating (Fin n) R {esymm (Fin n) R k | k ∈ Set.Icc 1 n} := by
  refine ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨k, -, rfl⟩; exact esymm_isSymmetric (Fin n) R k
  · let sv : Multiset R := Finset.univ.val.map v
    let sw : Multiset R := Finset.univ.val.map w
    have hcard_v : Multiset.card sv = n := by
      rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
    have hcard_w : Multiset.card sw = n := by
      rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
    have hprod_eq : (sv.map fun t : R ↦ Polynomial.X - Polynomial.C t).prod =
        (sw.map fun t : R ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcard_v, hcard_w]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · have hjIcc : j ∈ Set.Icc 1 n :=
          ⟨Nat.one_le_iff_ne_zero.mpr hj0, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
        have hes : sv.esymm j = sw.esymm j := by
          rw [← aeval_esymm_eq_multiset_esymm (Fin n) R, ← aeval_esymm_eq_multiset_esymm (Fin n) R]
          exact heq (esymm (Fin n) R j) ⟨j, hjIcc, rfl⟩
        rw [hes]
    have hroots : sv = sw := by simpa using congrArg Polynomial.roots hprod_eq
    have hsv : sv = (Sym.ofFn v : Multiset R) := by
      change Finset.univ.val.map v = _
      rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    have hsw : sw = (Sym.ofFn w : Multiset R) := by
      change Finset.univ.val.map w = _
      rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    exact Sym.ofFn_eq_ofFn_iff.mp (Sym.coe_injective (hsv.symm.trans (hroots.trans hsw)))

/-- Over any field `F`, the elementary symmetric polynomials `{esymm (Fin n) F k | k ∈ Set.Icc 1 n}`
form a separating set of symmetric polynomials. -/
theorem isSymmSeparating_esymm_Icc (F : Type*) [Field F] (n : ℕ) :
    IsSymmSeparating (Fin n) F {esymm (Fin n) F k | k ∈ Set.Icc 1 n} :=
  isSymmSeparating_esymm_Icc_of_isDomain n

end ElementarySymmetric
end MvPolynomial

/-! ### 3. Orbit Count Formula for Symmetric Group Coordinate Actions -/

namespace Equiv.Perm

/-- Bijection between the `(Equiv.Perm (Fin n))ᵈᵐᵃ`-orbit space on `Fin n → α` and `Sym α n`,
sending the orbit of `v : Fin n → α` to `Sym.ofFn v`. -/
noncomputable def orbitRelQuotientDomMulActEquivSym (n : ℕ) (α : Type*) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α)) ≃ Sym α n where
  toFun := Quotient.lift Sym.ofFn fun x y h ↦ by
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)).mp h
    refine (Sym.ofFn_eq_ofFn_iff.mpr ⟨DomMulAct.mk.symm g, funext fun i ↦ ?_⟩).symm
    simpa [DomMulAct.smul_apply] using congrFun hg i
  invFun s := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α))
    (Classical.choose (Sym.ofFn_surjective s))
  left_inv q := Quotient.inductionOn q fun v ↦ by
    dsimp only
    obtain ⟨π, hπ⟩ := Sym.ofFn_eq_ofFn_iff.mp
      (Classical.choose_spec (Sym.ofFn_surjective (Sym.ofFn v))).symm
    exact Quotient.sound ((MulAction.orbitRel_apply (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)).mpr
      ⟨DomMulAct.mk π, funext fun i ↦ by simpa [DomMulAct.smul_apply] using congrFun hπ i⟩)
  right_inv s := Classical.choose_spec (Sym.ofFn_surjective s)

@[simp]
theorem orbitRelQuotientDomMulActEquivSym_mk (n : ℕ) (α : Type*) (v : Fin n → α) :
    orbitRelQuotientDomMulActEquivSym n α
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α)) v) = Sym.ofFn v := rfl

/-- Exact number of `(Equiv.Perm (Fin n))ᵈᵐᵃ`-orbits on `Fin n → α`:
`(Nat.card α + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_domMulAct (n : ℕ) (α : Type*) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α))) =
      (Nat.card α + n - 1).choose n := by
  rw [Nat.card_congr (orbitRelQuotientDomMulActEquivSym n α), Sym.natCard_sym_eq_choose]

/-- Bijection between the `Equiv.Perm (Fin n)`-orbit space on `Fin n → α` and `Sym α n` for any
coordinate-permutation action satisfying `π • v = v ∘ ⇑π⁻¹`. -/
noncomputable def orbitRelQuotientEquivSym (n : ℕ) (α : Type*)
    [MulAction (Equiv.Perm (Fin n)) (Fin n → α)]
    (hsmul : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n → α), π • v = v ∘ ⇑π⁻¹) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → α)) ≃ Sym α n where
  toFun := Quotient.lift Sym.ofFn fun x y h ↦ by
    obtain ⟨π, hπ⟩ := (MulAction.orbitRel_apply (G := Equiv.Perm (Fin n))).mp h
    exact (Sym.ofFn_eq_ofFn_iff.mpr
      ⟨π⁻¹, funext fun i ↦ congrFun ((hsmul π y).symm.trans hπ) i⟩).symm
  invFun s := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → α))
    (Classical.choose (Sym.ofFn_surjective s))
  left_inv q := Quotient.inductionOn q fun v ↦ by
    dsimp only
    obtain ⟨π, hπ⟩ := Sym.ofFn_eq_ofFn_iff.mp
      (Classical.choose_spec (Sym.ofFn_surjective (Sym.ofFn v))).symm
    refine Quotient.sound ((MulAction.orbitRel_apply (G := Equiv.Perm (Fin n))).mpr ⟨π⁻¹, ?_⟩)
    change π⁻¹ • _ = _; rwa [hsmul, inv_inv]
  right_inv s := Classical.choose_spec (Sym.ofFn_surjective s)

@[simp]
theorem orbitRelQuotientEquivSym_mk (n : ℕ) (α : Type*)
    [MulAction (Equiv.Perm (Fin n)) (Fin n → α)]
    (hsmul : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n → α), π • v = v ∘ ⇑π⁻¹) (v : Fin n → α) :
    orbitRelQuotientEquivSym n α hsmul
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → α)) v) = Sym.ofFn v := rfl

/-- Exact number of `Equiv.Perm (Fin n)`-orbits on `Fin n → α` for any action satisfying
`π • v = v ∘ ⇑π⁻¹`: `(Nat.card α + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_perm (n : ℕ) (α : Type*)
    [MulAction (Equiv.Perm (Fin n)) (Fin n → α)]
    (hsmul : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n → α), π • v = v ∘ ⇑π⁻¹) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → α))) =
      (Nat.card α + n - 1).choose n := by
  rw [Nat.card_congr (orbitRelQuotientEquivSym n α hsmul), Sym.natCard_sym_eq_choose]
end Equiv.Perm

namespace FiniteField

/-- **Symmetric-group orbit count on `Fin n → (Fin m → F)`** (`DomMulAct` action):
`(Nat.card F ^ m + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_domMulAct_fin (F : Type*) (n m : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → (Fin m → F)))) =
      (Nat.card F ^ m + n - 1).choose n := by
  rw [Equiv.Perm.natCard_orbitRelQuotient_domMulAct, Nat.card_fun, Nat.card_fin]

/-- Specialization of `FiniteField.natCard_orbitRelQuotient_domMulAct_fin` at `m = 1`:
`(Nat.card F + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_domMulAct_fin_one (F : Type*) (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → (Fin 1 → F)))) =
      (Nat.card F + n - 1).choose n := by
  simpa using natCard_orbitRelQuotient_domMulAct_fin F n 1

/-- **Symmetric-group orbit count on `Fin n → (Fin m → F)`** for any `MulAction` satisfying
`π • v = v ∘ ⇑π⁻¹`: `(Nat.card F ^ m + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_perm_fin (F : Type*) (n m : ℕ)
    [MulAction (Equiv.Perm (Fin n)) (Fin n → (Fin m → F))]
    (hsmul : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n → (Fin m → F)), π • v = v ∘ ⇑π⁻¹) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → (Fin m → F)))) =
      (Nat.card F ^ m + n - 1).choose n := by
  rw [Equiv.Perm.natCard_orbitRelQuotient_perm n (Fin m → F) hsmul, Nat.card_fun, Nat.card_fin]

/-- Specialization of `FiniteField.natCard_orbitRelQuotient_perm_fin` at `m = 1`:
`(Nat.card F + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_perm_fin_one (F : Type*) (n : ℕ)
    [MulAction (Equiv.Perm (Fin n)) (Fin n → (Fin 1 → F))]
    (hsmul : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n → (Fin 1 → F)), π • v = v ∘ ⇑π⁻¹) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → (Fin 1 → F)))) =
      (Nat.card F + n - 1).choose n := by
  simpa using natCard_orbitRelQuotient_perm_fin F n 1 hsmul

section PermProdOrbit
open scoped Equiv.Perm.CoordAction

/-- **Symmetric-group orbit count on `Fin n × Fin m → F`** for any `MulAction` permuting the
first coordinate (`(π • v) (i, j) = v (π⁻¹ i, j)`): `(Nat.card F ^ m + n - 1).choose n`. -/
theorem natCard_orbitRelQuotient_perm_prod_fin (F : Type*) (n m : ℕ)
    [MulAction (Equiv.Perm (Fin n)) (Fin n × Fin m → F)]
    (hsmul : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n × Fin m → F) (i : Fin n) (j : Fin m),
      (π • v) (i, j) = v (π⁻¹ i, j)) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n × Fin m → F))) =
      (Nat.card F ^ m + n - 1).choose n := by
  have heq : Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n × Fin m → F)) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → (Fin m → F))) := by
    refine Quotient.congr (Equiv.curry (Fin n) (Fin m) F) fun v w ↦ ?_
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨π, hπ⟩ ↦ ⟨π, funext₂ fun i j ↦ by
        simpa [Equiv.Perm.CoordAction.smul_apply, hsmul] using congrFun hπ (i, j)⟩,
      fun ⟨π, hπ⟩ ↦ ⟨π, funext fun ⟨i, j⟩ ↦ by
        simpa [Equiv.Perm.CoordAction.smul_apply, hsmul] using congrFun (congrFun hπ i) j⟩⟩
  rw [Nat.card_congr heq]
  exact natCard_orbitRelQuotient_perm_fin F n m fun _ _ ↦ rfl

end PermProdOrbit

/-! ### 4. Kemper–Lopatin–Reimers Theorem over Finite Fields -/

section KLR
open MvPolynomial

/-- **Lower bound (Kemper–Lopatin–Reimers)**: any finite `G`-separating set
`T : Set (MvPolynomial ι F)` whose polynomials are constant on `G`-orbits satisfies
`Nat.card (Quotient (MulAction.orbitRel G (ι → F))) ≤ (Nat.card F) ^ T.ncard`. -/
theorem card_orbitRelQuotient_le_pow_ncard {F ι G : Type*} [Field F] [Finite F] [Group G]
    [MulAction G (ι → F)] {T : Set (MvPolynomial ι F)} (hT : T.Finite)
    (hinv : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      f ∈ T → MvPolynomial.aeval (g • v) f = MvPolynomial.aeval v f)
    (hsep : MulAction.IsSeparating G
      (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T) :
    Nat.card (Quotient (MulAction.orbitRel G (ι → F))) ≤ (Nat.card F) ^ T.ncard :=
  MulAction.card_orbitRelQuotient_le_of_isSeparating hT hinv hsep

/-- **Ceiling-logarithm lower bound (Kemper–Lopatin–Reimers)**: under the hypotheses of
`FiniteField.card_orbitRelQuotient_le_pow_ncard`,
`Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F)))) ≤ T.ncard`. -/
theorem clog_card_orbitRelQuotient_le_ncard {F ι G : Type*} [Field F] [Finite F] [Group G]
    [MulAction G (ι → F)] {T : Set (MvPolynomial ι F)} (hT : T.Finite)
    (hinv : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      f ∈ T → MvPolynomial.aeval (g • v) f = MvPolynomial.aeval v f)
    (hsep : MulAction.IsSeparating G
      (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T) :
    Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F)))) ≤ T.ncard :=
  MulAction.clog_card_orbitRelQuotient_le_ncard_of_isSeparating hT hinv hsep

private lemma aeval_smul_eq_of_mem_fixedPoints {F ι G : Type*} [Field F] [Group G]
    [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    [SMulCommClass G F (MvPolynomial ι F)]
    (hcompat : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      MvPolynomial.aeval v (g • f) = MvPolynomial.aeval (g⁻¹ • v) f)
    {f : MvPolynomial ι F} (hf : f ∈ FixedPoints.subalgebra F (MvPolynomial ι F) G)
    (g : G) (v : ι → F) : MvPolynomial.aeval (g • v) f = MvPolynomial.aeval v f := by
  have hc := hcompat g⁻¹ v f
  rw [(FixedPoints.mem_subalgebra.mp hf) g⁻¹, inv_inv] at hc; exact hc.symm

/-- **Invariant ceiling-logarithm lower bound**: for any finite `G`-separating subset
`T ⊆ FixedPoints.subalgebra F (MvPolynomial ι F) G` under a compatible action,
`Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F)))) ≤ T.ncard`. -/
theorem clog_card_orbitRelQuotient_le_ncard_of_subset_fixedPoints {F ι G : Type*} [Field F]
    [Finite F] [Group G] [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    [SMulCommClass G F (MvPolynomial ι F)]
    (hcompat : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      MvPolynomial.aeval v (g • f) = MvPolynomial.aeval (g⁻¹ • v) f)
    {T : Set (MvPolynomial ι F)} (hT : T.Finite)
    (hTsub : T ⊆ (FixedPoints.subalgebra F (MvPolynomial ι F) G : Set (MvPolynomial ι F)))
    (hsep : MulAction.IsSeparating G
      (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T) :
    Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F)))) ≤ T.ncard :=
  clog_card_orbitRelQuotient_le_ncard hT
    (fun g v _ hfT ↦ aeval_smul_eq_of_mem_fixedPoints hcompat (hTsub hfT) g v) hsep

/-- Explicit Lagrange indicator polynomial for a `G`-orbit `O` in `ι → F` over a finite field `F`:
`q_O = ∑ u ∈ O, ∏ i, (1 - (X i - C (u i)) ^ (Nat.card F - 1))`. -/
noncomputable def orbitLagrangePoly (F : Type*) {ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [MulAction G (ι → F)] (O : Quotient (MulAction.orbitRel G (ι → F))) :
    MvPolynomial ι F :=
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι; let _ := Classical.decEq (Quotient (MulAction.orbitRel G (ι → F)))
  ∑ u ∈ (Finset.univ : Finset (ι → F)).filter
      (fun u ↦ Quotient.mk (MulAction.orbitRel G (ι → F)) u = O),
    ∏ i : ι, (1 - (X i - C (u i)) ^ (Nat.card F - 1))

/-- Definitional unfolding of `FiniteField.orbitLagrangePoly`. -/
theorem orbitLagrangePoly_def (F : Type*) {ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [MulAction G (ι → F)] (O : Quotient (MulAction.orbitRel G (ι → F))) :
    orbitLagrangePoly F O =
      let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite ι
      let _ := Classical.decEq ι; let _ := Classical.decEq (Quotient (MulAction.orbitRel G (ι → F)))
      ∑ u ∈ (Finset.univ : Finset (ι → F)).filter
          (fun u ↦ Quotient.mk (MulAction.orbitRel G (ι → F)) u = O),
        ∏ i : ι, (1 - (X i - C (u i)) ^ (Nat.card F - 1)) := rfl

@[simp]
theorem eval_orbitLagrangePoly {F ι G : Type*} [Field F] [Finite F] [Finite ι] [Group G]
    [MulAction G (ι → F)] [DecidableEq (Quotient (MulAction.orbitRel G (ι → F)))]
    (O : Quotient (MulAction.orbitRel G (ι → F))) (v : ι → F) :
    eval v (orbitLagrangePoly F O) =
      if Quotient.mk (MulAction.orbitRel G (ι → F)) v = O then (1 : F) else 0 := by
  classical
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite ι
  have hsub_ne : Fintype.card F - 1 ≠ 0 := by
    have hcard_gt_one : 1 < Fintype.card F := Fintype.one_lt_card; omega
  have hterm : ∀ u : ι → F,
      (∏ i : ι, (1 - (v i - u i) ^ (Nat.card F - 1))) = if u = v then (1 : F) else 0 := fun u ↦ by
    by_cases huv : u = v
    · subst huv; simp [zero_pow hsub_ne]
    · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, u i ≠ v i := by
        by_contra hall; push Not at hall; exact huv (funext hall)
      have hpow : (v i₀ - u i₀) ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one (v i₀ - u i₀) (sub_ne_zero.mpr hi₀.symm)
      rw [ite_eq_right huv]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hpow, sub_self])
  have heval : eval v (orbitLagrangePoly F O) =
      ∑ u ∈ (Finset.univ : Finset (ι → F)).filter
          (fun u ↦ Quotient.mk (MulAction.orbitRel G (ι → F)) u = O),
        if u = v then (1 : F) else 0 := by
    rw [orbitLagrangePoly_def]; simp only [map_sum, map_prod, map_sub, map_one, map_pow, eval_X,
      eval_C]; refine Finset.sum_congr (by ext u; simp) fun u _ ↦ ?_; convert hterm u
  rw [heval]
  by_cases hv : Quotient.mk (MulAction.orbitRel G (ι → F)) v = O
  · rw [ite_eq_left hv]
    exact (Finset.sum_eq_single v (fun u _ huv ↦ ite_eq_right huv) fun hnot ↦
      False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))).trans (ite_eq_left rfl)
  · rw [ite_eq_right hv]; refine Finset.sum_eq_zero fun u hu ↦ ite_eq_right ?_
    rintro rfl; exact hv (Finset.mem_filter.mp hu).2

theorem aeval_orbitLagrangePoly {F ι G : Type*} [Field F] [Finite F] [Finite ι] [Group G]
    [MulAction G (ι → F)] [DecidableEq (Quotient (MulAction.orbitRel G (ι → F)))]
    (O : Quotient (MulAction.orbitRel G (ι → F))) (v : ι → F) :
    aeval v (orbitLagrangePoly F O) =
      if Quotient.mk (MulAction.orbitRel G (ι → F)) v = O then (1 : F) else 0 := by
  simp

/-- `G`-invariant orbit indicator polynomial `f_O = ∏ g : G, g • q_O` built by multiplicative
orbit averaging of `FiniteField.orbitLagrangePoly`. -/
noncomputable def orbitInvariantIndicator (F : Type*) {ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [Finite G] [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    (O : Quotient (MulAction.orbitRel G (ι → F))) : MvPolynomial ι F :=
  let _ := Fintype.ofFinite G; ∏ g : G, g • orbitLagrangePoly F O

/-- Definitional unfolding of `FiniteField.orbitInvariantIndicator`. -/
theorem orbitInvariantIndicator_def (F : Type*) {ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [Finite G] [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    (O : Quotient (MulAction.orbitRel G (ι → F))) :
    orbitInvariantIndicator F O = let _ := Fintype.ofFinite G; ∏ g : G, g • orbitLagrangePoly F O :=
  rfl

/-- Every `FiniteField.orbitInvariantIndicator` lies in
`FixedPoints.subalgebra F (MvPolynomial ι F) G`. -/
theorem orbitInvariantIndicator_mem_fixedPoints {F ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [Finite G] [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    [SMulCommClass G F (MvPolynomial ι F)] (O : Quotient (MulAction.orbitRel G (ι → F))) :
    orbitInvariantIndicator F O ∈ FixedPoints.subalgebra F (MvPolynomial ι F) G := by
  rw [FixedPoints.mem_subalgebra]; intro g'; let _ := Fintype.ofFinite G
  rw [orbitInvariantIndicator_def]
  change g' • ∏ g : G, g • orbitLagrangePoly F O = ∏ g : G, g • orbitLagrangePoly F O
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (Equiv.mulLeft g') _ _ fun g ↦ by simp [mul_smul]

/-- Evaluating `FiniteField.orbitInvariantIndicator` at `v : ι → F` yields `1` on the orbit `O`
and `0` outside `O`. -/
theorem aeval_orbitInvariantIndicator {F ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [Finite G] [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    [DecidableEq (Quotient (MulAction.orbitRel G (ι → F)))]
    (hcompat : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      MvPolynomial.aeval v (g • f) = MvPolynomial.aeval (g⁻¹ • v) f)
    (O : Quotient (MulAction.orbitRel G (ι → F))) (v : ι → F) :
    aeval v (orbitInvariantIndicator F O) =
      if Quotient.mk (MulAction.orbitRel G (ι → F)) v = O then (1 : F) else 0 := by
  let _ := Fintype.ofFinite G; rw [orbitInvariantIndicator_def]
  change aeval v (∏ g : G, g • orbitLagrangePoly F O) = _; rw [map_prod]
  have hconst : ∀ g : G, aeval v (g • orbitLagrangePoly F O) =
      if Quotient.mk (MulAction.orbitRel G (ι → F)) v = O then (1 : F) else 0 := fun g ↦ by
    rw [hcompat, aeval_orbitLagrangePoly, MulAction.orbitRel.Quotient.quotient_smul_eq]
  simp_rw [hconst, Finset.prod_const, Finset.card_univ]
  split_ifs <;> [exact one_pow _; exact zero_pow Fintype.card_ne_zero]

/-- **Kemper–Lopatin–Reimers constructive upper bound (2022, Theorem 1.1)**: over any finite
field `F`, there exists a finite separating set `T ⊆ FixedPoints.subalgebra F (MvPolynomial ι F) G`
whose cardinality equals
`Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F))))`. -/
theorem exists_isSeparating_invariants_card_eq_clog {F ι G : Type*} [Field F] [Finite F]
    [Finite ι] [Group G] [Finite G] [MulAction G (ι → F)]
    [MulSemiringAction G (MvPolynomial ι F)] [SMulCommClass G F (MvPolynomial ι F)]
    (hcompat : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      MvPolynomial.aeval v (g • f) = MvPolynomial.aeval (g⁻¹ • v) f) :
    ∃ T : Set (MvPolynomial ι F), T.Finite ∧
      T ⊆ (FixedPoints.subalgebra F (MvPolynomial ι F) G : Set (MvPolynomial ι F)) ∧
      MulAction.IsSeparating G
        (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T ∧
      T.ncard = Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F)))) := by
  classical
  let Ω := Quotient (MulAction.orbitRel G (ι → F))
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite (ι → F)
  let _ : Fintype Ω := @Fintype.ofFinite Ω (Finite.of_surjective _ Quotient.mk_surjective)
  let r : ℕ := Nat.clog (Nat.card F) (Nat.card Ω)
  have hq : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hle_pow : Nat.card Ω ≤ Nat.card F ^ r := Nat.le_pow_clog hq (Nat.card Ω)
  have hle_fin : Fintype.card Ω ≤ Fintype.card (Fin r → F) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hle_pow
  let enc : Ω → (Fin r → F) := fun ω ↦
    (Fintype.equivFin (Fin r → F)).symm (Fin.castLE hle_fin (Fintype.equivFin Ω ω))
  have henc_inj : Function.Injective enc := fun ω₁ ω₂ h ↦ by
    have h1 := (Fintype.equivFin (Fin r → F)).symm.injective h
    have h2 : (Fin.castLE hle_fin (Fintype.equivFin Ω ω₁)).val =
        (Fin.castLE hle_fin (Fintype.equivFin Ω ω₂)).val := congrArg Fin.val h1
    exact (Fintype.equivFin Ω).injective (Fin.ext h2)
  let p : Fin r → MvPolynomial ι F := fun j ↦ ∑ O : Ω, (enc O j) • orbitInvariantIndicator F O
  let T : Set (MvPolynomial ι F) := Set.range p
  have hT_fin : T.Finite := Set.finite_range p
  have hT_sub : T ⊆ (FixedPoints.subalgebra F (MvPolynomial ι F) G : Set (MvPolynomial ι F)) := by
    rintro _ ⟨j, rfl⟩
    exact Subalgebra.sum_mem _ fun O _ ↦ Subalgebra.smul_mem _
      (orbitInvariantIndicator_mem_fixedPoints O) _
  have hT_eval : ∀ (j : Fin r) (v : ι → F),
      aeval v (p j) = enc (Quotient.mk (MulAction.orbitRel G (ι → F)) v) j := fun j v ↦ by
    simp only [p, map_sum, map_smul, aeval_orbitInvariantIndicator hcompat, smul_eq_mul]
    rw [Finset.sum_eq_single (Quotient.mk (MulAction.orbitRel G (ι → F)) v)]
    · simp
    · intro O _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hT_sep : MulAction.IsSeparating G
      (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T := fun v w hvw ↦ by
    have henc_eq : enc (Quotient.mk (MulAction.orbitRel G (ι → F)) v) =
        enc (Quotient.mk (MulAction.orbitRel G (ι → F)) w) :=
      funext fun j ↦ (hT_eval j v).symm.trans ((hvw (p j) ⟨j, rfl⟩).trans (hT_eval j w))
    obtain ⟨g, hgv⟩ := (MulAction.orbitRel_apply (G := G)).mp (Quotient.exact (henc_inj henc_eq))
    exact ⟨g⁻¹, by rw [← hgv, inv_smul_smul]⟩
  have hT_le : T.ncard ≤ r := by
    have hcard_range : T.ncard ≤ Nat.card (Fin r) := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_surjective (Set.rangeFactorization p)
        Set.rangeFactorization_surjective
    simpa only [Nat.card_fin] using hcard_range
  exact ⟨T, hT_fin, hT_sub, hT_sep, le_antisymm hT_le
    (clog_card_orbitRelQuotient_le_ncard_of_subset_fixedPoints hcompat hT_fin hT_sub hT_sep)⟩

/-- **Kemper–Lopatin–Reimers exact minimum cardinality formula (2022, Theorem 1.1)**:
over any finite field `F`, the minimum cardinality of a finite `G`-separating set of invariant
polynomials in `FixedPoints.subalgebra F (MvPolynomial ι F) G` equals
`Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F))))`. -/
theorem sInf_ncard_isSeparating_eq_clog {F ι G : Type*} [Field F] [Finite F] [Finite ι]
    [Group G] [Finite G] [MulAction G (ι → F)] [MulSemiringAction G (MvPolynomial ι F)]
    [SMulCommClass G F (MvPolynomial ι F)]
    (hcompat : ∀ (g : G) (v : ι → F) (f : MvPolynomial ι F),
      MvPolynomial.aeval v (g • f) = MvPolynomial.aeval (g⁻¹ • v) f) :
    sInf {k : ℕ | ∃ T : Set (MvPolynomial ι F), T.Finite ∧
      T ⊆ (FixedPoints.subalgebra F (MvPolynomial ι F) G : Set (MvPolynomial ι F)) ∧
      MulAction.IsSeparating G
        (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T ∧ T.ncard = k} =
      Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F)))) := by
  let r := Nat.clog (Nat.card F) (Nat.card (Quotient (MulAction.orbitRel G (ι → F))))
  let S : Set ℕ := {k : ℕ | ∃ T : Set (MvPolynomial ι F), T.Finite ∧
    T ⊆ (FixedPoints.subalgebra F (MvPolynomial ι F) G : Set (MvPolynomial ι F)) ∧
    MulAction.IsSeparating G
      (fun (v : ι → F) (f : MvPolynomial ι F) ↦ MvPolynomial.aeval v f) T ∧ T.ncard = k}
  have hr : r ∈ S := exists_isSeparating_invariants_card_eq_clog hcompat
  refine le_antisymm (Nat.sInf_le hr) (le_csInf ⟨r, hr⟩ ?_)
  rintro k ⟨T, hTfin, hTsub, hTsep, rfl⟩
  exact clog_card_orbitRelQuotient_le_ncard_of_subset_fixedPoints hcompat hTfin hTsub hTsep
end KLR
end FiniteField

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

namespace MvPolynomial

/-- **Concrete `[Nontrivial]` minimal symmetric separating witness**: over `ZMod 2`, the set
`{esymm (Fin 2) (ZMod 2) 1, esymm (Fin 2) (ZMod 2) 2}` is minimal symmetric separating. -/
theorem isSymmMinimalSeparating_esymm_zmod_two_two :
    IsSymmMinimalSeparating (Fin 2) (ZMod 2)
      {esymm (Fin 2) (ZMod 2) 1, esymm (Fin 2) (ZMod 2) 2} := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hIcc : {esymm (Fin 2) (ZMod 2) k | k ∈ Set.Icc 1 2} =
      ({esymm (Fin 2) (ZMod 2) 1, esymm (Fin 2) (ZMod 2) 2} :
        Set (MvPolynomial (Fin 2) (ZMod 2))) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; have hk : k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, by omega⟩, rfl⟩
  refine isSymmMinimalSeparating_iff_sdiff_singleton.mpr
    ⟨hIcc ▸ isSymmSeparating_esymm_Icc (ZMod 2) 2, fun f hf hrem ↦ ?_⟩
  rcases hf with rfl | rfl
  · have hev : ∀ g ∈ ({esymm (Fin 2) (ZMod 2) 1, esymm (Fin 2) (ZMod 2) 2} :
        Set (MvPolynomial (Fin 2) (ZMod 2))) \ {esymm (Fin 2) (ZMod 2) 1},
        aeval (![(1 : ZMod 2), 0]) g = aeval (![(0 : ZMod 2), 0]) g := by
      rintro g ⟨rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · rw [aeval_esymm_eq_multiset_esymm (Fin 2) (ZMod 2),
          aeval_esymm_eq_multiset_esymm (Fin 2) (ZMod 2), Finset.val_univ_fin,
          List.finRange_succ, List.finRange_succ, List.finRange_zero]
        change ((1 : ZMod 2) ::ₘ {(0 : ZMod 2)}).esymm 2 =
          ((0 : ZMod 2) ::ₘ {(0 : ZMod 2)}).esymm 2
        rw [Multiset.esymm_pair_two, Multiset.esymm_pair_two, mul_zero, mul_zero]
    obtain ⟨π, hπ⟩ := hrem.2 ![(1 : ZMod 2), 0] ![(0 : ZMod 2), 0] hev
    have h0 := congrFun hπ (π⁻¹ 0)
    have hval : ∀ k : Fin 2, ![(0 : ZMod 2), 0] k = 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    have hlhs : (![(1 : ZMod 2), 0] ∘ ⇑π) (π⁻¹ 0) = 1 := by
      change ![(1 : ZMod 2), 0] (π (π.symm 0)) = 1; rw [Equiv.apply_symm_apply]; rfl
    rw [hlhs, hval (π⁻¹ 0)] at h0; exact one_ne_zero h0
  · have hev : ∀ g ∈ ({esymm (Fin 2) (ZMod 2) 1, esymm (Fin 2) (ZMod 2) 2} :
        Set (MvPolynomial (Fin 2) (ZMod 2))) \ {esymm (Fin 2) (ZMod 2) 2},
        aeval (![(1 : ZMod 2), 1]) g = aeval (![(0 : ZMod 2), 0]) g := by
      rintro g ⟨rfl | rfl, hne⟩
      · simpa [Fin.sum_univ_two] using CharTwo.add_self_eq_zero (1 : ZMod 2)
      · exact False.elim (hne rfl)
    obtain ⟨π, hπ⟩ := hrem.2 ![(1 : ZMod 2), 1] ![(0 : ZMod 2), 0] hev
    have h0 := congrFun hπ 0
    have hval1 : ∀ k : Fin 2, ![(1 : ZMod 2), 1] k = 1 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    have hrhs : ![(0 : ZMod 2), 0] 0 = 0 := rfl
    simp only [Function.comp_apply] at h0; rw [hval1 (π 0), hrhs] at h0; exact one_ne_zero h0

/-- **Sharpness witness distinguishing `MulAction.IsSeparating` from `IsSymmSeparating`**:
over `ZMod 2`, `{X 0, X 1}` is `MulAction.IsSeparating` for `(Equiv.Perm (Fin 2))ᵈᵐᵃ`, yet it is
not `IsSymmSeparating` because `X 0` is not symmetric. -/
theorem not_isSymmSeparating_coord_zmod_two :
    MulAction.IsSeparating (Equiv.Perm (Fin 2))ᵈᵐᵃ
      (fun (v : Fin 2 → ZMod 2) (f : MvPolynomial (Fin 2) (ZMod 2)) ↦ aeval v f) {X 0, X 1} ∧
    ¬ IsSymmSeparating (Fin 2) (ZMod 2) ({X 0, X 1} : Set (MvPolynomial (Fin 2) (ZMod 2))) := by
  refine ⟨fun v w hvw ↦ ⟨1, funext fun i ↦ ?_⟩, fun ⟨hsym, _⟩ ↦ ?_⟩
  · fin_cases i
    · simpa [DomMulAct.smul_apply] using hvw (X 0) (Set.mem_insert _ _)
    · simpa [DomMulAct.smul_apply] using hvw (X 1) (Set.mem_insert_of_mem _ rfl)
  · have h0 := congrArg (aeval ![(0 : ZMod 2), 1])
      (hsym (X 0) (Set.mem_insert _ _) (Equiv.swap 0 1))
    simp at h0

end MvPolynomial

namespace FiniteField

section Witnesses

open scoped MvPolynomial.PermAction

/-- **Concrete `[Nontrivial]` KLR minimum-cardinality witness**: for `(Equiv.Perm (Fin 2))ᵈᵐᵃ`
acting on `Fin 2 → ZMod 3`, the `6` orbits yield exact minimum invariant separating-set size
`Nat.clog 3 6 = 2`. -/
theorem sInf_ncard_isSeparating_perm_zmod_three_two :
    sInf {k : ℕ | ∃ T : Set (MvPolynomial (Fin 2) (ZMod 3)), T.Finite ∧
      T ⊆ (FixedPoints.subalgebra (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3))
        (Equiv.Perm (Fin 2))ᵈᵐᵃ : Set (MvPolynomial (Fin 2) (ZMod 3))) ∧
      MulAction.IsSeparating (Equiv.Perm (Fin 2))ᵈᵐᵃ
        (fun (v : Fin 2 → ZMod 3) (f : MvPolynomial (Fin 2) (ZMod 3)) ↦ MvPolynomial.aeval v f) T ∧
      T.ncard = k} = 2 := by
  have _ : Finite (Equiv.Perm (Fin 2))ᵈᵐᵃ := Finite.of_equiv _ DomMulAct.mk
  have h := sInf_ncard_isSeparating_eq_clog (F := ZMod 3) (ι := Fin 2)
    (G := (Equiv.Perm (Fin 2))ᵈᵐᵃ) (fun g v f ↦ MvPolynomial.PermAction.aeval_domMulAct_smul g v f)
  rw [Equiv.Perm.natCard_orbitRelQuotient_domMulAct, Nat.card_eq_fintype_card, ZMod.card] at h
  exact h.trans (by decide)

/-- **Concrete `[Nontrivial]` KLR minimum-cardinality witness**: for `(Equiv.Perm (Fin 3))ᵈᵐᵃ`
acting on `Fin 3 → ZMod 2`, the `4` orbits yield exact minimum invariant separating-set size
`Nat.clog 2 4 = 2`. -/
theorem sInf_ncard_isSeparating_perm_zmod_two_three :
    sInf {k : ℕ | ∃ T : Set (MvPolynomial (Fin 3) (ZMod 2)), T.Finite ∧
      T ⊆ (FixedPoints.subalgebra (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2))
        (Equiv.Perm (Fin 3))ᵈᵐᵃ : Set (MvPolynomial (Fin 3) (ZMod 2))) ∧
      MulAction.IsSeparating (Equiv.Perm (Fin 3))ᵈᵐᵃ
        (fun (v : Fin 3 → ZMod 2) (f : MvPolynomial (Fin 3) (ZMod 2)) ↦ MvPolynomial.aeval v f) T ∧
      T.ncard = k} = 2 := by
  have _ : Finite (Equiv.Perm (Fin 3))ᵈᵐᵃ := Finite.of_equiv _ DomMulAct.mk
  have h := sInf_ncard_isSeparating_eq_clog (F := ZMod 2) (ι := Fin 3)
    (G := (Equiv.Perm (Fin 3))ᵈᵐᵃ) (fun g v f ↦ MvPolynomial.PermAction.aeval_domMulAct_smul g v f)
  rw [Equiv.Perm.natCard_orbitRelQuotient_domMulAct, Nat.card_eq_fintype_card, ZMod.card] at h
  exact h.trans (by decide)

/-- **Concrete `[Nontrivial]` orbit-separation witness over `ZMod 3`**: under
`(Equiv.Perm (Fin 2))ᵈᵐᵃ`, `![(0 : ZMod 3), 1]` and `![(1 : ZMod 3), 0]` lie in the same orbit,
whereas `![(0 : ZMod 3), 2]` does not and is separated by the symmetric polynomial `X 0 + X 1`. -/
theorem orbitSeparation_zmod_three_two :
    (![(1 : ZMod 3), 0] ∈ MulAction.orbit (Equiv.Perm (Fin 2))ᵈᵐᵃ ![(0 : ZMod 3), 1]) ∧
    (![(0 : ZMod 3), 2] ∉ MulAction.orbit (Equiv.Perm (Fin 2))ᵈᵐᵃ ![(0 : ZMod 3), 1]) ∧
    ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)).IsSymmetric ∧
      MvPolynomial.aeval (![(0 : ZMod 3), 1])
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠
      MvPolynomial.aeval (![(0 : ZMod 3), 2])
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3))) := by
  refine ⟨⟨DomMulAct.mk (Equiv.swap 0 1), funext fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [DomMulAct.smul_apply]
  · rintro ⟨g, hg⟩
    have h1 := congrFun hg 1
    simp only [DomMulAct.smul_apply, Equiv.Perm.smul_def, Matrix.cons_val_one] at h1
    have hne2 : ∀ k : Fin 2, ![(0 : ZMod 3), 1] k ≠ 2 :=
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
    exact hne2 ((DomMulAct.mk.symm g : Equiv.Perm (Fin 2)) 1) h1
  · simpa only [MvPolynomial.esymm_one, Fin.sum_univ_two] using
      MvPolynomial.esymm_isSymmetric (Fin 2) (ZMod 3) 1
  · simp only [map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; decide
end Witnesses
end FiniteField
