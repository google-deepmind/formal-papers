/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.SegreSubalgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.Segre
import PaperLib.FieldTheory.IsAlgClosed.Projective
import PaperLib.FieldTheory.Transcendence.RationalFunctionField
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Krull Dimension of the Segre Subalgebra and Linear-System Dimension Drop

For a field `K` and finite nonempty index types `σ` and `τ`, this module determines the exact
transcendence degree, Krull dimension, and augmentation-ideal height of
`MvPolynomial.segreSubalgebra K σ τ`, establishes the linear-intersection theorem on the Segre
cone and the Krull-dimension upper bound for quotients mapping into `segreSubalgebra K σ τ`, and
proves a simultaneous hyperplane-avoidance dimension-drop lemma for finite families of proper
homogeneous ideals. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `MvPolynomial.segreRatioExp`: exponent homomorphism mapping balanced multi-indices
  `degLeft d = degRight d` onto coordinates indexed by
  `Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})`.
- `MvPolynomial.segreRatioMap`: `R`-algebra ratio homomorphism from `MvPolynomial (σ ⊕ τ) R`
  to `MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) R`.
- `MvPolynomial.segreRatioAlgHom`: restriction of `MvPolynomial.segreRatioMap` to
  `MvPolynomial.segreSubalgebra R σ τ`.
- `MvPolynomial.segreFractionRingEquiv`: canonical `K`-algebra isomorphism between
  `FractionRing (segreSubalgebra K σ τ)` and the rational function field in
  `Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})`.

## Main results

- `MvPolynomial.segreRatioExp_injOn`, `MvPolynomial.segreRatioExp_bijOn`,
  `MvPolynomial.coeff_segreRatioMap_of_mem`, `MvPolynomial.injOn_segreRatioMap_segreSubalgebra`,
  `MvPolynomial.segreRatioAlgHom_injective`: balanced-exponent monomial bijection and injectivity
  of `segreRatioAlgHom` on `segreSubalgebra R σ τ`.
- `MvPolynomial.trdeg_fractionRing_segreSubalgebra`, `MvPolynomial.ringKrullDim_segreSubalgebra`,
  `MvPolynomial.height_maxIdeal_segreSubalgebra`: transcendence degree, Krull dimension, and
  `maxIdeal` height equal to `Nat.card σ + Nat.card τ - 1`.
- `MvPolynomial.exists_segre_eval_eq_zero_of_isHomogeneous_of_lt`,
  `MvPolynomial.exists_segre_eval_eq_zero_of_lt`: fewer than `Nat.card σ + Nat.card τ - 1`
  positive-degree (in particular linear) forms vanish at a nonzero rank-one matrix.
- `MvPolynomial.ringKrullDim_le_of_injective_of_finiteType`,
  `MvPolynomial.ringKrullDim_quotient_ker_le_of_segreSubalgebra`: Krull-dimension upper bound
  `Nat.card σ + Nat.card τ - 1` for quotients mapping into `segreSubalgebra K σ τ`.
- `MvPolynomial.exists_linearForm_ringKrullDim_quotient_sup_le`,
  `MvPolynomial.exists_linearForms_zeroLocus_subset_zero`,
  `MvPolynomial.exists_submodule_disjoint_zeroLocus_natCard`,
  `MvPolynomial.exists_submodule_disjoint_zeroLocus`: simultaneous hyperplane-avoidance dimension
  drop and complementary subspace avoidance for finite families of proper homogeneous ideals.
- `MvPolynomial.ringKrullDim_segreSubalgebra_rat_fin_two`,
  `MvPolynomial.height_maxIdeal_segreSubalgebra_rat_fin_two`,
  `MvPolynomial.exists_three_linearForms_segre_only_trivial_algClosure_rat`: base cases over `ℚ`
  and sharpness witness over `AlgebraicClosure ℚ`.

## References

- J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics **133**,
  Springer-Verlag, New York, 1992, `doi:10.1007/978-1-4757-2189-8`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`.
- D. Eisenbud and J. Harris, *The Geometry of Schemes*, Graduate Texts in Mathematics **197**,
  Springer-Verlag, New York, 2000, `doi:10.1007/b97680`.
* Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein, *Linear system of hypersurfaces passing
  through a Galois orbit*, arXiv:2310.10361 (2023) (source licensed under CC BY 4.0).

## Tags

Segre subalgebra, Krull dimension, transcendence degree, determinantal ideal, hyperplane avoidance
-/

public section

open scoped Cardinal

namespace MvPolynomial

/-! ### Ratio homomorphism, fraction field isomorphism, Krull dimension, and augmentation height -/

section RatioMap

variable {σ τ : Type*}

/-- Exponent homomorphism associated to `segreRatioMap`, keeping non-anchor exponents on `some`
and placing `degRight d` at `none`. -/
@[expose] noncomputable def segreRatioExp (i₀ : σ) (j₀ : τ) :
    (σ ⊕ τ →₀ ℕ) →+ (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀}) →₀ ℕ) :=
  (Finsupp.linearCombination ℕ (fun v ↦
    let := Classical.decEq σ; let := Classical.decEq τ
    match v with
    | Sum.inl i => if h : i = i₀ then 0 else Finsupp.single (some (Sum.inl ⟨i, h⟩)) 1
    | Sum.inr j => if h : j = j₀ then Finsupp.single none 1
        else Finsupp.single (some (Sum.inr ⟨j, h⟩)) 1 + Finsupp.single none 1)).toAddMonoidHom

private lemma segreRatioExp_single_inl_self (i₀ : σ) (j₀ : τ) (n : ℕ) :
    segreRatioExp i₀ j₀ (Finsupp.single (Sum.inl i₀) n) = 0 := by
  classical
  change Finsupp.linearCombination ℕ _ _ = 0; rw [Finsupp.linearCombination_single]; simp

private lemma segreRatioExp_single_inl_of_ne (i₀ : σ) (j₀ : τ) {i : σ} (hi : i ≠ i₀) (n : ℕ) :
    segreRatioExp i₀ j₀ (Finsupp.single (Sum.inl i) n) =
      Finsupp.single (some (Sum.inl ⟨i, hi⟩)) n := by
  classical
  change Finsupp.linearCombination ℕ _ _ = _
  rw [Finsupp.linearCombination_single]; simp [hi, Finsupp.smul_single]

private lemma segreRatioExp_single_inr_self (i₀ : σ) (j₀ : τ) (n : ℕ) :
    segreRatioExp i₀ j₀ (Finsupp.single (Sum.inr j₀) n) = Finsupp.single none n := by
  classical
  change Finsupp.linearCombination ℕ _ _ = _
  rw [Finsupp.linearCombination_single]; simp [Finsupp.smul_single]

private lemma segreRatioExp_single_inr_of_ne (i₀ : σ) (j₀ : τ) {j : τ} (hj : j ≠ j₀) (n : ℕ) :
    segreRatioExp i₀ j₀ (Finsupp.single (Sum.inr j) n) =
      Finsupp.single (some (Sum.inr ⟨j, hj⟩)) n + Finsupp.single none n := by
  classical
  change Finsupp.linearCombination ℕ _ _ = _
  rw [Finsupp.linearCombination_single]; simp [hj, smul_add, Finsupp.smul_single]

/-- Unfolding equation for `segreRatioExp`. -/
theorem segreRatioExp_def (i₀ : σ) (j₀ : τ) : segreRatioExp i₀ j₀ =
    (Finsupp.linearCombination ℕ (fun v ↦
      let := Classical.decEq σ; let := Classical.decEq τ
      match v with
      | Sum.inl i => if h : i = i₀ then 0 else Finsupp.single (some (Sum.inl ⟨i, h⟩)) 1
      | Sum.inr j => if h : j = j₀ then Finsupp.single none 1
          else Finsupp.single (some (Sum.inr ⟨j, h⟩)) 1 + Finsupp.single none 1)).toAddMonoidHom :=
  rfl

/-- Evaluating `segreRatioExp i₀ j₀ d` at `none` yields `degRight d`. -/
@[simp, grind =]
theorem segreRatioExp_apply_none (i₀ : σ) (j₀ : τ) (d : σ ⊕ τ →₀ ℕ) :
    segreRatioExp i₀ j₀ d none = degRight d := by
  classical
  let lhs := (FunLike.evalAddMonoidHom _ none).comp (segreRatioExp i₀ j₀)
  change lhs d = degRight d; congr 1; refine Finsupp.addHom_ext fun v n ↦ ?_
  cases v with
  | inl i =>
    by_cases hi : i = i₀
    · subst hi; simp [lhs, segreRatioExp_single_inl_self]
    · simp [lhs, segreRatioExp_single_inl_of_ne i₀ j₀ hi]
  | inr j =>
    by_cases hj : j = j₀
    · subst hj; simp [lhs, segreRatioExp_single_inr_self]
    · simp [lhs, segreRatioExp_single_inr_of_ne i₀ j₀ hj]

private noncomputable def segreRatioRest (i₀ : σ) (j₀ : τ) :
    (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀}) →₀ ℕ) →+ (σ ⊕ τ →₀ ℕ) :=
  (Finsupp.linearCombination ℕ (fun w ↦ match w with
    | none => 0
    | some (Sum.inl i) => Finsupp.single (Sum.inl i.val) 1
    | some (Sum.inr j) => Finsupp.single (Sum.inr j.val) 1)).toAddMonoidHom

private lemma segreRatioRest_comp_exp_add (i₀ : σ) (j₀ : τ) (d : σ ⊕ τ →₀ ℕ) :
    Finsupp.single (Sum.inl i₀) (d (Sum.inl i₀)) +
      Finsupp.single (Sum.inr j₀) (d (Sum.inr j₀)) +
      segreRatioRest i₀ j₀ (segreRatioExp i₀ j₀ d) = d := by
  classical
  let sInl : (σ ⊕ τ →₀ ℕ) →+ (σ ⊕ τ →₀ ℕ) :=
    (Finsupp.singleAddHom (Sum.inl i₀)).comp (FunLike.evalAddMonoidHom (σ ⊕ τ →₀ ℕ) (Sum.inl i₀))
  let sInr : (σ ⊕ τ →₀ ℕ) →+ (σ ⊕ τ →₀ ℕ) :=
    (Finsupp.singleAddHom (Sum.inr j₀)).comp (FunLike.evalAddMonoidHom (σ ⊕ τ →₀ ℕ) (Sum.inr j₀))
  let lhs := (sInl + sInr) + (segreRatioRest i₀ j₀).comp (segreRatioExp i₀ j₀)
  change lhs d = AddMonoidHom.id (σ ⊕ τ →₀ ℕ) d; congr 1
  refine Finsupp.addHom_ext fun v n ↦ ?_
  cases v with
  | inl i =>
    by_cases hi : i = i₀
    · subst hi; simp [lhs, sInl, sInr, segreRatioExp_single_inl_self]
    · simp [lhs, sInl, sInr, segreRatioExp_single_inl_of_ne i₀ j₀ hi, Ne.symm hi, segreRatioRest,
        Finsupp.linearCombination_single, Finsupp.smul_single]
  | inr j =>
    by_cases hj : j = j₀
    · subst hj; simp [lhs, sInl, sInr, segreRatioExp_single_inr_self, segreRatioRest,
        Finsupp.linearCombination_single]
    · simp [lhs, sInl, sInr, segreRatioExp_single_inr_of_ne i₀ j₀ hj, Ne.symm hj, segreRatioRest,
        Finsupp.linearCombination_single, Finsupp.smul_single]

/-- `segreRatioExp i₀ j₀` is injective on balanced multi-indices `{d | degLeft d = degRight d}`. -/
theorem segreRatioExp_injOn (i₀ : σ) (j₀ : τ) :
    Set.InjOn (segreRatioExp i₀ j₀) {d | degLeft d = degRight d} := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hR_eq : degRight d₁ = degRight d₂ := by
    rw [← segreRatioExp_apply_none i₀ j₀ d₁, ← segreRatioExp_apply_none i₀ j₀ d₂, heq]
  have hL_eq : degLeft d₁ = degLeft d₂ := hd₁.trans (hR_eq.trans hd₂.symm)
  have h1 := segreRatioRest_comp_exp_add i₀ j₀ d₁
  have h2 := segreRatioRest_comp_exp_add i₀ j₀ d₂
  have hi₀ : d₁ (Sum.inl i₀) = d₂ (Sum.inl i₀) := by
    have hL1 := congrArg degLeft h1; have hL2 := congrArg degLeft h2
    simp only [map_add, degLeft_single_inl, degLeft_single_inr, add_zero, heq] at hL1 hL2; omega
  have hj₀ : d₁ (Sum.inr j₀) = d₂ (Sum.inr j₀) := by
    have hR1 := congrArg degRight h1; have hR2 := congrArg degRight h2
    simp only [map_add, degRight_single_inl, degRight_single_inr, zero_add, heq] at hR1 hR2; omega
  rw [← h1, ← h2, hi₀, hj₀, heq]

private lemma segreRatioExp_segreRatioRest_some (i₀ : σ) (j₀ : τ)
    (e : Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀}) →₀ ℕ)
    (v : {i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀}) :
    segreRatioExp i₀ j₀ (segreRatioRest i₀ j₀ e) (some v) = e (some v) := by
  classical
  let lhs := (FunLike.evalAddMonoidHom _ (some v)).comp
    ((segreRatioExp i₀ j₀).comp (segreRatioRest i₀ j₀))
  change lhs e = FunLike.evalAddMonoidHom _ (some v) e; congr 1
  refine Finsupp.addHom_ext fun w n ↦ ?_
  cases w with
  | none => simp [lhs, segreRatioRest, Finsupp.linearCombination_single]
  | some v' =>
    have hv' : segreRatioExp i₀ j₀ (segreRatioRest i₀ j₀ (Finsupp.single (some v') n)) =
        match v' with
        | Sum.inl i' => Finsupp.single (some (Sum.inl i')) n
        | Sum.inr j' => Finsupp.single (some (Sum.inr j')) n + Finsupp.single none n := by
      cases v' with
      | inl i' => simp [segreRatioRest, Finsupp.linearCombination_single, Finsupp.smul_single,
          segreRatioExp_single_inl_of_ne i₀ j₀ i'.property]
      | inr j' => simp [segreRatioRest, Finsupp.linearCombination_single, Finsupp.smul_single,
          segreRatioExp_single_inr_of_ne i₀ j₀ j'.property]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, FunLike.evalAddMonoidHom_apply, lhs]
    rw [hv']
    rcases v with i | j <;> rcases v' with i' | j'
    · by_cases h : i' = i
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne (fun heq ↦ h (Sum.inl.inj (Option.some.inj heq)).symm)]
    · simp
    · simp
    · by_cases h : j' = j
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne (fun heq ↦ h (Sum.inr.inj (Option.some.inj heq)).symm)]

/-- Monomial bijection for `segreRatioExp`: `segreRatioExp i₀ j₀` maps `{d | degLeft d =
degRight d}` bijectively onto exponents whose left and right `some`-coordinate totals do not exceed
`e none`. -/
theorem segreRatioExp_bijOn (i₀ : σ) (j₀ : τ) :
    Set.BijOn (segreRatioExp i₀ j₀) {d | degLeft d = degRight d}
      {e | e.sum (fun w n ↦ Option.elim w 0 (Sum.elim (fun _ ↦ n) (fun _ ↦ 0))) ≤ e none ∧
        e.sum (fun w n ↦ Option.elim w 0 (Sum.elim (fun _ ↦ 0) (fun _ ↦ n))) ≤ e none} := by
  have hsumL (e : Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀}) →₀ ℕ) :
      degLeft (segreRatioRest i₀ j₀ e) =
        e.sum fun w n ↦ Option.elim w 0 (Sum.elim (fun _ ↦ n) (fun _ ↦ 0)) := by
    rw [segreRatioRest, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
      map_finsuppSum]
    exact Finsupp.sum_congr fun w _ ↦ by cases w with | none => simp | some v => cases v <;> simp
  have hsumR (e : Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀}) →₀ ℕ) :
      degRight (segreRatioRest i₀ j₀ e) =
        e.sum fun w n ↦ Option.elim w 0 (Sum.elim (fun _ ↦ 0) (fun _ ↦ n)) := by
    rw [segreRatioRest, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
      map_finsuppSum]
    exact Finsupp.sum_congr fun w _ ↦ by cases w with | none => simp | some v => cases v <;> simp
  refine ⟨fun d hd ↦ ?_, segreRatioExp_injOn i₀ j₀, fun e ⟨hL, hR⟩ ↦ ?_⟩
  · have hL1 := congrArg degLeft (segreRatioRest_comp_exp_add i₀ j₀ d)
    have hR1 := congrArg degRight (segreRatioRest_comp_exp_add i₀ j₀ d)
    simp only [map_add, degLeft_single_inl, degLeft_single_inr, add_zero,
      degRight_single_inl, degRight_single_inr, zero_add] at hL1 hR1
    refine ⟨?_, ?_⟩
    · rw [← hsumL, segreRatioExp_apply_none, ← hd]; omega
    · rw [← hsumR, segreRatioExp_apply_none]; omega
  · rw [← hsumL] at hL; rw [← hsumR] at hR
    refine ⟨Finsupp.single (Sum.inl i₀) (e none - degLeft (segreRatioRest i₀ j₀ e)) +
      Finsupp.single (Sum.inr j₀) (e none - degRight (segreRatioRest i₀ j₀ e)) +
      segreRatioRest i₀ j₀ e, ?_, ?_⟩
    · change degLeft _ = degRight _
      rw [map_add, map_add, degLeft_single_inl, degLeft_single_inr, add_zero,
        map_add, map_add, degRight_single_inl, degRight_single_inr, zero_add]
      exact (Nat.sub_add_cancel hL).trans (Nat.sub_add_cancel hR).symm
    · rw [map_add, map_add, segreRatioExp_single_inl_self, segreRatioExp_single_inr_self, zero_add]
      ext w; rw [add_apply]; cases w with
      | none => rw [Finsupp.single_eq_same, segreRatioExp_apply_none]; exact Nat.sub_add_cancel hR
      | some v =>
        rw [Finsupp.single_eq_of_ne (by simp), zero_add, segreRatioExp_segreRatioRest_some]

variable (R : Type*) [CommSemiring R]

/-- Explicit `R`-algebra ratio homomorphism from `MvPolynomial (σ ⊕ τ) R` to
`MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) R`. -/
@[expose] noncomputable def segreRatioMap (i₀ : σ) (j₀ : τ) :
    MvPolynomial (σ ⊕ τ) R →ₐ[R]
      MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) R :=
  MvPolynomial.aeval fun v ↦
    let := Classical.decEq σ; let := Classical.decEq τ
    match v with
    | Sum.inl i => if h : i = i₀ then 1 else X (some (Sum.inl ⟨i, h⟩))
    | Sum.inr j => if h : j = j₀ then X none else X (some (Sum.inr ⟨j, h⟩)) * X none

/-- Unfolding equation for `segreRatioMap`. -/
theorem segreRatioMap_def (i₀ : σ) (j₀ : τ) : segreRatioMap R i₀ j₀ = MvPolynomial.aeval (fun v ↦
    let := Classical.decEq σ; let := Classical.decEq τ
    match v with
    | Sum.inl i => if h : i = i₀ then 1 else X (some (Sum.inl ⟨i, h⟩))
    | Sum.inr j => if h : j = j₀ then X none else X (some (Sum.inr ⟨j, h⟩)) * X none) := rfl

variable {R}

/-- `segreRatioMap R i₀ j₀` maps `X (Sum.inl i₀)` to `1`. -/
@[simp, grind =]
theorem segreRatioMap_X_inl_self (i₀ : σ) (j₀ : τ) :
    segreRatioMap R i₀ j₀ (X (Sum.inl i₀)) = 1 := by
  rw [segreRatioMap_def, aeval_X]; simp

/-- `segreRatioMap R i₀ j₀` maps `X (Sum.inl i)` (`i ≠ i₀`) to `X (some (Sum.inl ⟨i, hi⟩))`. -/
@[simp, grind =]
theorem segreRatioMap_X_inl_of_ne (i₀ : σ) (j₀ : τ) {i : σ} (hi : i ≠ i₀) :
    segreRatioMap R i₀ j₀ (X (Sum.inl i)) = X (some (Sum.inl ⟨i, hi⟩)) := by
  rw [segreRatioMap_def, aeval_X]; simp [hi]

/-- `segreRatioMap R i₀ j₀` maps `X (Sum.inr j₀)` to `X none`. -/
@[simp, grind =]
theorem segreRatioMap_X_inr_self (i₀ : σ) (j₀ : τ) :
    segreRatioMap R i₀ j₀ (X (Sum.inr j₀)) = X none := by
  rw [segreRatioMap_def, aeval_X]; simp

/-- `segreRatioMap R i₀ j₀` maps `X (Sum.inr j)` (`j ≠ j₀`) to
`X (some (Sum.inr ⟨j, hj⟩)) * X none`. -/
@[simp, grind =]
theorem segreRatioMap_X_inr_of_ne (i₀ : σ) (j₀ : τ) {j : τ} (hj : j ≠ j₀) :
    segreRatioMap R i₀ j₀ (X (Sum.inr j)) = X (some (Sum.inr ⟨j, hj⟩)) * X none := by
  rw [segreRatioMap_def, aeval_X]; simp [hj]

/-- `segreRatioMap R i₀ j₀` maps `segreGen i₀ j₀` to `X none`. -/
@[simp, grind =]
theorem segreRatioMap_segreGen_self (i₀ : σ) (j₀ : τ) :
    segreRatioMap R i₀ j₀ (segreGen i₀ j₀) = X none := by
  rw [segreGen_def, map_mul, segreRatioMap_X_inl_self, segreRatioMap_X_inr_self, one_mul]

/-- `segreRatioMap R i₀ j₀` maps `segreGen i j₀` (`i ≠ i₀`) to
`X (some (Sum.inl ⟨i, hi⟩)) * X none`. -/
@[simp, grind =]
theorem segreRatioMap_segreGen_inl (i₀ : σ) (j₀ : τ) {i : σ} (hi : i ≠ i₀) :
    segreRatioMap R i₀ j₀ (segreGen i j₀) = X (some (Sum.inl ⟨i, hi⟩)) * X none := by
  rw [segreGen_def, map_mul, segreRatioMap_X_inl_of_ne i₀ j₀ hi, segreRatioMap_X_inr_self]

/-- `segreRatioMap R i₀ j₀` maps `segreGen i₀ j` (`j ≠ j₀`) to
`X (some (Sum.inr ⟨j, hj⟩)) * X none`. -/
@[simp, grind =]
theorem segreRatioMap_segreGen_inr (i₀ : σ) (j₀ : τ) {j : τ} (hj : j ≠ j₀) :
    segreRatioMap R i₀ j₀ (segreGen i₀ j) = X (some (Sum.inr ⟨j, hj⟩)) * X none := by
  rw [segreGen_def, map_mul, segreRatioMap_X_inl_self, segreRatioMap_X_inr_of_ne i₀ j₀ hj, one_mul]

/-- `segreRatioMap R i₀ j₀` maps `monomial d c` to `monomial (segreRatioExp i₀ j₀ d) c`. -/
theorem segreRatioMap_monomial (i₀ : σ) (j₀ : τ) (d : σ ⊕ τ →₀ ℕ) (c : R) :
    segreRatioMap R i₀ j₀ (monomial d c) = monomial (segreRatioExp i₀ j₀ d) c := by
  have h1 (m : σ ⊕ τ →₀ ℕ) :
      segreRatioMap R i₀ j₀ (monomial m (1 : R)) = monomial (segreRatioExp i₀ j₀ m) 1 := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ hm₁ hm₂ =>
      rw [← mul_one (1 : R), ← monomial_mul_monomial, map_mul, hm₁, hm₂, monomial_mul_monomial,
        map_add, mul_one]
    | single v n =>
      rw [← X_pow_eq_monomial, map_pow]
      cases v with
      | inl i =>
        by_cases hi : i = i₀
        · subst hi; simp [segreRatioExp_single_inl_self]
        · rw [segreRatioMap_X_inl_of_ne i₀ j₀ hi, segreRatioExp_single_inl_of_ne i₀ j₀ hi,
            X_pow_eq_monomial]
      | inr j =>
        by_cases hj : j = j₀
        · subst hj; rw [segreRatioMap_X_inr_self, segreRatioExp_single_inr_self, X_pow_eq_monomial]
        · rw [segreRatioMap_X_inr_of_ne i₀ j₀ hj, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial,
            monomial_mul_monomial, mul_one, segreRatioExp_single_inr_of_ne i₀ j₀ hj]
  rw [← mul_one c, ← C_mul_monomial, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
    h1, C_mul_monomial]

/-- On `p ∈ segreSubalgebra R σ τ` and balanced `d`, the coefficient of `segreRatioExp i₀ j₀ d` in
`segreRatioMap R i₀ j₀ p` equals `p.coeff d`. -/
theorem coeff_segreRatioMap_of_mem (i₀ : σ) (j₀ : τ) {p : MvPolynomial (σ ⊕ τ) R}
    (hp : p ∈ segreSubalgebra R σ τ) {d : σ ⊕ τ →₀ ℕ} (hd : degLeft d = degRight d) :
    (segreRatioMap R i₀ j₀ p).coeff (segreRatioExp i₀ j₀ d) = p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp_rw [segreRatioMap_monomial, coeff_sum, coeff_monomial]
  have hbal : ∀ d' ∈ p.support, degLeft d' = degRight d' := fun d' hd' ↦ by
    by_contra hne; exact mem_support_iff.mp hd' (mem_segreSubalgebra_iff_coeff.mp hp d' hne)
  by_cases hdp : d ∈ p.support
  · refine (Finset.sum_eq_single d (fun d' hd' hne ↦ ?_) (fun h ↦ False.elim (h hdp))).trans
      (by simp)
    exact ite_eq_right fun heq ↦
      False.elim (hne (segreRatioExp_injOn i₀ j₀ (hbal d' hd') hd heq.symm))
  · refine (Finset.sum_eq_zero fun d' hd' ↦ ?_).trans (notMem_support_iff.mp hdp).symm
    exact ite_eq_right fun heq ↦
      False.elim (hdp ((segreRatioExp_injOn i₀ j₀ (hbal d' hd') hd (Eq.symm heq)) ▸ hd'))

/-- `segreRatioMap R i₀ j₀` is injective on `segreSubalgebra R σ τ`. -/
theorem injOn_segreRatioMap_segreSubalgebra (i₀ : σ) (j₀ : τ) :
    Set.InjOn (segreRatioMap R i₀ j₀) (segreSubalgebra R σ τ) := by
  intro p hp q hq heq; ext d
  by_cases hd : degLeft d = degRight d
  · rw [← coeff_segreRatioMap_of_mem i₀ j₀ hp hd, ← coeff_segreRatioMap_of_mem i₀ j₀ hq hd, heq]
  · rw [mem_segreSubalgebra_iff_coeff.mp hp d hd, mem_segreSubalgebra_iff_coeff.mp hq d hd]

variable (R)

/-- Restriction of `segreRatioMap R i₀ j₀` to `segreSubalgebra R σ τ`. -/
@[expose] noncomputable def segreRatioAlgHom (i₀ : σ) (j₀ : τ) :
    segreSubalgebra R σ τ →ₐ[R]
      MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) R :=
  (segreRatioMap R i₀ j₀).comp (segreSubalgebra R σ τ).val

/-- Unfolding equation for `segreRatioAlgHom`. -/
theorem segreRatioAlgHom_def (i₀ : σ) (j₀ : τ) :
    segreRatioAlgHom R i₀ j₀ = (segreRatioMap R i₀ j₀).comp (segreSubalgebra R σ τ).val := rfl

/-- Evaluation of `segreRatioAlgHom` on `a : segreSubalgebra R σ τ`. -/
@[simp, grind =]
theorem segreRatioAlgHom_apply (i₀ : σ) (j₀ : τ) (a : segreSubalgebra R σ τ) :
    segreRatioAlgHom R i₀ j₀ a = segreRatioMap R i₀ j₀ a.val := rfl

variable {R}

/-- `segreRatioAlgHom R i₀ j₀` is injective. -/
theorem segreRatioAlgHom_injective (i₀ : σ) (j₀ : τ) :
    Function.Injective (segreRatioAlgHom R i₀ j₀) :=
  fun _ _ hab ↦ Subtype.ext (injOn_segreRatioMap_segreSubalgebra i₀ j₀ (Subtype.coe_prop _)
    (Subtype.coe_prop _) hab)

end RatioMap

section FractionFieldAndDimension

variable (K : Type*) [Field K] {σ τ : Type*}

private lemma segreFractionRingLift_injective (i₀ : σ) (j₀ : τ) :
    Function.Injective ((IsScalarTower.toAlgHom K
        (MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K)
        (FractionRing (MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K))).comp
        (segreRatioAlgHom K i₀ j₀)) :=
  (IsFractionRing.injective _ _).comp (segreRatioAlgHom_injective i₀ j₀)

private lemma segreFractionRingLift_bijective (i₀ : σ) (j₀ : τ) :
    Function.Bijective (IsFractionRing.liftAlgHom (K := FractionRing (segreSubalgebra K σ τ))
        (segreFractionRingLift_injective K i₀ j₀)) := by
  let A := segreSubalgebra K σ τ; let FA := FractionRing A
  let B := MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K; let FB := FractionRing B
  let Φ : FA →ₐ[K] FB := IsFractionRing.liftAlgHom (segreFractionRingLift_injective K i₀ j₀)
  refine ⟨Φ.injective, ?_⟩
  have h_lift (a : A) : Φ (algebraMap A FA a) = algebraMap B FB (segreRatioAlgHom K i₀ j₀ a) :=
    IsFractionRing.lift_algebraMap (segreFractionRingLift_injective K i₀ j₀) a
  have hX_none : algebraMap B FB (X none) ∈ Φ.fieldRange :=
    ⟨algebraMap A FA (SegreSubalgebra.gen i₀ j₀), (h_lift _).trans (by
      change algebraMap B FB (segreRatioMap K i₀ j₀ (segreGen i₀ j₀)) = _
      rw [segreRatioMap_segreGen_self])⟩
  have hX_mem (w : Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) :
      algebraMap B FB (X w) ∈ Φ.fieldRange := by
    cases w with
    | none => exact hX_none
    | some v =>
      have hne0 : (algebraMap B FB (X none) : FB) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective B FB)).mpr (X_ne_zero none)
      have hdiv (g : A) (hg : segreRatioMap K i₀ j₀ g.val = X (some v) * X none) :
          algebraMap B FB (X (some v)) ∈ Φ.fieldRange := by
        have hmul : algebraMap B FB (X (some v) * X none) ∈ Φ.fieldRange := ⟨algebraMap A FA g,
          (h_lift _).trans (by change algebraMap B FB (segreRatioMap K i₀ j₀ g.val) = _; rw [hg])⟩
        rw [map_mul] at hmul; simpa [hne0] using Φ.fieldRange.div_mem hmul hX_none
      cases v with
      | inl i =>
        exact hdiv (SegreSubalgebra.gen i.val j₀) (segreRatioMap_segreGen_inl i₀ j₀ i.property)
      | inr j =>
        exact hdiv (SegreSubalgebra.gen i₀ j.val) (segreRatioMap_segreGen_inr i₀ j₀ j.property)
  have hB_mem (P : B) : algebraMap B FB P ∈ Φ.fieldRange := by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨algebraMap K FA c, by
        change Φ (algebraMap K FA c) = _
        rw [Φ.commutes, IsScalarTower.algebraMap_apply K B FB, MvPolynomial.algebraMap_eq]⟩
    | add P Q hP hQ => rw [map_add]; exact Φ.fieldRange.add_mem hP hQ
    | mul_X P w hP => rw [map_mul]; exact Φ.fieldRange.mul_mem hP (hX_mem w)
  intro y; obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := B) y
  exact Φ.fieldRange.div_mem (hB_mem P) (hB_mem Q)

/-- Canonical `K`-algebra isomorphism between `FractionRing (segreSubalgebra K σ τ)` and
`FractionRing (MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K)`. -/
noncomputable def segreFractionRingEquiv (i₀ : σ) (j₀ : τ) :
    FractionRing (segreSubalgebra K σ τ) ≃ₐ[K]
      FractionRing (MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K) :=
  AlgEquiv.ofBijective
    (IsFractionRing.liftAlgHom (segreFractionRingLift_injective K i₀ j₀))
    (segreFractionRingLift_bijective K i₀ j₀)

/-- `segreFractionRingEquiv K i₀ j₀` maps `algebraMap _ _ a` to
`algebraMap _ _ (segreRatioAlgHom K i₀ j₀ a)`. -/
@[simp, grind =]
theorem segreFractionRingEquiv_algebraMap (i₀ : σ) (j₀ : τ) (a : segreSubalgebra K σ τ) :
    segreFractionRingEquiv K i₀ j₀
        (algebraMap (segreSubalgebra K σ τ) (FractionRing (segreSubalgebra K σ τ)) a) =
      algebraMap _ _ (segreRatioAlgHom K i₀ j₀ a) :=
  IsFractionRing.lift_algebraMap (segreFractionRingLift_injective K i₀ j₀) a

/-- The inverse of `segreFractionRingEquiv K i₀ j₀` maps `X none` to
`algebraMap _ _ (SegreSubalgebra.gen i₀ j₀)`. -/
@[simp, grind =]
theorem segreFractionRingEquiv_symm_X_none (i₀ : σ) (j₀ : τ) :
    (segreFractionRingEquiv K i₀ j₀).symm (algebraMap _ _
        (X none : MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K)) =
      algebraMap (segreSubalgebra K σ τ) _ (SegreSubalgebra.gen i₀ j₀) := by
  apply (segreFractionRingEquiv K i₀ j₀).injective; simp [segreRatioMap_segreGen_self]

private lemma segreFractionRingEquiv_symm_mul_X_none (i₀ : σ) (j₀ : τ)
    (w : Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) (g : segreSubalgebra K σ τ)
    (hg : segreRatioMap K i₀ j₀ g.val = X w * X none) :
    (segreFractionRingEquiv K i₀ j₀).symm (algebraMap _ _
        (X w : MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K)) =
      algebraMap (segreSubalgebra K σ τ) _ g /
      algebraMap (segreSubalgebra K σ τ) _ (SegreSubalgebra.gen i₀ j₀) := by
  apply (segreFractionRingEquiv K i₀ j₀).injective
  let B := MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K
  have hne : algebraMap B (FractionRing B) (X none) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr (X_ne_zero none)
  simp only [AlgEquiv.apply_symm_apply, map_div₀, segreFractionRingEquiv_algebraMap,
    segreRatioAlgHom_apply, SegreSubalgebra.coe_gen, hg, segreRatioMap_segreGen_self, map_mul]
  rw [mul_div_cancel_right₀ _ hne]

/-- The inverse of `segreFractionRingEquiv K i₀ j₀` maps `X (some (Sum.inl i))` to
`gen i.val j₀ / gen i₀ j₀`. -/
@[simp, grind =]
theorem segreFractionRingEquiv_symm_X_some_inl (i₀ : σ) (j₀ : τ) (i : {i : σ // i ≠ i₀}) :
    (segreFractionRingEquiv K i₀ j₀).symm (algebraMap _ _ (X (some (Sum.inl i)) :
        MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K)) =
      algebraMap (segreSubalgebra K σ τ) _ (SegreSubalgebra.gen i.val j₀) /
      algebraMap (segreSubalgebra K σ τ) _ (SegreSubalgebra.gen i₀ j₀) :=
  segreFractionRingEquiv_symm_mul_X_none K i₀ j₀ _ _ (segreRatioMap_segreGen_inl i₀ j₀ i.property)

/-- The inverse of `segreFractionRingEquiv K i₀ j₀` maps `X (some (Sum.inr j))` to
`gen i₀ j.val / gen i₀ j₀`. -/
@[simp, grind =]
theorem segreFractionRingEquiv_symm_X_some_inr (i₀ : σ) (j₀ : τ) (j : {j : τ // j ≠ j₀}) :
    (segreFractionRingEquiv K i₀ j₀).symm (algebraMap _ _ (X (some (Sum.inr j)) :
        MvPolynomial (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) K)) =
      algebraMap (segreSubalgebra K σ τ) _ (SegreSubalgebra.gen i₀ j.val) /
      algebraMap (segreSubalgebra K σ τ) _ (SegreSubalgebra.gen i₀ j₀) :=
  segreFractionRingEquiv_symm_mul_X_none K i₀ j₀ _ _ (segreRatioMap_segreGen_inr i₀ j₀ j.property)

private lemma natCard_option_sum_ne [Finite σ] [Finite τ] (i₀ : σ) (j₀ : τ) :
    Nat.card (Option ({i : σ // i ≠ i₀} ⊕ {j : τ // j ≠ j₀})) = Nat.card σ + Nat.card τ - 1 := by
  classical
  have := Fintype.ofFinite σ; have := Fintype.ofFinite τ
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum,
    Fintype.card_subtype_compl (p := (· = i₀)), Fintype.card_subtype_compl (p := (· = j₀)),
    Fintype.card_unique]
  have hσ : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hτ : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨j₀⟩
  omega

/-- For finite nonempty `σ` and `τ`, the transcendence degree of
`FractionRing (segreSubalgebra K σ τ)` over `K` equals `Nat.card σ + Nat.card τ - 1`. -/
theorem trdeg_fractionRing_segreSubalgebra (σ τ : Type*) [Finite σ] [Finite τ]
    [Nonempty σ] [Nonempty τ] :
    Algebra.trdeg K (FractionRing (segreSubalgebra K σ τ)) =
      ((Nat.card σ + Nat.card τ - 1 : ℕ) : Cardinal) := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›; obtain ⟨j₀⟩ := ‹Nonempty τ›
  rw [(segreFractionRingEquiv K i₀ j₀).trdeg_eq, PaperLib.MvPolynomial.trdeg_fractionRing,
    ← Nat.cast_card, natCard_option_sum_ne i₀ j₀, Cardinal.lift_natCast]

/-- For finite nonempty `σ` and `τ`, the Krull dimension of `segreSubalgebra K σ τ` equals
`Nat.card σ + Nat.card τ - 1`. -/
theorem ringKrullDim_segreSubalgebra (σ τ : Type*) [Finite σ] [Finite τ]
    [Nonempty σ] [Nonempty τ] :
    ringKrullDim (segreSubalgebra K σ τ) = (Nat.card σ + Nat.card τ - 1 : ℕ) := by
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K (segreSubalgebra K σ τ)
      (FractionRing (segreSubalgebra K σ τ)),
    trdeg_fractionRing_segreSubalgebra K σ τ, Cardinal.toNat_natCast]

/-- For finite nonempty `σ` and `τ`, the height of `SegreSubalgebra.maxIdeal K σ τ` equals
`Nat.card σ + Nat.card τ - 1`. -/
theorem height_maxIdeal_segreSubalgebra (σ τ : Type*) [Finite σ] [Finite τ]
    [Nonempty σ] [Nonempty τ] :
    (SegreSubalgebra.maxIdeal K σ τ).height = (Nat.card σ + Nat.card τ - 1 : ℕ) := by
  have : (SegreSubalgebra.maxIdeal K σ τ).IsMaximal := SegreSubalgebra.isMaximal_maxIdeal
  have h := TauCeti.height_eq_ringKrullDim_of_isMaximal K (SegreSubalgebra.maxIdeal K σ τ)
  rw [ringKrullDim_segreSubalgebra K σ τ] at h; exact WithBot.coe_inj.mp h

end FractionFieldAndDimension

/-! ### Determinantal / Segre cone linear-intersection theorem -/

section SegreConeIntersection

private lemma constantCoeff_segreHom_eq {R σ τ : Type*} [CommSemiring R]
    (p : MvPolynomial (σ × τ) R) :
    constantCoeff (segreHom R σ τ p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [segreHom_def]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p q _ =>
    rw [map_mul, map_mul, map_mul, segreHom_X, constantCoeff_segreGen, constantCoeff_X, mul_zero,
      mul_zero]

/-- **Segre cone intersection theorem (positive-degree forms)**: over an algebraically closed
field `K`, for finite nonempty `σ` and `τ`, any `k < Nat.card σ + Nat.card τ - 1` homogeneous
polynomials `ℓ : Fin k → MvPolynomial (σ × τ) K` of positive degrees admit nonzero `a : σ → K` and
`b : τ → K` such that every `ℓ t` vanishes at `fun p ↦ a p.1 * b p.2`. -/
theorem exists_segre_eval_eq_zero_of_isHomogeneous_of_lt {K σ τ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] [Finite τ] [Nonempty σ] [Nonempty τ] {k : ℕ}
    (hk : k < Nat.card σ + Nat.card τ - 1) {d : Fin k → ℕ} (hd : ∀ t, 0 < d t)
    {ℓ : Fin k → MvPolynomial (σ × τ) K} (hℓ : ∀ t, (ℓ t).IsHomogeneous (d t)) :
    ∃ (a : σ → K) (b : τ → K), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ t, eval (fun p : σ × τ ↦ a p.1 * b p.2) (ℓ t) = 0 := by
  -- Step 1: Surject onto `segreSubalgebra` and bound the image ideal's height below `maxIdeal`.
  let S := segreSubalgebra K σ τ
  let φ : MvPolynomial (σ × τ) K →ₐ[K] segreSubalgebra K σ τ :=
    (segreHom K σ τ).codRestrict (segreSubalgebra K σ τ) fun p ↦ by
      rw [← range_segreHom]; exact ⟨p, rfl⟩
  have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    rw [← range_segreHom] at hx; obtain ⟨p, rfl⟩ := hx; exact ⟨p, rfl⟩
  have hφ_ker : RingHom.ker φ.toRingHom = determinantalIdeal K σ τ (Fin 2) := by
    rw [← ker_segreHom_eq_determinantalIdeal]; ext p; simp [RingHom.mem_ker, φ, Subtype.ext_iff]
  let J : Ideal S := Ideal.span (Set.range fun t ↦ φ (ℓ t))
  have hJ_le_max : J ≤ SegreSubalgebra.maxIdeal K σ τ := by
    rw [Ideal.span_le]; rintro _ ⟨t, rfl⟩; rw [SetLike.mem_coe, SegreSubalgebra.mem_maxIdeal_iff]
    change constantCoeff (segreHom K σ τ (ℓ t)) = 0
    rw [constantCoeff_segreHom_eq]; exact (hℓ t).constantCoeff_eq_zero (hd t).ne'
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦
    (SegreSubalgebra.isMaximal_maxIdeal (K := K) (σ := σ) (τ := τ)).ne_top
      (top_le_iff.mp (htop ▸ hJ_le_max))
  have hJ_ht : J.height < (SegreSubalgebra.maxIdeal K σ τ).height := by
    have hcard : (Set.range fun t ↦ φ (ℓ t)).encard ≤ k := by
      rw [← Set.image_univ]; exact (Set.encard_image_le _ Set.univ).trans (by simp)
    rw [height_maxIdeal_segreSubalgebra K σ τ]
    exact ((Ideal.height_span_le_encard_of_span_ne_top hJ_ne_top).trans hcard).trans_lt
      (Nat.cast_lt.mpr hk)
  have hnot_le : ¬ SegreSubalgebra.maxIdeal K σ τ ≤ J.radical := fun hle ↦ by
    have hrad : J.radical.height = J.height := by
      rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes,
        Ideal.radical_minimalPrimes]
    exact not_le_of_gt hJ_ht ((Ideal.height_mono hle).trans_eq hrad)
  -- Step 2: Pull back non-containment to `MvPolynomial (σ × τ) K` and apply Nullstellensatz.
  let I := determinantalIdeal K σ τ (Fin 2) ⊔ Ideal.span (Set.range ℓ)
  have hI_eq : I = J.comap φ.toRingHom := by
    have hmap : (Ideal.span (Set.range ℓ)).map φ.toRingHom = J := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← hmap, Ideal.comap_map_of_surjective φ.toRingHom hφ_surj,
      ← RingHom.ker_eq_comap_bot, hφ_ker, sup_comm]
  have hI_not_le : ¬ idealOfVars (σ × τ) K ≤ I.radical := fun hle ↦ by
    apply hnot_le; rw [SegreSubalgebra.maxIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hX := hle (Ideal.subset_span ⟨(i, j), rfl⟩)
    rw [hI_eq, ← Ideal.comap_radical, Ideal.mem_comap] at hX
    have hgen : φ (X (i, j)) = SegreSubalgebra.gen i j := Subtype.ext (segreHom_X (i, j))
    simpa [← hgen] using hX
  obtain ⟨M, hM_locus, hM_ne⟩ :=
    (exists_ne_zero_mem_zeroLocus_iff_not_le_radical (K := K) I).mpr hI_not_le
  -- Step 3: Identify `[M]` in the Segre locus and rescale to a nonzero rank-one zero `(a, b)`.
  have hz_mem : Projectivization.mk K M hM_ne ∈
      Set.range (Projectivization.segre K (σ := σ) (τ := τ)) := by
    rw [Projectivization.range_segre_eq_zeroLocus_segreBinomial]
    refine (Projectivization.mk_mem_zeroLocus_iff
      (fun q : (σ × σ) × (τ × τ) ↦ isHomogeneous_segreBinomial K q.1.1 q.1.2 q.2.1 q.2.2)
      M hM_ne).mpr fun q ↦ ?_
    rw [← aeval_eq_eval]
    exact hM_locus _ (Ideal.mem_sup_left
      (segreBinomial_mem_determinantalIdeal K q.1.1 q.1.2 q.2.1 q.2.2))
  obtain ⟨⟨p, q⟩, hpq⟩ := hz_mem
  induction p using Projectivization.ind with | h a ha =>
  induction q using Projectivization.ind with | h b hb =>
  rw [Projectivization.segre_mk, Projectivization.mk_eq_mk_iff'] at hpq
  obtain ⟨c, hc⟩ := hpq
  refine ⟨a, b, ha, hb, fun t ↦ ?_⟩
  have hMt : eval M (ℓ t) = 0 := by
    rw [← aeval_eq_eval]; exact hM_locus (ℓ t) (Ideal.mem_sup_right (Ideal.subset_span ⟨t, rfl⟩))
  rw [show (fun p : σ × τ ↦ a p.1 * b p.2) = (c : K) • M from funext fun p ↦ congrFun hc.symm p,
    (hℓ t).eval_smul, hMt, mul_zero]

/-- **Segre cone linear-intersection theorem**: over an algebraically closed field `K`, for finite
nonempty `σ` and `τ`, if `k < Nat.card σ + Nat.card τ - 1` and `ℓ : Fin k → MvPolynomial (σ × τ) K`
consists of degree-`1` homogeneous forms, then there exist nonzero `a : σ → K` and `b : τ → K`
such that `∀ t, eval (fun p : σ × τ ↦ a p.1 * b p.2) (ℓ t) = 0`. -/
theorem exists_segre_eval_eq_zero_of_lt {K σ τ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] [Finite τ] [Nonempty σ] [Nonempty τ] {k : ℕ}
    (hk : k < Nat.card σ + Nat.card τ - 1)
    {ℓ : Fin k → MvPolynomial (σ × τ) K} (hℓ : ∀ t, (ℓ t).IsHomogeneous 1) :
    ∃ (a : σ → K) (b : τ → K), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ t, eval (fun p : σ × τ ↦ a p.1 * b p.2) (ℓ t) = 0 :=
  exists_segre_eval_eq_zero_of_isHomogeneous_of_lt hk (fun _ ↦ Nat.one_pos) hℓ

end SegreConeIntersection

/-! ### Subalgebra Krull-dimension bound and simultaneous hyperplane-avoidance dimension drop -/

section SubalgebraAndHyperplaneAvoidance

/-- An injective `K`-algebra homomorphism between finitely generated domains over a field `K`
implies `ringKrullDim A ≤ ringKrullDim B`. -/
theorem ringKrullDim_le_of_injective_of_finiteType {K A B : Type*} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (hf : Function.Injective f) :
    ringKrullDim A ≤ ringKrullDim B := by
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, TauCeti.ringKrullDim_eq_toNat_trdeg K B]
  have htr := lift_trdeg_le_of_injective f hf
  obtain ⟨nA, hnA⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := K) (S := A))
  obtain ⟨nB, hnB⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := K) (S := B))
  rw [hnA, hnB, Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le] at htr
  rw [hnA, hnB, Cardinal.toNat_natCast, Cardinal.toNat_natCast]; exact_mod_cast htr

/-- For any `K`-algebra homomorphism `φ : MvPolynomial μ K →ₐ[K] segreSubalgebra K σ τ` with
`μ, σ, τ` finite and `σ, τ` nonempty, `ringKrullDim (MvPolynomial μ K ⧸ RingHom.ker φ.toRingHom)`
is bounded above by `Nat.card σ + Nat.card τ - 1`. -/
theorem ringKrullDim_quotient_ker_le_of_segreSubalgebra {K μ σ τ : Type*}
    [Field K] [Finite μ] [Finite σ] [Finite τ] [Nonempty σ] [Nonempty τ]
    (φ : MvPolynomial μ K →ₐ[K] segreSubalgebra K σ τ) :
    ringKrullDim (MvPolynomial μ K ⧸ RingHom.ker φ.toRingHom) ≤
      (Nat.card σ + Nat.card τ - 1 : ℕ) := by
  let A := MvPolynomial μ K ⧸ RingHom.ker φ.toRingHom
  let φbar : A →ₐ[K] segreSubalgebra K σ τ := Ideal.kerLiftAlg φ
  have h_inj : Function.Injective φbar := Ideal.kerLiftAlg_injective φ
  have : IsDomain A := h_inj.isDomain φbar.toRingHom
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
  exact (ringKrullDim_le_of_injective_of_finiteType φbar h_inj).trans_eq
    (ringKrullDim_segreSubalgebra K σ τ)

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma idealOfVars_le_radical_of_ringKrullDim_le_zero {K μ : Type*} [Field K]
    {P : Ideal (MvPolynomial μ K)}
    (hPhom : P.IsHomogeneous (homogeneousSubmodule μ K))
    (hdim : ringKrullDim (MvPolynomial μ K ⧸ P) ≤ (0 : ℕ)) :
    idealOfVars μ K ≤ P.radical := by
  rw [← Ideal.sInf_minimalPrimes, le_sInf_iff]
  intro Q hQ
  have hQprime : Q.IsPrime := hQ.isPrime
  have hQle : Q ≤ idealOfVars μ K := (le_idealOfVars_iff_ne_top_of_isHomogeneous
    (hPhom.isHomogeneous_of_mem_minimalPrimes hQ)).mpr hQprime.ne_top
  rcases hQle.eq_or_lt with heq | hlt
  · exact heq.ge
  · exfalso
    have hfield_dim : ringKrullDim (MvPolynomial μ K ⧸ idealOfVars μ K) = 0 :=
      ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
        (isMaximal_idealOfVars μ K))
    have hlt_dim := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
    rw [hfield_dim, zero_add] at hlt_dim
    exact absurd ((hlt_dim.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective hQ.le))).trans hdim) (by decide)

private lemma zeroLocus_subset_zero_of_idealOfVars_le_radical {K μ : Type*} [Field K]
    {I : Ideal (MvPolynomial μ K)} (hle : idealOfVars μ K ≤ I.radical) :
    zeroLocus K I ⊆ {0} := fun x hx ↦ Set.mem_singleton_iff.mpr <| funext fun j ↦ by
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hle (Ideal.subset_span ⟨j, rfl⟩))
  exact eq_zero_of_pow_eq_zero (by simpa [map_pow, aeval_X] using hx ((X j : _) ^ m) hm)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Single-step hyperplane-avoidance dimension drop: over an infinite field `K`, for any finite
family of proper homogeneous ideals `P i : Ideal (MvPolynomial μ K)` (`[Finite μ]`, `[Finite ι]`)
with `ringKrullDim (MvPolynomial μ K ⧸ P i) ≤ k + 1`, there exists a degree-`1` homogeneous form
`ℓ` such that every `P i ⊔ Ideal.span {ℓ}` remains homogeneous, proper, and has quotient Krull
dimension at most `k`. -/
theorem exists_linearForm_ringKrullDim_quotient_sup_le {K μ ι : Type*} [Field K] [Infinite K]
    [Finite μ] [Finite ι] (P : ι → Ideal (MvPolynomial μ K))
    (hPhom : ∀ i, (P i).IsHomogeneous (homogeneousSubmodule μ K)) (hPne : ∀ i, P i ≠ ⊤)
    {k : ℕ} (hdim : ∀ i, ringKrullDim (MvPolynomial μ K ⧸ P i) ≤ (k + 1 : ℕ)) :
    ∃ ℓ : MvPolynomial μ K, ℓ.IsHomogeneous 1 ∧
      ∀ i, (P i ⊔ Ideal.span {ℓ}).IsHomogeneous (homogeneousSubmodule μ K) ∧
        P i ⊔ Ideal.span {ℓ} ≠ ⊤ ∧
        ringKrullDim (MvPolynomial μ K ⧸ (P i ⊔ Ideal.span {ℓ})) ≤ (k : ℕ) := by
  classical
  -- Step 1: Collect the finite family of minimal primes of `P i` distinct from `idealOfVars`.
  let R := MvPolynomial μ K; let V₁ := homogeneousSubmodule μ K 1
  let badPrimes : Set (Ideal R) := {Q | ∃ i : ι, Q ∈ (P i).minimalPrimes ∧ Q ≠ idealOfVars μ K}
  have hbad_fin : badPrimes.Finite := by
    have hbad_eq : badPrimes = ⋃ i : ι, {Q ∈ (P i).minimalPrimes | Q ≠ idealOfVars μ K} := by
      ext Q; simp only [badPrimes, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact exists_congr fun _ ↦ Iff.rfl
    exact hbad_eq ▸ Set.finite_iUnion fun i ↦
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R (P i)).subset (Set.sep_subset _ _)
  -- Step 2: Choose a degree-1 form `ℓ` outside all `Q ∈ badPrimes` using infinite `K`.
  have : Finite badPrimes := hbad_fin.to_subtype
  let U : badPrimes → Submodule K V₁ := fun Q ↦ (Q.val.restrictScalars K).comap V₁.subtype
  have hU_ne_top : ∀ Q : badPrimes, U Q ≠ ⊤ := by
    rintro ⟨Q, i, hQi, hQne⟩ htop
    have hid_le : idealOfVars μ K ≤ Q := by
      rw [idealOfVars, Ideal.span_le]; rintro _ ⟨j, rfl⟩
      exact (htop.symm ▸ Submodule.mem_top :
        (⟨X j, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K j)⟩ : V₁) ∈
          U ⟨Q, i, hQi, hQne⟩)
    exact hQne (le_antisymm ((le_idealOfVars_iff_ne_top_of_isHomogeneous
      ((hPhom i).isHomogeneous_of_mem_minimalPrimes hQi)).mpr hQi.isPrime.ne_top) hid_le)
  obtain ⟨ℓv, hℓv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hU_ne_top
  let ℓ : R := ℓv.val
  have hℓ_hom : ℓ.IsHomogeneous 1 := (mem_homogeneousSubmodule 1 ℓ).mp ℓv.property
  have hℓ_var : ℓ ∈ idealOfVars μ K := by
    rw [← ker_constantCoeff, RingHom.mem_ker]; exact hℓ_hom.constantCoeff_eq_zero one_ne_zero
  -- Step 3: Verify homogeneity, properness, and the Krull-dimension drop on each `P i ⊔ {ℓ}`.
  refine ⟨ℓ, hℓ_hom, fun i ↦ ?_⟩
  let P' := P i ⊔ Ideal.span {ℓ}
  have hP'hom : P'.IsHomogeneous (homogeneousSubmodule μ K) := (hPhom i).sup
    (Ideal.homogeneous_span _ {ℓ} fun _ hx ↦ ⟨1, Set.mem_singleton_iff.mp hx ▸ hℓ_hom⟩)
  have hP'ne : P' ≠ ⊤ := fun htop ↦ (isMaximal_idealOfVars μ K).ne_top (top_le_iff.mp (htop ▸
    sup_le ((le_idealOfVars_iff_ne_top_of_isHomogeneous (hPhom i)).mpr (hPne i))
      (Ideal.span_singleton_le_iff_mem _ |>.mpr hℓ_var)))
  refine ⟨hP'hom, hP'ne, ?_⟩
  have : Nontrivial (R ⧸ P') := Ideal.Quotient.nontrivial_iff.mpr hP'ne
  rw [ringKrullDim, Order.krullDim_eq_iSup_length, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  refine iSup_le fun l ↦ ?_
  let M : Ideal R := l.head.asIdeal.comap (Ideal.Quotient.mk P')
  have hMprime : M.IsPrime := Ideal.IsPrime.comap _
  have hP'M : P' ≤ M := by rw [← Ideal.mk_ker (I := P')]; exact Ideal.ker_le_comap _
  obtain ⟨Q, hQi, hQM⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hP'M)
  have hMdim : ringKrullDim (R ⧸ M) ≤ (k : ℕ) := by
    by_cases hQid : Q = idealOfVars μ K
    · rw [((isMaximal_idealOfVars μ K).eq_of_le hMprime.ne_top (hQid ▸ hQM)).symm,
        ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
          (isMaximal_idealOfVars μ K))]
      exact Nat.cast_nonneg k
    · have hQM_lt : Q < M := lt_of_le_of_ne hQM fun heq ↦ hℓv ⟨Q, ⟨i, hQi, hQid⟩⟩
        (heq ▸ hP'M (Ideal.mem_sup_right (Ideal.mem_span_singleton_self ℓ)))
      have hQprime : Q.IsPrime := hQi.isPrime
      have hadd : ringKrullDim (R ⧸ M) + 1 ≤ (k : ℕ) + 1 :=
        ((TauCeti.ringKrullDim_quotient_add_one_le_of_lt hQM_lt).trans
          (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hQi.le))).trans
          (by simpa using hdim i)
      have : Nontrivial (R ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hMprime.ne_top
      obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (WithBot.bot_lt_iff_ne_bot.mp
        (WithBot.bot_lt_coe 0 |>.trans_le (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ M))))
      rw [← hd] at hadd ⊢
      have hadd' : d + 1 ≤ (k : ℕ∞) + 1 := WithBot.coe_le_coe.mp (by simpa using hadd)
      exact WithBot.coe_le_coe.mpr
        ((WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hadd')
  have hco := WithBot.coe_le_coe.mpr (Order.length_le_coheight_head (p := l))
  rw [PrimeSpectrum.coheight_eq_ringKrullDim_quotient] at hco
  have heq_quot : ringKrullDim ((R ⧸ P') ⧸ l.head.asIdeal) = ringKrullDim (R ⧸ M) :=
    ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective
      (Ideal.Quotient.mk P') Ideal.Quotient.mk_surjective l.head.asIdeal).symm).trans
      (DoubleQuot.quotQuotEquivQuotOfLE hP'M))
  exact WithBot.coe_le_coe.mp ((hco.trans_eq heq_quot).trans hMdim)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Simultaneous hyperplane-avoidance dimension drop**: over an infinite field `K` (in particular
any algebraically closed field `K`), given a finite family `{P i | i : ι}` of proper homogeneous
ideals in `MvPolynomial μ K` (`[Finite μ]`, `[Finite ι]`) with
`∀ i, ringKrullDim (MvPolynomial μ K ⧸ P i) ≤ k`, there exist `k` degree-`1` homogeneous forms
`L : Fin k → MvPolynomial μ K` such that for every `i : ι`,
`MvPolynomial.zeroLocus K (P i ⊔ Ideal.span (Set.range L)) ⊆ {0}`. -/
theorem exists_linearForms_zeroLocus_subset_zero {K μ ι : Type*} [Field K] [Infinite K]
    [Finite μ] [Finite ι] (P : ι → Ideal (MvPolynomial μ K))
    (hPhom : ∀ i, (P i).IsHomogeneous (homogeneousSubmodule μ K)) (hPne : ∀ i, P i ≠ ⊤)
    {k : ℕ} (hdim : ∀ i, ringKrullDim (MvPolynomial μ K ⧸ P i) ≤ (k : ℕ)) :
    ∃ L : Fin k → MvPolynomial μ K,
      (∀ t, (L t).IsHomogeneous 1) ∧
      ∀ i, zeroLocus K (P i ⊔ Ideal.span (Set.range L)) ⊆ {0} := by
  induction k generalizing P with
  | zero =>
    refine ⟨Fin.elim0, fun t ↦ t.elim0, fun i ↦ ?_⟩
    rw [show Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial μ K)) = ⊥ by
      simp [Set.range_eq_empty], sup_bot_eq]
    exact zeroLocus_subset_zero_of_idealOfVars_le_radical
      (idealOfVars_le_radical_of_ringKrullDim_le_zero (hPhom i) (hdim i))
  | succ k ih =>
    obtain ⟨ℓ, hℓ, hstep⟩ := exists_linearForm_ringKrullDim_quotient_sup_le P hPhom hPne hdim
    obtain ⟨L', hL'hom, hL'locus⟩ := ih (fun i ↦ P i ⊔ Ideal.span {ℓ})
      (fun i ↦ (hstep i).1) (fun i ↦ (hstep i).2.1) (fun i ↦ (hstep i).2.2)
    refine ⟨Fin.cons ℓ L', fun t ↦ Fin.cases hℓ hL'hom t, fun i ↦ ?_⟩
    rw [show Ideal.span (Set.range (Fin.cons ℓ L')) = Ideal.span {ℓ} ⊔ Ideal.span (Set.range L') by
      rw [Fin.range_cons, ← Set.singleton_union, Ideal.span_union], ← sup_assoc]
    exact hL'locus i

private lemma eval_linear_of_isHomogeneous_one {K μ : Type*} [Field K] [Finite μ]
    {f : MvPolynomial μ K} (hf : f.IsHomogeneous 1) :
    IsLinearMap K (fun x : μ → K ↦ eval x f) := by
  classical
  have := Fintype.ofFinite μ
  have heval (z : μ → K) : eval z f = ∑ j : μ, f.coeff (Finsupp.single j 1) * z j := by
    have h1 : f = ∑ j : μ, f.coeff (Finsupp.single j 1) • X j := by
      simpa [homogeneousComponent_eq_self ((mem_homogeneousSubmodule 1 f).mpr hf)] using
        homogeneousComponent_one_eq_sum f
    conv_lhs => rw [h1]
    simp [map_sum]
  exact ⟨fun x y ↦ by simp [heval, mul_add, Finset.sum_add_distrib],
    fun c x ↦ by simp [heval, Finset.mul_sum, mul_left_comm]⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Subspace avoidance (`Nat.card` form): under the hypotheses of
`exists_linearForms_zeroLocus_subset_zero`, there exists a `K`-linear subspace
`W : Submodule K (μ → K)` with `Nat.card μ ≤ Module.finrank K W + k` avoiding every nonzero point
of every `zeroLocus K (P i)`. -/
theorem exists_submodule_disjoint_zeroLocus_natCard {K μ ι : Type*} [Field K] [Infinite K]
    [Finite μ] [Finite ι] (P : ι → Ideal (MvPolynomial μ K))
    (hPhom : ∀ i, (P i).IsHomogeneous (homogeneousSubmodule μ K)) (hPne : ∀ i, P i ≠ ⊤)
    {k : ℕ} (hdim : ∀ i, ringKrullDim (MvPolynomial μ K ⧸ P i) ≤ (k : ℕ)) :
    ∃ W : Submodule K (μ → K),
      Nat.card μ ≤ Module.finrank K W + k ∧
      ∀ i, ∀ x ∈ W, x ≠ 0 → x ∉ zeroLocus K (P i) := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨L, hLhom, hLlocus⟩ := exists_linearForms_zeroLocus_subset_zero P hPhom hPne hdim
  let Φ : (μ → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun x t ↦ eval x (L t)
      map_add' := fun x y ↦ funext fun t ↦ (eval_linear_of_isHomogeneous_one (hLhom t)).map_add x y
      map_smul' := fun c x ↦ funext fun t ↦
        (eval_linear_of_isHomogeneous_one (hLhom t)).map_smul c x }
  let W : Submodule K (μ → K) := LinearMap.ker Φ
  refine ⟨W, ?_, fun i x hxW hx0 hxP ↦ hx0 ?_⟩
  · have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fintype_fun_eq_card] at hrank
    have hrange_le : Module.finrank K (LinearMap.range Φ) ≤ k := by
      have h1 := Submodule.finrank_le (LinearMap.range Φ)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1; exact h1
    change Module.finrank K (LinearMap.range Φ) + Module.finrank K W = Fintype.card μ at hrank
    rw [Nat.card_eq_fintype_card]; omega
  · have hx_span : x ∈ zeroLocus K (Ideal.span (Set.range L)) := by
      simp only [zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval]
      exact fun t ↦ congrFun (LinearMap.mem_ker.mp hxW) t
    exact Set.mem_singleton_iff.mp (hLlocus i fun f hf ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      rw [map_add, hxP f₁ hf₁, hx_span f₂ hf₂, add_zero])

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Subspace avoidance (`Fintype.card` form): under `[Fintype μ]`, there exists a `K`-linear
subspace `W : Submodule K (μ → K)` with `Fintype.card μ ≤ Module.finrank K W + k` avoiding every
nonzero point of every `zeroLocus K (P i)`. -/
theorem exists_submodule_disjoint_zeroLocus {K μ ι : Type*} [Field K] [Infinite K]
    [Fintype μ] [Finite ι] (P : ι → Ideal (MvPolynomial μ K))
    (hPhom : ∀ i, (P i).IsHomogeneous (homogeneousSubmodule μ K)) (hPne : ∀ i, P i ≠ ⊤)
    {k : ℕ} (hdim : ∀ i, ringKrullDim (MvPolynomial μ K ⧸ P i) ≤ (k : ℕ)) :
    ∃ W : Submodule K (μ → K),
      Fintype.card μ ≤ Module.finrank K W + k ∧
      ∀ i, ∀ x ∈ W, x ≠ 0 → x ∉ zeroLocus K (P i) := by
  simpa only [Nat.card_eq_fintype_card] using
    exists_submodule_disjoint_zeroLocus_natCard P hPhom hPne hdim

end SubalgebraAndHyperplaneAvoidance

/-! ### Concrete base cases and sharpness witnesses under standard Lean axioms -/

section ConcreteWitnesses

/-- Concrete Krull-dimension base case over `ℚ`:
`ringKrullDim (segreSubalgebra ℚ (Fin 2) (Fin 2)) = 3`. -/
theorem ringKrullDim_segreSubalgebra_rat_fin_two :
    ringKrullDim (segreSubalgebra ℚ (Fin 2) (Fin 2)) = 3 := by
  rw [ringKrullDim_segreSubalgebra]; norm_num

/-- Concrete augmentation-height base case over `ℚ`:
`(SegreSubalgebra.maxIdeal ℚ (Fin 2) (Fin 2)).height = 3`. -/
theorem height_maxIdeal_segreSubalgebra_rat_fin_two :
    (SegreSubalgebra.maxIdeal ℚ (Fin 2) (Fin 2)).height = 3 := by
  rw [height_maxIdeal_segreSubalgebra]; norm_num

/-- Sharpness witness for the Segre cone linear-intersection theorem over `AlgebraicClosure ℚ`:
the `3 = 2 + 2 - 1` linear forms `Z (0, 0)`, `Z (1, 1)`, and `Z (0, 1) + Z (1, 0)` on
`Fin 2 × Fin 2` cut out only trivial rank-one matrices `a = 0 ∨ b = 0`. -/
theorem exists_three_linearForms_segre_only_trivial_algClosure_rat :
    ∃ ℓ : Fin 3 → MvPolynomial (Fin 2 × Fin 2) (AlgebraicClosure ℚ),
      (∀ t, (ℓ t).IsHomogeneous 1) ∧
      ∀ a b : Fin 2 → AlgebraicClosure ℚ,
        (∀ t, eval (fun p : Fin 2 × Fin 2 ↦ a p.1 * b p.2) (ℓ t) = 0) →
        a = 0 ∨ b = 0 := by
  let ℓ : Fin 3 → MvPolynomial (Fin 2 × Fin 2) (AlgebraicClosure ℚ) :=
    fun t ↦ match t with | 0 => X (0, 0) | 1 => X (1, 1) | 2 => X (0, 1) + X (1, 0)
  refine ⟨ℓ, fun t ↦ ?_, fun a b hab ↦ ?_⟩
  · fin_cases t <;> simp [ℓ, isHomogeneous_X, IsHomogeneous.add]
  · have h0 : a 0 * b 0 = 0 := by simpa [ℓ] using hab 0
    have h1 : a 1 * b 1 = 0 := by simpa [ℓ] using hab 1
    have h2 : a 0 * b 1 + a 1 * b 0 = 0 := by simpa [ℓ] using hab 2
    by_cases ha0 : a 0 = 0
    · by_cases ha1 : a 1 = 0
      · left; ext i; fin_cases i <;> assumption
      · have hb1 := (mul_eq_zero.mp h1).resolve_left ha1
        have hb0 := (mul_eq_zero.mp (by simpa [ha0] using h2)).resolve_left ha1
        right; ext j; fin_cases j <;> assumption
    · have hb0 := (mul_eq_zero.mp h0).resolve_left ha0
      have hb1 := (mul_eq_zero.mp (by simpa [hb0] using h2)).resolve_left ha0
      right; ext j; fin_cases j <;> assumption

end ConcreteWitnesses

end MvPolynomial
