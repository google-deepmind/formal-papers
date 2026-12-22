module

public import PaperLib.Dynamics.Ergodic.AtkinsonRecurrence
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Skew Products, Invariant Product Measures, and Atkinson–Schmidt Recurrence

This module develops additive skew products over measure-preserving base maps, two-sided Birkhoff
cocycles for invertible base maps, invariant product measures with right-invariant fiber measures
(including additive Haar measures, Lebesgue measure `volume` on `ℝ`, and `Measure.count` on `ℤ`),
the equivalence between skew-product recurrence and conservativity, and the Atkinson–Schmidt
recurrence theorem for integrable zero-mean cocycles over ergodic probability-preserving systems.

## Main declarations

- `MeasureTheory.skewProduct`, `MeasureTheory.skewProduct_def`, `MeasureTheory.skewProduct_apply`,
  `MeasureTheory.skewProduct_fst`, `MeasureTheory.skewProduct_snd`,
  `MeasureTheory.skewProduct_iterate`, `MeasureTheory.skewProduct_iterate'`: skew products
  `(x, g) ↦ (T x, g + φ x)` and forward iterates via `birkhoffSum`.
- `MeasureTheory.skewProductEquiv`, `MeasureTheory.skewProductMeasurableEquiv`,
  `MeasureTheory.birkhoffSumInt`, `MeasureTheory.skewProductEquiv_zpow_apply`,
  `MeasureTheory.skewProductEquiv_zpow_neg_apply`, `MeasureTheory.birkhoffSumInt_add`,
  `MeasureTheory.birkhoffSumInt_neg`: invertible skew products and two-sided cocycles.
- `MeasureTheory.measurable_skewProduct`, `MeasureTheory.MeasurePreserving.skewProduct_prod`,
  `MeasureTheory.MeasurePreserving.skewProduct_prod_addHaar`,
  `MeasureTheory.MeasurePreserving.skewProduct_prod_volume`,
  `MeasureTheory.MeasurePreserving.skewProduct_prod_count`,
  `MeasureTheory.MeasurePreserving.skewProductMeasurableEquiv_prod`: measurability and measure
  preservation for right-invariant, Haar, Lebesgue, and counting fiber measures.
- `MeasureTheory.IsRecurrentSkewProduct`, `MeasureTheory.isRecurrentSkewProduct_def`,
  `MeasureTheory.isRecurrentSkewProduct_iff`,
  `MeasureTheory.isRecurrentSkewProduct_iff_nonempty_image_inter`,
  `MeasureTheory.isRecurrentSkewProduct_iff_exists_zpow_ne_zero`,
  `MeasureTheory.Conservative.exists_mem_iterate_birkhoffSum_mem_nhds`,
  `MeasureTheory.Conservative.isRecurrentSkewProduct`,
  `MeasureTheory.MeasurePreserving.conservative_skewProduct_of_isRecurrentSkewProduct`,
  `MeasureTheory.MeasurePreserving.conservative_skewProduct_iff_isRecurrentSkewProduct`:
  recurrence predicate and equivalence with `Conservative (skewProduct T φ) (μ.prod volume)`.
- `Ergodic.ae_mem_imp_infinite_birkhoffSum_abs_lt`,
  `Ergodic.measure_inter_infinite_birkhoffSum_abs_lt`,
  `Ergodic.isRecurrentSkewProduct_of_integral_eq_zero`,
  `Ergodic.integral_eq_zero_of_isRecurrentSkewProduct`,
  `Ergodic.isRecurrentSkewProduct_iff_integral_eq_zero`,
  `Ergodic.conservative_skewProduct_of_integral_eq_zero`,
  `Ergodic.conservative_skewProduct_iff_integral_eq_zero`,
  `Ergodic.skewProduct_volume_recurrence`: simultaneous Atkinson recurrence and Atkinson–Schmidt
  characterization for `ℝ`-valued cocycles.
- `Ergodic.ae_mem_imp_infinite_birkhoffSum_int_eq_zero`,
  `MeasureTheory.MeasurePreserving.conservative_skewProduct_int_iff`,
  `Ergodic.conservative_skewProduct_int_iff_integral_eq_zero`: integer-valued specialization for
  `Measure.count` on `ℤ`.
- `MeasureTheory.boolSignIntObs`, `MeasureTheory.exists_nontrivial_skewProduct_witnesses`:
  nontrivial separation witnesses on `(Bool, uniformBoolMeasure, Bool.not)`.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Skew Products, Iterates, and Invertible Two-Sided Cocycles -/

section SkewProductBasic

/-- The skew-product transformation `(x, g) ↦ (T x, g + φ x)` over a base map `T : X → Y`
with cocycle `φ : X → G`. -/
def skewProduct {X Y G : Type*} [Add G] (T : X → Y) (φ : X → G) (p : X × G) : Y × G :=
  (T p.1, p.2 + φ p.1)

/-- Definitional expansion of `MeasureTheory.skewProduct`. -/
lemma skewProduct_def {X Y G : Type*} [Add G] (T : X → Y) (φ : X → G) :
    skewProduct T φ = fun p : X × G ↦ (T p.1, p.2 + φ p.1) := rfl

/-- Evaluation of `MeasureTheory.skewProduct` on a pair `(x, g)`. -/
@[simp, grind =]
lemma skewProduct_apply {X Y G : Type*} [Add G] (T : X → Y) (φ : X → G) (x : X) (g : G) :
    skewProduct T φ (x, g) = (T x, g + φ x) := rfl

/-- First coordinate of `MeasureTheory.skewProduct`. -/
@[simp, grind =]
lemma skewProduct_fst {X Y G : Type*} [Add G] (T : X → Y) (φ : X → G) (p : X × G) :
    (skewProduct T φ p).1 = T p.1 := rfl

/-- Second coordinate of `MeasureTheory.skewProduct`. -/
@[simp, grind =]
lemma skewProduct_snd {X Y G : Type*} [Add G] (T : X → Y) (φ : X → G) (p : X × G) :
    (skewProduct T φ p).2 = p.2 + φ p.1 := rfl

/-- Forward iterates of `MeasureTheory.skewProduct` are governed by `birkhoffSum`. -/
@[simp, grind =]
theorem skewProduct_iterate {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G) (n : ℕ)
    (x : X) (g : G) :
    (skewProduct T φ)^[n] (x, g) = (T^[n] x, g + birkhoffSum T φ n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, skewProduct_apply, iterate_succ_apply', birkhoffSum_succ_apply,
      add_assoc]

/-- Forward iterates of `MeasureTheory.skewProduct` evaluated at an arbitrary pair `p : X × G`. -/
theorem skewProduct_iterate' {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G) (n : ℕ)
    (p : X × G) :
    (skewProduct T φ)^[n] p = (T^[n] p.1, p.2 + birkhoffSum T φ n p.1) :=
  skewProduct_iterate T φ n p.1 p.2

/-- The skew-product permutation on `X × G` induced by a bijection `e : Equiv.Perm X` and an
additive-group-valued cocycle `φ : X → G`. -/
def skewProductEquiv {X G : Type*} [AddGroup G] (e : Equiv.Perm X) (φ : X → G) :
    Equiv.Perm (X × G) where
  toFun := skewProduct e φ
  invFun := skewProduct e.symm (fun y ↦ -φ (e.symm y))
  left_inv p := by ext <;> simp [add_assoc]
  right_inv p := by ext <;> simp [add_assoc]

/-- Definitional coercion of `MeasureTheory.skewProductEquiv` to a function. -/
lemma skewProductEquiv_def {X G : Type*} [AddGroup G] (e : Equiv.Perm X) (φ : X → G) :
    (skewProductEquiv e φ : X × G → X × G) = skewProduct e φ := rfl

/-- Forward evaluation of `MeasureTheory.skewProductEquiv`. -/
@[simp, grind =]
lemma skewProductEquiv_apply {X G : Type*} [AddGroup G] (e : Equiv.Perm X) (φ : X → G)
    (x : X) (g : G) :
    skewProductEquiv e φ (x, g) = (e x, g + φ x) := rfl

/-- Inverse evaluation of `MeasureTheory.skewProductEquiv`. -/
@[simp, grind =]
lemma skewProductEquiv_symm_apply {X G : Type*} [AddGroup G] (e : Equiv.Perm X) (φ : X → G)
    (x : X) (g : G) :
    (skewProductEquiv e φ).symm (x, g) = (e.symm x, g - φ (e.symm x)) :=
  Prod.ext rfl (sub_eq_add_neg g (φ (e.symm x))).symm

/-- The inverse of `skewProductEquiv e φ` is the skew product over `e.symm` with cocycle
`-φ ∘ e.symm`. -/
lemma skewProductEquiv_symm_eq {X G : Type*} [AddGroup G] (e : Equiv.Perm X) (φ : X → G) :
    (skewProductEquiv e φ).symm = skewProductEquiv e.symm (fun y ↦ -φ (e.symm y)) := by
  ext ⟨x, g⟩ <;> simp [sub_eq_add_neg]

private lemma birkhoffSum_perm_symm_comp {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X)
    (φ : X → G) (n : ℕ) (x : X) :
    birkhoffSum e φ n (e.symm^[n] x) = birkhoffSum e.symm (φ ∘ e.symm) n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply', birkhoffSum_succ_apply, iterate_succ_apply',
      e.apply_symm_apply, ih x, add_comm]
    rfl

/-- Two-sided `ℤ`-indexed Birkhoff sum of a cocycle `φ : X → G` over a permutation
`e : Equiv.Perm X`. For `n ≥ 0` it equals `birkhoffSum e φ n x`, and for negative integers `-n`
it equals `-birkhoffSum e φ n ((e ^ (-(n : ℤ))) x)`. -/
def birkhoffSumInt {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G) :
    ℤ → X → G
  | (n : ℕ), x => birkhoffSum e φ n x
  | Int.negSucc n, x => -birkhoffSum e.symm (φ ∘ e.symm) (n + 1) x

/-- Definitional expansion of `MeasureTheory.birkhoffSumInt` on non-negative integers. -/
@[simp, grind =]
lemma birkhoffSumInt_natCast {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G)
    (n : ℕ) (x : X) :
    birkhoffSumInt e φ (n : ℤ) x = birkhoffSum e φ n x := rfl

/-- At `0`, the two-sided Birkhoff sum vanishes. -/
@[simp, grind =]
lemma birkhoffSumInt_zero {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G)
    (x : X) :
    birkhoffSumInt e φ 0 x = 0 := by simp [birkhoffSumInt]

/-- At `1`, the two-sided Birkhoff sum equals `φ x`. -/
@[simp, grind =]
lemma birkhoffSumInt_one {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G)
    (x : X) :
    birkhoffSumInt e φ 1 x = φ x := by
  change birkhoffSum e φ 1 x = φ x
  simp

/-- At `-1`, the two-sided Birkhoff sum equals `-φ (e.symm x)`. -/
@[simp, grind =]
lemma birkhoffSumInt_neg_one {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G)
    (x : X) :
    birkhoffSumInt e φ (-1) x = -φ (e.symm x) := by
  change -birkhoffSum e.symm (φ ∘ e.symm) 1 x = -φ (e.symm x)
  simp

/-- Evaluation of `MeasureTheory.birkhoffSumInt` at `-(n : ℤ)` via the backward cocycle. -/
lemma birkhoffSumInt_neg_natCast_symm {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X)
    (φ : X → G) (n : ℕ) (x : X) :
    birkhoffSumInt e φ (-(n : ℤ)) x = -birkhoffSum e.symm (φ ∘ e.symm) n x := by
  cases n with
  | zero => simp
  | succ n => rfl

/-- Evaluation of `MeasureTheory.birkhoffSumInt` at `-(n : ℤ)` via forward sums from
`(e ^ (-(n : ℤ))) x`. -/
lemma birkhoffSumInt_neg_natCast {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X)
    (φ : X → G) (n : ℕ) (x : X) :
    birkhoffSumInt e φ (-(n : ℤ)) x = -birkhoffSum e φ n ((e ^ (-(n : ℤ))) x) := by
  rw [birkhoffSumInt_neg_natCast_symm, ← birkhoffSum_perm_symm_comp, zpow_neg, zpow_natCast,
    ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]

/-- Integer powers of `MeasureTheory.skewProductEquiv` in terms of `birkhoffSumInt`. -/
theorem skewProductEquiv_zpow_apply {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X)
    (φ : X → G) (z : ℤ) (x : X) (g : G) :
    ((skewProductEquiv e φ) ^ z) (x, g) = ((e ^ z) x, g + birkhoffSumInt e φ z x) := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow, skewProductEquiv_def,
      skewProduct_iterate, birkhoffSumInt_natCast]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]
    have hinv : (skewProductEquiv e φ).symm^[n + 1] (x, g) =
        ((skewProduct e.symm (fun y ↦ -φ (e.symm y)))^[n + 1]) (x, g) := rfl
    have hneg : birkhoffSum (⇑e.symm) (fun y ↦ -φ (e.symm y)) (n + 1) x =
        -birkhoffSum (⇑e.symm) (φ ∘ ⇑e.symm) (n + 1) x :=
      birkhoffSum_neg_apply (⇑e.symm) (φ ∘ ⇑e.symm) (n + 1) x
    rw [hinv, skewProduct_iterate, hneg, zpow_negSucc, ← inv_pow,
      Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]
    rfl

/-- Negative integer powers of `MeasureTheory.skewProductEquiv` in terms of forward Birkhoff sums
at the backward iterate `(e ^ (-(n : ℤ))) x`. -/
theorem skewProductEquiv_zpow_neg_apply {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X)
    (φ : X → G) (n : ℕ) (x : X) (g : G) :
    ((skewProductEquiv e φ) ^ (-(n : ℤ))) (x, g) =
      ((e ^ (-(n : ℤ))) x, g - birkhoffSum e φ n ((e ^ (-(n : ℤ))) x)) := by
  rw [skewProductEquiv_zpow_apply, birkhoffSumInt_neg_natCast, sub_eq_add_neg]

/-- Negative integer powers of `MeasureTheory.skewProductEquiv` in terms of `e.symm`-iterates. -/
theorem skewProductEquiv_zpow_neg_apply_symm {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X)
    (φ : X → G) (n : ℕ) (x : X) (g : G) :
    ((skewProductEquiv e φ) ^ (-(n : ℤ))) (x, g) =
      (e.symm^[n] x, g - birkhoffSum e.symm (φ ∘ e.symm) n x) := by
  rw [skewProductEquiv_zpow_apply, birkhoffSumInt_neg_natCast_symm, zpow_neg, zpow_natCast,
    ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv, sub_eq_add_neg]

/-- Full two-sided cocycle identity for `MeasureTheory.birkhoffSumInt`. -/
theorem birkhoffSumInt_add {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G)
    (m n : ℤ) (x : X) :
    birkhoffSumInt e φ (m + n) x = birkhoffSumInt e φ m x + birkhoffSumInt e φ n ((e ^ m) x) := by
  have h1 : ((skewProductEquiv e φ) ^ (m + n)) (x, (0 : G)) =
      ((skewProductEquiv e φ) ^ n) (((skewProductEquiv e φ) ^ m) (x, (0 : G))) := by
    rw [zpow_add, zpow_mul_comm, Equiv.Perm.mul_apply]
  have h2 := congrArg Prod.snd h1
  simpa only [skewProductEquiv_zpow_apply, zero_add] using h2

/-- Inversion formula for `MeasureTheory.birkhoffSumInt`. -/
theorem birkhoffSumInt_neg {X G : Type*} [AddCommGroup G] (e : Equiv.Perm X) (φ : X → G)
    (z : ℤ) (x : X) :
    birkhoffSumInt e φ (-z) x = -birkhoffSumInt e φ z ((e ^ (-z)) x) := by
  have h := birkhoffSumInt_add e φ (-z) z x
  rw [neg_add_cancel, birkhoffSumInt_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Measurable equivalence on `X × G` induced by a measurable automorphism `e : X ≃ᵐ X` and a
measurable cocycle `φ : X → G`. -/
def skewProductMeasurableEquiv {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (e : X ≃ᵐ X) {φ : X → G}
    (hφ : Measurable φ) : X × G ≃ᵐ X × G where
  toEquiv := skewProductEquiv e.toEquiv φ
  measurable_toFun :=
    (e.measurable.comp measurable_fst).prodMk (measurable_snd.add (hφ.comp measurable_fst))
  measurable_invFun :=
    (e.symm.measurable.comp measurable_fst).prodMk
      (measurable_snd.add ((hφ.comp e.symm.measurable).neg.comp measurable_fst))

/-- Definitional expansion of the underlying equivalence of `skewProductMeasurableEquiv`. -/
@[simp, grind =]
lemma skewProductMeasurableEquiv_toEquiv {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (e : X ≃ᵐ X) {φ : X → G}
    (hφ : Measurable φ) :
    (skewProductMeasurableEquiv e hφ).toEquiv = skewProductEquiv e.toEquiv φ := rfl

/-- Forward evaluation of `MeasureTheory.skewProductMeasurableEquiv`. -/
@[simp, grind =]
lemma skewProductMeasurableEquiv_apply {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (e : X ≃ᵐ X) {φ : X → G}
    (hφ : Measurable φ) (x : X) (g : G) :
    skewProductMeasurableEquiv e hφ (x, g) = (e x, g + φ x) := rfl

/-- Inverse evaluation of `MeasureTheory.skewProductMeasurableEquiv`. -/
@[simp, grind =]
lemma skewProductMeasurableEquiv_symm_apply {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (e : X ≃ᵐ X) {φ : X → G}
    (hφ : Measurable φ) (x : X) (g : G) :
    (skewProductMeasurableEquiv e hφ).symm (x, g) = (e.symm x, g - φ (e.symm x)) :=
  skewProductEquiv_symm_apply e.toEquiv φ x g

end SkewProductBasic

/-! ### 2. Measurability and Invariant Product Measures -/

section SkewProductMeasure

/-- A skew product over a measurable base map `T` with a measurable cocycle `φ` is measurable
on the product measurable space `X × G`. -/
@[fun_prop]
theorem measurable_skewProduct {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [Add G] [MeasurableAdd₂ G] {T : X → Y} (hT : Measurable T)
    {φ : X → G} (hφ : Measurable φ) :
    Measurable (skewProduct T φ) :=
  (hT.comp measurable_fst).prodMk (measurable_snd.add (hφ.comp measurable_fst))

/-- **Measure preservation of skew products.** If `T` sends `μ` to `μ'`, `φ : X → G` is
measurable, and `ν` is an `s`-finite right-translation-invariant measure on `G`, then
`skewProduct T φ` sends `μ.prod ν` to `μ'.prod ν`. -/
theorem MeasurePreserving.skewProduct_prod {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [Add G] [MeasurableAdd₂ G] {μ : Measure X} {μ' : Measure Y}
    {ν : Measure G} [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    {T : X → Y} (hT : MeasurePreserving T μ μ') {φ : X → G} (hφ : Measurable φ) :
    MeasurePreserving (skewProduct T φ) (μ.prod ν) (μ'.prod ν) :=
  hT.skew_product (g := fun x y ↦ y + φ x)
    (measurable_snd.add (hφ.comp measurable_fst))
    (Eventually.of_forall fun x ↦ map_add_right_eq_self ν (φ x))

/-- Specialization of `MeasurePreserving.skewProduct_prod` to an additive Haar measure `ν` on a
second-countable locally compact abelian topological group `G`. -/
theorem MeasurePreserving.skewProduct_prod_addHaar {X Y G : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    {μ : Measure X} {μ' : Measure Y} {ν : Measure G} [SFinite μ] [ν.IsAddHaarMeasure]
    {T : X → Y} (hT : MeasurePreserving T μ μ') {φ : X → G} (hφ : Measurable φ) :
    MeasurePreserving (skewProduct T φ) (μ.prod ν) (μ'.prod ν) :=
  hT.skewProduct_prod hφ

/-- Specialization of `MeasurePreserving.skewProduct_prod` to real-valued cocycles and Lebesgue
measure `volume` on `ℝ`. -/
theorem MeasurePreserving.skewProduct_prod_volume {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {μ' : Measure Y} [SFinite μ]
    {T : X → Y} (hT : MeasurePreserving T μ μ') {φ : X → ℝ} (hφ : Measurable φ) :
    MeasurePreserving (skewProduct T φ) (μ.prod volume) (μ'.prod volume) :=
  hT.skewProduct_prod hφ

/-- Specialization of `MeasurePreserving.skewProduct_prod` to integer-valued cocycles and
counting measure `Measure.count` on `ℤ`. -/
theorem MeasurePreserving.skewProduct_prod_count {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {μ' : Measure Y} [SFinite μ]
    {T : X → Y} (hT : MeasurePreserving T μ μ') {φ : X → ℤ} (hφ : Measurable φ) :
    MeasurePreserving (skewProduct T φ) (μ.prod Measure.count) (μ'.prod Measure.count) :=
  hT.skewProduct_prod hφ

/-- A measure-preserving measurable automorphism `e : X ≃ᵐ X` induces a measure-preserving
measurable equivalence `skewProductMeasurableEquiv e hφ` on `(X × G, μ.prod ν)` whenever `ν` is
`s`-finite and right-translation invariant. -/
theorem MeasurePreserving.skewProductMeasurableEquiv_prod {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure X} {ν : Measure G} [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) {φ : X → G} (hφ : Measurable φ) :
    MeasurePreserving (skewProductMeasurableEquiv e hφ) (μ.prod ν) (μ.prod ν) :=
  he.skewProduct_prod hφ

/-- The inverse of `skewProductMeasurableEquiv e hφ` preserves `μ.prod ν`. -/
theorem MeasurePreserving.skewProductMeasurableEquiv_symm_prod {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure X} {ν : Measure G} [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) {φ : X → G} (hφ : Measurable φ) :
    MeasurePreserving (skewProductMeasurableEquiv e hφ).symm (μ.prod ν) (μ.prod ν) :=
  (he.skewProductMeasurableEquiv_prod hφ).symm _

end SkewProductMeasure

/-! ### 3. Recurrence, Conservativity, and the Atkinson–Schmidt Theorem -/

section SkewProductRecurrence

/-- A real-valued cocycle `φ : X → ℝ` over `(X, μ, T)` defines a *recurrent skew product* if for
every measurable set `A ⊆ X` with `0 < μ A` and every `ε > 0`, there exist `n ≥ 1` and `x ∈ A`
such that `T^[n] x ∈ A` and `|birkhoffSum T φ n x| < ε`. -/
def IsRecurrentSkewProduct {X : Type*} [MeasurableSpace X] (T : X → X) (φ : X → ℝ)
    (μ : Measure X := by volume_tac) : Prop :=
  ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ A, T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε

/-- Definitional unfolding of `MeasureTheory.IsRecurrentSkewProduct`. -/
lemma isRecurrentSkewProduct_def {X : Type*} [MeasurableSpace X] (T : X → X) (φ : X → ℝ)
    (μ : Measure X) :
    IsRecurrentSkewProduct T φ μ =
      (∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ A, T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε) := rfl

/-- Logical characterization of `MeasureTheory.IsRecurrentSkewProduct`. -/
@[simp, grind =]
lemma isRecurrentSkewProduct_iff {X : Type*} [MeasurableSpace X] {T : X → X} {φ : X → ℝ}
    {μ : Measure X} :
    IsRecurrentSkewProduct T φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ A, T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε := Iff.rfl

/-- Geometric formulation of `IsRecurrentSkewProduct`: for every measurable `A` with `0 < μ A`
and `ε > 0`, some positive iterate `(skewProduct T φ)^[n]` (`n ≥ 1`) sends `A ×ˢ {0}` to intersect
`A ×ˢ Ioo (-ε) ε`. -/
theorem isRecurrentSkewProduct_iff_nonempty_image_inter {X : Type*} [MeasurableSpace X]
    {T : X → X} {φ : X → ℝ} {μ : Measure X} :
    IsRecurrentSkewProduct T φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧
          (((skewProduct T φ)^[n] '' (A ×ˢ ({0} : Set ℝ))) ∩ (A ×ˢ Ioo (-ε) ε)).Nonempty := by
  refine forall₅_congr fun A _ _ ε _ ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hxA, hTnA, hlt⟩
    exact ⟨(T^[n] x, birkhoffSum T φ n x), ⟨(x, 0), ⟨hxA, rfl⟩, by simp⟩, hTnA, abs_lt.mp hlt⟩
  · rintro ⟨_, ⟨⟨x, r⟩, ⟨hxA, hr0⟩, rfl⟩, hTnA, hlt⟩
    rw [mem_singleton_iff] at hr0
    subst hr0
    simp only [skewProduct_iterate, zero_add] at hTnA hlt
    exact ⟨x, hxA, hTnA, abs_lt.mpr hlt⟩

/-- For an invertible base map `e : Equiv.Perm X`, one-sided positive-time skew-product
recurrence (`1 ≤ n : ℕ`) is equivalent to two-sided nonzero-time skew-product recurrence
(`n : ℤ`, `n ≠ 0`). -/
theorem isRecurrentSkewProduct_iff_exists_zpow_ne_zero {X : Type*} [MeasurableSpace X]
    {e : Equiv.Perm X} {φ : X → ℝ} {μ : Measure X} :
    IsRecurrentSkewProduct e φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℤ, n ≠ 0 ∧
          ((((skewProductEquiv e φ) ^ n) '' (A ×ˢ ({0} : Set ℝ))) ∩
            (A ×ˢ Ioo (-ε) ε)).Nonempty := by
  rw [isRecurrentSkewProduct_iff_nonempty_image_inter]
  refine forall₅_congr fun A _ _ ε _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn1, p, ⟨q, hq, hqp⟩, hp⟩
    refine ⟨(n : ℤ), Int.natCast_ne_zero.mpr (by omega), p, ⟨q, hq, ?_⟩, hp⟩
    simpa only [zpow_natCast, Equiv.Perm.coe_pow, skewProductEquiv_def] using hqp
  · rintro ⟨z, hz0, _, ⟨⟨x, r⟩, ⟨hxA, hr0⟩, rfl⟩, hzx, hzI⟩
    rw [mem_singleton_iff] at hr0
    subst hr0
    rw [skewProductEquiv_zpow_apply, zero_add] at hzx hzI
    dsimp only at hzx hzI
    rcases z with n | n
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Int.ofNat_ne_zero.mp hz0)
      exact ⟨n, hn1, (e^[n] x, birkhoffSum e φ n x), ⟨(x, 0), ⟨hxA, rfl⟩, by simp⟩,
        by simpa only [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using hzx, hzI⟩
    · rw [Int.negSucc_eq, ← Nat.cast_succ, birkhoffSumInt_neg_natCast] at hzI
      let y : X := (e ^ (-((n + 1 : ℕ) : ℤ))) x
      have hyA : y ∈ A := by simpa only [Int.negSucc_eq, ← Nat.cast_succ] using hzx
      have heny : e^[n + 1] y = x := by
        change (e ^ (n + 1)) ((e ^ (-((n + 1 : ℕ) : ℤ))) x) = x
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
          Equiv.Perm.one_apply]
      refine ⟨n + 1, Nat.succ_pos n, (x, birkhoffSum e φ (n + 1) y),
        ⟨(y, 0), ⟨hyA, rfl⟩, by simp [heny]⟩, hxA, ?_⟩
      dsimp only [y]
      rw [Nat.succ_eq_add_one] at hzI
      rw [mem_Ioo] at hzI ⊢
      exact ⟨by linarith, by linarith⟩

/-- Almost-everywhere equal cocycles over a quasi-measure-preserving base map have equivalent
skew-product recurrence. -/
theorem isRecurrentSkewProduct_congr_ae {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) {φ ψ : X → ℝ} (hφψ : φ =ᵐ[μ] ψ) :
    IsRecurrentSkewProduct T φ μ ↔ IsRecurrentSkewProduct T ψ μ := by
  suffices h : ∀ f g : X → ℝ, f =ᵐ[μ] g → IsRecurrentSkewProduct T f μ →
      IsRecurrentSkewProduct T g μ from
    ⟨h φ ψ hφψ, h ψ φ hφψ.symm⟩
  intro f g hfg hrec A hAm hμA ε hε
  have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffSum T f n x = birkhoffSum T g n x :=
    ae_all_iff.mpr fun n ↦ hT.birkhoffSum_ae_eq_of_ae_eq hfg n
  let N : Set X := {x : X | ¬ ∀ n : ℕ, birkhoffSum T f n x = birkhoffSum T g n x}
  let M : Set X := (toMeasurable μ N)ᶜ
  have hM_null : μ Mᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hae
  have hAM_pos : 0 < μ (A ∩ M) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hμA.ne' ?_
    refine measure_mono_null (fun x hxA ↦ ?_) (measure_union_null h0 hM_null)
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨hxA, hxM⟩
    · exact Or.inr hxM
  obtain ⟨n, hn1, x, ⟨hxA, hxM⟩, hTn, hlt⟩ :=
    hrec (A ∩ M) (hAm.inter (measurableSet_toMeasurable μ N).compl) hAM_pos ε hε
  have hxeq : ∀ k : ℕ, birkhoffSum T f k x = birkhoffSum T g k x := by
    by_contra hne
    exact hxM (subset_toMeasurable μ N hne)
  exact ⟨n, hn1, x, hxA, hTn.1, hxeq n ▸ hlt⟩

/-- For any topological additive group `G` carrying an `s`-finite measure `ν` positive on open sets,
conservativity of `skewProduct T φ` on `μ.prod ν` implies recurrence into every neighborhood of
`0`. -/
theorem Conservative.exists_mem_iterate_birkhoffSum_mem_nhds {X G : Type*} [MeasurableSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure X} {ν : Measure G} [SFinite ν] [ν.IsOpenPosMeasure]
    {T : X → X} {φ : X → G} (hC : Conservative (skewProduct T φ) (μ.prod ν))
    {A : Set X} (hAm : MeasurableSet A) (hμA : 0 < μ A) {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ A, T^[n] x ∈ A ∧ birkhoffSum T φ n x ∈ U := by
  have hpre_nhds : (fun p : G × G ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) :=
    continuous_sub.continuousAt.preimage_mem_nhds (by simpa only [sub_zero] using hU)
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre_nhds
  obtain ⟨W, hW_nhds, hWW⟩ := hpre_nhds
  obtain ⟨V, hVW, hVo, h0V⟩ := mem_nhds_iff.mp hW_nhds
  have hprod_ne : (μ.prod ν) (A ×ˢ V) ≠ 0 := by
    rw [Measure.prod_prod]
    exact (ENNReal.mul_pos hμA.ne' (hVo.measure_pos ν ⟨0, h0V⟩).ne').ne'
  obtain ⟨⟨x, g⟩, ⟨hxA, hgV⟩, n, hn0, htn⟩ :=
    hC.exists_mem_iterate_mem' (hAm.prod hVo.measurableSet) hprod_ne
  rw [skewProduct_iterate] at htn
  refine ⟨n, Nat.one_le_iff_ne_zero.mpr hn0, x, hxA, htn.1, ?_⟩
  have hmem : (g + birkhoffSum T φ n x, g) ∈ W ×ˢ W := ⟨hVW htn.2, hVW hgV⟩
  simpa only [mem_preimage, add_sub_cancel_left] using hWW hmem

/-- Conservativity of `skewProduct T φ` with respect to `μ.prod volume` implies
`IsRecurrentSkewProduct T φ μ`. -/
theorem Conservative.isRecurrentSkewProduct {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} {φ : X → ℝ} (hC : Conservative (skewProduct T φ) (μ.prod volume)) :
    IsRecurrentSkewProduct T φ μ := by
  intro A hAm hμA ε hε
  obtain ⟨n, hn1, x, hxA, hTnA, hmem⟩ :=
    hC.exists_mem_iterate_birkhoffSum_mem_nhds hAm hμA (Metric.ball_mem_nhds 0 hε)
  exact ⟨n, hn1, x, hxA, hTnA, by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hmem⟩

private lemma exists_rat_interval_slice_dense {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set (X × ℝ)} (hDm : MeasurableSet D) (hD_pos : 0 < (μ.prod volume) D) :
    ∃ (q : ℚ) (m : ℕ), 0 < μ {x : X | ENNReal.ofReal ((3 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) <
      volume ((Prod.mk x ⁻¹' D) ∩ Ioo ((q : ℝ) - 1 / ((m : ℝ) + 1))
        ((q : ℝ) + 1 / ((m : ℝ) + 1)))} := by
  let S : X → Set ℝ := fun x ↦ Prod.mk x ⁻¹' D
  have hS_meas (x : X) : MeasurableSet (S x) := measurable_prodMk_left hDm
  have hpos_slice : 0 < μ {x : X | 0 < volume (S x)} := by
    rw [Measure.prod_apply hDm] at hD_pos
    by_contra hnot
    have h0 : μ {x : X | 0 < volume (S x)} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hae0 : ∀ᵐ x ∂μ, volume (S x) = 0 := by
      rw [ae_iff]
      simpa only [mem_ofPred_eq, pos_iff_ne_zero] using h0
    rw [lintegral_congr_ae hae0, lintegral_zero] at hD_pos
    exact lt_irrefl 0 hD_pos
  let A (q : ℚ) (m : ℕ) : Set X :=
    {x : X | ENNReal.ofReal ((3 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) <
      volume (S x ∩ Ioo ((q : ℝ) - 1 / ((m : ℝ) + 1)) ((q : ℝ) + 1 / ((m : ℝ) + 1)))}
  have hsub : {x : X | 0 < volume (S x)} ⊆ ⋃ p : ℚ × ℕ, A p.1 p.2 := by
    intro x hx
    have hx_ne : volume.restrict (S x) ≠ 0 := fun h0 ↦ hx.ne' <| by
      simpa only [Measure.restrict_apply (hS_meas x), inter_self, FunLike.coe_zero,
        Pi.zero_apply] using congrArg (fun ν : Measure ℝ ↦ ν (S x)) h0
    have hne_ae : (ae (volume.restrict (S x))).NeBot := ae_neBot.mpr hx_ne
    have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) (S x) 0
    obtain ⟨r, hr⟩ := (hdens.and (ae_restrict_mem (hS_meas x))).exists
    have htend : Tendsto (fun ρ : ℝ ↦
        volume (S x ∩ Metric.closedBall r ρ) / volume (Metric.closedBall r ρ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      hr.1 (fun _ : ℝ ↦ r) id tendsto_id
        (Eventually.of_forall fun _ ↦ Metric.mem_closedBall_self (by simp))
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (7 / 8) <
        volume (S x ∩ Metric.closedBall r ρ) / volume (Metric.closedBall r ρ) :=
      htend.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr (by norm_num)))
    obtain ⟨ε, hε, hε_mem⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hratio := hε_mem (⟨by positivity, by linarith⟩ : 2 * δ ∈ Ioc 0 ε)
    have hball_vol : volume (Metric.closedBall r (2 * δ)) = ENNReal.ofReal (4 * δ) := by
      rw [Real.volume_closedBall]; congr 1; ring
    have hmul_gt : ENNReal.ofReal (7 / 8) * ENNReal.ofReal (4 * δ) <
        volume (S x ∩ Metric.closedBall r (2 * δ)) := by
      rw [← hball_vol]
      exact (ENNReal.lt_div_iff_mul_lt
        (Or.inl (by rw [hball_vol]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
        (Or.inl (by rw [hball_vol]; exact ENNReal.ofReal_ne_top))).mp hratio
    have hdiff_lt : volume (Metric.closedBall r (2 * δ) \ S x) < ENNReal.ofReal (δ / 2) := by
      have hpart : volume (S x ∩ Metric.closedBall r (2 * δ)) +
          volume (Metric.closedBall r (2 * δ) \ S x) = ENNReal.ofReal (4 * δ) := by
        rw [inter_comm, ← hball_vol]
        exact measure_inter_add_sdiff (Metric.closedBall r (2 * δ)) (hS_meas x)
      have h78 : ENNReal.ofReal (7 / 8) * ENNReal.ofReal (4 * δ) =
          ENNReal.ofReal ((7 / 2 : ℝ) * δ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      have h12_eq : ENNReal.ofReal ((7 / 2 : ℝ) * δ) + ENNReal.ofReal (δ / 2) =
          ENNReal.ofReal (4 * δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      by_contra hge
      have hsum := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top
        (lt_of_eq_of_lt h78.symm hmul_gt) (not_lt.mp hge)
      rw [hpart, h12_eq] at hsum
      exact lt_irrefl _ hsum
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - δ < r + δ by linarith)
    have hIoo_sub : Ioo ((q : ℝ) - δ) ((q : ℝ) + δ) ⊆ Metric.closedBall r (2 * δ) := by
      intro y hy
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      rw [mem_Ioo] at hy
      constructor <;> linarith
    have hIoo_cov : volume (Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)) ≤
        volume (S x ∩ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)) +
          volume (Metric.closedBall r (2 * δ) \ S x) := by
      have hsub1 : Ioo ((q : ℝ) - δ) ((q : ℝ) + δ) ⊆
          (S x ∩ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)) ∪ (Metric.closedBall r (2 * δ) \ S x) :=
        fun y hy ↦ by
          by_cases hyS : y ∈ S x
          · exact Or.inl ⟨hyS, hy⟩
          · exact Or.inr ⟨hIoo_sub hy, hyS⟩
      exact (measure_mono hsub1).trans (measure_union_le _ _)
    have hIoo_vol : volume (Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)) = ENNReal.ofReal (2 * δ) := by
      rw [Real.volume_Ioo]; congr 1; ring
    refine mem_iUnion.mpr ⟨(q, m), ?_⟩
    change ENNReal.ofReal ((3 / 2 : ℝ) * δ) < volume (S x ∩ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ))
    by_contra hle
    have heq : ENNReal.ofReal ((3 / 2 : ℝ) * δ) + ENNReal.ofReal (δ / 2) =
        ENNReal.ofReal (2 * δ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hsum_lt := lt_of_le_of_lt (add_le_add (not_lt.mp hle) le_rfl)
      (heq ▸ ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hdiff_lt)
    exact (hIoo_vol ▸ hIoo_cov).not_gt hsum_lt
  by_contra hall
  push Not at hall
  exact hpos_slice.ne'
    (measure_mono_null hsub (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hall p.1 p.2)))

private lemma interval_overlap_of_shift {S₁ S₂ : Set ℝ}
    (hS₂ : MeasurableSet S₂) {q δ s : ℝ} (hδ : 0 < δ) (hs : |s| < δ / 2)
    (h1 : ENNReal.ofReal ((3 / 2 : ℝ) * δ) < volume (S₁ ∩ Ioo (q - δ) (q + δ)))
    (h2 : ENNReal.ofReal ((3 / 2 : ℝ) * δ) < volume (S₂ ∩ Ioo (q - δ) (q + δ))) :
    ∃ r ∈ S₁, r + s ∈ S₂ := by
  let I : Set ℝ := Ioo (q - δ) (q + δ)
  let U₁ : Set ℝ := S₁ ∩ I
  let U₂ : Set ℝ := ((· + s) ⁻¹' (S₂ ∩ I)) ∩ I
  have hU₂m : MeasurableSet U₂ :=
    ((measurable_add_const s) (hS₂.inter measurableSet_Ioo)).inter measurableSet_Ioo
  have hpre_vol : volume ((· + s) ⁻¹' (S₂ ∩ I)) = volume (S₂ ∩ I) :=
    measure_preimage_add_right volume s (S₂ ∩ I)
  let B : Set ℝ := Icc (q - δ - |s|) (q - δ) ∪ Icc (q + δ) (q + δ + |s|)
  have hB_sub : (· + s) ⁻¹' (S₂ ∩ I) ⊆ U₂ ∪ B := by
    intro r hr
    by_cases hrI : r ∈ I
    · exact Or.inl ⟨hr, hrI⟩
    · refine Or.inr ?_
      have hrs : r + s ∈ I := hr.2
      rw [mem_Ioo] at hrs
      obtain ⟨habs1, habs2⟩ := abs_le.mp (le_rfl : |s| ≤ |s|)
      have hbounds : q - δ - |s| ≤ r ∧ r ≤ q + δ + |s| := ⟨by linarith, by linarith⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hrI
      rcases hrI with hr_le | hr_ge
      · exact Or.inl ⟨hbounds.1, hr_le⟩
      · exact Or.inr ⟨hr_ge, hbounds.2⟩
  have hB_le : volume B ≤ ENNReal.ofReal (2 * |s|) := by
    calc volume B
        ≤ volume (Icc (q - δ - |s|) (q - δ)) + volume (Icc (q + δ) (q + δ + |s|)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal |s| + ENNReal.ofReal |s| := by
          rw [Real.volume_Icc, Real.volume_Icc]; congr 2 <;> ring
      _ = ENNReal.ofReal (2 * |s|) := by
          rw [← ENNReal.ofReal_add (abs_nonneg s) (abs_nonneg s)]; congr 1; ring
  have hU₂_gt : ENNReal.ofReal ((1 / 2 : ℝ) * δ) < volume U₂ := by
    by_contra hle
    have hlt_s : ENNReal.ofReal ((1 / 2 : ℝ) * δ) + ENNReal.ofReal (2 * |s|) <
        ENNReal.ofReal ((3 / 2 : ℝ) * δ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    have htot : volume ((· + s) ⁻¹' (S₂ ∩ I)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * δ) + ENNReal.ofReal (2 * |s|) :=
      (measure_mono hB_sub).trans ((measure_union_le _ _).trans (add_le_add (not_lt.mp hle) hB_le))
    exact (hpre_vol ▸ h2).not_ge (htot.trans hlt_s.le)
  have hI_vol : volume I = ENNReal.ofReal (2 * δ) := by rw [Real.volume_Ioo]; congr 1; ring
  have hnonempty : (U₁ ∩ U₂).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint U₁ U₂ :=
      Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hempty)
    have hunion_le : volume U₁ + volume U₂ ≤ volume I := by
      rw [← measure_union hdisj hU₂m]
      exact measure_mono (union_subset inter_subset_right inter_subset_right)
    have heq : ENNReal.ofReal ((3 / 2 : ℝ) * δ) + ENNReal.ofReal ((1 / 2 : ℝ) * δ) =
        ENNReal.ofReal (2 * δ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact (heq ▸ ENNReal.add_lt_add h1 hU₂_gt).not_ge (hI_vol ▸ hunion_le)
  obtain ⟨r, hr₁, hr₂⟩ := hnonempty
  exact ⟨r, hr₁.1, hr₂.1.1⟩

/-- If `T` preserves an `s`-finite measure `μ`, `φ : X → ℝ` is measurable, and
`skewProduct T φ` is recurrent, then `skewProduct T φ` is conservative with respect to
`μ.prod volume`. -/
theorem MeasurePreserving.conservative_skewProduct_of_isRecurrentSkewProduct {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [SFinite μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {φ : X → ℝ} (hφ : Measurable φ) (hrec : IsRecurrentSkewProduct T φ μ) :
    Conservative (skewProduct T φ) (μ.prod volume) := by
  refine ⟨(hT.skewProduct_prod_volume hφ).quasiMeasurePreserving, fun D hDm hD0 ↦ ?_⟩
  obtain ⟨q, m, hAm_pos⟩ := exists_rat_interval_slice_dense hDm (pos_iff_ne_zero.mpr hD0)
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let A : Set X :=
    {x : X | ENNReal.ofReal ((3 / 2 : ℝ) * δ) <
      volume ((Prod.mk x ⁻¹' D) ∩ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ))}
  have hAm : MeasurableSet A := by
    have hmeas : Measurable fun x : X ↦
        volume ((Prod.mk x ⁻¹' D) ∩ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)) := by
      have heq : (fun x : X ↦ volume ((Prod.mk x ⁻¹' D) ∩ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ))) =
          fun x : X ↦ volume (Prod.mk x ⁻¹' (D ∩ (univ ×ˢ Ioo ((q : ℝ) - δ) ((q : ℝ) + δ)))) := by
        ext x; congr 1; ext y; simp
      rw [heq]
      exact measurable_measure_prodMk_left (hDm.inter (MeasurableSet.univ.prod measurableSet_Ioo))
    exact measurableSet_lt measurable_const hmeas
  obtain ⟨n, hn1, x, hxA, hTnA, hlt⟩ := hrec A hAm hAm_pos (δ / 2) (half_pos hδ_pos)
  obtain ⟨r, hrD, hrsD⟩ := interval_overlap_of_shift
    (measurable_prodMk_left hDm) hδ_pos hlt hxA hTnA
  refine ⟨(x, r), hrD, n, Nat.one_le_iff_ne_zero.mp hn1, ?_⟩
  simpa only [skewProduct_iterate, mem_preimage] using hrsD

/-- For a measure-preserving map `T` on an `s`-finite measure space `(X, μ)` and a measurable
cocycle `φ : X → ℝ`, `skewProduct T φ` is conservative for `μ.prod volume` if and only if
`IsRecurrentSkewProduct T φ μ`. -/
theorem MeasurePreserving.conservative_skewProduct_iff_isRecurrentSkewProduct {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [SFinite μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {φ : X → ℝ} (hφ : Measurable φ) :
    Conservative (skewProduct T φ) (μ.prod volume) ↔ IsRecurrentSkewProduct T φ μ :=
  ⟨Conservative.isRecurrentSkewProduct, hT.conservative_skewProduct_of_isRecurrentSkewProduct hφ⟩

private lemma separated_card_bound {K : ℕ} {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (y : Fin K → ℝ) (hsep : ∀ a b : Fin K, a ≠ b → ε ≤ |y b - y a|)
    (hbdd : ∀ a : Fin K, |y a| ≤ R) :
    ((K : ℝ) - 1) * ε ≤ 2 * R := by
  by_cases hK : K = 0
  · subst hK; simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul]; linarith
  · have hy_inj : Injective y := fun a b hab ↦ by
      by_contra hne
      have h := hsep a b hne
      rw [hab, sub_self, abs_zero] at h; linarith
    let S : Finset ℝ := Finset.univ.image y
    have hS_card : S.card = K := by rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
    let s : Fin K ↪o ℝ := S.orderEmbOfFin hS_card
    have hs_mem (i : Fin K) : s i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
    have hs_bdd (i : Fin K) : |s i| ≤ R := by
      rcases Finset.mem_image.mp (hs_mem i) with ⟨a, _, ha⟩; exact ha ▸ hbdd a
    have hs_step : ∀ i : ℕ, (hi : i < K) →
        s ⟨0, Nat.pos_of_ne_zero hK⟩ + (i : ℝ) * ε ≤ s ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hi0 : i < K := Nat.lt_of_succ_lt hi
        have hlt_val : s ⟨i, hi0⟩ < s ⟨i + 1, hi⟩ :=
          s.strictMono (Nat.lt_succ_self i : (⟨i, hi0⟩ : Fin K) < ⟨i + 1, hi⟩)
        rcases Finset.mem_image.mp (hs_mem ⟨i, hi0⟩) with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp (hs_mem ⟨i + 1, hi⟩) with ⟨b, _, hb⟩
        have hab : a ≠ b := fun heq ↦ hlt_val.ne (by rw [heq, hb] at ha; exact ha.symm)
        have hgap : ε ≤ s ⟨i + 1, hi⟩ - s ⟨i, hi0⟩ := by
          have hsep_ab := hsep a b hab
          rwa [ha, hb, abs_of_pos (sub_pos.mpr hlt_val)] at hsep_ab
        have ih_step := ih hi0
        push_cast; linarith
    have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have hlast := hs_step (K - 1) (Nat.sub_lt hK_pos zero_lt_one)
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK_pos, Nat.cast_one]
    rw [hcast] at hlast
    have h0 := abs_le.mp (hs_bdd ⟨0, hK_pos⟩)
    have h1 := abs_le.mp (hs_bdd ⟨K - 1, Nat.sub_lt hK_pos zero_lt_one⟩)
    linarith

private lemma strictMono_orderEmb_sub {m : ℕ} (j : Fin m ↪o ℕ) {u v : ℕ}
    (hu : u ≤ v) (hv : v < m) :
    v - u ≤ j ⟨v, hv⟩ - j ⟨u, lt_of_le_of_lt hu hv⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_sub_cancel_left]
  suffices h : ∀ k : ℕ, (hk : u + k < m) → j ⟨u, lt_of_le_of_lt (Nat.le_add_right u k) hk⟩ + k ≤
      j ⟨u + k, hk⟩ by
    have := h d hv; omega
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk0 : u + k < m := Nat.lt_of_succ_lt hk
    have hstep : j ⟨u + k, hk0⟩ < j ⟨u + (k + 1), hk⟩ :=
      j.strictMono (show (⟨u + k, hk0⟩ : Fin m) < ⟨u + (k + 1), hk⟩ by simp [Fin.lt_def])
    have ih' := ih hk0; omega

private lemma ae_mem_imp_infinite_birkhoffSum_abs_lt_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g μ)
    (hg_mean : ∫ x, g x ∂μ = 0) {A : Set X} (hAm : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ A → {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ |birkhoffSum T g n x| < ε}.Infinite := by
  let E : ℕ → Set X := fun M ↦
    {x : X | x ∈ A ∧ ∀ n : ℕ, M ≤ n → T^[n] x ∈ A → ε ≤ |birkhoffSum T g n x|}
  have hE_meas (M : ℕ) : MeasurableSet (E M) := by
    have hsum_meas (n : ℕ) : Measurable (fun x ↦ birkhoffSum T g n x) := by
      simp only [birkhoffSum]
      exact Finset.measurable_sum _ fun k _ ↦ hg_meas.comp (hT.measurable.iterate k)
    have hE_eq : E M = A ∩ ⋂ n : ℕ, (T^[M + n] ⁻¹' A)ᶜ ∪
        {x : X | ε ≤ |birkhoffSum T g (M + n) x|} := by
      ext x
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        mem_preimage]
      refine ⟨fun ⟨hxA, h⟩ ↦ ⟨hxA, fun n ↦ ?_⟩, fun ⟨hxA, h⟩ ↦ ⟨hxA, fun n hn hTnA ↦ ?_⟩⟩
      · by_cases hmem : T^[M + n] x ∈ A
        · exact Or.inr (h (M + n) (Nat.le_add_right M n) hmem)
        · exact Or.inl hmem
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact (h k).elim (fun hnot ↦ absurd hTnA hnot) id
    rw [hE_eq]
    exact hAm.inter (MeasurableSet.iInter fun n ↦ (hT.measurable.iterate (M + n) hAm).compl.union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (hsum_meas (M + n)))))
  by_contra hnot
  have hsub_union :
      {x : X | ¬ (x ∈ A → {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ |birkhoffSum T g n x| < ε}.Infinite)} ⊆
        ⋃ M : ℕ, E (M + 1) := by
    intro x hx
    simp only [mem_ofPred_eq, not_imp, Set.not_infinite] at hx
    obtain ⟨B, hB⟩ := hx.2.bddAbove
    refine mem_iUnion.mpr ⟨B, hx.1, fun n hn hTnA ↦ ?_⟩
    by_contra hlt
    have hle := hB ⟨by omega, hTnA, not_le.mp hlt⟩
    omega
  have hex_M : ∃ M : ℕ, μ (E (M + 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot (ae_iff.mpr (measure_mono_null hsub_union (measure_iUnion_null hall)))
  obtain ⟨M₀, hM₀_ne⟩ := hex_M
  let M : ℕ := M₀ + 1
  have hM_pos : 1 ≤ M := Nat.succ_pos M₀
  let p : ℝ := μ.real (E M)
  have hp_pos : 0 < p := by
    rw [show p = μ.real (E M) from rfl, measureReal_def]
    exact ENNReal.toReal_pos hM₀_ne (measure_ne_top μ (E M))
  have h_ae_g : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 0) := by
    simpa only [hg_mean] using hT.ae_tendsto_birkhoffAverage_integral hg_int
  have h_ae_E : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T ((E M).indicator 1) n x)
      atTop (𝓝 p) :=
    hT.ae_tendsto_birkhoffAverage_indicator_prob (hE_meas M)
  obtain ⟨x, hx_g, hx_E⟩ := (h_ae_g.and h_ae_E).exists
  let η : ℝ := p * ε / (8 * (M : ℝ))
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx_g η (by positivity)
  let C : ℝ := ∑ n ∈ Finset.range N₀, |birkhoffSum T g n x|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_bdd : ∀ n : ℕ, |birkhoffSum T g n x| ≤ η * (n : ℝ) + C := fun n ↦ by
    by_cases hn0 : n = 0
    · subst hn0
      simpa only [birkhoffSum_zero_apply, abs_zero, Nat.cast_zero, mul_zero, zero_add] using
        hC_nonneg
    · by_cases hnN : n < N₀
      · have hleC : |birkhoffSum T g n x| ≤ C :=
          Finset.single_le_sum (f := fun k ↦ |birkhoffSum T g k x|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hnN)
        have hηn : 0 ≤ η * (n : ℝ) := by positivity
        linarith
      · have havg : |birkhoffAverage ℝ T g n x| < η := by
          simpa only [Real.dist_eq, sub_zero] using hN₀ n (not_lt.mp hnN)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hsum_eq : |birkhoffSum T g n x| = (n : ℝ) * |birkhoffAverage ℝ T g n x| := by
          rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos,
            ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        rw [hsum_eq]
        have hle := mul_le_mul_of_nonneg_left havg.le hn_pos.le
        linarith
  have h_ev_E : ∀ᶠ N in atTop, p / 2 < birkhoffAverage ℝ T ((E M).indicator 1) N x :=
    hx_E.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev_E
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * C + 2 * ε) / (p * ε / (4 * (M : ℝ))))
  let N : ℕ := max (max N₁ 1) N₂
  have hN_ge_one : 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge_one
  classical
  let H : Finset ℕ := (Finset.range N).filter (fun k ↦ T^[k] x ∈ E M)
  have hH_sum : birkhoffSum T ((E M).indicator 1) N x = (H.card : ℝ) := by
    rw [birkhoffSum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : T^[k] x ∈ E M <;> simp [hk]
  have hp_card : (p / 2) * (N : ℝ) ≤ (H.card : ℝ) := by
    have hlt := hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [birkhoffAverage, smul_eq_mul, hH_sum] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hN_pos
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
    linarith
  let K : ℕ := H.card / M
  let j : Fin H.card ↪o ℕ := H.orderEmbOfFin rfl
  have hj_mem (i : Fin H.card) : j i ∈ H := Finset.orderEmbOfFin_mem H rfl i
  have hj_lt_N (i : Fin H.card) : j i < N := Finset.mem_range.mp (Finset.mem_filter.mp (hj_mem i)).1
  have hj_in_E (i : Fin H.card) : T^[j i] x ∈ E M := (Finset.mem_filter.mp (hj_mem i)).2
  have ha_lt (a : Fin K) : a.val * M < H.card := by
    calc a.val * M < (a.val + 1) * M := by nlinarith [hM_pos]
      _ ≤ K * M := Nat.mul_le_mul_right M a.isLt
      _ ≤ H.card := Nat.div_mul_le_self H.card M
  let y : Fin K → ℝ := fun a ↦ birkhoffSum T g (j ⟨a.val * M, ha_lt a⟩) x
  have hy_sep : ∀ a b : Fin K, a ≠ b → ε ≤ |y b - y a| := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · rw [abs_sub_comm]
      exact this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have hu : a.val * M ≤ b.val * M := Nat.mul_le_mul_right M hlt.le
    have hsub_idx : M ≤ b.val * M - a.val * M := by
      have h1 : 1 ≤ b.val - a.val := Nat.sub_pos_of_lt hlt
      calc M = 1 * M := (one_mul M).symm
        _ ≤ (b.val - a.val) * M := Nat.mul_le_mul_right M h1
        _ = b.val * M - a.val * M := Nat.sub_mul b.val a.val M
    have hsub_j : M ≤ j ⟨b.val * M, ha_lt b⟩ - j ⟨a.val * M, ha_lt a⟩ :=
      hsub_idx.trans (strictMono_orderEmb_sub j hu (ha_lt b))
    have hle_j : j ⟨a.val * M, ha_lt a⟩ ≤ j ⟨b.val * M, ha_lt b⟩ :=
      j.monotone (Fin.mk_le_mk.mpr hu : (⟨a.val * M, ha_lt a⟩ : Fin H.card) ≤ ⟨b.val * M, ha_lt b⟩)
    have hcocycle : y b - y a =
        birkhoffSum T g (j ⟨b.val * M, ha_lt b⟩ - j ⟨a.val * M, ha_lt a⟩)
          (T^[j ⟨a.val * M, ha_lt a⟩] x) := by
      have hadd := birkhoffSum_add_right_apply T g (j ⟨a.val * M, ha_lt a⟩)
        (j ⟨b.val * M, ha_lt b⟩ - j ⟨a.val * M, ha_lt a⟩) x
      rw [Nat.add_sub_cancel' hle_j] at hadd
      dsimp only [y]; linarith
    have hretA : T^[j ⟨b.val * M, ha_lt b⟩ -
        j ⟨a.val * M, ha_lt a⟩] (T^[j ⟨a.val * M, ha_lt a⟩] x) ∈
        A := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hle_j]
      exact (hj_in_E ⟨b.val * M, ha_lt b⟩).1
    rw [hcocycle]
    exact (hj_in_E ⟨a.val * M, ha_lt a⟩).2 _ hsub_j hretA
  let R : ℝ := η * (N : ℝ) + C
  have hy_bdd : ∀ a : Fin K, |y a| ≤ R := fun a ↦
    (hS_bdd _).trans (by
      dsimp only [R]
      have h2 : (j ⟨a.val * M, ha_lt a⟩ : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast (hj_lt_N ⟨a.val * M, ha_lt a⟩).le
      gcongr)
  have hcard_bdd : ((K : ℝ) - 1) * ε ≤ 2 * R :=
    separated_card_bound hε (by positivity) y hy_sep hy_bdd
  have hH_le_K1M_real : (H.card : ℝ) ≤ ((K : ℝ) + 1) * (M : ℝ) := by
    have hlt : H.card < (K + 1) * M := by
      have h := Nat.lt_div_mul_add hM_pos (a := H.card)
      change H.card < K * M + M at h; linarith
    exact_mod_cast hlt.le
  have hK_ge : (p / (2 * (M : ℝ))) * (N : ℝ) - 2 ≤ (K : ℝ) - 1 := by
    have h1 : (p / 2) * (N : ℝ) ≤ ((K : ℝ) + 1) * (M : ℝ) := hp_card.trans hH_le_K1M_real
    have h2 : (p / (2 * (M : ℝ))) * (N : ℝ) ≤ (K : ℝ) + 1 := by
      calc (p / (2 * (M : ℝ))) * (N : ℝ) = ((p / 2) * (N : ℝ)) / (M : ℝ) := by ring
        _ ≤ (((K : ℝ) + 1) * (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right h1 hM_real_pos.le
        _ = (K : ℝ) + 1 := mul_div_cancel_right₀ _ hM_real_pos.ne'
    linarith
  have hRHS_eq : 2 * R = (p * ε / (4 * (M : ℝ))) * (N : ℝ) + 2 * C := by
    dsimp only [R, η]; ring
  have h1 : ((p / (2 * (M : ℝ))) * (N : ℝ) - 2) * ε ≤
      (p * ε / (4 * (M : ℝ))) * (N : ℝ) + 2 * C :=
    (mul_le_mul_of_nonneg_right hK_ge hε.le).trans (hcard_bdd.trans_eq hRHS_eq)
  have hcoef_pos : 0 < p * ε / (4 * (M : ℝ)) :=
    div_pos (mul_pos hp_pos hε) (mul_pos (by norm_num) hM_real_pos)
  have hN_mul := (div_lt_iff₀' hcoef_pos).mp
    (hN₂.trans_le (Nat.cast_le.mpr (le_max_right _ _)) :
      (2 * C + 2 * ε) / (p * ε / (4 * (M : ℝ))) < (N : ℝ))
  have h2 : ((p / (2 * (M : ℝ))) * (N : ℝ) - 2) * ε =
      (p * ε / (2 * (M : ℝ))) * (N : ℝ) - 2 * ε := by ring
  have h3 : (p * ε / (2 * (M : ℝ))) * (N : ℝ) - (p * ε / (4 * (M : ℝ))) * (N : ℝ) =
      (p * ε / (4 * (M : ℝ))) * (N : ℝ) := by ring
  linarith

/-- **Simultaneous Atkinson Recurrence Theorem.** For an ergodic probability-preserving
transformation `T` on `(X, μ)`, an integrable cocycle `φ : X → ℝ` with zero mean
`∫ x, φ x ∂μ = 0`, any measurable set `A ⊆ X`, and any `ε > 0`, `μ`-almost every `x ∈ A` returns
to `A` infinitely often with `|birkhoffSum T φ n x| < ε`. -/
theorem _root_.Ergodic.ae_mem_imp_infinite_birkhoffSum_abs_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφ_int : Integrable φ μ) (hφ_mean : ∫ x, φ x ∂μ = 0)
    {A : Set X} (hAm : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ A → {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε}.Infinite := by
  let g : X → ℝ := hφ_int.aestronglyMeasurable.mk φ
  have hg_meas : Measurable g := hφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg_ae : φ =ᵐ[μ] g := hφ_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hφ_int.congr hfg_ae
  have hg_mean : ∫ x, g x ∂μ = 0 := (integral_congr_ae hfg_ae).symm.trans hφ_mean
  have hsum_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffSum T φ n x = birkhoffSum T g n x :=
    ae_all_iff.mpr fun n ↦
      hT.toMeasurePreserving.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hfg_ae n
  filter_upwards [ae_mem_imp_infinite_birkhoffSum_abs_lt_of_measurable hT hg_meas hg_int hg_mean
    hAm hε, hsum_ae] with x hx_inf hx_eq hxA
  simpa only [hx_eq] using hx_inf hxA

/-- Full-measure intersection form of simultaneous Atkinson recurrence: for an ergodic
probability-preserving map `T`, zero-mean integrable `φ : X → ℝ`, measurable `A`, and `ε > 0`,
`μ (A ∩ {x | {n ≥ 1 | T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε}.Infinite}) = μ A`. -/
theorem _root_.Ergodic.measure_inter_infinite_birkhoffSum_abs_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφ_int : Integrable φ μ) (hφ_mean : ∫ x, φ x ∂μ = 0)
    {A : Set X} (hAm : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    μ (A ∩ {x : X | {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε}.Infinite}) =
      μ A :=
  measure_congr (inter_eventuallyEqSet_left.mpr
    (hT.ae_mem_imp_infinite_birkhoffSum_abs_lt hφ_int hφ_mean hAm hε))

/-- Every integrable zero-mean cocycle `φ : X → ℝ` over an ergodic probability-preserving
transformation `T` yields a recurrent skew product. -/
theorem _root_.Ergodic.isRecurrentSkewProduct_of_integral_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφ_int : Integrable φ μ) (hφ_mean : ∫ x, φ x ∂μ = 0) :
    IsRecurrentSkewProduct T φ μ := by
  intro A hAm hμA ε hε
  have hinter : μ (A ∩ {x : X |
      {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ |birkhoffSum T φ n x| < ε}.Infinite}) ≠ 0 := by
    rw [hT.measure_inter_infinite_birkhoffSum_abs_lt hφ_int hφ_mean hAm hε]
    exact hμA.ne'
  obtain ⟨x, hxA, hx_inf⟩ := nonempty_of_measure_ne_zero hinter
  obtain ⟨n, hn1, hTn, hlt⟩ := hx_inf.nonempty
  exact ⟨n, hn1, x, hxA, hTn, hlt⟩

private lemma birkhoffSum_mul_of_periodic {X : Type*} (T : X → X) (φ : X → ℝ) {k : ℕ}
    (x : X) (hper : ∀ j : ℕ, φ (T^[j + k] x) = φ (T^[j] x)) (m : ℕ) :
    birkhoffSum T φ (m * k) x = (m : ℝ) * birkhoffSum T φ k x := by
  have hshift : ∀ r j : ℕ, φ (T^[j + r * k] x) = φ (T^[j] x) := fun r ↦ by
    induction r with
    | zero => intro j; simp
    | succ r ih => intro j; rw [Nat.succ_mul, ← add_assoc, hper, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, birkhoffSum_add_right_apply, ih]
    have hsum : birkhoffSum T φ k (T^[m * k] x) = birkhoffSum T φ k x := by
      simp only [birkhoffSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← iterate_add_apply, hshift m j]
    rw [hsum]; push_cast; ring

private lemma shrink_subset_for_short_returns {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hTm : Measurable T) {φ : X → ℝ} (hφm : Measurable φ)
    {B : Set X} (hBm : MeasurableSet B) (hBpos : 0 < μ B) {N : ℕ} (hN1 : 1 ≤ N) {c : ℝ}
    (hB_ge : ∀ x ∈ B, ∀ n : ℕ, N ≤ n → (c / 2) * (n : ℝ) ≤ |birkhoffSum T φ n x|) :
    ∀ n : ℕ, ∃ A ⊆ B, MeasurableSet A ∧ 0 < μ A ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x ∈ A, T^[k] x ∈ A → c / 2 ≤ |birkhoffSum T φ k x| := by
  intro n
  induction n with
  | zero => exact ⟨B, Subset.rfl, hBm, hBpos, fun _ h1 h0 ↦ absurd (h1.trans h0) (by decide)⟩
  | succ n ih =>
    obtain ⟨A, hAB, hAm, hApos, hA_prop⟩ := ih
    let k : ℕ := n + 1
    let Agood : Set X := {x ∈ A | ∀ j : ℕ, φ (T^[j + k] x) = φ (T^[j] x)}
    have hAgood_m : MeasurableSet Agood := by
      have hEq : Agood = A ∩ ⋂ j : ℕ, {x : X | φ (T^[j + k] x) = φ (T^[j] x)} := by
        ext x; simp [Agood]
      rw [hEq]
      exact hAm.inter (MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (hφm.comp (hTm.iterate (j + k))) (hφm.comp (hTm.iterate j)))
    let Asep : Set X := A \ Agood
    have hAsep_m : MeasurableSet Asep := hAm.diff hAgood_m
    by_cases hgood : 0 < μ Agood
    · refine ⟨Agood, (fun _ hx ↦ hAB hx.1), hAgood_m, hgood, fun m hm1 hmle x hx hxret ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hmle with hlt | rfl
      · exact hA_prop m hm1 (Nat.lt_succ_iff.mp hlt) x hx.1 hxret.1
      · have hbig := hB_ge x (hAB hx.1) (N * k) (Nat.le_mul_of_pos_right N (Nat.succ_pos n))
        rw [birkhoffSum_mul_of_periodic T φ x hx.2 N, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg N)] at hbig
        have hcalc : (N : ℝ) * ((c / 2) * (k : ℝ)) ≤ (N : ℝ) * |birkhoffSum T φ k x| := by
          calc (N : ℝ) * ((c / 2) * (k : ℝ)) = (c / 2) * ((N * k : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (N : ℝ) * |birkhoffSum T φ k x| := hbig
        have hdiv := le_of_mul_le_mul_left hcalc (Nat.cast_pos.mpr hN1)
        rcases le_or_gt 0 c with hc0 | hc0
        · exact (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos n)).trans
            hdiv
        · exact (by linarith : c / 2 ≤ 0).trans (abs_nonneg _)
    · have hsep_pos : 0 < μ Asep := by
        refine pos_iff_ne_zero.mpr fun hsep0 ↦ hApos.ne' ?_
        exact measure_mono_null (fun x hx ↦ by
          by_cases h : x ∈ Agood
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩)
          (measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hgood)) hsep0)
      let U (j : ℕ) (q : ℚ) (m : ℕ) : Set X :=
        (φ ∘ T^[j]) ⁻¹' Ioo ((q : ℝ) - 1 / ((m : ℝ) + 1)) ((q : ℝ) + 1 / ((m : ℝ) + 1))
      have hU_m (j : ℕ) (q : ℚ) (m : ℕ) : MeasurableSet (U j q m) :=
        (hφm.comp (hTm.iterate j)) measurableSet_Ioo
      let V (p : ℕ × ℚ × ℕ) : Set X := Asep ∩ U p.1 p.2.1 p.2.2 ∩ (T^[k] ⁻¹' (U p.1 p.2.1 p.2.2)ᶜ)
      have hsub : Asep ⊆ ⋃ p : ℕ × ℚ × ℕ, V p := by
        intro x hxAsep
        have hxnot := hxAsep.2
        simp only [Agood, mem_ofPred_eq, not_and, not_forall] at hxnot
        obtain ⟨j, hj⟩ := hxnot hxAsep.1
        have hdiff_pos : 0 < |φ (T^[j] x) - φ (T^[j + k] x)| :=
          abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hj))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hdiff_pos)
        let r : ℝ := 1 / ((m : ℝ) + 1)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show φ (T^[j] x) - r < φ (T^[j] x) + r by
          have hr : 0 < r := by positivity
          linarith)
        refine mem_iUnion.mpr ⟨(j, q, m), ⟨hxAsep, ?_⟩, ?_⟩
        · change φ (T^[j] x) ∈ Ioo ((q : ℝ) - r) ((q : ℝ) + r)
          exact ⟨by linarith, by linarith⟩
        · change ¬ (φ (T^[j] (T^[k] x)) ∈ Ioo ((q : ℝ) - r) ((q : ℝ) + r))
          rw [← iterate_add_apply, mem_Ioo]
          rintro ⟨h1, h2⟩
          have htri := abs_sub_le (φ (T^[j] x)) (q : ℝ) (φ (T^[j + k] x))
          have hq_d1 : |φ (T^[j] x) - (q : ℝ)| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hq_d2 : |(q : ℝ) - φ (T^[j + k] x)| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
      have hex_p : ∃ p : ℕ × ℚ × ℕ, 0 < μ (V p) := by
        by_contra hall
        push Not at hall
        exact hsep_pos.ne' (measure_mono_null hsub
          (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hall p)))
      obtain ⟨⟨j, q, m⟩, hVpos⟩ := hex_p
      refine ⟨V (j, q, m), (fun _ hx ↦ hAB hx.1.1.1),
        (hAsep_m.inter (hU_m j q m)).inter (hTm.iterate k (hU_m j q m)).compl, hVpos,
        fun m' hm1 hmle x hx hxret ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hmle with hlt | rfl
      · exact hA_prop m' hm1 (Nat.lt_succ_iff.mp hlt) x hx.1.1.1 hxret.1.1.1
      · exact absurd hxret.1.2 hx.2

/-- If a real-valued integrable cocycle `φ` over an ergodic probability-preserving transformation
`T` yields a recurrent skew product, then `φ` has zero mean: `∫ x, φ x ∂μ = 0`. -/
theorem _root_.Ergodic.integral_eq_zero_of_isRecurrentSkewProduct {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφ_int : Integrable φ μ) (hrec : IsRecurrentSkewProduct T φ μ) :
    ∫ x, φ x ∂μ = 0 := by
  let g : X → ℝ := hφ_int.aestronglyMeasurable.mk φ
  have hg_meas : Measurable g := hφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg_ae : φ =ᵐ[μ] g := hφ_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hφ_int.congr hfg_ae
  have hg_rec : IsRecurrentSkewProduct T g μ :=
    (isRecurrentSkewProduct_congr_ae hT.toMeasurePreserving.quasiMeasurePreserving hfg_ae).mp hrec
  rw [integral_congr_ae hfg_ae]
  by_contra hne
  let c : ℝ := |∫ x, g x ∂μ|
  have hc_pos : 0 < c := abs_pos.mpr hne
  let B : ℕ → Set X := fun N ↦
    {x : X | ∀ n : ℕ, N ≤ n → |birkhoffAverage ℝ T g n x - ∫ y, g y ∂μ| ≤ c / 2}
  have hB_meas (N : ℕ) : MeasurableSet (B N) := by
    have havg_m (n : ℕ) : Measurable (fun x ↦ birkhoffAverage ℝ T g n x) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      exact measurable_const.mul
        (Finset.measurable_sum _ fun k _ ↦ hg_meas.comp (hT.measurable.iterate k))
    have hB_eq : B N = ⋂ n : ℕ, {x : X | |birkhoffAverage ℝ T g (N + n) x - ∫ y, g y ∂μ| ≤
        c / 2} := by
      ext x; simp only [B, mem_ofPred_eq, mem_iInter]
      refine ⟨fun h n ↦ h (N + n) (Nat.le_add_right N n), fun h n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact h k
    rw [hB_eq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_le (continuous_abs.measurable.comp ((havg_m (N + n)).sub measurable_const))
        measurable_const
  have h_ae : ∀ᵐ x ∂μ, x ∈ ⋃ N : ℕ, B (N + 1) := by
    filter_upwards [hT.ae_tendsto_birkhoffAverage_integral hg_int] with x hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (c / 2) (half_pos hc_pos)
    refine mem_iUnion.mpr ⟨N, fun n hn ↦ ?_⟩
    exact (hN n (by omega) : dist (birkhoffAverage ℝ T g n x) (∫ y, g y ∂μ) < c / 2).le
  have hex_N : ∃ N : ℕ, 0 < μ (B (N + 1)) := by
    by_contra hall
    push Not at hall
    have huniv : μ univ = 0 :=
      measure_mono_null (fun x _ ↦ by
        by_cases h : x ∈ ⋃ N : ℕ, B (N + 1)
        · exact Or.inl h
        · exact Or.inr h)
        (measure_union_null (measure_iUnion_null fun N ↦ nonpos_iff_eq_zero.mp (hall N))
          (ae_iff.mp h_ae))
    exact one_ne_zero (measure_univ (μ := μ) ▸ huniv)
  obtain ⟨N₀, hBpos⟩ := hex_N
  let N : ℕ := N₀ + 1
  have hN1 : 1 ≤ N := Nat.succ_pos N₀
  have hB_ge : ∀ x ∈ B N, ∀ n : ℕ, N ≤ n → (c / 2) * (n : ℝ) ≤ |birkhoffSum T g n x| := by
    intro x hxB n hn
    have havg := hxB n hn
    have htri := abs_sub_le (∫ y, g y ∂μ) (birkhoffAverage ℝ T g n x) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    have hlow : c / 2 ≤ |birkhoffAverage ℝ T g n x| := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hN1.trans hn)
    have hsum_eq : |birkhoffSum T g n x| = (n : ℝ) * |birkhoffAverage ℝ T g n x| := by
      rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos,
        ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hsum_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left hlow hn_pos.le
  obtain ⟨A, hAB, hAm, hApos, hA_prop⟩ :=
    shrink_subset_for_short_returns hT.measurable hg_meas (hB_meas N) hBpos hN1 hB_ge N₀
  obtain ⟨k, hk1, x, hxA, hkret, hlt⟩ := hg_rec A hAm hApos (c / 2) (half_pos hc_pos)
  rcases lt_or_ge k N with hltN | hgeN
  · exact hlt.not_ge (hA_prop k hk1 (Nat.lt_succ_iff.mp hltN) x hxA hkret)
  · have hge := hB_ge x (hAB hxA) k hgeN
    have hle : c / 2 ≤ (c / 2) * (k : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk1)
    exact hlt.not_ge (hle.trans hge)

/-- **Atkinson's Skew-Product Recurrence Equivalence.** For an ergodic probability-preserving map
`T` and an integrable cocycle `φ : X → ℝ`, `skewProduct T φ` is recurrent if and only if
`∫ x, φ x ∂μ = 0`. -/
theorem _root_.Ergodic.isRecurrentSkewProduct_iff_integral_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφ_int : Integrable φ μ) :
    IsRecurrentSkewProduct T φ μ ↔ ∫ x, φ x ∂μ = 0 :=
  ⟨hT.integral_eq_zero_of_isRecurrentSkewProduct hφ_int,
   hT.isRecurrentSkewProduct_of_integral_eq_zero hφ_int⟩

/-- **Schmidt's Conservativity Theorem for Zero-Mean Skew Products.** For an ergodic
probability-preserving map `T` and a measurable integrable cocycle `φ : X → ℝ` with zero mean,
`skewProduct T φ` is conservative with respect to `μ.prod volume`. -/
theorem _root_.Ergodic.conservative_skewProduct_of_integral_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφm : Measurable φ) (hφ_int : Integrable φ μ) (hφ_mean : ∫ x, φ x ∂μ = 0) :
    Conservative (skewProduct T φ) (μ.prod volume) :=
  hT.toMeasurePreserving.conservative_skewProduct_of_isRecurrentSkewProduct hφm
    (hT.isRecurrentSkewProduct_of_integral_eq_zero hφ_int hφ_mean)

/-- **Atkinson–Schmidt Conservativity Equivalence.** For an ergodic probability-preserving map
`T` and a measurable integrable cocycle `φ : X → ℝ`, `skewProduct T φ` is conservative with respect
to `μ.prod volume` if and only if `∫ x, φ x ∂μ = 0`. -/
theorem _root_.Ergodic.conservative_skewProduct_iff_integral_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφm : Measurable φ) (hφ_int : Integrable φ μ) :
    Conservative (skewProduct T φ) (μ.prod volume) ↔ ∫ x, φ x ∂μ = 0 :=
  (hT.toMeasurePreserving.conservative_skewProduct_iff_isRecurrentSkewProduct hφm).trans
    (hT.isRecurrentSkewProduct_iff_integral_eq_zero hφ_int)

/-- **Atkinson–Schmidt Skew-Product Recurrence Theorem.** For an ergodic probability-preserving
transformation `T` and a measurable integrable cocycle `φ : X → ℝ`:
(1) `skewProduct T φ` preserves `μ.prod volume`;
(2) `IsRecurrentSkewProduct T φ μ ↔ ∫ x, φ x ∂μ = 0`;
(3) `Conservative (skewProduct T φ) (μ.prod volume) ↔ ∫ x, φ x ∂μ = 0`. -/
theorem _root_.Ergodic.skewProduct_volume_recurrence {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℝ} (hφm : Measurable φ) (hφ_int : Integrable φ μ) :
    MeasurePreserving (skewProduct T φ) (μ.prod volume) (μ.prod volume) ∧
      (IsRecurrentSkewProduct T φ μ ↔ ∫ x, φ x ∂μ = 0) ∧
      (Conservative (skewProduct T φ) (μ.prod volume) ↔ ∫ x, φ x ∂μ = 0) :=
  ⟨hT.toMeasurePreserving.skewProduct_prod_volume hφm,
   hT.isRecurrentSkewProduct_iff_integral_eq_zero hφ_int,
   hT.conservative_skewProduct_iff_integral_eq_zero hφm hφ_int⟩

/-- **Integer-Valued Simultaneous Atkinson Recurrence.** For an ergodic probability-preserving
transformation `T` and a zero-mean integrable integer-valued cocycle `φ : X → ℤ`, for every
measurable set `A ⊆ X`, `μ`-almost every `x ∈ A` returns to `A` infinitely often with vanishing
Birkhoff sum `birkhoffSum T φ n x = 0`. -/
theorem _root_.Ergodic.ae_mem_imp_infinite_birkhoffSum_int_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {φ : X → ℤ} (hφ_int : Integrable (fun x ↦ (φ x : ℝ)) μ)
    (hφ_mean : ∫ x, (φ x : ℝ) ∂μ = 0) {A : Set X} (hAm : MeasurableSet A) :
    ∀ᵐ x ∂μ, x ∈ A → {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ birkhoffSum T φ n x = 0}.Infinite := by
  filter_upwards [hT.ae_mem_imp_infinite_birkhoffSum_abs_lt hφ_int hφ_mean hAm
    (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hxA
  refine (hx hxA).mono fun n hn ↦ ?_
  rcases mem_ofPred_eq.mp hn with ⟨hn1, hTn, hlt⟩
  refine ⟨hn1, hTn, ?_⟩
  have hcast : ((birkhoffSum T φ n x : ℤ) : ℝ) = birkhoffSum T (fun y ↦ (φ y : ℝ)) n x := by
    simp [birkhoffSum, Int.cast_sum]
  rw [← hcast, abs_lt] at hlt
  have h1 : ((-1 : ℤ) : ℝ) < ((birkhoffSum T φ n x : ℤ) : ℝ) := by norm_num; linarith
  have h2 : ((birkhoffSum T φ n x : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
  have hz1 : (-1 : ℤ) < birkhoffSum T φ n x := Int.cast_lt.mp h1
  have hz2 : birkhoffSum T φ n x < 1 := Int.cast_lt.mp h2
  omega

/-- For a measure-preserving map `T` on an `s`-finite measure space `(X, μ)` and a measurable
integer-valued cocycle `φ : X → ℤ`, `skewProduct T φ` is conservative with respect to
`μ.prod Measure.count` if and only if every positive-measure measurable set `A ⊆ X` admits a
positive-time return `T^[n] x ∈ A` (`n ≥ 1`) with `birkhoffSum T φ n x = 0`. -/
theorem MeasurePreserving.conservative_skewProduct_int_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {φ : X → ℤ} (hφm : Measurable φ) :
    Conservative (skewProduct T φ) (μ.prod Measure.count) ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ A, T^[n] x ∈ A ∧ birkhoffSum T φ n x = 0 := by
  constructor
  · intro hC A hAm hμA
    have hD_ne : (μ.prod Measure.count) (A ×ˢ ({0} : Set ℤ)) ≠ 0 := by
      rw [Measure.prod_prod, Measure.count_singleton, mul_one]
      exact hμA.ne'
    obtain ⟨⟨x, k⟩, ⟨hxA, hk0⟩, n, hn0, htn⟩ :=
      hC.exists_mem_iterate_mem' (hAm.prod (MeasurableSet.singleton 0)) hD_ne
    rw [mem_singleton_iff] at hk0
    subst hk0
    rw [skewProduct_iterate, mem_prod, mem_singleton_iff, zero_add] at htn
    exact ⟨n, Nat.one_le_iff_ne_zero.mpr hn0, x, hxA, htn.1, htn.2⟩
  · intro hrec
    refine ⟨(hT.skewProduct_prod_count hφm).quasiMeasurePreserving, fun D hDm hD0 ↦ ?_⟩
    rw [Measure.prod_apply_symm hDm, lintegral_count] at hD0
    have hex_k : ∃ k : ℤ, μ ((fun x ↦ (x, k)) ⁻¹' D) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hD0 (by simp [hall])
    obtain ⟨k, hk⟩ := hex_k
    let A : Set X := (fun x ↦ (x, k)) ⁻¹' D
    have hAm : MeasurableSet A := (measurable_id.prodMk measurable_const) hDm
    obtain ⟨n, hn1, x, hxA, hTnA, hsum0⟩ := hrec A hAm (pos_iff_ne_zero.mpr hk)
    refine ⟨(x, k), hxA, n, Nat.one_le_iff_ne_zero.mp hn1, ?_⟩
    simpa only [A, mem_preimage, skewProduct_iterate, hsum0, add_zero] using hTnA

/-- **Integer-Valued Atkinson–Schmidt Conservativity Equivalence.** For an ergodic
probability-preserving map `T` and a measurable integrable integer-valued cocycle `φ : X → ℤ`,
`skewProduct T φ` is conservative with respect to `μ.prod Measure.count` if and only if
`∫ x, (φ x : ℝ) ∂μ = 0`. -/
theorem _root_.Ergodic.conservative_skewProduct_int_iff_integral_eq_zero {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) {φ : X → ℤ} (hφm : Measurable φ)
    (hφ_int : Integrable (fun x ↦ (φ x : ℝ)) μ) :
    Conservative (skewProduct T φ) (μ.prod Measure.count) ↔ ∫ x, (φ x : ℝ) ∂μ = 0 := by
  rw [hT.toMeasurePreserving.conservative_skewProduct_int_iff hφm]
  constructor
  · intro hrec
    refine hT.integral_eq_zero_of_isRecurrentSkewProduct hφ_int fun A hAm hμA ε hε ↦ ?_
    obtain ⟨n, hn1, x, hxA, hTnA, hsum0⟩ := hrec A hAm hμA
    refine ⟨n, hn1, x, hxA, hTnA, ?_⟩
    have hcast : birkhoffSum T (fun y ↦ (φ y : ℝ)) n x = ((birkhoffSum T φ n x : ℤ) : ℝ) := by
      simp [birkhoffSum, Int.cast_sum]
    rwa [hcast, hsum0, Int.cast_zero, abs_zero]
  · intro hmean A hAm hμA
    have hae : ∀ᵐ x ∂μ, x ∈ A →
        x ∈ {x : X | {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ birkhoffSum T φ n x = 0}.Infinite} :=
      hT.ae_mem_imp_infinite_birkhoffSum_int_eq_zero hφ_int hmean hAm
    have hinter : μ (A ∩ {x : X |
        {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A ∧ birkhoffSum T φ n x = 0}.Infinite}) ≠ 0 := by
      rw [measure_congr (inter_eventuallyEqSet_left.mpr hae)]
      exact hμA.ne'
    obtain ⟨x, hxA, hx_inf⟩ := nonempty_of_measure_ne_zero hinter
    obtain ⟨n, hn1, hTnA, hsum0⟩ := hx_inf.nonempty
    exact ⟨n, hn1, x, hxA, hTnA, hsum0⟩

end SkewProductRecurrence

/-! ### 4. Nontrivial Positive and Negative Witnesses on `Bool` -/

section SkewProductWitnesses

/-- The signed integer-valued cocycle `b ↦ if b then 1 else -1` on `Bool`. -/
def boolSignIntObs (b : Bool) : ℤ := if b then 1 else -1

/-- Definitional expansion of `MeasureTheory.boolSignIntObs`. -/
lemma boolSignIntObs_def : boolSignIntObs = fun b : Bool ↦ if b then (1 : ℤ) else -1 := rfl

/-- Evaluation of `MeasureTheory.boolSignIntObs` at `true`. -/
@[simp, grind =]
lemma boolSignIntObs_true : boolSignIntObs true = 1 := rfl

/-- Evaluation of `MeasureTheory.boolSignIntObs` at `false`. -/
@[simp, grind =]
lemma boolSignIntObs_false : boolSignIntObs false = -1 := rfl

/-- Positive measure-preserving witness: the skew product over
`(Bool, uniformBoolMeasure, Bool.not)` with `boolSignObs` preserves
`uniformBoolMeasure.prod volume`. -/
theorem measurePreserving_skewProduct_not_boolSignObs :
    MeasurePreserving (skewProduct Bool.not boolSignObs)
      (uniformBoolMeasure.prod volume) (uniformBoolMeasure.prod volume) :=
  measurePreserving_not_uniformBoolMeasure.skewProduct_prod_volume
    (measurable_of_countable boolSignObs)

/-- Positive recurrence witness: the skew product over `(Bool, uniformBoolMeasure, Bool.not)`
with zero-mean cocycle `boolSignObs` is recurrent. -/
theorem isRecurrentSkewProduct_not_boolSignObs :
    IsRecurrentSkewProduct Bool.not boolSignObs uniformBoolMeasure :=
  ergodic_not_uniformBoolMeasure.isRecurrentSkewProduct_of_integral_eq_zero
    .of_finite integral_boolSignObs_uniformBoolMeasure

/-- Positive conservativity witness: the skew product over `(Bool, uniformBoolMeasure, Bool.not)`
with zero-mean cocycle `boolSignObs` is conservative for `uniformBoolMeasure.prod volume`. -/
theorem conservative_skewProduct_not_boolSignObs :
    Conservative (skewProduct Bool.not boolSignObs) (uniformBoolMeasure.prod volume) :=
  ergodic_not_uniformBoolMeasure.conservative_skewProduct_of_integral_eq_zero
    (measurable_of_countable boolSignObs) .of_finite integral_boolSignObs_uniformBoolMeasure

/-- The skew product over `(Bool, uniformBoolMeasure, Bool.not)` with constant cocycle `1`
preserves `uniformBoolMeasure.prod volume`. -/
theorem measurePreserving_skewProduct_not_const_one :
    MeasurePreserving (skewProduct Bool.not (fun _ ↦ (1 : ℝ)))
      (uniformBoolMeasure.prod volume) (uniformBoolMeasure.prod volume) :=
  measurePreserving_not_uniformBoolMeasure.skewProduct_prod_volume measurable_const

/-- Negative recurrence witness: the skew product over `(Bool, uniformBoolMeasure, Bool.not)`
with nonzero-mean cocycle `fun _ ↦ 1` is *not* recurrent. -/
theorem not_isRecurrentSkewProduct_not_const_one :
    ¬ IsRecurrentSkewProduct Bool.not (fun _ ↦ (1 : ℝ)) uniformBoolMeasure := fun hrec ↦ by
  have h0 := ergodic_not_uniformBoolMeasure.integral_eq_zero_of_isRecurrentSkewProduct
    .of_finite hrec
  rw [integral_const_one_uniformBoolMeasure] at h0
  exact one_ne_zero h0

/-- Negative conservativity witness: the skew product over `(Bool, uniformBoolMeasure, Bool.not)`
with nonzero-mean cocycle `fun _ ↦ 1` is *not* conservative for `uniformBoolMeasure.prod volume`. -/
theorem not_conservative_skewProduct_not_const_one :
    ¬ Conservative (skewProduct Bool.not (fun _ ↦ (1 : ℝ))) (uniformBoolMeasure.prod volume) :=
  fun hC ↦ not_isRecurrentSkewProduct_not_const_one hC.isRecurrentSkewProduct

/-- Positive integer-cocycle witness: the skew product over `(Bool, uniformBoolMeasure, Bool.not)`
with `boolSignIntObs` is conservative for `uniformBoolMeasure.prod Measure.count`. -/
theorem conservative_skewProduct_not_boolSignIntObs :
    Conservative (skewProduct Bool.not boolSignIntObs) (uniformBoolMeasure.prod Measure.count) := by
  refine (ergodic_not_uniformBoolMeasure.conservative_skewProduct_int_iff_integral_eq_zero
    (measurable_of_countable boolSignIntObs) .of_finite).mpr ?_
  have hcast : (fun b : Bool ↦ (boolSignIntObs b : ℝ)) = boolSignObs := by
    ext b
    cases b <;> simp [boolSignIntObs_true, boolSignIntObs_false]
  rw [hcast, integral_boolSignObs_uniformBoolMeasure]

/-- Negative integer-cocycle witness: the skew product over `(Bool, uniformBoolMeasure, Bool.not)`
with constant cocycle `1 : ℤ` is *not* conservative for `uniformBoolMeasure.prod Measure.count`. -/
theorem not_conservative_skewProduct_not_const_one_int :
    ¬ Conservative (skewProduct Bool.not (fun _ ↦ (1 : ℤ)))
      (uniformBoolMeasure.prod Measure.count) := by
  rw [ergodic_not_uniformBoolMeasure.conservative_skewProduct_int_iff_integral_eq_zero
    measurable_const .of_finite]
  simpa only [Int.cast_one, integral_const_one_uniformBoolMeasure] using one_ne_zero

/-- Domain-authentic nontrivial separation witness for skew-product recurrence and conservativity:
on the nontrivial probability space `(Bool, uniformBoolMeasure)` with the ergodic map `Bool.not`,
there exist measurable integrable cocycles `f, g : Bool → ℝ` whose skew products both preserve
`uniformBoolMeasure.prod volume`, with `f` recurrent and conservative (`∫ f = 0`) while `g` is
neither recurrent nor conservative (`∫ g ≠ 0`). -/
theorem exists_nontrivial_skewProduct_witnesses :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X → X) (f g : X → ℝ),
      Nontrivial X ∧ Ergodic T μ ∧ Measurable f ∧ Measurable g ∧ Integrable f μ ∧ Integrable g μ ∧
        MeasurePreserving (skewProduct T f) (μ.prod volume) (μ.prod volume) ∧
        MeasurePreserving (skewProduct T g) (μ.prod volume) (μ.prod volume) ∧
        IsRecurrentSkewProduct T f μ ∧ Conservative (skewProduct T f) (μ.prod volume) ∧
        ¬ IsRecurrentSkewProduct T g μ ∧ ¬ Conservative (skewProduct T g) (μ.prod volume) :=
  ⟨Bool, inferInstance, uniformBoolMeasure, inferInstance, Bool.not, boolSignObs, fun _ ↦ 1,
    inferInstance, ergodic_not_uniformBoolMeasure, measurable_of_countable boolSignObs,
    measurable_const, .of_finite, .of_finite, measurePreserving_skewProduct_not_boolSignObs,
    measurePreserving_skewProduct_not_const_one, isRecurrentSkewProduct_not_boolSignObs,
    conservative_skewProduct_not_boolSignObs, not_isRecurrentSkewProduct_not_const_one,
    not_conservative_skewProduct_not_const_one⟩

end SkewProductWitnesses

end MeasureTheory
