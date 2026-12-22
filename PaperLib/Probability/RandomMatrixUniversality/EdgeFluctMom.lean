/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Product-Space Slice Conditional Expectations and Moment Factorization

This module develops general coordinate-slice conditional expectations on finite product spaces
`(p : ι) → α p` equipped with product measures `Measure.pi ν`, together with canonical pair
orientation, moment interpolation from second, fourth, and uniform a.e. bounds, and independent
product factorization across disjoint coordinate supports. All results are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.Probability.RandomMatrixUniversality.sliceCondExp`: conditional expectation
  integrating out a finite subset `S : Finset ι` of coordinates with respect to `Measure.pi`.
* `PaperLib.Probability.RandomMatrixUniversality.canonEdge`: canonical orientation of an ordered
  pair `(a, b)` relative to a decidable `<` relation.

## Main results

* `PaperLib.Probability.RandomMatrixUniversality.stronglyMeasurable_sliceCondExp`,
  `PaperLib.Probability.RandomMatrixUniversality.integral_sliceCondExp_eq`: strong
  measurability preservation and Fubini tower law for `sliceCondExp`.
* `PaperLib.Probability.RandomMatrixUniversality.ae_pi_slice_of_ae_coord`: transfer of
  coordinatewise almost-everywhere predicates to `Measure.pi` slices.
* `PaperLib.Probability.RandomMatrixUniversality.norm_sliceCondExp_le`,
  `PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_nonneg`,
  `PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_mono_of_ae_slice`,
  `PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_le_const_of_ae_slice`,
  `PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_finset_sum_of_ae_slice`:
  norm, positivity, monotonicity, and finite-sum linearity on almost-sure slice events.
* `PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_prod_eq_mul_integral`: slice
  factorization of list products whose factor supports are separated by `S`.
* `PaperLib.Probability.RandomMatrixUniversality.integral_pow_le_of_second_fourth_ae_bound`,
  `PaperLib.Probability.RandomMatrixUniversality.integral_sqrt_sq_add_sq_pow_le`: moment
  interpolation across all orders `m : ℕ` from second, fourth, and uniform a.e. bounds.
* `PaperLib.Probability.RandomMatrixUniversality.integral_finset_prod_pi_of_disjoint_support`,
  `PaperLib.Probability.RandomMatrixUniversality.integral_list_prod_pi_le_of_canon_moments`:
  independent product expectation factorization and list-product moment upper bounds.

## References

* L. Erdős, A. Knowles, and H.-T. Yau, *Averaging fluctuations in resolvents of random band
  matrices*, Ann. Henri Poincaré 14 (2013), 1837–1926, DOI: 10.1007/s00023-013-0235-y.
* L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of
  random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, DOI: 10.1214/EJP.v18-2473.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace PaperLib.Probability.RandomMatrixUniversality

noncomputable section

/-! ### Section 1: Product-Space Coordinate Conditional Expectations -/

section SliceCondExp

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*}
  [∀ p, MeasurableSpace (α p)]

/-- Slice conditional expectation integrating out the coordinates in `S : Finset ι` with respect
to the marginal product measure on `S` of `Measure.pi ν`. -/
public def sliceCondExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : (p : ι) → Measure (α p)) (S : Finset ι)
    (f : ((p : ι) → α p) → E) (g : (p : ι) → α p) : E :=
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  ∫ g₁ : (p : {p // p ∈ S}) → α p.val, f (e.symm (g₁, (e g).2))
    ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val)

/-- Definitional expansion of `sliceCondExp`. -/
public theorem sliceCondExp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : (p : ι) → Measure (α p)) (S : Finset ι)
    (f : ((p : ι) → α p) → E) (g : (p : ι) → α p) :
    sliceCondExp ν S f g =
      let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
      ∫ g₁ : (p : {p // p ∈ S}) → α p.val, f (e.symm (g₁, (e g).2))
        ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val) := by
  unfold sliceCondExp
  rfl

/-- `sliceCondExp ν S` preserves `StronglyMeasurable` when all coordinate marginals are
probability measures. -/
public theorem stronglyMeasurable_sliceCondExp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : (p : ι) → Measure (α p)) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset ι) {f : ((p : ι) → α p) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (sliceCondExp ν S f) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  have hcomp : StronglyMeasurable (fun q : ((p : {p // p ∈ S}) → α p.val) ×
      ((p : {p // p ∉ S}) → α p.val) ↦ f (e.symm q)) := hf.comp_measurable e.symm.measurable
  have hint := hcomp.integral_prod_left'
    (μ := Measure.pi fun p : {p // p ∈ S} ↦ ν p.val)
  have heq : sliceCondExp ν S f = fun g ↦
      (fun g₂ ↦ ∫ g₁, f (e.symm (g₁, g₂))
        ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val)) (e g).2 :=
    funext fun g ↦ sliceCondExp_def ν S f g
  rw [heq]
  exact hint.comp_measurable (measurable_snd.comp e.measurable)

/-- Fubini tower law for `sliceCondExp`: `∫ g, sliceCondExp ν S f g = ∫ g, f g` for integrable
functions into a Banach space `E`. -/
public theorem integral_sliceCondExp_eq [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : (p : ι) → Measure (α p))
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) {f : ((p : ι) → α p) → E}
    (hf : Integrable f (Measure.pi ν)) :
    ∫ g, sliceCondExp ν S f g ∂(Measure.pi ν) = ∫ g, f g ∂(Measure.pi ν) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  have hmp := (measurePreserving_piEquivPiSubtypeProd ν (· ∈ S)).symm
  have hint_prod := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp' (g := sliceCondExp ν S f), ← hmp.integral_comp' (g := f),
    integral_prod_symm (fun q ↦ f (e.symm q)) hint_prod]
  have hint_inner := hint_prod.integral_prod_right
  have hfun_eq : (fun q : ((p : {p // p ∈ S}) → α p.val) ×
      ((p : {p // p ∉ S}) → α p.val) ↦ sliceCondExp ν S f (e.symm q)) =
      fun q ↦ ∫ g₁ : (p : {p // p ∈ S}) → α p.val, f (e.symm (g₁, q.2))
        ∂(@Measure.pi _ _ (Subtype.fintype _) _ fun p ↦ ν p.val) := by
    funext ⟨g₁, g₂⟩
    simp only [sliceCondExp_def, e, MeasurableEquiv.apply_symm_apply]
    exact congrArg (fun inst ↦ ∫ a, f (e.symm (a, g₂)) ∂(@Measure.pi _ _ inst _ fun p ↦ ν p.val))
      (Subsingleton.elim _ _)
  change ∫ q, sliceCondExp ν S f (e.symm q)
      ∂((@Measure.pi _ _ (Subtype.fintype _) _ fun p ↦ ν p.val).prod
        (Measure.pi fun p : {p // p ∉ S} ↦ ν p.val)) = _
  rw [hfun_eq]
  have hint_const := hint_inner.comp_snd
    (@Measure.pi _ _ (Subtype.fintype _) _ fun p : {p // p ∈ S} ↦ ν p.val)
  have hprod_eq := integral_prod_symm _ hint_const
  change ∫ q, ∫ g₁, f (e.symm (g₁, q.2))
      ∂(@Measure.pi _ _ (Subtype.fintype _) _ fun p ↦ ν p.val)
      ∂((@Measure.pi _ _ (Subtype.fintype _) _ fun p ↦ ν p.val).prod
        (Measure.pi fun p : {p // p ∉ S} ↦ ν p.val)) = _ at hprod_eq
  rw [hprod_eq]
  refine integral_congr_ae (.of_forall fun g₂ ↦ ?_)
  dsimp only
  rw [integral_const, probReal_univ, one_smul]
  rfl

/-- Almost-everywhere coordinatewise predicates on `S` combined with pointwise predicates off `S`
hold almost surely across the resampled slice `g₁ ↦ e.symm (g₁, (e g).2)`. -/
public theorem ae_pi_slice_of_ae_coord (ν : (p : ι) → Measure (α p))
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) (P : (p : ι) → α p → Prop)
    (hS : ∀ p ∈ S, ∀ᵐ x ∂(ν p), P p x) {g : (p : ι) → α p} (hSc : ∀ p ∉ S, P p (g p)) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
    ∀ᵐ g₁ ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val), ∀ p, P p (e.symm (g₁, (e g).2) p) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  let P₁ := Measure.pi fun p : {p // p ∈ S} ↦ ν p.val
  have hcoord : ∀ p : {p // p ∈ S}, ∀ᵐ g₁ ∂P₁, P p.val (g₁ p) := fun p ↦
    (measurePreserving_eval (fun q : {q // q ∈ S} ↦ ν q.val) p).quasiMeasurePreserving.ae
      (hS p.val p.property)
  filter_upwards [ae_all_iff.mpr hcoord] with g₁ hg₁ p
  by_cases hpS : p ∈ S
  · simpa [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hpS] using hg₁ ⟨p, hpS⟩
  · simpa [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_apply, hpS] using hSc p hpS

/-- Norm bound `‖sliceCondExp ν S f g‖ ≤ sliceCondExp ν S (fun g' ↦ ‖f g'‖) g`. -/
public theorem norm_sliceCondExp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : (p : ι) → Measure (α p)) (S : Finset ι)
    (f : ((p : ι) → α p) → E) (g : (p : ι) → α p) :
    ‖sliceCondExp ν S f g‖ ≤ sliceCondExp ν S (fun g' ↦ ‖f g'‖) g := by
  rw [sliceCondExp_def, sliceCondExp_def]
  exact norm_integral_le_integral_norm _

/-- `sliceCondExp` preserves nonnegativity for real-valued functions: pointwise nonnegativity
suffices, with no measurability, boundedness, or support-event assumptions required. -/
public theorem sliceCondExp_nonneg (ν : (p : ι) → Measure (α p)) (S : Finset ι)
    {φ : ((p : ι) → α p) → ℝ} (hφ : ∀ g', 0 ≤ φ g') (g : (p : ι) → α p) :
    0 ≤ sliceCondExp ν S φ g := by
  rw [sliceCondExp_def]
  exact integral_nonneg fun _ ↦ hφ _

/-- Pointwise inequality on an event `Ω` transfers to `sliceCondExp` when `Ω` holds almost
surely on the `S`-slice at `g` and both functions are strongly measurable and bounded by `B` on
`Ω`. -/
public theorem sliceCondExp_mono_of_ae_slice (ν : (p : ι) → Measure (α p))
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι)
    {Ω : Set ((p : ι) → α p)} {φ ψ : ((p : ι) → α p) → ℝ} {B : ℝ}
    (hφ_m : StronglyMeasurable φ) (hψ_m : StronglyMeasurable ψ)
    (hφ_bd : ∀ g' ∈ Ω, |φ g'| ≤ B) (hψ_bd : ∀ g' ∈ Ω, |ψ g'| ≤ B)
    (hle : ∀ g' ∈ Ω, φ g' ≤ ψ g') {g : (p : ι) → α p}
    (hslice : let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
      ∀ᵐ g₁ ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val), e.symm (g₁, (e g).2) ∈ Ω) :
    sliceCondExp ν S φ g ≤ sliceCondExp ν S ψ g := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  let P₁ := Measure.pi fun p : {p // p ∈ S} ↦ ν p.val
  have hφ_int : Integrable (fun g₁ ↦ φ (e.symm (g₁, (e g).2))) P₁ :=
    Integrable.of_bound
      (hφ_m.comp_measurable
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      B (hslice.mono fun g₁ hg₁ ↦ by rw [Real.norm_eq_abs]; exact hφ_bd _ hg₁)
  have hψ_int : Integrable (fun g₁ ↦ ψ (e.symm (g₁, (e g).2))) P₁ :=
    Integrable.of_bound
      (hψ_m.comp_measurable
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      B (hslice.mono fun g₁ hg₁ ↦ by rw [Real.norm_eq_abs]; exact hψ_bd _ hg₁)
  rw [sliceCondExp_def, sliceCondExp_def]
  exact integral_mono_ae hφ_int hψ_int (hslice.mono fun g₁ hg₁ ↦ hle _ hg₁)

/-- Constant upper bound on an almost-sure slice event `Ω` transfers to `sliceCondExp`. -/
public theorem sliceCondExp_le_const_of_ae_slice (ν : (p : ι) → Measure (α p))
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι)
    {Ω : Set ((p : ι) → α p)} {φ : ((p : ι) → α p) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ_m : StronglyMeasurable φ) (hφ_bd : ∀ g' ∈ Ω, |φ g'| ≤ B) {g : (p : ι) → α p}
    (hslice : let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
      ∀ᵐ g₁ ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val), e.symm (g₁, (e g).2) ∈ Ω) :
    sliceCondExp ν S φ g ≤ B := by
  have hconst : sliceCondExp ν S (fun _ ↦ B) g = B := by
    rw [sliceCondExp_def, integral_const, probReal_univ, one_smul]
  rw [← hconst]
  exact sliceCondExp_mono_of_ae_slice ν S hφ_m stronglyMeasurable_const hφ_bd
    (fun _ _ ↦ by rw [abs_of_nonneg hB]) (fun g' hg' ↦ (le_abs_self _).trans (hφ_bd g' hg'))
    hslice

/-- Linearity of `sliceCondExp ν S` over a finite sum of strongly measurable functions uniformly
bounded on an almost-sure slice event `Ω`. -/
public theorem sliceCondExp_finset_sum_of_ae_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Type*} (ν : (p : ι) → Measure (α p))
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) (s : Finset κ)
    (φ : κ → ((p : ι) → α p) → E) (B : ℝ) {Ω : Set ((p : ι) → α p)}
    (hφ_m : ∀ k ∈ s, StronglyMeasurable (φ k))
    (hφ_bd : ∀ k ∈ s, ∀ g' ∈ Ω, ‖φ k g'‖ ≤ B) {g : (p : ι) → α p}
    (hslice : let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
      ∀ᵐ g₁ ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p.val), e.symm (g₁, (e g).2) ∈ Ω) :
    sliceCondExp ν S (fun g' ↦ ∑ k ∈ s, φ k g') g =
      ∑ k ∈ s, sliceCondExp ν S (φ k) g := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  let P₁ := Measure.pi fun p : {p // p ∈ S} ↦ ν p.val
  have hint (k : κ) (hk : k ∈ s) : Integrable (fun g₁ ↦ φ k (e.symm (g₁, (e g).2))) P₁ :=
    Integrable.of_bound
      ((hφ_m k hk).comp_measurable
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      B (hslice.mono fun g₁ hg₁ ↦ hφ_bd k hk _ hg₁)
  rw [sliceCondExp_def]
  simp_rw [sliceCondExp_def]
  have hsum : ∀ t : Finset κ,
      (∀ k ∈ t, Integrable (fun g₁ ↦ φ k (e.symm (g₁, (e g).2))) P₁) →
      Integrable (fun g₁ ↦ ∑ k ∈ t, φ k (e.symm (g₁, (e g).2))) P₁ ∧
      ∫ g₁, (∑ k ∈ t, φ k (e.symm (g₁, (e g).2))) ∂P₁ =
        ∑ k ∈ t, ∫ g₁, φ k (e.symm (g₁, (e g).2)) ∂P₁ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t' hat' ih =>
      intro ht
      obtain ⟨ht_int, ht_eq⟩ := ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)
      have ha_int := ht a (Finset.mem_insert_self a t')
      have heq : (fun g₁ ↦ ∑ k ∈ insert a t', φ k (e.symm (g₁, (e g).2))) =
          fun g₁ ↦ φ a (e.symm (g₁, (e g).2)) + ∑ k ∈ t', φ k (e.symm (g₁, (e g).2)) :=
        funext fun g₁ ↦ Finset.sum_insert hat'
      rw [heq, Finset.sum_insert hat']
      exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩
  exact (hsum s hint).2

/-- Factorization of `sliceCondExp ν S` on a list product of coordinate-local factors: factors
with `inc b = false` (disjoint from `S`) pull out at `g`, while factors with `inc b = true`
(supported inside `S`) integrate against the full product measure `Measure.pi ν`. -/
public theorem sliceCondExp_prod_eq_mul_integral [Fintype ι] {β : Type*}
    (ν : (p : ι) → Measure (α p)) [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι)
    (L : List β) (F : β → ((p : ι) → α p) → ℝ) (inc : β → Bool) (supp : β → Finset ι)
    (hdep : ∀ b ∈ L, ∀ g₁ g₂, (∀ p ∈ supp b, g₁ p = g₂ p) → F b g₁ = F b g₂)
    (hinc : ∀ b ∈ L, inc b = true → supp b ⊆ S)
    (hdisj : ∀ b ∈ L, inc b = false → Disjoint (supp b) S)
    (hint : Integrable (fun g' ↦ ((L.filter inc).map fun b ↦ F b g').prod) (Measure.pi ν))
    (g : (p : ι) → α p) :
    sliceCondExp ν S (fun g' ↦ (L.map fun b ↦ F b g').prod) g =
      ((L.filter fun b ↦ !inc b).map fun b ↦ F b g).prod *
      ∫ g', ((L.filter inc).map fun b ↦ F b g').prod ∂(Measure.pi ν) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (· ∈ S)
  let P₁ := Measure.pi fun p : {p // p ∈ S} ↦ ν p.val
  have hprod_split (L' : List β) (g' : (p : ι) → α p) :
      (L'.map fun b ↦ F b g').prod =
        ((L'.filter fun b ↦ !inc b).map fun b ↦ F b g').prod *
        ((L'.filter inc).map fun b ↦ F b g').prod := by
    induction L' with
    | nil => simp
    | cons b tl ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      cases hb : inc b
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.prod_cons, ih]
        ring
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.prod_cons, ih]
        ring
  have hext_const (g₁ : (p : {p // p ∈ S}) → α p.val) :
      ((L.filter fun b ↦ !inc b).map fun b ↦ F b (e.symm (g₁, (e g).2))).prod =
        ((L.filter fun b ↦ !inc b).map fun b ↦ F b g).prod := by
    congr 1
    refine List.map_congr_left fun b hb ↦ ?_
    obtain ⟨hbL, hbF⟩ := List.mem_filter.mp hb
    have hfalse : inc b = false := by simpa using hbF
    refine hdep b hbL _ _ fun p hp ↦ ?_
    have hpS : p ∉ S := Finset.disjoint_left.mp (hdisj b hbL hfalse) hp
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_apply, hpS]
  have hinc_indep (g₁ : (p : {p // p ∈ S}) → α p.val) (g₂ : (p : {p // p ∉ S}) → α p.val) :
      ((L.filter inc).map fun b ↦ F b (e.symm (g₁, g₂))).prod =
        ((L.filter inc).map fun b ↦ F b (e.symm (g₁, (e g).2))).prod := by
    congr 1
    refine List.map_congr_left fun b hb ↦ ?_
    obtain ⟨hbL, hbT⟩ := List.mem_filter.mp hb
    refine hdep b hbL _ _ fun p hp ↦ ?_
    have hpS : p ∈ S := hinc b hbL hbT hp
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hpS]
  rw [sliceCondExp_def]
  dsimp only
  have hrew_int : (fun g₁ : (p : {p // p ∈ S}) → α p.val ↦
      (L.map fun b ↦ F b (e.symm (g₁, (e g).2))).prod) =
      fun g₁ ↦ ((L.filter fun b ↦ !inc b).map fun b ↦ F b g).prod *
        ((L.filter inc).map fun b ↦ F b (e.symm (g₁, (e g).2))).prod :=
    funext fun g₁ ↦ by rw [hprod_split L, hext_const]
  rw [show (∫ g₁ : (p : {p // p ∈ S}) → α p.val,
      (L.map fun b ↦ F b (e.symm (g₁, (e g).2))).prod ∂P₁) =
      ∫ g₁ : (p : {p // p ∈ S}) → α p.val,
        ((L.filter fun b ↦ !inc b).map fun b ↦ F b g).prod *
        ((L.filter inc).map fun b ↦ F b (e.symm (g₁, (e g).2))).prod ∂P₁ from
      congrArg (fun h ↦ ∫ g₁, h g₁ ∂P₁) hrew_int, integral_const_mul]
  congr 1
  have hmp := (measurePreserving_piEquivPiSubtypeProd ν (· ∈ S)).symm
  let ψ : ((p : ι) → α p) → ℝ := fun g' ↦ ((L.filter inc).map fun b ↦ F b g').prod
  have hprod_int := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  have hfull : ∫ g', ψ g' ∂(Measure.pi ν) =
      ∫ g₂, ∫ g₁, ψ (e.symm (g₁, g₂))
        ∂(@Measure.pi _ _ (Subtype.fintype _) _ fun p ↦ ν p.val)
        ∂(Measure.pi fun p : {p // p ∉ S} ↦ ν p.val) := by
    rw [← hmp.integral_comp' (g := ψ), integral_prod_symm (fun q ↦ ψ (e.symm q)) hprod_int]
  rw [show (∫ g', ((L.filter inc).map fun b ↦ F b g').prod ∂(Measure.pi ν)) =
      ∫ g', ψ g' ∂(Measure.pi ν) from rfl, hfull]
  simp_rw [show ∀ g₁ g₂, ψ (e.symm (g₁, g₂)) = ψ (e.symm (g₁, (e g).2)) from hinc_indep,
    integral_const, probReal_univ, one_smul]
  exact congrArg (fun inst ↦ ∫ g₁, ψ (e.symm (g₁, (e g).2))
    ∂(@Measure.pi _ _ inst _ fun p ↦ ν p.val)) (Subsingleton.elim _ _)

end SliceCondExp

/-! ### Section 2: Canonical Pair Orientation, Moment Interpolation, and Product Factorization -/

/-- Canonical orientation of an ordered pair `p : γ × γ` relative to a decidable `<`. -/
public def canonEdge {γ : Type*} [LT γ] [DecidableLT γ] (p : γ × γ) : γ × γ :=
  if p.1 < p.2 then p else (p.2, p.1)

/-- Definitional expansion of `canonEdge`. -/
public theorem canonEdge_def {γ : Type*} [LT γ] [DecidableLT γ] (p : γ × γ) :
    canonEdge p = if p.1 < p.2 then p else (p.2, p.1) := by
  unfold canonEdge
  rfl

/-- For distinct entries `p.1 ≠ p.2` in a linear order, `(canonEdge p).1 < (canonEdge p).2`. -/
public theorem canonEdge_lt {γ : Type*} [LinearOrder γ] {p : γ × γ} (hp : p.1 ≠ p.2) :
    (canonEdge p).1 < (canonEdge p).2 := by
  rw [canonEdge_def]
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) hp.symm

/-- Swapping components preserves `canonEdge` in a linear order. -/
public theorem canonEdge_swap {γ : Type*} [LinearOrder γ] (p : γ × γ) :
    canonEdge (p.2, p.1) = canonEdge p := by
  rcases p with ⟨a, b⟩
  rw [canonEdge_def, canonEdge_def]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_right (lt_asymm h), ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl a)]
  · rw [ite_eq_left h, ite_eq_right (lt_asymm h)]

/-- Moment interpolation across all orders `m : ℕ`: a nonnegative random variable `Z ≤ᵐ B`
with `∫ Z^2 ≤ C * r^2` and `∫ Z^4 ≤ C * r^4` (`1 ≤ C`, `0 ≤ r`, `0 ≤ B`) satisfies
`∫ Z^m ≤ C * r^(min m 4) * B^(m - min m 4)`. -/
public theorem integral_pow_le_of_second_fourth_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {C r B : ℝ}
    (hZ_m : AEStronglyMeasurable Z μ) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ_bd : Z ≤ᵐ[μ] fun _ ↦ B)
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hm2 : ∫ ω, Z ω ^ 2 ∂μ ≤ C * r ^ 2) (hm4 : ∫ ω, Z ω ^ 4 ∂μ ≤ C * r ^ 4) (m : ℕ) :
    ∫ ω, Z ω ^ m ∂μ ≤ C * r ^ min m 4 * B ^ (m - min m 4) := by
  have hpow_int (k : ℕ) : Integrable (fun ω ↦ Z ω ^ k) μ := by
    refine Integrable.of_bound (hZ_m.pow k) (B ^ k) ?_
    filter_upwards [hZ_nn, hZ_bd] with ω h0 hle
    rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
    exact pow_le_pow_left₀ h0 hle k
  match m with
  | 0 =>
    simp only [pow_zero, Nat.zero_min, Nat.sub_zero, mul_one, integral_const, probReal_univ,
      smul_eq_mul]
    exact hC
  | 1 =>
    simp only [pow_one, show min 1 4 = 1 by decide, Nat.sub_self, pow_zero, mul_one]
    have hcs : (∫ ω, Z ω ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
      set m₁ := ∫ ω', Z ω' ∂μ
      have h0 : 0 ≤ ∫ ω, (Z ω - m₁) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (Z ω - m₁) ^ 2) =
          fun ω ↦ Z ω ^ 2 - (2 * m₁) * Z ω + m₁ ^ 2 := funext fun ω ↦ by ring
      have h1i : Integrable (fun ω ↦ Z ω ^ 2) μ := hpow_int 2
      have h2i : Integrable (fun ω ↦ (2 * m₁) * Z ω) μ := by
        simpa [pow_one] using (hpow_int 1).const_mul (2 * m₁)
      have h12i : Integrable (fun ω ↦ Z ω ^ 2 - (2 * m₁) * Z ω) μ := h1i.sub h2i
      rw [hexp, integral_add h12i (integrable_const _), integral_sub h1i h2i,
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
      linarith
    have hsq_bd : (∫ ω, Z ω ∂μ) ^ 2 ≤ (C * r) ^ 2 := by
      rw [mul_pow]
      calc (∫ ω, Z ω ∂μ) ^ 2 ≤ C * r ^ 2 := hcs.trans hm2
        _ ≤ C ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [hC]) (sq_nonneg r)
    exact le_of_sq_le_sq hsq_bd (mul_nonneg (zero_le_one.trans hC) hr)
  | 2 =>
    simp only [show min 2 4 = 2 by decide, Nat.sub_self, pow_zero, mul_one]
    exact hm2
  | 3 =>
    simp only [show min 3 4 = 3 by decide, Nat.sub_self, pow_zero, mul_one]
    have hcs : (∫ ω, Z ω ^ 3 ∂μ) ^ 2 ≤ (∫ ω, Z ω ^ 2 ∂μ) * ∫ ω, Z ω ^ 4 ∂μ := by
      have hquad (t : ℝ) : 0 ≤ t ^ 2 * (∫ ω, Z ω ^ 2 ∂μ) +
          2 * t * (∫ ω, Z ω ^ 3 ∂μ) + ∫ ω, Z ω ^ 4 ∂μ := by
        have hrew : (fun ω ↦ (t * Z ω + Z ω ^ 2) ^ 2) =
            fun ω ↦ t ^ 2 * Z ω ^ 2 + (2 * t) * Z ω ^ 3 + Z ω ^ 4 :=
          funext fun ω ↦ by ring
        have hi1 : Integrable (fun ω ↦ t ^ 2 * Z ω ^ 2) μ := (hpow_int 2).const_mul (t ^ 2)
        have hi2 : Integrable (fun ω ↦ (2 * t) * Z ω ^ 3) μ := (hpow_int 3).const_mul (2 * t)
        have hi12 : Integrable (fun ω ↦ t ^ 2 * Z ω ^ 2 + (2 * t) * Z ω ^ 3) μ := hi1.add hi2
        have h0 : 0 ≤ ∫ ω, (t * Z ω + Z ω ^ 2) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        rw [hrew, integral_add hi12 (hpow_int 4), integral_add hi1 hi2,
          integral_const_mul, integral_const_mul] at h0
        linarith
      set A := ∫ ω, Z ω ^ 2 ∂μ
      set D := ∫ ω, Z ω ^ 3 ∂μ
      set E := ∫ ω, Z ω ^ 4 ∂μ
      have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
      by_cases hA0 : A = 0
      · have hD0 : D = 0 := by
          by_contra hDne
          have hq := hquad (-(E + 1) / (2 * D))
          rw [hA0, mul_zero, zero_add] at hq
          have hmul : 2 * (-(E + 1) / (2 * D)) * D = -(E + 1) := by field_simp [hDne]
          linarith
        rw [hA0, hD0]
        simp
      · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hq := hquad (-D / A)
        have hrew : (-D / A) ^ 2 * A + 2 * (-D / A) * D + E = (A * E - D ^ 2) / A := by
          field_simp [hApos.ne']
          ring
        rw [hrew, div_nonneg_iff] at hq
        rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hsq_bd : (∫ ω, Z ω ^ 3 ∂μ) ^ 2 ≤ (C * r ^ 3) ^ 2 := by
      have hpow6 : (C * r ^ 3) ^ 2 = (C * r ^ 2) * (C * r ^ 4) := by ring
      rw [hpow6]
      exact hcs.trans (mul_le_mul hm2 hm4 (integral_nonneg fun ω ↦ by positivity)
        (mul_nonneg (zero_le_one.trans hC) (sq_nonneg r)))
    exact le_of_sq_le_sq hsq_bd (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hr 3))
  | 4 =>
    simp only [min_self, Nat.sub_self, pow_zero, mul_one]
    exact hm4
  | k + 5 =>
    have hmin : min (k + 5) 4 = 4 := by omega
    rw [hmin, show k + 5 - 4 = k + 1 by omega]
    have hae : ∀ᵐ ω ∂μ, Z ω ^ (k + 5) ≤ B ^ (k + 1) * Z ω ^ 4 := by
      filter_upwards [hZ_nn, hZ_bd] with ω h0 hle
      rw [show k + 5 = (k + 1) + 4 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle (k + 1)) (pow_nonneg h0 4)
    have hmono := integral_mono_ae (hpow_int (k + 5)) ((hpow_int 4).const_mul (B ^ (k + 1))) hae
    rw [integral_const_mul] at hmono
    calc ∫ ω, Z ω ^ (k + 5) ∂μ
        ≤ B ^ (k + 1) * (C * r ^ 4) :=
          hmono.trans (mul_le_mul_of_nonneg_left hm4 (pow_nonneg hB _))
      _ = C * r ^ 4 * B ^ (k + 1) := by ring

/-- Moment bound for `Real.sqrt (X ^ 2 + Y ^ 2) ^ m` from individual second-moment, fourth-moment,
and uniform a.e. bounds on `X` and `Y`. -/
public theorem integral_sqrt_sq_add_sq_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {b B r C_v C_4 : ℝ}
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    (hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ b) (hY_bd : ∀ᵐ ω ∂μ, |Y ω| ≤ b)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hbB : 2 * b ^ 2 ≤ B ^ 2)
    (hm2X : ∫ ω, X ω ^ 2 ∂μ ≤ C_v * r ^ 2) (hm2Y : ∫ ω, Y ω ^ 2 ∂μ ≤ C_v * r ^ 2)
    (hm4X : ∫ ω, X ω ^ 4 ∂μ ≤ C_4 * r ^ 4) (hm4Y : ∫ ω, Y ω ^ 4 ∂μ ≤ C_4 * r ^ 4) (m : ℕ) :
    ∫ ω, Real.sqrt (X ω ^ 2 + Y ω ^ 2) ^ m ∂μ ≤
      max 1 (max (2 * C_v) (4 * C_4)) * r ^ min m 4 * B ^ (m - min m 4) := by
  set C : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set Z : Ω → ℝ := fun ω ↦ Real.sqrt (X ω ^ 2 + Y ω ^ 2)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCv : 2 * C_v ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4 : 4 * C_4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hZ_m : AEStronglyMeasurable Z μ :=
    ((hX_m.aemeasurable.pow_const 2).add (hY_m.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable
  have hZ_nn : 0 ≤ᵐ[μ] Z := ae_of_all μ fun ω ↦ Real.sqrt_nonneg _
  have hZ_bd : Z ≤ᵐ[μ] fun _ ↦ B := by
    filter_upwards [hX_bd, hY_bd] with ω hx hy
    have hx2 : X ω ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs (X ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : Y ω ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs (Y ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    calc Real.sqrt (X ω ^ 2 + Y ω ^ 2)
        ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = B := Real.sqrt_sq hB
  have hX_pow_int (f : Ω → ℝ) (hf_m : AEStronglyMeasurable f μ) (hf_bd : ∀ᵐ ω ∂μ, |f ω| ≤ b)
      (k : ℕ) : Integrable (fun ω ↦ f ω ^ k) μ := by
    refine Integrable.of_bound (hf_m.pow k) (b ^ k) ?_
    filter_upwards [hf_bd] with ω hf
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hf k
  have hZ_sq (ω : Ω) : Z ω ^ 2 = X ω ^ 2 + Y ω ^ 2 := Real.sq_sqrt (by positivity)
  have hZ_m2 : ∫ ω, Z ω ^ 2 ∂μ ≤ C * r ^ 2 := by
    simp_rw [hZ_sq]
    rw [integral_add (hX_pow_int X hX_m hX_bd 2) (hX_pow_int Y hY_m hY_bd 2)]
    calc (∫ ω, X ω ^ 2 ∂μ) + ∫ ω, Y ω ^ 2 ∂μ
        ≤ C_v * r ^ 2 + C_v * r ^ 2 := add_le_add hm2X hm2Y
      _ = (2 * C_v) * r ^ 2 := by ring
      _ ≤ C * r ^ 2 := mul_le_mul_of_nonneg_right hCv (sq_nonneg r)
  have hZ_m4 : ∫ ω, Z ω ^ 4 ∂μ ≤ C * r ^ 4 := by
    have hZ_4_int : Integrable (fun ω ↦ Z ω ^ 4) μ := by
      refine Integrable.of_bound (hZ_m.pow 4) (B ^ 4) ?_
      filter_upwards [hZ_nn, hZ_bd] with ω h0 hle
      rw [Real.norm_of_nonneg (pow_nonneg h0 4)]
      exact pow_le_pow_left₀ h0 hle 4
    have hX4_int := (hX_pow_int X hX_m hX_bd 4).const_mul 2
    have hY4_int := (hX_pow_int Y hY_m hY_bd 4).const_mul 2
    have hpt (ω : Ω) : Z ω ^ 4 ≤ 2 * X ω ^ 4 + 2 * Y ω ^ 4 := by
      rw [show Z ω ^ 4 = (Z ω ^ 2) ^ 2 by ring, hZ_sq]
      nlinarith [sq_nonneg (X ω ^ 2 - Y ω ^ 2)]
    have hle := integral_mono hZ_4_int (hX4_int.add hY4_int) hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add hX4_int hY4_int, integral_const_mul, integral_const_mul] at hle
    calc ∫ ω, Z ω ^ 4 ∂μ
        ≤ 2 * (C_4 * r ^ 4) + 2 * (C_4 * r ^ 4) := by linarith
      _ = (4 * C_4) * r ^ 4 := by ring
      _ ≤ C * r ^ 4 := mul_le_mul_of_nonneg_right hC4 (pow_nonneg hr 4)
  exact integral_pow_le_of_second_fourth_ae_bound hZ_m hZ_nn hZ_bd hC1 hr hB hZ_m2 hZ_m4 m

section ProductMoments

variable {ι : Type*} [Fintype ι] {α : ι → Type*}
  [∀ p, MeasurableSpace (α p)]

/-- Independent product factorization on `Measure.pi ν`: a finite product of measurable
integrable real-valued functions depending on pairwise disjoint coordinate supports `supp u`
is integrable and its expectation equals the product of the individual expectations. -/
public theorem integral_finset_prod_pi_of_disjoint_support {κ : Type*}
    (ν : (p : ι) → Measure (α p)) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset κ) (F : κ → ((p : ι) → α p) → ℝ) (supp : κ → Finset ι)
    (hF_m : ∀ u ∈ S, Measurable (F u))
    (hdep : ∀ u ∈ S, ∀ g₁ g₂, (∀ p ∈ supp u, g₁ p = g₂ p) → F u g₁ = F u g₂)
    (hsupp : Set.PairwiseDisjoint (S : Set κ) supp)
    (hF_int : ∀ u ∈ S, Integrable (F u) (Measure.pi ν)) :
    Integrable (fun g ↦ ∏ u ∈ S, F u g) (Measure.pi ν) ∧
    ∫ g, (∏ u ∈ S, F u g) ∂(Measure.pi ν) = ∏ u ∈ S, ∫ g, F u g ∂(Measure.pi ν) := by
  classical
  have hne : ∀ p, Nonempty (α p) := fun p ↦ by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : (Set.univ : Set (α p)) = ∅ := Set.univ_eq_empty_iff.mpr h
    have h1 := measure_univ (μ := ν p)
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  let g₀ : (p : ι) → α p := fun p ↦ Classical.arbitrary (α p)
  let extend (T : Finset ι) (v : (q : T) → α q.val) : (p : ι) → α p :=
    fun p ↦ if hp : p ∈ T then v ⟨p, hp⟩ else g₀ p
  have hextend_m (T : Finset ι) : Measurable (extend T) := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    dsimp only [extend]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hpi : iIndepFun (fun (p : ι) (g : (q : ι) → α q) ↦ g p) (Measure.pi ν) :=
    iIndepFun_pi (X := fun p (x : α p) ↦ x) fun _ ↦ aemeasurable_id
  induction S using Finset.induction_on with
  | empty =>
    simp [probReal_univ]
  | @insert a T haT ih =>
    have hT_m : ∀ u ∈ T, Measurable (F u) := fun u hu ↦ hF_m u (Finset.mem_insert_of_mem hu)
    have hT_dep : ∀ u ∈ T, ∀ g₁ g₂, (∀ p ∈ supp u, g₁ p = g₂ p) → F u g₁ = F u g₂ :=
      fun u hu ↦ hdep u (Finset.mem_insert_of_mem hu)
    have hT_supp : Set.PairwiseDisjoint (T : Set κ) supp :=
      hsupp.subset (Finset.subset_insert a T)
    have hT_int : ∀ u ∈ T, Integrable (F u) (Measure.pi ν) :=
      fun u hu ↦ hF_int u (Finset.mem_insert_of_mem hu)
    obtain ⟨hprod_int, hprod_eq⟩ := ih hT_m hT_dep hT_supp hT_int
    let Sa : Finset ι := supp a
    let ST : Finset ι := T.biUnion supp
    have hdisj : Disjoint Sa ST := by
      rw [Finset.disjoint_biUnion_right]
      intro u huT
      exact hsupp (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem huT)
        (fun h ↦ haT (h ▸ huT))
    have hind_fin := hpi.indepFun_finset Sa ST hdisj (fun p ↦ measurable_pi_apply p)
    let φa : ((q : Sa) → α q.val) → ℝ := fun v ↦ F a (extend Sa v)
    let φT : ((q : ST) → α q.val) → ℝ := fun v ↦ ∏ u ∈ T, F u (extend ST v)
    have hφa_m : Measurable φa := (hF_m a (Finset.mem_insert_self a T)).comp (hextend_m Sa)
    have hφT_m : Measurable φT :=
      Finset.measurable_prod T fun u hu ↦ (hT_m u hu).comp (hextend_m ST)
    have hind : IndepFun (F a) (fun g ↦ ∏ u ∈ T, F u g) (Measure.pi ν) := by
      refine (hind_fin.comp hφa_m hφT_m).congr (.of_forall fun g ↦ ?_) (.of_forall fun g ↦ ?_)
      · refine hdep a (Finset.mem_insert_self a T) _ _ fun p hp ↦ ?_
        have hpSa : p ∈ Sa := hp
        dsimp only [Function.comp_def, φa, extend]
        rw [dite_eq_left hpSa]
      · dsimp only [Function.comp_def, φT]
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        refine hT_dep u hu _ _ fun p hp ↦ ?_
        have hpST : p ∈ ST := Finset.mem_biUnion.mpr ⟨u, hu, hp⟩
        dsimp only [extend]
        rw [dite_eq_left hpST]
    have ha_int := hF_int a (Finset.mem_insert_self a T)
    have hfun_ins : (fun g ↦ ∏ u ∈ insert a T, F u g) =
        fun g ↦ F a g * ∏ u ∈ T, F u g :=
      funext fun g ↦ Finset.prod_insert haT
    rw [hfun_ins, Finset.prod_insert haT]
    refine ⟨hind.integrable_mul ha_int hprod_int, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral ha_int.aestronglyMeasurable
      hprod_int.aestronglyMeasurable, hprod_eq]

/-- Product-moment bound on `Measure.pi ν` for a list of factors `F b` whose canonical images
`G (canon b)` have pairwise disjoint coordinate supports, uniform a.e. bound `B`, second moment
`≤ C * r^2`, and fourth moment `≤ C * r^4` (`1 ≤ C`, `0 ≤ r`, `0 ≤ B`). -/
public theorem integral_list_prod_pi_le_of_canon_moments {β U : Type*} [DecidableEq U]
    (ν : (p : ι) → Measure (α p)) [∀ p, IsProbabilityMeasure (ν p)]
    (L : List β) (canon : β → U) (F : β → ((p : ι) → α p) → ℝ)
    (G : U → ((p : ι) → α p) → ℝ) (supp : U → Finset ι)
    (hFG : ∀ b ∈ L, ∀ g, F b g = G (canon b) g)
    (hG_m : ∀ u ∈ (L.map canon).toFinset, Measurable (G u))
    (hG_nn : ∀ u ∈ (L.map canon).toFinset, ∀ g, 0 ≤ G u g)
    (hG_dep : ∀ u ∈ (L.map canon).toFinset, ∀ g₁ g₂, (∀ p ∈ supp u, g₁ p = g₂ p) → G u g₁ = G u g₂)
    (hsupp : Set.PairwiseDisjoint ((L.map canon).toFinset : Set U) supp)
    {C r B : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hG_bd : ∀ u ∈ (L.map canon).toFinset, G u ≤ᵐ[Measure.pi ν] fun _ ↦ B)
    (hG_m2 : ∀ u ∈ (L.map canon).toFinset, ∫ g, G u g ^ 2 ∂(Measure.pi ν) ≤ C * r ^ 2)
    (hG_m4 : ∀ u ∈ (L.map canon).toFinset, ∫ g, G u g ^ 4 ∂(Measure.pi ν) ≤ C * r ^ 4) :
    let S : Finset U := (L.map canon).toFinset
    let mult (u : U) : ℕ := (L.map canon).count u
    ∫ g, (L.map fun b ↦ F b g).prod ∂(Measure.pi ν) ≤
      C ^ S.card * ∏ u ∈ S, (r ^ min (mult u) 4 * B ^ (mult u - min (mult u) 4)) := by
  set S : Finset U := (L.map canon).toFinset
  let mult (u : U) : ℕ := (L.map canon).count u
  have hprod_eq (g : (p : ι) → α p) :
      (L.map fun b ↦ F b g).prod = ∏ u ∈ S, G u g ^ mult u := by
    have h1 : (L.map fun b ↦ F b g).prod = ((L.map canon).map fun u ↦ G u g).prod := by
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun b hb ↦ hFG b hb g
    rw [h1]
    have hlist (M : List U) :
        (M.map fun u ↦ G u g).prod = ∏ u ∈ M.toFinset, G u g ^ M.count u := by
      induction M with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha, ih, ← Finset.mul_prod_erase _ _ ha,
            ← Finset.mul_prod_erase _ _ ha, List.count_cons_self, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hu).1)]
        · rw [Finset.prod_insert ha, ih, List.count_cons_self,
            List.count_eq_zero.mpr (by simpa using ha), zero_add, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          have hne : a ≠ u := fun h ↦ ha (h ▸ hu)
          rw [List.count_cons_of_ne hne]
    exact hlist (L.map canon)
  have hpow_int (u : U) (hu : u ∈ S) :
      Integrable (fun g ↦ G u g ^ mult u) (Measure.pi ν) := by
    refine Integrable.of_bound ((hG_m u hu).pow_const (mult u)).aestronglyMeasurable
      (B ^ mult u) ?_
    filter_upwards [hG_bd u hu] with g hg
    rw [Real.norm_of_nonneg (pow_nonneg (hG_nn u hu g) _)]
    exact pow_le_pow_left₀ (hG_nn u hu g) hg _
  have hfact := integral_finset_prod_pi_of_disjoint_support ν S
    (fun u g ↦ G u g ^ mult u) supp
    (fun u hu ↦ (hG_m u hu).pow_const (mult u))
    (fun u hu g₁ g₂ h12 ↦ by rw [hG_dep u hu g₁ g₂ h12])
    hsupp hpow_int
  simp_rw [hprod_eq]
  rw [hfact.2, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun u hu ↦ integral_nonneg fun g ↦ pow_nonneg (hG_nn u hu g) _)
    fun u hu ↦ ?_
  have h1 := integral_pow_le_of_second_fourth_ae_bound
    (hG_m u hu).aestronglyMeasurable (ae_of_all _ (hG_nn u hu)) (hG_bd u hu)
    hC hr hB (hG_m2 u hu) (hG_m4 u hu) (mult u)
  linarith [h1]

end ProductMoments

end

end PaperLib.Probability.RandomMatrixUniversality
