/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.GradedAlgebra.PositivePrefixSeries
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Multigraded Hilbert Series, Fröberg Bounds, and Weighted Polynomial Rings

This module defines the multigraded Hilbert series `GradedAlgebra.multiHilbertSeries` in
`MvPowerSeries ι ℤ` for `(ι →₀ ℕ)`-graded `k`-algebras and establishes:

* the single-relator termwise lower bound `[(1 - X^δ) H_𝒜]_+ ≤_term H_{𝒜 / (f)}`,
* the iterated minimal-discrepancy Fröberg lower bound
  `[H_𝒜 · ∏ (1 - X^{δ_ℓ})]_+ ⪯_min H_{𝒜 / I}`,
* the exact multigraded Hilbert series of a quotient by a homogeneous weakly regular sequence,
* the Hilbert series identity `H_{k[x_σ]} · ∏ (1 - X^{w(x)}) = 1` for weighted polynomial
  algebras with nonzero multidegree weights, and
* upward vanishing of quotient pieces when all variable weights are unit coordinate vectors.

## Main declarations

* `GradedAlgebra.multiHilbertSeries`, `GradedAlgebra.coeff_multiHilbertSeries`: multigraded
  Hilbert series `∑ α, dim_k (𝒜 α) · X^α` in `MvPowerSeries ι ℤ`.
* `GradedAlgebra.coeff_one_sub_monomial_mul_le_quotientPiece`,
  `GradedAlgebra.termwiseLE_posPrefix_quotient_span_singleton`: single-relator rank-nullity and
  termwise lower bounds.
* `GradedAlgebra.minDiscrepancyLE_posPrefix_quotient_ofList`,
  `GradedAlgebra.minDiscrepancyLE_posPrefix_quotient_span_range`: iterated minimal-discrepancy
  Fröberg lower bound for arbitrary multigraded quotients.
* `GradedAlgebra.multiHilbertSeries_quotient_span_singleton_of_isLeftRegular`,
  `GradedAlgebra.multiHilbertSeries_quotient_of_isWeaklyRegular`: exact Hilbert series for
  homogeneous weakly regular sequences.
* `GradedAlgebra.finite_weight_eq_of_ne_zero`,
  `GradedAlgebra.moduleFinite_weightedHomogeneousSubmodule_of_ne_zero`,
  `GradedAlgebra.finrank_weightedHomogeneousSubmodule`,
  `GradedAlgebra.multiHilbertSeries_weighted_mul_prod`,
  `GradedAlgebra.quotientPiece_eq_bot_of_le_of_weights_single`: weighted polynomial ring graded
  dimensions, Hilbert series identity, and upward vanishing.

## References

* Ralf Fröberg, *Hilbert series of generic ideals in products of projective spaces*,
  arXiv:2102.11516 (2021) (source licensed under CC BY 4.0).
-/

public section

open DirectSum Finset MvPowerSeries TauCeti.GradedAlgebra

namespace GradedAlgebra

/-! ### 1. Multigraded Hilbert series -/

section MultiHilbertDef

variable {ι : Type*} (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
  (𝒜 : (ι →₀ ℕ) → Submodule k A)

/-- The integer-coefficient multigraded Hilbert series `∑ α, dim_k (𝒜 α) · X^α` in
`MvPowerSeries ι ℤ` of an `(ι →₀ ℕ)`-graded `k`-algebra `𝒜`. -/
noncomputable def multiHilbertSeries : MvPowerSeries ι ℤ :=
  fun α ↦ (Module.finrank k (𝒜 α) : ℤ)

/-- Unfolding identity for `GradedAlgebra.multiHilbertSeries`. -/
theorem multiHilbertSeries_def :
    multiHilbertSeries k 𝒜 = fun α ↦ (Module.finrank k (𝒜 α) : ℤ) := (rfl)

@[simp]
theorem coeff_multiHilbertSeries (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α (multiHilbertSeries k 𝒜) = (Module.finrank k (𝒜 α) : ℤ) := (rfl)

/-- Every coefficient of a multigraded Hilbert series is nonnegative. -/
theorem coeff_multiHilbertSeries_nonneg (α : ι →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (multiHilbertSeries k 𝒜) :=
  Nat.cast_nonneg _

end MultiHilbertDef

/-! ### 2. Single-relator bound and iterated minimal-discrepancy Fröberg bound -/

section SingleRelator

variable {ι k A : Type*} [DecidableEq ι] [Field k] [CommRing A] [Algebra k A]
  (𝒜 : (ι →₀ ℕ) → Submodule k A) [GradedAlgebra 𝒜]

private theorem bijective_submoduleMap_span_singleton_of_not_le {f : A} {δ α : ι →₀ ℕ}
    (hf : f ∈ 𝒜 δ) (hδα : ¬δ ≤ α) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.submoduleMap (𝒜 α)) := by
  refine ⟨?_, LinearMap.submoduleMap_surjective _ _⟩
  intro x y hxy
  have hxyI : (x : A) - y ∈ Ideal.span {f} :=
    Ideal.Quotient.eq.1 (congrArg Subtype.val hxy)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hxyI
  apply Subtype.ext
  apply sub_eq_zero.1
  have hproj := DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 (b := a) hf hδα
  rw [← GradedAlgebra.proj_apply, ← ha, map_sub] at hproj
  simpa only [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 x.property,
    DirectSum.decompose_of_mem_same 𝒜 y.property] using hproj

/-- Single-relator rank-nullity lower bound at each multidegree `α`: for `f ∈ 𝒜 δ`,
`dim_k (𝒜 / (f))_α ≥ coeff_α ((1 - X^δ) * H_𝒜)`. -/
theorem coeff_one_sub_monomial_mul_le_quotientPiece [∀ α, Module.Finite k (𝒜 α)]
    {f : A} {δ : ι →₀ ℕ} (hf : f ∈ 𝒜 δ) (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α ((1 - MvPowerSeries.monomial δ (1 : ℤ)) * multiHilbertSeries k 𝒜) ≤
      MvPowerSeries.coeff α (multiHilbertSeries k (quotientPiece 𝒜 (Ideal.span {f}))) := by
  classical
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul]
  simp only [coeff_multiHilbertSeries, one_mul]
  split_ifs with hδα
  · rw [quotientPiece_def]
    have hadd : δ + (α - δ) = α := add_tsub_cancel_of_le hδα
    let μ : 𝒜 (α - δ) →ₗ[k] 𝒜 α :=
      ((LinearMap.mulLeft k f).domRestrict (𝒜 (α - δ))).codRestrict (𝒜 α)
        (fun ⟨y, hy⟩ ↦ by change f * y ∈ 𝒜 α; rw [← hadd]; exact SetLike.mul_mem_graded hf hy)
    let q := (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.submoduleMap (𝒜 α)
    have hq_surj : Function.Surjective q := LinearMap.submoduleMap_surjective _ _
    have hker_le : LinearMap.ker q ≤ LinearMap.range μ := by
      rintro ⟨x, hx⟩ hxker
      have hxI : x ∈ Ideal.span {f} :=
        Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val (LinearMap.mem_ker.1 hxker))
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hxI
      refine ⟨⟨(DirectSum.decompose 𝒜 a (α - δ) : A), (DirectSum.decompose 𝒜 a (α -
        δ)).property⟩, ?_⟩
      apply Subtype.ext
      change f * (DirectSum.decompose 𝒜 a (α - δ) : A) = x
      have hproj := DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (b := a) hf hδα
      rw [← hproj, ← ha, DirectSum.decompose_of_mem_same 𝒜 hx]
    have h1 : Module.finrank k (LinearMap.range q) + Module.finrank k (LinearMap.ker q) =
        Module.finrank k (𝒜 α) := LinearMap.finrank_range_add_finrank_ker q
    have hq_range : Module.finrank k (LinearMap.range q) =
        Module.finrank k ((𝒜 α).map (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap) := by
      rw [LinearMap.range_eq_top.2 hq_surj, finrank_top]
    have h2 : Module.finrank k (LinearMap.ker q) ≤ Module.finrank k (LinearMap.range μ) :=
      Submodule.finrank_mono hker_le
    have h3 : Module.finrank k (LinearMap.range μ) ≤ Module.finrank k (𝒜 (α - δ)) :=
      LinearMap.finrank_range_le μ
    omega
  · simp only [sub_zero]
    rw [quotientPiece_def]
    have heq := (LinearEquiv.ofBijective _
      (bijective_submoduleMap_span_singleton_of_not_le 𝒜 hf hδα)).finrank_eq.symm
    omega

/-- **Single-relator termwise lower bound**: for any `(ι →₀ ℕ)`-graded `k`-algebra `𝒜` with
finite-dimensional graded pieces and any `f ∈ 𝒜 δ`,
`[(1 - X^δ) H_𝒜]_+ ≤_term H_{𝒜 / (f)}`. -/
theorem termwiseLE_posPrefix_quotient_span_singleton [∀ α, Module.Finite k (𝒜 α)]
    {f : A} {δ : ι →₀ ℕ} (hf : f ∈ 𝒜 δ) :
    TermwiseLE (posPrefix ((1 - MvPowerSeries.monomial δ (1 : ℤ)) * multiHilbertSeries k 𝒜))
      (multiHilbertSeries k (quotientPiece 𝒜 (Ideal.span {f}))) := by
  rw [termwiseLE_iff]
  intro α
  by_cases h : α ∈ posPrefixSupport
      ((1 - MvPowerSeries.monomial δ (1 : ℤ)) * multiHilbertSeries k 𝒜)
  · rw [coeff_posPrefix_of_mem h]
    exact coeff_one_sub_monomial_mul_le_quotientPiece 𝒜 hf α
  · rw [coeff_posPrefix_of_notMem h]
    exact coeff_multiHilbertSeries_nonneg k _ α

private theorem isHomogeneous_ofList_multi {fs : List (A × (ι →₀ ℕ))}
    (hhom : ∀ p ∈ fs, p.1 ∈ 𝒜 p.2) :
    (Ideal.ofList (fs.map Prod.fst)).IsHomogeneous 𝒜 := by
  apply Ideal.homogeneous_span
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact ⟨q.2, hhom q hq⟩

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
private theorem finrank_quotientPiece_quotientPiece (I : Ideal A) (f : A) (α : ι →₀ ℕ) :
    Module.finrank k
        (quotientPiece (quotientPiece 𝒜 I) (Ideal.span {Ideal.Quotient.mk I f}) α) =
      Module.finrank k (quotientPiece 𝒜 (I ⊔ Ideal.span {f}) α) := by
  have hmap := map_quotientPiece_quotientPiece 𝒜 I (Ideal.span {f}) α
  let e := (DoubleQuot.quotQuotEquivQuotSupₐ k I (Ideal.span {f})).toLinearEquiv
  have hdim := (e.finrank_map_eq _).symm.trans (congrArg
    (fun q : Submodule k (A ⧸ (I ⊔ Ideal.span {f})) ↦ Module.finrank k q) hmap)
  rw [Ideal.map_span, Set.image_singleton] at hdim
  exact hdim

/-- **Iterated minimal-discrepancy Fröberg lower bound**: for any `(ι →₀ ℕ)`-graded `k`-algebra `𝒜`
with finite-dimensional graded pieces and any list of homogeneous elements `fs` with degrees,
`[H_𝒜 · ∏ (1 - X^{δ_ℓ})]_+ ⪯_min H_{𝒜 / I}`. -/
theorem minDiscrepancyLE_posPrefix_quotient_ofList [∀ α, Module.Finite k (𝒜 α)]
    (fs : List (A × (ι →₀ ℕ))) (hhom : ∀ p ∈ fs, p.1 ∈ 𝒜 p.2) :
    MinDiscrepancyLE
      (posPrefix (multiHilbertSeries k 𝒜 *
        (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries ι ℤ)).prod))
      (multiHilbertSeries k (quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)))) := by
  induction fs using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, mul_one, Ideal.ofList_nil]
    have hbot : multiHilbertSeries k (quotientPiece 𝒜 ⊥) = multiHilbertSeries k 𝒜 := by
      ext α
      simp [finrank_quotientPiece_bot]
    rw [hbot, minDiscrepancyLE_iff]
    intro α _
    by_cases h : α ∈ posPrefixSupport (multiHilbertSeries k 𝒜)
    · rw [coeff_posPrefix_of_mem h]
    · rw [coeff_posPrefix_of_notMem h]
      exact coeff_multiHilbertSeries_nonneg k 𝒜 α
  | append_singleton fs p ih =>
    have hhomfs : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2 := fun q hq ↦ hhom q (List.mem_append_left _ hq)
    have hp : p.1 ∈ 𝒜 p.2 := hhom p (List.mem_append_right _ (by simp))
    let I := Ideal.ofList (fs.map Prod.fst)
    let _ : GradedAlgebra (quotientPiece 𝒜 I) :=
      gradedAlgebraQuotientPiece 𝒜 I (isHomogeneous_ofList_multi 𝒜 hhomfs)
    have hp' : Ideal.Quotient.mk I p.1 ∈ quotientPiece 𝒜 I p.2 := mk_mem_quotientPiece 𝒜 I hp
    have hstep := coeff_one_sub_monomial_mul_le_quotientPiece (quotientPiece 𝒜 I) hp'
    have hquot_eq :
        multiHilbertSeries k
          (quotientPiece (quotientPiece 𝒜 I) (Ideal.span {Ideal.Quotient.mk I p.1})) =
        multiHilbertSeries k (quotientPiece 𝒜 (I ⊔ Ideal.span {p.1})) := by
      ext α
      simp only [coeff_multiHilbertSeries]
      exact congrArg (Nat.cast : ℕ → ℤ) (finrank_quotientPiece_quotientPiece 𝒜 I p.1 α)
    rw [hquot_eq] at hstep
    have hmin := minDiscrepancyLE_posPrefix_one_sub_monomial_mul p.2 (ih hhomfs)
      (coeff_multiHilbertSeries_nonneg k _) hstep
    rw [posPrefix_one_sub_monomial_mul_posPrefix] at hmin
    rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton,
      Ideal.ofList_append, Ideal.ofList_singleton, List.prod_append, List.prod_singleton]
    convert hmin using 2
    ring

/-- Fin-indexed version of the iterated minimal-discrepancy Fröberg lower bound. -/
theorem minDiscrepancyLE_posPrefix_quotient_span_range [∀ α, Module.Finite k (𝒜 α)]
    {r : ℕ} {d : Fin r → (ι →₀ ℕ)} {f : Fin r → A} (hf : ∀ l, f l ∈ 𝒜 (d l)) :
    MinDiscrepancyLE
      (posPrefix (multiHilbertSeries k 𝒜 *
        ∏ l : Fin r, (1 - MvPowerSeries.monomial (d l) (1 : ℤ) : MvPowerSeries ι ℤ)))
      (multiHilbertSeries k (quotientPiece 𝒜 (Ideal.span (Set.range f)))) := by
  let fs : List (A × (ι →₀ ℕ)) := List.ofFn fun l ↦ (f l, d l)
  have hhom : ∀ p ∈ fs, p.1 ∈ 𝒜 p.2 := by
    intro p hp
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    exact hf l
  have hI : Ideal.ofList (fs.map Prod.fst) = Ideal.span (Set.range f) := by
    rw [Ideal.ofList]
    congr 1
    ext x
    simp [fs, Set.mem_range]
  have hprod :
      (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries ι ℤ)).prod =
      ∏ l : Fin r, (1 - MvPowerSeries.monomial (d l) (1 : ℤ) : MvPowerSeries ι ℤ) := by
    rw [List.map_ofFn, Function.comp_def, Fin.prod_ofFn]
  rw [← hI, ← hprod]
  exact minDiscrepancyLE_posPrefix_quotient_ofList 𝒜 fs hhom

/-! ### 3. Multigraded regular-sequence Hilbert series -/

/-- Exact multigraded Hilbert series of a quotient by a single homogeneous non-zero-divisor. -/
theorem multiHilbertSeries_quotient_span_singleton_of_isLeftRegular
    [∀ α, Module.Finite k (𝒜 α)] {f : A} {δ : ι →₀ ℕ} (hf : f ∈ 𝒜 δ)
    (hreg : IsLeftRegular f) :
    multiHilbertSeries k (quotientPiece 𝒜 (Ideal.span {f})) =
      multiHilbertSeries k 𝒜 * (1 - MvPowerSeries.monomial δ (1 : ℤ)) := by
  classical
  ext α
  rw [mul_sub, mul_one, map_sub, mul_comm (multiHilbertSeries k 𝒜),
    MvPowerSeries.coeff_monomial_mul]
  simp only [coeff_multiHilbertSeries, one_mul]
  split_ifs with hδα
  · rw [quotientPiece_def]
    have hadd : δ + (α - δ) = α := add_tsub_cancel_of_le hδα
    let μ : 𝒜 (α - δ) →ₗ[k] 𝒜 α :=
      ((LinearMap.mulLeft k f).domRestrict (𝒜 (α - δ))).codRestrict (𝒜 α)
        (fun ⟨y, hy⟩ ↦ by change f * y ∈ 𝒜 α; rw [← hadd]; exact SetLike.mul_mem_graded hf hy)
    let q := (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.submoduleMap (𝒜 α)
    have hμ : Function.Injective μ := fun x y h ↦ Subtype.ext (hreg (congrArg Subtype.val h))
    have hq : Function.Surjective q := LinearMap.submoduleMap_surjective _ _
    have hex : Function.Exact μ q := by
      intro x
      constructor
      · intro hx
        have hxI : (x : A) ∈ Ideal.span {f} :=
          Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val hx)
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hxI
        have ha𝒜 : a ∈ 𝒜 (α - δ) := by
          have hk (γ : ι →₀ ℕ) (hγ : γ ≠ α - δ) : DirectSum.decompose 𝒜 a γ = 0 := Subtype.ext <| by
            have hne : δ + γ ≠ α := fun heq ↦ hγ <| by
              rw [← heq, add_tsub_cancel_left]
            rw [ZeroMemClass.coe_zero, ← hreg.mul_left_eq_zero_iff]
            have h1 := DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (b := a) hf
              (le_self_add (a := δ) (b := γ))
            rw [add_tsub_cancel_left] at h1
            rw [← h1, ← ha, DirectSum.decompose_of_mem_ne 𝒜 x.property hne.symm]
          have ha_eq : DirectSum.decompose 𝒜 a =
              DirectSum.of (fun i ↦ 𝒜 i) (α - δ) (DirectSum.decompose 𝒜 a (α - δ)) := by
            ext γ : 1
            by_cases hγ : γ = α - δ
            · subst hγ; rw [DirectSum.of_eq_same]
            · rw [hk γ hγ, DirectSum.of_eq_of_ne _ _ _ hγ]
          rw [← (DirectSum.decompose 𝒜).symm_apply_apply a, ha_eq, DirectSum.decompose_symm_of]
          exact (DirectSum.decompose 𝒜 a (α - δ)).property
        exact ⟨⟨a, ha𝒜⟩, Subtype.ext ha.symm⟩
      · rintro ⟨a, rfl⟩
        apply Subtype.ext
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨a, rfl⟩)
    have hdim := hex.finrank_eq_add hμ hq
    omega
  · simp only [sub_zero]
    rw [quotientPiece_def]
    exact congrArg (Nat.cast : ℕ → ℤ)
      (LinearEquiv.ofBijective _
        (bijective_submoduleMap_span_singleton_of_not_le 𝒜 hf hδα)).finrank_eq.symm

/-- **Multigraded regular-sequence Hilbert series**: quotienting an `(ι →₀ ℕ)`-graded `k`-algebra
with finite-dimensional graded pieces by a homogeneous weakly regular sequence multiplies its
multigraded Hilbert series by `∏ (1 - X^{δ_ℓ})`. -/
theorem multiHilbertSeries_quotient_of_isWeaklyRegular [∀ α, Module.Finite k (𝒜 α)]
    (fs : List (A × (ι →₀ ℕ))) (hhom : ∀ p ∈ fs, p.1 ∈ 𝒜 p.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst)) :
    multiHilbertSeries k (quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst))) =
      multiHilbertSeries k 𝒜 *
        (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries ι ℤ)).prod := by
  induction fs using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, mul_one, Ideal.ofList_nil]
    ext α
    simp [finrank_quotientPiece_bot]
  | append_singleton fs p ih =>
    have hhomfs : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2 := fun q hq ↦ hhom q (List.mem_append_left _ hq)
    have hp : p.1 ∈ 𝒜 p.2 := hhom p (List.mem_append_right _ (by simp))
    rw [List.map_append, List.map_singleton] at hreg
    let I := Ideal.ofList (fs.map Prod.fst)
    have hleft : IsLeftRegular (Ideal.Quotient.mk I p.1) := hreg.isLeftRegular_mk_ofList
    let _ : GradedAlgebra (quotientPiece 𝒜 I) :=
      gradedAlgebraQuotientPiece 𝒜 I (isHomogeneous_ofList_multi 𝒜 hhomfs)
    have hp' := mk_mem_quotientPiece 𝒜 I hp
    have hstep := multiHilbertSeries_quotient_span_singleton_of_isLeftRegular
      (quotientPiece 𝒜 I) hp' hleft
    have hquot_eq :
        multiHilbertSeries k
          (quotientPiece (quotientPiece 𝒜 I) (Ideal.span {Ideal.Quotient.mk I p.1})) =
        multiHilbertSeries k (quotientPiece 𝒜 (I ⊔ Ideal.span {p.1})) := by
      ext α
      simp only [coeff_multiHilbertSeries]
      exact congrArg (Nat.cast : ℕ → ℤ) (finrank_quotientPiece_quotientPiece 𝒜 I p.1 α)
    rw [hquot_eq] at hstep
    rw [List.map_append, List.map_singleton, Ideal.ofList_append, Ideal.ofList_singleton,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ← mul_assoc]
    exact hstep.trans (congrArg (· * (1 - MvPowerSeries.monomial p.2 (1 : ℤ)))
      (ih hhomfs ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).1 hreg).1))

end SingleRelator

/-! ### 4. Weighted polynomial algebras and upward vanishing -/

section WeightedPolynomial

variable {ι σ k : Type*} [Field k]

/-- For nonzero multidegree weights `w : σ → (ι →₀ ℕ)` on finitely many variables `σ`, every
weighted homogeneous piece of `MvPolynomial σ k` has finitely many exponent vectors. -/
theorem finite_weight_eq_of_ne_zero [Finite σ] {w : σ → (ι →₀ ℕ)} (hw : ∀ x, w x ≠ 0)
    (α : ι →₀ ℕ) :
    Set.Finite {e : σ →₀ ℕ | Finsupp.weight w e = α} := by
  classical
  have _ : Fintype σ := Fintype.ofFinite σ
  let bound : ℕ := α.sum fun _ n ↦ n
  refine Set.Finite.subset (s := {e : σ →₀ ℕ | ∀ x : σ, e x ≤ bound}) ?_ fun e he ↦ ?_
  · let emb : {e : σ →₀ ℕ | ∀ x : σ, e x ≤ bound} ↪ (σ → Fin (bound + 1)) :=
      ⟨fun e x ↦ ⟨e.val x, Nat.lt_succ_of_le (e.property x)⟩, fun e₁ e₂ h ↦ Subtype.ext <| by
        ext x
        exact congrArg Fin.val (congrFun h x)⟩
    exact Finite.of_injective emb emb.injective
  · intro x
    have hxne : w x ≠ 0 := hw x
    obtain ⟨i, hi⟩ : ∃ i, w x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hxne (Finsupp.ext hall)
    have hle : e x * w x i ≤ α i := by
      have h1 : (Finsupp.weight w e) i = α i := congrArg (fun f : ι →₀ ℕ ↦ f i) he
      have hsum : (∑ y : σ, e y • w y) i = ∑ y : σ, e y * w y i := by
        simp [← FunLike.evalAddMonoidHom_apply, map_sum]
      rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), hsum]
      exact Finset.single_le_sum (f := fun y ↦ e y * w y i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ x)
    have hαi : α i ≤ bound := by
      by_cases hmem : i ∈ α.support
      · exact Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hmem
      · rw [Finsupp.notMem_support_iff.1 hmem]
        exact Nat.zero_le _
    have hpos : 1 ≤ w x i := Nat.pos_of_ne_zero hi
    calc e x = e x * 1 := (mul_one _).symm
      _ ≤ e x * w x i := Nat.mul_le_mul_left _ hpos
      _ ≤ α i := hle
      _ ≤ bound := hαi

/-- Every weighted homogeneous piece of `MvPolynomial σ k` with finitely many variables and
nonzero multidegree weights is finite-dimensional over `k`. -/
theorem moduleFinite_weightedHomogeneousSubmodule_of_ne_zero [Finite σ] {w : σ → (ι →₀ ℕ)}
    (hw : ∀ x, w x ≠ 0) (α : ι →₀ ℕ) :
    Module.Finite k (MvPolynomial.weightedHomogeneousSubmodule k w α) := by
  classical
  have hfin := finite_weight_eq_of_ne_zero hw α
  have _ : Fintype {e : σ →₀ ℕ // Finsupp.weight w e = α} := hfin.fintype
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp _).symm

/-- Dimension of a weighted homogeneous piece equals the cardinality of the exponent vectors
of that weight. -/
theorem finrank_weightedHomogeneousSubmodule (w : σ → (ι →₀ ℕ)) (α : ι →₀ ℕ) :
    Module.finrank k (MvPolynomial.weightedHomogeneousSubmodule k w α) =
      Nat.card {e : σ →₀ ℕ // Finsupp.weight w e = α} := by
  classical
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq,
    Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne)]
  rfl

/-- **Weighted polynomial Hilbert series identity**: for a finite variable set `σ` and nonzero
multidegree weights `w : σ → (ι →₀ ℕ)`,
`H_{k[x_σ]}(X) · ∏_{x ∈ σ} (1 - X^{w(x)}) = 1`. -/
theorem multiHilbertSeries_weighted_mul_prod [Fintype σ] {w : σ → (ι →₀ ℕ)}
    (hw : ∀ x, w x ≠ 0) :
    multiHilbertSeries k (MvPolynomial.weightedHomogeneousSubmodule k w) *
        ∏ x : σ, (1 - MvPowerSeries.monomial (w x) (1 : ℤ) : MvPowerSeries ι ℤ) = 1 := by
  classical
  let _ : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule k w) :=
    MvPolynomial.weightedGradedAlgebra k w
  have _ : ∀ α, Module.Finite k (MvPolynomial.weightedHomogeneousSubmodule k w α) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero hw
  let l : List σ := Finset.univ.toList
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k)
      (l.map (MvPolynomial.X (R := k))) :=
    MvPolynomial.isWeaklyRegular_map_X l (Finset.nodup_toList Finset.univ)
  let fs : List (MvPolynomial σ k × (ι →₀ ℕ)) := l.map fun x ↦ (MvPolynomial.X x, w x)
  have hmap_fst : fs.map Prod.fst = l.map (MvPolynomial.X (R := k)) := by simp [fs]
  have hhom : ∀ p ∈ fs, p.1 ∈ MvPolynomial.weightedHomogeneousSubmodule k w p.2 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp
    exact MvPolynomial.isWeightedHomogeneous_X k w x
  have hmain := multiHilbertSeries_quotient_of_isWeaklyRegular
    (MvPolynomial.weightedHomogeneousSubmodule k w) fs hhom (by rwa [hmap_fst])
  have hprod_eq :
      (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries ι ℤ)).prod =
      ∏ x : σ, (1 - MvPowerSeries.monomial (w x) (1 : ℤ) : MvPowerSeries ι ℤ) := by
    rw [List.map_map]
    exact Finset.prod_map_toList Finset.univ
      (fun x ↦ (1 - MvPowerSeries.monomial (w x) (1 : ℤ) : MvPowerSeries ι ℤ))
  rw [hprod_eq] at hmain
  rw [← hmain]
  let ev0 : MvPolynomial σ k →ₐ[k] k := MvPolynomial.aeval (fun _ : σ ↦ (0 : k))
  have hev0_eq : ∀ p : MvPolynomial σ k, ev0 p = MvPolynomial.constantCoeff p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => simp [ev0]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p x hp => simp [ev0, map_mul]
  have hI_eq : Ideal.ofList (fs.map Prod.fst) = RingHom.ker (ev0 : MvPolynomial σ k →+* k) := by
    rw [hmap_fst, Ideal.ofList]
    have hset : (MvPolynomial.X (R := k)) '' (Set.univ : Set σ) =
        {p | p ∈ l.map (MvPolynomial.X (R := k))} := by
      ext p; simp [l]
    rw [← hset]
    ext p
    rw [MvPolynomial.mem_ideal_span_X_image, RingHom.mem_ker,
      RingHom.coe_coe, hev0_eq, MvPolynomial.constantCoeff_eq]
    constructor
    · intro hp
      by_contra h0
      obtain ⟨i, _, hi⟩ := hp 0 (MvPolynomial.mem_support_iff.2 h0)
      exact hi rfl
    · intro hp m hm
      by_contra hall
      push Not at hall
      have hm0 : m = 0 := Finsupp.ext fun i ↦ hall i (Set.mem_univ i)
      exact MvPolynomial.mem_support_iff.1 hm (hm0 ▸ hp)
  ext α
  rw [coeff_multiHilbertSeries, MvPowerSeries.coeff_one]
  have hquot_dim : Module.finrank k
      (quotientPiece (MvPolynomial.weightedHomogeneousSubmodule k w)
        (Ideal.ofList (fs.map Prod.fst)) α) = if α = 0 then 1 else 0 := by
    rw [hI_eq, quotientPiece_def]
    have hev0_surj : Function.Surjective ev0 := fun c ↦ ⟨MvPolynomial.C c, by simp [ev0]⟩
    let e := (Ideal.quotientKerAlgEquivOfSurjective hev0_surj).toLinearEquiv
    have hcomp :
        e.toLinearMap ∘ₗ
          (Ideal.Quotient.mkₐ k (RingHom.ker (ev0 : MvPolynomial σ k →+* k))).toLinearMap =
        ev0.toLinearMap :=
      LinearMap.ext fun p ↦ Ideal.quotientKerAlgEquivOfSurjective_mk hev0_surj p
    have hdim : Module.finrank k ((MvPolynomial.weightedHomogeneousSubmodule k w α).map
        (Ideal.Quotient.mkₐ k (RingHom.ker (ev0 : MvPolynomial σ k →+* k))).toLinearMap) =
        Module.finrank k ((MvPolynomial.weightedHomogeneousSubmodule k w α).map
          ev0.toLinearMap) := by
      rw [← hcomp, Submodule.map_comp, e.finrank_map_eq]
    rw [hdim]
    split_ifs with hα0
    · subst hα0
      have htop : (MvPolynomial.weightedHomogeneousSubmodule k w 0).map ev0.toLinearMap = ⊤ := by
        rw [eq_top_iff]
        intro c _
        exact ⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C w c, by simp [ev0]⟩
      rw [htop, finrank_top, Module.finrank_self]
    · have hbot : (MvPolynomial.weightedHomogeneousSubmodule k w α).map ev0.toLinearMap = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro _ ⟨p, hp, rfl⟩
        change ev0 p = 0
        rw [hev0_eq, MvPolynomial.constantCoeff_eq]
        by_contra hc
        have := hp hc
        rw [map_zero] at this
        exact hα0 this.symm
      rw [hbot, finrank_bot]
  rw [hquot_dim]
  split_ifs <;> simp

/-- Upward vanishing for weighted polynomial quotients whose variables all have unit coordinate
weights (for example, coordinate rings of products of projective spaces): if the degree-`α` piece
of `k[x_σ] ⧸ I` vanishes and `α ≤ β`, then the degree-`β` piece also vanishes. -/
theorem quotientPiece_eq_bot_of_le_of_weights_single {w : σ → (ι →₀ ℕ)}
    (hw : ∀ x : σ, ∃ i : ι, w x = Finsupp.single i 1)
    {I : Ideal (MvPolynomial σ k)}
    {α β : ι →₀ ℕ} (hα : quotientPiece (MvPolynomial.weightedHomogeneousSubmodule k w) I α = ⊥)
    (hαβ : α ≤ β) :
    quotientPiece (MvPolynomial.weightedHomogeneousSubmodule k w) I β = ⊥ := by
  classical
  have hsplit : ∀ (e : σ →₀ ℕ) (γ : ι →₀ ℕ), γ ≤ Finsupp.weight w e →
      ∃ e₁ ≤ e, Finsupp.weight w e₁ = γ := by
    intro e
    induction e using Finsupp.induction_linear with
    | zero =>
      intro γ hγ
      rw [map_zero] at hγ
      exact ⟨0, le_rfl, (le_bot_iff.1 hγ).symm⟩
    | single x n =>
      intro γ hγ
      obtain ⟨i, hi⟩ := hw x
      have hwx : Finsupp.weight w (Finsupp.single x n) = Finsupp.single i n := by
        simp [Finsupp.weight_apply, hi]
      rw [hwx] at hγ
      have hγ_le_n : γ i ≤ n := by simpa using hγ i
      have hγ_eq : γ = Finsupp.single i (γ i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · have hj : γ j ≤ (Finsupp.single i n) j := hγ j
          rw [Finsupp.single_eq_of_ne hji] at hj ⊢
          exact Nat.eq_zero_of_le_zero hj
      refine ⟨Finsupp.single x (γ i), Finsupp.single_mono hγ_le_n, ?_⟩
      simp [Finsupp.weight_apply, hi, ← hγ_eq]
    | add e₁ e₂ ih₁ ih₂ =>
      intro γ hγ
      rw [map_add] at hγ
      let γ₁ : ι →₀ ℕ := γ ⊓ Finsupp.weight w e₁
      let γ₂ : ι →₀ ℕ := γ - γ₁
      have hγ1_le : γ₁ ≤ Finsupp.weight w e₁ := inf_le_right
      have hγ1_le_γ : γ₁ ≤ γ := inf_le_left
      have hγ2_le : γ₂ ≤ Finsupp.weight w e₂ := by
        intro i
        have h1 : γ i ≤ Finsupp.weight w e₁ i + Finsupp.weight w e₂ i := hγ i
        change γ i - min (γ i) (Finsupp.weight w e₁ i) ≤ Finsupp.weight w e₂ i
        omega
      obtain ⟨a₁, ha₁_le, ha₁_w⟩ := ih₁ γ₁ hγ1_le
      obtain ⟨a₂, ha₂_le, ha₂_w⟩ := ih₂ γ₂ hγ2_le
      refine ⟨a₁ + a₂, add_le_add ha₁_le ha₂_le, ?_⟩
      rw [map_add, ha₁_w, ha₂_w, add_tsub_cancel_of_le hγ1_le_γ]
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ _).1 hy
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hwe : Finsupp.weight w e = β := hp (MvPolynomial.mem_support_iff.1 he)
  obtain ⟨e₁, he₁_le, he₁_w⟩ := hsplit e α (hwe ▸ hαβ)
  have hmul : MvPolynomial.monomial e (p.coeff e) =
      MvPolynomial.monomial e₁ (p.coeff e) * MvPolynomial.monomial (e - e₁) 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one, add_tsub_cancel_of_le he₁_le]
  rw [hmul, map_mul]
  have hm1 : Ideal.Quotient.mk I (MvPolynomial.monomial e₁ (p.coeff e)) ∈
      quotientPiece (MvPolynomial.weightedHomogeneousSubmodule k w) I α :=
    mk_mem_quotientPiece _ I (MvPolynomial.isWeightedHomogeneous_monomial w e₁ (p.coeff e) he₁_w)
  rw [hα, Submodule.mem_bot] at hm1
  rw [hm1, zero_mul]

end WeightedPolynomial

/-! ### 5. Concrete witness -/

/-- Witness: for `ℚ[x, y]` with bigrading `deg(x) = (1, 0)` and `deg(y) = (0, 1)`, the multigraded
Hilbert series satisfies `H_{ℚ[x, y]} · (1 - u)(1 - v) = 1`. -/
theorem multiHilbertSeries_weighted_witness_fin_two :
    let w : Fin 2 → (Fin 2 →₀ ℕ) := fun i ↦ Finsupp.single i 1
    multiHilbertSeries ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w) *
        ∏ i : Fin 2, (1 - MvPowerSeries.monomial (w i) (1 : ℤ) : MvPowerSeries (Fin 2) ℤ) = 1 :=
  multiHilbertSeries_weighted_mul_prod (k := ℚ) fun _ ↦ Finsupp.single_ne_zero.2 Nat.one_ne_zero

end GradedAlgebra
