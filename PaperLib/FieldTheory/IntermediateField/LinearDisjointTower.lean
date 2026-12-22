/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint

/-!
# Tower Linear Disjointness and Primitive Sum Generation

This module proves Jacobson's tower characterization of linear disjointness for intermediate
fields and sharp primitive-sum generation over infinite fields unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Jacobson's tower lemma
   (`IntermediateField.linearDisjoint_iff_linearDisjoint_extendScalars`)**:
   For an extension $E / F$, intermediate fields $E_1, E_2$ of $E / F$, and an intermediate field
   $K_1 \le E_1$, the extensions $E_1$ and $E_2$ are linearly disjoint over $F$ if and only if
   $K_1$ and $E_2$ are linearly disjoint over $F$ and $E_1$ and $K_1 \sqcup E_2$ are linearly
   disjoint over $K_1$ (without finite-dimensionality or algebraicity hypotheses). Consequences
   include the intersection identity $E_1 \sqcap (K_1 \sqcup E_2) = K_1$ and scalar-extension
   transfer along field embeddings.
2. **Primitive sum generation (`IntermediateField.exists_ne_zero_add_smul_adjoin_pair_eq`)**:
   Over an infinite base field $F$, for any elements $\alpha, \beta \in E$ separable over $F$,
   there exists a nonzero scalar $c \in F$ such that $F(\alpha, \beta) = F(\alpha + c \beta)$.
3. **Witnesses over $\mathbb{R} / \mathbb{Q}$**: positive witness for
   $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ and $\mathbb{Q}(2^{1/3})$ over $\mathbb{Q}(\sqrt{2})$, and
   negative witness when $K_1 = \mathbb{Q}(\sqrt{2})$ is linearly disjoint from
   $E_2 = \mathbb{Q}(\sqrt{6})$ over $\mathbb{Q}$ while $E_1 = \mathbb{Q}(\sqrt{2}, \sqrt{3})$
   fails to be linearly disjoint from $E_2$ over $\mathbb{Q}$.

## Main results

- `IntermediateField.LinearDisjoint.extendScalars_sup_left_of_le`,
  `IntermediateField.LinearDisjoint.of_extendScalars_sup_left`,
  `IntermediateField.linearDisjoint_iff_linearDisjoint_extendScalars`: Jacobson's tower
  characterization of linear disjointness for arbitrary intermediate field extensions.
- `IntermediateField.LinearDisjoint.extendScalars_adjoin_of_fieldRange_le`: scalar-extension
  transfer along field embeddings.
- `IntermediateField.adjoin_simple_smul_eq`,
  `IntermediateField.exists_ne_zero_add_smul_adjoin_pair_eq`,
  `IntermediateField.exists_ne_zero_add_smul_adjoin_eq_sup`: nonzero primitive-sum generation for
  separable pairs over infinite fields.
- `IntermediateField.linearDisjoint_extendScalars_sqrt_two_three_cbrt_two_rat`,
  `IntermediateField.linearDisjoint_sqrt_two_sqrt_six_rat`,
  `IntermediateField.not_linearDisjoint_sqrt_two_three_sqrt_six_rat`: concrete positive and
  negative witnesses over $\mathbb{R} / \mathbb{Q}$.

## References

- N. Jacobson, *Basic Algebra II*, 2nd ed., W. H. Freeman, New York, 1989, Chapter 8.15, Lemma 1.
  ISBN `0-7167-1933-9`.
- N. Bourbaki, *Algebra II, Chapters 4–7*, Springer, Berlin, 1990. ISBN `3-540-19375-8`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, New York, 2002.
  DOI: `10.1007/978-1-4613-0041-0`.
* M Krithika, P Vanchinathan, *An Elementary Problem in Galois Theory about the Roots of
  Irreducible Polynomials*, arXiv:2310.13880 (2023) (source licensed under CC BY 4.0).
-/

public section

open Module Polynomial

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

namespace IntermediateField

noncomputable section

section TowerLinearDisjointness

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Re-indexing identity swapping a finite sum over `s` with the union of finsupp supports
`s.biUnion (fun i ↦ (c i).support)`. -/
private lemma sum_swap_finsupp_mul {ι κ K R : Type*} [Zero K] [CommSemiring R] [DecidableEq κ]
    (s : Finset ι) (c : ι → κ →₀ K) (f : K → R) (hf0 : f 0 = 0) (u : ι → R) (v : κ → R) :
    ∑ k ∈ s.biUnion (fun i ↦ (c i).support), (∑ i ∈ s, f (c i k) * u i) * v k =
      ∑ i ∈ s, (∑ k ∈ (c i).support, f (c i k) * v k) * u i := by
  calc ∑ k ∈ s.biUnion (fun i ↦ (c i).support), (∑ i ∈ s, f (c i k) * u i) * v k
      = ∑ k ∈ s.biUnion (fun i ↦ (c i).support), ∑ i ∈ s, (f (c i k) * v k) * u i := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ s, ∑ k ∈ s.biUnion (fun i ↦ (c i).support), (f (c i k) * v k) * u i :=
        Finset.sum_comm
    _ = ∑ i ∈ s, (∑ k ∈ s.biUnion (fun i ↦ (c i).support), f (c i k) * v k) * u i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    _ = ∑ i ∈ s, (∑ k ∈ (c i).support, f (c i k) * v k) * u i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        congr 1
        refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ hi) fun k _ hk ↦ ?_).symm
        rw [Finsupp.notMem_support_iff.mp hk, hf0, zero_mul]

/-- **Jacobson's tower lemma (forward direction).** If `E₁` and `E₂` are linearly disjoint over
`F` inside `E`, and `K₁ ≤ E₁`, then `E₁` and `K₁ ⊔ E₂` are linearly disjoint over `K₁`. No
finite-dimensionality or algebraicity assumption is required. -/
theorem LinearDisjoint.extendScalars_sup_left_of_le {E₁ E₂ K₁ : IntermediateField F E}
    (h : E₁.LinearDisjoint E₂) (hK : K₁ ≤ E₁) :
    (extendScalars hK).LinearDisjoint (extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂)) := by
  classical
  -- Step 1: Reduce to `S`-linear independence of a `K₁`-basis `a` of `E₁` over `S = K₁[E₂]`.
  let a := Basis.ofVectorSpace K₁ (extendScalars hK)
  let b := Basis.ofVectorSpace F E₂
  refine LinearDisjoint.of_basis_left (L := extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂)) a ?_
  have heq : extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂) = adjoin K₁ (E₂ : Set E) := by
    apply restrictScalars_injective F
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, adjoin_self]
  let S : Subalgebra K₁ E := Algebra.adjoin K₁ (E₂ : Set E)
  have hS_sub : (S : Set E) ⊆ Submodule.span K₁ (E₂ : Set E) := by
    have hmul : (Submonoid.closure (E₂ : Set E) : Set E) ⊆ Submodule.span K₁ (E₂ : Set E) :=
      fun x hx ↦ Submodule.subset_span
        ((Submonoid.closure_le (S := E₂.toSubalgebra.toSubmonoid)).mpr subset_rfl hx)
    change (S.toSubmodule : Set E) ⊆ (Submodule.span K₁ (E₂ : Set E) : Set E)
    rw [Algebra.adjoin_eq_span_of_subset K₁ hmul]
  -- Step 2: Expand each `g j ∈ S` in the `F`-basis `b` of `E₂` with `K₁`-coefficients and swap.
  have h_li_S : LinearIndependent S fun i ↦ ((a i : extendScalars hK) : E) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hg0 : ∑ j ∈ s, ((g j : S) : E) * ((a j : extendScalars hK) : E) = 0 := hg
    have hex (j : _) : ∃ c : _ →₀ K₁,
        ((g j : S) : E) = ∑ k ∈ c.support, (c k : E) * (b k : E) := by
      have hmem : ((g j : S) : E) ∈ Submodule.span K₁ (Set.range fun k ↦ (b k : E)) := by
        have hsp : (E₂ : Set E) ⊆ Submodule.span K₁ (Set.range fun k ↦ (b k : E)) := by
          intro x hx
          have hmap := Submodule.mem_map_of_mem (f := E₂.val.toLinearMap) (b.mem_span ⟨x, hx⟩)
          rw [Submodule.map_span, ← Set.range_comp] at hmap
          exact Submodule.span_le_restrictScalars F K₁ _ hmap
        exact Submodule.span_le.mpr hsp (hS_sub (g j).property)
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
      exact ⟨c, by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hc.symm⟩
    choose c hc_sum using hex
    let t := s.biUnion fun j ↦ (c j).support
    have hsum :
        ∑ k ∈ t, (∑ j ∈ s, (c j k : E) * ((a j : extendScalars hK) : E)) * (b k : E) = 0 := by
      rw [sum_swap_finsupp_mul s c (fun x : K₁ ↦ (x : E)) (ZeroMemClass.coe_zero K₁)
        (fun j ↦ ((a j : extendScalars hK) : E)) (fun k ↦ (b k : E))]
      simpa only [← hc_sum] using hg0
    -- Step 3: Apply `E₁`-independence of `b` and `K₁`-independence of `a` to conclude `g i = 0`.
    have hE1_li : LinearIndependent E₁ (E₂.val ∘ b) :=
      h.linearIndependent_right b.linearIndependent
    have hcoeff_k : ∀ k ∈ t, ∑ j ∈ s, (c j k : E) * ((a j : extendScalars hK) : E) = 0 := by
      rw [linearIndependent_iff'] at hE1_li
      have hsum_E1 : ∑ k ∈ t, (⟨∑ j ∈ s, (c j k : E) * ((a j : extendScalars hK) : E),
          sum_mem fun j _ ↦ E₁.mul_mem (hK (c j k).property) (a j).property⟩ : E₁) •
          ((E₂.val ∘ b) k) = 0 := by
        simpa [Algebra.smul_def] using hsum
      intro k hk
      exact congrArg Subtype.val (hE1_li t _ hsum_E1 k hk)
    have hci : ∀ k ∈ t, c i k = 0 := by
      intro k hk
      have hli_a := a.linearIndependent
      rw [linearIndependent_iff'] at hli_a
      have hsum_K1 : ∑ j ∈ s, c j k • a j = 0 := by
        apply Subtype.ext
        change (extendScalars hK).val (∑ j ∈ s, c j k • a j) = 0
        rw [map_sum]
        simpa [Algebra.smul_def] using hcoeff_k k hk
      exact hli_a s (fun j ↦ c j k) hsum_K1 i hi
    apply Subtype.ext
    rw [hc_sum i, ZeroMemClass.coe_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hci k (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩), ZeroMemClass.coe_zero, zero_mul]
  rw [heq]
  exact (LinearIndependent.iff_fractionRing S (adjoin K₁ (E₂ : Set E))).mp h_li_S

/-- **Jacobson's tower lemma (converse direction).** If `K₁ ≤ E₁` with `K₁` and `E₂` linearly
disjoint over `F`, and `E₁` and `K₁ ⊔ E₂` are linearly disjoint over `K₁`, then `E₁` and `E₂`
are linearly disjoint over `F`. -/
theorem LinearDisjoint.of_extendScalars_sup_left {E₁ E₂ K₁ : IntermediateField F E}
    (hK : K₁ ≤ E₁) (h₁ : K₁.LinearDisjoint E₂)
    (h₂ : (extendScalars hK).LinearDisjoint (extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂))) :
    E₁.LinearDisjoint E₂ := by
  classical
  -- Step 1: Expand each `E₁`-coefficient `e k` in a `K₁`-basis `a` of `E₁` and swap the sum.
  let a := Basis.ofVectorSpace K₁ (extendScalars hK)
  let b := Basis.ofVectorSpace F E₂
  refine LinearDisjoint.of_basis_right b ?_
  rw [linearIndependent_iff']
  intro s e hg j hj
  have hgE : ∑ k ∈ s, (e k : E) * (b k : E) = 0 := hg
  have hex (k : _) : ∃ c : _ →₀ K₁,
      (e k : E) = ∑ i ∈ c.support, (c i : E) * ((a i : extendScalars hK) : E) := by
    have hmem : (⟨(e k : E), (e k).property⟩ : extendScalars hK) ∈
        Submodule.span K₁ (Set.range a) := a.mem_span _
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine ⟨c, ?_⟩
    have hcE := congrArg (fun x : extendScalars hK ↦ (x : E)) hc
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hcE.symm
  choose c hc_sum using hex
  let t := s.biUnion fun k ↦ (c k).support
  have hsum :
      ∑ i ∈ t, (∑ k ∈ s, (c k i : E) * (b k : E)) * ((a i : extendScalars hK) : E) = 0 := by
    rw [sum_swap_finsupp_mul s c (fun x : K₁ ↦ (x : E)) (ZeroMemClass.coe_zero K₁)
      (fun k ↦ (b k : E)) (fun i ↦ ((a i : extendScalars hK) : E))]
    simpa only [← hc_sum] using hgE
  -- Step 2: Apply `(K₁ ⊔ E₂)`-independence of `a` and `K₁`-independence of `b` to get `e j = 0`.
  have h_li_a := h₂.linearIndependent_left a.linearIndependent
  rw [linearIndependent_iff'] at h_li_a
  have hcoeff_i : ∀ i ∈ t, ∑ k ∈ s, (c k i : E) * (b k : E) = 0 := by
    let L := extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂)
    have hsum_L : ∑ i ∈ t, (⟨∑ k ∈ s, (c k i : E) * (b k : E),
        sum_mem fun k _ ↦ (K₁ ⊔ E₂).mul_mem
          (le_sup_left (a := K₁) (b := E₂) (c k i).property)
          (le_sup_right (a := K₁) (b := E₂) (b k).property)⟩ : L) •
        (((extendScalars hK).val ∘ a) i) = 0 := by
      simpa [Algebra.smul_def] using hsum
    intro i hi
    exact congrArg Subtype.val (h_li_a t _ hsum_L i hi)
  have h_li_b := h₁.linearIndependent_right b.linearIndependent
  rw [linearIndependent_iff'] at h_li_b
  have hck : ∀ i ∈ t, c j i = 0 := fun i hi ↦ h_li_b s (fun k ↦ c k i) (hcoeff_i i hi) j hj
  apply Subtype.ext
  rw [hc_sum j, ZeroMemClass.coe_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [hck i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩), ZeroMemClass.coe_zero, zero_mul]

/-- **Jacobson's tower lemma (Jacobson, *Basic Algebra II*, Lemma 1, Chapter 8.15).**
For intermediate fields `E₁, E₂` of `E / F` and `K₁ ≤ E₁`, `E₁` and `E₂` are linearly disjoint
over `F` if and only if `K₁` and `E₂` are linearly disjoint over `F` and `E₁` and `K₁ ⊔ E₂` are
linearly disjoint over `K₁`. -/
theorem linearDisjoint_iff_linearDisjoint_extendScalars {E₁ E₂ K₁ : IntermediateField F E}
    (hK : K₁ ≤ E₁) :
    E₁.LinearDisjoint E₂ ↔
      K₁.LinearDisjoint E₂ ∧
        (extendScalars hK).LinearDisjoint (extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂)) :=
  ⟨fun h ↦ ⟨h.of_le_left hK, h.extendScalars_sup_left_of_le hK⟩,
   fun ⟨h₁, h₂⟩ ↦ LinearDisjoint.of_extendScalars_sup_left hK h₁ h₂⟩

/-- Scalar-extension transfer of linear disjointness along a field embedding `K →+* F` inside
`E`: if `E₁` and `E₂` are linearly disjoint over `K` and the image of `F` lies in `E₁`, then
`E₁` and `F ⊔ E₂` are linearly disjoint over `F`. -/
theorem LinearDisjoint.extendScalars_adjoin_of_fieldRange_le
    {K : Type*} [Field K] [Algebra K F] [Algebra K E] [IsScalarTower K F E]
    {E₁ E₂ : IntermediateField K E} (h : E₁.LinearDisjoint E₂)
    (hF : (IsScalarTower.toAlgHom K F E).fieldRange ≤ E₁) :
    (extendScalars hF).LinearDisjoint
      (extendScalars (le_sup_left : (IsScalarTower.toAlgHom K F E).fieldRange ≤
        (IsScalarTower.toAlgHom K F E).fieldRange ⊔ E₂)) :=
  h.extendScalars_sup_left_of_le hF

end TowerLinearDisjointness

section PrimitiveSum

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Scaling a simple generator by a nonzero base-field scalar preserves the generated
intermediate field: `F⟮c • β⟯ = F⟮β⟯` for `c ≠ 0`. -/
theorem adjoin_simple_smul_eq {c : F} (hc : c ≠ 0) (β : E) :
    F⟮c • β⟯ = F⟮β⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact F⟮β⟯.smul_mem (mem_adjoin_simple_self F β)
  · rw [adjoin_simple_le_iff]
    have hmem : c⁻¹ • (c • β) ∈ F⟮c • β⟯ :=
      F⟮c • β⟯.smul_mem (mem_adjoin_simple_self F (c • β))
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem

/-- Over an infinite field `F`, for any two elements `α, β ∈ E` separable over `F`, there exists
a nonzero scalar `c : F` such that `F⟮α, β⟯ = F⟮α + c • β⟯`. -/
theorem exists_ne_zero_add_smul_adjoin_pair_eq [Infinite F]
    {α β : E} (hα : IsSeparable F α) (hβ : IsSeparable F β) :
    ∃ c : F, c ≠ 0 ∧ F⟮α, β⟯ = F⟮α + c • β⟯ := by
  -- Step 1: `F⟮α, β⟯ / F` is finite separable, hence has finitely many intermediate fields.
  have : Algebra.IsSeparable F ↥F⟮α, β⟯ :=
    (isSeparable_adjoin_iff_isSeparable F E).mpr fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hα
      · exact hβ
  have : FiniteDimensional F ↥F⟮α, β⟯ :=
    finiteDimensional_adjoin fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hα.isIntegral
      · exact hβ.isIntegral
  have hsub_fin : Finite (IntermediateField F ↥F⟮α, β⟯) :=
    (Field.exists_primitive_element_iff_finite_intermediateField F ↥F⟮α, β⟯).mp
      ⟨Algebra.IsAlgebraic.of_finite F ↥F⟮α, β⟯,
        Field.exists_primitive_element F ↥F⟮α, β⟯⟩
  -- Step 2: By pigeonhole on `F \ {0}`, find distinct `x, y ≠ 0` generating the same field.
  let α' : ↥F⟮α, β⟯ := ⟨α, subset_adjoin F {α, β} (Set.mem_insert α {β})⟩
  let β' : ↥F⟮α, β⟯ := ⟨β, subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)⟩
  let S : Set F := Set.univ \ {0}
  have hinf_nz : Infinite S :=
    Set.infinite_coe_iff.mpr (Set.infinite_univ.sdiff (Set.finite_singleton 0))
  let g : S → IntermediateField F ↥F⟮α, β⟯ := fun c ↦ F⟮α' + c.val • β'⟯
  obtain ⟨x, y, hxy, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hx0 : x.val ≠ 0 := x.property.2
  have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  -- Step 3: Recover `β` and `α` inside `F⟮α + x • β⟯` from the difference `(x - y) • β`.
  refine ⟨x.val, hx0, ?_⟩
  have hmem_x : α' + x.val • β' ∈ F⟮α' + x.val • β'⟯ := mem_adjoin_simple_self F _
  have hmem_y : α' + y.val • β' ∈ F⟮α' + x.val • β'⟯ := by
    change F⟮α' + x.val • β'⟯ = F⟮α' + y.val • β'⟯ at heq
    rw [heq]
    exact mem_adjoin_simple_self F _
  have hdiff : (x.val - y.val) • β' ∈ F⟮α' + x.val • β'⟯ := by
    have hsub := sub_mem hmem_x hmem_y
    rwa [show (α' + x.val • β') - (α' + y.val • β') = (x.val - y.val) • β' by
      rw [sub_smul]; abel1] at hsub
  have hβ'_mem : β' ∈ F⟮α' + x.val • β'⟯ := by
    have hsm := F⟮α' + x.val • β'⟯.smul_mem hdiff (x := (x.val - y.val)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsm
  have hα'_mem : α' ∈ F⟮α' + x.val • β'⟯ := by
    have hsub := sub_mem hmem_x (F⟮α' + x.val • β'⟯.smul_mem hβ'_mem (x := x.val))
    rwa [add_sub_cancel_right] at hsub
  have hle_comap : F⟮α' + x.val • β'⟯ ≤ (F⟮α + x.val • β⟯).comap F⟮α, β⟯.val := by
    rw [adjoin_simple_le_iff]
    change F⟮α, β⟯.val (α' + x.val • β') ∈ F⟮α + x.val • β⟯
    rw [map_add, map_smul]
    exact mem_adjoin_simple_self F _
  have hα_mem : α ∈ F⟮α + x.val • β⟯ := hle_comap hα'_mem
  have hβ_mem : β ∈ F⟮α + x.val • β⟯ := hle_comap hβ'_mem
  apply le_antisymm
  · rw [adjoin_le_iff]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzb
    · exact hα_mem
    · rw [Set.mem_singleton_iff.mp hzb]
      exact hβ_mem
  · rw [adjoin_simple_le_iff]
    exact F⟮α, β⟯.add_mem α'.property (F⟮α, β⟯.smul_mem β'.property)

/-- Over an infinite field `F`, the compositum `F⟮α⟯ ⊔ F⟮β⟯` of two separable simple extensions is
generated by `α + c • β` for some nonzero `c : F`. -/
theorem exists_ne_zero_add_smul_adjoin_eq_sup [Infinite F]
    {α β : E} (hα : IsSeparable F α) (hβ : IsSeparable F β) :
    ∃ c : F, c ≠ 0 ∧ F⟮α⟯ ⊔ F⟮β⟯ = F⟮α + c • β⟯ := by
  obtain ⟨c, hc, hpair⟩ := exists_ne_zero_add_smul_adjoin_pair_eq hα hβ
  refine ⟨c, hc, ?_⟩
  have hsup : F⟮α⟯ ⊔ F⟮β⟯ = F⟮α, β⟯ := by
    rw [← adjoin_union, Set.singleton_union]
  exact hsup.trans hpair

end PrimitiveSum

section Witnesses

private lemma isIntegral_sqrt_nat_rat (n : ℕ) : IsIntegral ℚ (Real.sqrt n) :=
  ⟨X ^ 2 - C (n : ℚ), monic_X_pow_sub_C (n : ℚ) (by decide),
    by simp [Real.sq_sqrt (Nat.cast_nonneg n)]⟩

private lemma finrank_adjoin_sqrt_rat {n : ℕ} (hn : ¬ IsSquare n) :
    Module.finrank ℚ ℚ⟮Real.sqrt n⟯ = 2 := by
  have hirr : Irreducible (X ^ 2 - C (n : ℚ)) := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun q hq ↦ hn ?_
    exact Rat.isSquare_natCast_iff.1 ⟨q, by simpa [sq] using hq.symm⟩
  have hmin : minpoly ℚ (Real.sqrt n) = X ^ 2 - C (n : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by simp [Real.sq_sqrt (Nat.cast_nonneg n)])
      (monic_X_pow_sub_C (n : ℚ) (by decide))).symm
  rw [adjoin.finrank (isIntegral_sqrt_nat_rat n), hmin, natDegree_X_pow_sub_C]

private lemma not_isSquare_six : ¬ IsSquare (6 : ℕ) := by
  rintro ⟨k, hk⟩
  have hk3 : k < 3 := by nlinarith
  interval_cases k <;> omega

private lemma finrank_adjoin_cbrt_two_rat :
    Module.finrank ℚ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 3)⟯ = 3 := by
  have hmonic_int : (X ^ 3 - C (2 : ℤ)).Monic := monic_X_pow_sub_C (2 : ℤ) (by decide)
  have hP_ne_top : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    decide
  have hirr_int : Irreducible (X ^ 3 - C (2 : ℤ)) := by
    refine (hmonic_int.isEisensteinAt_of_mem_of_notMem hP_ne_top ?_ ?_).irreducible ?_
      hmonic_int.isPrimitive (by rw [natDegree_X_pow_sub_C]; decide)
    · intro n hn
      rw [natDegree_X_pow_sub_C] at hn
      interval_cases n
      · rw [coeff_sub, coeff_X_pow, coeff_C_zero, Ideal.mem_span_singleton]
        decide
      · simp
      · simp
    · rw [coeff_sub, coeff_X_pow, coeff_C_zero, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      decide
    · rw [Ideal.span_singleton_prime (by decide)]
      exact ⟨by decide, by decide, fun a b h ↦ by
        simpa [even_iff_two_dvd] using Int.even_mul.mp (even_iff_two_dvd.mpr h)⟩
  have hirr_cbrt : Irreducible (X ^ 3 - C (2 : ℚ)) := by
    have hmap : (X ^ 3 - C (2 : ℤ)).map (Int.castRingHom ℚ) = X ^ 3 - C (2 : ℚ) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        eq_intCast, Int.cast_ofNat]
    rw [← hmap]
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hmonic_int.isPrimitive).mp hirr_int
  let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hα3 : α ^ 3 = 2 := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hint_cbrt : IsIntegral ℚ α :=
    ⟨X ^ 3 - C 2, monic_X_pow_sub_C 2 (by decide), by simp [hα3]⟩
  have hmin_cbrt : minpoly ℚ α = X ^ 3 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic hirr_cbrt (by simp [hα3])
      (monic_X_pow_sub_C 2 (by decide))).symm
  rw [adjoin.finrank hint_cbrt, hmin_cbrt, natDegree_X_pow_sub_C]

/-- Positive witness over `ℝ / ℚ`: `ℚ(√2, √3)` and `ℚ(2^{1/3})` are linearly disjoint over `ℚ`
(their degrees `4` and `3` are coprime), hence by Jacobson's tower lemma `ℚ(√2, √3)` and
`ℚ(√2, 2^{1/3})` are linearly disjoint over `ℚ(√2)`. -/
theorem linearDisjoint_extendScalars_sqrt_two_three_cbrt_two_rat :
    (extendScalars (le_sup_left :
      ℚ⟮Real.sqrt 2⟯ ≤ ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯)).LinearDisjoint
      (extendScalars (le_sup_left :
        ℚ⟮Real.sqrt 2⟯ ≤ ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 3)⟯)) := by
  have : FiniteDimensional ℚ ℚ⟮Real.sqrt 2⟯ :=
    adjoin.finiteDimensional (by simpa using isIntegral_sqrt_nat_rat 2)
  have : FiniteDimensional ℚ ℚ⟮Real.sqrt 3⟯ :=
    adjoin.finiteDimensional (by simpa using isIntegral_sqrt_nat_rat 3)
  have h2 : Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 := by
    simpa using finrank_adjoin_sqrt_rat Nat.prime_two.not_isSquare
  have h3 : Module.finrank ℚ ℚ⟮Real.sqrt 3⟯ = 2 := by
    simpa using finrank_adjoin_sqrt_rat Nat.prime_three.not_isSquare
  have hE1_le : Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯) ≤ 4 := by
    calc Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯)
        ≤ Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ * Module.finrank ℚ ℚ⟮Real.sqrt 3⟯ :=
          IntermediateField.finrank_sup_le _ _
      _ = 4 := by rw [h2, h3]
  have h2_dvd : 2 ∣ Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯) := by
    let E₁ := ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯
    have hmul := finrank_mul_finrank ℚ ↥ℚ⟮Real.sqrt 2⟯
      ↥(extendScalars (le_sup_left : ℚ⟮Real.sqrt 2⟯ ≤ E₁))
    rw [h2] at hmul
    change 2 * _ = Module.finrank ℚ ↥E₁ at hmul
    exact ⟨_, hmul.symm⟩
  have hcop : Nat.Coprime (Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯))
      (Module.finrank ℚ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 3)⟯) := by
    rw [finrank_adjoin_cbrt_two_rat]
    refine Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr fun h3dvd ↦ ?_)
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯) := Module.finrank_pos
    rcases h2_dvd with ⟨k, hk⟩
    omega
  exact (LinearDisjoint.of_finrank_coprime hcop).extendScalars_sup_left_of_le le_sup_left

private lemma finrank_adjoin_sqrt_six_rat : Module.finrank ℚ ℚ⟮Real.sqrt 6⟯ = 2 := by
  simpa using finrank_adjoin_sqrt_rat not_isSquare_six

private lemma not_mem_adjoin_sqrt_six_sqrt_two : Real.sqrt 2 ∉ ℚ⟮Real.sqrt 6⟯ := by
  intro hmem
  have hint6 : IsIntegral ℚ (Real.sqrt 6) := by simpa using isIntegral_sqrt_nat_rat 6
  let pb := adjoin.powerBasis hint6
  have hdim : pb.dim = 2 := by
    rw [adjoin.powerBasis_dim, ← adjoin.finrank hint6]
    exact finrank_adjoin_sqrt_six_rat
  let B : Basis (Fin 2) ℚ ℚ⟮Real.sqrt 6⟯ := pb.basis.reindex (finCongr hdim)
  have hB0 : (B 0 : ℝ) = 1 := by
    have hp : B 0 = 1 := by
      dsimp [B]
      rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
      simp
    simp [hp]
  have hB1 : (B 1 : ℝ) = Real.sqrt 6 := by
    have hp : B 1 = AdjoinSimple.gen ℚ (Real.sqrt 6) := by
      dsimp [B]
      rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, adjoin.powerBasis_gen]
      simp
    rw [hp, AdjoinSimple.coe_gen]
  let a : ℚ := B.repr ⟨Real.sqrt 2, hmem⟩ 0
  let b : ℚ := B.repr ⟨Real.sqrt 2, hmem⟩ 1
  have hsum : a • B 0 + b • B 1 = ⟨Real.sqrt 2, hmem⟩ := by
    have hs := B.sum_repr ⟨Real.sqrt 2, hmem⟩
    rwa [Fin.sum_univ_two] at hs
  have hreal : (a : ℝ) + (b : ℝ) * Real.sqrt 6 = Real.sqrt 2 := by
    simpa [hB0, hB1, Algebra.smul_def] using congrArg Subtype.val hsum
  have hrel : (a ^ 2 + 6 * b ^ 2 - 2) • B 0 + (2 * a * b) • B 1 = 0 := by
    apply Subtype.ext
    have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 6) ^ 2 = 2 := by
      rw [hreal, Real.sq_sqrt (by norm_num)]
    have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    push_cast
    change ((a ^ 2 + 6 * b ^ 2 - 2 : ℚ) : ℝ) * (B 0 : ℝ) +
      ((2 * a * b : ℚ) : ℝ) * (B 1 : ℝ) = 0
    rw [hB0, hB1]
    push_cast
    calc ((a : ℝ) ^ 2 + 6 * (b : ℝ) ^ 2 - 2) * 1 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 6
        = ((a : ℝ) + (b : ℝ) * Real.sqrt 6) ^ 2 - (b : ℝ) ^ 2 * (Real.sqrt 6 ^ 2 - 6) - 2 := by
            ring
      _ = 2 - (b : ℝ) ^ 2 * (6 - 6) - 2 := by rw [hsq, hsq6]
      _ = 0 := by ring
  have hli := (Fintype.linearIndependent_iff.mp B.linearIndependent)
    (![a ^ 2 + 6 * b ^ 2 - 2, 2 * a * b]) (by simpa [Fin.sum_univ_two] using hrel)
  have hcoeff0 : a ^ 2 + 6 * b ^ 2 - 2 = 0 := hli 0
  have hcoeff1 : 2 * a * b = 0 := hli 1
  rcases mul_eq_zero.mp (by linarith : a * b = 0) with ha | hb
  · exact Nat.prime_three.not_isSquare
      (Rat.isSquare_natCast_iff.mp ⟨3 * b, by norm_num; nlinarith⟩)
  · exact Nat.prime_two.not_isSquare
      (Rat.isSquare_natCast_iff.mp ⟨a, by norm_num; nlinarith⟩)

/-- Positive witness over `ℝ / ℚ`: `ℚ(√2)` and `ℚ(√6)` are linearly disjoint over `ℚ`. -/
theorem linearDisjoint_sqrt_two_sqrt_six_rat :
    ℚ⟮Real.sqrt 2⟯.LinearDisjoint ℚ⟮Real.sqrt 6⟯ := by
  have : FiniteDimensional ℚ ℚ⟮Real.sqrt 2⟯ :=
    adjoin.finiteDimensional (by simpa using isIntegral_sqrt_nat_rat 2)
  have : FiniteDimensional ℚ ℚ⟮Real.sqrt 6⟯ :=
    adjoin.finiteDimensional (by simpa using isIntegral_sqrt_nat_rat 6)
  have h2 : Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 := by
    simpa using finrank_adjoin_sqrt_rat Nat.prime_two.not_isSquare
  have h6 : Module.finrank ℚ ℚ⟮Real.sqrt 6⟯ = 2 := finrank_adjoin_sqrt_six_rat
  let E := ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 6⟯
  have : FiniteDimensional ℚ ↥E := inferInstance
  have hE_pos : 0 < Module.finrank ℚ ↥E := Module.finrank_pos
  have hE_le : Module.finrank ℚ ↥E ≤ 4 := by
    calc Module.finrank ℚ ↥E
        ≤ Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ * Module.finrank ℚ ℚ⟮Real.sqrt 6⟯ :=
          IntermediateField.finrank_sup_le _ _
      _ = 4 := by rw [h2, h6]
  have hmul := finrank_mul_finrank ℚ ↥ℚ⟮Real.sqrt 6⟯
    ↥(extendScalars (le_sup_right : ℚ⟮Real.sqrt 6⟯ ≤ E))
  rw [h6] at hmul
  change 2 * _ = Module.finrank ℚ ↥E at hmul
  have hnot_bot : extendScalars (le_sup_right : ℚ⟮Real.sqrt 6⟯ ≤ E) ≠ ⊥ := by
    intro hbot
    have hE_eq : E = ℚ⟮Real.sqrt 6⟯ := by
      have hres := congrArg (restrictScalars ℚ) hbot
      simpa only [extendScalars_restrictScalars, restrictScalars_bot_eq_self] using hres
    have hmem : Real.sqrt 2 ∈ E :=
      (le_sup_left : ℚ⟮Real.sqrt 2⟯ ≤ E) (mem_adjoin_simple_self ℚ (Real.sqrt 2))
    rw [hE_eq] at hmem
    exact not_mem_adjoin_sqrt_six_sqrt_two hmem
  have hne1 : Module.finrank ↥ℚ⟮Real.sqrt 6⟯
      ↥(extendScalars (le_sup_right : ℚ⟮Real.sqrt 6⟯ ≤ E)) ≠ 1 :=
    finrank_eq_one_iff.not.mpr hnot_bot
  have hE_eq4 : Module.finrank ℚ ↥E = Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ *
      Module.finrank ℚ ℚ⟮Real.sqrt 6⟯ := by
    rw [h2, h6]
    omega
  exact LinearDisjoint.of_finrank_sup hE_eq4

/-- Negative witness over `ℝ / ℚ`: `ℚ(√2)` and `ℚ(√6)` are linearly disjoint over `ℚ`, yet
`ℚ(√2, √3)` and `ℚ(√6)` are not linearly disjoint over `ℚ` (since `√6 = √2 · √3 ∈ ℚ(√2, √3)`). -/
theorem not_linearDisjoint_sqrt_two_three_sqrt_six_rat :
    ¬ (ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯).LinearDisjoint ℚ⟮Real.sqrt 6⟯ := by
  intro hdisj
  have hsqrt6 : Real.sqrt 6 ∈ ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ := by
    have heq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [heq]
    exact (ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯).mul_mem
      (le_sup_left (a := ℚ⟮Real.sqrt 2⟯) (b := ℚ⟮Real.sqrt 3⟯)
        (mem_adjoin_simple_self ℚ (Real.sqrt 2)))
      (le_sup_right (a := ℚ⟮Real.sqrt 2⟯) (b := ℚ⟮Real.sqrt 3⟯)
        (mem_adjoin_simple_self ℚ (Real.sqrt 3)))
  have hle : ℚ⟮Real.sqrt 6⟯ ≤ ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ :=
    adjoin_simple_le_iff.mpr hsqrt6
  have hbot : ℚ⟮Real.sqrt 6⟯ = ⊥ := by
    have hinf := hdisj.inf_eq_bot
    rwa [inf_of_le_right hle] at hinf
  have hfin : Module.finrank ℚ ℚ⟮Real.sqrt 6⟯ = 2 := finrank_adjoin_sqrt_six_rat
  rw [hbot, IntermediateField.finrank_bot] at hfin
  omega

end Witnesses

end

end IntermediateField
