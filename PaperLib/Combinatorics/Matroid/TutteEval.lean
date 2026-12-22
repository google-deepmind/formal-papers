module

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Simplification
public import PaperLib.Combinatorics.Matroid.UniformTutte

/-!
# Tutte Polynomial Structural Evaluations, Simplification Invariance, and Base Bounds

Develops structural properties and sharp evaluation bounds for `Matroid.tuttePoly` on arbitrary
finite matroids without linear-order assumptions on the ground type:

1. **Direct-sum duality, rank/size additivity, multiplicativity, and canonical embeddings**:
   finiteness, duality commutation `Matroid.sum_dual_eq`, ground-set cardinality additivity
   `Matroid.sum_ncard_ground`, rank additivity `Matroid.sum_rank_eq`, and Tutte-polynomial
   multiplicativity for `Matroid.sum`, `Matroid.sigma`, and `Matroid.sum'`, bundled embedding
   isomorphisms `Matroid.isoMapEmbedding`, uniform isomorphism `Matroid.unifOn_isIso_unif`, and
   canonical reduction `Matroid.exists_iso_fin_univ` to `Matroid (Fin n)`.
2. **Duality switches, degenerate formulas, and `removeLoops` factorizations**: evaluation duality
   `aeval_tuttePoly_dual`, closed forms for `loopyOn`, `freeOn`, rank-`0`, and rank-`n` matroids,
   and loop-removal factorization `removeLoops_tuttePoly`.
3. **Simplification invariance at `y = 0` and cocircuit high-`y`-degree expansions**:
   `Loopless.aeval_tuttePoly_simplification_zero_right`, degree-`y` bound `tuttePoly_y_degree_le`,
   high-`y`-degree expansion `tuttePoly_eq_sum_y_pow_add_of_forall_isCocircuit` when all
   cocircuits have size at least `m`, orthant lower bounds, and the sharp simple-matroid bound
   `Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly`.
4. **Base-count upper bounds**: combinatorial binomial upper bounds on `T_M(1, 1)` via ground
   cardinality, loop deletion, cocircuit hitting, and simplification classes.

## Main declarations

- `Matroid.isoMapEmbedding`, `Matroid.sum_dual_eq`, `Matroid.sum_ncard_ground`,
  `Matroid.sum_rank_eq`, `Matroid.sum_tuttePoly`, `Matroid.sigma_tuttePoly`,
  `Matroid.sum'_tuttePoly`, `Matroid.unifOn_isIso_unif`, `Matroid.exists_iso_fin_univ`:
  embeddings, direct-sum structural identities, Tutte multiplicativity, and `Fin n` normalization.
- `Matroid.aeval_tuttePoly_dual`, `Matroid.eval_tuttePoly_dual`, `Matroid.loopyOn_tuttePoly`,
  `Matroid.freeOn_tuttePoly`, `Matroid.tuttePoly_of_rank_eq_zero`,
  `Matroid.tuttePoly_of_rank_eq_ncard`, `Matroid.removeLoops_tuttePoly`:
  dual evaluations and loop/rank factorizations.
- `Matroid.Loopless.aeval_tuttePoly_simplification_zero_right`,
  `Matroid.tuttePoly_eq_sum_y_pow_add_of_forall_isCocircuit`,
  `Matroid.pow_corank_le_aeval_zero_left`, `Matroid.pow_rank_le_aeval_zero_right`,
  `Matroid.Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly`:
  simplification invariance and cocircuit/orthant lower bounds.
- `Matroid.eval_one_one_tuttePoly_le_choose`,
  `Matroid.eval_one_one_tuttePoly_le_choose_sdiff_loops`,
  `Matroid.eval_one_one_tuttePoly_le_choose_sub_choose_of_isCocircuit`,
  `Matroid.Loopless.eval_one_one_tuttePoly_le_choose_simplification_mul_two_pow`:
  binomial upper bounds on basis counts.

## Source correspondence (;
see also Brylawski and Oxley, *The Tutte polynomial and its applications*, in *Matroid
Applications*, Cambridge University Press, 1992, and Oxley, *Matroid Theory*, 2nd ed., Oxford
University Press, 2011):
-: Section 1
  (`SumIso`), including `Matroid.isoMapEmbedding`, `Matroid.sum_dual_eq`,
  `Matroid.sum_ncard_ground`, `Matroid.sum_rank_eq`, `Matroid.sum_tuttePoly`,
  `Matroid.sigma_tuttePoly`, `Matroid.sum'_tuttePoly`, `Matroid.unifOn_isIso_unif`, and
  `Matroid.exists_iso_fin_univ`.
- Section 2 (`EvalAndRank`).
- Section 3
  (`SimplificationAndCocircuits`).
- Section 4 (`BaseUpperBounds`).

## References

* Joseph P. S. Kung, *Inconsequential results on the Merino-Welsh conjecture for Tutte
  polynomials*, arXiv:2105.01825 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Direct Sums, Embeddings, and Uniform Isomorphisms -/

section SumIso

/-- A finite-indexed `Matroid.sigma` of finite matroids is finite. -/
scoped instance instFiniteSigma {ι : Type*} {α : ι → Type*} [Finite ι]
    (M : (i : ι) → Matroid (α i)) [∀ i, (M i).Finite] : (Matroid.sigma M).Finite := by
  refine ⟨?_⟩
  have hE : (Matroid.sigma M).E = ⋃ i : ι, Sigma.mk i '' (M i).E := by
    ext ⟨i, x⟩
    simp only [sigma_ground_eq, mem_sigma_iff, mem_univ, true_and, mem_iUnion, mem_image,
      Sigma.mk.inj_iff]
    refine ⟨fun hx ↦ ⟨i, x, hx, rfl, HEq.rfl⟩, ?_⟩
    rintro ⟨i', x', hx', rfl, hEq⟩
    rw [heq_eq_eq] at hEq
    subst hEq
    exact hx'
  rw [hE]
  exact finite_iUnion fun i ↦ (M i).ground_finite.image _

/-- A finite-indexed `Matroid.sum'` of finite matroids is finite. -/
scoped instance instFiniteSum' {α ι : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] : (Matroid.sum' M).Finite :=
  ⟨by rw [sum'_ground_eq]; exact finite_iUnion fun i ↦ (M i).ground_finite.image _⟩

/-- The type-sum `M.sum N` of two finite matroids is finite. -/
scoped instance instFiniteSum {α β : Type*} (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    (M.sum N).Finite :=
  ⟨by rw [sum_ground]; exact (M.ground_finite.image _).union (N.ground_finite.image _)⟩

/-- Bundled matroid isomorphism `M.Iso (M.mapEmbedding f)` induced by an embedding `f : α ↪ β`. -/
noncomputable def isoMapEmbedding {α β : Type*} (M : Matroid α) (f : α ↪ β) :
    M.Iso (M.mapEmbedding f) :=
  let g : M.E ≃ (M.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.val, by
        rw [mapEmbedding_ground_eq]
        exact mem_image_of_mem f x.property⟩
      invFun := fun y ↦
        have hy : y.val ∈ f '' M.E := by simpa [mapEmbedding_ground_eq] using y.property
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun x ↦ Subtype.ext <| f.injective
        (Classical.choose_spec (show f x.val ∈ f '' M.E from mem_image_of_mem f x.property)).2
      right_inv := fun y ↦ Subtype.ext <|
        (Classical.choose_spec (by simpa [mapEmbedding_ground_eq] using y.property :
          y.val ∈ f '' M.E)).2 }
  Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set β) = f '' ((↑) '' I : Set α) := by
      rw [image_image, image_image]
      rfl
    have hsub : ((↑) '' I : Set α) ⊆ M.E := by
      rintro a ⟨⟨a, ha⟩, _, rfl⟩
      exact ha
    rw [himg, mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
      and_iff_left (image_subset_range _ _)]

/-- Underlying equivalence evaluation for `isoMapEmbedding`. -/
lemma isoMapEmbedding_apply_coe {α β : Type*} (M : Matroid α) (f : α ↪ β)
    (x : M.E) : ((M.isoMapEmbedding f).toEquiv x : β) = f x.val := rfl

private lemma disjoint_image_inl_inr {α β : Type*} (s : Set α) (t : Set β) :
    Disjoint (Sum.inl '' s) (Sum.inr '' t) := by
  rw [disjoint_iff_forall_ne]
  rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h
  cases h

private lemma sum_eq_disjointSum {α β : Type*} (M : Matroid α) (N : Matroid β) :
    M.sum N = (M.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).disjointSum
      (N.mapEmbedding ⟨Sum.inr, Sum.inr_injective⟩) (by simp [mapEmbedding_ground_eq]) := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  simp only [sum_ground] at hI
  simp only [sum_indep_iff, disjointSum_indep_iff, mapEmbedding_indep_iff,
    mapEmbedding_ground_eq, Function.Embedding.coeFn_mk, and_iff_left hI]
  have hinl : Sum.inl ⁻¹' (I ∩ (Sum.inl '' M.E)) = Sum.inl ⁻¹' I := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_image, Sum.inl.injEq, exists_eq_right,
      and_iff_left_iff_imp]
    intro hx
    rcases hI hx with ⟨a, haM, hEq⟩ | ⟨b, _, hEq⟩
    · exact (Sum.inl.inj hEq) ▸ haM
    · cases hEq
  have hinr : Sum.inr ⁻¹' (I ∩ (Sum.inr '' N.E)) = Sum.inr ⁻¹' I := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_image, Sum.inr.injEq, exists_eq_right,
      and_iff_left_iff_imp]
    intro hy
    rcases hI hy with ⟨a, _, hEq⟩ | ⟨b, hbN, hEq⟩
    · cases hEq
    · exact (Sum.inr.inj hEq) ▸ hbN
  rw [hinl, hinr]
  constructor
  · rintro ⟨hM, hN⟩
    exact ⟨⟨hM, inter_subset_right.trans (image_subset_range _ _)⟩,
      ⟨hN, inter_subset_right.trans (image_subset_range _ _)⟩⟩
  · rintro ⟨⟨hM, _⟩, ⟨hN, _⟩⟩
    exact ⟨hM, hN⟩

/-- Duality commutes with type-sum: `(M.sum N)✶ = M✶.sum N✶`. -/
theorem sum_dual_eq {α β : Type*} (M : Matroid α) (N : Matroid β) :
    (M.sum N)✶ = M✶.sum N✶ := by
  refine ext_isBase (by simp) fun B hB ↦ ?_
  rw [dual_ground] at hB
  rw [dual_isBase_iff hB, sum_isBase_iff, sum_isBase_iff, sum_ground]
  have h1 : Sum.inl ⁻¹' ((Sum.inl '' M.E ∪ Sum.inr '' N.E) \ B) = M.E \ (Sum.inl ⁻¹' B) := by
    ext a
    simp only [mem_preimage, mem_sdiff, mem_union, mem_image, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro ⟨h | ⟨b, _, hEq⟩, haB⟩
      · exact ⟨h, haB⟩
      · cases hEq
    · exact fun ⟨haE, haB⟩ ↦ ⟨Or.inl haE, haB⟩
  have h2 : Sum.inr ⁻¹' ((Sum.inl '' M.E ∪ Sum.inr '' N.E) \ B) = N.E \ (Sum.inr ⁻¹' B) := by
    ext b
    simp only [mem_preimage, mem_sdiff, mem_union, mem_image, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro ⟨⟨a, _, hEq⟩ | h, hbB⟩
      · cases hEq
      · exact ⟨h, hbB⟩
    · exact fun ⟨hbE, hbB⟩ ↦ ⟨Or.inr hbE, hbB⟩
  have hsub1 : Sum.inl ⁻¹' B ⊆ M.E := fun a ha ↦ by simpa using hB ha
  have hsub2 : Sum.inr ⁻¹' B ⊆ N.E := fun b hb ↦ by simpa using hB hb
  rw [h1, h2, dual_isBase_iff hsub1, dual_isBase_iff hsub2]

/-- Ground-set cardinality is additive under finite type-sum:
`(M.sum N).E.ncard = M.E.ncard + N.E.ncard`. -/
theorem sum_ncard_ground {α β : Type*} (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    (M.sum N).E.ncard = M.E.ncard + N.E.ncard := by
  rw [sum_ground, ncard_union_eq (disjoint_image_inl_inr M.E N.E)
      (M.ground_finite.image _) (N.ground_finite.image _),
    ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

/-- Natural-number rank is additive under finite type-sum:
`(M.sum N).rank = M.rank + N.rank`. -/
theorem sum_rank_eq {α β : Type*} (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    (M.sum N).rank = M.rank + N.rank := by
  obtain ⟨B₁, hB₁⟩ := M.exists_isBase
  obtain ⟨B₂, hB₂⟩ := N.exists_isBase
  have hB : (M.sum N).IsBase (Sum.inl '' B₁ ∪ Sum.inr '' B₂) := by
    rw [sum_isBase_iff]
    have h1 : Sum.inl ⁻¹' (Sum.inl '' B₁ ∪ Sum.inr '' B₂) = B₁ := by ext a; simp
    have h2 : Sum.inr ⁻¹' (Sum.inl '' B₁ ∪ Sum.inr '' B₂) = B₂ := by ext b; simp
    rw [h1, h2]
    exact ⟨hB₁, hB₂⟩
  have hfin1 : (Sum.inl '' B₁ : Set (α ⊕ β)).Finite :=
    (M.set_finite B₁ hB₁.subset_ground).image Sum.inl
  have hfin2 : (Sum.inr '' B₂ : Set (α ⊕ β)).Finite :=
    (N.set_finite B₂ hB₂.subset_ground).image Sum.inr
  rw [← hB.ncard_eq_rank, ncard_union_eq (disjoint_image_inl_inr B₁ B₂) hfin1 hfin2,
    ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective, hB₁.ncard_eq_rank, hB₂.ncard_eq_rank]

/-- Multiplicativity of the Tutte polynomial under type-sum `Matroid.sum`. -/
@[simp] theorem sum_tuttePoly {α β : Type*} (M : Matroid α) (N : Matroid β)
    [M.Finite] [N.Finite] : (M.sum N).tuttePoly = M.tuttePoly * N.tuttePoly := by
  rw [sum_eq_disjointSum, disjointSum_tuttePoly,
    ← (isoMapEmbedding M ⟨Sum.inl, Sum.inl_injective⟩).tuttePoly_eq,
    ← (isoMapEmbedding N ⟨Sum.inr, Sum.inr_injective⟩).tuttePoly_eq]

private noncomputable def sigmaSplitIso {ι : Type*} {α : ι → Type*}
    (M : (i : ι) → Matroid (α i)) (i₀ : ι) :
    (Matroid.sigma M).Iso ((M i₀).sum (Matroid.sigma fun j : {i : ι // i ≠ i₀} ↦ M j.val)) := by
  classical
  let toFun : (Matroid.sigma M).E →
      ((M i₀).sum (Matroid.sigma fun j : {i : ι // i ≠ i₀} ↦ M j.val)).E :=
    fun ⟨⟨i, x⟩, hx⟩ ↦
      if hi : i = i₀ then
        ⟨Sum.inl (hi ▸ x), by
          simp only [sum_ground, mem_union, mem_image]
          refine Or.inl ⟨hi ▸ x, ?_, rfl⟩
          subst hi
          simpa [sigma_ground_eq] using hx⟩
      else
        ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, by
          simp only [sum_ground, mem_union, mem_image]
          refine Or.inr ⟨⟨⟨i, hi⟩, x⟩, ?_, rfl⟩
          simpa [sigma_ground_eq] using hx⟩
  let invFun : ((M i₀).sum (Matroid.sigma fun j : {i : ι // i ≠ i₀} ↦ M j.val)).E →
      (Matroid.sigma M).E := fun y ↦
    Sum.casesOn y.val
      (fun x hx ↦ ⟨⟨i₀, x⟩, by
        simp only [sum_ground, mem_union, mem_image] at hx
        rcases hx with ⟨a, ha, hEq⟩ | ⟨b, _, hEq⟩
        · cases Sum.inl.inj hEq
          simpa [sigma_ground_eq] using ha
        · cases hEq⟩)
      (fun ⟨j, x⟩ hx ↦ ⟨⟨j.val, x⟩, by
        simp only [sum_ground, mem_union, mem_image] at hx
        rcases hx with ⟨a, _, hEq⟩ | ⟨⟨j', x'⟩, hb, hEq⟩
        · cases hEq
        · cases Sum.inr.inj hEq
          simpa [sigma_ground_eq] using hb⟩)
      y.property
  let g : (Matroid.sigma M).E ≃
      ((M i₀).sum (Matroid.sigma fun j : {i : ι // i ≠ i₀} ↦ M j.val)).E :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨⟨i, x⟩, hx⟩ ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp [toFun, invFun]
        · simp [toFun, invFun, hi]
      right_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | inl x => simp [toFun, invFun]
        | inr q =>
          rcases q with ⟨⟨j, hj⟩, x⟩
          simp [toFun, invFun, hj] }
  refine Iso.ofForallIndep g fun I ↦ ?_
  have hg_apply : ∀ z : (Matroid.sigma M).E, g z = toFun z := fun _ ↦ rfl
  have hpre_i0 : Sigma.mk i₀ ⁻¹' (Subtype.val '' I) =
      Sum.inl ⁻¹' (Subtype.val '' (g '' I)) := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨⟨i, x'⟩, hix⟩, hI, hEq⟩
      cases hEq
      refine ⟨g ⟨⟨i₀, x⟩, hix⟩, ⟨⟨⟨i₀, x⟩, hix⟩, hI, rfl⟩, ?_⟩
      rw [hg_apply]
      dsimp only [toFun]
      split_ifs with hi
      · rfl
      · exact absurd rfl hi
    · rintro ⟨_, ⟨⟨⟨i, x'⟩, hix⟩, hI, rfl⟩, hEq⟩
      rw [hg_apply] at hEq
      dsimp only [toFun] at hEq
      split_ifs at hEq with hi
      subst hi
      cases hEq
      exact ⟨_, hI, rfl⟩
  have hpre_ne : ∀ j : {i : ι // i ≠ i₀},
      Sigma.mk j.val ⁻¹' (Subtype.val '' I) =
      Sigma.mk j ⁻¹' (Sum.inr ⁻¹' (Subtype.val '' (g '' I))) := by
    intro j
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨⟨i, x'⟩, hix⟩, hI, hEq⟩
      cases hEq
      refine ⟨g ⟨⟨j.val, x⟩, hix⟩, ⟨⟨⟨j.val, x⟩, hix⟩, hI, rfl⟩, ?_⟩
      rw [hg_apply]
      dsimp only [toFun]
      split_ifs with hi
      · exact absurd hi j.property
      · rfl
    · rintro ⟨_, ⟨⟨⟨i, x'⟩, hix⟩, hI, rfl⟩, hEq⟩
      rw [hg_apply] at hEq
      dsimp only [toFun] at hEq
      split_ifs at hEq with hi
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
      obtain ⟨hEq1, hEq2⟩ := hEq
      have hjEq : i = j.val := congr_arg Subtype.val hEq1
      subst hjEq
      simp only [heq_eq_eq] at hEq2
      subst hEq2
      exact ⟨_, hI, rfl⟩
  rw [sum_indep_iff, sigma_indep_iff, sigma_indep_iff]
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [← hpre_i0]; exact h i₀
    · rw [← hpre_ne j]; exact h j.val
  · rintro ⟨h0, h1⟩ i
    by_cases hi : i = i₀
    · subst hi; rw [hpre_i0]; exact h0
    · rw [hpre_ne ⟨i, hi⟩]; exact h1 ⟨i, hi⟩

private theorem sigma_tuttePoly_aux :
    ∀ (n : ℕ) (ι : Type*) [Fintype ι] (α : ι → Type*) (M : (i : ι) → Matroid (α i))
      [∀ i, (M i).Finite], Fintype.card ι = n →
      (Matroid.sigma M).tuttePoly = ∏ i : ι, (M i).tuttePoly := by
  classical
  intro n
  induction n with
  | zero =>
    intro ι _ α M _ hcard
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hE : (Matroid.sigma M).E = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨i, _⟩ _
      exact hempty.elim i
    rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    intro ι _ α M _ hcard
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.succ_pos n)
    have hsub_card : Fintype.card {i : ι // i ≠ i₀} = n := by
      have hcard_erase : (Finset.univ.erase i₀ : Finset ι).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
        exact Nat.add_sub_cancel n 1
      let e : {i : ι // i ≠ i₀} ≃ (Finset.univ.erase i₀ : Finset ι) :=
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      refine (Fintype.card_congr e).trans ?_
      rw [Fintype.card_coe, hcard_erase]
    rw [(sigmaSplitIso M i₀).tuttePoly_eq, sum_tuttePoly,
      ih {i : ι // i ≠ i₀} (fun j ↦ α j.val) (fun j ↦ M j.val) hsub_card,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (M i).tuttePoly) (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_bij (fun j _ ↦ j.val)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl

/-- Multiplicativity of the Tutte polynomial under finite-indexed sigma sums `Matroid.sigma`. -/
theorem sigma_tuttePoly {ι : Type*} [Fintype ι] {α : ι → Type*}
    (M : (i : ι) → Matroid (α i)) [∀ i, (M i).Finite] :
    (Matroid.sigma M).tuttePoly = ∏ i : ι, (M i).tuttePoly :=
  sigma_tuttePoly_aux (Fintype.card ι) ι α M rfl

/-- Multiplicativity of the Tutte polynomial under same-type finite-indexed direct sums
`Matroid.sum'`. -/
@[simp] theorem sum'_tuttePoly {α ι : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] : (Matroid.sum' M).tuttePoly = ∏ i : ι, (M i).tuttePoly := by
  have hiso : (Matroid.sigma M).Iso (Matroid.sum' M) := Iso.ofEquiv rfl
  rw [← hiso.tuttePoly_eq, sigma_tuttePoly]

/-- Any uniform matroid `unifOn E r` on a finite ground set `E` is isomorphic to
`unif r E.ncard`. -/
theorem unifOn_isIso_unif {α : Type*} {E : Set α} (hE : E.Finite) (r : ℕ) :
    (unifOn E r).IsIso (unif r E.ncard) := by
  let _ : Fintype E := hE.fintype
  have hcard : Fintype.card E = E.ncard := Set.fintypeCard_eq_ncard E
  let eFin : E ≃ Fin E.ncard := Fintype.equivFinOfCardEq hcard
  let f : (unifOn E r).E ≃ (unif r E.ncard).E :=
    { toFun := fun x ↦ ⟨eFin x, mem_univ _⟩
      invFun := fun y ↦ eFin.symm y.val
      left_inv := fun x ↦ eFin.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eFin.apply_symm_apply y.val) }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub : ((↑) '' I : Set α) ⊆ E := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
  have hcard_eq :
      (((↑) '' (f '' I) : Set (Fin E.ncard))).encard = (((↑) '' I : Set α)).encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right hsub, hcard_eq]

/-- Every finite matroid `M : Matroid α` is isomorphic to a matroid on `Fin n` with full ground
set `Set.univ`. -/
theorem exists_iso_fin_univ {α : Type*} (M : Matroid α) [M.Finite] :
    ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = univ ∧ M.IsIso N := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let n := Fintype.card M.E
  let eFin : M.E ≃ Fin n := Fintype.equivFin M.E
  let N : Matroid (Fin n) := (M.restrictSubtype M.E).mapEquiv eFin
  have hNE : N.E = univ := by
    ext i
    simp only [N, mapEquiv_ground_eq, restrictSubtype_ground, mem_image, mem_univ, true_and,
      iff_true]
    exact ⟨eFin.symm i, eFin.apply_symm_apply i⟩
  let g : M.E ≃ N.E :=
    { toFun := fun x ↦ ⟨eFin x, hNE ▸ mem_univ _⟩
      invFun := fun y ↦ eFin.symm y.val
      left_inv := fun x ↦ eFin.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eFin.apply_symm_apply y.val) }
  refine ⟨n, N, hNE, ⟨Iso.ofForallIndep g fun I ↦ ?_⟩⟩
  have himg : (↑) '' (g '' I) = eFin '' I := by
    rw [image_image]
    rfl
  rw [himg, show N.Indep (eFin '' I) ↔ (M.restrictSubtype M.E).Indep I by
    simp [N, eFin.symm_image_image], restrictSubtype_indep_iff]

end SumIso

/-! ### 2. Duality Evaluation Switches, Degenerate Ranks, and `removeLoops` -/

section EvalAndRank

variable {α β : Type*} {M N : Matroid α}

/-- Ring-polymorphic Whitney duality switch for Tutte evaluations:
`T_{M^*}(x, y) = T_M(y, x)`. -/
theorem aeval_tuttePoly_dual {R : Type*} [CommRing R] [M.Finite] (x y : R) :
    MvPolynomial.aeval ![x, y] M✶.tuttePoly = MvPolynomial.aeval ![y, x] M.tuttePoly := by
  rw [dual_tuttePoly, MvPolynomial.aeval_rename]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Integer Whitney duality switch for Tutte evaluations: `T_{M^*}(x, y) = T_M(y, x)`. -/
theorem eval_tuttePoly_dual [M.Finite] (x y : ℤ) :
    MvPolynomial.eval ![x, y] M✶.tuttePoly = MvPolynomial.eval ![y, x] M.tuttePoly := by
  simpa only [← MvPolynomial.aeval_eq_eval] using
    aeval_tuttePoly_dual (R := ℤ) (M := M) x y

/-- The Tutte polynomial of a finite loopy matroid `loopyOn E` is `y ^ E.ncard`. -/
theorem loopyOn_tuttePoly {E : Set α} (hE : E.Finite) :
    (loopyOn E).tuttePoly = (MvPolynomial.X 1) ^ E.ncard := by
  have hiso : (loopyOn E).IsIso (unif 0 E.ncard) := by
    simpa [unifOn_zero] using unifOn_isIso_unif hE 0
  rw [hiso.some.tuttePoly_eq, unif_zero_tuttePoly]

/-- The Tutte polynomial of a finite free matroid `freeOn E` is `x ^ E.ncard`. -/
theorem freeOn_tuttePoly {E : Set α} (hE : E.Finite) :
    (freeOn E).tuttePoly = (MvPolynomial.X 0) ^ E.ncard := by
  have h := unifOn_isIso_unif hE E.ncard
  rw [unifOn_eq_freeOn hE.cast_ncard_eq.ge] at h
  rw [h.some.tuttePoly_eq, unif_self_tuttePoly]

/-- Every finite rank-`0` matroid has Tutte polynomial `y ^ M.E.ncard`. -/
theorem tuttePoly_of_rank_eq_zero [M.Finite] (hr : M.rank = 0) :
    M.tuttePoly = (MvPolynomial.X 1) ^ M.E.ncard := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBcard : B.ncard = 0 := hB.ncard_eq_rank.trans hr
  have hB0 : B = ∅ := (ncard_eq_zero (M.set_finite B hB.subset_ground)).mp hBcard
  have hM : M = loopyOn M.E := eq_loopyOn_iff_loops.mpr ⟨by
    have hcl := hB.closure_eq
    rwa [hB0, closure_empty] at hcl, rfl⟩
  nth_rw 1 [hM]
  exact loopyOn_tuttePoly M.ground_finite

/-- Every finite matroid of full rank `M.rank = M.E.ncard` has Tutte polynomial `x ^ M.E.ncard`. -/
theorem tuttePoly_of_rank_eq_ncard [M.Finite] (hr : M.rank = M.E.ncard) :
    M.tuttePoly = (MvPolynomial.X 0) ^ M.E.ncard := by
  have hdr : M✶.rank = 0 := by
    have h := M.rank_add_dual_rank
    omega
  have hdual := tuttePoly_of_rank_eq_zero (M := M✶) hdr
  rw [dual_tuttePoly, dual_ground] at hdual
  have hswap := congr_arg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) hdual
  have hcomp : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id, map_pow,
    MvPolynomial.rename_X, Equiv.swap_apply_right] at hswap
  exact hswap

/-- Looplessness is invariant under matroid isomorphism. -/
theorem Iso.loopless_iff {N : Matroid β} (e : M.Iso N) : M.Loopless ↔ N.Loopless := by
  rw [loopless_iff_forall_isCircuit, loopless_iff_forall_isCircuit]
  constructor
  · intro h C hC
    have hCE : C ⊆ N.E := hC.subset_ground
    have hpre : M.IsCircuit (e.symm.image C) := (e.symm.isCircuit_image_iff hCE).mpr hC
    have hnt := h _ hpre
    have hcard : 1 < (e.symm.image C).encard := one_lt_encard_iff_nontrivial.mpr hnt
    rw [e.symm.encard_image hCE] at hcard
    exact one_lt_encard_iff_nontrivial.mp hcard
  · intro h C hC
    have hCE : C ⊆ M.E := hC.subset_ground
    have himg : N.IsCircuit (e.image C) := (e.isCircuit_image_iff hCE).mpr hC
    have hnt := h _ himg
    have hcard : 1 < (e.image C).encard := one_lt_encard_iff_nontrivial.mpr hnt
    rw [e.encard_image hCE] at hcard
    exact one_lt_encard_iff_nontrivial.mp hcard

/-- `M.removeLoops` is finite whenever `M` is finite. -/
scoped instance instFiniteRemoveLoops (M : Matroid α) [M.Finite] : M.removeLoops.Finite :=
  ⟨M.ground_finite.subset fun _ h ↦ h.mem_ground⟩

/-- Deleting all loops preserves natural-number rank: `M.removeLoops.rank = M.rank`. -/
@[simp] theorem removeLoops_rank (M : Matroid α) : M.removeLoops.rank = M.rank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hB' : M.removeLoops.IsBase B := by simpa [removeLoops_isBase_eq] using hB
  rw [← hB'.ncard_eq_rank, ← hB.ncard_eq_rank]

/-- Ground-set cardinality split across `M.removeLoops` and `M.loops`. -/
theorem removeLoops_ncard_add_loops_ncard (M : Matroid α) [M.Finite] :
    M.removeLoops.E.ncard + M.loops.ncard = M.E.ncard := by
  rw [removeLoops_ground_eq, ← compl_loops_eq]
  exact ncard_sdiff_add_ncard_of_subset M.loops_subset_ground M.ground_finite

/-- `M.removeLoops` inherits dual looplessness from `M`. -/
lemma removeLoops_dual_loopless (M : Matroid α) [M✶.Loopless] : M.removeLoops✶.Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e _ hl
  rw [dual_isLoop_iff_isColoop, isColoop_iff_forall_mem_isBase] at hl
  have hcol : M.IsColoop e :=
    isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ hl (by simpa [removeLoops_isBase_eq] using hB)
  exact (loopless_iff_forall_not_isLoop.mp ‹M✶.Loopless› e hcol.mem_ground) hcol.dual_isLoop

/-- The set of loops `M.loops` is a separator of `M`. -/
lemma loops_isSeparator (M : Matroid α) : M.IsSeparator M.loops := by
  rw [isSeparator_iff_forall_isCircuit]
  refine ⟨M.loops_subset_ground, fun C hC ↦ ?_⟩
  rcases C.subsingleton_or_nontrivial with hsub | hnt
  · obtain ⟨e, he⟩ := hC.nonempty
    obtain rfl := hsub.eq_singleton_of_mem he
    exact Or.inl (singleton_subset_iff.mpr (singleton_isCircuit.mp hC))
  · exact Or.inr <| disjoint_right.mpr fun e he heC ↦
      (hC.isNonloop_of_mem hnt heC).not_isLoop he

/-- Factoring out all loops multiplies the Tutte polynomial by `y ^ M.loops.ncard`:
`T_M(x, y) = y^{|loops(M)|} T_{M.removeLoops}(x, y)`. -/
theorem removeLoops_tuttePoly (M : Matroid α) [M.Finite] :
    M.tuttePoly = (MvPolynomial.X 1) ^ M.loops.ncard * M.removeLoops.tuttePoly := by
  have hsep := (loops_isSeparator M).tuttePoly_eq_mul
  rw [restrict_subset_loops_eq Subset.rfl, loopyOn_tuttePoly (M.ground_finite.subset
    M.loops_subset_ground), compl_loops_eq, ← removeLoops_eq_restrict] at hsep
  exact hsep

end EvalAndRank

/-! ### 3. Simplification `y = 0` Invariance and Cocircuit High-`y`-Degree Expansions -/

section SimplificationAndCocircuits

variable {α : Type*} {M : Matroid α}

private lemma exists_parallel_mem_simplificationGround [M.Loopless]
    {z : α} (hz : z ∈ M.E \ M.simplificationGround) :
    ∃ s ∈ M.simplificationGround, M.IsCircuit {z, s} := by
  have hznl : M.IsNonloop z := M.isNonloop_of_loopless hz.1
  let F : M.Flat := Flat.ofClosure M {z}
  have hzF : z ∈ (F : Set α) := M.mem_closure_self z hz.1
  have hcl : M.closure ((F : Set α) ∩ M.simplificationGround) = (F : Set α) :=
    closure_inter_simplificationGround M F
  have hne : ((F : Set α) ∩ M.simplificationGround).Nonempty := by
    by_contra hemp
    have hemp_cl : M.closure ∅ = ∅ := M.loops_eq_empty
    rw [not_nonempty_iff_eq_empty.mp hemp, hemp_cl] at hcl
    have hmem := hzF
    rw [← hcl] at hmem
    exact notMem_empty z hmem
  obtain ⟨s, hsF, hsS⟩ := hne
  have hzs : z ≠ s := fun hEq ↦ hz.2 (hEq ▸ hsS)
  have hcl_eq : M.closure {z} = M.closure {s} := by
    have hscl : s ∈ M.closure {z} := hsF
    exact ((isNonloop_of_mem_simplificationGround hsS).closure_eq_of_mem_closure hscl).symm
  exact ⟨s, hsS, (hznl.closure_eq_closure_iff_isCircuit_of_ne hzs).mp hcl_eq⟩

/-- Restricting away parallel copies of existing elements preserves `T_M(x, 0)`. -/
theorem aeval_tuttePoly_restrict_zero_right {R : Type*} [CommRing R] [M.Finite] {S : Set α}
    (hSE : S ⊆ M.E) (hpar : ∀ x ∈ M.E \ S, ∃ s ∈ S, M.IsCircuit {x, s}) (x : R) :
    MvPolynomial.aeval ![x, 0] M.tuttePoly = MvPolynomial.aeval ![x, 0] (M ↾ S).tuttePoly := by
  suffices h : ∀ (k : ℕ) (M : Matroid α) [M.Finite], S ⊆ M.E →
      (M.E \ S).ncard = k → (∀ y ∈ M.E \ S, ∃ s ∈ S, M.IsCircuit {y, s}) →
      MvPolynomial.aeval ![x, 0] M.tuttePoly = MvPolynomial.aeval ![x, 0] (M ↾ S).tuttePoly from
    h (M.E \ S).ncard M hSE rfl hpar
  intro k
  induction k with
  | zero =>
    intro M _ hSE hcard _
    have hdiff : M.E \ S = ∅ := (ncard_eq_zero M.ground_finite.sdiff).mp hcard
    have hEq : S = M.E := Subset.antisymm hSE fun z hz ↦ by
      by_contra hzS
      have hmem : z ∈ M.E \ S := ⟨hz, hzS⟩
      rw [hdiff] at hmem
      exact notMem_empty z hmem
    rw [hEq, restrict_ground_eq_self]
  | succ k ih =>
    intro M _ hSE hcard hpar
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E \ S) (by omega)
    obtain ⟨s, hsS, hC⟩ := hpar e he
    have hes : e ≠ s := fun hEq ↦ he.2 (hEq ▸ hsS)
    have h1lt : 1 < ({e, s} : Set α).encard := by
      rw [encard_pair hes]
      decide
    have henl : M.IsNonloop e := hC.isNonloop_of_mem_of_one_lt_card h1lt (mem_insert e {s})
    have henc : ¬ M.IsColoop e := hC.not_isColoop_of_mem (mem_insert e {s})
    have hcon_loop : (M ／ {e}).IsLoop s := by
      rw [← singleton_dep, dep_iff, contract_ground, singleton_subset_iff]
      refine ⟨fun hi ↦ ?_, ⟨hSE hsS, hes.symm⟩⟩
      rw [henl.contractElem_indep_iff] at hi
      exact hC.not_indep hi.2
    have hcon_zero : MvPolynomial.aeval ![x, 0] (M ／ {e}).tuttePoly = 0 := by
      rw [hcon_loop.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul]
    rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he.1 henl.not_isLoop henc,
      map_add, hcon_zero, add_zero]
    have hSE_del : S ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact subset_sdiff_singleton hSE he.2
    have hdiff_del : ((M ＼ {e}).E \ S).ncard = k := by
      have hset : (M ＼ {e}).E \ S = (M.E \ S) \ {e} := by
        rw [delete_ground]
        ext z
        simp only [mem_sdiff, mem_singleton_iff]
        tauto
      rw [hset]
      have hstep := ncard_sdiff_singleton_add_one he M.ground_finite.sdiff
      omega
    have hpar_del : ∀ y ∈ (M ＼ {e}).E \ S, ∃ s' ∈ S, (M ＼ {e}).IsCircuit {y, s'} := by
      rintro y ⟨⟨hyE, hye⟩, hyS⟩
      obtain ⟨s', hs'S, hCy⟩ := hpar y ⟨hyE, hyS⟩
      refine ⟨s', hs'S, delete_isCircuit_iff.mpr ⟨hCy, ?_⟩⟩
      rw [disjoint_singleton_right]
      rintro (rfl | rfl)
      · exact hye rfl
      · exact he.2 hs'S
    have hres : (M ＼ {e}) ↾ S = M ↾ S := by
      rw [delete_eq_restrict]
      exact M.restrict_restrict_eq (by simpa [delete_ground] using hSE_del)
    rw [ih (M ＼ {e}) hSE_del hdiff_del hpar_del, hres]

/-- For every loopless finite matroid `M`, `T_M(x, 0) = T_{M.simplification}(x, 0)`. -/
theorem Loopless.aeval_tuttePoly_simplification_zero_right {R : Type*} [CommRing R]
    [M.Finite] [M.Loopless] (x : R) :
    MvPolynomial.aeval ![x, 0] M.tuttePoly =
      MvPolynomial.aeval ![x, 0] M.simplification.tuttePoly := by
  rw [simplification_def]
  exact aeval_tuttePoly_restrict_zero_right M.simplificationGround_subset
    (fun _ hz ↦ exists_parallel_mem_simplificationGround hz) x

private lemma tuttePoly_y_degree_le [M.Finite] {μ : Fin 2 →₀ ℕ} (hμ : μ ∈ M.tuttePoly.support) :
    μ 1 ≤ M.E.ncard - M.rank := by
  suffices h : ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      ∀ μ ∈ M.tuttePoly.support, μ 1 ≤ M.E.ncard - M.rank from
    h M.E.ncard M le_rfl μ hμ
  intro n
  induction n with
  | zero =>
    intro M _ hle μ hμ
    have hE : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp (by omega)
    rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, MvPolynomial.support_one] at hμ
    rw [Finset.mem_singleton.mp hμ]
    simp
  | succ n ih =>
    intro M _ hle μ hμ
    rcases eq_or_lt_of_le hle with hcard | hlt
    · obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E) (by omega)
      have hdel_le : (M ＼ {e}).E.ncard ≤ n := by
        have h := ncard_sdiff_singleton_add_one he M.ground_finite
        rw [delete_ground]; omega
      have hcon_le : (M ／ {e}).E.ncard ≤ n := by
        have h := ncard_sdiff_singleton_add_one he M.ground_finite
        rw [contract_ground]; omega
      have hdel_card : (M ＼ {e}).E.ncard + 1 = M.E.ncard := by
        rw [delete_ground]; exact ncard_sdiff_singleton_add_one he M.ground_finite
      by_cases hl : M.IsLoop e
      · rw [hl.tuttePoly_eq, MvPolynomial.support_X_mul, Finset.mem_map] at hμ
        obtain ⟨ν, hν, hEq⟩ := hμ
        have hμ_eq : Finsupp.single (1 : Fin 2) 1 + ν = μ := hEq
        subst hμ_eq
        have h1 := ih (M ＼ {e}) hdel_le ν hν
        have hrank_del : (M ＼ {e}).rank = M.rank :=
          deleteElem_rank_eq_of_not_isColoop hl.not_isColoop
        have hle_ground : (M ＼ {e}).rank ≤ (M ＼ {e}).E.ncard := by
          rw [← rk_ground]; exact rk_le_ncard (M ＼ {e}).ground_finite
        rw [add_apply, Finsupp.single_eq_same]
        omega
      · by_cases hc : M.IsColoop e
        · rw [hc.tuttePoly_eq, MvPolynomial.support_X_mul, Finset.mem_map] at hμ
          obtain ⟨ν, hν, hEq⟩ := hμ
          have hμ_eq : Finsupp.single (0 : Fin 2) 1 + ν = μ := hEq
          subst hμ_eq
          have h1 := ih (M ／ {e}) hcon_le ν hν
          have hrank_con : (M ／ {e}).rank + 1 = M.rank := hc.isNonloop.contractElem_rank_add_one_eq
          have hcon_card : (M ／ {e}).E.ncard + 1 = M.E.ncard := by
            rw [contract_ground]; exact ncard_sdiff_singleton_add_one he M.ground_finite
          rw [add_apply, Finsupp.single_eq_of_ne (by decide)]
          omega
        · rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc] at hμ
          rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hμ' | hμ'
          · have h1 := ih (M ＼ {e}) hdel_le μ hμ'
            rw [deleteElem_rank_eq_of_not_isColoop hc] at h1
            omega
          · have h1 := ih (M ／ {e}) hcon_le μ hμ'
            have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hl
            have hrank_con : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
            have hcon_card : (M ／ {e}).E.ncard + 1 = M.E.ncard := by
              rw [contract_ground]; exact ncard_sdiff_singleton_add_one he M.ground_finite
            omega
    · exact ih M (Nat.lt_succ_iff.mp hlt) μ hμ

/-- If `1 ≤ M.rank` and every cocircuit of a finite matroid `M` has size at least `m`, then
`M.rank + m - 1 ≤ M.E.ncard`. -/
theorem rank_add_sub_one_le_ncard_of_forall_isCocircuit [M.Finite] (hr : 1 ≤ M.rank)
    {m : ℕ} (hm : ∀ K, M.IsCocircuit K → m ≤ K.ncard) : M.rank + m - 1 ≤ M.E.ncard := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBne : B.Nonempty := nonempty_of_ncard_ne_zero (hB.ncard_eq_rank ▸ by omega)
  obtain ⟨b, hb⟩ := hBne
  let K := M.E \ M.closure (B \ {b})
  have hK : M.IsCocircuit K := hB.compl_closure_sdiff_singleton_isCocircuit hb
  have hmK : m ≤ K.ncard := hm K hK
  have hKsub : K ⊆ M.E \ (B \ {b}) := sdiff_subset_sdiff_right (M.subset_closure _
    (sdiff_subset.trans hB.subset_ground))
  have hKle : K.ncard ≤ (M.E \ (B \ {b})).ncard := ncard_le_ncard hKsub M.ground_finite.sdiff
  have hBs : (B \ {b}).ncard + 1 = B.ncard :=
    ncard_sdiff_singleton_add_one hb (M.set_finite B hB.subset_ground)
  have hdiff : (M.E \ (B \ {b})).ncard + (B \ {b}).ncard = M.E.ncard :=
    ncard_sdiff_add_ncard_of_subset (sdiff_subset.trans hB.subset_ground) M.ground_finite
  have hBr : B.ncard = M.rank := hB.ncard_eq_rank
  omega

private lemma unif_rank_one_tuttePoly_split {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (unif 1 n).tuttePoly =
      (∑ j ∈ Finset.range (m - 1),
        (Nat.choose (1 + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - 1 - j)) +
      (MvPolynomial.X 0 + ∑ j ∈ Finset.Icc 1 (n - m), MvPolynomial.X 1 ^ j) := by
  rw [unif_tuttePoly_eq (by omega) (by omega)]
  have hx : ∑ i ∈ Finset.Icc 1 1,
      (Nat.choose (n - i - 1) (n - 1 - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ i =
      MvPolynomial.X 0 := by
    simp
  have hy : ∑ j ∈ Finset.Icc 1 (n - 1),
      (Nat.choose (n - j - 1) (1 - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ j =
      ∑ j ∈ Finset.Icc 1 (n - 1), MvPolynomial.X 1 ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hx, hy]
  have hsplit : ∑ j ∈ Finset.Icc 1 (n - 1), MvPolynomial.X (R := ℤ) (1 : Fin 2) ^ j =
      (∑ j ∈ Finset.Icc 1 (n - m), MvPolynomial.X (R := ℤ) (1 : Fin 2) ^ j) +
      ∑ j ∈ Finset.Icc (n - m + 1) (n - 1), MvPolynomial.X (R := ℤ) (1 : Fin 2) ^ j := by
    have hunion : Finset.Icc 1 (n - 1) =
        Finset.Icc 1 (n - m) ∪ Finset.Icc (n - m + 1) (n - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (n - m)) (Finset.Icc (n - m + 1) (n - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hbij : ∑ j ∈ Finset.range (m - 1),
      (Nat.choose (1 + j - 1) j : MvPolynomial (Fin 2) ℤ) *
        MvPolynomial.X 1 ^ (n - 1 - j) =
      ∑ k ∈ Finset.Icc (n - m + 1) (n - 1), MvPolynomial.X 1 ^ k := by
    refine Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, one_mul]
  rw [hsplit, ← hbij]
  abel

private lemma tuttePoly_y_expansion_of_isLoop [M.Finite] {e : α} (he : M.IsLoop e)
    (hr : 1 ≤ M.rank) {m : ℕ} (hm2 : 2 ≤ m) (hK : ∀ K, M.IsCocircuit K → m ≤ K.ncard)
    (ih : ∀ (N : Matroid α) [N.Finite], N.E.ncard < M.E.ncard → 1 ≤ N.rank →
      (∀ K, N.IsCocircuit K → m ≤ K.ncard) →
      ∃ p : MvPolynomial (Fin 2) ℤ,
        N.tuttePoly =
          (∑ j ∈ Finset.range (m - 1),
            (Nat.choose (N.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
              MvPolynomial.X 1 ^ (N.E.ncard - N.rank - j)) + p ∧
          (∀ μ, 0 ≤ p.coeff μ) ∧
          (∀ μ ∈ p.support, μ 1 ≤ N.E.ncard - N.rank - (m - 1))) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      M.tuttePoly =
        (∑ j ∈ Finset.range (m - 1),
          (Nat.choose (M.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
            MvPolynomial.X 1 ^ (M.E.ncard - M.rank - j)) + p ∧
        (∀ μ, 0 ≤ p.coeff μ) ∧
        (∀ μ ∈ p.support, μ 1 ≤ M.E.ncard - M.rank - (m - 1)) := by
  have hdel_card : (M ＼ {e}).E.ncard + 1 = M.E.ncard := by
    rw [delete_ground]
    exact ncard_sdiff_singleton_add_one he.mem_ground M.ground_finite
  have hr_del : (M ＼ {e}).rank = M.rank :=
    deleteElem_rank_eq_of_not_isColoop he.not_isColoop
  have hK_del : ∀ K, (M ＼ {e}).IsCocircuit K → m ≤ K.ncard := fun K hKc ↦ by
    refine hK K ?_
    rw [isCocircuit_def, dual_delete] at hKc
    have hce : M✶.IsColoop e := he.dual_isColoop
    have hdel_eq : M✶ ／ {e} = M✶ ＼ {e} :=
      contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hce)
    rw [hdel_eq] at hKc
    exact hKc.of_delete
  have hbnd_del : (M ＼ {e}).rank + m - 1 ≤ (M ＼ {e}).E.ncard :=
    rank_add_sub_one_le_ncard_of_forall_isCocircuit (by omega) hK_del
  obtain ⟨p, hpEq, hp_pos, hp_deg⟩ :=
    ih (M ＼ {e}) (by omega) (by omega) hK_del
  refine ⟨MvPolynomial.X 1 * p, ?_, fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [he.tuttePoly_eq, hpEq, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m - 1 := Finset.mem_range.mp hj
    rw [hr_del, mul_left_comm, ← pow_succ']
    congr 2
    omega
  · rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · exact hp_pos _
    · exact le_rfl
  · rw [MvPolynomial.support_X_mul, Finset.mem_map] at hμ
    obtain ⟨ν, hν, hEq⟩ := hμ
    have hμ_eq : Finsupp.single (1 : Fin 2) 1 + ν = μ := hEq
    subst hμ_eq
    have h1 := hp_deg ν hν
    rw [add_apply, Finsupp.single_eq_same]
    omega

private lemma tuttePoly_y_expansion_of_loopless_rank_one [M.Finite] [M.Loopless]
    (hr1 : M.rank = 1) {m : ℕ} (hm2 : 2 ≤ m)
    (hK : ∀ K, M.IsCocircuit K → m ≤ K.ncard) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      M.tuttePoly =
        (∑ j ∈ Finset.range (m - 1),
          (Nat.choose (M.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
            MvPolynomial.X 1 ^ (M.E.ncard - M.rank - j)) + p ∧
        (∀ μ, 0 ≤ p.coeff μ) ∧
        (∀ μ ∈ p.support, μ 1 ≤ M.E.ncard - M.rank - (m - 1)) := by
  have hM : M = unifOn M.E 1 :=
    eq_unifOn_of_loopless_rank_eq_one (loopless_iff_forall_not_isLoop.mp ‹M.Loopless›) hr1
  have hmn : m ≤ M.E.ncard := by
    have := rank_add_sub_one_le_ncard_of_forall_isCocircuit (by omega) hK
    omega
  have hiso : M.Iso (unif 1 M.E.ncard) := by
    have h := unifOn_isIso_unif M.ground_finite 1
    rw [← hM] at h
    exact h.some
  refine ⟨MvPolynomial.X 0 + ∑ j ∈ Finset.Icc 1 (M.E.ncard - m), MvPolynomial.X 1 ^ j,
    ?_, fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [hiso.tuttePoly_eq, unif_rank_one_tuttePoly_split hm2 hmn, hr1]
  · rw [AddMonoidAlgebra.coeff_add, add_apply]
    refine add_nonneg ?_ ?_
    · rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num
    · rw [MvPolynomial.coeff_sum]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [MvPolynomial.coeff_X_pow]; split_ifs <;> norm_num
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hμ0 | hμ1
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hμ0
      split_ifs at hμ0 with hEq
      · subst hEq
        simp
      · norm_num at hμ0
    · obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ1)
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_pow] at hmem
      split_ifs at hmem with hEq
      · subst hEq
        rw [Finsupp.single_eq_same, hr1]
        have := (Finset.mem_Icc.mp hj).2
        omega
      · norm_num at hmem

private lemma tuttePoly_y_expansion_pascal_sum {n r nc rc nd m : ℕ}
    (hr : 1 ≤ r) (hm3 : 3 ≤ m) (hnc : nc + 1 = n) (hrc : rc + 1 = r)
    (hnd : nd + 1 = n) (p_con p_del : MvPolynomial (Fin 2) ℤ) :
    ((∑ j ∈ Finset.range (m - 1 - 1),
        (Nat.choose (r + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (nd - r - j)) + p_del) +
      ((∑ j ∈ Finset.range (m - 1),
        (Nat.choose (rc + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (nc - rc - j)) + p_con) =
      (∑ j ∈ Finset.range (m - 1),
        (Nat.choose (r + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - j)) + (p_con + p_del) := by
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  have hcon_split :
      (∑ j ∈ Finset.range (m - 1),
        (Nat.choose (rc + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (nc - rc - j)) =
      MvPolynomial.X 1 ^ (n - r) +
      ∑ k ∈ Finset.range (m - 2),
        (Nat.choose (r + k - 1) (k + 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - (k + 1)) := by
    rw [hm1, Finset.sum_range_succ']
    have hexp0 : nc - rc = n - r := by omega
    have h0 : (Nat.choose (rc + 0 - 1) 0 : MvPolynomial (Fin 2) ℤ) *
        MvPolynomial.X 1 ^ (nc - rc - 0) = MvPolynomial.X 1 ^ (n - r) := by
      rw [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hexp0]
    rw [h0, add_comm]
    refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hr1 : rc + (k + 1) - 1 = r + k - 1 := by omega
    have he1 : nc - rc - (k + 1) = n - r - (k + 1) := by omega
    rw [hr1, he1]
  have hdel_rew :
      (∑ j ∈ Finset.range (m - 1 - 1),
        (Nat.choose (r + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (nd - r - j)) =
      ∑ k ∈ Finset.range (m - 2),
        (Nat.choose (r + k - 1) k : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - (k + 1)) := by
    rw [show m - 1 - 1 = m - 2 by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show nd - r - k = n - r - (k + 1) by omega]
  have hrhs_split :
      (∑ j ∈ Finset.range (m - 1),
        (Nat.choose (r + j - 1) j : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - j)) =
      MvPolynomial.X 1 ^ (n - r) +
      ∑ k ∈ Finset.range (m - 2),
        (Nat.choose (r + k) (k + 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - (k + 1)) := by
    rw [hm1, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [add_comm]
    refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [show r + (k + 1) - 1 = r + k by omega]
  have hcomb :
      (∑ k ∈ Finset.range (m - 2),
        (Nat.choose (r + k - 1) k : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - (k + 1))) +
      (∑ k ∈ Finset.range (m - 2),
        (Nat.choose (r + k - 1) (k + 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - (k + 1))) =
      ∑ k ∈ Finset.range (m - 2),
        (Nat.choose (r + k) (k + 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (n - r - (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : Nat.choose (r + k - 1) k + Nat.choose (r + k - 1) (k + 1) =
        Nat.choose (r + k) (k + 1) := by
      have hcc := (Nat.choose_succ_succ (r + k - 1) k).symm
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        show r + k - 1 + 1 = r + k by omega] at hcc
      exact hcc
    rw [← add_mul, ← Nat.cast_add, hc]
  rw [hdel_rew, hcon_split, hrhs_split]
  have hreorder :
      (∑ k ∈ Finset.range (m - 2),
          (Nat.choose (r + k - 1) k : MvPolynomial (Fin 2) ℤ) *
            MvPolynomial.X 1 ^ (n - r - (k + 1))) + p_del +
        (MvPolynomial.X 1 ^ (n - r) +
          (∑ k ∈ Finset.range (m - 2),
            (Nat.choose (r + k - 1) (k + 1) : MvPolynomial (Fin 2) ℤ) *
              MvPolynomial.X 1 ^ (n - r - (k + 1))) + p_con) =
      MvPolynomial.X 1 ^ (n - r) +
        ((∑ k ∈ Finset.range (m - 2),
            (Nat.choose (r + k - 1) k : MvPolynomial (Fin 2) ℤ) *
              MvPolynomial.X 1 ^ (n - r - (k + 1))) +
          ∑ k ∈ Finset.range (m - 2),
            (Nat.choose (r + k - 1) (k + 1) : MvPolynomial (Fin 2) ℤ) *
              MvPolynomial.X 1 ^ (n - r - (k + 1))) + (p_con + p_del) := by
    abel
  rw [hreorder, hcomb]

private lemma tuttePoly_y_expansion_of_loopless_two_le_rank [M.Finite] [M.Loopless]
    (hr2 : 2 ≤ M.rank) {m : ℕ} (hm2 : 2 ≤ m) (hK : ∀ K, M.IsCocircuit K → m ≤ K.ncard)
    (ih : ∀ (N : Matroid α) [N.Finite], N.E.ncard < M.E.ncard → 1 ≤ N.rank →
      ∀ m' : ℕ, 2 ≤ m' → (∀ K, N.IsCocircuit K → m' ≤ K.ncard) →
      ∃ p : MvPolynomial (Fin 2) ℤ,
        N.tuttePoly =
          (∑ j ∈ Finset.range (m' - 1),
            (Nat.choose (N.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
              MvPolynomial.X 1 ^ (N.E.ncard - N.rank - j)) + p ∧
          (∀ μ, 0 ≤ p.coeff μ) ∧
          (∀ μ ∈ p.support, μ 1 ≤ N.E.ncard - N.rank - (m' - 1))) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      M.tuttePoly =
        (∑ j ∈ Finset.range (m - 1),
          (Nat.choose (M.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
            MvPolynomial.X 1 ^ (M.E.ncard - M.rank - j)) + p ∧
        (∀ μ, 0 ≤ p.coeff μ) ∧
        (∀ μ ∈ p.support, μ 1 ≤ M.E.ncard - M.rank - (m - 1)) := by
  have hrank_le : M.rank ≤ M.E.ncard := by
    rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E) (by omega)
  have hnl : M.IsNonloop e := M.isNonloop_of_loopless he
  have hnc : ¬ M.IsColoop e := fun hc ↦ by
    have hle1 := hK {e} hc.isCocircuit
    rw [ncard_singleton] at hle1
    omega
  have hdel_card : (M ＼ {e}).E.ncard + 1 = M.E.ncard := by
    rw [delete_ground]; exact ncard_sdiff_singleton_add_one he M.ground_finite
  have hcon_card : (M ／ {e}).E.ncard + 1 = M.E.ncard := by
    rw [contract_ground]; exact ncard_sdiff_singleton_add_one he M.ground_finite
  have hdel_rank : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hnc
  have hcon_rank : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
  have hK_con : ∀ K, (M ／ {e}).IsCocircuit K → m ≤ K.ncard := fun K hKc ↦ by
    rw [contract_isCocircuit_iff] at hKc
    exact hK K hKc.1
  obtain ⟨p_con, hp_con_eq, hp_con_pos, hp_con_deg⟩ :=
    ih (M ／ {e}) (by omega) (by omega) m hm2 hK_con
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · refine ⟨p_con + (M ＼ {e}).tuttePoly, ?_, fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
    · rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hnl.not_isLoop hnc, hp_con_eq]
      simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [show (M ／ {e}).E.ncard - (M ／ {e}).rank = M.E.ncard - M.rank by omega]
      ring
    · rw [AddMonoidAlgebra.coeff_add, add_apply]
      exact add_nonneg (hp_con_pos μ) (tuttePoly_coeff_nonneg μ)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hμc | hμd
      · have := hp_con_deg μ hμc
        omega
      · have := tuttePoly_y_degree_le hμd
        omega
  · have hK_del : ∀ K, (M ＼ {e}).IsCocircuit K → m - 1 ≤ K.ncard := fun K hKc ↦ by
      rw [isCocircuit_def, dual_delete] at hKc
      obtain ⟨K', hK', hKK', hK'u⟩ := hKc.exists_subset_isCircuit_of_contract
      have hmK' : m ≤ K'.ncard := hK K' hK'
      have hfinK : K'.Finite := M.set_finite K' hK'.subset_ground
      have hle_un : K'.ncard ≤ K.ncard + 1 := by
        have h1 := ncard_le_ncard hK'u (hfinK.subset hKK' |>.union (finite_singleton e))
        have h2 := ncard_union_le K {e}
        rw [ncard_singleton] at h2
        omega
      omega
    obtain ⟨p_del, hp_del_eq, hp_del_pos, hp_del_deg⟩ :=
      ih (M ＼ {e}) (by omega) (by omega) (m - 1) (by omega) hK_del
    refine ⟨p_con + p_del, ?_, fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
    · rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hnl.not_isLoop hnc,
        hp_del_eq, hp_con_eq, hdel_rank]
      exact tuttePoly_y_expansion_pascal_sum (by omega) hm3 hcon_card hcon_rank
        hdel_card p_con p_del
    · rw [AddMonoidAlgebra.coeff_add, add_apply]
      exact add_nonneg (hp_con_pos μ) (hp_del_pos μ)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hμc | hμd
      · have := hp_con_deg μ hμc
        omega
      · have := hp_del_deg μ hμd
        omega

/-- High-`y`-degree expansion of `M.tuttePoly` when `1 ≤ M.rank` and every cocircuit of `M` has
size at least `m ≥ 2`: the top `m - 1` powers of `y` have exact binomial coefficients
`Nat.choose (M.rank + j - 1) j` and remainder polynomial `p` has nonnegative coefficients and
`y`-degree at most `M.E.ncard - M.rank - (m - 1)`. -/
theorem tuttePoly_eq_sum_y_pow_add_of_forall_isCocircuit [M.Finite] (hr : 1 ≤ M.rank)
    {m : ℕ} (hm : 2 ≤ m) (hK : ∀ K, M.IsCocircuit K → m ≤ K.ncard) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      M.tuttePoly =
        (∑ j ∈ Finset.range (m - 1),
          (Nat.choose (M.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
            MvPolynomial.X 1 ^ (M.E.ncard - M.rank - j)) + p ∧
        (∀ μ, 0 ≤ p.coeff μ) ∧
        (∀ μ ∈ p.support, μ 1 ≤ M.E.ncard - M.rank - (m - 1)) := by
  suffices h : ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n → 1 ≤ M.rank →
      ∀ m : ℕ, 2 ≤ m → (∀ K, M.IsCocircuit K → m ≤ K.ncard) →
      ∃ p : MvPolynomial (Fin 2) ℤ,
        M.tuttePoly =
          (∑ j ∈ Finset.range (m - 1),
            (Nat.choose (M.rank + j - 1) j : MvPolynomial (Fin 2) ℤ) *
              MvPolynomial.X 1 ^ (M.E.ncard - M.rank - j)) + p ∧
          (∀ μ, 0 ≤ p.coeff μ) ∧
          (∀ μ ∈ p.support, μ 1 ≤ M.E.ncard - M.rank - (m - 1)) from
    h M.E.ncard M le_rfl hr m hm hK
  intro n
  induction n with
  | zero =>
    intro M _ hle hr
    have hE : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp (by omega)
    rw [ground_eq_empty_iff.mp hE, ← rk_ground, emptyOn_ground, rk_empty] at hr
    omega
  | succ n ih =>
    intro M _ hle hr m hm2 hK
    rcases eq_or_lt_of_le hle with hcard | hlt
    · by_cases hloop : ∃ e, M.IsLoop e
      · obtain ⟨e, he⟩ := hloop
        exact tuttePoly_y_expansion_of_isLoop he hr hm2 hK
          fun N _ hlt' hrN hKN ↦ ih N (by omega) hrN m hm2 hKN
      · push Not at hloop
        have : M.Loopless := loopless_iff_forall_not_isLoop.mpr fun e _ ↦ hloop e
        rcases eq_or_lt_of_le hr with hr1 | hr2
        · exact tuttePoly_y_expansion_of_loopless_rank_one hr1.symm hm2 hK
        · exact tuttePoly_y_expansion_of_loopless_two_le_rank hr2 hm2 hK
            fun N _ hlt' hrN m' hm' hKN ↦ ih N (by omega) hrN m' hm' hKN
    · exact ih M (Nat.lt_succ_iff.mp hlt) hr m hm2 hK

/-- Lower bound on `T_M(0, y)` for `0 ≤ y` when every cocircuit of `M` has size at least `m ≥ 2`
and `1 ≤ M.rank`. -/
theorem aeval_sum_le_aeval_zero_left_of_forall_isCocircuit {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] [M.Finite]
    (hr : 1 ≤ M.rank) {m : ℕ} (hm : 2 ≤ m) (hK : ∀ K, M.IsCocircuit K → m ≤ K.ncard)
    {y : R} (hy : 0 ≤ y) :
    ∑ j ∈ Finset.range (m - 1),
      (Nat.choose (M.rank + j - 1) j : R) * y ^ (M.E.ncard - M.rank - j) ≤
        MvPolynomial.aeval ![0, y] M.tuttePoly := by
  obtain ⟨p, hpEq, hp_pos, _⟩ := tuttePoly_eq_sum_y_pow_add_of_forall_isCocircuit hr hm hK
  rw [hpEq, map_add, map_sum]
  simp only [map_mul, map_natCast, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine le_add_of_nonneg_right ?_
  rw [p.as_sum, map_sum]
  refine Finset.sum_nonneg fun μ _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, eq_intCast]
  refine mul_nonneg (Int.cast_nonneg (hp_pos μ)) ?_
  rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two]
  exact mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg hy _)

/-- Orthant lower bound `y^{n - r} ≤ T_M(0, y)` for every finite coloopless matroid `M` and
`0 ≤ y`. -/
theorem pow_corank_le_aeval_zero_left (M : Matroid α) {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] [M.Finite] [M✶.Loopless]
    {y : R} (hy : 0 ≤ y) :
    y ^ (M.E.ncard - M.rank) ≤ MvPolynomial.aeval ![0, y] M.tuttePoly := by
  by_cases hr0 : M.rank = 0
  · rw [tuttePoly_of_rank_eq_zero hr0, hr0, Nat.sub_zero, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have hm : ∀ K, M.IsCocircuit K → 2 ≤ K.ncard := fun K hK ↦ by
      have hnt := loopless_iff_forall_isCircuit.mp ‹M✶.Loopless› K hK
      have hfin := M.set_finite K hK.subset_ground
      have hlt : 1 < K.encard := one_lt_encard_iff_nontrivial.mpr hnt
      rw [← hfin.cast_ncard_eq, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt
      exact hlt
    simpa using aeval_sum_le_aeval_zero_left_of_forall_isCocircuit (by omega) le_rfl hm hy

/-- Orthant lower bound `x^r ≤ T_M(x, 0)` for every finite loopless matroid `M` and `0 ≤ x`. -/
theorem pow_rank_le_aeval_zero_right (M : Matroid α) {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] [M.Finite] [M.Loopless]
    {x : R} (hx : 0 ≤ x) :
    x ^ M.rank ≤ MvPolynomial.aeval ![x, 0] M.tuttePoly := by
  have _ : M✶✶.Loopless := by simpa [dual_dual] using ‹M.Loopless›
  have h := pow_corank_le_aeval_zero_left M✶ hx
  rw [dual_ground, aeval_tuttePoly_dual] at h
  have hsum := M.rank_add_dual_rank
  rwa [show M.E.ncard - M✶.rank = M.rank by omega] at h

/-- Sharpened lower bound on `T_M(2, 0)` for finite simple matroids:
`2^{r(M)} + (|M| - r(M)) · 2^{r(M) - 1} ≤ T_M(2, 0)`. -/
theorem Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly [M.Finite] [M.Simple] :
    (2 : ℤ) ^ M.rank + ((M.E.ncard - M.rank : ℕ) : ℤ) * (2 : ℤ) ^ (M.rank - 1) ≤
      MvPolynomial.eval ![2, 0] M.tuttePoly := by
  by_cases hfull : M.rank = M.E.ncard
  · rw [hfull, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ← hfull,
      ← MvPolynomial.aeval_eq_eval]
    exact pow_rank_le_aeval_zero_right M (by norm_num)
  · have hrank_lt : M.rank < M.E.ncard := by
      have hle : M.rank ≤ M.E.ncard := by rw [← rk_ground]; exact rk_le_ncard M.ground_finite
      omega
    set N := M✶.removeLoops
    set t := M✶.loops.ncard
    have hN_rank : N.rank = M✶.rank := removeLoops_rank M✶
    have hsum := M.rank_add_dual_rank
    have hN_rank_pos : 1 ≤ N.rank := by omega
    have hN_card : N.E.ncard + t = M.E.ncard := by
      have h := removeLoops_ncard_add_loops_ncard M✶
      rw [dual_ground] at h
      exact h
    have hN_dual_eq : N✶ = M ＼ M.coloops := by
      have h1 : N = M✶ ＼ M✶.loops := (delete_loops_eq_removeLoops M✶).symm
      rw [h1, dual_delete, dual_dual, dual_loops,
        contract_eq_delete_of_subset_coloops Subset.rfl]
    have hN_dual_simple : N✶.Simple := by
      rw [hN_dual_eq, delete_eq_restrict]
      exact Simple.restrict_of_subset sdiff_subset
    have hK3 : ∀ K, N.IsCocircuit K → 3 ≤ K.ncard := fun K hK ↦ by
      change N✶.IsCircuit K at hK
      have hfin := N✶.set_finite K hK.subset_ground
      by_contra hlt
      push Not at hlt
      have henc : K.encard ≤ 2 := by
        rw [← hfin.cast_ncard_eq, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
        omega
      exact hK.not_indep (hN_dual_simple.indep_of_encard_le_two hK.subset_ground henc)
    have hN_bnd := rank_add_sub_one_le_ncard_of_forall_isCocircuit hN_rank_pos hK3
    have hM_ge : M.rank ≥ t + 2 := by omega
    have hN_eval := aeval_sum_le_aeval_zero_left_of_forall_isCocircuit (R := ℤ) hN_rank_pos
      (by omega : 2 ≤ 3) hK3 (y := (2 : ℤ)) (by norm_num)
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.add_sub_cancel, Nat.choose_one_right] at hN_eval
    have hfac : MvPolynomial.eval ![2, 0] M.tuttePoly =
        (2 : ℤ) ^ t * MvPolynomial.aeval ![0, 2] N.tuttePoly := by
      rw [← eval_tuttePoly_dual, removeLoops_tuttePoly M✶, MvPolynomial.eval_mul,
        MvPolynomial.eval_pow, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, MvPolynomial.aeval_eq_eval]
    have hpow_pos : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
    have hmul := mul_le_mul_of_nonneg_left hN_eval hpow_pos
    rw [← hfac] at hmul
    have he1 : t + (N.E.ncard - N.rank) = M.rank := by omega
    have he2 : t + (N.E.ncard - N.rank - 1) = M.rank - 1 := by omega
    have hr1 : N.rank = M.E.ncard - M.rank := by omega
    calc (2 : ℤ) ^ M.rank + ((M.E.ncard - M.rank : ℕ) : ℤ) * (2 : ℤ) ^ (M.rank - 1)
        = (2 : ℤ) ^ t * ((2 : ℤ) ^ (N.E.ncard - N.rank) +
            (N.rank : ℤ) * (2 : ℤ) ^ (N.E.ncard - N.rank - 1)) := by
          rw [mul_add, ← pow_add, he1, ← mul_assoc, mul_comm ((2 : ℤ) ^ t), mul_assoc, ← pow_add,
            he2, hr1]
      _ ≤ MvPolynomial.eval ![2, 0] M.tuttePoly := hmul

end SimplificationAndCocircuits

/-! ### 4. Base-Count Upper Bounds -/

section BaseUpperBounds

variable {α : Type*} {M : Matroid α}

private lemma coe_baseFinset_bijOn [M.Finite]
    [DecidablePred fun s : Finset α ↦ M.IsBase (s : Set α)] :
    BijOn (fun s : Finset α ↦ (s : Set α))
      (((M.ground_finite.toFinset.powersetCard M.rank).filter
        fun s ↦ M.IsBase (s : Set α) : Finset (Finset α)) : Set (Finset α))
      {B : Set α | M.IsBase B} := by
  refine ⟨fun s hs ↦ ?_, fun _ _ _ _ hEq ↦ Finset.coe_injective hEq, fun B hB ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hs
    exact hs.2
  · have hBfin : B.Finite := M.set_finite B hB.subset_ground
    refine ⟨hBfin.toFinset, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩), hBfin.coe_toFinset⟩
    · intro x hx
      rw [Finite.mem_toFinset] at hx ⊢
      exact hB.subset_ground hx
    · rw [← ncard_coe_finset, hBfin.coe_toFinset]
      exact hB.ncard_eq_rank
    · rw [hBfin.coe_toFinset]
      exact hB

/-- Every finite matroid `M` has at most `Nat.choose M.E.ncard M.rank` bases. -/
theorem eval_one_one_tuttePoly_le_choose [M.Finite] :
    MvPolynomial.eval ![1, 1] M.tuttePoly ≤ Nat.choose M.E.ncard M.rank := by
  classical
  rw [eval_one_one_tuttePoly, Nat.cast_le]
  let EF : Finset α := M.ground_finite.toFinset
  have hEF : EF.card = M.E.ncard := (ncard_eq_toFinset_card M.E M.ground_finite).symm
  let BF : Finset (Finset α) :=
    (EF.powersetCard M.rank).filter fun s ↦ M.IsBase (s : Set α)
  have hcard : {B : Set α | M.IsBase B}.ncard = BF.card := by
    rw [← coe_baseFinset_bijOn (M := M).ncard_eq, ncard_coe_finset]
  rw [hcard]
  calc BF.card ≤ (EF.powersetCard M.rank).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Nat.choose EF.card M.rank := Finset.card_powersetCard M.rank EF
    _ = Nat.choose M.E.ncard M.rank := by rw [hEF]

/-- Loop deletion preserves `T_M(1, 1)`: `T_{M.removeLoops}(1, 1) = T_M(1, 1)`. -/
theorem eval_one_one_tuttePoly_eq_removeLoops (M : Matroid α) [M.Finite] :
    MvPolynomial.eval ![1, 1] M.removeLoops.tuttePoly = MvPolynomial.eval ![1, 1] M.tuttePoly := by
  rw [removeLoops_tuttePoly M, map_mul, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]

/-- Every finite matroid `M` has at most `Nat.choose (M.E.ncard - M.loops.ncard) M.rank`
bases. -/
theorem eval_one_one_tuttePoly_le_choose_sdiff_loops (M : Matroid α) [M.Finite] :
    MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      Nat.choose (M.E.ncard - M.loops.ncard) M.rank := by
  rw [← eval_one_one_tuttePoly_eq_removeLoops M]
  have hle := eval_one_one_tuttePoly_le_choose (M := M.removeLoops)
  have hcard : M.removeLoops.E.ncard = M.E.ncard - M.loops.ncard := by
    have h := M.removeLoops_ncard_add_loops_ncard
    omega
  rwa [hcard, M.removeLoops_rank] at hle

/-- If `K` is a cocircuit of a finite matroid `M`, then every base of `M` intersects `K`, giving
`T_M(1, 1) ≤ Nat.choose M.E.ncard M.rank - Nat.choose (M.E.ncard - K.ncard) M.rank`. -/
theorem eval_one_one_tuttePoly_le_choose_sub_choose_of_isCocircuit [M.Finite]
    {K : Set α} (hK : M.IsCocircuit K) :
    MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      (Nat.choose M.E.ncard M.rank : ℤ) - Nat.choose (M.E.ncard - K.ncard) M.rank := by
  classical
  rw [eval_one_one_tuttePoly]
  let EF : Finset α := M.ground_finite.toFinset
  let KF : Finset α := (M.set_finite K hK.subset_ground).toFinset
  have hEF : EF.card = M.E.ncard := (ncard_eq_toFinset_card M.E M.ground_finite).symm
  have hKF : KF.card = K.ncard :=
    (ncard_eq_toFinset_card K (M.set_finite K hK.subset_ground)).symm
  have hKFE : KF ⊆ EF := by
    intro x hx
    simp only [EF, KF, Finite.mem_toFinset] at hx ⊢
    exact hK.subset_ground hx
  let BF : Finset (Finset α) :=
    (EF.powersetCard M.rank).filter fun s ↦ M.IsBase (s : Set α)
  let AF : Finset (Finset α) := (EF \ KF).powersetCard M.rank
  have hcard : {B : Set α | M.IsBase B}.ncard = BF.card := by
    rw [← coe_baseFinset_bijOn (M := M).ncard_eq, ncard_coe_finset]
  have hdisj : Disjoint BF AF := by
    rw [Finset.disjoint_left]
    intro s hsBF hsAF
    simp only [BF, Finset.mem_filter, Finset.mem_powersetCard] at hsBF
    simp only [AF, Finset.mem_powersetCard] at hsAF
    have hKsub : K ⊆ M.E \ (s : Set α) := by
      intro x hxK
      refine ⟨hK.subset_ground hxK, fun hxs ↦ ?_⟩
      have hxKF : x ∈ KF := (Finite.mem_toFinset _).mpr hxK
      have hx_sdiff := hsAF.1 hxs
      exact (Finset.mem_sdiff.mp hx_sdiff).2 hxKF
    have hcobase : M✶.IsBase (M.E \ (s : Set α)) := hsBF.2.compl_isBase_dual
    exact hK.not_indep (hcobase.indep.subset hKsub)
  have hsubU : BF ∪ AF ⊆ EF.powersetCard M.rank := by
    refine Finset.union_subset (Finset.filter_subset _ _) ?_
    exact Finset.powersetCard_mono Finset.sdiff_subset
  have hsum_le : BF.card + AF.card ≤ (EF.powersetCard M.rank).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsubU
  have hAFcard : AF.card = Nat.choose (M.E.ncard - K.ncard) M.rank := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hKFE, hEF, hKF]
  have hPowCard : (EF.powersetCard M.rank).card = Nat.choose M.E.ncard M.rank := by
    rw [Finset.card_powersetCard, hEF]
  rw [hcard]
  omega

private lemma deleteElem_isBase_iff_of_not_isColoop {M : Matroid α} {e : α} {B : Set α}
    (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    (M ＼ {e}).IsBase B ↔ M.IsBase B ∧ e ∉ B := by
  have hco : M.Coindep {e} := by
    rw [coindep_iff_subset_compl_isBase]
    by_contra hall
    push Not at hall
    exact hc (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
      by_contra heB
      exact hall B hB (singleton_subset_iff.mpr ⟨he, heB⟩))
  rw [hco.delete_isBase_iff, disjoint_singleton_right]

private lemma parallel_eval_one_one_le [M.Finite] {e s : α} (heE : e ∈ M.E)
    (hes : e ≠ s) (hC : M.IsCircuit {e, s}) :
    MvPolynomial.eval ![1, 1] M.tuttePoly ≤ 2 * MvPolynomial.eval ![1, 1] (M ＼ {e}).tuttePoly := by
  have h1lt : 1 < ({e, s} : Set α).encard := by
    rw [encard_pair hes]
    decide
  have henl : M.IsNonloop e := hC.isNonloop_of_mem_of_one_lt_card h1lt (mem_insert e {s})
  have henc : ¬ M.IsColoop e := hC.not_isColoop_of_mem (mem_insert e {s})
  rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop heE henl.not_isLoop henc, map_add,
    eval_one_one_tuttePoly, eval_one_one_tuttePoly]
  have hcon_base : ∀ {B}, (M ／ {e}).IsBase B → M.IsBase (insert e B) ∧ e ∉ B := by
    intro B hB
    have hcb := henl.indep.contract_isBase_iff.mp hB
    rw [union_singleton, disjoint_singleton_right] at hcb
    exact hcb
  have hcon_not_mem_s : ∀ {B}, (M ／ {e}).IsBase B → s ∉ B := fun hB hsB ↦
    hC.not_indep ((hcon_base hB).1.indep.subset fun x hx ↦ by
      rw [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact mem_insert x _
      · exact mem_insert_of_mem e hsB)
  have hle : {B : Set α | (M ／ {e}).IsBase B}.ncard ≤ {B : Set α | (M ＼ {e}).IsBase B}.ncard := by
    have hfinDel : {B : Set α | (M ＼ {e}).IsBase B}.Finite :=
      (M ＼ {e}).ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground
    refine ncard_le_ncard_of_injOn (insert s) ?_ ?_ hfinDel
    · intro B hB
      have hB' : (M ／ {e}).IsBase B := hB
      obtain ⟨hB_con, he_not_B⟩ := hcon_base hB'
      have hs_not_B : s ∉ B := hcon_not_mem_s hB'
      have hB_ind : M.Indep B := hB'.indep.of_contract
      have hcl_eq : M.closure {e} = M.closure {s} :=
        (henl.closure_eq_closure_iff_isCircuit_of_ne hes).mpr hC
      have hs_not_clB : s ∉ M.closure B := by
        intro hscl
        have hmem_e : e ∈ M.closure {e} := M.mem_closure_self e heE
        rw [hcl_eq] at hmem_e
        have heclB : e ∈ M.closure B :=
          M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hscl) hmem_e
        exact ((hB_ind.insert_indep_iff_of_notMem he_not_B).mp hB_con.indep).2 heclB
      have hsE : s ∈ M.E := hC.subset_ground (by simp)
      have hInd_sB : M.Indep (insert s B) :=
        (hB_ind.insert_indep_iff_of_notMem hs_not_B).mpr ⟨hsE, hs_not_clB⟩
      have he_not_sB : e ∉ insert s B := by
        rintro (rfl | heB)
        · exact hes rfl
        · exact he_not_B heB
      have hBase_sB : M.IsBase (insert s B) :=
        insert_isBase_of_insert_indep he_not_B hs_not_B hB_con hInd_sB
      exact (deleteElem_isBase_iff_of_not_isColoop heE henc).mpr ⟨hBase_sB, he_not_sB⟩
    · intro B₁ hB₁ B₂ hB₂ hEq
      have h1 : s ∉ B₁ := hcon_not_mem_s hB₁
      have h2 : s ∉ B₂ := hcon_not_mem_s hB₂
      have := congr_arg (· \ {s}) hEq
      simpa [insert_sdiff_self_of_notMem h1, insert_sdiff_self_of_notMem h2] using this
  omega

private lemma eval_one_one_tuttePoly_restrict_le [M.Finite] {S : Set α} (hSE : S ⊆ M.E)
    (hpar : ∀ x ∈ M.E \ S, ∃ s ∈ S, M.IsCircuit {x, s}) :
    MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      MvPolynomial.eval ![1, 1] (M ↾ S).tuttePoly * 2 ^ (M.E \ S).ncard := by
  suffices h : ∀ (k : ℕ) (M : Matroid α) [M.Finite], S ⊆ M.E →
      (M.E \ S).ncard = k → (∀ y ∈ M.E \ S, ∃ s ∈ S, M.IsCircuit {y, s}) →
      MvPolynomial.eval ![1, 1] M.tuttePoly ≤
        MvPolynomial.eval ![1, 1] (M ↾ S).tuttePoly * 2 ^ k from
    h (M.E \ S).ncard M hSE rfl hpar
  intro k
  induction k with
  | zero =>
    intro M _ hSE hcard _
    have hdiff : M.E \ S = ∅ := (ncard_eq_zero M.ground_finite.sdiff).mp hcard
    have hEq : S = M.E := Subset.antisymm hSE fun z hz ↦ by
      by_contra hzS
      have hmem : z ∈ M.E \ S := ⟨hz, hzS⟩
      rw [hdiff] at hmem
      exact notMem_empty z hmem
    rw [hEq, restrict_ground_eq_self, pow_zero, mul_one]
  | succ k ih =>
    intro M _ hSE hcard hpar
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E \ S) (by omega)
    obtain ⟨s, hsS, hC⟩ := hpar e he
    have hes : e ≠ s := fun hEq ↦ he.2 (hEq ▸ hsS)
    have hstep := parallel_eval_one_one_le he.1 hes hC
    have hSE_del : S ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact subset_sdiff_singleton hSE he.2
    have hdiff_del : ((M ＼ {e}).E \ S).ncard = k := by
      have hset : (M ＼ {e}).E \ S = (M.E \ S) \ {e} := by
        rw [delete_ground]
        ext z
        simp only [mem_sdiff, mem_singleton_iff]
        tauto
      rw [hset]
      have h := ncard_sdiff_singleton_add_one he M.ground_finite.sdiff
      omega
    have hpar_del : ∀ y ∈ (M ＼ {e}).E \ S, ∃ s' ∈ S, (M ＼ {e}).IsCircuit {y, s'} := by
      rintro y ⟨⟨hyE, hye⟩, hyS⟩
      obtain ⟨s', hs'S, hCy⟩ := hpar y ⟨hyE, hyS⟩
      refine ⟨s', hs'S, delete_isCircuit_iff.mpr ⟨hCy, ?_⟩⟩
      rw [disjoint_singleton_right]
      rintro (rfl | rfl)
      · exact hye rfl
      · exact he.2 hs'S
    have hih := ih (M ＼ {e}) hSE_del hdiff_del hpar_del
    have hres : (M ＼ {e}) ↾ S = M ↾ S := by
      rw [delete_eq_restrict]
      exact M.restrict_restrict_eq (by simpa [delete_ground] using hSE_del)
    rw [hres] at hih
    calc MvPolynomial.eval ![1, 1] M.tuttePoly
        ≤ 2 * MvPolynomial.eval ![1, 1] (M ＼ {e}).tuttePoly := hstep
      _ ≤ 2 * (MvPolynomial.eval ![1, 1] (M ↾ S).tuttePoly * 2 ^ k) := by omega
      _ = MvPolynomial.eval ![1, 1] (M ↾ S).tuttePoly * 2 ^ (k + 1) := by
          rw [pow_succ']
          ring

/-- For every loopless finite matroid `M`, `T_M(1, 1) ≤ C(|simplification(M)|, r(M)) *
2^{|M| - |simplification(M)|}`. -/
theorem Loopless.eval_one_one_tuttePoly_le_choose_simplification_mul_two_pow
    [M.Finite] [M.Loopless] :
    MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      Nat.choose M.simplification.E.ncard M.rank *
        2 ^ (M.E.ncard - M.simplification.E.ncard) := by
  have hres := eval_one_one_tuttePoly_restrict_le M.simplificationGround_subset
    (fun _ hz ↦ exists_parallel_mem_simplificationGround hz)
  rw [← simplification_def, ← simplification_ground_eq] at hres
  have hdiff : (M.E \ M.simplification.E).ncard = M.E.ncard - M.simplification.E.ncard := by
    have hadd := ncard_sdiff_add_ncard_of_subset M.simplificationGround_subset M.ground_finite
    rw [← simplification_ground_eq] at hadd
    omega
  have hchoose := eval_one_one_tuttePoly_le_choose (M := M.simplification)
  rw [M.simplification_rank_eq] at hchoose
  have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (M.E.ncard - M.simplification.E.ncard) := by positivity
  rw [hdiff] at hres
  calc MvPolynomial.eval ![1, 1] M.tuttePoly
      ≤ MvPolynomial.eval ![1, 1] M.simplification.tuttePoly *
          2 ^ (M.E.ncard - M.simplification.E.ncard) := hres
    _ ≤ (Nat.choose M.simplification.E.ncard M.rank : ℤ) *
          2 ^ (M.E.ncard - M.simplification.E.ncard) :=
        mul_le_mul_of_nonneg_right hchoose hpow_nonneg
    _ = ↑(Nat.choose M.simplification.E.ncard M.rank *
          2 ^ (M.E.ncard - M.simplification.E.ncard)) := by push_cast; ring

end BaseUpperBounds
end Matroid
