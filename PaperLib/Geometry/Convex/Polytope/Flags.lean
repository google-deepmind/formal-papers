module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polytope.NormalCone

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Polytope Flag Counts, Graded Face Chains, and Kalai's Flag Conjecture

Reusable enumerative and combinatorial flag theory of convex polytopes in real vector, normed, and
inner product spaces, built directly on `Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsKFace`,
`Convex.IsFacet`, `Convex.IsFlag`, `Convex.affineDim`, `InnerProductSpace.oneSidedPolar`,
`TauCeti.fullSimplex`, and `Convex.symmUnitCube`:

- **Flag counts and graded face chains** (`Convex.flagCount`, `Convex.IsGradedFlag`): finiteness of
  flags and graded flags, the Jordan–Hölder equivalence `Convex.flagEquivGradedFlag` identifying
  maximal chains of faces of any nonempty convex polytope $P$ with graded chains
  $F_0 \subset F_1 \subset \dots \subset F_{\dim P} = P$ via
  $F \mapsto \{\emptyset\} \cup \mathrm{range}(F)$, full-dimensional specialization
  `Convex.flagEquivGradedFlagOfFinrank`, positivity `IsPolytope.flagCount_pos`, and facet recursion
  `IsPolytope.flagCount_eq_sum_facets`.
- **Invariance and explicit flag counts**: invariance under continuous/finite-dimensional affine
  equivalences, translations, nonzero scalar dilations, negations, and polar duality
  `flagCount_oneSidedPolar`, together with exact evaluations on singletons ($1$), closed
  $n$-simplices ($(n + 1)!$), standard simplices `TauCeti.fullSimplex d` ($(d + 1)!$), and symmetric
  unit cubes `Convex.symmUnitCube d` ($2^d d!$).
- **Kalai's flag conjecture** (`Convex.KalaiFlagConjecture`; Kalai 1989): canonical `Prop`
  predicate $2^d d! \le \mathrm{flagCount}(P)$ for full-dimensional origin-symmetric polytopes
  $P = -P \subseteq \mathbb{R}^d$, with unconditional proofs in dimensions $d = 0$ and $d = 1$.

Geometric pulling triangulations indexed by graded flags (`Convex.faceMinVertex`,
`Convex.flagPullingVertices`, `Convex.flagPullingSimplex`) are developed in
`PaperLib.Geometry.Convex.Polytope.PullingTriangulation`.

## Main declarations

- `Convex.flagCount`, `Convex.flagCount_def`, `Convex.IsGradedFlag`, `Convex.isGradedFlag_def`,
  `Convex.isGradedFlag_iff`
- `Convex.IsPolytope.finite_flags`, `Convex.IsPolytope.finite_gradedFlags`,
  `Convex.flagEquivGradedFlag`, `Convex.flagEquivGradedFlagOfFinrank`,
  `Convex.flagCount_eq_natCard_gradedFlagOfFinrank`, `Convex.gradedFlagFacetSigmaEquiv`
- `Convex.IsPolytope.flagCount_pos`, `Convex.IsPolytope.flagCount_eq_sum_facets`,
  `Convex.flagCount_image_affineEquiv`, `Convex.flagCount_vadd`, `Convex.flagCount_neg`,
  `Convex.flagCount_smul`, `Convex.flagCount_oneSidedPolar`
- `Convex.flagCount_singleton`, `Convex.flagCount_closedSimplex`, `Convex.flagCount_fullSimplex`,
  `Convex.isPolytope_symmUnitCube`, `Convex.isFullDimensional_symmUnitCube`,
  `Convex.flagCount_symmUnitCube`
- `Convex.KalaiFlagConjecture`, `Convex.kalaiFlagConjecture_def`, `Convex.kalaiFlagConjecture_iff`,
  `Convex.kalaiFlagConjecture_zero`, `Convex.kalaiFlagConjecture_one`

## References

* Martin Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Nat Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Flag counts, graded face chains, and order/affine invariance -/

section FlagDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The **flag count** of `P ⊆ E`: the cardinality of the set of all flags of `P`. -/
noncomputable def flagCount (P : Set E) : ℕ := Nat.card {C : Set (Set E) // IsFlag P C}

/-- Definitional unfolding of `Convex.flagCount`. -/
theorem flagCount_def (P : Set E) : flagCount P = Nat.card {C : Set (Set E) // IsFlag P C} := rfl

/-- Every flag of `P` contains the empty face `∅`. -/
theorem IsFlag.empty_mem {P : Set E} {C : Set (Set E)} (hC : IsFlag P C) : (∅ : Set E) ∈ C := by
  rw [isFlag_def] at hC
  have heq : C = insert ∅ C := hC.2.2 (insert ∅ C) (insert_subset (isFace_empty P) hC.1)
    (by rintro A (rfl | hA) B (rfl | hB) hne
        exacts [Or.inl Subset.rfl, Or.inl (empty_subset _), Or.inr (empty_subset _),
          hC.2.1 hA hB hne]) (subset_insert ∅ C)
  rw [heq]; exact mem_insert ∅ C

/-- Every flag of `P` contains the improper face `P` itself. -/
theorem IsFlag.self_mem {P : Set E} {C : Set (Set E)} (hC : IsFlag P C) : P ∈ C := by
  rw [isFlag_def] at hC
  have heq : C = insert P C := hC.2.2 (insert P C) (insert_subset (isFace_self P) hC.1)
    (by rintro A (rfl | hA) B (rfl | hB) hne
        exacts [Or.inl Subset.rfl, Or.inr (hC.1 hB).subset, Or.inl (hC.1 hA).subset,
          hC.2.1 hA hB hne]) (subset_insert P C)
  rw [heq]; exact mem_insert P C

/-- A **graded flag** of length `k + 1` of `P ⊆ E`: a chain `F 0 ⊆ F 1 ⊆ ⋯ ⊆ F k = P` where each
`F i` is an `i`-face of `P`. -/
def IsGradedFlag (P : Set E) {k : ℕ} (F : Fin (k + 1) → Set E) : Prop :=
  (∀ i : Fin (k + 1), IsKFace P i.val (F i)) ∧
    (∀ i : Fin k, F i.castSucc ⊆ F i.succ) ∧ F (Fin.last k) = P

/-- Definitional unfolding of `Convex.IsGradedFlag`. -/
theorem isGradedFlag_def (P : Set E) {k : ℕ} (F : Fin (k + 1) → Set E) :
    IsGradedFlag P F = ((∀ i : Fin (k + 1), IsKFace P i.val (F i)) ∧
      (∀ i : Fin k, F i.castSucc ⊆ F i.succ) ∧ F (Fin.last k) = P) := rfl

@[simp, grind =]
theorem isGradedFlag_iff {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E} :
    IsGradedFlag P F ↔ (∀ i : Fin (k + 1), IsKFace P i.val (F i)) ∧
      (∀ i : Fin k, F i.castSucc ⊆ F i.succ) ∧ F (Fin.last k) = P := Iff.rfl

/-- Each term `F i` of a graded flag is an `i`-face of `P`. -/
theorem IsGradedFlag.isKFace {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) (i : Fin (k + 1)) : IsKFace P i.val (F i) :=
  (isGradedFlag_iff.mp hF).1 i

/-- Each term `F i` of a graded flag is a face of `P`. -/
theorem IsGradedFlag.isFace {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) (i : Fin (k + 1)) : IsFace P (F i) := (isKFace_iff.mp (hF.isKFace i)).1

/-- Each term `F i` of a graded flag is nonempty. -/
theorem IsGradedFlag.nonempty {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) (i : Fin (k + 1)) : (F i).Nonempty :=
  (isKFace_iff.mp (hF.isKFace i)).2.1

/-- Each term `F i` of a graded flag has affine dimension `i`. -/
theorem IsGradedFlag.affineDim_eq {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) (i : Fin (k + 1)) : affineDim (F i) = i.val :=
  (isKFace_iff.mp (hF.isKFace i)).2.2

/-- Consecutive faces in a graded flag satisfy `F i.castSucc ⊆ F i.succ`. -/
theorem IsGradedFlag.subset_succ {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) (i : Fin k) : F i.castSucc ⊆ F i.succ := (isGradedFlag_iff.mp hF).2.1 i

/-- The top face `F (Fin.last k)` of a graded flag equals `P`. -/
theorem IsGradedFlag.last_eq {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) : F (Fin.last k) = P := (isGradedFlag_iff.mp hF).2.2

/-- If `P` admits a graded flag indexed by `Fin (k + 1)`, then `affineDim P = k`. -/
theorem IsGradedFlag.affineDim_self {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) : affineDim P = k := by
  simpa [hF.last_eq] using hF.affineDim_eq (Fin.last k)

/-- If `P` admits a graded flag, then `P` is nonempty. -/
theorem IsGradedFlag.self_nonempty {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) : P.Nonempty := by simpa [hF.last_eq] using hF.nonempty (Fin.last k)

/-- Every graded flag is monotone with respect to set inclusion. -/
theorem IsGradedFlag.monotone {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) : Monotone F := by
  suffices h : ∀ d : ℕ, ∀ i j : Fin (k + 1), j.val - i.val = d → i ≤ j → F i ⊆ F j from
    fun i j hij ↦ h (j.val - i.val) i j rfl hij
  intro d; induction d with
  | zero => intro i j hd hij; obtain rfl : i = j := Fin.ext (by omega); exact Subset.rfl
  | succ d ih =>
    intro i j hd hij; let i' : Fin k := ⟨i.val, by omega⟩
    exact ((show i'.castSucc = i from Fin.ext rfl) ▸ hF.subset_succ i').trans
      (ih i'.succ j (by change j.val - (i.val + 1) = d; omega) (by change i.val + 1 ≤ j.val; omega))

/-- Every graded flag is strictly monotone with respect to strict set inclusion. -/
theorem IsGradedFlag.strictMono {P : Set E} {k : ℕ} {F : Fin (k + 1) → Set E}
    (hF : IsGradedFlag P F) : StrictMono F := fun i j hij ↦
  (hF.monotone hij.le).ssubset_of_ne fun heq ↦ hij.ne <| Fin.ext <| by
    rw [← hF.affineDim_eq i, ← hF.affineDim_eq j, heq]

/-- Reindexing equivalence between graded flags of `P` along `k₁ = k₂`. -/
def gradedFlagCongr {P : Set E} {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    {F : Fin (k₁ + 1) → Set E // IsGradedFlag P F} ≃
      {F : Fin (k₂ + 1) → Set E // IsGradedFlag P F} :=
  let e : Fin (k₂ + 1) ≃ Fin (k₁ + 1) := finCongr (congrArg (· + 1) hk.symm)
  { toFun := fun ⟨F, hF⟩ ↦ ⟨F ∘ e, by subst hk; simpa [e] using hF⟩
    invFun := fun ⟨F, hF⟩ ↦ ⟨F ∘ e.symm, by subst hk; simpa [e] using hF⟩
    left_inv := fun ⟨F, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp [e])
    right_inv := fun ⟨F, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp [e]) }

@[simp]
theorem gradedFlagCongr_apply {P : Set E} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (F : {F : Fin (k₁ + 1) → Set E // IsGradedFlag P F}) (i : Fin (k₂ + 1)) :
    (gradedFlagCongr hk F).val i = F.val (finCongr (congrArg (· + 1) hk.symm) i) := rfl

@[simp]
theorem gradedFlagCongr_symm_apply {P : Set E} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (F : {F : Fin (k₂ + 1) → Set E // IsGradedFlag P F}) (i : Fin (k₁ + 1)) :
    ((gradedFlagCongr hk).symm F).val i = F.val (finCongr (congrArg (· + 1) hk) i) := rfl

/-- Every singleton `{x}` has exactly one flag, namely `{∅, {x}}`. -/
@[simp]
theorem flagCount_singleton (x : E) : flagCount ({x} : Set E) = 1 := by
  rw [flagCount_def]
  have hfaces (F : Set E) : IsFace ({x} : Set E) F ↔ F = ∅ ∨ F = {x} := by
    refine ⟨fun hF ↦ ?_, fun h ↦ h.elim (· ▸ isFace_empty _) (· ▸ isFace_self _)⟩
    rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact Or.inl rfl
    · exact Or.inr (Subset.antisymm hF.subset
        (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hF.subset hy)) ▸ hy)))
  let C₀ : Set (Set E) := {∅, {x}}
  have hsub : C₀ ⊆ {F | IsFace ({x} : Set E) F} := by
    rintro F (rfl | rfl); exacts [isFace_empty _, isFace_self _]
  have hch : IsChain (· ⊆ ·) C₀ := by rintro A (rfl | rfl) B (rfl | rfl) _ <;> simp
  have : Unique {C : Set (Set E) // IsFlag ({x} : Set E) C} :=
    { default := ⟨C₀, by rw [isFlag_def]; exact ⟨hsub, hch, fun C' hC' _ hs ↦
        Subset.antisymm hs fun F hF ↦ (hfaces F).mp (hC' hF)⟩⟩
      uniq := fun ⟨C, hC⟩ ↦ Subtype.ext <| by
        rw [isFlag_def] at hC; exact hC.2.2 C₀ hsub hch fun F hF ↦ (hfaces F).mp (hC.1 hF) }
  exact Nat.card_unique

end FlagDefs

section FullDimensionalHelpers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every full-dimensional subset `P` (`affineSpan ℝ P = ⊤`) is nonempty, including at `d = 0`. -/
theorem IsFullDimensional.nonempty {P : Set E} (hfull : IsFullDimensional P) : P.Nonempty := by
  rw [isFullDimensional_iff] at hfull; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : (0 : E) ∈ affineSpan ℝ P := hfull ▸ AffineSubspace.mem_top ℝ E 0
  rw [hemp, AffineSubspace.span_empty] at h0; exact False.elim h0

/-- The affine dimension of a full-dimensional subset equals `Module.finrank ℝ E`. -/
theorem IsFullDimensional.affineDim_eq {P : Set E} (hfull : IsFullDimensional P) :
    affineDim P = Module.finrank ℝ E := by
  rw [affineDim_eq_finrank_direction_affineSpan, isFullDimensional_iff.mp hfull,
    AffineSubspace.direction_top, finrank_top]

end FullDimensionalHelpers

section OrderAndTopologicalInvariance

private lemma isFlag_image_of_faceBij {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    {P : Set E} {Q : Set E'} (f : Set E → Set E') (g : Set E' → Set E)
    (hf : ∀ F, IsFace P F → IsFace Q (f F)) (hg : ∀ F', IsFace Q F' → IsFace P (g F'))
    (hfg : ∀ F, IsFace P F → g (f F) = F) (hgf : ∀ F', IsFace Q F' → f (g F') = F')
    (hch_f : ∀ M, M ⊆ {F | IsFace P F} → IsChain (· ⊆ ·) M → IsChain (· ⊆ ·) (f '' M))
    (hch_g : ∀ M', M' ⊆ {F' | IsFace Q F'} → IsChain (· ⊆ ·) M' → IsChain (· ⊆ ·) (g '' M'))
    {C : Set (Set E)} (hC : IsFlag P C) : IsFlag Q (f '' C) ∧ g '' (f '' C) = C := by
  rw [isFlag_def] at hC ⊢
  have hret : g '' (f '' C) = C := by
    rw [Set.image_image]; ext F
    exact ⟨fun ⟨G, hG, hGF⟩ ↦ (hfg G (hC.1 hG)).symm.trans hGF ▸ hG,
      fun hF ↦ ⟨F, hF, hfg F (hC.1 hF)⟩⟩
  refine ⟨⟨by rintro _ ⟨F, hF, rfl⟩; exact hf F (hC.1 hF), hch_f C hC.1 hC.2.1,
    fun D' hD'_sub hD'_ch hCD' ↦ ?_⟩, hret⟩
  have hC_eq : C = g '' D' := hC.2.2 (g '' D')
    (by rintro _ ⟨F', hF', rfl⟩; exact hg F' (hD'_sub hF'))
    (hch_g D' hD'_sub hD'_ch) (hret ▸ Set.image_mono hCD')
  rw [hC_eq, Set.image_image]; ext F'
  exact ⟨fun ⟨G', hG', hGF⟩ ↦ (hgf G' (hD'_sub hG')).symm.trans hGF ▸ hG',
    fun hF' ↦ ⟨F', hF', hgf F' (hD'_sub hF')⟩⟩

private lemma flagCount_eq_of_faceComparableEquiv {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] {P : Set E} {Q : Set E'}
    (e : {F : Set E // IsFace P F} ≃ {F' : Set E' // IsFace Q F'})
    (hcomp : ∀ A B : {F : Set E // IsFace P F},
      ((e A).val ⊆ (e B).val ∨ (e B).val ⊆ (e A).val) ↔ (A.val ⊆ B.val ∨ B.val ⊆ A.val)) :
    flagCount P = flagCount Q := by
  classical
  let f : Set E → Set E' := fun F ↦ if hF : IsFace P F then (e ⟨F, hF⟩).val else ∅
  let g : Set E' → Set E := fun F' ↦ if hF' : IsFace Q F' then (e.symm ⟨F', hF'⟩).val else ∅
  have hf_eq (F : Set E) (hF : IsFace P F) : f F = (e ⟨F, hF⟩).val :=
    dite_eq_left_of_eq_true (eq_true hF)
  have hg_eq (F' : Set E') (hF' : IsFace Q F') : g F' = (e.symm ⟨F', hF'⟩).val :=
    dite_eq_left_of_eq_true (eq_true hF')
  have hf (F : Set E) (hF : IsFace P F) : IsFace Q (f F) := hf_eq F hF ▸ (e ⟨F, hF⟩).property
  have hg (F' : Set E') (hF' : IsFace Q F') : IsFace P (g F') :=
      hg_eq F' hF' ▸ (e.symm ⟨F', hF'⟩).property
  have hfg (F : Set E) (hF : IsFace P F) : g (f F) = F := by
    rw [hg_eq (f F) (hf F hF), show (⟨f F, hf F hF⟩ : {F' // IsFace Q F'}) = e ⟨F, hF⟩ from
      Subtype.ext (hf_eq F hF), Equiv.symm_apply_apply]
  have hgf (F' : Set E') (hF' : IsFace Q F') : f (g F') = F' := by
    rw [hf_eq (g F') (hg F' hF'), show (⟨g F', hg F' hF'⟩ : {F // IsFace P F}) = e.symm ⟨F', hF'⟩
      from Subtype.ext (hg_eq F' hF'), Equiv.apply_symm_apply]
  have hch_f (M : Set (Set E)) (hM : M ⊆ {F | IsFace P F}) (hc : IsChain (· ⊆ ·) M) :
      IsChain (· ⊆ ·) (f '' M) := by
    rintro _ ⟨A, hAM, rfl⟩ _ ⟨B, hBM, rfl⟩ hne
    rw [hf_eq A (hM hAM), hf_eq B (hM hBM)]
    exact (hcomp ⟨A, hM hAM⟩ ⟨B, hM hBM⟩).mpr (hc hAM hBM fun h ↦ hne (h ▸ rfl))
  have hch_g (M' : Set (Set E')) (hM' : M' ⊆ {F' | IsFace Q F'}) (hc : IsChain (· ⊆ ·) M') :
      IsChain (· ⊆ ·) (g '' M') := by
    rintro _ ⟨A', hAM, rfl⟩ _ ⟨B', hBM, rfl⟩ hne
    have h1 := hcomp (e.symm ⟨A', hM' hAM⟩) (e.symm ⟨B', hM' hBM⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [hg_eq A' (hM' hAM), hg_eq B' (hM' hBM)]
    exact h1.mp (hc hAM hBM fun h ↦ hne (h ▸ rfl))
  rw [flagCount_def, flagCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨C, hC⟩ ↦ ⟨f '' C, (isFlag_image_of_faceBij f g hf hg hfg hgf hch_f hch_g hC).1⟩
      invFun := fun ⟨C', hC'⟩ ↦
        ⟨g '' C', (isFlag_image_of_faceBij g f hg hf hgf hfg hch_g hch_f hC').1⟩
      left_inv := fun ⟨C, hC⟩ ↦
        Subtype.ext (isFlag_image_of_faceBij f g hf hg hfg hgf hch_f hch_g hC).2
      right_inv := fun ⟨C', hC'⟩ ↦
        Subtype.ext (isFlag_image_of_faceBij g f hg hf hgf hfg hch_g hch_f hC').2 }

/-- Any order isomorphism between the face posets of `P` and `Q` preserves flag counts. -/
theorem flagCount_eq_of_faceOrderIso {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] {P : Set E} {Q : Set E'}
    (e : {F : Set E // IsFace P F} ≃o {F' : Set E' // IsFace Q F'}) :
    flagCount P = flagCount Q :=
  flagCount_eq_of_faceComparableEquiv e.toEquiv fun A B ↦
    or_congr (e.map_rel_iff (a := A) (b := B)) (e.map_rel_iff (a := B) (b := A))

/-- Combinatorially equivalent sets have the same flag count. -/
theorem CombinatoriallyEquivalent.flagCount_eq {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P Q : Set E}
    (h : CombinatoriallyEquivalent P Q) : flagCount P = flagCount Q :=
  flagCount_eq_of_faceOrderIso (combinatoriallyEquivalent_def P Q ▸ h).some

/-- Any order anti-isomorphism between the face posets of `P` and `Q` preserves flag counts. -/
theorem flagCount_eq_of_faceOrderAntiIso {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] {P : Set E} {Q : Set E'}
    (e : {F : Set E // IsFace P F} ≃o {F' : Set E' // IsFace Q F'}ᵒᵈ) :
    flagCount P = flagCount Q :=
  flagCount_eq_of_faceComparableEquiv (e.toEquiv.trans OrderDual.ofDual) fun A B ↦
    or_comm.trans (or_congr (e.map_rel_iff (a := A) (b := B)) (e.map_rel_iff (a := B) (b := A)))

/-- Continuous affine equivalences between real topological vector groups preserve flag counts. -/
theorem flagCount_image_continuousAffineEquiv {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
    (e : E ≃ᴬ[ℝ] E') (P : Set E) : flagCount (e '' P) = flagCount P := by
  symm; refine flagCount_eq_of_faceOrderIso
    { toFun := fun ⟨F, hF⟩ ↦ ⟨e '' F, by
        rw [isFace_iff] at hF ⊢; exact hF.image_continuousAffineEquiv e⟩
      invFun := fun ⟨F', hF'⟩ ↦ ⟨e.symm '' F', by
        rw [isFace_iff] at hF' ⊢; have hb := hF'.image_continuousAffineEquiv e.symm
        rwa [show e.symm '' (e '' P) = P by ext; simp] at hb⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext; simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext; simp)
      map_rel_iff' := fun {F₁ F₂} ↦
        ⟨fun h x hx ↦ by obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩; exact e.injective hyx ▸ hy,
         fun h ↦ Set.image_mono h⟩ }

/-- Translation preserves `Convex.flagCount`. -/
@[simp]
theorem flagCount_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (v : E) (P : Set E) : flagCount (v +ᵥ P) = flagCount P := by
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E v
  rw [← (show (e : E → E) '' P = v +ᵥ P by ext; rfl)]
  exact flagCount_image_continuousAffineEquiv e P

/-- Nonzero scalar dilation preserves `Convex.flagCount`. -/
theorem flagCount_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {r : ℝ} (hr : r ≠ 0) (P : Set E) :
    flagCount (r • P) = flagCount P := by
  let le : E ≃L[ℝ] E := { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E r hr
                          continuous_toFun := continuous_const.smul continuous_id
                          continuous_invFun := continuous_const.smul continuous_id }
  have himg : (le.toContinuousAffineEquiv : E → E) '' P = r • P := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
  rw [← himg]; exact flagCount_image_continuousAffineEquiv le.toContinuousAffineEquiv P

/-- Negation preserves `Convex.flagCount`. -/
@[simp]
theorem flagCount_neg {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (P : Set E) :
    flagCount (-P) = flagCount P := by
  rw [show -P = (-1 : ℝ) • P by ext; simp]; exact flagCount_smul (by norm_num) P

end OrderAndTopologicalInvariance

/-! ### 2. Finiteness, Jordan–Hölder flag equivalence, and facet recursion -/

private lemma exists_max_of_chain_finset {α : Type*} {S : Finset (Set α)} (hSne : S.Nonempty)
    (hch : IsChain (· ⊆ ·) (S : Set (Set α))) : ∃ M ∈ S, ∀ X ∈ S, X ⊆ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hSne)
  | @insert A T _ ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · exact ⟨A, Finset.mem_singleton_self A, fun X hX ↦ (Finset.mem_singleton.mp hX).le⟩
    · obtain ⟨M, hMT, hMmax⟩ := ih hTne
        (hch.mono (Finset.coe_subset.mpr (Finset.subset_insert A T)))
      by_cases hAM : A ⊆ M
      · exact ⟨M, Finset.mem_insert_of_mem hMT, fun X hX ↦
          (Finset.mem_insert.mp hX).elim (· ▸ hAM) (hMmax X)⟩
      · have hMA : M ⊆ A := (hch (Finset.mem_insert_self A T) (Finset.mem_insert_of_mem hMT)
          (fun h ↦ hAM h.le)).resolve_left hAM
        exact ⟨A, Finset.mem_insert_self A T, fun X hX ↦
          (Finset.mem_insert.mp hX).elim Eq.subset fun hXT ↦ (hMmax X hXT).trans hMA⟩

section NormedFiniteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex polytope in a real normed space has only finitely many flags. -/
theorem IsPolytope.finite_flags {P : Set E} (hP : IsPolytope P) :
    {C : Set (Set E) | IsFlag P C}.Finite :=
  hP.finite_faces.powerset.subset fun C hC ↦ by rw [Set.mem_ofPred_eq, isFlag_def] at hC; exact hC.1

/-- Every convex polytope in a real normed space has only finitely many graded flags of length
`k + 1`. -/
theorem IsPolytope.finite_gradedFlags {P : Set E} (hP : IsPolytope P) (k : ℕ) :
    {F : Fin (k + 1) → Set E | IsGradedFlag P F}.Finite :=
  (Set.Finite.pi fun _ : Fin (k + 1) ↦ hP.finite_faces).subset fun _ hF i _ ↦ hF.isFace i

end NormedFiniteness

section JordanHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Adding `∅` to the range of any graded flag of a convex polytope `P` yields a flag of `P`. -/
theorem IsGradedFlag.isFlag_insert_empty_range {P : Set E} (hP : IsPolytope P)
    {k : ℕ} {F : Fin (k + 1) → Set E} (hF : IsGradedFlag P F) :
    IsFlag P (insert ∅ (Set.range F)) := by
  have hk : affineDim P = k := hF.affineDim_self
  rw [isFlag_def]
  have hsub : insert ∅ (Set.range F) ⊆ {Q : Set E | IsFace P Q} := by
    rintro Q (rfl | ⟨i, rfl⟩); exacts [isFace_empty P, hF.isFace i]
  have hch : IsChain (· ⊆ ·) (insert ∅ (Set.range F)) := by
    rintro A (rfl | ⟨i, rfl⟩) B (rfl | ⟨j, rfl⟩) _
    exacts [Or.inl (empty_subset _), Or.inl (empty_subset _), Or.inr (empty_subset _),
      (le_total i j).imp (fun hij ↦ hF.monotone hij) (fun hji ↦ hF.monotone hji)]
  refine ⟨hsub, hch, fun C' hC' hC'ch hCC' ↦ Subset.antisymm hCC' fun Q hQC' ↦ ?_⟩
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · exact mem_insert ∅ _
  · have hQface : IsFace P Q := hC' hQC'
    let i : Fin (k + 1) := ⟨affineDim Q, Nat.lt_succ_of_le (hk ▸ affineDim_mono hQface.subset)⟩
    by_cases hQeq : Q = F i
    · exact mem_insert_of_mem ∅ ⟨i, hQeq.symm⟩
    · rcases hC'ch hQC' (hCC' (mem_insert_of_mem ∅ ⟨i, rfl⟩)) hQeq with hQsub | hFisub
      · have hlt := affineDim_lt_of_isFace_ne ((hF.isFace i).convex hP.convex)
          (isFace_iff.mpr ((isFace_iff.mp hQface).mono (hF.isFace i).subset hQsub)) hQne hQeq
        have hdim_i : affineDim (F i) = affineDim Q := hF.affineDim_eq i; omega
      · have hlt := affineDim_lt_of_isFace_ne (hQface.convex hP.convex)
          (isFace_iff.mpr ((isFace_iff.mp (hF.isFace i)).mono hQface.subset hFisub))
          (hF.nonempty i) (Ne.symm hQeq)
        have hdim_i : affineDim (F i) = affineDim Q := hF.affineDim_eq i; omega

/-- Two `i`-faces of a convex polytope `P` belonging to the same flag `C` coincide. -/
theorem IsFlag.eq_of_isKFace {P : Set E} (hP : IsPolytope P)
    {C : Set (Set E)} (hC : IsFlag P C) {i : ℕ} {Q₁ Q₂ : Set E}
    (h₁ : Q₁ ∈ C) (h₂ : Q₂ ∈ C) (hK₁ : IsKFace P i Q₁) (hK₂ : IsKFace P i Q₂) : Q₁ = Q₂ := by
  by_contra hne; rw [isFlag_def] at hC; rw [isKFace_iff] at hK₁ hK₂
  rcases hC.2.1 h₁ h₂ hne with hsub | hsub
  · have hlt := affineDim_lt_of_isFace_ne (hK₂.1.convex hP.convex)
      (isFace_iff.mpr ((isFace_iff.mp hK₁.1).mono hK₂.1.subset hsub)) hK₁.2.1 hne; omega
  · have hlt := affineDim_lt_of_isFace_ne (hK₁.1.convex hP.convex)
      (isFace_iff.mpr ((isFace_iff.mp hK₂.1).mono hK₁.1.subset hsub)) hK₂.2.1 (Ne.symm hne); omega

private lemma isFlag_exists_isKFace_pred {P : Set E} (hP : IsPolytope P)
    {C : Set (Set E)} (hC : IsFlag P C) {j : ℕ} (hj : 0 < j)
    {G : Set E} (hGC : G ∈ C) (hGK : IsKFace P j G) : ∃ H ∈ C, IsKFace P (j - 1) H := by
  classical
  obtain ⟨hGface, hGne, hGdim⟩ := isKFace_iff.mp hGK
  have hGpoly : IsPolytope G := hP.of_isFace hGface
  have hC_def := hC; rw [isFlag_def] at hC_def
  have hSfin : {Q ∈ C | Q.Nonempty ∧ Q ⊂ G}.Finite :=
    hP.finite_faces.subset fun _ hQ ↦ hC_def.1 hQ.1
  let S : Finset (Set E) := hSfin.toFinset
  obtain ⟨M, hMfaceG, hMne, hMG_ne, hbelow⟩ :
      ∃ M : Set E, IsFace G M ∧ M.Nonempty ∧ M ≠ G ∧ ∀ X ∈ C, X ⊂ G → X ⊆ M := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · have hGext_ne : (G.extremePoints ℝ).Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        have h1 := hGpoly.convexHull_extremePoints; rw [h, convexHull_empty] at h1
        exact hGne.ne_empty h1
      obtain ⟨v, hv⟩ := hGext_ne
      refine ⟨{v}, (hGpoly.isFace_iff_isExtreme (convex_singleton v)).mpr
        (isExtreme_singleton.mpr hv), singleton_nonempty v, fun heq ↦ by
          have h0 := affineDim_singleton v; rw [heq, hGdim] at h0; omega, fun X hXC hXG ↦ ?_⟩
      rcases X.eq_empty_or_nonempty with rfl | hXne
      · exact empty_subset _
      · exact False.elim (Finset.notMem_empty X (hSe ▸ hSfin.mem_toFinset.mpr ⟨hXC, hXne, hXG⟩))
    · obtain ⟨M, hMS, hMmax⟩ := exists_max_of_chain_finset hSne
        (hC_def.2.1.mono fun _ hQ ↦ (hSfin.mem_toFinset.mp hQ).1)
      obtain ⟨hMC, hMne, hMG⟩ := hSfin.mem_toFinset.mp hMS
      refine ⟨M, isFace_iff.mpr ((isFace_iff.mp (hC_def.1 hMC)).mono hGface.subset hMG.subset),
        hMne, hMG.ne, fun X hXC hXG ↦ ?_⟩
      rcases X.eq_empty_or_nonempty with rfl | hXne
      · exact empty_subset _
      · exact hMmax X (hSfin.mem_toFinset.mpr ⟨hXC, hXne, hXG⟩)
  obtain ⟨H, hHfac, hMH⟩ := exists_isFacet_superset hGpoly hMfaceG hMne hMG_ne
  have hHP : IsFace P H := hGface.trans hP hHfac.isFace
  have hHdim : affineDim H = j - 1 := by
    have h1 := hHfac.finrank_vectorSpan; rw [← affineDim_def, ← affineDim_def, hGdim] at h1; omega
  have heq : C = insert H C := hC_def.2.2 (insert H C) (insert_subset hHP hC_def.1)
    (by
      rintro A (rfl | hAC) B (rfl | hBC) hne
      · exact Or.inl Subset.rfl
      · rcases eq_or_ne B G with rfl | hBG
        · exact Or.inl hHfac.isFace.subset
        · exact (hC_def.2.1 hBC hGC hBG).elim
            (fun h ↦ Or.inr ((hbelow B hBC (h.ssubset_of_ne hBG)).trans hMH))
            (fun h ↦ Or.inl (hHfac.isFace.subset.trans h))
      · rcases eq_or_ne A G with rfl | hAG
        · exact Or.inr hHfac.isFace.subset
        · exact (hC_def.2.1 hAC hGC hAG).elim
            (fun h ↦ Or.inl ((hbelow A hAC (h.ssubset_of_ne hAG)).trans hMH))
            (fun h ↦ Or.inr (hHfac.isFace.subset.trans h))
      · exact hC_def.2.1 hAC hBC hne) (subset_insert H C)
  exact ⟨H, heq.symm ▸ mem_insert H C, isKFace_iff.mpr ⟨hHP, hHfac.nonempty, hHdim⟩⟩

/-- Every flag `C` of a nonempty convex polytope `P` contains an `i`-face for all `i ≤ affineDim P`.
-/
theorem IsFlag.exists_isKFace {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    {C : Set (Set E)} (hC : IsFlag P C) (i : ℕ) (hi : i ≤ affineDim P) :
    ∃ Q ∈ C, IsKFace P i Q := by
  suffices h : ∀ d : ℕ, d ≤ affineDim P → ∃ Q ∈ C, IsKFace P (affineDim P - d) Q by
    simpa [show affineDim P - (affineDim P - i) = i by omega] using h (affineDim P - i) (by omega)
  intro d; induction d with
  | zero => exact fun _ ↦ ⟨P, hC.self_mem, isKFace_iff.mpr ⟨isFace_self P, hne, by simp⟩⟩
  | succ d ih =>
    intro hd; obtain ⟨G, hGC, hGK⟩ := ih (by omega)
    obtain ⟨H, hHC, hHK⟩ := isFlag_exists_isKFace_pred hP hC (by omega) hGC hGK
    exact ⟨H, hHC, by simpa [show affineDim P - d - 1 = affineDim P - (d + 1) by omega] using hHK⟩

/-- **Jordan–Hölder flag equivalence**: for any nonempty convex polytope `P` in a
finite-dimensional real normed space, maximal chains of faces (`IsFlag P`) correspond bijectively
to graded chains `F : Fin (affineDim P + 1) → Set E` (`IsGradedFlag P F`) via
`F ↦ insert ∅ (Set.range F)`. -/
noncomputable def flagEquivGradedFlag {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    {C : Set (Set E) // IsFlag P C} ≃
      {F : Fin (affineDim P + 1) → Set E // IsGradedFlag P F} where
  toFun C :=
    let F : Fin (affineDim P + 1) → Set E := fun i ↦
      Classical.choose (C.property.exists_isKFace hP hne i.val (Nat.le_of_lt_succ i.isLt))
    have hF_spec : ∀ i : Fin (affineDim P + 1), F i ∈ C.val ∧ IsKFace P i.val (F i) := fun i ↦
      Classical.choose_spec (C.property.exists_isKFace hP hne i.val (Nat.le_of_lt_succ i.isLt))
    ⟨F, isGradedFlag_iff.mpr ⟨fun i ↦ (hF_spec i).2, fun i ↦ by
        have hC_def := C.property; rw [isFlag_def] at hC_def
        have hK1 := isKFace_iff.mp (hF_spec i.castSucc).2
        have hK2 := isKFace_iff.mp (hF_spec i.succ).2
        by_cases heq : F i.castSucc = F i.succ
        · exact heq.le
        · rcases hC_def.2.1 (hF_spec i.castSucc).1 (hF_spec i.succ).1 heq with hsub | hsub
          · exact hsub
          · have hdim := affineDim_mono hsub
            rw [hK1.2.2, hK2.2.2, Fin.val_castSucc, Fin.val_succ] at hdim; omega,
      C.property.eq_of_isKFace hP (hF_spec (Fin.last (affineDim P))).1 C.property.self_mem
        (hF_spec (Fin.last (affineDim P))).2 (isKFace_iff.mpr ⟨isFace_self P, hne, rfl⟩)⟩⟩
  invFun F := ⟨insert ∅ (Set.range F.val), F.property.isFlag_insert_empty_range hP⟩
  left_inv C := Subtype.ext <| by
    have hspec := fun i : Fin (affineDim P + 1) ↦
      Classical.choose_spec (C.property.exists_isKFace hP hne i.val (Nat.le_of_lt_succ i.isLt))
    refine Subset.antisymm (by rintro Q (rfl | ⟨i, rfl⟩); exacts [C.property.empty_mem,
        (hspec i).1])
      fun Q hQC ↦ ?_
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact mem_insert ∅ _
    · have hC_def := C.property; rw [isFlag_def] at hC_def
      have hQface : IsFace P Q := hC_def.1 hQC
      let i : Fin (affineDim P + 1) :=
        ⟨affineDim Q, Nat.lt_succ_of_le (affineDim_mono hQface.subset)⟩
      exact mem_insert_of_mem ∅ ⟨i, (C.property.eq_of_isKFace hP hQC (hspec i).1
        (isKFace_iff.mpr ⟨hQface, hQne, rfl⟩) (hspec i).2).symm⟩
  right_inv F := Subtype.ext <| funext fun i ↦ by
    let C : {C : Set (Set E) // IsFlag P C} :=
      ⟨insert ∅ (Set.range F.val), F.property.isFlag_insert_empty_range hP⟩
    have hspec := Classical.choose_spec
      (C.property.exists_isKFace hP hne i.val (Nat.le_of_lt_succ i.isLt))
    exact C.property.eq_of_isKFace hP hspec.1 (mem_insert_of_mem ∅ ⟨i, rfl⟩) hspec.2
        (F.property.isKFace i)

@[simp]
theorem flagEquivGradedFlag_symm_apply {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    (F : {F : Fin (affineDim P + 1) → Set E // IsGradedFlag P F}) :
    ((flagEquivGradedFlag hP hne).symm F).val = insert ∅ (Set.range F.val) := rfl

/-- Each face in `flagEquivGradedFlag hP hne C` belongs to the flag `C`. -/
theorem flagEquivGradedFlag_apply_mem {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    (C : {C : Set (Set E) // IsFlag P C}) (i : Fin (affineDim P + 1)) :
    (flagEquivGradedFlag hP hne C).val i ∈ C.val :=
  (Classical.choose_spec
    (C.property.exists_isKFace hP hne i.val (Nat.le_of_lt_succ i.isLt))).1

/-- For a nonempty convex polytope `P`, `flagCount P` equals the cardinality of graded flags of `P`.
-/
theorem IsPolytope.flagCount_eq_natCard_gradedFlag {P : Set E} (hP : IsPolytope P)
    (hne : P.Nonempty) :
    flagCount P = Nat.card {F : Fin (affineDim P + 1) → Set E // IsGradedFlag P F} :=
  flagCount_def P ▸ Nat.card_congr (flagEquivGradedFlag hP hne)

/-- Full-dimensional specialization of `Convex.flagEquivGradedFlag` when `IsFullDimensional P` and
`Module.finrank ℝ E = d` (valid for all `d ≥ 0`, including `d = 0`). -/
noncomputable def flagEquivGradedFlagOfFinrank {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    {C : Set (Set E) // IsFlag P C} ≃
      {F : Fin (d + 1) → Set E // IsGradedFlag P F} :=
  (flagEquivGradedFlag hP hfull.nonempty).trans (gradedFlagCongr (hfull.affineDim_eq.trans hd))

/-- Definitional unfolding of `Convex.flagEquivGradedFlagOfFinrank`. -/
theorem flagEquivGradedFlagOfFinrank_def {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    flagEquivGradedFlagOfFinrank hP hfull hd =
      (flagEquivGradedFlag hP hfull.nonempty).trans
        (gradedFlagCongr (hfull.affineDim_eq.trans hd)) := rfl

/-- Each face in `flagEquivGradedFlagOfFinrank hP hfull hd C` belongs to the flag `C`. -/
theorem flagEquivGradedFlagOfFinrank_apply_mem {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (C : {C : Set (Set E) // IsFlag P C}) (i : Fin (d + 1)) :
    (flagEquivGradedFlagOfFinrank hP hfull hd C).val i ∈ C.val := by
  rw [flagEquivGradedFlagOfFinrank_def, Equiv.trans_apply, gradedFlagCongr_apply]
  exact flagEquivGradedFlag_apply_mem hP hfull.nonempty C _

@[simp]
theorem flagEquivGradedFlagOfFinrank_symm_apply {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (F : {F : Fin (d + 1) → Set E // IsGradedFlag P F}) :
    ((flagEquivGradedFlagOfFinrank hP hfull hd).symm F).val = insert ∅ (Set.range F.val) := by
  rw [flagEquivGradedFlagOfFinrank, Equiv.symm_trans_apply, flagEquivGradedFlag_symm_apply]
  congr 1; exact (Equiv.surjective _).range_comp F.val

/-- For a full-dimensional convex polytope `P` in dimension `d`, `flagCount P` equals the
cardinality of graded flags indexed by `Fin (d + 1)`. -/
theorem flagCount_eq_natCard_gradedFlagOfFinrank {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    flagCount P = Nat.card {F : Fin (d + 1) → Set E // IsGradedFlag P F} :=
  flagCount_def P ▸ Nat.card_congr (flagEquivGradedFlagOfFinrank hP hfull hd)

/-- For a nonempty convex polytope `P`, `(hP.finite_gradedFlags (affineDim P)).toFinset` has
cardinality `flagCount P`. -/
@[simp]
theorem card_toFinset_finite_gradedFlags {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (hP.finite_gradedFlags (affineDim P)).toFinset.card = flagCount P := by
  rw [hP.flagCount_eq_natCard_gradedFlag hne, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    (hP.finite_gradedFlags (affineDim P)).mem_toFinset)

/-- For a full-dimensional convex polytope `P` in dimension `d`,
`(hP.finite_gradedFlags d).toFinset.card = flagCount P`. -/
theorem card_toFinset_finite_gradedFlags_of_finrank {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    (hP.finite_gradedFlags d).toFinset.card = flagCount P := by
  rw [flagCount_eq_natCard_gradedFlagOfFinrank hP hfull hd, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (hP.finite_gradedFlags d).mem_toFinset)

/-- Equivalence decomposing graded flags of `P` (`affineDim P = k + 1`) by their penultimate facet
`H = F (Fin.last k).castSucc` and the induced graded flag on `H`. -/
noncomputable def gradedFlagFacetSigmaEquiv {P : Set E} (hP : IsPolytope P) {k : ℕ}
    (hk : affineDim P = k + 1) :
    {F : Fin (k + 2) → Set E // IsGradedFlag P F} ≃
      Σ H : hP.finite_facets.toFinset, {F₀ : Fin (k + 1) → Set E // IsGradedFlag H.val F₀} :=
  let e : {F : Fin (k + 2) → Set E // IsGradedFlag P F} ≃
      {q : hP.finite_facets.toFinset × (Fin (k + 1) → Set E) // IsGradedFlag q.1.val q.2} :=
    { toFun := fun F ↦
        let H : Set E := F.val (Fin.last k).castSucc
        have hHfac : IsFacet P H := (isFacet_iff_isKFace_sub_one (by omega)).mpr <| by
          simpa [H, show affineDim P - 1 =
              k by omega] using F.property.isKFace (Fin.last k).castSucc
        ⟨(⟨H, hP.finite_facets.mem_toFinset.mpr hHfac⟩, fun i ↦ F.val i.castSucc),
          isGradedFlag_iff.mpr ⟨fun i ↦ by
              have hiK := isKFace_iff.mp (F.property.isKFace i.castSucc)
              have hi_sub := F.property.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
              exact isKFace_iff.mpr ⟨isFace_iff.mpr ((isFace_iff.mp hiK.1).mono
                hHfac.isFace.subset hi_sub), hiK.2.1, by simpa [Fin.val_castSucc] using hiK.2.2⟩,
            fun i ↦ F.property.subset_succ i.castSucc, rfl⟩⟩
      invFun := fun q ↦
        have hHfac : IsFacet P q.val.1.val := hP.finite_facets.mem_toFinset.mp q.val.1.property
        ⟨Fin.lastCases P q.val.2, by
          refine isGradedFlag_iff.mpr ⟨fun i ↦ i.lastCases ?_ fun j ↦ ?_,
            fun i ↦ i.lastCases ?_ fun j ↦ ?_, Fin.lastCases_last⟩
          · simp only [Fin.val_last, Fin.lastCases_last]
            exact isKFace_iff.mpr ⟨isFace_self P, hHfac.nonempty.mono hHfac.isFace.subset, hk⟩
          · simp only [Fin.val_castSucc, Fin.lastCases_castSucc]
            have hjK := isKFace_iff.mp (q.property.isKFace j)
            exact isKFace_iff.mpr ⟨hHfac.isFace.trans hP hjK.1, hjK.2⟩
          · simp only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc,
              q.property.last_eq]
            exact hHfac.isFace.subset
          · rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
            exact q.property.subset_succ j⟩
      left_inv := fun F ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only; refine i.lastCases ?_ fun j ↦ Fin.lastCases_castSucc j
        rw [Fin.lastCases_last]; exact F.property.last_eq.symm
      right_inv := fun q ↦ Subtype.ext <| Prod.ext
        (Subtype.ext (by dsimp only; exact (Fin.lastCases_castSucc
            (Fin.last k)).trans q.property.last_eq))
        (funext fun i ↦ by dsimp only; exact Fin.lastCases_castSucc i) }
  e.trans { toFun := fun q ↦ ⟨q.val.1, ⟨q.val.2, q.property⟩⟩, invFun :=
      fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp]
theorem gradedFlagFacetSigmaEquiv_apply_fst {P : Set E} (hP : IsPolytope P) {k : ℕ}
    (hk : affineDim P = k + 1) (F : {F : Fin (k + 2) → Set E // IsGradedFlag P F}) :
    ((gradedFlagFacetSigmaEquiv hP hk F).1 : Set E) = F.val (Fin.last k).castSucc := rfl

@[simp]
theorem gradedFlagFacetSigmaEquiv_apply_snd {P : Set E} (hP : IsPolytope P) {k : ℕ}
    (hk : affineDim P = k + 1) (F : {F : Fin (k + 2) → Set E // IsGradedFlag P F}) :
    ((gradedFlagFacetSigmaEquiv hP hk F).2 : Fin (k + 1) → Set E) = fun i ↦ F.val i.castSucc := rfl

@[simp]
theorem gradedFlagFacetSigmaEquiv_symm_apply {P : Set E} (hP : IsPolytope P) {k : ℕ}
    (hk : affineDim P = k + 1)
    (p : Σ H : hP.finite_facets.toFinset, {F₀ : Fin (k + 1) → Set E // IsGradedFlag H.val F₀}) :
    ((gradedFlagFacetSigmaEquiv hP hk).symm p).val = Fin.lastCases P p.2.val := rfl

/-- **Facet recursion for flag counts**: for `1 ≤ affineDim P`, `flagCount P` equals the sum of
`flagCount H` over all facets `H` of `P`. -/
theorem IsPolytope.flagCount_eq_sum_facets {P : Set E} (hP : IsPolytope P)
    (hdim : 1 ≤ affineDim P) :
    flagCount P = ∑ H ∈ hP.finite_facets.toFinset, flagCount H := by
  have hne : P.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, affineDim_empty] at hdim; omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, affineDim P = k + 1 := ⟨affineDim P - 1, by omega⟩
  have : ∀ H : hP.finite_facets.toFinset,
      Finite {F₀ : Fin (k + 1) → Set E // IsGradedFlag H.val F₀} :=
    fun H ↦ ((hP.of_isFace (hP.finite_facets.mem_toFinset.mp H.property).isFace).finite_gradedFlags
      k).to_subtype
  rw [hP.flagCount_eq_natCard_gradedFlag hne, Nat.card_congr (gradedFlagCongr hk),
    Nat.card_congr (gradedFlagFacetSigmaEquiv hP hk), Nat.card_sigma,
    Finset.sum_coe_sort hP.finite_facets.toFinset
      (fun H ↦ Nat.card {F₀ : Fin (k + 1) → Set E // IsGradedFlag H F₀})]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hHfac : IsFacet P H := hP.finite_facets.mem_toFinset.mp hH
  have hHdim : affineDim H = k := by
    have h1 := hHfac.finrank_vectorSpan; rw [← affineDim_def, ← affineDim_def, hk] at h1; omega
  rw [(hP.of_isFace hHfac.isFace).flagCount_eq_natCard_gradedFlag hHfac.nonempty]
  exact (Nat.card_congr (gradedFlagCongr hHdim)).symm

/-- Every nonempty convex polytope in a finite-dimensional real normed space has `0 < flagCount P`.
-/
theorem IsPolytope.flagCount_pos {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    0 < flagCount P := by
  suffices h : ∀ d : ℕ, ∀ Q : Set E, IsPolytope Q → Q.Nonempty → affineDim Q = d →
      0 < flagCount Q from h (affineDim P) P hP hne rfl
  intro d; induction d with
  | zero =>
    intro Q _ ⟨x, hx⟩ hQdim
    have hsub := affineDim_eq_zero_iff_subsingleton.mp hQdim
    rw [Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hx))
      (singleton_subset_iff.mpr hx), flagCount_singleton]; exact zero_lt_one
  | succ d ih =>
    intro Q hQ hQne hQdim
    obtain ⟨v, hv⟩ : (Q.extremePoints ℝ).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      have h1 := hQ.convexHull_extremePoints; rw [h, convexHull_empty] at h1; exact hQne.ne_empty h1
    obtain ⟨H, hHfac, -⟩ := exists_isFacet_superset hQ
      ((hQ.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv))
      (singleton_nonempty v) fun heq ↦ by
        have h0 := affineDim_singleton v; rw [heq, hQdim] at h0; omega
    have hHdim : affineDim H = d := by
      have h1 := hHfac.finrank_vectorSpan; rw [← affineDim_def, ← affineDim_def, hQdim] at h1; omega
    rw [hQ.flagCount_eq_sum_facets (by omega)]
    exact lt_of_lt_of_le (ih H (hQ.of_isFace hHfac.isFace) hHfac.nonempty hHdim)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hQ.finite_facets.mem_toFinset.mpr hHfac))

/-- Every nonempty convex polytope admits at least one graded flag of length `affineDim P + 1`. -/
theorem IsPolytope.nonempty_gradedFlag {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    Nonempty {F : Fin (affineDim P + 1) → Set E // IsGradedFlag P F} := by
  obtain ⟨⟨C⟩, -⟩ := Nat.card_pos_iff.mp (flagCount_def P ▸ hP.flagCount_pos hne)
  exact ⟨flagEquivGradedFlag hP hne C⟩

/-- Affine equivalences between finite-dimensional real normed spaces preserve `Convex.flagCount`.
-/
theorem flagCount_image_affineEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᵃ[ℝ] E') (P : Set E) : flagCount (e '' P) = flagCount P := by
  simpa [AffineEquiv.coe_toContinuousAffineEquiv] using
    flagCount_image_continuousAffineEquiv e.toContinuousAffineEquiv P

private lemma flagCount_image_injective_affineMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {P : Set E} (hP : IsPolytope P) {f : E →ᵃ[ℝ] E'} (hf : Function.Injective f) :
    flagCount (f '' P) = flagCount P := by
  have hfP : IsPolytope (f '' P) := by
    classical obtain ⟨S, rfl⟩ := hP; exact ⟨S.image f, by
      rw [Finset.coe_image]; exact (f.image_convexHull (S : Set E)).symm⟩
  have hconv (Q : Set E) : Convex ℝ (f '' Q) ↔ Convex ℝ Q :=
    ⟨fun hc x hx y hy a b ha hb hab ↦ by
        have hmem := hc ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab
        rw [eq_sub_of_add_eq hab] at hmem ⊢
        rw [show (1 - b) • f x + b • f y = f ((1 - b) • x + b • y) by
          simpa [AffineMap.lineMap_apply_module] using (f.apply_lineMap x y b).symm] at hmem
        obtain ⟨z, hzQ, hfz⟩ := hmem; exact hf hfz ▸ hzQ, fun hc ↦ hc.affine_image f⟩
  have hext (Q : Set E) (hQP : Q ⊆ P) : IsExtreme ℝ (f '' P) (f '' Q) ↔ IsExtreme ℝ P Q := by
    rw [isExtreme_iff, isExtreme_iff]
    refine ⟨fun ⟨_, he⟩ ↦ ⟨hQP, fun x₁ hx₁ x₂ hx₂ x hxQ hseg ↦ ?_⟩,
      fun ⟨_, he⟩ ↦ ⟨Set.image_mono hQP, ?_⟩⟩
    · obtain ⟨z, hz, hfz⟩ := he ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨x, hxQ, rfl⟩
        (image_openSegment ℝ f x₁ x₂ ▸ ⟨x, hseg, rfl⟩)
      exact hf hfz ▸ hz
    · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x, hxQ, rfl⟩ hfseg
      obtain ⟨z, hzseg, hfz⟩ := image_openSegment ℝ f x₁ x₂ ▸ hfseg
      exact ⟨x₁, he hx₁ hx₂ hxQ (hf hfz ▸ hzseg), rfl⟩
  have hpre {Q' : Set E'} (hQ' : IsFace (f '' P) Q') : IsFace P (P ∩ f ⁻¹' Q') := by
    have hQQ' : f '' (P ∩ f ⁻¹' Q') = Q' := Subset.antisymm
      (by rintro _ ⟨_, ⟨_, hxQ'⟩, rfl⟩; exact hxQ')
      (fun y hyQ' ↦ by obtain ⟨x, hxP, rfl⟩ := hQ'.subset hyQ'; exact ⟨x, ⟨hxP, hyQ'⟩, rfl⟩)
    have hQ'e := hQQ' ▸ hfP.isFace_iff_convex_and_isExtreme.mp hQ'
    exact hP.isFace_iff_convex_and_isExtreme.mpr
      ⟨(hconv _).mp hQ'e.1, (hext _ inter_subset_left).mp hQ'e.2⟩
  symm; refine flagCount_eq_of_faceOrderIso
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨f '' Q, hfP.isFace_iff_convex_and_isExtreme.mpr
        ⟨(hconv Q).mpr (hP.isFace_iff_convex_and_isExtreme.mp hQ).1,
         (hext Q hQ.subset).mpr (hP.isFace_iff_convex_and_isExtreme.mp hQ).2⟩⟩
      invFun := fun ⟨Q', hQ'⟩ ↦ ⟨P ∩ f ⁻¹' Q', hpre hQ'⟩
      left_inv := fun ⟨Q, hQ⟩ ↦ Subtype.ext <| Subset.antisymm
        (fun x ⟨_, hx⟩ ↦ by obtain ⟨z, hzQ, hfz⟩ := hx; exact hf hfz ▸ hzQ)
        (fun x hxQ ↦ ⟨hQ.subset hxQ, x, hxQ, rfl⟩)
      right_inv := fun ⟨Q', hQ'⟩ ↦ Subtype.ext <| Subset.antisymm
        (by rintro _ ⟨_, ⟨_, hxQ'⟩, rfl⟩; exact hxQ')
        (fun y hyQ' ↦ by obtain ⟨x, hxP, rfl⟩ := hQ'.subset hyQ'; exact ⟨x, ⟨hxP, hyQ'⟩, rfl⟩)
      map_rel_iff' := fun {Q₁ Q₂} ↦ by
        change f '' Q₁.val ⊆ f '' Q₂.val ↔ Q₁.val ⊆ Q₂.val
        exact ⟨fun h x hx ↦ by obtain ⟨z, hz, hfz⟩ := h ⟨x, hx, rfl⟩; exact hf hfz ▸ hz,
          fun h ↦ Set.image_mono h⟩ }

private lemma affineDim_image_injective_affineMap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {f : E₁ →ᵃ[ℝ] E₂} (hf : Function.Injective f) (S : Set E₁) :
    affineDim (f '' S) = affineDim S := by
  have hlin_inj : Function.Injective f.linear := fun u v huv ↦ by
    have h1 : f (u +ᵥ (0 : E₁)) = f (v +ᵥ (0 : E₁)) := by rw [f.map_vadd, f.map_vadd, huv]
    simpa using hf h1
  have hrng : LinearMap.range (f.linear.comp (vectorSpan ℝ S).subtype) =
      (vectorSpan ℝ S).map f.linear := by rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [affineDim_def, affineDim_def,
    show vectorSpan ℝ (f '' S) = (vectorSpan ℝ S).map f.linear from (f.map_vectorSpan).symm, ← hrng]
  exact (LinearEquiv.ofInjective (f.linear.comp (vectorSpan ℝ S).subtype)
    (hlin_inj.comp Subtype.val_injective)).finrank_eq.symm

end JordanHolder

section PolarFlagInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polar duality invariance of flag counts**: for any convex polytope `P` containing `0` in its
interior, the polar polytope `P°` has the same number of flags as `P`. -/
theorem flagCount_oneSidedPolar {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    flagCount (InnerProductSpace.oneSidedPolar P) = flagCount P :=
  (flagCount_eq_of_faceOrderAntiIso (dualFaceOrderIsoOfZeroMemInterior hP h0)).symm

end PolarFlagInvariance

/-! ### 3. Explicit flag counts for simplices and symmetric unit cubes -/

section ExplicitFlagCounts

section ClosedSimplexAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma isPolytope_closedSimplex {n : ℕ} (s : Affine.Simplex ℝ E n) :
    IsPolytope s.closedSimplex := by
  classical exact ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]⟩

private lemma affineDim_closedSimplex {n : ℕ} (s : Affine.Simplex ℝ E n) :
    affineDim s.closedSimplex = n := by
  rw [affineDim_def, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan]
  exact s.independent.finrank_vectorSpan (Fintype.card_fin _)

end ClosedSimplexAlg

section ClosedSimplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every closed `n`-simplex in a finite-dimensional real normed space has `(n + 1)!` flags. -/
theorem flagCount_closedSimplex {n : ℕ} (s : Affine.Simplex ℝ E n) :
    flagCount s.closedSimplex = (n + 1)! := by
  classical
  induction n with
  | zero =>
    have hrange : Set.range s.points = {s.points 0} := by
      ext x; simp only [Set.mem_range, mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ (Fin.eq_zero i ▸ hi).symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    rw [Affine.Simplex.closedSimplex_def, hrange, convexHull_singleton, flagCount_singleton]; rfl
  | succ n ih =>
    have hpoly : IsPolytope s.closedSimplex := isPolytope_closedSimplex s
    have hdim : affineDim s.closedSimplex = n + 1 := affineDim_closedSimplex s
    let H : Fin (n + 2) → Set E := fun j ↦ (s.faceOpposite j).closedSimplex
    have hH_faceSet (j : Fin (n + 2)) : H j = s.faceSet ({j}ᶜ) := s.faceOpposite_closedSimplex j
    have hH_fac (j : Fin (n + 2)) : IsFacet s.closedSimplex (H j) := by
      rw [isFacet_iff_isKFace_sub_one (by omega), isKFace_iff]
      refine ⟨(isFace_closedSimplex_iff s).mpr ⟨({j}ᶜ : Finset (Fin (n + 2))), by
          rw [hH_faceSet j, Affine.Simplex.faceSet_def]⟩,
        (s.faceOpposite j).closedSimplex_nonempty, ?_⟩
      rw [hdim, Nat.add_sub_cancel]; exact affineDim_closedSimplex (s.faceOpposite j)
    have hH_inj : Function.Injective H := fun j₁ j₂ heq ↦ by
      by_contra hne
      have hmem : s.points j₁ ∈ H j₂ := by
        rw [hH_faceSet j₂, s.point_mem_faceSet_iff]; simp [hne]
      rw [← heq, hH_faceSet j₁, s.point_mem_faceSet_iff] at hmem; simp at hmem
    have hfacets_eq : hpoly.finite_facets.toFinset = Finset.univ.image H := by
      ext F; simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨fun hF ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ hH_fac j⟩
      obtain ⟨I, rfl⟩ := (isFace_closedSimplex_iff s).mp hF.isFace
      let K : Finset (Fin (n + 2)) := I.toFinite.toFinset
      have hFK : convexHull ℝ (s.points '' I) = s.faceSet K := by
        rw [Affine.Simplex.faceSet_def, Set.Finite.coe_toFinset]
      have hKne : K ≠ Finset.univ := fun hall ↦ hF.ne (by rw [hFK, hall, s.faceSet_univ])
      obtain ⟨j, hjnot⟩ : ∃ j : Fin (n + 2), j ∉ K := by
        by_contra hall; push Not at hall; exact hKne (Finset.eq_univ_of_forall hall)
      have hsub : convexHull ℝ (s.points '' I) ⊆ H j := by
        rw [hFK, hH_faceSet j]
        exact s.faceSet_mono fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr
          fun hij ↦ hjnot (hij ▸ hi))
      refine ⟨j, by_contra fun hne_Hj ↦ ?_⟩
      have hlt := affineDim_lt_of_isFace_ne ((hH_fac j).isFace.convex hpoly.convex)
        (isFace_iff.mpr ((isFace_iff.mp hF.isFace).mono (hH_fac j).isFace.subset hsub))
        hF.nonempty (Ne.symm hne_Hj)
      have h1 := hF.finrank_vectorSpan
      have hdimHj : affineDim (H j) = n := affineDim_closedSimplex (s.faceOpposite j)
      rw [← affineDim_def, ← affineDim_def, hdim] at h1; omega
    rw [hpoly.flagCount_eq_sum_facets (by omega), hfacets_eq,
      Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hH_inj heq)]
    simp only [H, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.factorial_succ]

end ClosedSimplex

/-- The standard full-dimensional `d`-simplex `TauCeti.fullSimplex d` has `(d + 1)!` flags. -/
theorem flagCount_fullSimplex (d : ℕ) : flagCount (TauCeti.fullSimplex d) = (d + 1)! := by
  rw [← Affine.Simplex.stdEuclideanSimplex_closedSimplex d, flagCount_closedSimplex]

/-- The symmetric unit `d`-cube `Convex.symmUnitCube d = [-1, 1]^d` is a convex polytope. -/
theorem isPolytope_symmUnitCube (d : ℕ) : IsPolytope (symmUnitCube d) := by
  refine (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨⟨0, zero_mem_symmUnitCube d⟩,
    (isConvexBody_symmUnitCube d).isCompact, ?_⟩).2
  let g : Fin d × Bool → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ) := fun p ↦
    let l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      if p.2 then EuclideanSpace.proj p.1 else -EuclideanSpace.proj p.1
    { toFun := fun x ↦ l x - 1, linear := l.toLinearMap
      map_vadd' := fun x v ↦ by simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, map_add]; ring
      cont := l.continuous.sub continuous_const }
  have hpres : symmUnitCube d = {x | ∀ p : Fin d × Bool, g p x ≤ 0} := by
    ext x; simp only [mem_symmUnitCube_iff, abs_le, mem_ofPred_eq, Prod.forall, Bool.forall_bool]
    exact ⟨fun hx i ↦ ⟨by change -(x i) - 1 ≤ 0; linarith [(hx i).1],
        by change x i - 1 ≤ 0; linarith [(hx i).2]⟩,
      fun h i ↦ ⟨by have h0 : -(x i) - 1 ≤ 0 := (h i).1; linarith,
        by have h1 : x i - 1 ≤ 0 := (h i).2; linarith⟩⟩
  rw [hpres]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The symmetric unit `d`-cube `Convex.symmUnitCube d` is full-dimensional for every `d : ℕ`. -/
theorem isFullDimensional_symmUnitCube (d : ℕ) : IsFullDimensional (symmUnitCube d) := by
  rw [isFullDimensional_iff]
  exact (isConvexBody_symmUnitCube d).convex.interior_nonempty_iff_affineSpan_eq_top.mp
    (isConvexBody_symmUnitCube d).nonempty_interior

private def cubeInsertAffineMap (d : ℕ) (k : Fin (d + 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun y := WithLp.toLp 2 (k.insertNth (if b then (1 : ℝ) else -1) y.ofLp)
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 (k.insertNth 0 v.ofLp)
      map_add' := fun u v ↦ by ext m; refine k.succAboveCases (by simp) (fun j ↦ by simp) m
      map_smul' := fun r v ↦ by ext m; refine k.succAboveCases (by simp) (fun j ↦ by simp) m }
  map_vadd' y v := by
    ext m
    refine k.succAboveCases (by simp [vadd_eq_add]) (fun j ↦ by simp [vadd_eq_add, add_comm]) m

private lemma cubeInsertAffineMap_injective (d : ℕ) (k : Fin (d + 1)) (b : Bool) :
    Function.Injective (cubeInsertAffineMap d k b) := fun y₁ y₂ heq ↦ by
  ext j; simpa [cubeInsertAffineMap] using
    congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z (k.succAbove j)) heq

private lemma isFace_inter_level {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {M : Set E} (l : StrongDual ℝ E) (c : ℝ) (hle : ∀ z ∈ M, l z ≤ c) :
    IsFace M {x ∈ M | l x = c} := by
  rw [isFace_iff]; rintro ⟨x₀, hx₀M, hx₀c⟩; refine ⟨l, ?_⟩
  ext x; exact and_congr_right fun hxM ↦
    ⟨fun hxc y hyM ↦ hxc ▸ hle y hyM, fun hmax ↦ le_antisymm (hle x hxM) (hx₀c ▸ hmax x₀ hx₀M)⟩

/-- The symmetric unit `d`-cube `[-1, 1]^d` has `2 ^ d * d !` flags for every `d : ℕ`. -/
theorem flagCount_symmUnitCube (d : ℕ) : flagCount (symmUnitCube d) = 2 ^ d * d ! := by
  classical
  induction d with
  | zero =>
    rw [Subset.antisymm (fun x _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0))
      (singleton_subset_iff.mpr (zero_mem_symmUnitCube 0)), flagCount_singleton]; rfl
  | succ d ih =>
    have hpoly := isPolytope_symmUnitCube (d + 1)
    have hdim : affineDim (symmUnitCube (d + 1)) = d + 1 := by
      rw [(isFullDimensional_symmUnitCube (d + 1)).affineDim_eq, finrank_euclideanSpace_fin]
    let H : Fin (d + 1) × Bool → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      fun p ↦ {x ∈ symmUnitCube (d + 1) | x p.1 = if p.2 then 1 else -1}
    have hH_img (p : Fin (d + 1) × Bool) :
        cubeInsertAffineMap d p.1 p.2 '' symmUnitCube d = H p := by
      ext x; simp only [Set.mem_image, H, mem_ofPred_eq, mem_symmUnitCube_iff]
      refine ⟨?_, fun ⟨hx, hxk⟩ ↦ ⟨WithLp.toLp 2 (fun j ↦ x (p.1.succAbove j)),
        fun j ↦ hx (p.1.succAbove j), by
          ext m; refine p.1.succAboveCases (by simpa [cubeInsertAffineMap] using hxk.symm)
            (fun j ↦ by simp [cubeInsertAffineMap]) m⟩⟩
      rintro ⟨y, hy, rfl⟩
      refine ⟨fun m ↦ p.1.succAboveCases ?_ (fun j ↦ by simpa [cubeInsertAffineMap] using hy j) m,
        by simp [cubeInsertAffineMap]⟩
      have hb : |if p.2 then (1 : ℝ) else -1| ≤ 1 := by rcases p.2 <;> norm_num
      simpa [cubeInsertAffineMap] using hb
    have hH_face (p : Fin (d + 1) × Bool) : IsFace (symmUnitCube (d + 1)) (H p) := by
      rcases p with ⟨k, (_ | _)⟩
      · rw [show H (k, false) =
            {x ∈ symmUnitCube (d + 1) | (-EuclideanSpace.proj k : StrongDual ℝ _) x = 1} by
          ext x; exact and_congr_right fun _ ↦
            ⟨fun h ↦ by change -(x k) = 1; simp at h; linarith,
             fun h ↦ by change -(x k) = 1 at h; simp; linarith⟩]
        exact isFace_inter_level _ 1 fun z hz ↦ by
          change -(z k) ≤ 1; linarith [(abs_le.mp (mem_symmUnitCube_iff.mp hz k)).1]
      · exact isFace_inter_level (EuclideanSpace.proj k) 1 fun z hz ↦
          (abs_le.mp (mem_symmUnitCube_iff.mp hz k)).2
    have hH_fac (p : Fin (d + 1) × Bool) : IsFacet (symmUnitCube (d + 1)) (H p) := by
      rw [isFacet_iff_isKFace_sub_one (by omega), isKFace_iff]
      refine ⟨hH_face p, by rw [← hH_img p]; exact ⟨_, ⟨0, zero_mem_symmUnitCube d, rfl⟩⟩, ?_⟩
      rw [← hH_img p, affineDim_image_injective_affineMap
        (cubeInsertAffineMap_injective d p.1 p.2),
        (isFullDimensional_symmUnitCube d).affineDim_eq, finrank_euclideanSpace_fin, hdim]; omega
    have hH_inj : Function.Injective H := by
      rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
      let w := cubeInsertAffineMap d k₁ b₁ 0
      have hw1 : w ∈ H (k₁, b₁) := hH_img (k₁, b₁) ▸ ⟨0, zero_mem_symmUnitCube d, rfl⟩
      have hwk₂ : w k₂ = if b₂ then 1 else -1 := (heq ▸ hw1).2
      obtain rfl : k₁ = k₂ := by
        by_contra hne; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
        have h0 : w (k₁.succAbove j) = 0 := by simp [w, cubeInsertAffineMap]
        rw [h0] at hwk₂; rcases b₂ <;> norm_num at hwk₂
      have hb : (if b₁ then (1 : ℝ) else -1) = if b₂ then 1 else -1 := by
        simpa [w, cubeInsertAffineMap] using hwk₂
      rcases b₁ <;> rcases b₂ <;> norm_num at hb <;> rfl
    have hfacets_eq : hpoly.finite_facets.toFinset = Finset.univ.image H := by
      ext F; simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨fun hF ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ hH_fac p⟩
      obtain ⟨x₀, hx₀int⟩ := hF.nonempty.intrinsicInterior (hF.isFace.convex hpoly.convex)
      have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀int
      have hx₀C : x₀ ∈ symmUnitCube (d + 1) := hF.isFace.subset hx₀F
      obtain ⟨k, hxk⟩ : ∃ k : Fin (d + 1), |x₀ k| = 1 := by
        by_contra hnone; push Not at hnone
        have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |x k| < 1} := by
          rw [show {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |x k| < 1} =
              ⋂ k : Fin (d + 1), {x | |x k| < 1} by ext; simp]
          exact isOpen_iInter_of_finite fun k ↦
            isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const
        exact hF.ne ((isFace_iff.mp hF.isFace).eq_of_mem_intrinsicInterior hx₀F
          (interior_subset_intrinsicInterior (mem_interior.mpr ⟨_,
            fun x hx ↦ mem_symmUnitCube_iff.mpr fun k ↦ (hx k).le, hU_open,
            fun k ↦ lt_of_le_of_ne (mem_symmUnitCube_iff.mp hx₀C k) (hnone k)⟩)))
      let b : Bool := decide (x₀ k = 1)
      have hx₀_Hp : x₀ ∈ H (k, b) := ⟨hx₀C, by
        rcases eq_or_eq_neg_of_abs_eq hxk with h1 | hm1 <;> simp [b, *]⟩
      have hsub : F ⊆ H (k, b) := fun y hy ↦
        (((isFace_iff.mp (hF.isFace.inter (hH_face (k, b)))).mono hF.isFace.subset
          inter_subset_left).eq_of_mem_intrinsicInterior ⟨hx₀F, hx₀_Hp⟩ hx₀int ▸ hy).2
      refine ⟨(k, b), by_contra fun hne_FH ↦ ?_⟩
      have hlt := affineDim_lt_of_isFace_ne ((hH_face (k, b)).convex hpoly.convex)
        (isFace_iff.mpr ((isFace_iff.mp hF.isFace).mono (hH_face (k, b)).subset hsub))
        hF.nonempty (Ne.symm hne_FH)
      have h1 := hF.finrank_vectorSpan; have h2 := (hH_fac (k, b)).finrank_vectorSpan
      rw [← affineDim_def, ← affineDim_def, hdim] at h1 h2; omega
    have hH_flag (p : Fin (d + 1) × Bool) : flagCount (H p) = 2 ^ d * d ! := by
      rw [← hH_img p, flagCount_image_injective_affineMap (isPolytope_symmUnitCube d)
        (cubeInsertAffineMap_injective d p.1 p.2), ih]
    rw [hpoly.flagCount_eq_sum_facets (by omega), hfacets_eq,
      Finset.sum_image (fun p₁ _ p₂ _ heq ↦ hH_inj heq)]
    simp only [hH_flag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, Nat.factorial_succ, pow_succ]; ring

end ExplicitFlagCounts

/-! ### 4. Kalai's flag conjecture and unconditional low-dimensional theorems -/

section KalaiFlagConjecture

/-- **Kalai's flag conjecture** in dimension `d` (G. Kalai, *The number of faces of
centrally-symmetric simple polytopes*, Graphs Combin. **5** (1989), 389–391): every
full-dimensional origin-symmetric convex polytope `P ⊆ ℝ^d` (`-P = P`) has at least
`2 ^ d * d !` flags, matching the flag count of `[-1, 1]^d` and its polar cross-polytope. -/
def KalaiFlagConjecture (d : ℕ) : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin d)),
    IsPolytope P → IsFullDimensional P → -P = P → 2 ^ d * d ! ≤ flagCount P

/-- Definitional unfolding of `Convex.KalaiFlagConjecture`. -/
theorem kalaiFlagConjecture_def (d : ℕ) :
    KalaiFlagConjecture d = (∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsPolytope P → IsFullDimensional P → -P = P → 2 ^ d * d ! ≤ flagCount P) := rfl

@[simp, grind =]
theorem kalaiFlagConjecture_iff {d : ℕ} :
    KalaiFlagConjecture d ↔ ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsPolytope P → IsFullDimensional P → -P = P → 2 ^ d * d ! ≤ flagCount P := Iff.rfl

/-- Unconditional proof of Kalai's flag conjecture in dimension `0`. -/
theorem kalaiFlagConjecture_zero : KalaiFlagConjecture 0 := by
  rw [kalaiFlagConjecture_iff]; intro P hP hfull hsym
  obtain ⟨x, hx⟩ := hfull.nonempty
  have h0P : (0 : EuclideanSpace ℝ (Fin 0)) ∈ P := by
    have h := hP.convex hx (hsym ▸ Set.neg_mem_neg.mpr hx)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by module] at h
  rw [Subset.antisymm (fun y _ ↦ mem_singleton_iff.mpr (Subsingleton.elim y 0))
    (singleton_subset_iff.mpr h0P), flagCount_singleton]; norm_num

/-- Unconditional proof of Kalai's flag conjecture in dimension `1`. -/
theorem kalaiFlagConjecture_one : KalaiFlagConjecture 1 := by
  classical
  rw [kalaiFlagConjecture_iff]; intro P hP hfull hsym
  have hdim : affineDim P = 1 := by rw [hfull.affineDim_eq, finrank_euclideanSpace_fin]
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ P.extremePoints ℝ, v ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : P ⊆ {0} := hP.convexHull_extremePoints ▸
      convexHull_min (fun v hv ↦ mem_singleton_iff.mpr (hall v hv)) (convex_singleton 0)
    have hle := affineDim_mono hsub; rw [hdim, affineDim_singleton] at hle; omega
  have hnv : -v ∈ P.extremePoints ℝ := by
    rw [← hsym, mem_extremePoints_iff_left]
    refine ⟨Set.neg_mem_neg.mpr hv.1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    have hv_seg : v ∈ openSegment ℝ (-x₁) (-x₂) := by
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
      have hneg := congrArg Neg.neg heq
      rw [neg_add, ← smul_neg, ← smul_neg, neg_neg] at hneg
      exact ⟨a, b, ha, hb, hab, hneg⟩
    exact neg_eq_iff_eq_neg.mp ((mem_extremePoints_iff_left.mp hv).2
      (-x₁) (Set.mem_neg.mp hx₁) (-x₂) (Set.mem_neg.mp hx₂) hv_seg)
  have hne_v : ({v} : Set (EuclideanSpace ℝ (Fin 1))) ≠ {-v} := fun heq ↦ hv0 <| by
    have hv_eq : v = -v := mem_singleton_iff.mp (heq ▸ mem_singleton v)
    ext i; have hi : v i = -(v i) := congrArg (· i) hv_eq; change v i = 0; linarith
  have hfac_of_ext {w : EuclideanSpace ℝ (Fin 1)} (hw : w ∈ P.extremePoints ℝ) : IsFacet P {w} :=
    (isFacet_iff_isKFace_sub_one (by omega)).mpr <| isKFace_iff.mpr
      ⟨(hP.isFace_iff_isExtreme (convex_singleton w)).mpr (isExtreme_singleton.mpr hw),
        singleton_nonempty w, by rw [affineDim_singleton, hdim]⟩
  have hsub_fin : ({({v} : Set _), {-v}} : Finset _) ⊆ hP.finite_facets.toFinset := by
    intro F hF; rw [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact (Finset.mem_insert.mp hF).elim (fun h ↦ h ▸ hfac_of_ext hv)
      fun h ↦ Finset.mem_singleton.mp h ▸ hfac_of_ext hnv
  have hle_sum := Finset.sum_le_sum_of_subset (f := flagCount) hsub_fin
  rw [Finset.sum_pair hne_v, flagCount_singleton, flagCount_singleton] at hle_sum
  rw [hP.flagCount_eq_sum_facets (by omega)]; simpa using hle_sum

end KalaiFlagConjecture

end Convex
