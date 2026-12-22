module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.LinearAlgebra.LinearIndependent.GeneralPosition

import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.LinearAlgebra.LinearIndependent.Extraction.Estimates

/-!
# General Position in Coordinate Spaces and Field-Tower Extraction Estimates

This module develops structural characterizations, permanence equivalences, subspace and hyperplane
intersection bounds, explicit basis and moment-curve constructions, and strictly monotone
field-tower extraction estimates on top of `TauCeti.InGeneralPosition` and
`TauCeti.LinearAlgebra.LinearIndependent.Extraction`.

## Main declarations

* `TauCeti.inGeneralPosition_def`, `TauCeti.inGeneralPosition_zero`,
  `TauCeti.inGeneralPosition_of_card_lt`, `TauCeti.inGeneralPosition_one_iff`,
  `TauCeti.inGeneralPosition_one_iff_apply`, `TauCeti.inGeneralPosition_two_iff_det_ne_zero`:
  unfolding characterization, vacuous cardinality regimes, and low-dimensional criteria.
* `TauCeti.InGeneralPosition.comp_equiv_iff`, `TauCeti.InGeneralPosition.comp_linearEquiv`,
  `TauCeti.InGeneralPosition.comp_matrix_iff`, `TauCeti.InGeneralPosition.mulVec_iff`:
  exact permanence equivalences under reindexing, linear automorphisms, and nonsingular matrix
  actions.
* `TauCeti.inGeneralPosition_iff_forall_finset_card_eq`,
  `TauCeti.InGeneralPosition.linearIndependent_of_subset_card_eq`,
  `TauCeti.InGeneralPosition.linearIndependent_of_card_le`,
  `TauCeti.inGeneralPosition_iff_forall_finset_card_le`:
  finset characterizations and linear independence of subfamilies of size at most `n`.
* `TauCeti.InGeneralPosition.span_eq_top`, `TauCeti.InGeneralPosition.basisOfCardEq`,
  `TauCeti.InGeneralPosition.basisOfInjective`,
  `TauCeti.InGeneralPosition.forall_dotProduct_eq_zero_iff`,
  `TauCeti.InGeneralPosition.not_forall_mem_of_ne_top`,
  `TauCeti.InGeneralPosition.card_lt_of_forall_mem`,
  `TauCeti.InGeneralPosition.card_le_finrank_of_forall_mem`:
  spanning and basis promotion for `n`-element subfamilies, triviality of common orthogonal
  complements, and proper-subspace / hyperplane intersection bounds.
* `TauCeti.basisOneOptionPiSingleNe`, `TauCeti.vandermondeVec`,
  `TauCeti.inGeneralPosition_vandermondeVec`, `TauCeti.inGeneralPosition_vandermondeVec_iff`,
  `TauCeti.inGeneralPosition_vandermondeVec_iff_of_card_le`,
  `TauCeti.inGeneralPosition_vandermondeVec_iff_of_infinite`,
  `TauCeti.inGeneralPosition_vandermondeVec_two_iff`:
  coordinate-plus-sum basis and general position along the Vandermonde moment curve.
* `LinearIndependent.div_ceil_card_le_finrank`,
  `TauCeti.exists_strictMono_linearIndependent_comp_of_le`,
  `TauCeti.exists_strictMono_linearIndependent_comp_of_lt_finrank_span`,
  `TauCeti.exists_strictMono_linearIndependent_comp_finrank_mul`,
  `Fin.nsmul_sum_le_sum_of_monotone`,
  `TauCeti.exists_strictMono_linearIndependent_comp_finrank_mul_nsmul_sum_le`,
  `TauCeti.exists_strictMono_linearIndependent_comp_finrank_mul_sum_le_div`,
  `TauCeti.exists_strictMono_linearIndependent_comp_finrank_mul_prod_and_sum_le`:
  ceiling-division span bound, strictly monotone prefix-bounded extraction, and additive/joint
  multiplicative-and-additive field-tower extraction estimates.
* `TauCeti.exists_inGeneralPosition_fin_two_rat`,
  `TauCeti.exists_not_inGeneralPosition_fin_two_rat`,
  `TauCeti.exists_inGeneralPosition_fin_three_rat`,
  `TauCeti.exists_not_inGeneralPosition_fin_three_rat`:
  concrete non-vacuity and non-tautology witnesses in `Fin 2 → ℚ` and `Fin 3 → ℚ`.
-/

public section

open Function Matrix Module Submodule

namespace TauCeti

section LowDimensionAndCriteria

variable {K ι κ : Type*} [Field K] {n : ℕ}

/-- Unfolding characterization of `TauCeti.InGeneralPosition`: `L : ι → Fin n → K` is in general
position iff `L ∘ e` is `K`-linearly independent for every injective `e : Fin n → ι`. -/
theorem inGeneralPosition_def {L : ι → Fin n → K} :
    InGeneralPosition L ↔ ∀ e : Fin n → ι, Injective e → LinearIndependent K (L ∘ e) := by
  rw [inGeneralPosition_iff_det_ne_zero]
  refine forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
  exact ((Matrix.linearIndependent_row_iff
    (A := Matrix.of fun i j ↦ L (e i) j)).trans Matrix.nonsingular_iff_det_ne_zero).symm

/-- Every family of vectors in `Fin 0 → K` is in general position. -/
@[simp]
theorem inGeneralPosition_zero (L : ι → Fin 0 → K) : InGeneralPosition L := by
  rw [inGeneralPosition_def]
  exact fun _ _ ↦ linearIndependent_empty_type

/-- Any family indexed by fewer than `n` elements is vacuously in general position. -/
theorem inGeneralPosition_of_card_lt [Fintype ι] (hcard : Fintype.card ι < n)
    (L : ι → Fin n → K) : InGeneralPosition L := by
  rw [inGeneralPosition_def]
  exact fun e he ↦ absurd (Fintype.card_le_of_injective e he) (by simpa using hcard.not_ge)

/-- Any family on an empty index type is vacuously in general position when `0 < n`. -/
theorem inGeneralPosition_of_isEmpty [IsEmpty ι] (hn : 0 < n) (L : ι → Fin n → K) :
    InGeneralPosition L := by
  rw [inGeneralPosition_def]
  exact fun e _ ↦ isEmptyElim (e ⟨0, hn⟩)

/-- In `Fin 1 → K`, general position holds if and only if every vector `L i` is nonzero. -/
theorem inGeneralPosition_one_iff {L : ι → Fin 1 → K} :
    InGeneralPosition L ↔ ∀ i, L i ≠ 0 := by
  rw [inGeneralPosition_def]
  refine ⟨fun hL i ↦ ?_, fun h e _ ↦ linearIndependent_unique_iff.mpr (h (e default))⟩
  simpa using (hL (fun _ ↦ i) (injective_of_subsingleton _)).ne_zero (0 : Fin 1)

/-- In `Fin 1 → K`, general position holds if and only if every coordinate `L i 0` is nonzero. -/
theorem inGeneralPosition_one_iff_apply {L : ι → Fin 1 → K} :
    InGeneralPosition L ↔ ∀ i, L i 0 ≠ 0 := by
  rw [inGeneralPosition_one_iff]
  refine forall_congr' fun i ↦ not_congr ⟨fun hi ↦ by simpa using congrFun hi 0, fun hi ↦ ?_⟩
  ext j; fin_cases j; exact hi

/-- In `Fin 2 → K`, general position holds iff every pair of distinct indices has nonzero `2 × 2`
determinant `L i 0 * L j 1 - L i 1 * L j 0 ≠ 0`. -/
theorem inGeneralPosition_two_iff_det_ne_zero {L : ι → Fin 2 → K} :
    InGeneralPosition L ↔ ∀ i j, i ≠ j → L i 0 * L j 1 - L i 1 * L j 0 ≠ 0 := by
  rw [inGeneralPosition_iff_det_ne_zero]
  constructor
  · intro hL i j hij
    simpa [Matrix.det_fin_two] using hL ![i, j] (Matrix.injective_pair_iff_ne.mpr hij)
  · intro h e he
    simpa [Matrix.det_fin_two] using h (e 0) (e 1) (he.ne (by decide))

private lemma exists_injective_fin_apply_zero_one {n : ℕ} (hn : 2 ≤ n)
    (hι : ∃ f : Fin n → ι, Injective f) {i j : ι} (hij : i ≠ j) :
    ∃ e : Fin n → ι, Injective e ∧ e ⟨0, by omega⟩ = i ∧ e ⟨1, by omega⟩ = j := by
  classical
  obtain ⟨f, hf⟩ := hι
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h ↦ by simp [z0, z1] at h
  let π₁ : Equiv.Perm ι := Equiv.swap (f z0) i
  have hπ₁0 : π₁ (f z0) = i := Equiv.swap_apply_left (f z0) i
  have hne : π₁ (f z1) ≠ i := hπ₁0 ▸ π₁.injective.ne (hf.ne hz01.symm)
  let π₂ : Equiv.Perm ι := Equiv.swap (π₁ (f z1)) j
  refine ⟨(π₁.trans π₂) ∘ f, (π₁.trans π₂).injective.comp hf, ?_, ?_⟩
  · change π₂ (π₁ (f z0)) = i
    exact hπ₁0.symm ▸ Equiv.swap_apply_of_ne_of_ne hne.symm hij
  · exact Equiv.swap_apply_left (π₁ (f z1)) j

namespace InGeneralPosition

variable {L : ι → Fin n → K}

/-- Every injective `Fin n`-indexed subfamily of `L` is `K`-linearly independent. -/
theorem linearIndependent_comp (hL : InGeneralPosition L) {e : Fin n → ι} (he : Injective e) :
    LinearIndependent K (L ∘ e) :=
  inGeneralPosition_def.mp hL e he

/-- Reindexing along an equivalence preserves general position in both directions. -/
@[simp, grind =]
theorem comp_equiv_iff (e : κ ≃ ι) : InGeneralPosition (L ∘ e) ↔ InGeneralPosition L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_injective e e.injective⟩
  convert h.comp_injective e.symm e.symm.injective using 1
  ext i; simp

/-- Postcomposing with a `K`-linear equivalence on `Fin n → K` preserves general position. -/
@[simp]
theorem comp_linearEquiv (φ : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    InGeneralPosition (fun i ↦ φ (L i)) ↔ InGeneralPosition L := by
  rw [inGeneralPosition_def, inGeneralPosition_def]
  refine forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
  exact LinearMap.linearIndependent_iff φ.toLinearMap φ.ker

/-- Postcomposing with an injective `K`-linear endomorphism preserves general position. -/
theorem comp_linearMap (hL : InGeneralPosition L) (φ : (Fin n → K) →ₗ[K] (Fin n → K))
    (hφ : Injective φ) : InGeneralPosition (fun i ↦ φ (L i)) :=
  (comp_linearEquiv (φ.linearEquivOfInjective hφ rfl)).mpr hL

/-- Transforming `L i` to `Aᵀ *ᵥ L i` by a nonsingular matrix `A` preserves general position. -/
theorem comp_matrix_iff {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    InGeneralPosition (fun i ↦ Aᵀ *ᵥ L i) ↔ InGeneralPosition L := by
  simpa only [Matrix.mulVec_transpose] using inGeneralPosition_vecMul_iff hA

/-- Left-multiplying `L i` by a nonsingular matrix `A` preserves general position. -/
theorem mulVec_iff {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    InGeneralPosition (fun i ↦ A *ᵥ L i) ↔ InGeneralPosition L := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  simpa only [Matrix.transpose_transpose] using comp_matrix_iff (L := L) hAt

/-- When `2 ≤ n` and `ι` admits an injection from `Fin n`, any family in general position is
injective. -/
theorem injective (hL : InGeneralPosition L) (hn : 2 ≤ n) (hι : ∃ f : Fin n → ι, Injective f) :
    Injective L := by
  intro i j hij
  by_contra hne
  obtain ⟨e, he, he0, he1⟩ := exists_injective_fin_apply_zero_one hn hι hne
  have h01 : (L ∘ e) ⟨0, by omega⟩ = (L ∘ e) ⟨1, by omega⟩ := by
    simp [Function.comp_apply, he0, he1, hij]
  have heq := (hL.linearIndependent_comp he).injective h01
  simp at heq

/-- General position is equivalent to linear independence of every `n`-element finset subfamily. -/
theorem _root_.TauCeti.inGeneralPosition_iff_forall_finset_card_eq :
    InGeneralPosition L ↔ ∀ s : Finset ι, s.card = n → LinearIndependent K (fun i : s ↦ L i) := by
  classical
  refine ⟨fun hL s hs ↦ (hL.linearIndepOn s hs).linearIndependent, fun h ↦ ?_⟩
  rw [inGeneralPosition_def]
  intro e he
  let s : Finset ι := Finset.univ.image e
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective Finset.univ he, Finset.card_univ, Fintype.card_fin]
  let e' : Fin n ≃ s := Equiv.ofBijective
    (fun j ↦ ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩)
    ⟨fun a b hab ↦ he (congrArg Subtype.val hab), fun ⟨x, hx⟩ ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
  exact (linearIndependent_equiv e').mpr (h s hs)

/-- Any subfamily contained in an `n`-element finset of indices is `K`-linearly independent. -/
theorem linearIndependent_of_subset_card_eq (hL : InGeneralPosition L) {s t : Finset ι}
    (hst : s ⊆ t) (ht : t.card = n) : LinearIndependent K (fun i : s ↦ L i) :=
  (hL.linearIndepOn t ht).mono (Finset.coe_subset.mpr hst)

/-- When `n ≤ Fintype.card ι`, every subfamily of cardinality at most `n` is `K`-linearly
independent. -/
theorem linearIndependent_of_card_le [Fintype ι] (hL : InGeneralPosition L)
    (hn : n ≤ Fintype.card ι) (s : Finset ι) (hs : s.card ≤ n) :
    LinearIndependent K (fun i : s ↦ L i) := by
  classical
  obtain ⟨t, hst, _, ht⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs (by simpa using hn)
  exact hL.linearIndependent_of_subset_card_eq hst ht

/-- When `n ≤ Fintype.card ι`, general position holds iff every finset of size at most `n` indexes a
`K`-linearly independent subfamily. -/
theorem _root_.TauCeti.inGeneralPosition_iff_forall_finset_card_le [Fintype ι]
    (hn : n ≤ Fintype.card ι) :
    InGeneralPosition L ↔
      ∀ s : Finset ι, s.card ≤ n → LinearIndependent K (fun i : s ↦ L i) :=
  ⟨fun hL s hs ↦ hL.linearIndependent_of_card_le hn s hs, fun h ↦
    inGeneralPosition_iff_forall_finset_card_eq.mpr fun s hs ↦ h s hs.le⟩

/-- When `0 < n ≤ Fintype.card ι`, every vector in a family in general position is nonzero. -/
theorem ne_zero_of_card_le [Fintype ι] (hL : InGeneralPosition L) (hn0 : 0 < n)
    (hn : n ≤ Fintype.card ι) (i : ι) : L i ≠ 0 := by
  classical
  exact (hL.linearIndependent_of_card_le hn {i} (by simp [Nat.succ_le_of_lt hn0])).ne_zero
    ⟨i, Finset.mem_singleton_self i⟩

/-- Any `n`-element injective subfamily of `L` spans `Fin n → K`. -/
theorem span_range_comp_eq_top (hL : InGeneralPosition L) {e : Fin n → ι} (he : Injective e) :
    Submodule.span K (Set.range (L ∘ e)) = ⊤ :=
  (hL.linearIndependent_comp he).span_eq_top_of_card_eq_finrank'
    ((Fintype.card_fin n).trans (Module.finrank_fin_fun K).symm)

/-- The image of any `n`-element finset under a family in general position spans `Fin n → K`. -/
theorem span_eq_top (hL : InGeneralPosition L) (s : Finset ι) (hs : s.card = n) :
    Submodule.span K (L '' (s : Set ι)) = ⊤ := by
  rw [Set.image_eq_range]
  exact (hL.linearIndepOn s hs).span_eq_top_of_card_eq_finrank'
    ((Fintype.card_coe s).trans (hs.trans (Module.finrank_fin_fun K).symm))

/-- An `n`-element finset of indices promotes a family in general position to a `K`-basis of
`Fin n → K`. -/
noncomputable def basisOfCardEq (hL : InGeneralPosition L) (s : Finset ι) (hs : s.card = n) :
    Module.Basis s K (Fin n → K) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i : s ↦ L i) (hL.linearIndepOn s hs)
    ((Fintype.card_coe s).trans (hs.trans (Module.finrank_fin_fun K).symm))

/-- Explicit definition of `InGeneralPosition.basisOfCardEq` via
`basisOfLinearIndependentOfCardEqFinrank'`. -/
theorem basisOfCardEq_def (hL : InGeneralPosition L) (s : Finset ι) (hs : s.card = n) :
    hL.basisOfCardEq s hs =
      basisOfLinearIndependentOfCardEqFinrank' (fun i : s ↦ L i) (hL.linearIndepOn s hs)
        ((Fintype.card_coe s).trans (hs.trans (Module.finrank_fin_fun K).symm)) := by rfl

/-- The underlying function of `hL.basisOfCardEq s hs` is the restriction `fun i : s ↦ L i`. -/
theorem coe_basisOfCardEq (hL : InGeneralPosition L) (s : Finset ι) (hs : s.card = n) :
    ⇑(hL.basisOfCardEq s hs) = fun i : s ↦ L i :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- Evaluation of `hL.basisOfCardEq s hs` at an index `i : s` yields `L i`. -/
@[simp, grind =]
theorem basisOfCardEq_apply (hL : InGeneralPosition L) (s : Finset ι) (hs : s.card = n) (i : s) :
    hL.basisOfCardEq s hs i = L i := by rw [coe_basisOfCardEq]

/-- An injection `e : Fin n → ι` promotes a family in general position to a `Fin n`-indexed
`K`-basis of `Fin n → K`. -/
noncomputable def basisOfInjective (hL : InGeneralPosition L) {e : Fin n → ι} (he : Injective e) :
    Module.Basis (Fin n) K (Fin n → K) :=
  basisOfLinearIndependentOfCardEqFinrank' (L ∘ e) (hL.linearIndependent_comp he)
    ((Fintype.card_fin n).trans (Module.finrank_fin_fun K).symm)

/-- Explicit definition of `InGeneralPosition.basisOfInjective` via
`basisOfLinearIndependentOfCardEqFinrank'`. -/
theorem basisOfInjective_def (hL : InGeneralPosition L) {e : Fin n → ι} (he : Injective e) :
    hL.basisOfInjective he =
      basisOfLinearIndependentOfCardEqFinrank' (L ∘ e) (hL.linearIndependent_comp he)
        ((Fintype.card_fin n).trans (Module.finrank_fin_fun K).symm) := by rfl

/-- The underlying function of `hL.basisOfInjective he` is the reindexed family `L ∘ e`. -/
theorem coe_basisOfInjective (hL : InGeneralPosition L) {e : Fin n → ι} (he : Injective e) :
    ⇑(hL.basisOfInjective he) = L ∘ e :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- Evaluation of `hL.basisOfInjective he` at `j : Fin n` yields `L (e j)`. -/
@[simp, grind =]
theorem basisOfInjective_apply (hL : InGeneralPosition L) {e : Fin n → ι} (he : Injective e)
    (j : Fin n) : hL.basisOfInjective he j = L (e j) := by
  rw [coe_basisOfInjective, Function.comp_apply]

/-- Viewing `L i` as the linear form `x ↦ L i ⬝ᵥ x`, the common zero locus of any `n` distinct
forms from a family in general position is `{0}`. -/
theorem forall_dotProduct_eq_zero_iff (hL : InGeneralPosition L) {s : Finset ι} (hs : s.card = n)
    (x : Fin n → K) : (∀ i ∈ s, L i ⬝ᵥ x = 0) ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx i _ ↦ by simp [hx]⟩
  let φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun y ↦ y ⬝ᵥ x
      map_add' := fun y₁ y₂ ↦ add_dotProduct y₁ y₂ x
      map_smul' := fun c y ↦ smul_dotProduct c y x }
  have hle : Submodule.span K (L '' (s : Set ι)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hx i hi
  rw [hL.span_eq_top s hs, top_le_iff] at hle
  ext j
  have hj : Pi.single j (1 : K) ∈ LinearMap.ker φ := by rw [hle]; trivial
  simpa [φ] using hj

/-- No `n`-element subfamily of `L` lies in a proper subspace `W ≠ ⊤` of `Fin n → K`. -/
theorem not_forall_mem_of_ne_top (hL : InGeneralPosition L) {W : Submodule K (Fin n → K)}
    (hW : W ≠ ⊤) {s : Finset ι} (hs : s.card = n) : ¬ ∀ i ∈ s, L i ∈ W := by
  intro hall
  apply hW
  rw [← top_le_iff, ← hL.span_eq_top s hs, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact hall i hi

/-- Every `n`-element subfamily contains at least one vector outside any proper subspace `W ≠ ⊤`. -/
theorem exists_notMem_of_ne_top (hL : InGeneralPosition L) {W : Submodule K (Fin n → K)}
    (hW : W ≠ ⊤) {s : Finset ι} (hs : s.card = n) : ∃ i ∈ s, L i ∉ W := by
  have hnot := hL.not_forall_mem_of_ne_top hW hs
  push Not at hnot
  exact hnot

/-- Any finset of indices whose vectors lie in a proper subspace `W ≠ ⊤` has size `< n`. -/
theorem card_lt_of_forall_mem (hL : InGeneralPosition L) {W : Submodule K (Fin n → K)}
    (hW : W ≠ ⊤) {s : Finset ι} (hsW : ∀ i ∈ s, L i ∈ W) : s.card < n := by
  by_contra! hge
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hge
  exact hL.not_forall_mem_of_ne_top hW ht fun i hi ↦ hsW i (hts hi)

/-- When `n ≤ Fintype.card ι`, any finset of indices mapped into a proper subspace `W ≠ ⊤` has
cardinality at most `Module.finrank K W`. -/
theorem card_le_finrank_of_forall_mem [Fintype ι] (hL : InGeneralPosition L)
    (hn : n ≤ Fintype.card ι) {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) {s : Finset ι}
    (hsW : ∀ i ∈ s, L i ∈ W) : s.card ≤ Module.finrank K W := by
  have hlt : s.card < n := hL.card_lt_of_forall_mem hW hsW
  have hli := hL.linearIndependent_of_card_le hn s hlt.le
  let v : s → W := fun i ↦ ⟨L i.val, hsW i.val i.property⟩
  have hv : LinearIndependent K v := hli.of_comp W.subtype
  simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank

/-- Any finset of indices annihilated by a nonzero linear functional has size `< n`. -/
theorem card_lt_of_forall_apply_eq_zero (hL : InGeneralPosition L)
    {φ : (Fin n → K) →ₗ[K] K} (hφ : φ ≠ 0) {s : Finset ι} (hsφ : ∀ i ∈ s, φ (L i) = 0) :
    s.card < n :=
  hL.card_lt_of_forall_mem (W := LinearMap.ker φ) (by rwa [Ne, LinearMap.ker_eq_top])
    fun i hi ↦ LinearMap.mem_ker.mpr (hsφ i hi)

end InGeneralPosition

end LowDimensionAndCriteria

section Constructions

private def optionSubtypeNeEquiv {n : ℕ} (k : Fin n) :
    Option {j : Fin n // j ≠ k} ≃ Fin n where
  toFun o := o.casesOn' k Subtype.val
  invFun i := if h : i = k then none else some ⟨i, h⟩
  left_inv o := by cases o with | none => simp | some j => simp [j.property]
  right_inv i := by by_cases h : i = k <;> simp [h]

section CoordinateBasis

variable {K : Type*} [Field K] {n : ℕ}

/-- The cardinality of `Option {j : Fin n // j ≠ k}` equals `Module.finrank K (Fin n → K)`. -/
theorem card_option_subtype_ne_eq_finrank (k : Fin n) :
    Fintype.card (Option {j : Fin n // j ≠ k}) = Module.finrank K (Fin n → K) :=
  (Fintype.card_congr (optionSubtypeNeEquiv k)).trans
    ((Fintype.card_fin n).trans (Module.finrank_fin_fun K).symm)

/-- Omitting the `k`th standard basis vector of `Fin n → K` and adjoining the all-ones vector
produces a `K`-basis of `Fin n → K` indexed by `Option {j : Fin n // j ≠ k}`. -/
noncomputable def basisOneOptionPiSingleNe (k : Fin n) :
    Module.Basis (Option {j : Fin n // j ≠ k}) K (Fin n → K) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun o : Option {j : Fin n // j ≠ k} ↦
      o.casesOn' (fun _ ↦ (1 : K)) (fun j ↦ Pi.single j.val (1 : K)))
    (linearIndependent_one_option_piSingle_ne k)
    (card_option_subtype_ne_eq_finrank k)

/-- Explicit definition of `basisOneOptionPiSingleNe` via
`basisOfLinearIndependentOfCardEqFinrank'`. -/
theorem basisOneOptionPiSingleNe_def (k : Fin n) :
    basisOneOptionPiSingleNe (K := K) k =
      basisOfLinearIndependentOfCardEqFinrank'
        (fun o : Option {j : Fin n // j ≠ k} ↦
          o.casesOn' (fun _ ↦ (1 : K)) (fun j ↦ Pi.single j.val (1 : K)))
        (linearIndependent_one_option_piSingle_ne k)
        (card_option_subtype_ne_eq_finrank k) := by rfl

/-- The underlying function of `basisOneOptionPiSingleNe k` maps `none` to the all-ones vector and
`some j` to `Pi.single j.1 1`. -/
theorem coe_basisOneOptionPiSingleNe (k : Fin n) :
    ⇑(basisOneOptionPiSingleNe (K := K) k) =
      fun o : Option {j : Fin n // j ≠ k} ↦
        o.casesOn' (fun _ ↦ (1 : K)) (fun j ↦ Pi.single j.val (1 : K)) :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- Pointwise evaluation of `basisOneOptionPiSingleNe k` at an index `o`. -/
@[simp, grind =]
theorem basisOneOptionPiSingleNe_apply (k : Fin n) (o : Option {j : Fin n // j ≠ k}) :
    basisOneOptionPiSingleNe (K := K) k o =
      o.casesOn' (fun _ ↦ (1 : K)) (fun j ↦ Pi.single j.val (1 : K)) := by
  rw [coe_basisOneOptionPiSingleNe]

/-- The `none` basis vector of `basisOneOptionPiSingleNe k` is the all-ones vector. -/
theorem basisOneOptionPiSingleNe_none (k : Fin n) :
    basisOneOptionPiSingleNe (K := K) k none = fun _ ↦ (1 : K) := by simp

/-- The `some j` basis vector of `basisOneOptionPiSingleNe k` is the standard basis vector
`Pi.single j.1 1`. -/
theorem basisOneOptionPiSingleNe_some (k : Fin n) (j : {j : Fin n // j ≠ k}) :
    basisOneOptionPiSingleNe (K := K) k (some j) = Pi.single j.val (1 : K) := by simp

/-- The omitted `k`th coordinate vector equals the all-ones basis vector `none` minus the sum of the
remaining coordinate basis vectors `some j` (`j ≠ k`). -/
theorem piSingle_eq_sub_sum_basisOneOptionPiSingleNe (k : Fin n) :
    (Pi.single k (1 : K) : Fin n → K) =
      basisOneOptionPiSingleNe k none -
        ∑ j : {j : Fin n // j ≠ k}, basisOneOptionPiSingleNe k (some j) := by
  ext i
  simp only [Pi.sub_apply, Finset.sum_apply, basisOneOptionPiSingleNe_apply, Option.casesOn'_none,
    Option.casesOn'_some]
  by_cases hik : i = k
  · subst hik
    have hsum : ∑ j : {j : Fin n // j ≠ i}, (Pi.single j.val (1 : K) : Fin n → K) i = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne j.property.symm 1
    simp [hsum]
  · have hsum : ∑ j : {j : Fin n // j ≠ k}, (Pi.single j.val (1 : K) : Fin n → K) i = 1 := by
      rw [Finset.sum_eq_single ⟨i, hik⟩]
      · simp
      · intro j _ hji
        exact Pi.single_eq_of_ne (fun h ↦ hji (Subtype.ext h.symm)) 1
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [Pi.single_eq_of_ne hik, hsum, sub_self]

end CoordinateBasis

section VandermondeCurve

/-- The Vandermonde moment-curve vector `(1, t, t², …, tⁿ⁻¹) : Fin n → M` in a monoid `M`. -/
def vandermondeVec {M : Type*} [Monoid M] (n : ℕ) (t : M) : Fin n → M :=
  fun j ↦ t ^ (j : ℕ)

/-- Explicit function formula for `vandermondeVec`. -/
theorem vandermondeVec_def {M : Type*} [Monoid M] (n : ℕ) (t : M) :
    vandermondeVec n t = fun j : Fin n ↦ t ^ (j : ℕ) := by rfl

/-- The `j`th coordinate of `vandermondeVec n t` is `t ^ (j : ℕ)`. -/
@[simp, grind =]
theorem vandermondeVec_apply {M : Type*} [Monoid M] (n : ℕ) (t : M) (j : Fin n) :
    vandermondeVec n t j = t ^ (j : ℕ) := by rfl

/-- Assembling `n` Vandermonde vectors as rows produces `Matrix.vandermonde`. -/
theorem matrix_of_vandermondeVec {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    Matrix.of (fun i ↦ vandermondeVec n (v i)) = Matrix.vandermonde v := by
  ext i j; simp

/-- When `2 ≤ n`, `vandermondeVec n : M → Fin n → M` is injective via coordinate `1`. -/
theorem vandermondeVec_injective {M : Type*} [Monoid M] {n : ℕ} (hn : 2 ≤ n) :
    Injective (vandermondeVec (M := M) n) := by
  intro a b hab
  simpa using congrFun hab ⟨1, by omega⟩

/-- Evaluating the Vandermonde moment curve along an injective family `t : ι → K` over a field `K`
yields a family in general position in `Fin n → K`. -/
theorem inGeneralPosition_vandermondeVec {K ι : Type*} [Field K] {n : ℕ} {t : ι → K}
    (ht : Injective t) : InGeneralPosition (fun i ↦ vandermondeVec n (t i)) := by
  rw [inGeneralPosition_iff_det_ne_zero]
  intro e he
  have hmat : (Matrix.of fun i j ↦ vandermondeVec n (t (e i)) j) = Matrix.vandermonde (t ∘ e) := by
    ext i j; simp
  rw [hmat, Matrix.det_vandermonde_ne_zero_iff]
  exact ht.comp he

/-- Over any field `K`, `n` Vandermonde vectors at pairwise distinct points `v : Fin n → K` are
`K`-linearly independent. -/
theorem linearIndependent_vandermondeVec {K : Type*} [Field K] {n : ℕ} {v : Fin n → K}
    (hv : Injective v) : LinearIndependent K (fun i ↦ vandermondeVec n (v i)) :=
  (inGeneralPosition_iff_linearIndependent (Fintype.card_fin n)).mp
    (inGeneralPosition_vandermondeVec hv)

/-- Over any field `K` and `n : ℕ`, the full moment curve `vandermondeVec n : K → Fin n → K` is in
general position. -/
@[simp]
theorem inGeneralPosition_vandermondeVec_id (K : Type*) [Field K] (n : ℕ) :
    InGeneralPosition (vandermondeVec n : K → Fin n → K) :=
  inGeneralPosition_vandermondeVec injective_id

/-- When `2 ≤ n` and `ι` admits an injection from `Fin n`, `i ↦ vandermondeVec n (t i)` is in
general position in `Fin n → K` if and only if `t` is injective. -/
@[simp]
theorem inGeneralPosition_vandermondeVec_iff {K ι : Type*} [Field K] {n : ℕ} {t : ι → K}
    (hn : 2 ≤ n) (hι : ∃ e : Fin n → ι, Injective e) :
    InGeneralPosition (fun i ↦ vandermondeVec n (t i)) ↔ Injective t :=
  ⟨fun hL ↦ (hL.injective hn hι).of_comp (f := vandermondeVec n), inGeneralPosition_vandermondeVec⟩

/-- Finite-index form of `inGeneralPosition_vandermondeVec_iff` under `2 ≤ n ≤ Fintype.card ι`. -/
theorem inGeneralPosition_vandermondeVec_iff_of_card_le {K ι : Type*} [Field K] [Fintype ι]
    {n : ℕ} {t : ι → K} (hn : 2 ≤ n) (hι : n ≤ Fintype.card ι) :
    InGeneralPosition (fun i ↦ vandermondeVec n (t i)) ↔ Injective t := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact inGeneralPosition_vandermondeVec_iff hn
    ⟨e ∘ Fin.castLEEmb hι, e.injective.comp (Fin.castLEEmb hι).injective⟩

/-- Infinite-index form of `inGeneralPosition_vandermondeVec_iff` when `2 ≤ n`. -/
@[simp]
theorem inGeneralPosition_vandermondeVec_iff_of_infinite {K ι : Type*} [Field K] [Infinite ι]
    {n : ℕ} {t : ι → K} (hn : 2 ≤ n) :
    InGeneralPosition (fun i ↦ vandermondeVec n (t i)) ↔ Injective t :=
  inGeneralPosition_vandermondeVec_iff hn
    ⟨Infinite.natEmbedding ι ∘ Fin.val, (Infinite.natEmbedding ι).injective.comp Fin.val_injective⟩

/-- In dimension two (`n = 2`), `i ↦ vandermondeVec 2 (t i)` is in general position iff `t` is
injective, unconditionally for every index type `ι`. -/
@[simp]
theorem inGeneralPosition_vandermondeVec_two_iff {K ι : Type*} [Field K] {t : ι → K} :
    InGeneralPosition (fun i ↦ vandermondeVec 2 (t i)) ↔ Injective t := by
  refine ⟨fun hL i j htij ↦ ?_, inGeneralPosition_vandermondeVec⟩
  by_contra hij
  have hdet := inGeneralPosition_two_iff_det_ne_zero.mp hL i j hij
  simp [htij, sub_self] at hdet

end VandermondeCurve

end Constructions

end TauCeti

section TowerExtractionAndEstimates

namespace LinearIndependent

variable {F K E V W ι : Type*} [Field F] [DivisionRing K] [Semiring E] [Nontrivial E]
  [Algebra F K] [Algebra F E] [Module.Finite F K]
  [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]
  [Fintype ι] {f : V →ₗ[F] W} {u : ι → V}

/-- Ceiling-division form of `LinearIndependent.card_le_finrank_mul`: if `f ∘ u` is `E`-linearly
independent for `f : V →ₗ[F] W`, then `(Fintype.card ι + finrank F K - 1) / finrank F K ≤
finrank K (span K (Set.range u))`. -/
theorem div_ceil_card_le_finrank (h : LinearIndependent E (f ∘ u)) :
    (Fintype.card ι + finrank F K - 1) / finrank F K ≤ finrank K (span K (Set.range u)) := by
  have hmul : Fintype.card ι ≤ finrank F K * finrank K (span K (Set.range u)) :=
    h.card_le_finrank_mul
  have hD : 0 < finrank F K := Module.finrank_pos
  have hlt : Fintype.card ι + finrank F K - 1 <
      finrank F K * (finrank K (span K (Set.range u)) + 1) := by
    have : finrank F K * finrank K (span K (Set.range u)) + finrank F K =
        finrank F K * (finrank K (span K (Set.range u)) + 1) := by ring
    omega
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

end LinearIndependent

namespace Fin

/-- Additive counterpart of `Fin.prod_pow_le_prod_of_monotone`: for `b, c : Fin (D * k) → A` in a
preordered additive commutative monoid with `AddLeftMono A`, if `b ≤ c`, `c` is monotone, and
`(s j : ℕ) ≤ D * j` for all `j : Fin k`, then `D • ∑ j, b (s j) ≤ ∑ l, c l`. -/
theorem nsmul_sum_le_sum_of_monotone {A : Type*} [AddCommMonoid A] [Preorder A] [AddLeftMono A]
    {D k : ℕ} {b c : Fin (D * k) → A} (hbc : ∀ l, b l ≤ c l) (hc : Monotone c)
    {s : Fin k → Fin (D * k)} (hs : ∀ j, (s j : ℕ) ≤ D * (j : ℕ)) :
    D • ∑ j : Fin k, b (s j) ≤ ∑ l : Fin (D * k), c l := by
  let e : Fin k × Fin D ≃ Fin (D * k) := finProdFinEquiv.trans (finCongr (Nat.mul_comm k D))
  have he (p : Fin k × Fin D) : (e p : ℕ) = p.2 + D * p.1 := by simp [e]
  rw [Finset.smul_sum, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Fin.sum_const D (b (s j))]
  refine Finset.sum_le_sum fun t _ ↦ (hbc (s j)).trans (hc ?_)
  rw [Fin.le_iff_val_le_val, he]
  exact (hs j).trans (Nat.le_add_left _ _)

end Fin

namespace TauCeti

section StrictMonoExtraction

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Sorting the image of a `K`-linearly independent selection `s₀ : Fin k → Fin n` bounded by a
monotone sequence `m : Fin k → ℕ` yields a strictly monotone selection `s` with the same image
finset, preserving `LinearIndependent K (u ∘ s)` and `(s j : ℕ) ≤ m j`. -/
theorem exists_strictMono_linearIndependent_comp_of_le {n k : ℕ} {u : Fin n → V}
    {m : Fin k → ℕ} (hm : Monotone m) {s₀ : Fin k → Fin n}
    (hs₀ : LinearIndependent K (u ∘ s₀)) (hbound : ∀ j, (s₀ j : ℕ) ≤ m j) :
    ∃ s : Fin k → Fin n,
      StrictMono s ∧ Finset.univ.image s = Finset.univ.image s₀ ∧
        LinearIndependent K (u ∘ s) ∧ ∀ j, (s j : ℕ) ≤ m j := by
  have hs₀_inj : Injective s₀ := hs₀.injective.of_comp
  let S : Finset (Fin n) := Finset.univ.image s₀
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective Finset.univ hs₀_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin k ↪o Fin n := S.orderEmbOfFin hScard
  let e₁ : Fin k ≃ S := (S.orderIsoOfFin hScard).toEquiv
  let e₂ : Fin k ≃ S := Equiv.ofBijective
    (fun j ↦ ⟨s₀ j, Finset.mem_image_of_mem s₀ (Finset.mem_univ j)⟩)
    ⟨fun a b hab ↦ hs₀_inj (congrArg Subtype.val hab), fun ⟨x, hx⟩ ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
  let σ : Fin k ≃ Fin k := e₁.trans e₂.symm
  have hcomp : u ∘ emb = (u ∘ s₀) ∘ σ := by
    ext j
    have hs₀_eq : s₀ (σ j) = emb j := by change (e₂ (σ j) : Fin n) = (e₁ j : Fin n); simp [σ]
    simp [Function.comp_apply, hs₀_eq]
  refine ⟨emb, emb.strictMono, Finset.image_orderEmbOfFin_univ S hScard,
    hcomp ▸ hs₀.comp σ σ.injective, fun j ↦ ?_⟩
  by_contra! hgt
  let A : Finset (Fin n) := (Finset.Iic j).image s₀
  let B : Finset (Fin n) := (Finset.Iio j).image emb
  have hAB : A ⊆ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have hmemRange : s₀ a ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin S hScard, Finset.mem_coe]
      exact Finset.mem_image_of_mem s₀ (Finset.mem_univ a)
    rcases hmemRange with ⟨b, hb⟩
    have hlt_val : (emb b : ℕ) < (emb j : ℕ) :=
      hb ▸ ((hbound a).trans (hm (Finset.mem_Iic.mp ha))).trans_lt hgt
    have hbj : b < j := emb.lt_iff_lt.mp (Fin.lt_def.mpr hlt_val)
    exact Finset.mem_image.mpr ⟨b, Finset.mem_Iio.mpr hbj, hb⟩
  have hcardA : A.card = (j : ℕ) + 1 := by
    rw [Finset.card_image_of_injective _ hs₀_inj, Fin.card_Iic]
  have hcardB : B.card = (j : ℕ) := by
    rw [Finset.card_image_of_injective _ emb.injective, Fin.card_Iio]
  have := Finset.card_le_card hAB
  omega

/-- Strictly monotone strengthening of `TauCeti.exists_linearIndependent_comp_of_lt_finrank_span`
when `m : Fin k → ℕ` is monotone. -/
theorem exists_strictMono_linearIndependent_comp_of_lt_finrank_span {n k : ℕ} {u : Fin n → V}
    {m : Fin k → ℕ} (hm : Monotone m)
    (h : ∀ j : Fin k, (j : ℕ) < finrank K (span K (u '' {i | (i : ℕ) ≤ m j}))) :
    ∃ s : Fin k → Fin n,
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧ ∀ j, (s j : ℕ) ≤ m j := by
  obtain ⟨s₀, hs₀, hbound⟩ := exists_linearIndependent_comp_of_lt_finrank_span h
  obtain ⟨s, hmono, _, hli, hle⟩ := exists_strictMono_linearIndependent_comp_of_le hm hs₀ hbound
  exact ⟨s, hmono, hli, hle⟩

end StrictMonoExtraction

section FieldTowerEstimates

variable {F K E V W : Type*} [Field F] [DivisionRing K] [Semiring E] [Nontrivial E]
  [Algebra F K] [Algebra F E] [Module.Finite F K]
  [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]

/-- Strictly monotone strengthening of `TauCeti.exists_linearIndependent_comp_finrank_mul`. -/
theorem exists_strictMono_linearIndependent_comp_finrank_mul {k : ℕ} {f : V →ₗ[F] W}
    {u : Fin (finrank F K * k) → V} (h : LinearIndependent E (f ∘ u)) :
    ∃ s : Fin k → Fin (finrank F K * k),
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧
        ∀ j, (s j : ℕ) ≤ finrank F K * (j : ℕ) := by
  obtain ⟨s₀, hs₀, hbound⟩ := exists_linearIndependent_comp_finrank_mul (K := K) h
  have hm : Monotone (fun j : Fin k ↦ finrank F K * (j : ℕ)) :=
    fun _ _ hij ↦ Nat.mul_le_mul_left (finrank F K) hij
  obtain ⟨s, hmono, _, hli, hle⟩ := exists_strictMono_linearIndependent_comp_of_le hm hs₀ hbound
  exact ⟨s, hmono, hli, hle⟩

/-- Strictly monotone refinement of
`TauCeti.exists_linearIndependent_comp_finrank_mul_prod_pow_le`. -/
theorem exists_strictMono_linearIndependent_comp_finrank_mul_prod_pow_le {R : Type*}
    [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {k : ℕ} {f : V →ₗ[F] W}
    {u : Fin (finrank F K * k) → V} (h : LinearIndependent E (f ∘ u))
    {b c : Fin (finrank F K * k) → R} (hb0 : ∀ l, 0 ≤ b l) (hbc : ∀ l, b l ≤ c l)
    (hc : Monotone c) :
    ∃ s : Fin k → Fin (finrank F K * k),
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧
        (∀ j, (s j : ℕ) ≤ finrank F K * (j : ℕ)) ∧
        (∏ j, b (s j)) ^ finrank F K ≤ ∏ l, c l := by
  obtain ⟨s, hmono, hs, hsD⟩ := exists_strictMono_linearIndependent_comp_finrank_mul (K := K) h
  have := PosMulMono.toMulPosMono (α := R)
  exact ⟨s, hmono, hs, hsD, (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ hb0 _)
    (Finset.prod_le_prod₀ (fun _ _ ↦ hb0 _) fun _ _ ↦ hbc _) _).trans
    (Fin.prod_pow_le_prod_of_monotone (fun l ↦ (hb0 l).trans (hbc l)) hc hsD)⟩

/-- Strictly monotone refinement of
`TauCeti.exists_linearIndependent_comp_finrank_mul_prod_le_rpow_inv`. -/
theorem exists_strictMono_linearIndependent_comp_finrank_mul_prod_le_rpow_inv {k : ℕ}
    {f : V →ₗ[F] W} {u : Fin (finrank F K * k) → V} (h : LinearIndependent E (f ∘ u))
    {b c : Fin (finrank F K * k) → ℝ} (hb0 : ∀ l, 0 ≤ b l) (hbc : ∀ l, b l ≤ c l)
    (hc : Monotone c) :
    ∃ s : Fin k → Fin (finrank F K * k),
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧
        (∀ j, (s j : ℕ) ≤ finrank F K * (j : ℕ)) ∧
        ∏ j, b (s j) ≤ (∏ l, c l) ^ (finrank F K : ℝ)⁻¹ := by
  obtain ⟨s, hmono, hs, hsD, hprod⟩ :=
    exists_strictMono_linearIndependent_comp_finrank_mul_prod_pow_le h hb0 hbc hc
  have hb : 0 ≤ ∏ j, b (s j) := Finset.prod_nonneg fun _ _ ↦ hb0 _
  refine ⟨s, hmono, hs, hsD, ?_⟩
  calc ∏ j, b (s j)
      = ((∏ j, b (s j)) ^ finrank F K) ^ (finrank F K : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast hb finrank_pos.ne').symm
    _ ≤ (∏ l, c l) ^ (finrank F K : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hb _) hprod (by positivity)

/-- Additive counterpart of
`TauCeti.exists_strictMono_linearIndependent_comp_finrank_mul_prod_pow_le`: select `k`
`K`-linearly independent vectors via a strictly monotone map `s` satisfying
`(s j : ℕ) ≤ finrank F K * j` and `finrank F K • ∑ j, b (s j) ≤ ∑ l, c l` (valid without any
nonnegativity assumption on `b` or `c`). -/
theorem exists_strictMono_linearIndependent_comp_finrank_mul_nsmul_sum_le {A : Type*}
    [AddCommMonoid A] [Preorder A] [AddLeftMono A] {k : ℕ} {f : V →ₗ[F] W}
    {u : Fin (finrank F K * k) → V} (h : LinearIndependent E (f ∘ u))
    {b c : Fin (finrank F K * k) → A} (hbc : ∀ l, b l ≤ c l) (hc : Monotone c) :
    ∃ s : Fin k → Fin (finrank F K * k),
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧
        (∀ j, (s j : ℕ) ≤ finrank F K * (j : ℕ)) ∧
        finrank F K • ∑ j, b (s j) ≤ ∑ l, c l := by
  obtain ⟨s, hmono, hs, hsD⟩ := exists_strictMono_linearIndependent_comp_finrank_mul (K := K) h
  exact ⟨s, hmono, hs, hsD, Fin.nsmul_sum_le_sum_of_monotone hbc hc hsD⟩

/-- Real-division additive counterpart of
`TauCeti.exists_strictMono_linearIndependent_comp_finrank_mul_prod_le_rpow_inv`: select `k`
`K`-linearly independent vectors via a strictly monotone map `s` with
`(s j : ℕ) ≤ finrank F K * j` and `∑ j, b (s j) ≤ (∑ l, c l) / (finrank F K : ℝ)`. -/
theorem exists_strictMono_linearIndependent_comp_finrank_mul_sum_le_div {k : ℕ} {f : V →ₗ[F] W}
    {u : Fin (finrank F K * k) → V} (h : LinearIndependent E (f ∘ u))
    {b c : Fin (finrank F K * k) → ℝ} (hbc : ∀ l, b l ≤ c l) (hc : Monotone c) :
    ∃ s : Fin k → Fin (finrank F K * k),
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧
        (∀ j, (s j : ℕ) ≤ finrank F K * (j : ℕ)) ∧
        ∑ j, b (s j) ≤ (∑ l, c l) / (finrank F K : ℝ) := by
  obtain ⟨s, hmono, hs, hsD, hsum⟩ :=
    exists_strictMono_linearIndependent_comp_finrank_mul_nsmul_sum_le (K := K) h hbc hc
  have hD : (0 : ℝ) < (finrank F K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  exact ⟨s, hmono, hs, hsD, (le_div_iff₀' hD).mpr (by simpa only [nsmul_eq_mul] using hsum)⟩

/-- Simultaneous real product-and-sum field-tower extraction: when `0 ≤ b l ≤ c l` and `c` is
monotone, there exists a single strictly monotone selection `s` such that `u ∘ s` is `K`-linearly
independent, `(s j : ℕ) ≤ finrank F K * j` for every `j`,
`∏ j, b (s j) ≤ (∏ l, c l) ^ (finrank F K : ℝ)⁻¹`, and
`∑ j, b (s j) ≤ (∑ l, c l) / (finrank F K : ℝ)`. -/
theorem exists_strictMono_linearIndependent_comp_finrank_mul_prod_and_sum_le {k : ℕ}
    {f : V →ₗ[F] W} {u : Fin (finrank F K * k) → V} (h : LinearIndependent E (f ∘ u))
    {b c : Fin (finrank F K * k) → ℝ} (hb0 : ∀ l, 0 ≤ b l) (hbc : ∀ l, b l ≤ c l)
    (hc : Monotone c) :
    ∃ s : Fin k → Fin (finrank F K * k),
      StrictMono s ∧ LinearIndependent K (u ∘ s) ∧
        (∀ j, (s j : ℕ) ≤ finrank F K * (j : ℕ)) ∧
        ∏ j, b (s j) ≤ (∏ l, c l) ^ (finrank F K : ℝ)⁻¹ ∧
        ∑ j, b (s j) ≤ (∑ l, c l) / (finrank F K : ℝ) := by
  obtain ⟨s, hmono, hs, hsD⟩ := exists_strictMono_linearIndependent_comp_finrank_mul (K := K) h
  have hb : 0 ≤ ∏ j, b (s j) := Finset.prod_nonneg fun _ _ ↦ hb0 _
  have hpow : (∏ j, b (s j)) ^ finrank F K ≤ ∏ l, c l :=
    (pow_le_pow_left₀ hb (Finset.prod_le_prod₀ (fun _ _ ↦ hb0 _) fun _ _ ↦ hbc _) _).trans
      (Fin.prod_pow_le_prod_of_monotone (fun l ↦ (hb0 l).trans (hbc l)) hc hsD)
  have hprod : ∏ j, b (s j) ≤ (∏ l, c l) ^ (finrank F K : ℝ)⁻¹ :=
    calc ∏ j, b (s j)
        = ((∏ j, b (s j)) ^ finrank F K) ^ (finrank F K : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast hb finrank_pos.ne').symm
      _ ≤ (∏ l, c l) ^ (finrank F K : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hb _) hpow (by positivity)
  have hD : (0 : ℝ) < (finrank F K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ j, b (s j) ≤ (∑ l, c l) / (finrank F K : ℝ) :=
    (le_div_iff₀' hD).mpr
      (by simpa only [nsmul_eq_mul] using Fin.nsmul_sum_le_sum_of_monotone hbc hc hsD)
  exact ⟨s, hmono, hs, hsD, hprod, hsum⟩

end FieldTowerEstimates

end TauCeti

end TowerExtractionAndEstimates

namespace TauCeti

section Witnesses

/-- Positive witness in `Fin 2 → ℚ`: four distinct Vandermonde points `i ↦ (1, i)` in `ℚ²` form an
injective overdetermined family (`¬ LinearIndependent ℚ L`) in general position. -/
theorem exists_inGeneralPosition_fin_two_rat :
    ∃ L : Fin 4 → Fin 2 → ℚ, Injective L ∧ InGeneralPosition L ∧ ¬ LinearIndependent ℚ L := by
  let L : Fin 4 → Fin 2 → ℚ := fun i ↦ vandermondeVec 2 (i : ℚ)
  have ht : Injective (fun i : Fin 4 ↦ (i : ℚ)) := Nat.cast_injective.comp Fin.val_injective
  refine ⟨L, (vandermondeVec_injective (by decide)).comp ht, inGeneralPosition_vandermondeVec ht,
    fun hli ↦ ?_⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- Negative witness in `Fin 2 → ℚ`: `(1, 2), (2, 4), (1, 0)` are injective, nonzero, and span `ℚ²`,
yet fail to be in general position. -/
theorem exists_not_inGeneralPosition_fin_two_rat :
    ∃ L : Fin 3 → Fin 2 → ℚ,
      Injective L ∧ (∀ i, L i ≠ 0) ∧ Submodule.span ℚ (Set.range L) = ⊤ ∧
        ¬ InGeneralPosition L := by
  let L : Fin 3 → Fin 2 → ℚ := fun i ↦ match i with | 0 => ![1, 2] | 1 => ![2, 4] | 2 => ![1, 0]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [L]
  · intro i hi; fin_cases i <;> (have h0 := congrFun hi 0; norm_num [L] at h0)
  · rw [eq_top_iff]
    intro v _
    have hv : v = (v 1 / 2) • L 0 + (v 0 - v 1 / 2) • L 2 := by ext k; fin_cases k <;> simp [L]
    rw [hv]
    exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨2, rfl⟩))
  · rw [inGeneralPosition_two_iff_det_ne_zero]
    intro h
    have h01 := h 0 1 (by decide)
    norm_num [L] at h01

/-- Positive witness in `Fin 3 → ℚ`: five distinct twisted-parabola points `i ↦ (1, i, i²)` in `ℚ³`
form an injective overdetermined family (`¬ LinearIndependent ℚ L`) in general position. -/
theorem exists_inGeneralPosition_fin_three_rat :
    ∃ L : Fin 5 → Fin 3 → ℚ, Injective L ∧ InGeneralPosition L ∧ ¬ LinearIndependent ℚ L := by
  let L : Fin 5 → Fin 3 → ℚ := fun i ↦ vandermondeVec 3 (i : ℚ)
  have ht : Injective (fun i : Fin 5 ↦ (i : ℚ)) := Nat.cast_injective.comp Fin.val_injective
  refine ⟨L, (vandermondeVec_injective (by decide)).comp ht, inGeneralPosition_vandermondeVec ht,
    fun hli ↦ ?_⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- Negative witness in `Fin 3 → ℚ`: `(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)` are injective,
pairwise linearly independent, and span `ℚ³`, yet fail to be in general position. -/
theorem exists_not_inGeneralPosition_fin_three_rat :
    ∃ L : Fin 4 → Fin 3 → ℚ,
      Injective L ∧ (∀ i j, i ≠ j → LinearIndependent ℚ ![L i, L j]) ∧
        Submodule.span ℚ (Set.range L) = ⊤ ∧ ¬ InGeneralPosition L := by
  let L : Fin 4 → Fin 3 → ℚ := fun i ↦
    match i with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![1, 1, 0] | 3 => ![0, 0, 1]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [L]
  · intro i j hij
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun hab 0; have h1 := congrFun hab 1; have h2 := congrFun hab 2
    fin_cases i <;> fin_cases j <;> simp_all [L]
  · rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • L 0 + v 1 • L 1 + v 2 • L 3 := by ext k; fin_cases k <;> simp [L]
    rw [hv]
    exact add_mem
      (add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩)))
      (smul_mem _ _ (subset_span ⟨3, rfl⟩))
  · intro hgp
    have hnot := hgp.not_forall_mem_of_ne_top (W := LinearMap.ker (LinearMap.proj (2 : Fin 3)))
      (by
        rw [Ne, LinearMap.ker_eq_top]
        intro h0
        have := DFunLike.congr_fun h0 ![0, 0, 1]
        norm_num at this)
      (s := ({0, 1, 2} : Finset (Fin 4))) (by decide)
    exact hnot fun i hi ↦ by fin_cases i <;> simp_all [L, LinearMap.mem_ker]

/-- Sharpness witness for `∃ e : Fin n → ι, Injective e` in `inGeneralPosition_vandermondeVec_iff`
at `n = 3`: on `Bool`, `fun _ ↦ (0 : ℚ)` is not injective while `b ↦ vandermondeVec 3 0` is
vacuously in general position in `Fin 3 → ℚ`. -/
theorem exists_inGeneralPosition_vandermondeVec_not_injective_fin_three_rat :
    ∃ t : Bool → ℚ, InGeneralPosition (fun b ↦ vandermondeVec 3 (t b)) ∧ ¬ Injective t :=
  ⟨fun _ ↦ 0, inGeneralPosition_of_card_lt (by decide) _, fun hinj ↦ Bool.false_ne_true (hinj rfl)⟩

end Witnesses

end TauCeti
