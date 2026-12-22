module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.SingletonBound

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Almost MDS and Near-MDS Linear Codes

This module develops the theory of **Almost MDS** (`IsAMDS`) and **Near-MDS** (`IsNMDS`) linear
codes over an arbitrary field `F`, corresponding to Singleton defect `1` on the primal code (De Boer
1996) and simultaneously on the primal and Euclidean dual codes (Dodunekov and Landgev 1995):

1. **Almost MDS codes (`TauCeti.IsAMDS`)**: nonzero linear codes `C ≤ ι → F` attaining
   `Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`, together with boundary
   exclusions (`⊥` and `⊤` are never AMDS), mutual exclusion with `IsMDS`, exact minimum-distance
   identities, and invariance under monomial equivalence and coordinate reindexing.
2. **Generator-column span criterion for minimum distance**: for any full-row-rank generator matrix
   `G` of a nonzero code `C` and any `m ≤ Fintype.card ι`,
   `Fintype.card ι - m + 1 ≤ (C : Set (ι → F)).hammingMinDist` holds if and only if every
   `m`-element subset of columns of `G` spans the message space `κ → F` (equivalently, contains
   `Fintype.card κ` linearly independent columns).
3. **Parity-check and generator characterizations of `IsAMDS`**: column-independence criteria for
   `IsAMDS C` via any parity-check matrix `H`, for `IsAMDS C.euclideanDual` via any full-row-rank
   generator matrix `G` of `C`, and for `IsAMDS C` via column spans of `G`.
4. **Near-MDS codes (`TauCeti.IsNMDS`)**: codes `C` such that both `C` and `C.euclideanDual` are
   `IsAMDS`, Euclidean duality symmetry, self-dual promotion, the Dodunekov–Landgev primal–dual
   distance-sum inequality and characterization
   `(C : Set (ι → F)).hammingMinDist + (C.euclideanDual : Set (ι → F)).hammingMinDist =
   Fintype.card ι`, and full-row-rank generator-matrix column characterizations valid across all
   dimensions `1 ≤ Fintype.card κ < Fintype.card ι` (including `Fintype.card ι = Fintype.card κ + 1`
   and `Fintype.card κ = 1`).
5. **Existence and duality-asymmetry examples**: over every field `F`, explicit `[4, 2, 2]_F`
   codes show that `IsNMDS` is inhabited (and Euclidean self-dual over `ZMod 2`), whereas `IsAMDS`
   is not closed under Euclidean duality (`exists_isAMDS_and_not_isAMDS_euclideanDual`,
   `exists_isAMDS_and_not_isNMDS`).

## Main declarations

* `TauCeti.IsAMDS`, `TauCeti.isAMDS_def`, `TauCeti.isAMDS_iff_of_ne_bot`,
  `TauCeti.isAMDS_iff_hammingMinDist_eq`, `TauCeti.not_isAMDS_bot`, `TauCeti.not_isAMDS_top`,
  `TauCeti.IsAMDS.not_isMDS`, `TauCeti.IsMonomialEquivalent.isAMDS_iff`,
  `TauCeti.isAMDS_reindex_iff`.
* `Matrix.span_col_image_eq_top_iff_exists_linearIndepOn`,
  `TauCeti.LinearCode.le_hammingMinDist_iff_span_col_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.le_hammingMinDist_iff_exists_linearIndepOn_col_of_isGeneratorMatrix`.
* `TauCeti.LinearCode.isAMDS_iff_of_isParityCheckMatrix`,
  `TauCeti.LinearCode.isAMDS_iff_linearIndepOn_col_of_isParityCheckMatrix`,
  `TauCeti.LinearCode.isAMDS_euclideanDual_iff_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.isAMDS_euclideanDual_iff_linearIndepOn_col_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.isAMDS_iff_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.isAMDS_iff_span_col_and_not_linearIndepOn_col_of_isGeneratorMatrix`.
* `TauCeti.IsNMDS`, `TauCeti.isNMDS_def`, `TauCeti.isNMDS_euclideanDual_iff`,
  `TauCeti.IsAMDS.isNMDS_of_isSelfDual`, `TauCeti.IsMonomialEquivalent.isNMDS_iff`,
  `TauCeti.isNMDS_reindex_iff`,
  `TauCeti.hammingMinDist_add_hammingMinDist_euclideanDual_le_card_of_not_isMDS`,
  `TauCeti.isNMDS_iff_hammingMinDist_add_hammingMinDist_euclideanDual_eq_card`,
  `TauCeti.LinearCode.isNMDS_iff_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.isNMDS_iff_span_col_and_linearIndepOn_col_of_isGeneratorMatrix`.
* `TauCeti.exists_isNMDS_fin_four`, `TauCeti.exists_isSelfDual_and_isNMDS_fin_four`,
  `TauCeti.exists_isAMDS_and_not_isAMDS_euclideanDual`, `TauCeti.exists_isAMDS_and_not_isNMDS`.

## References

* Zhonghao Liang, Yongkang Wan, Qunying Liao, *On a class of generalized Roth-Lempel codes*,
  arXiv:2506.03874 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### Column-span rank helper on matrices -/

namespace Matrix

section ColumnSpan

variable {F ι κ : Type*} [Field F] [Finite ι] [Fintype κ]

/-- A subset `s` of columns of `G : Matrix κ ι F` spans the full column space `κ → F` if and only
if `s` contains a `Fintype.card κ`-element subset `t ⊆ s` indexing linearly independent columns of
`G`. -/
theorem span_col_image_eq_top_iff_exists_linearIndepOn (G : Matrix κ ι F) (s : Set ι) :
    Submodule.span F (G.col '' s) = ⊤ ↔
      ∃ t ⊆ s, t.ncard = Fintype.card κ ∧ LinearIndepOn F G.col t := by
  constructor
  · intro hspan
    obtain ⟨t, hts, -, hsub, hli⟩ :=
      exists_linearIndepOn_extension (linearIndepOn_empty F G.col) (Set.empty_subset s)
    have htop : Submodule.span F (G.col '' t) = ⊤ :=
      top_unique (hspan ▸ Submodule.span_le.mpr hsub)
    classical
    let _ := Fintype.ofFinite t
    have hli' : LinearIndependent F (fun i : t ↦ G.col i) := hli
    have hcard : t.ncard = Fintype.card κ := by
      have hdim := finrank_span_eq_card hli'
      rw [← Set.image_eq_range, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
        Set.fintypeCard_eq_ncard] at hdim
      exact hdim.symm
    exact ⟨t, hts, hcard, hli⟩
  · rintro ⟨t, hts, htcard, hli⟩
    classical
    let _ := Fintype.ofFinite t
    have hli' : LinearIndependent F (fun i : t ↦ G.col i) := hli
    have hdim : Module.finrank F (Submodule.span F (G.col '' t)) = Module.finrank F (κ → F) := by
      rw [Set.image_eq_range, finrank_span_eq_card hli', Set.fintypeCard_eq_ncard, htcard,
        Module.finrank_fintype_fun_eq_card]
    have htop : Submodule.span F (G.col '' t) = ⊤ := Submodule.eq_top_of_finrank_eq hdim
    exact top_unique (htop ▸ Submodule.span_mono (Set.image_mono hts))

end ColumnSpan

end Matrix

namespace TauCeti

/-! ### Internal dimension and minimum-distance helpers -/

section Helpers

private lemma finrank_lt_card_of_ne_top {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} (htop : C ≠ ⊤) :
    Module.finrank F C < Fintype.card ι := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  refine lt_of_le_of_ne hle fun heq ↦ htop ?_
  apply Submodule.eq_top_of_finrank_eq
  rw [heq, Module.finrank_fintype_fun_eq_card]

private lemma euclideanDual_ne_bot_of_ne_top {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} (htop : C ≠ ⊤) :
    C.euclideanDual ≠ ⊥ := by
  intro h
  apply htop
  simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
    congrArg Submodule.euclideanDual h

private lemma euclideanDual_ne_top_of_ne_bot {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    C.euclideanDual ≠ ⊤ := by
  intro h
  apply hC
  simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_top_eq_bot] using
    congrArg Submodule.euclideanDual h

private lemma hammingMinDist_pos_of_ne_bot {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    0 < (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact Set.hammingMinDist_pos_iff.mpr ⟨0, C.zero_mem, x, hxC, hx0.symm⟩

private lemma le_hammingMinDist_iff_hammingNorm_of_ne_bot
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hC' (d := d)

private lemma span_col_image_eq_top_iff_forall_eq_zero
    {F ι κ : Type*} [Field F] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (s : Set ι) :
    Submodule.span F (G.col '' s) = ⊤ ↔ ∀ x ∈ C, (∀ i ∈ s, x i = 0) → x = 0 := by
  have hdual :
      Submodule.span F (G.col '' s) = ⊤ ↔
        Submodule.euclideanDual (Submodule.span F (G.col '' s)) = ⊥ := by
    rw [← (Submodule.euclideanDual_injective (K := F) (ι := κ)).eq_iff,
      Submodule.euclideanDual_top_eq_bot]
  rw [hdual, Submodule.eq_bot_iff]
  let enc : (κ → F) ≃ₗ[F] C := hG.encodingEquiv hli
  constructor
  · intro h x hxC hxs
    let a : κ → F := enc.symm ⟨x, hxC⟩
    have haG : a ᵥ* G = x := hG.vecMul_encodingEquiv_symm_apply hli ⟨x, hxC⟩
    have ha_mem : a ∈ Submodule.euclideanDual (Submodule.span F (G.col '' s)) := by
      rw [Submodule.mem_euclideanDual_span]
      rintro _ ⟨i, his, rfl⟩
      have hdot : G.col i ⬝ᵥ a = (a ᵥ* G) i := by
        rw [dotProduct_comm, Matrix.vecMul_apply]
      rw [hdot, haG]
      exact hxs i his
    have ha0 : a = 0 := h a ha_mem
    rw [← haG, ha0, Matrix.zero_vecMul]
  · intro h a ha_mem
    rw [Submodule.mem_euclideanDual_span] at ha_mem
    have hx0 : (enc a : ι → F) = 0 := by
      refine h (enc a) (enc a).property fun i his ↦ ?_
      rw [hG.coe_encodingEquiv_apply hli, Matrix.vecMul_apply, dotProduct_comm]
      exact ha_mem ⟨i, his, rfl⟩
    exact enc.injective (Subtype.ext (by simpa using hx0))

end Helpers

/-! ### Almost MDS (`IsAMDS`) linear codes -/

section IsAMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A linear code `C ≤ ι → F` is **Almost MDS** (`IsAMDS`) if it is nonzero (`C ≠ ⊥`) and has
Singleton defect `1`:
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`. -/
def IsAMDS (C : LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι

/-- Defining conjunction for `IsAMDS`. -/
theorem isAMDS_def (C : LinearCode F ι) :
    IsAMDS C ↔
      C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  Iff.rfl

/-- For a nonzero linear code `C`, `IsAMDS C` holds if and only if
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`. -/
theorem isAMDS_iff_of_ne_bot {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsAMDS C ↔ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  and_iff_right hC

/-- The zero code is never Almost MDS. -/
@[simp]
theorem not_isAMDS_bot : ¬ IsAMDS (⊥ : LinearCode F ι) :=
  fun h ↦ h.1 rfl

/-- Every Almost MDS code is nonzero. -/
theorem IsAMDS.ne_bot {C : LinearCode F ι} (h : IsAMDS C) : C ≠ ⊥ := h.1

/-- Every Almost MDS code satisfies `finrank + hammingMinDist = card ι`. -/
theorem IsAMDS.finrank_add_hammingMinDist {C : LinearCode F ι} (h : IsAMDS C) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι := h.2

/-- An Almost MDS code is never Maximum Distance Separable. -/
theorem IsAMDS.not_isMDS {C : LinearCode F ι} (h : IsAMDS C) : ¬ IsMDS C := by
  intro hmds
  have h1 := h.finrank_add_hammingMinDist
  have h2 := hmds.finrank_add_hammingMinDist
  omega

/-- The full word space `⊤` is never Almost MDS (for empty `ι` it coincides with `⊥`; for nonempty
`ι` it is MDS). -/
@[simp]
theorem not_isAMDS_top : ¬ IsAMDS (⊤ : LinearCode F ι) := by
  by_cases hne : Nonempty ι
  · exact fun h ↦ h.not_isMDS isMDS_top
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have htop_eq_bot : (⊤ : LinearCode F ι) = ⊥ := Subsingleton.elim _ _
    rw [htop_eq_bot]
    exact not_isAMDS_bot

/-- Every Almost MDS code is a proper subcode of the ambient word space (`C ≠ ⊤`). -/
theorem IsAMDS.ne_top {C : LinearCode F ι} (h : IsAMDS C) : C ≠ ⊤ :=
  fun htop ↦ not_isAMDS_top (htop ▸ h)

/-- Every Almost MDS code has positive dimension. -/
theorem IsAMDS.finrank_pos {C : LinearCode F ι} (h : IsAMDS C) : 0 < Module.finrank F C := by
  have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr h.ne_bot
  exact Module.finrank_pos

/-- Every Almost MDS code has dimension strictly smaller than its block length. -/
theorem IsAMDS.finrank_lt_card {C : LinearCode F ι} (h : IsAMDS C) :
    Module.finrank F C < Fintype.card ι :=
  finrank_lt_card_of_ne_top h.ne_top

/-- Exact minimum distance formula `n - k` for an Almost MDS code. -/
theorem IsAMDS.hammingMinDist_eq {C : LinearCode F ι} (h : IsAMDS C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C := by
  have hsum := h.finrank_add_hammingMinDist
  omega

/-- A linear code `C` is Almost MDS if and only if `C ≠ ⊥` and its minimum Hamming distance equals
`Fintype.card ι - Module.finrank F C`. -/
theorem isAMDS_iff_hammingMinDist_eq {C : LinearCode F ι} :
    IsAMDS C ↔ C ≠ ⊥ ∧ (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C := by
  constructor
  · exact fun h ↦ ⟨h.ne_bot, h.hammingMinDist_eq⟩
  · rintro ⟨hC, hd⟩
    have hpos : 0 < (C : Set (ι → F)).hammingMinDist := hammingMinDist_pos_of_ne_bot hC
    refine ⟨hC, ?_⟩
    omega

/-- Sharpened linear Singleton bound for non-MDS codes: every nonzero linear code `C` that is not
MDS satisfies `Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι`. -/
theorem finrank_add_hammingMinDist_le_card_of_not_isMDS
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hmds : ¬ IsMDS C) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι := by
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  rw [isMDS_iff_of_ne_bot hC] at hmds
  omega

/-- Monomial equivalence preserves the `IsAMDS` property. -/
theorem IsMonomialEquivalent.isAMDS_iff {κ : Type*} [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    IsAMDS C ↔ IsAMDS D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  have hbot : C ≠ ⊥ ↔ D ≠ ⊥ := by
    obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
    simp [Submodule.map_eq_bot_iff]
  rw [isAMDS_def, isAMDS_def, hbot, h.finrank_eq, h.hammingMinDist_eq, hcard]

/-- Reindexing coordinates preserves `IsAMDS`. -/
@[simp]
theorem isAMDS_reindex_iff {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    IsAMDS (reindex C e) ↔ IsAMDS C :=
  (isPermutationEquivalent_reindex C e).isMonomialEquivalent.isAMDS_iff

end IsAMDS

/-! ### Generator-column criterion for primal minimum distance and `IsAMDS` characterizations -/

section MatrixCharacterizations

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- **Generator-column span criterion for primal minimum distance**: for a nonzero linear code `C`
with full-row-rank generator matrix `G : Matrix κ ι F` and any `m ≤ Fintype.card ι`, the minimum
distance of `C` is at least `Fintype.card ι - m + 1` if and only if every `m`-element subset of
columns of `G` spans `κ → F`. -/
theorem LinearCode.le_hammingMinDist_iff_span_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {m : ℕ} (hm : m ≤ Fintype.card ι) :
    Fintype.card ι - m + 1 ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ s : Set ι, s.ncard = m → Submodule.span F (G.col '' s) = ⊤ := by
  rw [le_hammingMinDist_iff_hammingNorm_of_ne_bot hC]
  have hspan_eq :
      (∀ s : Set ι, s.ncard = m → Submodule.span F (G.col '' s) = ⊤) ↔
        ∀ s : Set ι, s.ncard = m → ∀ x ∈ C, (∀ i ∈ s, x i = 0) → x = 0 :=
    forall₂_congr fun s _ ↦ span_col_image_eq_top_iff_forall_eq_zero hG hli s
  rw [hspan_eq]
  constructor
  · intro h s hs x hxC hxs
    by_contra hx0
    have hsub : s ⊆ (Function.support x)ᶜ := fun i his ↦ Function.notMem_support.mpr (hxs i his)
    have hle : m ≤ (Function.support x)ᶜ.ncard := hs ▸ Set.ncard_le_ncard hsub
    have hsum := Set.ncard_add_ncard_compl (Function.support x)
    rw [Nat.card_eq_fintype_card] at hsum
    have hwt := h x hxC hx0
    rw [hammingNorm_eq_ncard_support] at hwt
    omega
  · intro h x hxC hx0
    by_contra hlt
    rw [hammingNorm_eq_ncard_support] at hlt
    have hsum := Set.ncard_add_ncard_compl (Function.support x)
    rw [Nat.card_eq_fintype_card] at hsum
    have hm_le : m ≤ (Function.support x)ᶜ.ncard := by omega
    obtain ⟨s, hsub, hscard⟩ := Set.exists_subset_card_eq hm_le
    exact hx0 (h s hscard x hxC fun i his ↦ Function.notMem_support.mp (hsub his))

/-- Column-rank variant of `LinearCode.le_hammingMinDist_iff_span_col_of_isGeneratorMatrix`:
`Fintype.card ι - m + 1 ≤ (C : Set (ι → F)).hammingMinDist` holds if and only if every `m`-element
coordinate subset `s` contains `Fintype.card κ` linearly independent columns of `G`. -/
theorem LinearCode.le_hammingMinDist_iff_exists_linearIndepOn_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {m : ℕ} (hm : m ≤ Fintype.card ι) :
    Fintype.card ι - m + 1 ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ s : Set ι, s.ncard = m →
        ∃ t ⊆ s, t.ncard = Fintype.card κ ∧ LinearIndepOn F G.col t := by
  rw [LinearCode.le_hammingMinDist_iff_span_col_of_isGeneratorMatrix hC hG hli hm]
  exact forall₂_congr fun s _ ↦ G.span_col_image_eq_top_iff_exists_linearIndepOn s

/-- **Parity-check matrix characterization of Almost MDS codes**: for a proper nonzero linear code
`C` (`C ≠ ⊥`, `C ≠ ⊤`) with parity-check matrix `H`, `C` is Almost MDS if and only if every
`(Fintype.card ι - Module.finrank F C - 1)`-element subset of columns of `H` is linearly independent
and `C` is not MDS. -/
theorem LinearCode.isAMDS_iff_of_isParityCheckMatrix
    {ρ : Type*} {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hH : C.IsParityCheckMatrix H) :
    IsAMDS C ↔
      (∀ s : Set ι,
          s.ncard = Fintype.card ι - Module.finrank F C - 1 → LinearIndepOn F H.col s) ∧
        ¬ IsMDS C := by
  have hklt : Module.finrank F C < Fintype.card ι := finrank_lt_card_of_ne_top htop
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  have heq :
      IsAMDS C ↔
        Fintype.card ι - Module.finrank F C ≤ (C : Set (ι → F)).hammingMinDist ∧ ¬ IsMDS C := by
    rw [isAMDS_iff_of_ne_bot hC, isMDS_iff_of_ne_bot hC]
    omega
  rw [heq, LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC hH (by omega)]
  refine and_congr_left' ?_
  constructor
  · intro h s hs
    exact h s (by omega)
  · intro h u hu
    classical
    have hu_le : u.toFinset.card ≤ Fintype.card ι - Module.finrank F C - 1 := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨s, hsu, hscard⟩ := Finset.exists_superset_card_eq hu_le (by omega)
    have hli : LinearIndepOn F H.col (s : Set ι) := h (s : Set ι) (by rwa [Set.ncard_coe_finset])
    exact hli.mono fun x hx ↦ Finset.mem_coe.mpr (hsu (Set.mem_toFinset.mpr hx))

/-- Purely column-theoretic parity-check matrix characterization of Almost MDS codes: for `C ≠ ⊥`
and `C ≠ ⊤` with parity-check matrix `H`, `C` is Almost MDS if and only if every
`(n - k - 1)`-element subset of columns of `H` is linearly independent while some `(n - k)`-element
subset of columns of `H` is linearly dependent. -/
theorem LinearCode.isAMDS_iff_linearIndepOn_col_of_isParityCheckMatrix
    {ρ : Type*} {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hH : C.IsParityCheckMatrix H) :
    IsAMDS C ↔
      (∀ s : Set ι,
          s.ncard = Fintype.card ι - Module.finrank F C - 1 → LinearIndepOn F H.col s) ∧
        (∃ t : Set ι,
          t.ncard = Fintype.card ι - Module.finrank F C ∧ ¬ LinearIndepOn F H.col t) := by
  rw [LinearCode.isAMDS_iff_of_isParityCheckMatrix hC htop hH,
    LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC hH]
  push Not
  rfl

/-- **Dual Almost MDS characterization via a primal generator matrix**: for a proper nonzero linear
code `C` (`C ≠ ⊥`, `C ≠ ⊤`) with full-row-rank generator matrix `G : Matrix κ ι F`, its Euclidean
dual `C.euclideanDual` is Almost MDS if and only if every `(Fintype.card κ - 1)`-element subset of
columns of `G` is linearly independent and `C` is not MDS. -/
theorem LinearCode.isAMDS_euclideanDual_iff_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsAMDS C.euclideanDual ↔
      (∀ s : Set ι, s.ncard = Fintype.card κ - 1 → LinearIndepOn F G.col s) ∧ ¬ IsMDS C := by
  have hdual_bot : C.euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top htop
  have hdual_top : C.euclideanDual ≠ ⊤ := euclideanDual_ne_top_of_ne_bot hC
  have hHG : LinearCode.IsParityCheckMatrix C.euclideanDual G :=
    LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hcodim : Fintype.card ι - Module.finrank F C.euclideanDual = Fintype.card κ := by omega
  rw [LinearCode.isAMDS_iff_of_isParityCheckMatrix hdual_bot hdual_top hHG, hcodim,
    ← isMDS_iff_isMDS_euclideanDual hC htop]

/-- Purely column-theoretic dual Almost MDS characterization via a primal generator matrix `G`: for
`C ≠ ⊥` and `C ≠ ⊤` with full-row-rank generator matrix `G : Matrix κ ι F`, `C.euclideanDual` is
Almost MDS if and only if every `(Fintype.card κ - 1)`-element subset of columns of `G` is linearly
independent while some `Fintype.card κ`-element subset of columns of `G` is linearly dependent. -/
theorem LinearCode.isAMDS_euclideanDual_iff_linearIndepOn_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsAMDS C.euclideanDual ↔
      (∀ s : Set ι, s.ncard = Fintype.card κ - 1 → LinearIndepOn F G.col s) ∧
        (∃ t : Set ι, t.ncard = Fintype.card κ ∧ ¬ LinearIndepOn F G.col t) := by
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  rw [LinearCode.isAMDS_euclideanDual_iff_of_isGeneratorMatrix hC htop hG hli,
    LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC hG hli, ← hκ]
  push Not
  rfl

/-- **Primal Almost MDS characterization via a full-row-rank generator matrix**: for `C ≠ ⊥` and
`C ≠ ⊤` with full-row-rank generator matrix `G : Matrix κ ι F`, `C` is Almost MDS if and only if
every `(Fintype.card κ + 1)`-element subset of columns of `G` spans `κ → F` and `C` is not MDS. -/
theorem LinearCode.isAMDS_iff_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsAMDS C ↔
      (∀ s : Set ι, s.ncard = Fintype.card κ + 1 → Submodule.span F (G.col '' s) = ⊤) ∧
        ¬ IsMDS C := by
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hklt : Fintype.card κ < Fintype.card ι := hκ ▸ finrank_lt_card_of_ne_top htop
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  have heq :
      IsAMDS C ↔
        Fintype.card ι - (Fintype.card κ + 1) + 1 ≤ (C : Set (ι → F)).hammingMinDist ∧
          ¬ IsMDS C := by
    rw [isAMDS_iff_of_ne_bot hC, isMDS_iff_of_ne_bot hC, ← hκ]
    omega
  rw [heq, LinearCode.le_hammingMinDist_iff_span_col_of_isGeneratorMatrix hC hG hli (by omega)]

/-- Purely column-theoretic primal Almost MDS characterization via a full-row-rank generator matrix
`G`: `C` is Almost MDS if and only if every `(Fintype.card κ + 1)`-element subset of columns of `G`
spans `κ → F` while some `Fintype.card κ`-element subset of columns of `G` is linearly dependent. -/
theorem LinearCode.isAMDS_iff_span_col_and_not_linearIndepOn_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsAMDS C ↔
      (∀ s : Set ι, s.ncard = Fintype.card κ + 1 → Submodule.span F (G.col '' s) = ⊤) ∧
        (∃ t : Set ι, t.ncard = Fintype.card κ ∧ ¬ LinearIndepOn F G.col t) := by
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  rw [LinearCode.isAMDS_iff_of_isGeneratorMatrix hC htop hG hli,
    LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC hG hli, ← hκ]
  push Not
  rfl

end MatrixCharacterizations

/-! ### Near-MDS (`IsNMDS`) linear codes -/

section IsNMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A linear code `C ≤ ι → F` is **Near-MDS** (`IsNMDS`) if both `C` and its Euclidean dual
`C.euclideanDual` are Almost MDS (`IsAMDS`). -/
def IsNMDS (C : LinearCode F ι) : Prop :=
  IsAMDS C ∧ IsAMDS C.euclideanDual

/-- Defining conjunction for `IsNMDS`. -/
theorem isNMDS_def (C : LinearCode F ι) :
    IsNMDS C ↔ IsAMDS C ∧ IsAMDS C.euclideanDual :=
  Iff.rfl

/-- Every Near-MDS code is Almost MDS. -/
theorem IsNMDS.isAMDS {C : LinearCode F ι} (h : IsNMDS C) : IsAMDS C := h.1

/-- The Euclidean dual of a Near-MDS code is Almost MDS. -/
theorem IsNMDS.isAMDS_euclideanDual {C : LinearCode F ι} (h : IsNMDS C) :
    IsAMDS C.euclideanDual := h.2

/-- Every Near-MDS code is nonzero. -/
theorem IsNMDS.ne_bot {C : LinearCode F ι} (h : IsNMDS C) : C ≠ ⊥ := h.isAMDS.ne_bot

/-- Every Near-MDS code is a proper subcode of the ambient word space (`C ≠ ⊤`). -/
theorem IsNMDS.ne_top {C : LinearCode F ι} (h : IsNMDS C) : C ≠ ⊤ := h.isAMDS.ne_top

/-- A Near-MDS code is never Maximum Distance Separable. -/
theorem IsNMDS.not_isMDS {C : LinearCode F ι} (h : IsNMDS C) : ¬ IsMDS C := h.isAMDS.not_isMDS

/-- The zero code is never Near-MDS. -/
@[simp]
theorem not_isNMDS_bot : ¬ IsNMDS (⊥ : LinearCode F ι) :=
  fun h ↦ h.ne_bot rfl

/-- The full word space `⊤` is never Near-MDS. -/
@[simp]
theorem not_isNMDS_top : ¬ IsNMDS (⊤ : LinearCode F ι) :=
  fun h ↦ h.ne_top rfl

/-- Euclidean duality preserves `IsNMDS`. -/
@[simp]
theorem isNMDS_euclideanDual_iff (C : LinearCode F ι) :
    IsNMDS C.euclideanDual ↔ IsNMDS C := by
  rw [isNMDS_def, isNMDS_def, Submodule.euclideanDual_euclideanDual, and_comm]

/-- Forward implication of `isNMDS_euclideanDual_iff`: the Euclidean dual of a Near-MDS code is
Near-MDS. -/
theorem IsNMDS.euclideanDual {C : LinearCode F ι} (h : IsNMDS C) : IsNMDS C.euclideanDual :=
  (isNMDS_euclideanDual_iff C).mpr h

/-- Every Euclidean self-dual Almost MDS code is Near-MDS. -/
theorem IsAMDS.isNMDS_of_isSelfDual {C : LinearCode F ι} (h : IsAMDS C) (hsd : C.IsSelfDual) :
    IsNMDS C :=
  ⟨h, hsd.euclideanDual_eq.symm ▸ h⟩

/-- Exact primal minimum distance `n - k` of a Near-MDS code. -/
theorem IsNMDS.hammingMinDist_eq {C : LinearCode F ι} (h : IsNMDS C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C :=
  h.isAMDS.hammingMinDist_eq

/-- Exact dual minimum distance `k` of a Near-MDS code. -/
theorem IsNMDS.hammingMinDist_euclideanDual_eq {C : LinearCode F ι} (h : IsNMDS C) :
    (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C := by
  have hd := h.isAMDS_euclideanDual.hammingMinDist_eq
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  omega

/-- For every Near-MDS code `C`, the primal and Euclidean dual minimum distances sum to the block
length `Fintype.card ι`. -/
theorem IsNMDS.hammingMinDist_add_hammingMinDist_euclideanDual
    {C : LinearCode F ι} (h : IsNMDS C) :
    (C : Set (ι → F)).hammingMinDist + (C.euclideanDual : Set (ι → F)).hammingMinDist =
      Fintype.card ι := by
  have hlt := h.isAMDS.finrank_lt_card
  rw [h.hammingMinDist_eq, h.hammingMinDist_euclideanDual_eq]
  omega

/-- **Dodunekov–Landgev primal–dual distance-sum bound**: every proper nonzero linear code
(`C ≠ ⊥`, `C ≠ ⊤`) that is not MDS satisfies
`(C : Set (ι → F)).hammingMinDist + (C.euclideanDual : Set (ι → F)).hammingMinDist ≤
Fintype.card ι`. -/
theorem hammingMinDist_add_hammingMinDist_euclideanDual_le_card_of_not_isMDS
    {C : LinearCode F ι} (hC : C ≠ ⊥) (htop : C ≠ ⊤) (hmds : ¬ IsMDS C) :
    (C : Set (ι → F)).hammingMinDist + (C.euclideanDual : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι := by
  have hdual_bot : C.euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top htop
  have hdual_mds : ¬ IsMDS C.euclideanDual :=
    fun hd ↦ hmds ((isMDS_iff_isMDS_euclideanDual hC htop).mpr hd)
  have h1 := finrank_add_hammingMinDist_le_card_of_not_isMDS hC hmds
  have h2 := finrank_add_hammingMinDist_le_card_of_not_isMDS hdual_bot hdual_mds
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  omega

/-- **Dodunekov–Landgev distance-sum characterization of Near-MDS codes**: a proper nonzero linear
code (`C ≠ ⊥`, `C ≠ ⊤`) is Near-MDS if and only if its primal and Euclidean dual minimum distances
sum to the block length `Fintype.card ι`. -/
theorem isNMDS_iff_hammingMinDist_add_hammingMinDist_euclideanDual_eq_card
    {C : LinearCode F ι} (hC : C ≠ ⊥) (htop : C ≠ ⊤) :
    IsNMDS C ↔
      (C : Set (ι → F)).hammingMinDist + (C.euclideanDual : Set (ι → F)).hammingMinDist =
        Fintype.card ι := by
  constructor
  · exact IsNMDS.hammingMinDist_add_hammingMinDist_euclideanDual
  · intro hsum
    have hdual_bot : C.euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top htop
    have hdim := Submodule.finrank_add_finrank_euclideanDual C
    have hnot_mds : ¬ IsMDS C := by
      intro hmds
      have hdual_mds : IsMDS C.euclideanDual := hmds.euclideanDual htop
      have h1 := hmds.finrank_add_hammingMinDist
      have h2 := hdual_mds.finrank_add_hammingMinDist
      omega
    have hdual_not_mds : ¬ IsMDS C.euclideanDual :=
      fun hd ↦ hnot_mds ((isMDS_iff_isMDS_euclideanDual hC htop).mpr hd)
    have h1 := finrank_add_hammingMinDist_le_card_of_not_isMDS hC hnot_mds
    have h2 := finrank_add_hammingMinDist_le_card_of_not_isMDS hdual_bot hdual_not_mds
    exact ⟨⟨hC, by omega⟩, ⟨hdual_bot, by omega⟩⟩

/-- Monomial equivalence preserves the `IsNMDS` property. -/
theorem IsMonomialEquivalent.isNMDS_iff {κ : Type*} [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    IsNMDS C ↔ IsNMDS D := by
  rw [isNMDS_def, isNMDS_def, h.isAMDS_iff, h.euclideanDual.isAMDS_iff]

/-- Reindexing coordinates preserves `IsNMDS`. -/
@[simp]
theorem isNMDS_reindex_iff {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    IsNMDS (reindex C e) ↔ IsNMDS C :=
  (isPermutationEquivalent_reindex C e).isMonomialEquivalent.isNMDS_iff

/-- **Generator-matrix column characterization of Near-MDS codes**: for a full-row-rank generator
matrix `G : Matrix κ ι F` of `C` with `1 ≤ Fintype.card κ` and `Fintype.card κ < Fintype.card ι`,
`C` is Near-MDS if and only if every `(Fintype.card κ + 1)`-element subset of columns of `G` spans
`κ → F`, every `(Fintype.card κ - 1)`-element subset of columns of `G` is linearly independent, and
`C` is not MDS. -/
theorem LinearCode.isNMDS_iff_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hk1 : 1 ≤ Fintype.card κ) (hkn : Fintype.card κ < Fintype.card ι) :
    IsNMDS C ↔
      (∀ s : Set ι, s.ncard = Fintype.card κ + 1 → Submodule.span F (G.col '' s) = ⊤) ∧
        (∀ s : Set ι, s.ncard = Fintype.card κ - 1 → LinearIndepOn F G.col s) ∧
        ¬ IsMDS C := by
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hκ
    omega
  have htop : C ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at hκ
    omega
  rw [isNMDS_def, LinearCode.isAMDS_iff_of_isGeneratorMatrix hC htop hG hli,
    LinearCode.isAMDS_euclideanDual_iff_of_isGeneratorMatrix hC htop hG hli]
  tauto

/-- Purely column-theoretic generator-matrix characterization of Near-MDS codes (Dodunekov–Landgev
1995): under `1 ≤ Fintype.card κ < Fintype.card ι`, `C` is Near-MDS if and only if every
`(Fintype.card κ + 1)`-element subset of columns of `G` spans `κ → F`, every
`(Fintype.card κ - 1)`-element subset of columns is linearly independent, and some
`Fintype.card κ`-element subset of columns is linearly dependent. -/
theorem LinearCode.isNMDS_iff_span_col_and_linearIndepOn_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hk1 : 1 ≤ Fintype.card κ) (hkn : Fintype.card κ < Fintype.card ι) :
    IsNMDS C ↔
      (∀ s : Set ι, s.ncard = Fintype.card κ + 1 → Submodule.span F (G.col '' s) = ⊤) ∧
        (∀ s : Set ι, s.ncard = Fintype.card κ - 1 → LinearIndepOn F G.col s) ∧
        (∃ t : Set ι, t.ncard = Fintype.card κ ∧ ¬ LinearIndepOn F G.col t) := by
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hκ
    omega
  rw [LinearCode.isNMDS_iff_of_isGeneratorMatrix hG hli hk1 hkn,
    LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC hG hli, ← hκ]
  push Not
  rfl

end IsNMDS

/-! ### Concrete existence and duality-asymmetry examples -/

section Witnesses

private def nmdsWitnessMatrix (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 4) F :=
  Matrix.of fun (r : Fin 2) (j : Fin 4) ↦
    if (r = 0 ∧ j.val < 2) ∨ (r = 1 ∧ 2 ≤ j.val) then 1 else 0

private lemma linearIndependent_row_nmdsWitnessMatrix {F : Type*} [Field F] :
    LinearIndependent F (nmdsWitnessMatrix F).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have h0 := congrFun hc 0
  have h2 := congrFun hc 2
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.sum_univ_two,
    Matrix.row_apply, nmdsWitnessMatrix, Matrix.of_apply, smul_eq_mul] at h0 h2
  fin_cases r
  · simpa using h0
  · simpa using h2

private lemma exists_forall_ne_mem_of_ncard_eq_three {s : Set (Fin 4)} (hs : s.ncard = 3) :
    ∃ m : Fin 4, ∀ j : Fin 4, j ≠ m → j ∈ s := by
  have hs_compl : sᶜ.ncard = 1 := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hs] at hsum
    omega
  obtain ⟨m, hm⟩ := Set.ncard_eq_one.mp hs_compl
  refine ⟨m, fun j hjm ↦ ?_⟩
  by_contra hjs
  have hjc : j ∈ sᶜ := hjs
  rw [hm, Set.mem_singleton_iff] at hjc
  exact hjm hjc

private lemma isNMDS_generatedBy_nmdsWitnessMatrix {F : Type*} [Field F] [DecidableEq F] :
    IsNMDS (nmdsWitnessMatrix F).generatedBy := by
  let G := nmdsWitnessMatrix F
  rw [LinearCode.isNMDS_iff_span_col_and_linearIndepOn_col_of_isGeneratorMatrix
    G.isGeneratorMatrix_generatedBy linearIndependent_row_nmdsWitnessMatrix (by simp) (by simp)]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨m, hmem_of_ne⟩ := exists_forall_ne_mem_of_ncard_eq_three hs
    have hex0 : ∃ j₀ ∈ s, G.col j₀ = Pi.single 0 1 := by
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨1, hmem_of_ne 1 (by decide), ?_⟩
        ext r; fin_cases r <;> simp [G, nmdsWitnessMatrix]
      · refine ⟨0, hmem_of_ne 0 (Ne.symm hm0), ?_⟩
        ext r; fin_cases r <;> simp [G, nmdsWitnessMatrix]
    have hex1 : ∃ j₁ ∈ s, G.col j₁ = Pi.single 1 1 := by
      by_cases hm2 : m = 2
      · subst hm2
        refine ⟨3, hmem_of_ne 3 (by decide), ?_⟩
        ext r; fin_cases r <;> simp [G, nmdsWitnessMatrix]
      · refine ⟨2, hmem_of_ne 2 (Ne.symm hm2), ?_⟩
        ext r; fin_cases r <;> simp [G, nmdsWitnessMatrix]
    obtain ⟨j₀, hj₀s, hj₀⟩ := hex0
    obtain ⟨j₁, hj₁s, hj₁⟩ := hex1
    refine top_unique fun v _ ↦ ?_
    have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : F) + v 1 • Pi.single (1 : Fin 2) (1 : F) := by
      ext r; fin_cases r <;> simp
    rw [hv, ← hj₀, ← hj₁]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₀, hj₀s, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₁, hj₁s, rfl⟩))
  · intro s hs
    obtain ⟨j, rfl⟩ := Set.ncard_eq_one.mp hs
    rw [linearIndepOn_singleton_iff]
    intro h0
    fin_cases j
    · have := congrFun h0 0; simp [G, nmdsWitnessMatrix] at this
    · have := congrFun h0 0; simp [G, nmdsWitnessMatrix] at this
    · have := congrFun h0 1; simp [G, nmdsWitnessMatrix] at this
    · have := congrFun h0 1; simp [G, nmdsWitnessMatrix] at this
  · refine ⟨{0, 1}, by simp, fun hli ↦ ?_⟩
    have hli' : LinearIndependent F (fun j : ({0, 1} : Set (Fin 4)) ↦ G.col j) := hli
    have heq : G.col 0 = G.col 1 := by
      ext r; fin_cases r <;> simp [G, nmdsWitnessMatrix]
    have hinj := hli'.injective (a₁ := ⟨0, by simp⟩) (a₂ := ⟨1, by simp⟩) heq
    simp at hinj

/-- Over every field `F`, there exists a Near-MDS linear code of block length `4` (namely the
`[4, 2, 2]_F` code generated by `(1, 1, 0, 0)` and `(0, 0, 1, 1)`). -/
theorem exists_isNMDS_fin_four {F : Type*} [Field F] [DecidableEq F] :
    ∃ C : LinearCode F (Fin 4), IsNMDS C :=
  ⟨(nmdsWitnessMatrix F).generatedBy, isNMDS_generatedBy_nmdsWitnessMatrix⟩

/-- Over `ZMod 2`, there exists a Euclidean self-dual Near-MDS linear code of block length `4`. -/
theorem exists_isSelfDual_and_isNMDS_fin_four :
    ∃ C : LinearCode (ZMod 2) (Fin 4), C.IsSelfDual ∧ IsNMDS C := by
  let G := nmdsWitnessMatrix (ZMod 2)
  have hgram : G * Gᵀ = 0 := by
    ext r s
    fin_cases r <;> fin_cases s <;> decide
  have hsd : G.generatedBy.IsSelfDual :=
    Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le G hgram (by
      rw [(linearIndependent_row_nmdsWitnessMatrix (F := ZMod 2)).rank_matrix]
      simp)
  exact ⟨G.generatedBy, hsd, isNMDS_generatedBy_nmdsWitnessMatrix.isAMDS.isNMDS_of_isSelfDual hsd⟩

private def amdsAsymmetricMatrix (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 4) F :=
  Matrix.of fun (r : Fin 2) (j : Fin 4) ↦
    if (r = 0 ∧ (j = 0 ∨ j = 2)) ∨ (r = 1 ∧ (j = 1 ∨ j = 2)) then 1 else 0

private lemma linearIndependent_row_amdsAsymmetricMatrix {F : Type*} [Field F] :
    LinearIndependent F (amdsAsymmetricMatrix F).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.sum_univ_two,
    Matrix.row_apply, amdsAsymmetricMatrix, Matrix.of_apply, smul_eq_mul] at h0 h1
  fin_cases r
  · simpa using h0
  · simpa using h1

/-- Over every field `F`, there exists an Almost MDS linear code of block length `4` whose
Euclidean dual is **not** Almost MDS (the `[4, 2, 2]_F` code generated by `(1, 0, 1, 0)` and
`(0, 1, 1, 0)`). -/
theorem exists_isAMDS_and_not_isAMDS_euclideanDual {F : Type*} [Field F] [DecidableEq F] :
    ∃ C : LinearCode F (Fin 4), IsAMDS C ∧ ¬ IsAMDS C.euclideanDual := by
  let G := amdsAsymmetricMatrix F
  let C := G.generatedBy
  have hG : C.IsGeneratorMatrix G := G.isGeneratorMatrix_generatedBy
  have hli : LinearIndependent F G.row := linearIndependent_row_amdsAsymmetricMatrix
  have hκ : Fintype.card (Fin 2) = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hκ
    simp at hκ
  have htop : C ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at hκ
    simp at hκ
  have hcol0 : G.col 0 = Pi.single 0 1 := by
    ext r; fin_cases r <;> simp [G, amdsAsymmetricMatrix]
  have hcol1 : G.col 1 = Pi.single 1 1 := by
    ext r; fin_cases r <;> simp [G, amdsAsymmetricMatrix]
  have hcol2 : G.col 2 = Pi.single 0 1 + Pi.single 1 1 := by
    ext r; fin_cases r <;> simp [G, amdsAsymmetricMatrix]
  have hcol3 : G.col 3 = 0 := by
    ext r; fin_cases r <;> simp [G, amdsAsymmetricMatrix]
  refine ⟨C, ?_, ?_⟩
  · rw [LinearCode.isAMDS_iff_span_col_and_not_linearIndepOn_col_of_isGeneratorMatrix
      hC htop hG hli]
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨m, hmem_of_ne⟩ := exists_forall_ne_mem_of_ncard_eq_three hs
      have he0_mem : Pi.single (0 : Fin 2) (1 : F) ∈ Submodule.span F (G.col '' s) := by
        by_cases hm0 : m = 0
        · subst hm0
          have h1s : (1 : Fin 4) ∈ s := hmem_of_ne 1 (by decide)
          have h2s : (2 : Fin 4) ∈ s := hmem_of_ne 2 (by decide)
          have hsub : G.col 2 - G.col 1 = Pi.single 0 1 := by
            rw [hcol2, hcol1, add_sub_cancel_right]
          rw [← hsub]
          exact Submodule.sub_mem _
            (Submodule.subset_span ⟨2, h2s, rfl⟩)
            (Submodule.subset_span ⟨1, h1s, rfl⟩)
        · rw [← hcol0]
          exact Submodule.subset_span ⟨0, hmem_of_ne 0 (Ne.symm hm0), rfl⟩
      have he1_mem : Pi.single (1 : Fin 2) (1 : F) ∈ Submodule.span F (G.col '' s) := by
        by_cases hm1 : m = 1
        · subst hm1
          have h0s : (0 : Fin 4) ∈ s := hmem_of_ne 0 (by decide)
          have h2s : (2 : Fin 4) ∈ s := hmem_of_ne 2 (by decide)
          have hsub : G.col 2 - G.col 0 = Pi.single 1 1 := by
            rw [hcol2, hcol0, add_sub_cancel_left]
          rw [← hsub]
          exact Submodule.sub_mem _
            (Submodule.subset_span ⟨2, h2s, rfl⟩)
            (Submodule.subset_span ⟨0, h0s, rfl⟩)
        · rw [← hcol1]
          exact Submodule.subset_span ⟨1, hmem_of_ne 1 (Ne.symm hm1), rfl⟩
      refine top_unique fun v _ ↦ ?_
      have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : F) + v 1 • Pi.single (1 : Fin 2) (1 : F) := by
        ext r; fin_cases r <;> simp
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0_mem) (Submodule.smul_mem _ _ he1_mem)
    · refine ⟨{0, 3}, by simp, fun hli03 ↦ ?_⟩
      have hli' : LinearIndependent F (fun j : ({0, 3} : Set (Fin 4)) ↦ G.col j) := hli03
      exact hli'.ne_zero ⟨3, by simp⟩ hcol3
  · rw [LinearCode.isAMDS_euclideanDual_iff_of_isGeneratorMatrix hC htop hG hli]
    rintro ⟨hcols, -⟩
    have hli3 := hcols {3} (by simp)
    exact ((linearIndepOn_singleton_iff F).mp hli3) hcol3

/-- Over every field `F`, there exists an Almost MDS linear code of block length `4` that is **not**
Near-MDS (`IsAMDS` strictly contains `IsNMDS`). -/
theorem exists_isAMDS_and_not_isNMDS {F : Type*} [Field F] [DecidableEq F] :
    ∃ C : LinearCode F (Fin 4), IsAMDS C ∧ ¬ IsNMDS C := by
  obtain ⟨C, hAMDS, hndual⟩ := exists_isAMDS_and_not_isAMDS_euclideanDual (F := F)
  exact ⟨C, hAMDS, fun hNMDS ↦ hndual hNMDS.isAMDS_euclideanDual⟩

end Witnesses

end TauCeti
