module

public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Guthrie–Nymann Model M-Cantorval and the Nymann–Sáenz Intrinsic Characterization

An *M-Cantorval* (Mendes–Oliveira 1994; Guthrie–Nymann 1988) is a topological space homeomorphic
to the canonical subset `PaperLib.Real.modelCantorval` of `[0, 1]` obtained by adjoining to the
ternary Cantor set `cantorSet` all open middle-third intervals removed at odd steps
(`m = 0, 2, 4, …`), equivalently removing from `[0, 1]` all open middle-third intervals from even
steps (`m = 1, 3, 5, …`).

This module constructs `PaperLib.Real.cantorGapStage`, `PaperLib.Real.modelCantorval`, and
`PaperLib.Real.IsMCantorval`, establishes their topological invariants, and proves the
**Nymann–Sáenz Intrinsic Characterization of M-Cantorvals** (2000): every nonempty compact
regular-closed subset `K ⊆ ℝ` with nonempty interior such that no nontrivial closed interval in `K`
abuts any bounded open gap of `K` or either outer endpoint `sInf K`, `sSup K` is homeomorphic to
`PaperLib.Real.modelCantorval` via a strictly increasing homeomorphism
`Set.Icc (sInf K) (sSup K) ≃ₜ Set.Icc 0 1`.

## Main declarations

- `PaperLib.Real.cantorGapStage`
- `PaperLib.Real.cantorGapStage_zero`
- `PaperLib.Real.cantorGapStage_succ`
- `PaperLib.Real.isOpen_cantorGapStage`
- `PaperLib.Real.pairwise_disjoint_cantorGapStage`
- `PaperLib.Real.Icc_zero_one_eq_cantorSet_union_iUnion_cantorGapStage`
- `PaperLib.Real.modelCantorval`
- `PaperLib.Real.modelCantorval_eq_Icc_diff`
- `PaperLib.Real.isClosed_modelCantorval`
- `PaperLib.Real.isCompact_modelCantorval`
- `PaperLib.Real.nonempty_interior_modelCantorval`
- `PaperLib.Real.closure_interior_modelCantorval`
- `PaperLib.Real.not_totallyDisconnectedSpace_modelCantorval`
- `PaperLib.Real.infinite_connectedComponents_modelCantorval`
- `PaperLib.Real.IsMCantorval`
- `PaperLib.Real.exists_strictMono_homeomorph_Icc_modelCantorval`
- `PaperLib.Real.isMCantorval_of_regular_no_endpoint_intervals`

## References

* Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar
  sets*, arXiv:2603.07575 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace PaperLib.Real

/-! ### Pre-Cantor gap stages and the Guthrie–Nymann model M-Cantorval -/

/-- The `m`-th Cantor gap stage `preCantorSet m \ preCantorSet (m + 1)`, consisting of the `2 ^ m`
open middle-third intervals removed from `[0, 1]` at step `m + 1` of the ternary Cantor
construction. -/
@[expose] noncomputable def cantorGapStage (m : ℕ) : Set ℝ :=
  preCantorSet m \ preCantorSet (m + 1)

theorem cantorGapStage_def (m : ℕ) :
    cantorGapStage m = preCantorSet m \ preCantorSet (m + 1) :=
  rfl

/-- At stage `0`, `cantorGapStage 0` is the open middle third `(1 / 3, 2 / 3)`. -/
@[simp]
theorem cantorGapStage_zero :
    cantorGapStage 0 = Set.Ioo (1 / 3) (2 / 3) := by
  ext x
  simp only [cantorGapStage_def, preCantorSet_zero, preCantorSet_succ, Set.mem_sdiff, mem_Icc,
    mem_union, mem_image, mem_Ioo]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hnot⟩
    push Not at hnot
    exact ⟨by by_contra h; exact hnot.1 (3 * x) ⟨by linarith, by linarith⟩ (by ring),
      by by_contra h; exact hnot.2 (3 * x - 2) ⟨by linarith, by linarith⟩ (by ring)⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro (⟨y, ⟨_, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, _⟩, rfl⟩) <;> linarith

/-- Self-similar recursion for `cantorGapStage`: `cantorGapStage (m + 1)` is the union of the
scaled copies `(· / 3) '' cantorGapStage m` and `(fun x ↦ (2 + x) / 3) '' cantorGapStage m`. -/
theorem cantorGapStage_succ (m : ℕ) :
    cantorGapStage (m + 1) =
      (· / 3) '' cantorGapStage m ∪ (fun x ↦ (2 + x) / 3) '' cantorGapStage m := by
  ext x
  rw [cantorGapStage_def, preCantorSet_succ m, preCantorSet_succ (m + 1)]
  simp only [cantorGapStage_def, Set.mem_sdiff, mem_union, mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, hnot⟩
    · exact Or.inl ⟨y, ⟨hy, fun hy' ↦ hnot (Or.inl ⟨y, hy', rfl⟩)⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, fun hy' ↦ hnot (Or.inr ⟨y, hy', rfl⟩)⟩, rfl⟩
  · rintro (⟨y, ⟨hy, hynot⟩, rfl⟩ | ⟨y, ⟨hy, hynot⟩, rfl⟩)
    · refine ⟨Or.inl ⟨y, hy, rfl⟩, ?_⟩
      rintro (⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩)
      · exact hynot ((by linarith : z = y) ▸ hz)
      · linarith [(preCantorSet_subset_unitInterval hy).2, (preCantorSet_subset_unitInterval hz).1]
    · refine ⟨Or.inr ⟨y, hy, rfl⟩, ?_⟩
      rintro (⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩)
      · linarith [(preCantorSet_subset_unitInterval hy).1, (preCantorSet_subset_unitInterval hz).2]
      · exact hynot ((by linarith : z = y) ▸ hz)

/-- Every Cantor gap stage `cantorGapStage m` is an open subset of `ℝ`. -/
theorem isOpen_cantorGapStage (m : ℕ) : IsOpen (cantorGapStage m) := by
  let f := Homeomorph.mulLeft₀ (1 / 3 : ℝ) (by norm_num)
  let g := (Homeomorph.addLeft (2 : ℝ)).trans f
  induction m with
  | zero => rw [cantorGapStage_zero]; exact isOpen_Ioo
  | succ m ih =>
    rw [cantorGapStage_succ]
    have hf : (· / 3) '' cantorGapStage m = ⇑f '' cantorGapStage m := by
      ext x; simp [f, div_eq_inv_mul]
    have hg : (fun x ↦ (2 + x) / 3) '' cantorGapStage m = ⇑g '' cantorGapStage m := by
      ext x; simp [g, f, div_eq_inv_mul]
    rw [hf, hg]
    exact (f.isOpenMap _ ih).union (g.isOpenMap _ ih)

/-- Every Cantor gap stage lies strictly inside `Set.Ioo 0 1`. -/
theorem cantorGapStage_subset_Ioo (m : ℕ) : cantorGapStage m ⊆ Set.Ioo 0 1 := by
  induction m with
  | zero =>
    rw [cantorGapStage_zero]
    exact fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  | succ m ih =>
    rw [cantorGapStage_succ]
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;>
      exact ⟨by linarith [(ih hy).1], by linarith [(ih hy).2]⟩

/-- Distinct Cantor gap stages are pairwise disjoint. -/
theorem pairwise_disjoint_cantorGapStage : Pairwise (Disjoint on cantorGapStage) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  exact fun _ hx₁ hx₂ ↦ hx₁.2 (preCantorSet_antitone (Nat.succ_le_of_lt hlt) hx₂.1)

/-- `cantorSet` is disjoint from every `cantorGapStage m`. -/
theorem disjoint_cantorSet_cantorGapStage (m : ℕ) :
    Disjoint cantorSet (cantorGapStage m) :=
  Set.disjoint_left.mpr fun _ hxC hxG ↦ hxG.2 (mem_iInter.mp hxC (m + 1))

/-- The closed unit interval `[0, 1]` partitions into `cantorSet` and `cantorGapStage m` (`m : ℕ`).
-/
theorem Icc_zero_one_eq_cantorSet_union_iUnion_cantorGapStage :
    Set.Icc (0 : ℝ) 1 = cantorSet ∪ ⋃ m : ℕ, cantorGapStage m := by
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · intro hx0
    by_cases hxC : x ∈ cantorSet
    · exact Or.inl hxC
    · right
      have hex : ∃ n : ℕ, x ∉ preCantorSet n := by
        by_contra h_all; push Not at h_all; exact hxC (mem_iInter.mpr h_all)
      classical
      let n := Nat.find hex
      have hn_not : x ∉ preCantorSet n := Nat.find_spec hex
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hn_not (h0 ▸ hx0)
      refine ⟨n - 1, ?_⟩
      rw [cantorGapStage_def, show n - 1 + 1 = n by omega]
      exact ⟨by by_contra hp; exact Nat.find_min hex (by omega) hp, hn_not⟩
  · rintro (hxC | ⟨m, hxG⟩)
    · exact cantorSet_subset_unitInterval hxC
    · exact Set.Ioo_subset_Icc_self (cantorGapStage_subset_Ioo m hxG)

/-- The **Guthrie–Nymann model M-Cantorval** `cantorSet ∪ ⋃ k : ℕ, cantorGapStage (2 * k)`. -/
@[expose] noncomputable def modelCantorval : Set ℝ :=
  cantorSet ∪ ⋃ k : ℕ, cantorGapStage (2 * k)

theorem modelCantorval_def :
    modelCantorval = cantorSet ∪ ⋃ k : ℕ, cantorGapStage (2 * k) :=
  rfl

/-- Equivalent complement representation of `modelCantorval`: removing all odd-indexed gap stages
`cantorGapStage (2 * k + 1)` from `Set.Icc 0 1`. -/
theorem modelCantorval_eq_Icc_diff :
    modelCantorval = Set.Icc 0 1 \ ⋃ k : ℕ, cantorGapStage (2 * k + 1) := by
  ext x
  rw [modelCantorval_def, Icc_zero_one_eq_cantorSet_union_iUnion_cantorGapStage]
  simp only [mem_union, mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro (hxC | ⟨k, hxk⟩)
    · exact ⟨Or.inl hxC, fun ⟨j, hxj⟩ ↦
        Set.disjoint_left.mp (disjoint_cantorSet_cantorGapStage (2 * j + 1)) hxC hxj⟩
    · exact ⟨Or.inr ⟨2 * k, hxk⟩, fun ⟨j, hxj⟩ ↦
        Set.disjoint_left.mp (pairwise_disjoint_cantorGapStage (by omega)) hxk hxj⟩
  · rintro ⟨hxC | ⟨m, hxm⟩, hnot_odd⟩
    · exact Or.inl hxC
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · exact Or.inr ⟨k, hxm⟩
      · exact absurd ⟨k, hxm⟩ hnot_odd

/-- A subset `S : Set ℝ` is an *M-Cantorval* if `↥S` is homeomorphic to `↥modelCantorval`. -/
@[expose] def IsMCantorval (S : Set ℝ) : Prop :=
  Nonempty (↥S ≃ₜ ↥modelCantorval)

theorem isMCantorval_def (S : Set ℝ) :
    IsMCantorval S = Nonempty (↥S ≃ₜ ↥modelCantorval) :=
  rfl

@[simp, grind =]
theorem isMCantorval_iff {S : Set ℝ} :
    IsMCantorval S ↔ Nonempty (↥S ≃ₜ ↥modelCantorval) :=
  Iff.rfl

/-- `modelCantorval` is itself an M-Cantorval. -/
theorem isMCantorval_modelCantorval : IsMCantorval modelCantorval :=
  ⟨Homeomorph.refl _⟩

/-! ### Topological properties of `modelCantorval` -/

/-- `modelCantorval` is contained in `[0, 1]`. -/
theorem modelCantorval_subset_Icc : modelCantorval ⊆ Set.Icc 0 1 := by
  rw [modelCantorval_eq_Icc_diff]
  exact Set.sdiff_subset

/-- `modelCantorval` is closed in `ℝ`. -/
theorem isClosed_modelCantorval : IsClosed modelCantorval := by
  rw [modelCantorval_eq_Icc_diff, Set.sdiff_eq]
  exact isClosed_Icc.inter (isOpen_iUnion fun k ↦ isOpen_cantorGapStage (2 * k + 1)).isClosed_compl

/-- `modelCantorval` is compact. -/
theorem isCompact_modelCantorval : IsCompact modelCantorval :=
  isCompact_Icc.of_isClosed_subset isClosed_modelCantorval modelCantorval_subset_Icc

theorem zero_mem_modelCantorval : (0 : ℝ) ∈ modelCantorval :=
  Or.inl zero_mem_cantorSet

private lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  mem_iInter.mpr one_mem_preCantorSet

theorem one_mem_modelCantorval : (1 : ℝ) ∈ modelCantorval :=
  Or.inl one_mem_cantorSet

@[simp]
theorem nonempty_modelCantorval : modelCantorval.Nonempty :=
  ⟨0, zero_mem_modelCantorval⟩

theorem csInf_modelCantorval : sInf modelCantorval = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ hx ↦ (modelCantorval_subset_Icc hx).1⟩ zero_mem_modelCantorval)
    (le_csInf nonempty_modelCantorval fun _ hx ↦ (modelCantorval_subset_Icc hx).1)

theorem csSup_modelCantorval : sSup modelCantorval = 1 :=
  le_antisymm (csSup_le nonempty_modelCantorval fun _ hx ↦ (modelCantorval_subset_Icc hx).2)
    (le_csSup ⟨1, fun _ hx ↦ (modelCantorval_subset_Icc hx).2⟩ one_mem_modelCantorval)

/-- Every even gap stage `cantorGapStage (2 * k)` lies inside `interior modelCantorval`. -/
theorem cantorGapStage_even_subset_interior_modelCantorval (k : ℕ) :
    cantorGapStage (2 * k) ⊆ interior modelCantorval :=
  interior_maximal (fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨k, hx⟩)) (isOpen_cantorGapStage (2 * k))

/-- `modelCantorval` has nonempty interior (containing `(1 / 3, 2 / 3)`). -/
theorem nonempty_interior_modelCantorval : (interior modelCantorval).Nonempty :=
  ⟨1 / 2, cantorGapStage_even_subset_interior_modelCantorval 0
    (by rw [Nat.mul_zero, cantorGapStage_zero]; constructor <;> norm_num)⟩

/-- `↥modelCantorval` is not totally disconnected because it contains `(1 / 3, 2 / 3)`. -/
theorem not_totallyDisconnectedSpace_modelCantorval :
    ¬ TotallyDisconnectedSpace ↥modelCantorval := by
  intro htd
  have hsub : Set.Icc (2 / 5 : ℝ) (3 / 5) ⊆ modelCantorval := fun x ⟨hx1, hx2⟩ ↦
    Or.inr (mem_iUnion.mpr ⟨0, by
      rw [Nat.mul_zero, cantorGapStage_zero]
      exact ⟨by linarith, by linarith⟩⟩)
  let g : ↥(Set.Icc (2 / 5 : ℝ) (3 / 5)) → ↥modelCantorval := fun x ↦ ⟨x.val, hsub x.property⟩
  have : PreconnectedSpace ↥(Set.Icc (2 / 5 : ℝ) (3 / 5)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected (Set.range g) :=
    isPreconnected_range (continuous_subtypeVal.subtype_mk _)
  have hp : g ⟨2 / 5, le_rfl, by norm_num⟩ = g ⟨3 / 5, by norm_num, le_rfl⟩ :=
    htd.isTotallyDisconnected_univ _ (subset_univ _) hpre ⟨_, rfl⟩ ⟨_, rfl⟩
  have hval : (2 / 5 : ℝ) = 3 / 5 := congrArg Subtype.val hp
  norm_num at hval

section WordGeometry

private noncomputable def cantorWordMap : List Bool → ℝ → ℝ
  | [], x => x
  | false :: w, x => cantorWordMap w x / 3
  | true :: w, x => (2 + cantorWordMap w x) / 3

private lemma cantorWordMap_eq (w : List Bool) (x : ℝ) :
    cantorWordMap w x = cantorWordMap w 0 + x / (3 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [cantorWordMap]
  | cons b w ih =>
    cases b <;>
    · simp only [cantorWordMap, List.length_cons, pow_succ]
      rw [ih]
      ring

private lemma cantorWordMap_append (w₁ w₂ : List Bool) (x : ℝ) :
    cantorWordMap (w₁ ++ w₂) x = cantorWordMap w₁ (cantorWordMap w₂ x) := by
  induction w₁ with
  | nil => rfl
  | cons b w₁ ih => cases b <;> simp [cantorWordMap, ih]

private lemma strictMono_cantorWordMap (w : List Bool) : StrictMono (cantorWordMap w) := by
  intro x y hxy
  rw [cantorWordMap_eq w x, cantorWordMap_eq w y]
  linarith [div_lt_div_of_pos_right hxy (show (0 : ℝ) < (3 : ℝ) ^ w.length by positivity)]

private lemma cantorWordMap_mem_cantorSet (w : List Bool) {x : ℝ} (hx : x ∈ cantorSet) :
    cantorWordMap w x ∈ cantorSet := by
  induction w with
  | nil => exact hx
  | cons b w ih =>
    rw [cantorSet_eq_union_halves]
    cases b <;> [exact Or.inl ⟨_, ih, rfl⟩; exact Or.inr ⟨_, ih, rfl⟩]

private lemma preCantorSet_eq_biUnion_words (m : ℕ) :
    preCantorSet m =
      ⋃ (w : List Bool) (_ : w.length = m),
        Set.Icc (cantorWordMap w 0) (cantorWordMap w 1) := by
  induction m with
  | zero => ext x; simp [cantorWordMap]
  | succ m ih =>
    rw [preCantorSet_succ, ih]
    ext x
    simp only [mem_union, mem_image, mem_iUnion, exists_prop, mem_Icc]
    constructor
    · rintro (⟨y, ⟨w, rfl, hy0, hy1⟩, rfl⟩ | ⟨y, ⟨w, rfl, hy0, hy1⟩, rfl⟩)
      · exact ⟨false :: w, rfl, by simp only [cantorWordMap]; linarith,
          by simp only [cantorWordMap]; linarith⟩
      · exact ⟨true :: w, rfl, by simp only [cantorWordMap]; linarith,
          by simp only [cantorWordMap]; linarith⟩
    · rintro ⟨_ | ⟨b, w⟩, hw, hx0, hx1⟩
      · simp at hw
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        cases b
        · simp only [cantorWordMap] at hx0 hx1
          exact Or.inl ⟨3 * x, ⟨w, hw, by linarith, by linarith⟩, by ring⟩
        · simp only [cantorWordMap] at hx0 hx1
          exact Or.inr ⟨3 * x - 2, ⟨w, hw, by linarith, by linarith⟩, by ring⟩

private lemma cantorGapStage_eq_biUnion_words (m : ℕ) :
    cantorGapStage m =
      ⋃ (w : List Bool) (_ : w.length = m),
        Set.Ioo (cantorWordMap w (1 / 3)) (cantorWordMap w (2 / 3)) := by
  induction m with
  | zero => ext x; simp [cantorWordMap]
  | succ m ih =>
    rw [cantorGapStage_succ, ih]
    ext x
    simp only [mem_union, mem_image, mem_iUnion, exists_prop, mem_Ioo]
    constructor
    · rintro (⟨y, ⟨w, rfl, hy1, hy2⟩, rfl⟩ | ⟨y, ⟨w, rfl, hy1, hy2⟩, rfl⟩)
      · exact ⟨false :: w, rfl, by simp only [cantorWordMap]; linarith,
          by simp only [cantorWordMap]; linarith⟩
      · exact ⟨true :: w, rfl, by simp only [cantorWordMap]; linarith,
          by simp only [cantorWordMap]; linarith⟩
    · rintro ⟨_ | ⟨b, w⟩, hw, hx1, hx2⟩
      · simp at hw
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        cases b
        · simp only [cantorWordMap] at hx1 hx2
          exact Or.inl ⟨3 * x, ⟨w, hw, by linarith, by linarith⟩, by ring⟩
        · simp only [cantorWordMap] at hx1 hx2
          exact Or.inr ⟨3 * x - 2, ⟨w, hw, by linarith, by linarith⟩, by ring⟩

private lemma cantorWordMap_mem_cantorGapStage (w : List Bool) {m : ℕ} {x : ℝ}
    (hx : x ∈ cantorGapStage m) :
    cantorWordMap w x ∈ cantorGapStage (w.length + m) := by
  induction w with
  | nil => simpa [cantorWordMap] using hx
  | cons b w ih =>
    simp only [List.length_cons, Nat.succ_add, cantorGapStage_succ]
    cases b <;> [exact Or.inl ⟨_, ih, rfl⟩; exact Or.inr ⟨_, ih, rfl⟩]

private lemma half_ninth_pow_mem_even_stage (k : ℕ) :
    (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k ∈ cantorGapStage (2 * k) := by
  induction k with
  | zero => rw [Nat.mul_zero, pow_zero, mul_one, cantorGapStage_zero]; constructor <;> norm_num
  | succ k ih =>
    have h1 : ((1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k) / 3 ∈ cantorGapStage (2 * k + 1) := by
      rw [cantorGapStage_succ]; exact Or.inl ⟨_, ih, rfl⟩
    have h2 : (((1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k) / 3) / 3 ∈ cantorGapStage (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, cantorGapStage_succ]
      exact Or.inl ⟨_, h1, rfl⟩
    convert h2 using 1; ring

private lemma sixth_ninth_pow_mem_odd_stage (k : ℕ) :
    (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ k ∈ cantorGapStage (2 * k + 1) := by
  have h1 : ((1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k) / 3 ∈ cantorGapStage (2 * k + 1) := by
    rw [cantorGapStage_succ]; exact Or.inl ⟨_, half_ninth_pow_mem_even_stage k, rfl⟩
  convert h1 using 1; ring

private lemma one_sub_sixth_ninth_pow_mem_odd_stage (k : ℕ) :
    1 - (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ k ∈ cantorGapStage (2 * k + 1) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, zero_add, pow_zero, mul_one, cantorGapStage_succ 0, cantorGapStage_zero]
    exact Or.inr ⟨1 / 2, by constructor <;> norm_num, by norm_num⟩
  | succ k ih =>
    have h1 : (2 + (1 - (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ k)) / 3 ∈ cantorGapStage (2 * k + 2) := by
      rw [cantorGapStage_succ (2 * k + 1)]; exact Or.inr ⟨_, ih, rfl⟩
    have h2 : (2 + (2 + (1 - (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ k)) / 3) / 3 ∈
        cantorGapStage (2 * (k + 1) + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, cantorGapStage_succ]
      exact Or.inr ⟨_, h1, rfl⟩
    convert h2 using 1; ring

private lemma not_same_component_of_lt {xPt : ℕ → ↥modelCantorval}
    (hx_eq : ∀ k, (xPt k : ℝ) = (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hconn : xPt k₂ ∈ connectedComponent (xPt k₁)) : False := by
  have himg : IsPreconnected ((Subtype.val : ↥modelCantorval → ℝ) ''
      connectedComponent (xPt k₁)) :=
    isPreconnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn
  have hord := isPreconnected_iff_ordConnected.mp himg
  have hk_le : (1 / 9 : ℝ) ^ k₂ ≤ (1 / 9 : ℝ) ^ (k₁ + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
  have hpos_pow : (0 : ℝ) < (1 / 9 : ℝ) ^ k₁ := by positivity
  have hy_in : (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ k₁ ∈ Set.Icc (xPt k₂ : ℝ) (xPt k₁ : ℝ) := by
    rw [hx_eq k₂, hx_eq k₁]; rw [pow_succ] at hk_le; exact ⟨by linarith, by linarith⟩
  obtain ⟨⟨z, hzM⟩, _, rfl⟩ := hord.out (mem_image_of_mem Subtype.val hconn)
    (mem_image_of_mem Subtype.val mem_connectedComponent) hy_in
  rw [modelCantorval_eq_Icc_diff] at hzM
  exact hzM.2 (mem_iUnion.mpr ⟨k₁, sixth_ninth_pow_mem_odd_stage k₁⟩)

/-- `↥modelCantorval` has infinitely many connected components. -/
theorem infinite_connectedComponents_modelCantorval :
    Infinite (ConnectedComponents ↥modelCantorval) := by
  let xPt : ℕ → ↥modelCantorval := fun k ↦
    ⟨(1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k, Or.inr (mem_iUnion.mpr ⟨k, half_ninth_pow_mem_even_stage k⟩)⟩
  refine Infinite.of_injective (fun k ↦ ConnectedComponents.mk (xPt k)) fun k₁ k₂ hEq ↦ ?_
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (not_same_component_of_lt (fun _ ↦ rfl) hlt
      (ConnectedComponents.coe_eq_coe'.mp hEq.symm))
  · rfl
  · exact False.elim (not_same_component_of_lt (fun _ ↦ rfl) hgt
      (ConnectedComponents.coe_eq_coe'.mp hEq))

/-- `modelCantorval` is the closure of its interior. -/
theorem closure_interior_modelCantorval :
    closure (interior modelCantorval) = modelCantorval := by
  refine Subset.antisymm (isClosed_modelCantorval.closure_subset_iff.mpr interior_subset) ?_
  rintro x (hxC | hxEven)
  · rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
      (by norm_num : (1 / 9 : ℝ) < 1)).eventually (Iio_mem_nhds hr)).exists
    have hx_pre : x ∈ preCantorSet (2 * k) := mem_iInter.mp hxC (2 * k)
    rw [preCantorSet_eq_biUnion_words] at hx_pre
    obtain ⟨w, hw, hx0, hx1⟩ : ∃ w : List Bool, w.length = 2 * k ∧
        x ∈ Set.Icc (cantorWordMap w 0) (cantorWordMap w 1) := by
      simpa only [mem_iUnion, exists_prop] using hx_pre
    refine ⟨cantorWordMap w (1 / 2), cantorGapStage_even_subset_interior_modelCantorval k ?_, ?_⟩
    · rw [cantorGapStage_eq_biUnion_words]
      exact mem_iUnion₂.mpr ⟨w, hw, strictMono_cantorWordMap w (by norm_num),
        strictMono_cantorWordMap w (by norm_num)⟩
    · rw [Real.dist_eq, abs_lt]
      have _hw0 := cantorWordMap_eq w 0
      have hw1 := cantorWordMap_eq w 1
      have hwh := cantorWordMap_eq w (1 / 2)
      have hpow_eq : (3 : ℝ) ^ w.length = 9 ^ k := by rw [hw, pow_mul]; norm_num
      have hinv : (1 : ℝ) / (3 : ℝ) ^ w.length = (1 / 9 : ℝ) ^ k := by rw [hpow_eq, one_div_pow]
      have h12 : ((1 / 2 : ℝ) / (3 : ℝ) ^ w.length) = (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k := by
        rw [div_eq_mul_one_div, hinv]
      have _h0_div : (0 : ℝ) / (3 : ℝ) ^ w.length = 0 := zero_div _
      have _hp_nn : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ k := by positivity
      constructor <;> linarith
  · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxEven
    exact subset_closure (cantorGapStage_even_subset_interior_modelCantorval k hxk)

private lemma modelCantorval_gap_endpoints {c d : ℝ}
    (hc : c ∈ modelCantorval) (hd : d ∈ modelCantorval) (hcd : c < d)
    (hdisj : Disjoint (Set.Ioo c d) modelCantorval) {δ : ℝ} (hδ : 0 < δ) :
    ¬ Set.Icc (c - δ) c ⊆ modelCantorval ∧ ¬ Set.Icc d (d + δ) ⊆ modelCantorval := by
  have hc0 : 0 ≤ c := (modelCantorval_subset_Icc hc).1
  have hd1 : d ≤ 1 := (modelCantorval_subset_Icc hd).2
  have hmid_not : (c + d) / 2 ∉ modelCantorval :=
    Set.disjoint_left.mp hdisj ⟨by linarith, by linarith⟩
  have hmid_odd : (c + d) / 2 ∈ ⋃ k : ℕ, cantorGapStage (2 * k + 1) := by
    by_contra hnot
    exact hmid_not (modelCantorval_eq_Icc_diff ▸ ⟨⟨by linarith, by linarith⟩, hnot⟩)
  obtain ⟨k, hmid_k⟩ := mem_iUnion.mp hmid_odd
  rw [cantorGapStage_eq_biUnion_words] at hmid_k
  obtain ⟨w, hw, hm_left, hm_right⟩ : ∃ w : List Bool, w.length = 2 * k + 1 ∧
      (c + d) / 2 ∈ Set.Ioo (cantorWordMap w (1 / 3)) (cantorWordMap w (2 / 3)) := by
    simpa only [mem_iUnion, exists_prop] using hmid_k
  set c' : ℝ := cantorWordMap w (1 / 3) with hc'_def
  set d' : ℝ := cantorWordMap w (2 / 3) with hd'_def
  have hc'_mem : c' ∈ modelCantorval := by
    have hEq : c' = cantorWordMap (w ++ [false]) 1 := by
      rw [cantorWordMap_append]; simp [cantorWordMap, hc'_def]
    rw [hEq]
    exact Or.inl (cantorWordMap_mem_cantorSet _ one_mem_cantorSet)
  have hd'_mem : d' ∈ modelCantorval := by
    have hEq : d' = cantorWordMap (w ++ [true]) 0 := by
      rw [cantorWordMap_append]; simp [cantorWordMap, hd'_def]
    rw [hEq]
    exact Or.inl (cantorWordMap_mem_cantorSet _ zero_mem_cantorSet)
  have hdisj' : Disjoint (Set.Ioo c' d') modelCantorval := by
    rw [Set.disjoint_left]
    intro z hz hzM
    rw [modelCantorval_eq_Icc_diff] at hzM
    exact hzM.2 (mem_iUnion.mpr ⟨k, cantorGapStage_eq_biUnion_words (2 * k + 1) ▸
      mem_iUnion₂.mpr ⟨w, hw, hz⟩⟩)
  have hc_eq : c = c' := by
    rcases lt_trichotomy c c' with hlt | rfl | hgt
    · exact absurd hc'_mem (Set.disjoint_left.mp hdisj ⟨hlt, by linarith⟩)
    · rfl
    · exact absurd hc (Set.disjoint_left.mp hdisj' ⟨hgt, by linarith⟩)
  have hd_eq : d = d' := by
    rcases lt_trichotomy d d' with hlt | rfl | hgt
    · exact absurd hd (Set.disjoint_left.mp hdisj' ⟨by linarith, hlt⟩)
    · rfl
    · exact absurd hd'_mem (Set.disjoint_left.mp hdisj ⟨by linarith, hgt⟩)
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
    (by norm_num : (1 / 9 : ℝ) < 1)).eventually (Iio_mem_nhds hδ)).exists
  have hpow_pos : (0 : ℝ) < (1 / 9 : ℝ) ^ j := by positivity
  set step : ℝ := ((1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j) / (3 : ℝ) ^ (2 * k + 2) with hstep_def
  have hsmall : step < δ := by
    have h1 : step ≤ (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    linarith
  have hpos_step : 0 < step := by positivity
  constructor
  · intro hsub_L
    set uL : ℝ := cantorWordMap (w ++ [false]) (1 - (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j) with huL_def
    have huL_odd : uL ∈ cantorGapStage (2 * (k + j + 1) + 1) := by
      have hm := cantorWordMap_mem_cantorGapStage (w ++ [false])
        (one_sub_sixth_ninth_pow_mem_odd_stage j)
      have hlen : (w ++ [false]).length + (2 * j + 1) = 2 * (k + j + 1) + 1 := by simp [hw]; omega
      rwa [← huL_def, hlen] at hm
    have huL_eq : uL = c - step := by
      have hc_w : c = cantorWordMap (w ++ [false]) 1 := by
        rw [hc_eq, cantorWordMap_append]; simp [cantorWordMap, hc'_def]
      have hlen : (w ++ [false]).length = 2 * k + 2 := by simp [hw]
      rw [huL_def, hstep_def, hc_w, cantorWordMap_eq (w ++ [false]) 1,
        cantorWordMap_eq (w ++ [false]) (1 - (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j), hlen]
      ring
    have huL_mem : uL ∈ modelCantorval := hsub_L ⟨by linarith, by linarith⟩
    rw [modelCantorval_eq_Icc_diff] at huL_mem
    exact huL_mem.2 (mem_iUnion.mpr ⟨k + j + 1, huL_odd⟩)
  · intro hsub_R
    set uR : ℝ := cantorWordMap (w ++ [true]) ((1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j) with huR_def
    have huR_odd : uR ∈ cantorGapStage (2 * (k + j + 1) + 1) := by
      have hm := cantorWordMap_mem_cantorGapStage (w ++ [true])
        (sixth_ninth_pow_mem_odd_stage j)
      have hlen : (w ++ [true]).length + (2 * j + 1) = 2 * (k + j + 1) + 1 := by simp [hw]; omega
      rwa [← huR_def, hlen] at hm
    have huR_eq : uR = d + step := by
      have hd_w : d = cantorWordMap (w ++ [true]) 0 := by
        rw [hd_eq, cantorWordMap_append]; simp [cantorWordMap, hd'_def]
      have hlen : (w ++ [true]).length = 2 * k + 2 := by simp [hw]
      rw [huR_def, hstep_def, hd_w, cantorWordMap_eq (w ++ [true]) 0,
        cantorWordMap_eq (w ++ [true]) ((1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j), hlen]
      ring
    have huR_mem : uR ∈ modelCantorval := hsub_R ⟨by linarith, by linarith⟩
    rw [modelCantorval_eq_Icc_diff] at huR_mem
    exact huR_mem.2 (mem_iUnion.mpr ⟨k + j + 1, huR_odd⟩)

private lemma modelCantorval_outer_endpoints {δ : ℝ} (hδ : 0 < δ) :
    ¬ Set.Icc (sInf modelCantorval) (sInf modelCantorval + δ) ⊆ modelCantorval ∧
      ¬ Set.Icc (sSup modelCantorval - δ) (sSup modelCantorval) ⊆ modelCantorval := by
  rw [csInf_modelCantorval, zero_add, csSup_modelCantorval]
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
    (by norm_num : (1 / 9 : ℝ) < 1)).eventually (Iio_mem_nhds hδ)).exists
  have hpos : (0 : ℝ) < (1 / 9 : ℝ) ^ j := by positivity
  constructor
  · intro hL
    have hm : (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j ∈ modelCantorval := hL ⟨by linarith, by linarith⟩
    rw [modelCantorval_eq_Icc_diff] at hm
    exact hm.2 (mem_iUnion.mpr ⟨j, sixth_ninth_pow_mem_odd_stage j⟩)
  · intro hR
    have hm : 1 - (1 / 6 : ℝ) * (1 / 9 : ℝ) ^ j ∈ modelCantorval := hR ⟨by linarith, by linarith⟩
    rw [modelCantorval_eq_Icc_diff] at hm
    exact hm.2 (mem_iUnion.mpr ⟨j, one_sub_sixth_ninth_pow_mem_odd_stage j⟩)

end WordGeometry

/-! ### 2-colored Cantor back-and-forth isomorphism -/

section ColoredBackAndForth

private def IsGoodRel {α β : Type*} [LinearOrder α] [LinearOrder β]
    (cα : α → Bool) (cβ : β → Bool) (s : Finset (α × β)) : Prop :=
  (∀ p ∈ s, cβ p.2 = cα p.1) ∧ ∀ p ∈ s, ∀ q ∈ s, (p.1 ≤ q.1 ↔ p.2 ≤ q.2)

private lemma isGoodRel_swap {α β : Type*} [LinearOrder α] [LinearOrder β]
    (cα : α → Bool) (cβ : β → Bool) (s : Finset (α × β)) [DecidableEq α] [DecidableEq β] :
    IsGoodRel cα cβ s → IsGoodRel cβ cα (s.image Prod.swap) := by
  rintro ⟨hc, ho⟩
  refine ⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (hc q hq).symm
  · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    exact (ho p' hp' q' hq').symm

private lemma exists_extend_left {α β : Type*} [LinearOrder α] [LinearOrder β]
    {cα : α → Bool} {cβ : β → Bool}
    (hβ_ex : ∀ col : Bool, ∃ b : β, cβ b = col)
    (hβ_lt : ∀ (y : β) (col : Bool), ∃ b < y, cβ b = col)
    (hβ_gt : ∀ (y : β) (col : Bool), ∃ b > y, cβ b = col)
    (hβ_btwn : ∀ {y₁ y₂ : β}, y₁ < y₂ → ∀ col : Bool, ∃ b : β, y₁ < b ∧ b < y₂ ∧ cβ b = col)
    {s : Finset (α × β)} (hs : IsGoodRel cα cβ s) (a : α) :
    ∃ s' : Finset (α × β), s ⊆ s' ∧ IsGoodRel cα cβ s' ∧ ∃ b : β, (a, b) ∈ s' := by
  classical
  by_cases hex : ∃ p ∈ s, p.1 = a
  · obtain ⟨⟨_, b⟩, hp, rfl⟩ := hex
    exact ⟨s, Finset.Subset.refl s, hs, b, hp⟩
  · push Not at hex
    let L := s.filter fun p ↦ p.1 < a
    let U := s.filter fun p ↦ a < p.1
    have hLU_lt : ∀ p ∈ L, ∀ q ∈ U, p.2 < q.2 := by
      intro p hp q hq
      have hpq : p.1 < q.1 := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2
      exact lt_of_le_not_ge
        ((hs.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1).mp hpq.le)
        fun hg ↦ not_le_of_gt hpq
          ((hs.2 q (Finset.mem_filter.mp hq).1 p (Finset.mem_filter.mp hp).1).mpr hg)
    have hb_exists : ∃ b : β, cβ b = cα a ∧ (∀ p ∈ L, p.2 < b) ∧ (∀ q ∈ U, b < q.2) := by
      by_cases hL : L.Nonempty <;> by_cases hU : U.Nonempty
      · obtain ⟨pM, hpM_mem, hpM_max⟩ := Finset.exists_max_image L Prod.snd hL
        obtain ⟨qm, hqm_mem, hqm_min⟩ := Finset.exists_min_image U Prod.snd hU
        obtain ⟨b, hb1, hb2, hbc⟩ := hβ_btwn (hLU_lt pM hpM_mem qm hqm_mem) (cα a)
        exact ⟨b, hbc, fun p hp ↦ (hpM_max p hp).trans_lt hb1,
          fun q hq ↦ hb2.trans_le (hqm_min q hq)⟩
      · obtain ⟨pM, _, hpM_max⟩ := Finset.exists_max_image L Prod.snd hL
        obtain ⟨b, hb, hbc⟩ := hβ_gt pM.2 (cα a)
        exact ⟨b, hbc, fun p hp ↦ (hpM_max p hp).trans_lt hb, fun q hq ↦ absurd ⟨q, hq⟩ hU⟩
      · obtain ⟨qm, _, hqm_min⟩ := Finset.exists_min_image U Prod.snd hU
        obtain ⟨b, hb, hbc⟩ := hβ_lt qm.2 (cα a)
        exact ⟨b, hbc, fun p hp ↦ absurd ⟨p, hp⟩ hL, fun q hq ↦ hb.trans_le (hqm_min q hq)⟩
      · obtain ⟨b, hbc⟩ := hβ_ex (cα a)
        exact ⟨b, hbc, fun p hp ↦ absurd ⟨p, hp⟩ hL, fun q hq ↦ absurd ⟨q, hq⟩ hU⟩
    obtain ⟨b, hbc, hbL, hbU⟩ := hb_exists
    refine ⟨insert (a, b) s, Finset.subset_insert _ _, ⟨?_, ?_⟩, b, Finset.mem_insert_self _ _⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp <;> [exact hbc; exact hs.1 p hp]
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl | hp <;>
        rcases Finset.mem_insert.mp hq with rfl | hq
      · simp
      · rcases lt_or_gt_of_ne (hex q hq) with hql | hqg
        · exact ⟨fun h ↦ absurd h (not_le_of_gt hql),
            fun h ↦ absurd h (not_le_of_gt (hbL q (Finset.mem_filter.mpr ⟨hq, hql⟩)))⟩
        · exact ⟨fun _ ↦ (hbU q (Finset.mem_filter.mpr ⟨hq, hqg⟩)).le, fun _ ↦ hqg.le⟩
      · rcases lt_or_gt_of_ne (hex p hp) with hpl | hpg
        · exact ⟨fun _ ↦ (hbL p (Finset.mem_filter.mpr ⟨hp, hpl⟩)).le, fun _ ↦ hpl.le⟩
        · exact ⟨fun h ↦ absurd h (not_le_of_gt hpg),
            fun h ↦ absurd h (not_le_of_gt (hbU p (Finset.mem_filter.mpr ⟨hp, hpg⟩)))⟩
      · exact hs.2 p hp q hq

private lemma exists_colored_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Countable α] [Countable β] [Nonempty α] [Nonempty β]
    {cα : α → Bool} {cβ : β → Bool}
    (hα_ex : ∀ col : Bool, ∃ a : α, cα a = col)
    (hα_lt : ∀ (x : α) (col : Bool), ∃ a < x, cα a = col)
    (hα_gt : ∀ (x : α) (col : Bool), ∃ a > x, cα a = col)
    (hα_btwn : ∀ {x₁ x₂ : α}, x₁ < x₂ → ∀ col : Bool, ∃ a : α, x₁ < a ∧ a < x₂ ∧ cα a = col)
    (hβ_ex : ∀ col : Bool, ∃ b : β, cβ b = col)
    (hβ_lt : ∀ (y : β) (col : Bool), ∃ b < y, cβ b = col)
    (hβ_gt : ∀ (y : β) (col : Bool), ∃ b > y, cβ b = col)
    (hβ_btwn : ∀ {y₁ y₂ : β}, y₁ < y₂ → ∀ col : Bool, ∃ b : β, y₁ < b ∧ b < y₂ ∧ cβ b = col) :
    ∃ Φ : α ≃o β, ∀ a : α, cβ (Φ a) = cα a := by
  classical
  obtain ⟨eα, heα⟩ := exists_surjective_nat α
  obtain ⟨eβ, heβ⟩ := exists_surjective_nat β
  have hstep (s : { s : Finset (α × β) // IsGoodRel cα cβ s }) (n : ℕ) :
      ∃ s' : Finset (α × β), s.val ⊆ s' ∧ IsGoodRel cα cβ s' ∧
        (∃ b : β, (eα n, b) ∈ s') ∧ (∃ a : α, (a, eβ n) ∈ s') := by
    obtain ⟨s₁, hsub₁, hg₁, b, hb⟩ := exists_extend_left hβ_ex hβ_lt hβ_gt hβ_btwn s.property (eα n)
    obtain ⟨s₂_sw, hsub₂_sw, hg₂_sw, a, ha_sw⟩ :=
      exists_extend_left hα_ex hα_lt hα_gt hα_btwn (isGoodRel_swap cα cβ s₁ hg₁) (eβ n)
    let s₂ := s₂_sw.image Prod.swap
    have hs₁_sub : s₁ ⊆ s₂ := by
      intro p hp
      have hp_sw : p.swap ∈ s₂_sw := hsub₂_sw (Finset.mem_image_of_mem Prod.swap hp)
      have hm := Finset.mem_image_of_mem Prod.swap hp_sw
      rwa [Prod.swap_swap] at hm
    have ha : (a, eβ n) ∈ s₂ := Finset.mem_image_of_mem Prod.swap ha_sw
    exact ⟨s₂, hsub₁.trans hs₁_sub, isGoodRel_swap cβ cα s₂_sw hg₂_sw,
      ⟨b, hs₁_sub hb⟩, ⟨a, ha⟩⟩
  let chain : ℕ → { s : Finset (α × β) // IsGoodRel cα cβ s } :=
    Nat.rec (motive := fun _ ↦ { s : Finset (α × β) // IsGoodRel cα cβ s })
      ⟨∅, by simp [IsGoodRel]⟩ fun n s ↦ ⟨(hstep s n).choose, (hstep s n).choose_spec.2.1⟩
  have hchain_mono : Monotone (fun n ↦ (chain n).val) :=
    monotone_nat_of_le_succ fun n ↦ (hstep (chain n) n).choose_spec.1
  have hdom (a : α) : ∃ n b, (a, b) ∈ (chain n).val := by
    obtain ⟨n, rfl⟩ := heα a
    obtain ⟨b, hb⟩ := (hstep (chain n) n).choose_spec.2.2.1
    exact ⟨n + 1, b, hb⟩
  have hcod (b : β) : ∃ n a, (a, b) ∈ (chain n).val := by
    obtain ⟨n, rfl⟩ := heβ b
    obtain ⟨a, ha⟩ := (hstep (chain n) n).choose_spec.2.2.2
    exact ⟨n + 1, a, ha⟩
  let f : α → β := fun a ↦ (hdom a).choose_spec.choose
  have hf_mem (a : α) : (a, f a) ∈ (chain (hdom a).choose).val := (hdom a).choose_spec.choose_spec
  have huniq {n₁ n₂ : ℕ} {a₁ a₂ : α} {b₁ b₂ : β}
      (h₁ : (a₁, b₁) ∈ (chain n₁).val) (h₂ : (a₂, b₂) ∈ (chain n₂).val) : a₁ ≤ a₂ ↔ b₁ ≤ b₂ :=
    (chain (max n₁ n₂)).property.2 (a₁, b₁) (hchain_mono (le_max_left n₁ n₂) h₁)
      (a₂, b₂) (hchain_mono (le_max_right n₁ n₂) h₂)
  have hf_le (a₁ a₂ : α) : f a₁ ≤ f a₂ ↔ a₁ ≤ a₂ := (huniq (hf_mem a₁) (hf_mem a₂)).symm
  have hf_surj : Surjective f := fun b ↦ by
    obtain ⟨n, a, hab⟩ := hcod b
    exact ⟨a, le_antisymm ((huniq (hf_mem a) hab).mp le_rfl) ((huniq hab (hf_mem a)).mp le_rfl)⟩
  have hf_inj : Injective f := fun a₁ a₂ h ↦
    le_antisymm ((hf_le a₁ a₂).mp h.le) ((hf_le a₂ a₁).mp h.ge)
  exact ⟨{ Equiv.ofBijective f ⟨hf_inj, hf_surj⟩ with map_rel_iff' := fun {a₁ a₂} ↦ hf_le a₁ a₂ },
    fun a ↦ (chain (hdom a).choose).property.1 (a, f a) (hf_mem a)⟩

end ColoredBackAndForth

/-! ### Maximal interior and gap components and the Nymann–Sáenz theorem -/

section NymannSaenz

private def IsIntComp (K : Set ℝ) (I : ℝ × ℝ) : Prop :=
  I.1 < I.2 ∧ Set.Ioo I.1 I.2 ⊆ K ∧ I.1 ∉ interior K ∧ I.2 ∉ interior K

private def IsGapComp (K : Set ℝ) (G : ℝ × ℝ) : Prop :=
  G.1 < G.2 ∧ G.1 ∈ K ∧ G.2 ∈ K ∧ Disjoint (Set.Ioo G.1 G.2) K

private def Comp (K : Set ℝ) : Type :=
  { p : Bool × (ℝ × ℝ) // if p.1 then IsIntComp K p.2 else IsGapComp K p.2 }

private lemma exists_Ioo_subset_of_mem_interior {K : Set ℝ} {x : ℝ} (hx : x ∈ interior K) :
    ∃ r > 0, Set.Ioo (x - r) (x + r) ⊆ K := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨r, hr, fun z ⟨hz1, hz2⟩ ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma exists_isIntComp_of_mem_interior {K : Set ℝ} (hK_comp : IsCompact K)
    {x : ℝ} (hx : x ∈ interior K) :
    ∃ I : ℝ × ℝ, IsIntComp K I ∧ x ∈ Set.Ioo I.1 I.2 := by
  set a := sInf K
  set b := sSup K
  have hsub : K ⊆ Set.Icc a b := fun z hz ↦
    ⟨csInf_le hK_comp.bddBelow hz, le_csSup hK_comp.bddAbove hz⟩
  obtain ⟨r, hr, hball_K⟩ := exists_Ioo_subset_of_mem_interior hx
  have hxa : a < x := by linarith [(hsub (hball_K ⟨by linarith, by linarith⟩ : x - r / 2 ∈ K)).1]
  have hxb : x < b := by linarith [(hsub (hball_K ⟨by linarith, by linarith⟩ : x + r / 2 ∈ K)).2]
  let Lset : Set ℝ := {y ∈ Set.Icc a x | Set.Ioo y x ⊆ K}
  let Rset : Set ℝ := {z ∈ Set.Icc x b | Set.Ioo x z ⊆ K}
  have hL_ne : Lset.Nonempty := ⟨x, ⟨hxa.le, le_rfl⟩, by simp⟩
  have hR_ne : Rset.Nonempty := ⟨x, ⟨le_rfl, hxb.le⟩, by simp⟩
  have hL_bdd : BddBelow Lset := ⟨a, fun _ hy ↦ hy.1.1⟩
  have hR_bdd : BddAbove Rset := ⟨b, fun _ hz ↦ hz.1.2⟩
  set p := sInf Lset
  set q := sSup Rset
  have hp_lt_x : p < x := by
    have hδ : 0 < min (r / 2) (x - a) := lt_min (by linarith) (by linarith)
    have hmem : x - min (r / 2) (x - a) ∈ Lset :=
      ⟨⟨by linarith [min_le_right (r / 2) (x - a)], by linarith⟩,
        fun t ⟨ht1, ht2⟩ ↦ hball_K ⟨by linarith [min_le_left (r / 2) (x - a)], by linarith⟩⟩
    exact (csInf_le hL_bdd hmem).trans_lt (by linarith)
  have hx_lt_q : x < q := by
    have hδ : 0 < min (r / 2) (b - x) := lt_min (by linarith) (by linarith)
    have hmem : x + min (r / 2) (b - x) ∈ Rset :=
      ⟨⟨by linarith, by linarith [min_le_right (r / 2) (b - x)]⟩,
        fun t ⟨ht1, ht2⟩ ↦ hball_K ⟨by linarith, by linarith [min_le_left (r / 2) (b - x)]⟩⟩
    exact (by linarith : x < x + min (r / 2) (b - x)).trans_le (le_csSup hR_bdd hmem)
  have hpq_sub : Set.Ioo p q ⊆ K := fun t ⟨htp, htq⟩ ↦ by
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · obtain ⟨y, hyL, hyt⟩ := exists_lt_of_csInf_lt hL_ne htp; exact hyL.2 ⟨hyt, hlt⟩
    · exact interior_subset hx
    · obtain ⟨z, hzR, htz⟩ := exists_lt_of_lt_csSup hR_ne htq; exact hzR.2 ⟨hgt, htz⟩
  have hp_not_int : p ∉ interior K := fun hp_int ↦ by
    obtain ⟨s, hs, hp_oo⟩ := exists_Ioo_subset_of_mem_interior hp_int
    have hpa : a < p := by linarith [(hsub (hp_oo ⟨by linarith, by linarith⟩ : p - s / 2 ∈ K)).1]
    have hη : 0 < min (s / 2) (p - a) := lt_min (by linarith) (by linarith)
    have hmem : p - min (s / 2) (p - a) ∈ Lset :=
      ⟨⟨by linarith [min_le_right (s / 2) (p - a)], by linarith⟩, fun t ⟨ht1, ht2⟩ ↦ by
        rcases lt_trichotomy t p with htp | rfl | hpt
        · exact hp_oo ⟨by linarith [min_le_left (s / 2) (p - a)], by linarith⟩
        · exact interior_subset hp_int
        · exact hpq_sub ⟨hpt, ht2.trans hx_lt_q⟩⟩
    linarith [csInf_le hL_bdd hmem]
  have hq_not_int : q ∉ interior K := fun hq_int ↦ by
    obtain ⟨s, hs, hq_oo⟩ := exists_Ioo_subset_of_mem_interior hq_int
    have hqb : q < b := by linarith [(hsub (hq_oo ⟨by linarith, by linarith⟩ : q + s / 2 ∈ K)).2]
    have hη : 0 < min (s / 2) (b - q) := lt_min (by linarith) (by linarith)
    have hmem : q + min (s / 2) (b - q) ∈ Rset :=
      ⟨⟨by linarith, by linarith [min_le_right (s / 2) (b - q)]⟩, fun t ⟨ht1, ht2⟩ ↦ by
        rcases lt_trichotomy t q with htq | rfl | hqt
        · exact hpq_sub ⟨hp_lt_x.trans ht1, htq⟩
        · exact interior_subset hq_int
        · exact hq_oo ⟨by linarith, by linarith [min_le_left (s / 2) (b - q)]⟩⟩
    linarith [le_csSup hR_bdd hmem]
  exact ⟨(p, q), ⟨hp_lt_x.trans hx_lt_q, hpq_sub, hp_not_int, hq_not_int⟩, hp_lt_x, hx_lt_q⟩

private lemma exists_isGapComp_of_notMem {K : Set ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {x : ℝ} (hx_oo : x ∈ Set.Ioo (sInf K) (sSup K)) (hx_not : x ∉ K) :
    ∃ G : ℝ × ℝ, IsGapComp K G ∧ x ∈ Set.Ioo G.1 G.2 := by
  have ha_mem : sInf K ∈ K := hK_comp.isClosed.csInf_mem hK_ne hK_comp.bddBelow
  have hb_mem : sSup K ∈ K := hK_comp.isClosed.csSup_mem hK_ne hK_comp.bddAbove
  let Lset : Set ℝ := K ∩ Set.Iic x
  let Rset : Set ℝ := K ∩ Set.Ici x
  have hL_bdd : BddAbove Lset := ⟨x, fun _ hy ↦ hy.2⟩
  have hR_bdd : BddBelow Rset := ⟨x, fun _ hz ↦ hz.2⟩
  obtain ⟨hcK, hcx⟩ := (hK_comp.isClosed.inter isClosed_Iic).csSup_mem
    ⟨sInf K, ha_mem, hx_oo.1.le⟩ hL_bdd
  obtain ⟨hdK, hxd⟩ := (hK_comp.isClosed.inter isClosed_Ici).csInf_mem
    ⟨sSup K, hb_mem, hx_oo.2.le⟩ hR_bdd
  have hcx_lt : sSup Lset < x := lt_of_le_of_ne hcx fun h ↦ hx_not (h ▸ hcK)
  have hxd_lt : x < sInf Rset := lt_of_le_of_ne hxd fun h ↦ hx_not (h.symm ▸ hdK)
  refine ⟨(sSup Lset, sInf Rset), ⟨hcx_lt.trans hxd_lt, hcK, hdK, ?_⟩, hcx_lt, hxd_lt⟩
  rw [Set.disjoint_left]
  intro t ⟨htc, htd⟩ htK
  rcases le_total t x with htx | hxt
  · linarith [le_csSup hL_bdd (⟨htK, htx⟩ : t ∈ Lset)]
  · linarith [csInf_le hR_bdd (⟨htK, hxt⟩ : t ∈ Rset)]

private lemma exists_comp_inter_Ioo {K : Set ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {u v : ℝ} (huv : u < v) (hu : sInf K ≤ u) (hv : v ≤ sSup K) :
    ∃ A : Comp K, (Set.Ioo u v ∩ Set.Ioo A.val.2.1 A.val.2.2).Nonempty := by
  by_cases hoo : Set.Ioo u v ⊆ K
  · have hm_uv : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
    obtain ⟨I, hI, hmI⟩ := exists_isIntComp_of_mem_interior hK_comp
      (interior_maximal hoo isOpen_Ioo hm_uv)
    exact ⟨⟨(true, I), hI⟩, (u + v) / 2, hm_uv, hmI⟩
  · obtain ⟨w, hw_uv, hw_not⟩ := Set.not_subset.mp hoo
    obtain ⟨G, hG, hwG⟩ := exists_isGapComp_of_notMem hK_comp hK_ne
      ⟨hu.trans_lt hw_uv.1, hw_uv.2.trans_le hv⟩ hw_not
    exact ⟨⟨(false, G), hG⟩, w, hw_uv, hwG⟩

private lemma comp_endpoints_mem_K {K : Set ℝ} (hK_closed : IsClosed K) (A : Comp K) :
    A.val.2.1 ∈ K ∧ A.val.2.2 ∈ K := by
  rcases A with ⟨⟨col, l, r⟩, hA⟩
  cases col
  · exact ⟨hA.2.1, hA.2.2.1⟩
  · have hsub : Set.Icc l r ⊆ K :=
      closure_Ioo hA.1.ne ▸ hK_closed.closure_subset_iff.mpr hA.2.1
    exact ⟨hsub ⟨le_rfl, hA.1.le⟩, hsub ⟨hA.1.le, le_rfl⟩⟩

private lemma comp_lt_self {K : Set ℝ} (A : Comp K) : A.val.2.1 < A.val.2.2 := by
  rcases A with ⟨⟨col, l, r⟩, hA⟩
  cases col <;> exact hA.1

private lemma comp_endpoints_notMem_interior {K : Set ℝ} (A : Comp K) :
    A.val.2.1 ∉ interior K ∧ A.val.2.2 ∉ interior K := by
  rcases A with ⟨⟨col, l, r⟩, hA⟩
  cases col
  · have hdisj : Disjoint (Set.Ioo l r) K := hA.2.2.2
    have hlt : l < r := hA.1
    refine ⟨fun hl ↦ ?_, fun hr ↦ ?_⟩
    · obtain ⟨s, hs, hbs⟩ := exists_Ioo_subset_of_mem_interior hl
      have hp : 0 < min (s / 2) ((r - l) / 2) := lt_min (by linarith) (by linarith)
      have hy1 : l + min (s / 2) ((r - l) / 2) ∈ Set.Ioo l r :=
        ⟨by linarith, by linarith [min_le_right (s / 2) ((r - l) / 2)]⟩
      have hy2 : l + min (s / 2) ((r - l) / 2) ∈ K :=
        hbs ⟨by linarith, by linarith [min_le_left (s / 2) ((r - l) / 2)]⟩
      exact Set.disjoint_left.mp hdisj hy1 hy2
    · obtain ⟨s, hs, hbs⟩ := exists_Ioo_subset_of_mem_interior hr
      have hp : 0 < min (s / 2) ((r - l) / 2) := lt_min (by linarith) (by linarith)
      have hy1 : r - min (s / 2) ((r - l) / 2) ∈ Set.Ioo l r :=
        ⟨by linarith [min_le_right (s / 2) ((r - l) / 2)], by linarith⟩
      have hy2 : r - min (s / 2) ((r - l) / 2) ∈ K :=
        hbs ⟨by linarith [min_le_left (s / 2) ((r - l) / 2)], by linarith⟩
      exact Set.disjoint_left.mp hdisj hy1 hy2
  · exact ⟨hA.2.2.1, hA.2.2.2⟩

private lemma comp_strict_bounds {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_reg : closure (interior K) = K)
    (hK_end : ∀ δ > 0, ¬ Set.Icc (sInf K) (sInf K + δ) ⊆ K ∧
      ¬ Set.Icc (sSup K - δ) (sSup K) ⊆ K)
    (A : Comp K) :
    sInf K < A.val.2.1 ∧ A.val.2.2 < sSup K := by
  obtain ⟨hAl_K, hAr_K⟩ := comp_endpoints_mem_K hK_comp.isClosed A
  have hal_le : sInf K ≤ A.val.2.1 := csInf_le hK_comp.bddBelow hAl_K
  have har_le : A.val.2.2 ≤ sSup K := le_csSup hK_comp.bddAbove hAr_K
  have hlt := comp_lt_self A
  have hint_sub_oo : interior K ⊆ Set.Ioo (sInf K) (sSup K) := fun z hz ↦ by
    obtain ⟨s, hs, hbs⟩ := exists_Ioo_subset_of_mem_interior hz
    exact ⟨(csInf_le hK_comp.bddBelow (hbs ⟨by linarith, by linarith⟩ : z - s / 2 ∈ K)).trans_lt
      (by linarith),
      (by linarith : z < z + s / 2).trans_le
        (le_csSup hK_comp.bddAbove (hbs ⟨by linarith, by linarith⟩ : z + s / 2 ∈ K))⟩
  rcases A with ⟨⟨col, l, r⟩, hA⟩
  cases col
  · refine ⟨lt_of_le_of_ne hal_le fun heq ↦ ?_, lt_of_le_of_ne har_le fun heq ↦ ?_⟩
    · have ha_mem : sInf K ∈ closure (interior K) :=
        hK_reg.symm ▸ hK_comp.isClosed.csInf_mem hK_ne hK_comp.bddBelow
      obtain ⟨z, hzr, hz_int⟩ := mem_closure_iff.mp ha_mem (Set.Iio r) isOpen_Iio (heq ▸ hlt)
      exact Set.disjoint_left.mp hA.2.2.2 ⟨heq ▸ (hint_sub_oo hz_int).1, hzr⟩
        (interior_subset hz_int)
    · have hb_mem : sSup K ∈ closure (interior K) :=
        hK_reg.symm ▸ hK_comp.isClosed.csSup_mem hK_ne hK_comp.bddAbove
      obtain ⟨z, hzl, hz_int⟩ := mem_closure_iff.mp hb_mem (Set.Ioi l) isOpen_Ioi (heq ▸ hlt)
      exact Set.disjoint_left.mp hA.2.2.2 ⟨hzl, heq.symm ▸ (hint_sub_oo hz_int).2⟩
        (interior_subset hz_int)
  · have hIcc : Set.Icc l r ⊆ K :=
      closure_Ioo hA.1.ne ▸ hK_comp.isClosed.closure_subset_iff.mpr hA.2.1
    refine ⟨lt_of_le_of_ne hal_le fun heq ↦ ?_, lt_of_le_of_ne har_le fun heq ↦ ?_⟩
    · refine (hK_end (r - sInf K) (by linarith)).1 ?_
      rw [show sInf K + (r - sInf K) = r by ring, heq]; exact hIcc
    · refine (hK_end (sSup K - l) (by linarith)).2 ?_
      rw [show sSup K - (sSup K - l) = l by ring, ← heq]; exact hIcc

private lemma comp_disjoint_closures {K : Set ℝ}
    (hK_closed : IsClosed K) (hK_reg : closure (interior K) = K)
    (hK_gap : ∀ c d : ℝ, c ∈ K → d ∈ K → c < d → Disjoint (Set.Ioo c d) K →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ K ∧ ¬ Set.Icc d (d + δ) ⊆ K)
    {A B : Comp K} (hne : A ≠ B) :
    A.val.2.2 < B.val.2.1 ∨ B.val.2.2 < A.val.2.1 := by
  have hdisj_oo : Disjoint (Set.Ioo A.val.2.1 A.val.2.2) (Set.Ioo B.val.2.1 B.val.2.2) := by
    by_contra hnot_disj
    obtain ⟨x, hxA, hxB⟩ := Set.not_disjoint_iff.mp hnot_disj
    rcases A with ⟨⟨cA, lA, rA⟩, hA⟩
    rcases B with ⟨⟨cB, lB, rB⟩, hB⟩
    dsimp only at hxA hxB hA hB
    cases cA <;> cases cB
    · dsimp only [IsGapComp] at hA hB
      have hl_eq : lA = lB := by
        rcases lt_trichotomy lA lB with hlt | rfl | hgt
        · exact absurd hB.2.1 (Set.disjoint_left.mp hA.2.2.2 ⟨hlt, by linarith [hxA.2, hxB.1]⟩)
        · rfl
        · exact absurd hA.2.1 (Set.disjoint_left.mp hB.2.2.2 ⟨hgt, by linarith [hxB.2, hxA.1]⟩)
      have hr_eq : rA = rB := by
        rcases lt_trichotomy rA rB with hlt | rfl | hgt
        · exact absurd hA.2.2.1
            (Set.disjoint_left.mp hB.2.2.2 ⟨by linarith [hxA.2, hxB.1], hlt⟩)
        · rfl
        · exact absurd hB.2.2.1
            (Set.disjoint_left.mp hA.2.2.2 ⟨by linarith [hxB.2, hxA.1], hgt⟩)
      exact hne (Subtype.ext (by simp [hl_eq, hr_eq]))
    · exact Set.disjoint_left.mp hA.2.2.2 hxA (hB.2.1 hxB)
    · exact Set.disjoint_left.mp hB.2.2.2 hxB (hA.2.1 hxA)
    · dsimp only [IsIntComp] at hA hB
      have hl_eq : lA = lB := by
        rcases lt_trichotomy lA lB with hlt | rfl | hgt
        · exact absurd (interior_maximal hA.2.1 isOpen_Ioo ⟨hlt, by linarith [hxA.2, hxB.1]⟩)
            hB.2.2.1
        · rfl
        · exact absurd (interior_maximal hB.2.1 isOpen_Ioo ⟨hgt, by linarith [hxB.2, hxA.1]⟩)
            hA.2.2.1
      have hr_eq : rA = rB := by
        rcases lt_trichotomy rA rB with hlt | rfl | hgt
        · exact absurd (interior_maximal hB.2.1 isOpen_Ioo ⟨by linarith [hxA.2, hxB.1], hlt⟩)
            hA.2.2.2
        · rfl
        · exact absurd (interior_maximal hA.2.1 isOpen_Ioo ⟨by linarith [hxB.2, hxA.1], hgt⟩)
            hB.2.2.2
      exact hne (Subtype.ext (by simp [hl_eq, hr_eq]))
  have hltA := comp_lt_self A
  have hltB := comp_lt_self B
  have hle_or : A.val.2.2 ≤ B.val.2.1 ∨ B.val.2.2 ≤ A.val.2.1 := by
    by_contra hboth
    push Not at hboth
    set L := max A.val.2.1 B.val.2.1
    set R := min A.val.2.2 B.val.2.2
    have hLR : L < R := by simp [L, R, lt_min_iff, max_lt_iff, hltA, hltB, hboth.1, hboth.2]
    have hmA : (L + R) / 2 ∈ Set.Ioo A.val.2.1 A.val.2.2 :=
      ⟨(le_max_left A.val.2.1 B.val.2.1).trans_lt (by linarith),
        (by linarith : (L + R) / 2 < R).trans_le (min_le_left A.val.2.2 B.val.2.2)⟩
    have hmB : (L + R) / 2 ∈ Set.Ioo B.val.2.1 B.val.2.2 :=
      ⟨(le_max_right A.val.2.1 B.val.2.1).trans_lt (by linarith),
        (by linarith : (L + R) / 2 < R).trans_le (min_le_right A.val.2.2 B.val.2.2)⟩
    exact Set.disjoint_left.mp hdisj_oo hmA hmB
  have hno_touch {X Y : Comp K} (heq : X.val.2.2 = Y.val.2.1) : False := by
    rcases X with ⟨⟨cX, lX, rX⟩, hX⟩
    rcases Y with ⟨⟨cY, lY, rY⟩, hY⟩
    dsimp only at heq hX hY
    cases cX <;> cases cY
    · have hm_cl : rX ∈ closure (interior K) := hK_reg.symm ▸ hX.2.2.1
      obtain ⟨z, hz_oo, hz_int⟩ := mem_closure_iff.mp hm_cl (Set.Ioo lX rY) isOpen_Ioo
        ⟨hX.1, heq ▸ hY.1⟩
      rcases lt_trichotomy z rX with hzl | hzeq | hzr
      · exact Set.disjoint_left.mp hX.2.2.2 ⟨hz_oo.1, hzl⟩ (interior_subset hz_int)
      · exact (comp_endpoints_notMem_interior ⟨(false, lX, rX), hX⟩).2 (hzeq ▸ hz_int)
      · exact Set.disjoint_left.mp hY.2.2.2 ⟨heq ▸ hzr, hz_oo.2⟩ (interior_subset hz_int)
    · have hsubY : Set.Icc lY rY ⊆ K :=
        closure_Ioo hY.1.ne ▸ hK_closed.closure_subset_iff.mpr hY.2.1
      refine (hK_gap lX rX hX.2.1 hX.2.2.1 hX.1 hX.2.2.2 (rY - rX) (by linarith [hY.1])).2 ?_
      rw [show rX + (rY - rX) = rY by ring, heq]; exact hsubY
    · have hsubX : Set.Icc lX rX ⊆ K :=
        closure_Ioo hX.1.ne ▸ hK_closed.closure_subset_iff.mpr hX.2.1
      refine (hK_gap lY rY hY.2.1 hY.2.2.1 hY.1 hY.2.2.2 (lY - lX) (by linarith [hX.1])).1 ?_
      rw [show lY - (lY - lX) = lX by ring, ← heq]; exact hsubX
    · have hmid_K : rX ∈ K := (comp_endpoints_mem_K hK_closed ⟨(true, lX, rX), hX⟩).2
      have hunion_K : Set.Ioo lX rY ⊆ K := fun z ⟨hz1, hz2⟩ ↦ by
        rcases lt_trichotomy z rX with hzl | hzeq | hzr
        · exact hX.2.1 ⟨hz1, hzl⟩
        · exact hzeq ▸ hmid_K
        · exact hY.2.1 ⟨heq ▸ hzr, hz2⟩
      exact hX.2.2.2 (interior_maximal hunion_K isOpen_Ioo ⟨hX.1, heq ▸ hY.1⟩)
  exact hle_or.imp (fun h ↦ lt_of_le_of_ne h hno_touch) (fun h ↦ lt_of_le_of_ne h hno_touch)

private lemma exists_both_colors_in_Ioo {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_reg : closure (interior K) = K)
    {u v : ℝ} (hu_lb : sInf K ≤ u) (hv_ub : v ≤ sSup K)
    (hu_K : u ∈ K) (hv_K : v ∈ K) (hu_not_int : u ∉ interior K)
    (hnot_sub : ¬ Set.Icc u v ⊆ K)
    (hu_ne : ∀ C : Comp K, C.val.2.1 ≠ u) (hv_ne : ∀ C : Comp K, C.val.2.2 ≠ v)
    (col : Bool) :
    ∃ C : Comp K, C.val.1 = col ∧ u < C.val.2.1 ∧ C.val.2.2 < v := by
  have hnot_oo : ¬ Set.Ioo u v ⊆ K := fun hoo ↦ hnot_sub fun z ⟨hz1, hz2⟩ ↦ by
    rcases eq_or_lt_of_le hz1 with rfl | h1
    · exact hu_K
    · rcases eq_or_lt_of_le hz2 with rfl | h2
      · exact hv_K
      · exact hoo ⟨h1, h2⟩
  obtain ⟨x, hx_uv, hx_notK⟩ := Set.not_subset.mp hnot_oo
  obtain ⟨G, hG, hxG⟩ := exists_isGapComp_of_notMem hK_comp hK_ne
    ⟨hu_lb.trans_lt hx_uv.1, hx_uv.2.trans_le hv_ub⟩ hx_notK
  let Gc : Comp K := ⟨(false, G), hG⟩
  have hu_le_G : u ≤ G.1 := by
    by_contra hlt; exact Set.disjoint_left.mp hG.2.2.2 ⟨not_le.mp hlt, hx_uv.1.trans hxG.2⟩ hu_K
  have hG_le_v : G.2 ≤ v := by
    by_contra hgt; exact Set.disjoint_left.mp hG.2.2.2 ⟨hxG.1.trans hx_uv.2, not_le.mp hgt⟩ hv_K
  have hu_lt_G : u < G.1 := lt_of_le_of_ne hu_le_G (hu_ne Gc).symm
  have hG_lt_v : G.2 < v := lt_of_le_of_ne hG_le_v (hv_ne Gc)
  cases col
  · exact ⟨Gc, rfl, hu_lt_G, hG_lt_v⟩
  · obtain ⟨y, hy_oo, hy_int⟩ := mem_closure_iff.mp (hK_reg.symm ▸ hG.2.1)
      (Set.Ioo u G.2) isOpen_Ioo ⟨hu_lt_G, hG.1⟩
    obtain ⟨I, hI, hyI⟩ := exists_isIntComp_of_mem_interior hK_comp hy_int
    let Ic : Comp K := ⟨(true, I), hI⟩
    have hu_le_I : u ≤ I.1 := by
      by_contra hlt
      exact hu_not_int (interior_maximal hI.2.1 isOpen_Ioo ⟨not_le.mp hlt, hy_oo.1.trans hyI.2⟩)
    have hI_le_G1 : I.2 ≤ G.1 := by
      by_contra hgt
      have hy_lt_G1 : y < G.1 := by
        rcases lt_trichotomy y G.1 with hlt | rfl | hgt'
        · exact hlt
        · exact absurd hy_int (comp_endpoints_notMem_interior Gc).1
        · exact absurd (interior_subset hy_int) (Set.disjoint_left.mp hG.2.2.2 ⟨hgt', hy_oo.2⟩)
      exact (comp_endpoints_notMem_interior Gc).1
        (interior_maximal hI.2.1 isOpen_Ioo ⟨hyI.1.trans hy_lt_G1, not_le.mp hgt⟩)
    exact ⟨Ic, rfl, lt_of_le_of_ne hu_le_I (hu_ne Ic).symm,
      (hI_le_G1.trans_lt hG.1).trans hG_lt_v⟩

private lemma comp_density_suite {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_reg : closure (interior K) = K) (hK_int : (interior K).Nonempty)
    (hK_gap : ∀ c d : ℝ, c ∈ K → d ∈ K → c < d → Disjoint (Set.Ioo c d) K →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ K ∧ ¬ Set.Icc d (d + δ) ⊆ K)
    (hK_end : ∀ δ > 0, ¬ Set.Icc (sInf K) (sInf K + δ) ⊆ K ∧
      ¬ Set.Icc (sSup K - δ) (sSup K) ⊆ K) :
    (∀ col : Bool, ∃ C : Comp K, C.val.1 = col) ∧
    (∀ (B : Comp K) (col : Bool), ∃ C : Comp K, C.val.2.1 < B.val.2.1 ∧ C.val.1 = col) ∧
    (∀ (A : Comp K) (col : Bool), ∃ C : Comp K, A.val.2.1 < C.val.2.1 ∧ C.val.1 = col) ∧
    (∀ {A B : Comp K}, A.val.2.1 < B.val.2.1 → ∀ col : Bool,
      ∃ C : Comp K, A.val.2.1 < C.val.2.1 ∧ C.val.2.1 < B.val.2.1 ∧ C.val.1 = col) := by
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨I₀, hI₀, _⟩ := exists_isIntComp_of_mem_interior hK_comp hx₀
  have hbounds₀ := comp_strict_bounds hK_comp hK_ne hK_reg hK_end ⟨(true, I₀), hI₀⟩
  have hab : sInf K < sSup K := (hbounds₀.1.trans hI₀.1).trans hbounds₀.2
  have ha_K : sInf K ∈ K := hK_comp.isClosed.csInf_mem hK_ne hK_comp.bddBelow
  have hb_K : sSup K ∈ K := hK_comp.isClosed.csSup_mem hK_ne hK_comp.bddAbove
  have ha_not_int : sInf K ∉ interior K := fun h ↦ by
    obtain ⟨s, hs, hbs⟩ := exists_Ioo_subset_of_mem_interior h
    linarith [csInf_le hK_comp.bddBelow (hbs ⟨by linarith, by linarith⟩ : sInf K - s / 2 ∈ K)]
  have hne_inf (C : Comp K) : C.val.2.1 ≠ sInf K :=
    (comp_strict_bounds hK_comp hK_ne hK_reg hK_end C).1.ne'
  have hne_sup (C : Comp K) : C.val.2.2 ≠ sSup K :=
    (comp_strict_bounds hK_comp hK_ne hK_reg hK_end C).2.ne
  have hne_right (A C : Comp K) : C.val.2.1 ≠ A.val.2.2 := fun hEq ↦ by
    by_cases hCA : C = A
    · exact (comp_lt_self A).ne (hCA ▸ hEq)
    · rcases comp_disjoint_closures hK_comp.isClosed hK_reg hK_gap hCA with h1 | h2
      · linarith [comp_lt_self C, comp_lt_self A]
      · exact h2.ne' hEq
  have hne_left (B C : Comp K) : C.val.2.2 ≠ B.val.2.1 := fun hEq ↦ by
    by_cases hCB : C = B
    · exact (comp_lt_self B).ne' (hCB ▸ hEq)
    · rcases comp_disjoint_closures hK_comp.isClosed hK_reg hK_gap hCB with h1 | h2
      · exact h1.ne hEq
      · linarith [comp_lt_self C, comp_lt_self B]
  have hnot_right_Icc (A : Comp K) {v : ℝ} (hAv : A.val.2.2 < v) : ¬ Set.Icc A.val.2.2 v ⊆ K := by
    rcases A with ⟨⟨cA, lA, rA⟩, hA⟩
    dsimp only at hAv
    cases cA
    · have he := (hK_gap lA rA hA.2.1 hA.2.2.1 hA.1 hA.2.2.2 (v - rA) (by linarith)).2
      rwa [show rA + (v - rA) = v by ring] at he
    · intro hsub
      have hunion : Set.Ioo lA v ⊆ K := fun z ⟨hz1, hz2⟩ ↦
        if hzr : z < rA then hA.2.1 ⟨hz1, hzr⟩ else hsub ⟨not_lt.mp hzr, hz2.le⟩
      exact hA.2.2.2 (interior_maximal hunion isOpen_Ioo ⟨hA.1, hAv⟩)
  refine ⟨fun col ↦ ?_, fun B col ↦ ?_, fun A col ↦ ?_, fun {A B} hAB col ↦ ?_⟩
  · obtain ⟨C, hcol, _, _⟩ := exists_both_colors_in_Ioo hK_comp hK_ne hK_reg le_rfl le_rfl
      ha_K hb_K ha_not_int
      (by
        have he := (hK_end (sSup K - sInf K) (by linarith)).1
        rwa [show sInf K + (sSup K - sInf K) = sSup K by ring] at he)
      hne_inf hne_sup col
    exact ⟨C, hcol⟩
  · have hB_bounds := comp_strict_bounds hK_comp hK_ne hK_reg hK_end B
    obtain ⟨C, hcol, _, hCr⟩ := exists_both_colors_in_Ioo hK_comp hK_ne hK_reg
      le_rfl ((comp_lt_self B).le.trans hB_bounds.2.le) ha_K
      (comp_endpoints_mem_K hK_comp.isClosed B).1 ha_not_int
      (by
        have he := (hK_end (B.val.2.1 - sInf K) (by linarith [hB_bounds.1])).1
        rwa [show sInf K + (B.val.2.1 - sInf K) = B.val.2.1 by ring] at he)
      hne_inf (hne_left B) col
    exact ⟨C, (comp_lt_self C).trans hCr, hcol⟩
  · have hA_bounds := comp_strict_bounds hK_comp hK_ne hK_reg hK_end A
    obtain ⟨C, hcol, hCl, _⟩ := exists_both_colors_in_Ioo hK_comp hK_ne hK_reg
      (hA_bounds.1.le.trans (comp_lt_self A).le) le_rfl
      (comp_endpoints_mem_K hK_comp.isClosed A).2 hb_K
      (comp_endpoints_notMem_interior A).2 (hnot_right_Icc A hA_bounds.2)
      (hne_right A) hne_sup col
    exact ⟨C, (comp_lt_self A).trans hCl, hcol⟩
  · have hne : A ≠ B := fun h ↦ hAB.ne (congrArg (fun X : Comp K ↦ X.val.2.1) h)
    have hAr_lt_Bl : A.val.2.2 < B.val.2.1 :=
      (comp_disjoint_closures hK_comp.isClosed hK_reg hK_gap hne).resolve_right
        fun h2 ↦ by linarith [comp_lt_self B]
    have hA_bounds := comp_strict_bounds hK_comp hK_ne hK_reg hK_end A
    have hB_bounds := comp_strict_bounds hK_comp hK_ne hK_reg hK_end B
    obtain ⟨C, hcol, hCl, hCr⟩ := exists_both_colors_in_Ioo hK_comp hK_ne hK_reg
      (hA_bounds.1.le.trans (comp_lt_self A).le) ((comp_lt_self B).le.trans hB_bounds.2.le)
      (comp_endpoints_mem_K hK_comp.isClosed A).2 (comp_endpoints_mem_K hK_comp.isClosed B).1
      (comp_endpoints_notMem_interior A).2 (hnot_right_Icc A hAr_lt_Bl)
      (hne_right A) (hne_left B) col
    exact ⟨C, (comp_lt_self A).trans hCl, (comp_lt_self C).trans hCr, hcol⟩

private lemma hinj_comp_left {K : Set ℝ} (hK_closed : IsClosed K)
    (hK_reg : closure (interior K) = K)
    (hK_gap : ∀ c d : ℝ, c ∈ K → d ∈ K → c < d → Disjoint (Set.Ioo c d) K →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ K ∧ ¬ Set.Icc d (d + δ) ⊆ K) :
    Injective (fun A : Comp K ↦ A.val.2.1) := by
  intro A B hEq
  by_contra hne
  rcases comp_disjoint_closures hK_closed hK_reg hK_gap hne with h1 | h2
  · linarith [comp_lt_self A]
  · linarith [comp_lt_self B]

private lemma countable_comp {K : Set ℝ} (hK_closed : IsClosed K)
    (hK_reg : closure (interior K) = K)
    (hK_gap : ∀ c d : ℝ, c ∈ K → d ∈ K → c < d → Disjoint (Set.Ioo c d) K →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ K ∧ ¬ Set.Icc d (d + δ) ⊆ K) :
    Countable (Comp K) := by
  let ratPick : Comp K → ℚ := fun A ↦ (exists_rat_btwn (comp_lt_self A)).choose
  have hrat_spec (A : Comp K) : (ratPick A : ℝ) ∈ Set.Ioo A.val.2.1 A.val.2.2 :=
    (exists_rat_btwn (comp_lt_self A)).choose_spec
  refine Function.Injective.countable (f := ratPick) fun A B hEq ↦ ?_
  by_contra hne
  have hEqR : ((ratPick A : ℚ) : ℝ) = ((ratPick B : ℚ) : ℝ) := congrArg Rat.cast hEq
  rcases comp_disjoint_closures hK_closed hK_reg hK_gap hne with h1 | h2
  · linarith [(hrat_spec A).2, (hrat_spec B).1]
  · linarith [(hrat_spec B).2, (hrat_spec A).1]

/-- **Nymann–Sáenz Order-Extension Homeomorphism**: under the intrinsic M-Cantorval hypotheses on
`K ⊆ ℝ`, there exists a strictly increasing homeomorphism
`H : ↥(Set.Icc (sInf K) (sSup K)) ≃ₜ ↥(Set.Icc (0 : ℝ) 1)` mapping `K` bijectively onto
`modelCantorval`. -/
theorem exists_strictMono_homeomorph_Icc_modelCantorval {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_reg : closure (interior K) = K) (hK_int : (interior K).Nonempty)
    (hK_gap : ∀ c d : ℝ, c ∈ K → d ∈ K → c < d → Disjoint (Set.Ioo c d) K →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ K ∧ ¬ Set.Icc d (d + δ) ⊆ K)
    (hK_end : ∀ δ > 0, ¬ Set.Icc (sInf K) (sInf K + δ) ⊆ K ∧
      ¬ Set.Icc (sSup K - δ) (sSup K) ⊆ K) :
    ∃ H : ↥(Set.Icc (sInf K) (sSup K)) ≃ₜ ↥(Set.Icc (0 : ℝ) 1),
      StrictMono H ∧ ∀ x : ↥(Set.Icc (sInf K) (sSup K)),
        (x : ℝ) ∈ K ↔ (H x : ℝ) ∈ modelCantorval := by
  classical
  have hM_gap : ∀ c d : ℝ, c ∈ modelCantorval → d ∈ modelCantorval → c < d →
      Disjoint (Set.Ioo c d) modelCantorval →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ modelCantorval ∧ ¬ Set.Icc d (d + δ) ⊆ modelCantorval :=
    fun _ _ hc hd hcd hdisj _ hδ ↦ modelCantorval_gap_endpoints hc hd hcd hdisj hδ
  have hM_end : ∀ δ > 0, ¬ Set.Icc (sInf modelCantorval) (sInf modelCantorval + δ) ⊆
      modelCantorval ∧ ¬ Set.Icc (sSup modelCantorval - δ) (sSup modelCantorval) ⊆
      modelCantorval :=
    fun _ hδ ↦ modelCantorval_outer_endpoints hδ
  let _ : LinearOrder (Comp K) :=
    LinearOrder.lift' (fun A : Comp K ↦ A.val.2.1) (hinj_comp_left hK_comp.isClosed hK_reg hK_gap)
  let _ : LinearOrder (Comp modelCantorval) :=
    LinearOrder.lift' (fun B : Comp modelCantorval ↦ B.val.2.1)
      (hinj_comp_left isClosed_modelCantorval closure_interior_modelCantorval hM_gap)
  have _ : Countable (Comp K) := countable_comp hK_comp.isClosed hK_reg hK_gap
  have _ : Countable (Comp modelCantorval) :=
    countable_comp isClosed_modelCantorval closure_interior_modelCantorval hM_gap
  obtain ⟨hK_ex, hK_lt, hK_gt, hK_btwn⟩ :=
    comp_density_suite hK_comp hK_ne hK_reg hK_int hK_gap hK_end
  obtain ⟨hM_ex, hM_lt, hM_gt, hM_btwn⟩ :=
    comp_density_suite isCompact_modelCantorval nonempty_modelCantorval
      closure_interior_modelCantorval nonempty_interior_modelCantorval hM_gap hM_end
  have : Nonempty (Comp K) := ⟨(hK_ex true).choose⟩
  have : Nonempty (Comp modelCantorval) := ⟨(hM_ex true).choose⟩
  obtain ⟨Φ, hΦ_col⟩ := exists_colored_orderIso (cα := fun A : Comp K ↦ A.val.1)
    (cβ := fun B : Comp modelCantorval ↦ B.val.1)
    hK_ex hK_lt hK_gt (fun h col ↦ hK_btwn h col)
    hM_ex hM_lt hM_gt (fun h col ↦ hM_btwn h col)
  have hlt_K_iff {A B : Comp K} : A < B ↔ A.val.2.2 < B.val.2.1 :=
    ⟨fun hlt ↦ (comp_disjoint_closures hK_comp.isClosed hK_reg hK_gap hlt.ne).resolve_right
      fun h2 ↦ by change A.val.2.1 < B.val.2.1 at hlt; linarith [comp_lt_self B],
      fun h ↦ by change A.val.2.1 < B.val.2.1; linarith [comp_lt_self A]⟩
  have hlt_M_iff {A B : Comp modelCantorval} : A < B ↔ A.val.2.2 < B.val.2.1 :=
    ⟨fun hlt ↦ (comp_disjoint_closures isClosed_modelCantorval closure_interior_modelCantorval
      hM_gap hlt.ne).resolve_right
      fun h2 ↦ by change A.val.2.1 < B.val.2.1 at hlt; linarith [comp_lt_self B],
      fun h ↦ by change A.val.2.1 < B.val.2.1; linarith [comp_lt_self A]⟩
  set a := sInf K
  set b := sSup K
  have hab : a < b := by
    obtain ⟨C, _⟩ := hK_ex true
    have hbC := comp_strict_bounds hK_comp hK_ne hK_reg hK_end C
    exact (hbC.1.trans (comp_lt_self C)).trans hbC.2
  let aff (A : Comp K) (y : ℝ) : ℝ :=
    (Φ A).val.2.1 + ((Φ A).val.2.2 - (Φ A).val.2.1) * (y - A.val.2.1) / (A.val.2.2 - A.val.2.1)
  have haff_left (A : Comp K) : aff A A.val.2.1 = (Φ A).val.2.1 := by simp [aff]
  have haff_right (A : Comp K) : aff A A.val.2.2 = (Φ A).val.2.2 := by
    have hpos : A.val.2.2 - A.val.2.1 ≠ 0 := sub_ne_zero.mpr (comp_lt_self A).ne'
    simp only [aff]; field_simp [hpos]; ring
  have haff_strictMono (A : Comp K) : StrictMono (aff A) := fun y₁ y₂ hy ↦ by
    simp only [aff]
    have hposA : 0 < A.val.2.2 - A.val.2.1 := sub_pos.mpr (comp_lt_self A)
    have hposB : 0 < (Φ A).val.2.2 - (Φ A).val.2.1 := sub_pos.mpr (comp_lt_self (Φ A))
    have hd : ((Φ A).val.2.2 - (Φ A).val.2.1) * (y₁ - A.val.2.1) / (A.val.2.2 - A.val.2.1) <
        ((Φ A).val.2.2 - (Φ A).val.2.1) * (y₂ - A.val.2.1) / (A.val.2.2 - A.val.2.1) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hposB) hposA
    linarith
  have hM_bounds (B : Comp modelCantorval) : 0 < B.val.2.1 ∧ B.val.2.2 < 1 := by
    have hbB := comp_strict_bounds isCompact_modelCantorval nonempty_modelCantorval
      closure_interior_modelCantorval hM_end B
    rwa [csInf_modelCantorval, csSup_modelCantorval] at hbB
  let Sset (x : ℝ) : Set ℝ :=
    {0} ∪ {z : ℝ | ∃ A : Comp K, ∃ y ∈ Set.Icc A.val.2.1 A.val.2.2, y ≤ x ∧ z = aff A y}
  have hS_ne (x : ℝ) : (Sset x).Nonempty := ⟨0, Or.inl rfl⟩
  have hS_le_one {x z : ℝ} (hz : z ∈ Sset x) : z ≤ 1 := by
    rcases hz with rfl | ⟨A, y, hy, _, rfl⟩
    · norm_num
    · exact ((haff_strictMono A).monotone hy.2).trans
        ((haff_right A).le.trans (hM_bounds (Φ A)).2.le)
  have hS_bdd (x : ℝ) : BddAbove (Sset x) := ⟨1, fun _ hz ↦ hS_le_one hz⟩
  let h (x : ℝ) : ℝ := sSup (Sset x)
  have hh_nonneg (x : ℝ) : 0 ≤ h x := le_csSup (hS_bdd x) (Or.inl rfl)
  have hh_le_one (x : ℝ) : h x ≤ 1 := csSup_le (hS_ne x) fun _ hz ↦ hS_le_one hz
  have hh_mono : Monotone h := fun x₁ x₂ hx ↦
    csSup_le_csSup (hS_bdd x₂) (hS_ne x₁) fun z hz ↦ by
      rcases hz with rfl | ⟨A, y, hy, hyx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨A, y, hy, hyx.trans hx, rfl⟩
  have hh_on_comp (A : Comp K) {x : ℝ} (hx : x ∈ Set.Icc A.val.2.1 A.val.2.2) :
      h x = aff A x := by
    refine le_antisymm ?_ (le_csSup (hS_bdd x) (Or.inr ⟨A, x, hx, le_rfl, rfl⟩))
    refine csSup_le (hS_ne x) ?_
    rintro z (rfl | ⟨C, y, hy, hyx, rfl⟩)
    · exact (hM_bounds (Φ A)).1.le.trans ((haff_left A).symm.le.trans
        ((haff_strictMono A).monotone hx.1))
    · rcases lt_trichotomy C A with hlt | rfl | hgt
      · have hΦ_lt : (Φ C).val.2.2 < (Φ A).val.2.1 := hlt_M_iff.mp (Φ.lt_iff_lt.mpr hlt)
        have h1 : aff C y ≤ (Φ C).val.2.2 :=
          (haff_right C).symm ▸ (haff_strictMono C).monotone hy.2
        have h2 : (Φ A).val.2.1 ≤ aff A x :=
          (haff_left A).symm ▸ (haff_strictMono A).monotone hx.1
        linarith
      · exact (haff_strictMono C).monotone hyx
      · linarith [hlt_K_iff.mp hgt, hx.2, hy.1]
  have hh_a : h a = 0 :=
    le_antisymm (csSup_le (hS_ne a) fun z hz ↦ by
      rcases hz with rfl | ⟨A, y, hy, hya, rfl⟩
      · exact le_rfl
      · linarith [(comp_strict_bounds hK_comp hK_ne hK_reg hK_end A).1, hy.1]) (hh_nonneg a)
  have hh_b : h b = 1 := by
    refine le_antisymm (hh_le_one b) ?_
    by_contra hlt1
    obtain ⟨B, w, hw_hb, hw_B⟩ := exists_comp_inter_Ioo isCompact_modelCantorval
      nonempty_modelCantorval (not_le.mp hlt1)
      (by rw [csInf_modelCantorval]; exact hh_nonneg b) (by rw [csSup_modelCantorval])
    let A := Φ.symm B
    have hbA := comp_strict_bounds hK_comp hK_ne hK_reg hK_end A
    have hle_hb : B.val.2.2 ≤ h b := by
      have h1 := le_csSup (hS_bdd b)
        (Or.inr ⟨A, A.val.2.2, ⟨(comp_lt_self A).le, le_rfl⟩, hbA.2.le, rfl⟩)
      rwa [haff_right A, Φ.apply_symm_apply B] at h1
    linarith [hw_hb.1, hw_B.2]
  have hh_strict : StrictMonoOn h (Set.Icc a b) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    obtain ⟨A, w, hw_x, hw_A⟩ := exists_comp_inter_Ioo hK_comp hK_ne hlt hx₁.1 hx₂.2
    set L := max x₁ A.val.2.1
    set R := min x₂ A.val.2.2
    have hm1 : L < w := max_lt hw_x.1 hw_A.1
    have hm2 : w < R := lt_min hw_x.2 hw_A.2
    have hy₁_A : (L + w) / 2 ∈ Set.Icc A.val.2.1 A.val.2.2 :=
      ⟨(le_max_right x₁ A.val.2.1).trans (by linarith),
        (by linarith : (L + w) / 2 ≤ w).trans hw_A.2.le⟩
    have hy₂_A : (w + R) / 2 ∈ Set.Icc A.val.2.1 A.val.2.2 :=
      ⟨hw_A.1.le.trans (by linarith),
        (by linarith : (w + R) / 2 ≤ R).trans (min_le_right x₂ A.val.2.2)⟩
    calc
      h x₁ ≤ h ((L + w) / 2) := hh_mono ((le_max_left x₁ A.val.2.1).trans (by linarith))
      _ = aff A ((L + w) / 2) := hh_on_comp A hy₁_A
      _ < aff A ((w + R) / 2) := haff_strictMono A (by linarith)
      _ = h ((w + R) / 2) := (hh_on_comp A hy₂_A).symm
      _ ≤ h x₂ := hh_mono ((by linarith : (w + R) / 2 ≤ R).trans (min_le_left x₂ A.val.2.2))
  have hex_preimage_M (B : Comp modelCantorval) {z : ℝ} (hz : z ∈ Set.Icc B.val.2.1 B.val.2.2) :
      ∃ y ∈ Set.Icc a b, h y = z := by
    let A := Φ.symm B
    let y := A.val.2.1 + (A.val.2.2 - A.val.2.1) * (z - B.val.2.1) / (B.val.2.2 - B.val.2.1)
    have hposB : 0 < B.val.2.2 - B.val.2.1 := sub_pos.mpr (comp_lt_self B)
    have hposA : 0 < A.val.2.2 - A.val.2.1 := sub_pos.mpr (comp_lt_self A)
    have hy_A : y ∈ Set.Icc A.val.2.1 A.val.2.2 := by
      simp only [y]
      refine ⟨by linarith [div_nonneg (mul_nonneg hposA.le (sub_nonneg.mpr hz.1)) hposB.le], ?_⟩
      have hle : (A.val.2.2 - A.val.2.1) * (z - B.val.2.1) / (B.val.2.2 - B.val.2.1) ≤
        A.val.2.2 - A.val.2.1 := by
        rw [div_le_iff₀ hposB]
        exact mul_le_mul_of_nonneg_left (by linarith [hz.2]) hposA.le
      linarith
    have hbA := comp_strict_bounds hK_comp hK_ne hK_reg hK_end A
    refine ⟨y, ⟨hbA.1.le.trans hy_A.1, hy_A.2.trans hbA.2.le⟩, ?_⟩
    rw [hh_on_comp A hy_A]
    have hΦA : Φ A = B := Φ.apply_symm_apply B
    simp only [aff, y, hΦA]
    have hneA : A.val.2.2 - A.val.2.1 ≠ 0 := hposA.ne'
    have hneB : B.val.2.2 - B.val.2.1 ≠ 0 := hposB.ne'
    field_simp [hneA, hneB]; ring
  have hh_cont : ContinuousOn h (Set.Icc a b) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hL_bound : ∃ δL > 0, ∀ t ∈ Set.Icc a b, x - δL < t → t ≤ x → h x - ε < h t := by
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact ⟨1, one_pos, fun t ht _ htx ↦ by rw [le_antisymm htx ht.1]; linarith⟩
      · have hhx_pos : 0 < h x := hh_a ▸ hh_strict ⟨le_rfl, hab.le⟩ hx hax
        obtain ⟨B, z, hz_1, hz_B⟩ := exists_comp_inter_Ioo isCompact_modelCantorval
          nonempty_modelCantorval (max_lt hhx_pos (by linarith) : max 0 (h x - ε) < h x)
          (by rw [csInf_modelCantorval]; exact le_max_left _ _)
          (by rw [csSup_modelCantorval]; exact hh_le_one x)
        obtain ⟨yL, _, hyL_eq⟩ := hex_preimage_M B (Set.Ioo_subset_Icc_self hz_B)
        have hyL_lt_x : yL < x := by
          by_contra hge; linarith [hh_mono (not_lt.mp hge), hz_1.2, hyL_eq]
        exact ⟨x - yL, sub_pos.mpr hyL_lt_x, fun t _ htl _ ↦ by
          linarith [hh_mono (by linarith : yL ≤ t),
            (le_max_right 0 (h x - ε)).trans_lt hz_1.1, hyL_eq]⟩
    have hR_bound : ∃ δR > 0, ∀ t ∈ Set.Icc a b, x ≤ t → t < x + δR → h t < h x + ε := by
      rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact ⟨1, one_pos, fun t ht hxt _ ↦ by rw [le_antisymm ht.2 hxt]; linarith⟩
      · have hhx_lt1 : h x < 1 := hh_b ▸ hh_strict hx ⟨hab.le, le_rfl⟩ hxb
        obtain ⟨B, z, hz_1, hz_B⟩ := exists_comp_inter_Ioo isCompact_modelCantorval
          nonempty_modelCantorval (lt_min hhx_lt1 (by linarith) : h x < min 1 (h x + ε))
          (by rw [csInf_modelCantorval]; exact hh_nonneg x)
          (by rw [csSup_modelCantorval]; exact min_le_left _ _)
        obtain ⟨yR, _, hyR_eq⟩ := hex_preimage_M B (Set.Ioo_subset_Icc_self hz_B)
        have hx_lt_yR : x < yR := by
          by_contra hle; linarith [hh_mono (not_lt.mp hle), hz_1.1, hyR_eq]
        exact ⟨yR - x, sub_pos.mpr hx_lt_yR, fun t _ _ htr ↦ by
          linarith [hh_mono (by linarith : t ≤ yR),
            hz_1.2.trans_le (min_le_right 1 (h x + ε)), hyR_eq]⟩
    obtain ⟨δL, hδL, hL_spec⟩ := hL_bound
    obtain ⟨δR, hδR, hR_spec⟩ := hR_bound
    refine ⟨min δL δR, lt_min hδL hδR, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    rcases le_total t x with htx | hxt
    · have h1 := hL_spec t ht (by linarith [min_le_left δL δR]) htx
      have h2 := hh_mono htx
      exact ⟨by linarith, by linarith⟩
    · have h1 := hh_mono hxt
      have h2 := hR_spec t ht hxt (by linarith [min_le_right δL δR])
      exact ⟨by linarith, by linarith⟩
  let hSub : ↥(Set.Icc a b) → ↥(Set.Icc (0 : ℝ) 1) :=
    fun x ↦ ⟨h x.val, hh_nonneg x.val, hh_le_one x.val⟩
  have hhSub_cont : Continuous hSub :=
    (hh_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  have hhSub_strict : StrictMono hSub := fun x₁ x₂ hlt ↦ hh_strict x₁.property x₂.property hlt
  have hhSub_surj : Surjective hSub := by
    rintro ⟨z, hz⟩
    have hivt : Set.Icc (h a) (h b) ⊆ h '' Set.Icc a b := intermediate_value_Icc hab.le hh_cont
    rw [hh_a, hh_b] at hivt
    obtain ⟨x, hx, rfl⟩ := hivt hz
    exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace ↥(Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H : ↥(Set.Icc a b) ≃ₜ ↥(Set.Icc (0 : ℝ) 1) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective hSub ⟨hhSub_strict.injective, hhSub_surj⟩) hhSub_cont
  refine ⟨H, hhSub_strict, fun x ↦ ?_⟩
  change (x : ℝ) ∈ K ↔ h x.val ∈ modelCantorval
  rw [← not_iff_not]
  constructor
  · intro hx_notK
    have ha_K : a ∈ K := hK_comp.isClosed.csInf_mem hK_ne hK_comp.bddBelow
    have hb_K : b ∈ K := hK_comp.isClosed.csSup_mem hK_ne hK_comp.bddAbove
    obtain ⟨G, hG, hxG⟩ := exists_isGapComp_of_notMem hK_comp hK_ne
      ⟨lt_of_le_of_ne x.property.1 fun heq ↦ hx_notK (heq ▸ ha_K),
        lt_of_le_of_ne x.property.2 fun heq ↦ hx_notK (heq.symm ▸ hb_K)⟩ hx_notK
    let Gc : Comp K := ⟨(false, G), hG⟩
    have hx_on : h x.val = aff Gc x.val := hh_on_comp Gc (Set.Ioo_subset_Icc_self hxG)
    have hltL : (Φ Gc).val.2.1 < h x.val := by
      rw [hx_on, ← haff_left Gc]; exact haff_strictMono Gc hxG.1
    have hltR : h x.val < (Φ Gc).val.2.2 := by
      rw [hx_on, ← haff_right Gc]; exact haff_strictMono Gc hxG.2
    have hcol : (Φ Gc).val.1 = false := hΦ_col Gc
    rcases hΦGc : Φ Gc with ⟨⟨cB, lB, rB⟩, hB⟩
    rw [hΦGc] at hcol hltL hltR
    dsimp only at hcol hltL hltR
    subst hcol
    exact Set.disjoint_left.mp hB.2.2.2 ⟨hltL, hltR⟩
  · intro hh_notM
    obtain ⟨B, hB, hhB⟩ := exists_isGapComp_of_notMem isCompact_modelCantorval
      nonempty_modelCantorval
      (by
        rw [csInf_modelCantorval, csSup_modelCantorval]
        exact ⟨lt_of_le_of_ne (hh_nonneg x.val) fun heq ↦ hh_notM (heq ▸ zero_mem_modelCantorval),
          lt_of_le_of_ne (hh_le_one x.val) fun heq ↦ hh_notM (heq.symm ▸ one_mem_modelCantorval)⟩)
      hh_notM
    let Bc : Comp modelCantorval := ⟨(false, B), hB⟩
    let Gc : Comp K := Φ.symm Bc
    have hΦGc : Φ Gc = Bc := Φ.apply_symm_apply Bc
    have hL_eq : h Gc.val.2.1 = B.1 := by
      rw [hh_on_comp Gc ⟨le_rfl, (comp_lt_self Gc).le⟩, haff_left Gc, hΦGc]
    have hR_eq : h Gc.val.2.2 = B.2 := by
      rw [hh_on_comp Gc ⟨(comp_lt_self Gc).le, le_rfl⟩, haff_right Gc, hΦGc]
    have hx_gt : Gc.val.2.1 < x.val := by
      by_contra hle; linarith [hh_mono (not_lt.mp hle), hhB.1, hL_eq]
    have hx_lt : x.val < Gc.val.2.2 := by
      by_contra hge; linarith [hh_mono (not_lt.mp hge), hhB.2, hR_eq]
    have hcol : Gc.val.1 = false := by
      have hc := hΦ_col Gc; rw [hΦGc] at hc; exact hc.symm
    rcases hGc : Gc with ⟨⟨cG, lG, rG⟩, hG⟩
    rw [hGc] at hcol hx_gt hx_lt
    dsimp only at hcol hx_gt hx_lt
    subst hcol
    exact Set.disjoint_left.mp hG.2.2.2 ⟨hx_gt, hx_lt⟩

/-- **Nymann–Sáenz Intrinsic Characterization of M-Cantorvals** (2000): every nonempty compact
subset `K ⊆ ℝ` with `closure (interior K) = K`, `(interior K).Nonempty`, no interval `[c - δ, c]`
or `[d, d + δ]` contained in `K` around any bounded open gap `(c, d)` of `K`, and no interval
`[sInf K, sInf K + δ]` or `[sSup K - δ, sSup K]` contained in `K` at the outer endpoints is an
M-Cantorval (`IsMCantorval K`). -/
theorem isMCantorval_of_regular_no_endpoint_intervals {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_reg : closure (interior K) = K) (hK_int : (interior K).Nonempty)
    (hK_gap : ∀ c d : ℝ, c ∈ K → d ∈ K → c < d → Disjoint (Set.Ioo c d) K →
      ∀ δ > 0, ¬ Set.Icc (c - δ) c ⊆ K ∧ ¬ Set.Icc d (d + δ) ⊆ K)
    (hK_end : ∀ δ > 0, ¬ Set.Icc (sInf K) (sInf K + δ) ⊆ K ∧
      ¬ Set.Icc (sSup K - δ) (sSup K) ⊆ K) :
    IsMCantorval K := by
  obtain ⟨H, _, hHK⟩ := exists_strictMono_homeomorph_Icc_modelCantorval
    hK_comp hK_ne hK_reg hK_int hK_gap hK_end
  have hK_sub : K ⊆ Set.Icc (sInf K) (sSup K) := fun z hz ↦
    ⟨csInf_le hK_comp.bddBelow hz, le_csSup hK_comp.bddAbove hz⟩
  refine ⟨{
    toFun := fun x ↦ ⟨(H ⟨x.val, hK_sub x.property⟩ : ℝ), (hHK ⟨x.val,
      hK_sub x.property⟩).mp x.property⟩
    invFun := fun y ↦ ⟨(H.symm ⟨y.val, modelCantorval_subset_Icc y.property⟩ : ℝ), by
      have hiff := hHK (H.symm ⟨y.val, modelCantorval_subset_Icc y.property⟩)
      rw [H.apply_symm_apply] at hiff
      exact hiff.mpr y.property⟩
    left_inv := fun x ↦ by
      ext
      change (H.symm (H ⟨x.val, hK_sub x.property⟩) : ℝ) = x.val
      rw [H.symm_apply_apply]
    right_inv := fun y ↦ by
      ext
      change (H (H.symm ⟨y.val, modelCantorval_subset_Icc y.property⟩) : ℝ) = y.val
      rw [H.apply_symm_apply]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }⟩

end NymannSaenz

end PaperLib.Real
