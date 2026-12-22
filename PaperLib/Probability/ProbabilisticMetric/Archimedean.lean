module

public import PaperLib.Probability.ProbabilisticMetric.IdempotentBlock

/-!
# Archimedean T-Conorms, Ordered-Monoid Isomorphisms, and Dyadic Representation

This module defines Archimedean triangular conorms (`ProbabilityTheory.IsArchimedeanTConorm`) on
`ℝ≥0∞`, characterizes them via absence of nontrivial idempotents (`idempotentSet L = {0, ⊤}`) and
strict diagonal growth `x < L x x` on `(0, ⊤)`, establishes strict cancellation
(`IsTConorm.strictMono_left_of_lt_top`) when the upper value is finite, develops ordered-operation
isomorphisms (`IsOrderedOpIso` and `OrderedOpIso`), and proves the Ling–Mostert–Shields
representation theorem for continuous Archimedean t-conorms on `ℝ≥0∞` (isomorphic either to
`(ℝ≥0∞, tconormAdd)` or to `(I, ⇑SNorm.lukasiewicz)` / `(ℝ≥0∞, tconormLukasiewicz)`).

## Main declarations

* `ProbabilityTheory.IsArchimedeanTConorm`,
  `ProbabilityTheory.isArchimedeanTConorm_iff_idempotentSet_eq`,
  `ProbabilityTheory.isArchimedeanTConorm_iff_forall_not_isIdempotentElem`,
  `ProbabilityTheory.isArchimedeanTConorm_iff_lt_diag`,
  `ProbabilityTheory.tendsto_tconormIter_top_of_isArchimedean`,
  `ProbabilityTheory.IsTConorm.strictMono_left_of_lt_top`,
  `ProbabilityTheory.IsTConorm.strictMono_right_of_lt_top`: Archimedean t-conorms and strict
  cancellation.
* `ProbabilityTheory.IsOrderedOpIso`, `ProbabilityTheory.OrderedOpIso`,
  `ProbabilityTheory.isOrderedOpIso_truncAddIsoLukasiewicz`,
  `ProbabilityTheory.orderedOpIso_snormLukasiewicz_tconormLukasiewicz`: ordered-monoid
  isomorphisms.
* `ProbabilityTheory.ling_mostert_shields_archimedean`,
  `ProbabilityTheory.ling_mostert_shields_archimedean_lukasiewicz`,
  `ProbabilityTheory.orderedOpIso_tconormAdd_iff_forall_lt_top`,
  `ProbabilityTheory.orderedOpIso_snormLukasiewicz_iff_exists_eq_top`,
  `ProbabilityTheory.orderedOpIso_tconormLukasiewicz_iff_exists_eq_top`: Ling–Mostert–Shields
  classification for continuous Archimedean t-conorms.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped unitInterval ENNReal

namespace ProbabilityTheory

/-! ### 1. Archimedean T-Conorms and Strict Cancellation -/

/-- A t-conorm `L` on `ℝ≥0∞` is **Archimedean** if for all `x, y ∈ (0, ⊤)` with `y < x`, there
exists `n : ℕ` such that `x < tconormIter L n y`. -/
def IsArchimedeanTConorm (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ ⦃x y : ℝ≥0∞⦄, 0 < x → x < ⊤ → 0 < y → y < ⊤ → y < x → ∃ n : ℕ, x < tconormIter L n y

/-- Unfolding characterization of `IsArchimedeanTConorm`. -/
@[grind =]
theorem isArchimedeanTConorm_iff {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    IsArchimedeanTConorm L ↔
      ∀ ⦃x y : ℝ≥0∞⦄, 0 < x → x < ⊤ → 0 < y → y < ⊤ → y < x →
        ∃ n : ℕ, x < tconormIter L n y := Iff.rfl

private lemma tendsto_tconormIter_top_of_no_nontrivial_idempotent
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hNo : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ¬ IsIdempotentElem L x)
    {y : ℝ≥0∞} (hy : 0 < y) : Tendsto (fun n ↦ tconormIter L n y) atTop (𝓝 ⊤) := by
  set e : ℝ≥0∞ := ⨆ n, tconormIter L n y
  have hlim : Tendsto (fun n ↦ tconormIter L n y) atTop (𝓝 e) :=
    tendsto_atTop_iSup fun _ _ hmn ↦ tconormIter_mono_left hL hmn y
  have hlim2 : Tendsto (fun n ↦ tconormIter L (2 * n) y) atTop (𝓝 e) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hlimL : Tendsto (fun n ↦ L (tconormIter L n y) (tconormIter L n y)) atTop (𝓝 (L e e)) :=
    (hc.tendsto (e, e)).comp (hlim.prodMk_nhds hlim)
  rw [show (fun n ↦ tconormIter L (2 * n) y) =
    (fun n ↦ L (tconormIter L n y) (tconormIter L n y)) from
    funext fun n ↦ by rw [two_mul, tconormIter_add hL]] at hlim2
  have hide : IsIdempotentElem L e := isIdempotentElem_iff.mpr (tendsto_nhds_unique hlimL hlim2)
  have he_pos : 0 < e :=
    hy.trans_le ((tconormIter_one hL y).symm.le.trans (le_iSup (fun n ↦ tconormIter L n y) 1))
  have he_top : e = ⊤ := by by_contra hne; exact hNo e he_pos (lt_top_iff_ne_top.mpr hne) hide
  rwa [← he_top]

/-- A continuous t-conorm `L` is Archimedean if and only if `idempotentSet L = {0, ⊤}`. -/
theorem isArchimedeanTConorm_iff_idempotentSet_eq {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) :
    IsArchimedeanTConorm L ↔ idempotentSet L = {0, ⊤} := by
  constructor
  · intro hArch; ext x; constructor
    · intro hx; by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      have hx0 : 0 < x := pos_iff_ne_zero.mpr hne.1
      have hxtop : x < ⊤ := lt_top_iff_ne_top.mpr hne.2
      obtain ⟨z, hxz, hztop⟩ := exists_between hxtop
      obtain ⟨n, hn⟩ := hArch (hx0.trans hxz) hztop hx0 hxtop hxz
      by_cases hn0 : n = 0
      · subst hn0; simp at hn
      · rw [tconormIter_idempotent hL (mem_idempotentSet_iff.mp hx) hn0] at hn
        exact (hxz.trans hn).false
    · rintro (rfl | rfl); exacts [hL.zero_mem_idempotentSet, hL.top_mem_idempotentSet]
  · intro hE x y _ hxtop hy0 _ _
    have hNo : ∀ z : ℝ≥0∞, 0 < z → z < ⊤ → ¬ IsIdempotentElem L z := fun z hz0 hztop hz ↦ by
      have hz_mem : z ∈ idempotentSet L := mem_idempotentSet_iff.mpr hz
      rcases (show z ∈ ({0, ⊤} : Set ℝ≥0∞) from hE ▸ hz_mem) with rfl | rfl <;>
        simp at hz0 hztop
    exact ((tendsto_tconormIter_top_of_no_nontrivial_idempotent hL hc hNo hy0).eventually
      (Ioi_mem_nhds hxtop)).exists

/-- A continuous t-conorm `L` is Archimedean if and only if it has no nontrivial idempotents. -/
theorem isArchimedeanTConorm_iff_forall_not_isIdempotentElem {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) :
    IsArchimedeanTConorm L ↔ ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ¬ IsIdempotentElem L x := by
  rw [isArchimedeanTConorm_iff_idempotentSet_eq hL hc]
  refine ⟨fun hE x hx0 hxtop hx ↦ ?_, fun hNo ↦ Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have hx_mem : x ∈ idempotentSet L := mem_idempotentSet_iff.mpr hx
    rcases (show x ∈ ({0, ⊤} : Set ℝ≥0∞) from hE ▸ hx_mem) with rfl | rfl <;>
      simp at hx0 hxtop
  · by_contra hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact hNo x (pos_iff_ne_zero.mpr hne.1) (lt_top_iff_ne_top.mpr hne.2)
      (mem_idempotentSet_iff.mp hx)
  · rintro (rfl | rfl); exacts [hL.zero_mem_idempotentSet, hL.top_mem_idempotentSet]

/-- A continuous t-conorm `L` is Archimedean if and only if `x < L x x` for all `x ∈ (0, ⊤)`. -/
theorem isArchimedeanTConorm_iff_lt_diag {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) :
    IsArchimedeanTConorm L ↔ ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → x < L x x := by
  rw [isArchimedeanTConorm_iff_forall_not_isIdempotentElem hL hc]
  simp only [isIdempotentElem_iff]
  exact ⟨fun h x hx0 hxtop ↦ lt_of_le_of_ne (hL.le_left x x) (Ne.symm (h x hx0 hxtop)),
    fun h x hx0 hxtop heq ↦ (h x hx0 hxtop).ne heq.symm⟩

/-- For a continuous Archimedean t-conorm `L` and any `y > 0`, `tconormIter L n y → ⊤`. -/
theorem tendsto_tconormIter_top_of_isArchimedean {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) {y : ℝ≥0∞} (hy : 0 < y) :
    Tendsto (fun n ↦ tconormIter L n y) atTop (𝓝 ⊤) :=
  tendsto_tconormIter_top_of_no_nontrivial_idempotent hL hc
    ((isArchimedeanTConorm_iff_forall_not_isIdempotentElem hL hc).mp hArch) hy

/-- Equivalent characterization of `IsArchimedeanTConorm` without assuming `y < x`. -/
theorem isArchimedeanTConorm_iff_forall_lt {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) :
    IsArchimedeanTConorm L ↔
      ∀ ⦃x y : ℝ≥0∞⦄, 0 < x → x < ⊤ → 0 < y → y < ⊤ → ∃ n : ℕ, x < tconormIter L n y :=
  ⟨fun hArch _ _ _ hxtop hy0 _ ↦ ((tendsto_tconormIter_top_of_isArchimedean hL hc hArch
    hy0).eventually (Ioi_mem_nhds hxtop)).exists, fun h _ _ hx0 hxtop hy0 hytop _ ↦
    h hx0 hxtop hy0 hytop⟩

/-- Strict cancellation in the left argument for a continuous Archimedean t-conorm when the upper
value is finite. -/
theorem IsTConorm.strictMono_left_of_lt_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) {u u' v : ℝ≥0∞}
    (hu : u < u') (hfin : L u' v < ⊤) : L u v < L u' v := by
  set w : ℝ≥0∞ := L u' v
  refine lt_of_le_of_ne (hL.mono_left hu.le v) fun heq ↦ ?_
  have hcont : Continuous (fun t ↦ L t u) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨c, _, hc_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ u') hcont.continuousOn
    ⟨(hL.zero_left u).symm ▸ hu.le, hL.le_left u' u⟩
  change L c u = u' at hc_eq
  have hc_pos : 0 < c := pos_iff_ne_zero.mpr fun hc0 ↦ by
    rw [hc0, hL.zero_left] at hc_eq; exact hu.ne hc_eq
  have hLw : ∀ n : ℕ, L (tconormIter L n c) w = w := fun n ↦ by
    induction n with | zero => simp [hL.zero_left] | succ n ih =>
      have hcw : L c w = w := by nth_rw 1 [← heq]; rw [← hL.assoc, hc_eq]
      rw [tconormIter_succ, hL.assoc, hcw, ih]
  obtain ⟨n, hn⟩ := ((tendsto_tconormIter_top_of_isArchimedean hL hc hArch hc_pos).eventually
    (Ioi_mem_nhds hfin)).exists
  exact (hn.trans_le ((hL.le_left _ w).trans_eq (hLw n))).false

/-- Strict cancellation in the right argument for a continuous Archimedean t-conorm when the upper
value is finite. -/
theorem IsTConorm.strictMono_right_of_lt_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) {u v v' : ℝ≥0∞}
    (hv : v < v') (hfin : L u v' < ⊤) : L u v < L u v' := by
  rw [hL.comm u v, hL.comm u v']
  exact hL.strictMono_left_of_lt_top hc hArch hv (by rwa [hL.comm])

/-! ### 2. Ordered-Monoid Isomorphisms -/

/-- A bundled order isomorphism `e : α ≃o β` is an **ordered-operation isomorphism** between
`op₁` and `op₂` if `e (op₁ x y) = op₂ (e x) (e y)` for all `x, y : α`. -/
def IsOrderedOpIso {α β : Type*} [Preorder α] [Preorder β]
    (op₁ : α → α → α) (op₂ : β → β → β) (e : α ≃o β) : Prop :=
  ∀ x y : α, e (op₁ x y) = op₂ (e x) (e y)

/-- Unfolding characterization of `IsOrderedOpIso`. -/
@[grind =]
theorem isOrderedOpIso_iff {α β : Type*} [Preorder α] [Preorder β]
    {op₁ : α → α → α} {op₂ : β → β → β} {e : α ≃o β} :
    IsOrderedOpIso op₁ op₂ e ↔ ∀ x y : α, e (op₁ x y) = op₂ (e x) (e y) := Iff.rfl

/-- Existence of an ordered-operation isomorphism between `(α, op₁)` and `(β, op₂)`. -/
def OrderedOpIso {α β : Type*} [Preorder α] [Preorder β]
    (op₁ : α → α → α) (op₂ : β → β → β) : Prop := ∃ e : α ≃o β, IsOrderedOpIso op₁ op₂ e

/-- Unfolding characterization of `OrderedOpIso`. -/
@[grind =]
theorem orderedOpIso_iff {α β : Type*} [Preorder α] [Preorder β]
    {op₁ : α → α → α} {op₂ : β → β → β} :
    OrderedOpIso op₁ op₂ ↔ ∃ e : α ≃o β, IsOrderedOpIso op₁ op₂ e := Iff.rfl

namespace IsOrderedOpIso

/-- An ordered-operation isomorphism intertwines `op₁` and `op₂`. -/
theorem map_op {α β : Type*} [Preorder α] [Preorder β] {op₁ : α → α → α} {op₂ : β → β → β}
    {e : α ≃o β} (h : IsOrderedOpIso op₁ op₂ e) (x y : α) : e (op₁ x y) = op₂ (e x) (e y) := h x y

/-- The identity order isomorphism is an ordered-operation isomorphism. -/
theorem refl {α : Type*} [Preorder α] (op : α → α → α) :
    IsOrderedOpIso op op (OrderIso.refl α) := fun _ _ ↦ rfl

/-- The inverse of an ordered-operation isomorphism is an ordered-operation isomorphism. -/
theorem symm {α β : Type*} [Preorder α] [Preorder β] {op₁ : α → α → α} {op₂ : β → β → β}
    {e : α ≃o β} (h : IsOrderedOpIso op₁ op₂ e) : IsOrderedOpIso op₂ op₁ e.symm := fun x y ↦ by
  apply e.injective; rw [e.apply_symm_apply, h.map_op, e.apply_symm_apply, e.apply_symm_apply]

/-- Composition of ordered-operation isomorphisms is an ordered-operation isomorphism. -/
theorem trans {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {op₁ : α → α → α} {op₂ : β → β → β} {op₃ : γ → γ → γ} {e₁ : α ≃o β} {e₂ : β ≃o γ}
    (h₁ : IsOrderedOpIso op₁ op₂ e₁) (h₂ : IsOrderedOpIso op₂ op₃ e₂) :
    IsOrderedOpIso op₁ op₃ (e₁.trans e₂) := fun x y ↦ by simp [h₁.map_op, h₂.map_op]

end IsOrderedOpIso

namespace OrderedOpIso

/-- Reflexivity of ordered-operation isomorphism. -/
theorem refl {α : Type*} [Preorder α] (op : α → α → α) : OrderedOpIso op op :=
  ⟨OrderIso.refl α, IsOrderedOpIso.refl op⟩

/-- Symmetry of ordered-operation isomorphism. -/
theorem symm {α β : Type*} [Preorder α] [Preorder β] {op₁ : α → α → α} {op₂ : β → β → β}
    (h : OrderedOpIso op₁ op₂) : OrderedOpIso op₂ op₁ := let ⟨_, he⟩ := h; ⟨_, he.symm⟩

/-- Transitivity of ordered-operation isomorphism. -/
theorem trans {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {op₁ : α → α → α} {op₂ : β → β → β} {op₃ : γ → γ → γ}
    (h₁ : OrderedOpIso op₁ op₂) (h₂ : OrderedOpIso op₂ op₃) : OrderedOpIso op₁ op₃ :=
  let ⟨_, he₁⟩ := h₁; let ⟨_, he₂⟩ := h₂; ⟨_, he₁.trans he₂⟩

end OrderedOpIso

/-- `truncAddIsoLukasiewicz` is an ordered-monoid isomorphism from `(I, ⇑SNorm.lukasiewicz)` to
`(ℝ≥0∞, tconormLukasiewicz)`. -/
theorem isOrderedOpIso_truncAddIsoLukasiewicz :
    IsOrderedOpIso (⇑SNorm.lukasiewicz) tconormLukasiewicz truncAddIsoLukasiewicz :=
  truncAddIsoLukasiewicz_lukasiewicz

/-- `(I, ⇑SNorm.lukasiewicz)` is isomorphic as an ordered monoid to
`(ℝ≥0∞, tconormLukasiewicz)`. -/
theorem orderedOpIso_snormLukasiewicz_tconormLukasiewicz :
    OrderedOpIso (⇑SNorm.lukasiewicz) tconormLukasiewicz :=
  ⟨truncAddIsoLukasiewicz, isOrderedOpIso_truncAddIsoLukasiewicz⟩

/-! ### 3. Dyadic Construction and Ling–Mostert–Shields (Archimedean Case) -/

private lemma ofReal_nat_div_pow_two (m k : ℕ) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ k) = (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [ENNReal.ofReal_div_of_pos h2pos, ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

private lemma exists_sqrt_of_pos_lt_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    {z : ℝ≥0∞} (hz0 : 0 < z) (hztop : z < ⊤) : ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ L r r = z := by
  have hcont : Continuous (fun x ↦ L x x) := hc.comp (continuous_id.prodMk continuous_id)
  obtain ⟨r, hrIcc, hr_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ z) hcont.continuousOn
    ⟨(hL.zero_left 0).symm ▸ hz0.le, hL.le_left z z⟩
  change L r r = z at hr_eq
  exact ⟨r, pos_iff_ne_zero.mpr fun hr0 ↦ by rw [hr0, hL.zero_left] at hr_eq; exact hz0.ne hr_eq,
    hrIcc.2.trans_lt hztop, hr_eq⟩

private def lmsSqrtSeq {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) : ℕ → {x : ℝ≥0∞ // 0 < x ∧ x < ⊤}
  | 0 => ⟨1, zero_lt_one, ENNReal.one_lt_top⟩
  | k + 1 =>
    let hex := exists_sqrt_of_pos_lt_top hL hc (lmsSqrtSeq hL hc k).property.1
        (lmsSqrtSeq hL hc k).property.2
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩

private lemma lmsSqrtSeq_sq {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (k : ℕ) :
    L (lmsSqrtSeq hL hc (k + 1)).val (lmsSqrtSeq hL hc (k + 1)).val = (lmsSqrtSeq hL hc k).val :=
  (exists_sqrt_of_pos_lt_top hL hc (lmsSqrtSeq hL hc k).property.1
    (lmsSqrtSeq hL hc k).property.2).choose_spec.2.2

private lemma tendsto_lmsSqrtSeq_zero {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) : Tendsto (fun k ↦ (lmsSqrtSeq hL hc k).val) atTop (𝓝 0) := by
  set e : ℝ≥0∞ := ⨅ k, (lmsSqrtSeq hL hc k).val
  have hlim : Tendsto (fun k ↦ (lmsSqrtSeq hL hc k).val) atTop (𝓝 e) :=
    tendsto_atTop_iInf (antitone_nat_of_succ_le fun k ↦
      (hL.le_left _ _).trans_eq (lmsSqrtSeq_sq hL hc k))
  have hlimL : Tendsto (fun k ↦ L (lmsSqrtSeq hL hc (k + 1)).val (lmsSqrtSeq hL hc (k + 1)).val)
      atTop (𝓝 (L e e)) := (hc.tendsto (e, e)).comp
    ((hlim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds (hlim.comp (tendsto_add_atTop_nat 1)))
  rw [show (fun k ↦ L (lmsSqrtSeq hL hc (k + 1)).val (lmsSqrtSeq hL hc (k + 1)).val) =
    (fun k ↦ (lmsSqrtSeq hL hc k).val) from funext (lmsSqrtSeq_sq hL hc)] at hlimL
  have hide : e ∈ idempotentSet L :=
    mem_idempotentSet_iff.mpr (isIdempotentElem_iff.mpr (tendsto_nhds_unique hlimL hlim))
  rcases ((isArchimedeanTConorm_iff_idempotentSet_eq hL hc).mp hArch ▸ hide :
      e ∈ ({0, ⊤} : Set ℝ≥0∞)) with he0 | hetop
  · rw [show (𝓝 (0 : ℝ≥0∞)) = 𝓝 e from congrArg 𝓝 he0.symm]; exact hlim
  · exfalso
    have he_le : e ≤ 1 := iInf_le _ 0
    rw [hetop] at he_le; exact not_top_lt (he_le.trans_lt ENNReal.one_lt_top)

private def lmsDyadVal {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (k m : ℕ) : ℝ≥0∞ :=
  tconormIter L m (lmsSqrtSeq hL hc k).val

private lemma lmsDyadVal_pow_mul {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (k d m : ℕ) :
    lmsDyadVal hL hc (k + d) (2 ^ d * m) = lmsDyadVal hL hc k m := by
  induction d with | zero => simp [lmsDyadVal] | succ d ih =>
    rw [← add_assoc, pow_succ', mul_assoc]
    have hstep : lmsDyadVal hL hc (k + d + 1) (2 * (2 ^ d * m)) =
        lmsDyadVal hL hc (k + d) (2 ^ d * m) := by
      dsimp only [lmsDyadVal]
      rw [mul_comm, tconormIter_mul hL, tconormIter_succ, tconormIter_one hL, lmsSqrtSeq_sq hL hc]
    exact hstep.trans ih

private lemma lmsDyadVal_mono {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    {k₁ m₁ k₂ m₂ : ℕ} (hle : m₁ * 2 ^ k₂ ≤ m₂ * 2 ^ k₁) :
    lmsDyadVal hL hc k₁ m₁ ≤ lmsDyadVal hL hc k₂ m₂ := by
  rcases le_total k₁ k₂ with hk | hk <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  · rw [← lmsDyadVal_pow_mul hL hc k₁ d m₁]
    have hpow : (2 ^ d * m₁) * 2 ^ k₁ ≤ m₂ * 2 ^ k₁ := by
      have : m₁ * 2 ^ (k₁ + d) = (2 ^ d * m₁) * 2 ^ k₁ := by ring
      rwa [← this]
    exact tconormIter_mono_left hL
      (Nat.le_of_mul_le_mul_right hpow (pow_pos (by decide : 0 < 2) k₁)) _
  · rw [← lmsDyadVal_pow_mul hL hc k₂ d m₂]
    have hpow : m₁ * 2 ^ k₂ ≤ (2 ^ d * m₂) * 2 ^ k₂ := by
      have : m₂ * 2 ^ (k₂ + d) = (2 ^ d * m₂) * 2 ^ k₂ := by ring
      rwa [← this]
    exact tconormIter_mono_left hL
      (Nat.le_of_mul_le_mul_right hpow (pow_pos (by decide : 0 < 2) k₂)) _

private def lmsMap {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (m : ℕ) (_ : (m : ℝ≥0∞) ≤ t * (2 : ℝ≥0∞) ^ k), lmsDyadVal hL hc k m

private lemma lmsMap_mono {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) : Monotone (lmsMap hL hc) :=
  fun _ _ hst ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono' fun hm ↦
    ⟨hm.trans (mul_le_mul_left hst _), le_rfl⟩

private lemma lmsMap_dyadic {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (j n : ℕ) :
    lmsMap hL hc ((n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ j) = lmsDyadVal hL hc j n := by
  have h2ne0 : (2 : ℝ≥0∞) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2netop : (2 : ℝ≥0∞) ^ j ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  refine le_antisymm (iSup₂_le fun k m ↦ iSup_le fun hm ↦ ?_)
    (le_iSup₂_of_le j n (le_iSup_of_le (ENNReal.div_mul_cancel h2ne0 h2netop).ge le_rfl))
  have hm2 : (m : ℝ≥0∞) * (2 : ℝ≥0∞) ^ j ≤ (n : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k := calc
    (m : ℝ≥0∞) * (2 : ℝ≥0∞) ^ j
      ≤ ((n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ j * (2 : ℝ≥0∞) ^ k) * (2 : ℝ≥0∞) ^ j := mul_le_mul_left hm _
    _ = ((n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ j * (2 : ℝ≥0∞) ^ j) * (2 : ℝ≥0∞) ^ k := mul_right_comm _ _ _
    _ = (n : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k := by rw [ENNReal.div_mul_cancel h2ne0 h2netop]
  exact lmsDyadVal_mono hL hc (by exact_mod_cast hm2)

private lemma lmsMap_zero {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) : lmsMap hL hc 0 = 0 := by
  simpa [lmsDyadVal] using lmsMap_dyadic hL hc 0 0

private lemma lmsMap_one {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) : lmsMap hL hc 1 = 1 := by
  simpa [lmsDyadVal, lmsSqrtSeq, hL.zero_left] using lmsMap_dyadic hL hc 0 1

private lemma lmsMap_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) : lmsMap hL hc ⊤ = ⊤ := by
  refine top_unique (le_of_tendsto_of_tendsto'
    (tendsto_tconormIter_top_of_isArchimedean hL hc hArch zero_lt_one) tendsto_const_nhds
    fun n ↦ ?_)
  have hn : tconormIter L n 1 = lmsMap hL hc (n : ℝ≥0∞) := by
    simpa [lmsDyadVal, lmsSqrtSeq] using (lmsMap_dyadic hL hc 0 n).symm
  rw [hn]; exact lmsMap_mono hL hc le_top

private def dyadApprox (x : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  (Nat.floor (x.toReal * (2 : ℝ) ^ k) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k

private lemma tendsto_dyadApprox {x : ℝ≥0∞} (hx : x < ⊤) : Tendsto (dyadApprox x) atTop (𝓝 x) := by
  have hlo : Tendsto (fun k : ℕ ↦ x.toReal - ((1 : ℝ) / 2) ^ k) atTop (𝓝 x.toReal) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num))
  have hreal : Tendsto (fun k : ℕ ↦ (Nat.floor (x.toReal * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k)
      atTop (𝓝 x.toReal) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h1 : x.toReal * (2 : ℝ) ^ k - 1 < (Nat.floor (x.toReal * (2 : ℝ) ^ k) : ℝ) := by
        linarith [Nat.lt_floor_add_one (x.toReal * (2 : ℝ) ^ k)]
      rw [one_div_pow]; refine (le_div_iff₀ h2pos).mpr ?_
      rw [sub_mul, div_mul_cancel₀ _ h2pos.ne']; linarith
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg h2pos.le))
  have hcongr : (fun k ↦ ENNReal.ofReal ((Nat.floor (x.toReal * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k)) =
      dyadApprox x := funext fun k ↦ ofReal_nat_div_pow_two _ k
  rw [← hcongr]; simpa only [Function.comp_def, ENNReal.ofReal_toReal hx.ne] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

private lemma continuous_lmsMap {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) : Continuous (lmsMap hL hc) := by
  rw [continuous_iff_continuousAt]; intro t; rw [ContinuousAt, tendsto_order]
  have hc_lim := tendsto_lmsSqrtSeq_zero hL hc hArch
  constructor
  · intro y hy; simp only [lmsMap] at hy
    obtain ⟨k, hyk⟩ := lt_iSup_iff.mp hy; obtain ⟨m, hym⟩ := lt_iSup_iff.mp hyk
    obtain ⟨hm, hyd⟩ := lt_iSup_iff.mp hym
    have h2ne0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have h2netop : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    by_cases hlt : (m : ℝ≥0∞) < t * (2 : ℝ≥0∞) ^ k
    · refine eventually_of_mem (Ioi_mem_nhds
        ((ENNReal.div_lt_iff (Or.inl h2ne0) (Or.inl h2netop)).mpr hlt)) fun u hu ↦ ?_
      exact (show y < lmsMap hL hc ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) by
        rwa [lmsMap_dyadic hL hc k m]).trans_le (lmsMap_mono hL hc hu.le)
    · have hmpos : 0 < m := by
        by_contra hm0; obtain rfl := Nat.eq_zero_of_not_pos hm0; simp [lmsDyadVal] at hyd
      have ht_eq : (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k = t := by
        rw [le_antisymm hm (not_lt.mp hlt), ENNReal.mul_div_cancel_right h2ne0 h2netop]
      set Hleft : ℝ≥0∞ := ⨆ (s : ℝ≥0∞) (_ : s < t), lmsMap hL hc s
      have hbound : ∀ j : ℕ, lmsDyadVal hL hc k m ≤
          L Hleft (lmsSqrtSeq hL hc (j + (k + 1))).val := fun j ↦ by
        let d := j + 1
        have hpos : 0 < 2 ^ d * m := Nat.mul_pos (pow_pos (by decide) d) hmpos
        let s : ℝ≥0∞ := ((2 ^ d * m - 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + d)
        have hs_lt : s < t := calc
          s < ((2 ^ d * m : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + d) :=
            ENNReal.div_lt_div_right (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top (by norm_num))
              (Nat.cast_lt.mpr (Nat.sub_lt hpos zero_lt_one))
          _ = (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by
            push_cast [pow_add]
            rw [mul_comm ((2 : ℝ≥0∞) ^ k), ENNReal.mul_div_mul_left _ _
              (pow_ne_zero d two_ne_zero) (ENNReal.pow_ne_top (by norm_num))]
          _ = t := ht_eq
        rw [← lmsDyadVal_pow_mul hL hc k d m, ← Nat.sub_add_cancel hpos,
          show j + (k + 1) = k + d by ring]
        dsimp only [lmsDyadVal]
        rw [tconormIter_succ, ← show lmsMap hL hc s = tconormIter L (2 ^ d * m - 1) _ from
          lmsMap_dyadic hL hc (k + d) (2 ^ d * m - 1)]
        exact hL.mono_left (by dsimp only [Hleft]; exact le_iSup₂_of_le s hs_lt le_rfl) _
      have htendL : Tendsto (fun j : ℕ ↦ L Hleft (lmsSqrtSeq hL hc (j + (k + 1))).val)
          atTop (𝓝 Hleft) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, hL.zero_right Hleft] using
          (hc.tendsto (Hleft, 0)).comp (tendsto_const_nhds.prodMk_nhds
            (hc_lim.comp (tendsto_add_atTop_nat (k + 1))))
      obtain ⟨s, hs⟩ := lt_iSup_iff.mp (hyd.trans_le (ge_of_tendsto' htendL hbound))
      obtain ⟨hst, hys⟩ := lt_iSup_iff.mp hs
      exact eventually_of_mem (Ioi_mem_nhds hst) fun u hu ↦ hys.trans_le (lmsMap_mono hL hc hu.le)
  · intro y hy; by_cases htop : t = ⊤
    · subst htop; rw [lmsMap_top hL hc hArch] at hy; exact False.elim (not_top_lt hy)
    · have htend : Tendsto (fun k ↦ L (lmsMap hL hc t) (lmsSqrtSeq hL hc k).val)
          atTop (𝓝 (lmsMap hL hc t)) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, hL.zero_right] using
          (hc.tendsto (lmsMap hL hc t, 0)).comp (tendsto_const_nhds.prodMk_nhds hc_lim)
      obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hy)).exists
      let m : ℕ := Nat.floor (t.toReal * (2 : ℝ) ^ k)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hq_le : dyadApprox t k ≤ t := by
        rw [dyadApprox, ← ofReal_nat_div_pow_two]; conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ h2pos).mpr
          (Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg h2pos.le)))
      have ht_lt : t < ((m + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by
        rw [← ofReal_nat_div_pow_two]; conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) h2pos)).mpr ?_
        push_cast; exact (lt_div_iff₀ h2pos).mpr (Nat.lt_floor_add_one _)
      have hr_lt : lmsMap hL hc (((m + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) < y := by
        rw [lmsMap_dyadic hL hc k (m + 1)]; dsimp only [lmsDyadVal]
        rw [tconormIter_succ, ← show lmsMap hL hc (dyadApprox t k) = tconormIter L m _ from
          lmsMap_dyadic hL hc k m]
        exact (hL.mono_left (lmsMap_mono hL hc hq_le) _).trans_lt hk
      exact eventually_of_mem (Iio_mem_nhds ht_lt) fun u hu ↦
        (lmsMap_mono hL hc hu.le).trans_lt hr_lt

private lemma lmsMap_add {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) (s t : ℝ≥0∞) :
    lmsMap hL hc (s + t) = L (lmsMap hL hc s) (lmsMap hL hc t) := by
  by_cases hs : s = ⊤
  · subst hs; rw [top_add, lmsMap_top hL hc hArch, hL.top_left]
  by_cases ht : t = ⊤
  · subst ht; rw [add_top, lmsMap_top hL hc hArch, hL.top_right]
  have hs_lim := tendsto_dyadApprox (lt_top_iff_ne_top.mpr hs)
  have ht_lim := tendsto_dyadApprox (lt_top_iff_ne_top.mpr ht)
  have hcontH := continuous_lmsMap hL hc hArch
  have hLHS : Tendsto (fun k ↦ lmsMap hL hc (dyadApprox s k + dyadApprox t k))
      atTop (𝓝 (lmsMap hL hc (s + t))) := hcontH.continuousAt.tendsto.comp (hs_lim.add ht_lim)
  have hRHS : Tendsto (fun k ↦ L (lmsMap hL hc (dyadApprox s k)) (lmsMap hL hc (dyadApprox t k)))
      atTop (𝓝 (L (lmsMap hL hc s) (lmsMap hL hc t))) :=
    (hc.tendsto _).comp ((hcontH.continuousAt.tendsto.comp hs_lim).prodMk_nhds
      (hcontH.continuousAt.tendsto.comp ht_lim))
  rw [show (fun k ↦ lmsMap hL hc (dyadApprox s k + dyadApprox t k)) =
      (fun k ↦ L (lmsMap hL hc (dyadApprox s k)) (lmsMap hL hc (dyadApprox t k))) from
      funext fun k ↦ by
    dsimp only [dyadApprox]
    rw [← ENNReal.add_div, ← Nat.cast_add, lmsMap_dyadic, lmsMap_dyadic, lmsMap_dyadic]
    dsimp only [lmsDyadVal]; rw [tconormIter_add hL]] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

private lemma lmsMap_dichotomy {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hArch : IsArchimedeanTConorm L) :
    OrderedOpIso tconormAdd L ∨ OrderedOpIso (⇑SNorm.lukasiewicz) L := by
  have hcontH := continuous_lmsMap hL hc hArch
  let M : ℝ≥0∞ := sInf {t : ℝ≥0∞ | lmsMap hL hc t = ⊤}
  have hM_mem : lmsMap hL hc M = ⊤ :=
    (isClosed_singleton.preimage hcontH).sInf_mem ⟨⊤, lmsMap_top hL hc hArch⟩
  have hM_lt : ∀ {t : ℝ≥0∞}, t < M → lmsMap hL hc t < ⊤ := fun {t} ht ↦
    lt_top_iff_ne_top.mpr fun htop ↦ ht.not_ge (sInf_le htop)
  have h1_lt_M : 1 < M := by
    by_contra hle; push Not at hle
    have htop := top_unique (hM_mem.symm.le.trans (lmsMap_mono hL hc hle))
    rw [lmsMap_one hL hc] at htop; exact ENNReal.one_ne_top htop
  have hH_strictMonoOn : StrictMonoOn (lmsMap hL hc) (Set.Icc 0 M) := by
    intro s _ t ht hst
    rcases eq_or_lt_of_le ht.2 with rfl | htM
    · exact (hM_lt hst).trans_eq hM_mem.symm
    · obtain ⟨k, hk⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)).eventually
        (Iio_mem_nhds (tsub_pos_iff_lt.mpr hst))).exists
      have hHts_pos : 0 < lmsMap hL hc (t - s) := by
        have hkpos : 0 < lmsMap hL hc ((1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) := by
          rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp, lmsMap_dyadic]
          dsimp only [lmsDyadVal]; rw [tconormIter_one hL]; exact (lmsSqrtSeq hL hc k).property.1
        exact hkpos.trans_le (lmsMap_mono hL hc
          (by simpa only [one_div, ENNReal.inv_pow] using hk.le))
      have hH_fin : L (lmsMap hL hc s) (lmsMap hL hc (t - s)) < ⊤ := by
        rw [← lmsMap_add hL hc hArch, add_tsub_cancel_of_le hst.le]; exact hM_lt htM
      calc lmsMap hL hc s = L (lmsMap hL hc s) 0 := (hL.zero_right _).symm
        _ < L (lmsMap hL hc s) (lmsMap hL hc (t - s)) :=
          hL.strictMono_right_of_lt_top hc hArch hHts_pos hH_fin
        _ = lmsMap hL hc t := by rw [← lmsMap_add hL hc hArch, add_tsub_cancel_of_le hst.le]
  have hH_surj : ∀ y : ℝ≥0∞, ∃ t ∈ Set.Icc 0 M, lmsMap hL hc t = y := fun y ↦ by
    have hivt := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ M) hcontH.continuousOn
    rw [show (⊥ : ℝ≥0∞) = 0 from rfl, lmsMap_zero hL hc, hM_mem] at hivt
    exact hivt ⟨bot_le, le_top⟩
  by_cases hMtop : M = ⊤
  · left
    have hH_mono : StrictMono (lmsMap hL hc) := fun a b hab ↦
      hH_strictMonoOn ⟨bot_le, hMtop ▸ le_top⟩ ⟨bot_le, hMtop ▸ le_top⟩ hab
    have hH_all : Function.Surjective (lmsMap hL hc) := fun y ↦ by
      obtain ⟨t, _, ht⟩ := hH_surj y; exact ⟨t, ht⟩
    refine ⟨StrictMono.orderIsoOfSurjective (lmsMap hL hc) hH_mono hH_all, fun x y ↦ ?_⟩
    rw [StrictMono.coe_orderIsoOfSurjective (lmsMap hL hc) hH_mono hH_all, tconormAdd_def]
    exact lmsMap_add hL hc hArch x y
  · right
    have hM_pos : 0 < M := zero_lt_one.trans h1_lt_M
    have hM_real_pos : 0 < M.toReal := ENNReal.toReal_pos hM_pos.ne' hMtop
    let scale : I → ℝ≥0∞ := fun u ↦ M * ENNReal.ofReal (u : ℝ)
    have hscale_mono : StrictMono scale := fun u v huv ↦
      (ENNReal.mul_lt_mul_iff_right hM_pos.ne' hMtop).mpr
        ((ENNReal.ofReal_lt_ofReal_iff (u.property.1.trans_lt huv)).mpr huv)
    let Htilde : I → ℝ≥0∞ := fun u ↦ lmsMap hL hc (scale u)
    have hHtilde_mono : StrictMono Htilde := fun u v huv ↦
      hH_strictMonoOn ⟨bot_le, mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr u.property.2)⟩
        ⟨bot_le, mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr v.property.2)⟩ (hscale_mono huv)
    have hHtilde_surj : Function.Surjective Htilde := fun y ↦ by
      obtain ⟨t, ht, hty⟩ := hH_surj y
      have ht_le : t ≤ M := (Set.mem_Icc.mp ht).2
      have ht_top : t ≠ ⊤ := ne_top_of_le_ne_top hMtop ht_le
      refine ⟨⟨t.toReal / M.toReal, div_nonneg ENNReal.toReal_nonneg hM_real_pos.le,
        (div_le_one hM_real_pos).mpr ((ENNReal.toReal_le_toReal ht_top hMtop).mpr ht_le)⟩, ?_⟩
      dsimp only [Htilde, scale]
      have hmul : M * ENNReal.ofReal (t.toReal / M.toReal) = t := by
        conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal hMtop]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hM_real_pos.ne',
          ENNReal.ofReal_toReal ht_top]
      rw [hmul, hty]
    refine ⟨StrictMono.orderIsoOfSurjective Htilde hHtilde_mono hHtilde_surj, fun u v ↦ ?_⟩
    rw [StrictMono.coe_orderIsoOfSurjective Htilde hHtilde_mono hHtilde_surj]; dsimp only [Htilde]
    have hadd_scale : scale u + scale v = M * ENNReal.ofReal ((u : ℝ) + (v : ℝ)) := by
      dsimp only [scale]; rw [← mul_add, ENNReal.ofReal_add u.property.1 v.property.1]
    rcases le_total ((u : ℝ) + (v : ℝ)) 1 with huv | huv
    · rw [← lmsMap_add hL hc hArch, hadd_scale]
      dsimp only [scale]; rw [SNorm.coe_lukasiewicz, min_eq_right huv]
    · have htrunc : SNorm.lukasiewicz u v = 1 := by
        apply Subtype.ext; rw [SNorm.coe_lukasiewicz, min_eq_left huv]; rfl
      rw [htrunc, ← lmsMap_add hL hc hArch, show scale 1 = M by simp [scale], hM_mem, eq_comm]
      exact top_unique (hM_mem.symm.le.trans (lmsMap_mono hL hc
        (hadd_scale ▸ le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr huv))))

/-- **Ling–Mostert–Shields representation (Archimedean case, `+` vs `⊕`)**: every continuous
Archimedean t-conorm on `ℝ≥0∞` is isomorphic as an ordered monoid either to `(ℝ≥0∞, tconormAdd)` or
to `(I, ⇑SNorm.lukasiewicz)`. -/
theorem ling_mostert_shields_archimedean {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    OrderedOpIso L tconormAdd ∨ OrderedOpIso L (⇑SNorm.lukasiewicz) :=
  (lmsMap_dichotomy hL hc hArch).imp OrderedOpIso.symm OrderedOpIso.symm

/-- **Ling–Mostert–Shields representation (Archimedean case, `+` vs `W^*`)**: every continuous
Archimedean t-conorm on `ℝ≥0∞` is isomorphic as an ordered monoid either to `(ℝ≥0∞, tconormAdd)` or
to `(ℝ≥0∞, tconormLukasiewicz)`. -/
theorem ling_mostert_shields_archimedean_lukasiewicz {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    OrderedOpIso L tconormAdd ∨ OrderedOpIso L tconormLukasiewicz :=
  (ling_mostert_shields_archimedean hL hc hArch).imp id
    (fun h ↦ h.trans orderedOpIso_snormLukasiewicz_tconormLukasiewicz)

/-- Characterization of the strict Archimedean model `(ℝ≥0∞, +)`: a continuous Archimedean
t-conorm is isomorphic to `tconormAdd` if and only if it stays finite on finite inputs. -/
theorem orderedOpIso_tconormAdd_iff_forall_lt_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    OrderedOpIso L tconormAdd ↔ ∀ x < ⊤, ∀ y < ⊤, L x y < ⊤ := by
  constructor
  · rintro ⟨e, he⟩ x hx y hy
    have hlt : e (L x y) < e ⊤ := by
      rw [he.map_op, tconormAdd_def, e.map_top]
      exact ENNReal.add_lt_top.mpr ⟨e.map_top ▸ e.strictMono hx, e.map_top ▸ e.strictMono hy⟩
    exact (e.lt_iff_lt).mp hlt
  · intro hfin
    rcases ling_mostert_shields_archimedean hL hc hArch with hadd | ⟨e, he⟩
    · exact hadd
    · exfalso
      let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
      have he_top : e.symm 1 = ⊤ := e.symm.map_top' (fun x ↦ x.property.2) (fun _ ↦ le_top)
      have hx_lt : e.symm half < ⊤ :=
        he_top ▸ e.symm.strictMono (Subtype.coe_lt_coe.mp (by change (1 : ℝ) / 2 < 1; norm_num))
      have hLtop : L (e.symm half) (e.symm half) = ⊤ := by
        rw [← he.symm.map_op, show SNorm.lukasiewicz half half = 1 by
          apply Subtype.ext; rw [SNorm.coe_lukasiewicz]; norm_num [half], he_top]
      exact (hfin _ hx_lt _ hx_lt).ne hLtop

/-- Characterization of the nilpotent Archimedean model `(I, ⇑SNorm.lukasiewicz)`: a continuous
Archimedean t-conorm is isomorphic to `⇑SNorm.lukasiewicz` if and only if it attains `⊤` on some
pair in `(0, ⊤)^2`. -/
theorem orderedOpIso_snormLukasiewicz_iff_exists_eq_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    OrderedOpIso L (⇑SNorm.lukasiewicz) ↔
      ∃ x, 0 < x ∧ x < ⊤ ∧ ∃ y, 0 < y ∧ y < ⊤ ∧ L x y = ⊤ := by
  constructor
  · rintro ⟨e, he⟩
    let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    have he_top : e.symm 1 = ⊤ := e.symm.map_top' (fun x ↦ x.property.2) (fun _ ↦ le_top)
    have h0 : (0 : ℝ≥0∞) < e.symm half :=
      (show e.symm 0 = (0 : ℝ≥0∞) from e.symm.map_bot' (fun _ ↦ unitInterval.nonneg')
        (fun _ ↦ bot_le)) ▸
        e.symm.strictMono (Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 1 / 2; norm_num))
    have htop : e.symm half < ⊤ :=
      he_top ▸ e.symm.strictMono (Subtype.coe_lt_coe.mp (by change (1 : ℝ) / 2 < 1; norm_num))
    refine ⟨e.symm half, h0, htop, e.symm half, h0, htop, ?_⟩
    rw [← he.symm.map_op, show SNorm.lukasiewicz half half = 1 by
      apply Subtype.ext; rw [SNorm.coe_lukasiewicz]; norm_num [half], he_top]
  · rintro ⟨x, _, hxtop, y, _, hytop, hxy⟩
    rcases ling_mostert_shields_archimedean hL hc hArch with hadd | htrunc
    · exfalso
      exact ((orderedOpIso_tconormAdd_iff_forall_lt_top hL hc hArch).mp hadd x hxtop y hytop).ne hxy
    · exact htrunc

/-- Characterization of the nilpotent Archimedean model `(ℝ≥0∞, W^*)` via attaining `⊤` on
`(0, ⊤)^2`. -/
theorem orderedOpIso_tconormLukasiewicz_iff_exists_eq_top {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    OrderedOpIso L tconormLukasiewicz ↔
      ∃ x, 0 < x ∧ x < ⊤ ∧ ∃ y, 0 < y ∧ y < ⊤ ∧ L x y = ⊤ := by
  rw [← orderedOpIso_snormLukasiewicz_iff_exists_eq_top hL hc hArch]
  exact ⟨fun h ↦ h.trans orderedOpIso_snormLukasiewicz_tconormLukasiewicz.symm,
    fun h ↦ h.trans orderedOpIso_snormLukasiewicz_tconormLukasiewicz⟩

end ProbabilityTheory
