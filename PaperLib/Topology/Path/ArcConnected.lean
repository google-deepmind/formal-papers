module

public import PaperLib.Topology.Path.Arc

import Mathlib.Order.CountableDenseLinearOrder

/-!
# Arc Extraction and Circle-Free Unique Arcs

In a Hausdorff space `X`, every path `γ : Path x y` between distinct endpoints `x ≠ y` contains a
simple arc — an injective path `α : Path x y` with `Set.range α ⊆ Set.range γ`
(Mazurkiewicz--Moore / Diestel--Kühn arc extraction). Consequently, any two distinct points in a
path-connected subset of a Hausdorff space are joined by an injective path inside that subset.

Conversely, whenever two injective paths `α₁, α₂ : Path x y` in a Hausdorff space have distinct
ranges, excising a maximal excursion of one outside the other and gluing the resulting boundary
subpaths produces a Jordan curve (`TauCeti.IsJordanCurve`) contained in
`Set.range α₁ ∪ Set.range α₂`. In any circle-free subset `Y ⊆ X` (containing no Jordan curve),
injective arcs between fixed endpoints therefore have a unique trace, and any injective arc from an
interior point `A τ` (`0 < τ`) of an arc `A : Path x y` back to `x` inside `Y` must coincide with
the initial segment `A '' Set.Iic τ` traversed strictly in reverse order.

## Main declarations

- `Path.exists_injective_of_ne`: every path between distinct points in a Hausdorff space contains
  an injective path between the same endpoints inside its range.
- `IsPathConnected.exists_injective_path`: any two distinct points in a path-connected subset of a
  Hausdorff space are joined by an injective path inside that subset.
- `Path.exists_isJordanCurve_of_range_ne`: two injective paths with the same endpoints and distinct
  ranges in a Hausdorff space contain a Jordan curve in the union of their ranges.
- `Path.range_eq_of_no_isJordanCurve`: uniqueness of arc ranges inside a circle-free subset of a
  Hausdorff space.
- `Path.arc_to_source_initial_segment_of_no_isJordanCurve`: initial-segment and strict
  order-reversal rigidity for arcs back to the source inside a circle-free subset.
- `Path.no_isJordanCurve_Icc_and_unique_arc_real`, `Path.exists_distinct_arcs_circle`: nontrivial
  positive witness on `ℝ` and sharpness witness on `Circle`.
-/

public section

open Function Set Topology
open scoped unitInterval

namespace Path

/-! ### Path-to-arc extraction in Hausdorff spaces -/

section ArcExtraction

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- An open subset `U ⊆ I` missing `{0, 1}` whose maximal open subintervals `(a, b) ⊆ U` with
endpoints outside `U` have matching `γ`-values at `a` and `b`. -/
private def IsLoopOpen (γ : Path x y) (U : Set I) : Prop :=
  IsOpen U ∧ (0 : I) ∉ U ∧ (1 : I) ∉ U ∧
    ∀ ⦃a b : I⦄, a < b → a ∉ U → b ∉ U → Ioo a b ⊆ U → γ a = γ b

private lemma isLoopOpen_empty (γ : Path x y) : IsLoopOpen γ ∅ := by
  refine ⟨isOpen_empty, notMem_empty 0, notMem_empty 1, fun a b hab _ _ hsub ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_between hab
  exact (hsub hm).elim

private lemma exists_mem_Ioo_Icc_subset {γ : Path x y} {W : Set X} (hW : IsOpen W)
    {a b : I} (hab : a < b) (ha : γ a ∈ W) :
    ∃ a' ∈ Ioo a b, Icc a a' ⊆ γ ⁻¹' W := by
  have hnhds : γ ⁻¹' W ∈ 𝓝 a := (hW.preimage γ.continuous).mem_nhds ha
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let m : ℝ := min (((a : ℝ) + b) / 2) ((a : ℝ) + ε / 2)
  have ham : (a : ℝ) < m := lt_min (by linarith [show (a : ℝ) < b from hab]) (by linarith)
  have hmb : m < (b : ℝ) := (min_le_left _ _).trans_lt (by linarith [show (a : ℝ) < b from hab])
  let a' : I := ⟨m, a.property.1.trans ham.le, hmb.le.trans b.property.2⟩
  refine ⟨a', ⟨ham, hmb⟩, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ t from ht.1))]
  have ht_le : (t : ℝ) ≤ m := ht.2
  have hm_le : m ≤ (a : ℝ) + ε / 2 := min_le_right _ _
  linarith

private lemma exists_mem_Ioo_Icc_subset_right {γ : Path x y} {W : Set X} (hW : IsOpen W)
    {a b : I} (hab : a < b) (hb : γ b ∈ W) :
    ∃ b' ∈ Ioo a b, Icc b' b ⊆ γ ⁻¹' W := by
  have hnhds : γ ⁻¹' W ∈ 𝓝 b := (hW.preimage γ.continuous).mem_nhds hb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let m : ℝ := max (((a : ℝ) + b) / 2) ((b : ℝ) - ε / 2)
  have ham : (a : ℝ) < m := lt_of_lt_of_le (by linarith [show (a : ℝ) < b from hab])
    (le_max_left _ _)
  have hmb : m < (b : ℝ) := max_lt (by linarith [show (a : ℝ) < b from hab]) (by linarith)
  let b' : I := ⟨m, a.property.1.trans ham.le, hmb.le.trans b.property.2⟩
  refine ⟨b', ⟨ham, hmb⟩, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ b from ht.2))]
  have ht_ge : m ≤ (t : ℝ) := ht.1
  have hm_ge : (b : ℝ) - ε / 2 ≤ m := le_max_right _ _
  linarith

private lemma exists_finset_chain_max {α : Type*} {F : Finset (Set α)} (hFne : F.Nonempty)
    (hchain : IsChain (· ⊆ ·) (F : Set (Set α))) :
    ∃ V ∈ F, ∀ W ∈ F, W ⊆ V := by
  induction hFne using Finset.Nonempty.cons_induction with
  | singleton W => exact ⟨W, Finset.mem_singleton_self W, fun _ h ↦ (Finset.mem_singleton.mp h).le⟩
  | cons W G hWG hGne ih =>
    have hGsub : (G : Set (Set α)) ⊆ (Finset.cons W G hWG : Set (Set α)) := by
      intro Z hZ; exact Finset.mem_cons_of_mem hZ
    obtain ⟨V, hVG, hVmax⟩ := ih (hchain.mono hGsub)
    rcases hchain.total (Finset.mem_cons_self W G) (Finset.mem_cons_of_mem hVG) with hWV | hVW
    · refine ⟨V, Finset.mem_cons_of_mem hVG, fun Z hZ ↦ ?_⟩
      rcases Finset.mem_cons.mp hZ with rfl | hZG
      · exact hWV
      · exact hVmax Z hZG
    · refine ⟨W, Finset.mem_cons_self W G, fun Z hZ ↦ ?_⟩
      rcases Finset.mem_cons.mp hZ with rfl | hZG
      · exact Subset.rfl
      · exact (hVmax Z hZG).trans hVW

private lemma isLoopOpen_sUnion_chain [T2Space X] (γ : Path x y) {C : Set (Set I)}
    (hC : ∀ U ∈ C, IsLoopOpen γ U) (hchain : IsChain (· ⊆ ·) C) :
    IsLoopOpen γ (⋃₀ C) := by
  refine ⟨isOpen_sUnion fun U hU ↦ (hC U hU).1,
    fun ⟨U, hU, h0⟩ ↦ (hC U hU).2.1 h0,
    fun ⟨U, hU, h1⟩ ↦ (hC U hU).2.2.1 h1, ?_⟩
  intro a b hab ha hb hsub
  by_contra hne
  obtain ⟨W₁, W₂, hW₁, hW₂, haW₁, hbW₂, hdisj⟩ := t2_separation hne
  obtain ⟨a', ha', hIcc₁⟩ := exists_mem_Ioo_Icc_subset hW₁ hab haW₁
  obtain ⟨b', hb', hIcc₂⟩ := exists_mem_Ioo_Icc_subset_right hW₂ ha'.2 hbW₂
  have hcov : Icc a' b' ⊆ ⋃₀ C := (Icc_subset_Ioo ha'.1 hb'.2).trans hsub
  obtain ⟨F₀, hF₀C, hF₀fin, hF₀cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun U hU ↦ (hC U hU).1) (by simpa only [sUnion_eq_biUnion] using hcov)
  let F : Finset (Set I) := hF₀fin.toFinset
  have hFC : (F : Set (Set I)) ⊆ C := by
    simpa [F] using hF₀C
  have hFcov : Icc a' b' ⊆ ⋃ U ∈ F, U := by
    simpa [F] using hF₀cov
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have ha'mem : a' ∈ Icc a' b' := ⟨le_rfl, hb'.1.le⟩
    have := hFcov ha'mem
    simp [hempty] at this
  obtain ⟨V, hVF, hVmax⟩ := exists_finset_chain_max hFne (hchain.mono hFC)
  have hVC : V ∈ C := hFC hVF
  have hV_Icc : Icc a' b' ⊆ V := fun t ht ↦ by
    obtain ⟨W, hWF, htW⟩ := mem_iUnion₂.mp (hFcov ht)
    exact hVmax W hWF htW
  have haV : a ∉ V := fun h ↦ ha ⟨V, hVC, h⟩
  have hbV : b ∉ V := fun h ↦ hb ⟨V, hVC, h⟩
  have hVopen : IsOpen V := (hC V hVC).1
  obtain ⟨aV, ⟨haV_not, haV_le⟩, haV_max⟩ :=
    (hVopen.isClosed_compl.inter isClosed_Iic).isCompact.exists_isGreatest
      ⟨a, haV, ha'.1.le⟩
  obtain ⟨bV, ⟨hbV_not, hbV_ge⟩, hbV_min⟩ :=
    (hVopen.isClosed_compl.inter isClosed_Ici).isCompact.exists_isLeast
      ⟨b, hbV, hb'.2.le⟩
  have ha_le_aV : a ≤ aV := haV_max ⟨haV, ha'.1.le⟩
  have hbV_le_b : bV ≤ b := hbV_min ⟨hbV, hb'.2.le⟩
  have haV_lt_a' : aV < a' := lt_of_le_of_ne haV_le fun h ↦ haV_not (h ▸ hV_Icc ⟨le_rfl, hb'.1.le⟩)
  have hb'_lt_bV : b' < bV := lt_of_le_of_ne hbV_ge fun h ↦ hbV_not (h ▸ hV_Icc ⟨hb'.1.le, le_rfl⟩)
  have hIooV : Ioo aV bV ⊆ V := by
    rintro t ⟨ht1, ht2⟩
    by_cases h1 : t < a'
    · by_contra htV
      exact ht1.not_ge (haV_max ⟨htV, h1.le⟩)
    · by_cases h2 : t ≤ b'
      · exact hV_Icc ⟨le_of_not_gt h1, h2⟩
      · by_contra htV
        exact ht2.not_ge (hbV_min ⟨htV, le_of_not_ge h2⟩)
  have heq : γ aV = γ bV :=
    (hC V hVC).2.2.2 (haV_lt_a'.trans (hb'.1.trans hb'_lt_bV)) haV_not hbV_not hIooV
  have h1 : γ aV ∈ W₁ := hIcc₁ ⟨ha_le_aV, haV_le⟩
  have h2 : γ bV ∈ W₂ := hIcc₂ ⟨hbV_ge, hbV_le_b⟩
  exact hdisj.le_bot ⟨h1, heq ▸ h2⟩

private lemma isLoopOpen_union_Ioo (γ : Path x y) {U : Set I} (hU : IsLoopOpen γ U)
    {s t : I} (hst : s < t) (hs : s ∉ U) (ht : t ∉ U) (hγ : γ s = γ t) :
    IsLoopOpen γ (U ∪ Ioo s t) := by
  refine ⟨hU.1.union isOpen_Ioo,
    fun h ↦ h.elim hU.2.1 (fun h0 ↦ not_lt_of_ge s.property.1 h0.1),
    fun h ↦ h.elim hU.2.2.1 (fun h1 ↦ not_lt_of_ge t.property.2 h1.2), ?_⟩
  intro a b hab ha hb hsub
  have haU : a ∉ U := fun h ↦ ha (Or.inl h)
  have hbU : b ∉ U := fun h ↦ hb (Or.inl h)
  have ha_cases : a ≤ s ∨ t ≤ a := by
    by_contra h
    push Not at h
    exact ha (Or.inr h)
  have hb_cases : b ≤ s ∨ t ≤ b := by
    by_contra h
    push Not at h
    exact hb (Or.inr h)
  rcases ha_cases with has | hta <;> rcases hb_cases with hbs | htb
  · refine hU.2.2.2 hab haU hbU fun r hr ↦ ?_
    exact (hsub hr).resolve_right fun hr' ↦ (hr.2.trans_le hbs).not_gt hr'.1
  · have hγas : γ a = γ s := by
      rcases eq_or_lt_of_le has with rfl | has'
      · rfl
      · refine hU.2.2.2 has' haU hs fun r hr ↦ ?_
        exact (hsub ⟨hr.1, hr.2.trans (hst.trans_le htb)⟩).resolve_right
          fun hr' ↦ hr.2.not_gt hr'.1
    have hγtb : γ t = γ b := by
      rcases eq_or_lt_of_le htb with rfl | htb'
      · rfl
      · refine hU.2.2.2 htb' ht hbU fun r hr ↦ ?_
        exact (hsub ⟨(has.trans_lt hst).trans hr.1, hr.2⟩).resolve_right
          fun hr' ↦ hr.1.not_gt hr'.2
    exact hγas.trans (hγ.trans hγtb)
  · exact absurd (hta.trans_lt (hab.trans_le hbs)) hst.not_gt
  · refine hU.2.2.2 hab haU hbU fun r hr ↦ ?_
    exact (hsub hr).resolve_right fun hr' ↦ (hta.trans_lt hr.1).not_gt hr'.2

private lemma exists_maximal_isLoopOpen [T2Space X] (γ : Path x y) :
    ∃ U : Set I, IsLoopOpen γ U ∧
      ∀ ⦃s t : I⦄, s < t → s ∉ U → t ∉ U → (γ s = γ t ↔ Ioo s t ⊆ U) := by
  obtain ⟨U, hU, hmax⟩ := zorn_subset {U : Set I | IsLoopOpen γ U} fun C hC hchain ↦
    ⟨⋃₀ C, isLoopOpen_sUnion_chain γ hC hchain, fun V hV ↦ subset_sUnion_of_mem hV⟩
  refine ⟨U, hU, fun s t hst hs ht ↦ ⟨fun hγ ↦ ?_, hU.2.2.2 hst hs ht⟩⟩
  have hU' : IsLoopOpen γ (U ∪ Ioo s t) := isLoopOpen_union_Ioo γ hU hst hs ht hγ
  have heq : U ∪ Ioo s t ⊆ U := hmax hU' subset_union_left
  exact subset_union_right.trans heq

private lemma exists_iso_ratIoo {α : Type*} [LinearOrder α] [Countable α] [Nonempty α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o ↥(Ioo (0 : ℚ) 1)) := by
  have : Nonempty ↥(Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered ↥(Ioo (0 : ℚ) 1) := ⟨fun a b hab ↦
    ⟨⟨(a.val + b.val) / 2, by linarith [a.property.1, b.property.1], by linarith [a.property.2,
        b.property.2]⟩,
      by change a.val < _; linarith [show a.val < b.val from hab],
      by change _ < b.val; linarith [show a.val < b.val from hab]⟩⟩
  have : NoMinOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨a.val / 2, by linarith [a.property.1], by linarith [a.property.1, a.property.2]⟩,
      by change _ < a.val; linarith [a.property.1]⟩⟩
  have : NoMaxOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨(a.val + 1) / 2, by linarith [a.property.1], by linarith [a.property.2]⟩,
      by change a.val < _; linarith [a.property.2]⟩⟩
  exact Order.iso_of_countable_dense α ↥(Ioo (0 : ℚ) 1)

/-- Given a closed subset `K ⊆ I`, a monotone retraction `π : ↥K → ↥K₀` onto a subset `K₀ ⊆ K`
with `s₀ < s₁`, and a countable order-dense subset `D ⊆ (s₀, s₁) ∩ K₀`, extend Cantor's
isomorphism `D ≃o (0, 1) ∩ ℚ` by Dedekind cuts to a strictly increasing surjection `φ : ↥K₀ → I`
sending `s₀ ↦ 0` and `s₁ ↦ 1`. -/
private lemma exists_strictMono_surj_unitInterval {K K₀ : Set I} (hKclosed : IsClosed K)
    (hK₀K : K₀ ⊆ K) {π : ↥K → ↥K₀} (hπ_mono : Monotone π) (hπ_le : ∀ t : ↥K, (π t).val ≤ t.val)
    (hπ_self : ∀ s : ↥K₀, π ⟨s.val, hK₀K s.property⟩ = s)
    {s₀ s₁ : ↥K₀} (hs₀_lt_s₁ : s₀ < s₁)
    {D : Set ↥K₀} (hD_cnt : Countable ↥D)
    (hD_sub : ∀ d : ↥D, s₀ < d.val ∧ d.val < s₁)
    (hD_btwn : ∀ a b : ↥K₀, a < b → ∃ d : ↥D, a < d.val ∧ d.val < b) :
    ∃ φ : ↥K₀ → I, StrictMono φ ∧ Surjective φ ∧ φ s₀ = 0 ∧ φ s₁ = 1 := by
  have : Countable ↥D := hD_cnt
  have : Nonempty ↥D := let ⟨d, _, _⟩ := hD_btwn s₀ s₁ hs₀_lt_s₁; ⟨d⟩
  have : DenselyOrdered ↥D := ⟨fun d₁ d₂ hlt ↦
    let ⟨d, h1, h2⟩ := hD_btwn d₁.val d₂.val hlt; ⟨d, h1, h2⟩⟩
  have : NoMinOrder ↥D := ⟨fun d ↦
    let ⟨d', _, h2⟩ := hD_btwn s₀ d.val (hD_sub d).1; ⟨d', h2⟩⟩
  have : NoMaxOrder ↥D := ⟨fun d ↦
    let ⟨d', h1, _⟩ := hD_btwn d.val s₁ (hD_sub d).2; ⟨d', h1⟩⟩
  obtain ⟨e⟩ := exists_iso_ratIoo (α := ↥D)
  let f : ↥D → ℝ := fun d ↦ ((e d).val : ℝ)
  have hf_strict : StrictMono f := fun d₁ d₂ h ↦ by
    dsimp only [f]; exact_mod_cast (e.strictMono h : (e d₁).val < (e d₂).val)
  have hf_pos : ∀ d : ↥D, 0 < f d := fun d ↦ by dsimp only [f]; exact_mod_cast (e d).property.1
  have hf_lt_one : ∀ d : ↥D, f d < 1 := fun d ↦ by dsimp only [f]; exact_mod_cast (e d).property.2
  let cutSet : ↥K₀ → Set ℝ := fun s ↦ insert (0 : ℝ) (f '' {d : ↥D | d.val ≤ s})
  let φR : ↥K₀ → ℝ := fun s ↦ sSup (cutSet s)
  have hcut_bdd : ∀ s : ↥K₀, BddAbove (cutSet s) := fun s ↦ ⟨1, by
    rintro r (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact (hf_lt_one d).le⟩
  have hφR_mem : ∀ s : ↥K₀, φR s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_csSup (hcut_bdd s) (mem_insert 0 _),
      csSup_le (insert_nonempty 0 _) (by
        rintro r (rfl | ⟨d, -, rfl⟩)
        · exact zero_le_one
        · exact (hf_lt_one d).le)⟩
  let φ : ↥K₀ → I := fun s ↦ ⟨φR s, hφR_mem s⟩
  have hφ_zero : φ s₀ = 0 := by
    apply Subtype.ext
    change φR s₀ = 0
    have hcut : cutSet s₀ = {0} := by
      ext r
      simp only [cutSet, mem_insert_iff, mem_image, mem_ofPred_eq, mem_singleton_iff,
        or_iff_left_iff_imp]
      rintro ⟨d, hd, _⟩
      exact absurd hd (hD_sub d).1.not_ge
    rw [show φR s₀ = sSup (cutSet s₀) from rfl, hcut, csSup_singleton]
  have hφ_one : φ s₁ = 1 := by
    apply Subtype.ext
    refine le_antisymm (hφR_mem s₁).2 ?_
    refine le_of_forall_lt fun r hr ↦ ?_
    let m : ℝ := max r 0
    have hm_lt : m < 1 := max_lt hr zero_lt_one
    obtain ⟨q, hmq, hq1⟩ := exists_rat_btwn hm_lt
    have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
      ⟨by exact_mod_cast (le_max_right r 0).trans_lt hmq, by exact_mod_cast hq1⟩
    let d : ↥D := e.symm ⟨q, hq_mem⟩
    have hfd : f d = (q : ℝ) := by simp [f, d]
    have hd_mem : f d ∈ cutSet s₁ := Or.inr ⟨d, (hD_sub d).2.le, rfl⟩
    exact ((le_max_left r 0).trans_lt hmq).trans_le (hfd ▸ le_csSup (hcut_bdd s₁) hd_mem)
  have hφ_strict : StrictMono φ := by
    intro a b hab
    rw [← Subtype.coe_lt_coe]
    obtain ⟨d₁, ha₁, h₁b⟩ := hD_btwn a b hab
    obtain ⟨d₂, h₁₂, h₂b⟩ := hD_btwn d₁.val b h₁b
    have hle₁ : φR a ≤ f d₁ := csSup_le (insert_nonempty 0 _) (by
      rintro r (rfl | ⟨d, hd, rfl⟩)
      · exact (hf_pos d₁).le
      · exact (hf_strict (Subtype.coe_lt_coe.mp (hd.trans_lt ha₁))).le)
    have hle₂ : f d₂ ≤ φR b := le_csSup (hcut_bdd b) (Or.inr ⟨d₂, h₂b.le, rfl⟩)
    exact (hle₁.trans_lt (hf_strict h₁₂)).trans_le hle₂
  have hφ_surj : Surjective φ := by
    intro r
    rcases eq_or_lt_of_le r.property.1 with hr0 | hr0
    · exact ⟨s₀, hφ_zero.trans (Subtype.ext hr0)⟩
    rcases eq_or_lt_of_le r.property.2 with hr1 | hr1
    · exact ⟨s₁, hφ_one.trans (Subtype.ext hr1.symm)⟩
    let A : Set I := {x : I | ∃ d : ↥D, d.val.val = x ∧ f d < (r : ℝ)}
    have hA_ne : A.Nonempty := by
      obtain ⟨q, h0q, hqr⟩ := exists_rat_btwn hr0
      have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
        ⟨by exact_mod_cast h0q, by exact_mod_cast hqr.trans hr1⟩
      let d : ↥D := e.symm ⟨q, hq_mem⟩
      exact ⟨d.val.val, d, rfl, by simpa [f, d] using hqr⟩
    have hA_bdd : BddAbove A := ⟨1, fun x _ ↦ x.property.2⟩
    let t : I := sSup A
    have htK : t ∈ K := by
      have hsubK : A ⊆ K := by rintro _ ⟨d, rfl, -⟩; exact hK₀K d.val.property
      exact hKclosed.closure_subset_iff.mpr hsubK (csSup_mem_closure hA_ne hA_bdd)
    let s : ↥K₀ := π ⟨t, htK⟩
    refine ⟨s, Subtype.ext (le_antisymm ?_ ?_)⟩
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨d, hd, rfl⟩)
      · exact r.property.1
      · by_contra hgt
        push Not at hgt
        obtain ⟨q, hrq, hqf⟩ := exists_rat_btwn hgt
        have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
          ⟨by exact_mod_cast hr0.trans hrq, by exact_mod_cast hqf.trans (hf_lt_one d)⟩
        let d₀ : ↥D := e.symm ⟨q, hq_mem⟩
        have hfd₀ : f d₀ = (q : ℝ) := by simp [f, d₀]
        have hd₀_lt : d₀ < d := hf_strict.lt_iff_lt.mp (hfd₀.symm ▸ hqf)
        have hd₀_lt_t : d₀.val.val < t :=
          (show d₀.val.val < d.val.val from hd₀_lt).trans_le
            ((show d.val.val ≤ s.val from hd).trans (hπ_le ⟨t, htK⟩))
        obtain ⟨x, ⟨d', rfl, hd'r⟩, hd₀x⟩ := exists_lt_of_lt_csSup hA_ne hd₀_lt_t
        have hlt_f : f d₀ < f d' := hf_strict (show d₀ < d' from hd₀x)
        linarith
    · refine le_of_forall_lt fun r' hr' ↦ ?_
      let m : ℝ := max 0 r'
      have hmr : m < (r : ℝ) := max_lt hr0 hr'
      obtain ⟨q, hmq, hqr⟩ := exists_rat_btwn hmr
      have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
        ⟨by exact_mod_cast (le_max_left 0 r').trans_lt hmq, by exact_mod_cast hqr.trans hr1⟩
      let d : ↥D := e.symm ⟨q, hq_mem⟩
      have hfd : f d = (q : ℝ) := by simp [f, d]
      have hd_le_t : d.val.val ≤ t := le_csSup hA_bdd ⟨d, rfl, hfd.symm ▸ hqr⟩
      have hd_le_s : d.val ≤ s := by
        have h := hπ_mono (show (⟨d.val.val, hK₀K d.val.property⟩ : ↥K) ≤ ⟨t, htK⟩ from hd_le_t)
        rwa [hπ_self d.val] at h
      exact ((le_max_right 0 r').trans_lt hmq).trans_le
        (hfd ▸ le_csSup (hcut_bdd s) (Or.inr ⟨d, hd_le_s, rfl⟩))
  exact ⟨φ, hφ_strict, hφ_surj, hφ_zero, hφ_one⟩

private lemma continuous_to_orderTopology {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [LinearOrder Z] [OrderTopology Z] {f : Y → Z}
    (hopen : ∀ r : Z, IsOpen (f ⁻¹' Ioi r) ∧ IsOpen (f ⁻¹' Iio r)) : Continuous f := by
  rw [OrderTopology.topology_eq_generate_intervals (α := Z), continuous_generateFrom_iff]
  rintro S ⟨r, rfl | rfl⟩
  · exact (hopen r).1
  · exact (hopen r).2

private lemma exists_continuous_order_factor [T2Space X] (hxy : x ≠ y) (γ : Path x y)
    {U : Set I} (hU : IsLoopOpen γ U)
    (hmax : ∀ ⦃s t : I⦄, s < t → s ∉ U → t ∉ U → (γ s = γ t ↔ Ioo s t ⊆ U)) :
    ∃ (p : ↥(Uᶜ : Set I) → I), Continuous p ∧ Surjective p ∧
      p ⟨0, hU.2.1⟩ = 0 ∧ p ⟨1, hU.2.2.1⟩ = 1 ∧
      ∀ s t : ↥(Uᶜ : Set I), p s = p t ↔ γ s.val = γ t.val := by
  classical
  let K : Set I := Uᶜ
  let K₀ : Set I := {s : I | s ∈ K ∧ ∀ t ∈ K, γ t = γ s → s ≤ t}
  have hKclosed : IsClosed K := hU.1.isClosed_compl
  have hK₀K : K₀ ⊆ K := fun _ hs ↦ hs.1
  have hfiber_least : ∀ t : ↥K, ∃ s : ↥K₀, γ s.val = γ t.val := fun t ↦ by
    have hclosed : IsClosed {s : I | s ∈ K ∧ γ s = γ t.val} :=
      hKclosed.inter (isClosed_singleton.preimage γ.continuous)
    obtain ⟨s, ⟨hsK, hsγ⟩, hsmin⟩ := hclosed.isCompact.exists_isLeast ⟨t.val, t.property, rfl⟩
    exact ⟨⟨s, hsK, fun u hu huγ ↦ hsmin ⟨hu, huγ.trans hsγ⟩⟩, hsγ⟩
  let π : ↥K → ↥K₀ := fun t ↦ Classical.choose (hfiber_least t)
  have hπ_γ : ∀ t : ↥K, γ (π t).val = γ t.val := fun t ↦ Classical.choose_spec (hfiber_least t)
  have hπ_le : ∀ t : ↥K, (π t).val ≤ t.val :=
      fun t ↦ (π t).property.2 t.val t.property (hπ_γ t).symm
  have hπ_eq_self : ∀ s : ↥K₀, π ⟨s.val, hK₀K s.property⟩ = s := fun s ↦ by
    apply Subtype.ext
    exact le_antisymm (hπ_le ⟨s.val, s.property.1⟩) (s.property.2 (π ⟨s.val, s.property.1⟩).val
        (π ⟨s.val, s.property.1⟩).property.1 (hπ_γ _))
  have hπ_eq_iff : ∀ s t : ↥K, π s = π t ↔ γ s.val = γ t.val := fun s t ↦ by
    constructor
    · intro h; rw [← hπ_γ s, ← hπ_γ t, h]
    · intro h
      apply Subtype.ext
      exact le_antisymm
        ((π s).property.2 (π t).val (π t).property.1 ((hπ_γ t).trans (h.symm.trans (hπ_γ s).symm)))
        ((π t).property.2 (π s).val (π s).property.1 ((hπ_γ s).trans (h.trans (hπ_γ t).symm)))
  have hπ_mono : Monotone π := by
    intro s t hst
    change (π s).val ≤ (π t).val
    by_contra hgt
    push Not at hgt
    have hlt : (π t).val < t.val := hgt.trans_le ((hπ_le s).trans hst)
    have hIoo : Ioo (π t).val t.val ⊆ U := (hmax hlt (π t).property.1 t.property).mp (hπ_γ t)
    rcases eq_or_lt_of_le ((hπ_le s).trans hst) with heq | hlt'
    · have hγst : γ s.val = γ t.val := (hπ_γ s).symm.trans (congrArg γ heq)
      have hπeq : π s = π t := (hπ_eq_iff s t).mpr hγst
      exact hgt.ne (congrArg Subtype.val hπeq.symm)
    · exact (π s).property.1 (hIoo ⟨hgt, hlt'⟩)
  let s₀ : ↥K₀ := ⟨0, hU.2.1, fun t _ _ ↦ t.property.1⟩
  let s₁ : ↥K₀ := π ⟨1, hU.2.2.1⟩
  have hs₀_le : ∀ s : ↥K₀, s₀ ≤ s := fun s ↦ s.val.property.1
  have hs_le_s₁ : ∀ s : ↥K₀, s ≤ s₁ := fun s ↦ by
    have h := hπ_mono (show (⟨s.val, s.property.1⟩ : ↥K) ≤ ⟨1, hU.2.2.1⟩ from s.val.property.2)
    rwa [hπ_eq_self s] at h
  have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne (hs₀_le s₁) fun h ↦ by
    have h01 : γ 0 = γ 1 := by
      calc γ 0 = γ s₀.val := rfl
        _ = γ s₁.val := congrArg (fun u : ↥K₀ ↦ γ u.val) h
        _ = γ 1 := hπ_γ ⟨1, hU.2.2.1⟩
    exact hxy (γ.source.symm.trans (h01.trans γ.target))
  have hK₀_dense : ∀ a b : ↥K₀, a < b → ∃ c : ↥K₀, a < c ∧ c < b := by
    intro a b hab
    have hne : γ a.val ≠ γ b.val := fun h ↦ hab.not_ge (b.property.2 a.val a.property.1 h)
    have hnot : ¬ Ioo a.val b.val ⊆ U := fun h ↦ hne ((hmax hab a.property.1 b.property.1).mpr h)
    rw [not_subset] at hnot
    obtain ⟨t, ⟨hat, htb⟩, htK⟩ := hnot
    by_cases hta : γ t = γ a.val
    · have hnot' : ¬ Ioo t b.val ⊆ U :=
        fun h ↦ hne (hta.symm.trans ((hmax htb htK b.property.1).mpr h))
      rw [not_subset] at hnot'
      obtain ⟨t', ⟨htt', ht'b⟩, ht'K⟩ := hnot'
      refine ⟨π ⟨t', ht'K⟩, ?_, (hπ_le ⟨t', ht'K⟩).trans_lt ht'b⟩
      refine lt_of_le_of_ne ?_ fun heq ↦ ?_
      · have h := hπ_mono (show (⟨a.val, a.property.1⟩ : ↥K) ≤ ⟨t', ht'K⟩ from (hat.trans htt').le)
        rwa [hπ_eq_self a] at h
      · have hγeq : γ a.val = γ t' :=
          (congrArg (fun u : ↥K₀ ↦ γ u.val) heq).trans (hπ_γ ⟨t', ht'K⟩)
        exact htK ((hmax (hat.trans htt') a.property.1 ht'K).mp hγeq ⟨hat, htt'⟩)
    · refine ⟨π ⟨t, htK⟩, ?_, (hπ_le ⟨t, htK⟩).trans_lt htb⟩
      refine lt_of_le_of_ne ?_ fun heq ↦ hta ?_
      · have h := hπ_mono (show (⟨a.val, a.property.1⟩ : ↥K) ≤ ⟨t, htK⟩ from hat.le)
        rwa [hπ_eq_self a] at h
      · exact (hπ_γ ⟨t, htK⟩).symm.trans (congrArg (fun u : ↥K₀ ↦ γ u.val) heq.symm)
  let hit : ℚ × ℚ → Set ↥K₀ := fun pq ↦
    {s : ↥K₀ | s₀ < s ∧ s < s₁ ∧ (pq.1 : ℝ) < (s.val : ℝ) ∧ (s.val : ℝ) < (pq.2 : ℝ)}
  let D : Set ↥K₀ :=
    {s : ↥K₀ | ∃ pq : ℚ × ℚ, ∃ h : (hit pq).Nonempty, s = Classical.choose h}
  have hD_cnt : Countable ↥D := by
    let g : {pq : ℚ × ℚ // (hit pq).Nonempty} → ↥D :=
      fun x ↦ ⟨Classical.choose x.property, x.val, x.property, rfl⟩
    have hg : Surjective g := fun ⟨s, pq, h, hs⟩ ↦ ⟨⟨pq, h⟩, Subtype.ext hs.symm⟩
    exact hg.countable
  have hD_sub : ∀ d : ↥D, s₀ < d.val ∧ d.val < s₁ := by
    rintro ⟨s, pq, h, rfl⟩
    exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  have hD_btwn : ∀ a b : ↥K₀, a < b → ∃ d : ↥D, a < d.val ∧ d.val < b := by
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := hK₀_dense a b hab
    obtain ⟨p, hap, hpc⟩ := exists_rat_btwn (show (a.val : ℝ) < (c.val : ℝ) from hac)
    obtain ⟨q, hcq, hqb⟩ := exists_rat_btwn (show (c.val : ℝ) < (b.val : ℝ) from hcb)
    have hne : (hit (p, q)).Nonempty :=
      ⟨c, (hs₀_le a).trans_lt hac, hcb.trans_le (hs_le_s₁ b), hpc, hcq⟩
    let d : ↥D := ⟨Classical.choose hne, (p, q), hne, rfl⟩
    have hd := Classical.choose_spec hne
    exact ⟨d, show (a.val : ℝ) < (d.val.val : ℝ) from hap.trans hd.2.2.1,
      show (d.val.val : ℝ) < (b.val : ℝ) from hd.2.2.2.trans hqb⟩
  obtain ⟨φ, hφ_strict, hφ_surj, hφ_zero, hφ_one⟩ :=
    exists_strictMono_surj_unitInterval hKclosed hK₀K hπ_mono hπ_le hπ_eq_self hs₀_lt_s₁
      hD_cnt hD_sub hD_btwn
  let p : ↥K → I := fun t ↦ φ (π t)
  have hp_surj : Surjective p := fun r ↦
    let ⟨s, hs⟩ := hφ_surj r
    ⟨⟨s.val, s.property.1⟩, by dsimp only [p]; rw [hπ_eq_self s, hs]⟩
  have hp_cont : Continuous p := by
    refine continuous_to_orderTopology fun r ↦ ?_
    obtain ⟨s, rfl⟩ := hφ_surj r
    constructor
    · rw [← isClosed_compl_iff]
      have hclosed : IsClosed {t : I | t ∈ K ∧ γ t = γ s.val} :=
        hKclosed.inter (isClosed_singleton.preimage γ.continuous)
      obtain ⟨tMax, ⟨htMaxK, htMaxγ⟩, htMax_ge⟩ :=
        hclosed.isCompact.exists_isGreatest ⟨s.val, s.property.1, rfl⟩
      have hpre : (p ⁻¹' Ioi (φ s))ᶜ = Subtype.val ⁻¹' Iic tMax := by
        ext t
        simp only [mem_compl_iff, mem_preimage, mem_Ioi, not_lt, mem_Iic, p, hφ_strict.le_iff_le]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact htMax_ge ⟨t.property, (hπ_γ t).symm.trans (congrArg (fun u : ↥K₀ ↦ γ u.val) heq)⟩
          · have hts : t.val ≤ s.val := by
              by_contra hgt
              push Not at hgt
              have h := hπ_mono (show (⟨s.val, s.property.1⟩ : ↥K) ≤ t from hgt.le)
              rw [hπ_eq_self s] at h
              exact hlt.not_ge h
            exact hts.trans (htMax_ge ⟨s.property.1, rfl⟩)
        · intro hle
          have h := hπ_mono (show t ≤ ⟨tMax, htMaxK⟩ from hle)
          have hπ_max : π ⟨tMax, htMaxK⟩ = s := by
            have := (hπ_eq_iff ⟨tMax, htMaxK⟩ ⟨s.val, s.property.1⟩).mpr htMaxγ
            rwa [hπ_eq_self s] at this
          exact h.trans_eq hπ_max
      rw [hpre]
      exact isClosed_Iic.preimage continuous_subtypeVal
    · rw [← isClosed_compl_iff]
      have hpre : (p ⁻¹' Iio (φ s))ᶜ = Subtype.val ⁻¹' Ici s.val := by
        ext t
        simp only [mem_compl_iff, mem_preimage, mem_Iio, not_lt, mem_Ici, p, hφ_strict.le_iff_le]
        constructor
        · intro hle
          exact (show s.val ≤ (π t).val from hle).trans (hπ_le t)
        · intro hle
          have h := hπ_mono (show (⟨s.val, s.property.1⟩ : ↥K) ≤ t from hle)
          rwa [hπ_eq_self s] at h
      rw [hpre]
      exact isClosed_Ici.preimage continuous_subtypeVal
  refine ⟨p, hp_cont, hp_surj, ?_, hφ_one, fun s t ↦ ?_⟩
  · dsimp only [p]
    have h0 : π ⟨0, hU.2.1⟩ = s₀ := hπ_eq_self s₀
    rw [h0, hφ_zero]
  · simp only [p, hφ_strict.injective.eq_iff, hπ_eq_iff]

end ArcExtraction

section ArcExtractionHausdorff

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-- **Path-to-arc extraction in Hausdorff spaces** (Mazurkiewicz--Moore / Diestel--Kühn):
every path `γ : Path x y` between distinct points `x ≠ y` in a Hausdorff space contains an
injective path `α : Path x y` with `Set.range α ⊆ Set.range γ`. -/
theorem exists_injective_of_ne (hxy : x ≠ y) (γ : Path x y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ range γ := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_maximal_isLoopOpen γ
  obtain ⟨p, hp_cont, hp_surj, hp0, hp1, hp_eq⟩ :=
    exists_continuous_order_factor hxy γ hU hmax
  have : CompactSpace ↥(Uᶜ : Set I) :=
    isCompact_iff_compactSpace.mp hU.1.isClosed_compl.isCompact
  have hp_quot : IsQuotientMap p := hp_cont.isClosedMap.isQuotientMap hp_cont hp_surj
  let g : I → X := fun r ↦ γ (Classical.choose (hp_surj r)).val
  have hgp : g ∘ p = fun t : ↥(Uᶜ : Set I) ↦ γ t.val := by
    funext t
    exact (hp_eq _ t).mp (Classical.choose_spec (hp_surj (p t)))
  have hg_cont : Continuous g := by
    rw [hp_quot.continuous_iff, hgp]
    exact γ.continuous.comp continuous_subtypeVal
  have hg0 : g 0 = x := by
    have h := congrFun hgp ⟨0, hU.2.1⟩
    simp only [comp_apply, hp0] at h
    exact h.trans γ.source
  have hg1 : g 1 = y := by
    have h := congrFun hgp ⟨1, hU.2.2.1⟩
    simp only [comp_apply, hp1] at h
    exact h.trans γ.target
  refine ⟨⟨⟨g, hg_cont⟩, hg0, hg1⟩, ?_, ?_⟩
  · intro r₁ r₂ hr
    have h1 := Classical.choose_spec (hp_surj r₁)
    have h2 := Classical.choose_spec (hp_surj r₂)
    exact h1.symm.trans (((hp_eq _ _).mpr hr).trans h2)
  · rintro _ ⟨r, rfl⟩
    exact mem_range_self _

end ArcExtractionHausdorff

/-! ### Two distinct arcs yield a Jordan curve -/

section TwoArcsJordanCurve

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

private lemma exists_isJordanCurve_of_not_subset {α₁ α₂ : Path x y}
    (h₁ : Injective α₁) (h₂ : Injective α₂) (hnot : ¬ range α₁ ⊆ range α₂) :
    ∃ C : Set X, C ⊆ range α₁ ∪ range α₂ ∧ TauCeti.IsJordanCurve C := by
  rw [not_subset] at hnot
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hnot
  have hF : IsClosed (range α₂) := (α₂.isClosedEmbedding_of_injective h₂).isClosed_range
  have h0F : (0 : I) ∈ α₁ ⁻¹' range α₂ ∩ Iic t₀ :=
    ⟨by simp [α₁.source], t₀.property.1⟩
  have h1F : (1 : I) ∈ α₁ ⁻¹' range α₂ ∩ Ici t₀ :=
    ⟨by simp [α₁.target], t₀.property.2⟩
  obtain ⟨a, ⟨haF, ha_le⟩, ha_max⟩ :=
    ((hF.preimage α₁.continuous).inter isClosed_Iic).isCompact.exists_isGreatest ⟨0, h0F⟩
  obtain ⟨b, ⟨hbF, hb_ge⟩, hb_min⟩ :=
    ((hF.preimage α₁.continuous).inter isClosed_Ici).isCompact.exists_isLeast ⟨1, h1F⟩
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_le fun h ↦ ht₀ (h ▸ haF)
  have hb_gt : t₀ < b := lt_of_le_of_ne hb_ge fun h ↦ ht₀ (h.symm ▸ hbF)
  have hab : a < b := ha_lt.trans hb_gt
  have hIoo_disj : ∀ t ∈ Ioo a b, α₁ t ∉ range α₂ := by
    rintro t ⟨hat, htb⟩ htF
    rcases le_or_gt t t₀ with hle | hgt
    · exact hat.not_ge (ha_max ⟨htF, hle⟩)
    · exact htb.not_ge (hb_min ⟨htF, hgt.le⟩)
  obtain ⟨sa, hsa⟩ := haF
  obtain ⟨sb, hsb⟩ := hbF
  have hsab : sa ≠ sb := fun h ↦ hab.ne (h₁ (hsa.symm.trans ((congrArg α₂ h).trans hsb)))
  let γ₁ : Path (α₁ a) (α₁ b) := α₁.subpath a b
  let γ₂ : Path (α₁ a) (α₁ b) := (α₂.subpath sa sb).cast hsa.symm hsb.symm
  have hγ₁ : Injective γ₁ := (injective_subpath_iff h₁ a b).mpr hab.ne
  have hγ₂ : Injective γ₂ :=
    (injective_cast_iff _ _ _).mpr ((injective_subpath_iff h₂ sa sb).mpr hsab)
  have hγ₁_sub : range γ₁ ⊆ range α₁ := by
    rintro _ ⟨u, rfl⟩; exact mem_range_self _
  have hγ₂_sub : range γ₂ ⊆ range α₂ := by
    rintro _ ⟨u, rfl⟩; exact mem_range_self _
  have hmeet : range γ₁ ∩ range γ₂ = {α₁ a, α₁ b} := by
    apply Subset.antisymm
    · rintro z ⟨⟨u, rfl⟩, hz₂⟩
      have hu_mem : Icc.convexComb a b u ∈ Icc a b := by
        constructor
        · rw [← Subtype.coe_le_coe, Icc.coe_convexComb]
          nlinarith [u.property.1, u.property.2, show (a : ℝ) ≤ b from hab.le]
        · rw [← Subtype.coe_le_coe, Icc.coe_convexComb]
          nlinarith [u.property.1, u.property.2, show (a : ℝ) ≤ b from hab.le]
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu_mem with h | h | h
      · exact Or.inl (congrArg α₁ h)
      · exact Or.inr (congrArg α₁ h)
      · exact (hIoo_disj _ h (hγ₂_sub hz₂)).elim
    · rintro z (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, γ₂.source_mem_range⟩
      · exact ⟨γ₁.target_mem_range, γ₂.target_mem_range⟩
  exact ⟨range γ₁ ∪ range γ₂, union_subset_union hγ₁_sub hγ₂_sub,
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ₁ hγ₂ hmeet⟩

/-- Two injective paths `α₁, α₂ : Path x y` with the same endpoints and distinct ranges in a
Hausdorff space contain a Jordan curve inside `Set.range α₁ ∪ Set.range α₂`. -/
theorem exists_isJordanCurve_of_range_ne {α₁ α₂ : Path x y}
    (h₁ : Injective α₁) (h₂ : Injective α₂) (hne : range α₁ ≠ range α₂) :
    ∃ C : Set X, C ⊆ range α₁ ∪ range α₂ ∧ TauCeti.IsJordanCurve C := by
  by_cases hsub : range α₁ ⊆ range α₂
  · have hnot : ¬ range α₂ ⊆ range α₁ := fun h ↦ hne (Subset.antisymm hsub h)
    obtain ⟨C, hC_sub, hC_jc⟩ := exists_isJordanCurve_of_not_subset h₂ h₁ hnot
    exact ⟨C, hC_sub.trans (union_comm _ _).subset, hC_jc⟩
  · exact exists_isJordanCurve_of_not_subset h₁ h₂ hsub

end TwoArcsJordanCurve

/-! ### Unique arcs and initial-segment rigidity in circle-free subspaces -/

section CircleFreeRigidity

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Y : Set X} {x y : X}

/-- In a circle-free subset `Y` of a Hausdorff space (containing no Jordan curve), any two
injective paths with the same endpoints inside `Y` have equal ranges. -/
theorem range_eq_of_no_isJordanCurve (hno : ∀ C ⊆ Y, ¬ TauCeti.IsJordanCurve C)
    {α₁ α₂ : Path x y} (h₁ : Injective α₁) (h₂ : Injective α₂)
    (hY₁ : range α₁ ⊆ Y) (hY₂ : range α₂ ⊆ Y) :
    range α₁ = range α₂ := by
  by_contra hne
  obtain ⟨C, hC_sub, hC_jc⟩ := exists_isJordanCurve_of_range_ne h₁ h₂ hne
  exact hno C (hC_sub.trans (union_subset hY₁ hY₂)) hC_jc

/-- In a circle-free subset `Y` of a Hausdorff space, if `A : Path x y` is an injective arc in `Y`,
`0 < τ`, and `B : Path (A τ) x` is an injective arc in `Y`, then:
1. `Set.range B = A '' Set.Iic τ`, and
2. `B` traverses `A '' Set.Iic τ` strictly backwards: `s₁ < s₂` with `B s₁ = A t₁` and
   `B s₂ = A t₂` implies `t₂ < t₁`. -/
theorem arc_to_source_initial_segment_of_no_isJordanCurve
    (hno : ∀ C ⊆ Y, ¬ TauCeti.IsJordanCurve C)
    {A : Path x y} (hA : Injective A) (hAY : range A ⊆ Y)
    {τ : I} (hτ : 0 < τ) {B : Path (A τ) x} (hB : Injective B) (hBY : range B ⊆ Y) :
    range B = A '' Iic τ ∧
      ∀ ⦃s₁ s₂ t₁ t₂ : I⦄, s₁ < s₂ → B s₁ = A t₁ → B s₂ = A t₂ → t₂ < t₁ := by
  let A₀ : Path (A τ) x := (A.subpath 0 τ).symm.cast rfl A.source.symm
  have hA₀_inj : Injective A₀ :=
    (injective_cast_iff _ _ _).mpr (injective_symm_iff.mpr
      ((injective_subpath_iff hA 0 τ).mpr hτ.ne))
  have hA₀_range : range A₀ = A '' Iic τ := by
    ext z
    simp only [A₀, Path.cast_coe, Path.symm_range, mem_range, mem_image, mem_Iic]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨Icc.convexComb 0 τ u, ?_, rfl⟩
      rw [← Subtype.coe_le_coe, Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
      exact mul_le_of_le_one_left τ.property.1 u.property.2
    · rintro ⟨t, ht, rfl⟩
      let u : I := ⟨(t : ℝ) / τ, div_nonneg t.property.1 τ.property.1,
        div_le_one_of_le₀ (show (t : ℝ) ≤ τ from ht) τ.property.1⟩
      refine ⟨u, congrArg A (Subtype.ext ?_)⟩
      simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add, u]
      exact div_mul_cancel₀ (t : ℝ) (show (0 : ℝ) < τ from hτ).ne'
  have hA₀_sub : range A₀ ⊆ Y := by
    rw [hA₀_range]
    exact (image_subset_range A (Iic τ)).trans hAY
  have hrange : range A₀ = range B :=
    range_eq_of_no_isJordanCurve hno hA₀_inj hB hA₀_sub hBY
  refine ⟨hrange.symm.trans hA₀_range, ?_⟩
  let φ : I ≃ₜ I := arcReparamHomeomorph hA₀_inj hB hrange
  have hφ_strict : StrictMono φ := strictMono_arcReparamHomeomorph hA₀_inj hB hrange
  intro s₁ s₂ t₁ t₂ hs h1 h2
  have ht₁ : t₁ = Icc.convexComb 0 τ (σ (φ s₁)) :=
    hA (h1.symm.trans (apply_arcReparamHomeomorph hA₀_inj hB hrange s₁).symm)
  have ht₂ : t₂ = Icc.convexComb 0 τ (σ (φ s₂)) :=
    hA (h2.symm.trans (apply_arcReparamHomeomorph hA₀_inj hB hrange s₂).symm)
  rw [ht₁, ht₂, ← Subtype.coe_lt_coe]
  simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
  have hσ : (σ (φ s₂) : ℝ) < σ (φ s₁) := unitInterval.strictAnti_symm (hφ_strict hs)
  exact mul_lt_mul_of_pos_right hσ (show (0 : ℝ) < τ from hτ)

end CircleFreeRigidity

/-! ### Nontrivial witnesses on `ℝ` and `Circle` -/

section Witnesses

private lemma isConnected_compl_singleton_circle (z : Circle) :
    IsConnected ({z}ᶜ : Set Circle) := by
  let f : ℝ → Circle := fun t ↦ Circle.exp (2 * Real.pi * t) * z
  have hcont : Continuous f :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const
  have himg : f '' Ioo (0 : ℝ) 1 = ({z}ᶜ : Set Circle) := by
    ext w
    simp only [mem_image, mem_Ioo, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ hEq
      have hexp : Circle.exp (2 * Real.pi * t) = 1 :=
        mul_right_cancel (b := z) (by simpa [f] using hEq)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have htn : t = n := mul_left_cancel₀ h2pi (by linarith)
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (htn ▸ ht0 : (0 : ℝ) < n)
      have hn1 : n < 1 := by exact_mod_cast (htn ▸ ht1 : (n : ℝ) < 1)
      omega
    · intro hw
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let θ : ℝ := Circle.angleDiff z w
      have hθ0 : 0 < θ := lt_of_le_of_ne (Circle.angleDiff_nonneg z w) fun h ↦ by
        have hzw := Circle.exp_angleDiff_mul (x := z) (y := w)
        change Circle.exp θ * z = w at hzw
        rw [← h, Circle.exp_zero, one_mul] at hzw
        exact hw hzw.symm
      have hθ1 : θ < 2 * Real.pi := Circle.angleDiff_lt_two_pi z w
      refine ⟨θ / (2 * Real.pi), ⟨div_pos hθ0 h2pi, (div_lt_one h2pi).mpr hθ1⟩, ?_⟩
      dsimp only [f]
      rw [mul_div_cancel₀ _ h2pi.ne']
      exact Circle.exp_angleDiff_mul (x := z) (y := w)
  rw [← himg]
  exact (isConnected_Ioo zero_lt_one).image f hcont.continuousOn

private lemma not_isJordanCurve_real (C : Set ℝ) : ¬ TauCeti.IsJordanCurve C := by
  intro hC
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  obtain ⟨a, haC, ha_le⟩ := hC.isCompact.exists_isLeast hC.nonempty
  obtain ⟨b, hbC, hb_ge⟩ := hC.isCompact.exists_isGreatest hC.nonempty
  have hab : a < b := by
    refine lt_of_le_of_ne (ha_le hbC) fun heq ↦ hC.not_subsingleton fun x hx y hy ↦ ?_
    have hx' : x = a := le_antisymm ((hb_ge hx).trans_eq heq.symm) (ha_le hx)
    have hy' : y = a := le_antisymm ((hb_ge hy).trans_eq heq.symm) (ha_le hy)
    exact hx'.trans hy'.symm
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hmC : m ∈ C := hC.isConnected.isPreconnected.Icc_subset haC hbC ⟨ham.le, hmb.le⟩
  have hconn : IsPreconnected (C \ {m}) := by
    have hcirc := (isConnected_compl_singleton_circle (e ⟨m, hmC⟩)).isPreconnected
    have himg : ((↑) : ↥C → ℝ) '' (e.symm '' ({e ⟨m, hmC⟩}ᶜ : Set Circle)) = C \ {m} := by
      ext r
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro ⟨⟨r', hr'⟩, ⟨w, hw, hw'⟩, rfl⟩
        refine ⟨hr', fun hrm ↦ hw ?_⟩
        have : e.symm w = ⟨m, hmC⟩ := hw'.trans (Subtype.ext hrm)
        exact e.symm_apply_eq.mp this
      · rintro ⟨hrC, hrm⟩
        refine ⟨⟨r, hrC⟩, ⟨e ⟨r, hrC⟩, fun h ↦ hrm ?_, e.symm_apply_apply _⟩, rfl⟩
        exact congrArg Subtype.val (e.injective h)
    rw [← himg]
    exact (hcirc.image e.symm e.symm.continuous.continuousOn).image _
      continuous_subtypeVal.continuousOn
  have hcov : C \ {m} ⊆ Iio m ∪ Ioi m := fun r hr ↦ lt_or_gt_of_ne hr.2
  have ha_mem : ((C \ {m}) ∩ Iio m).Nonempty := ⟨a, ⟨haC, ham.ne⟩, ham⟩
  have hb_mem : ((C \ {m}) ∩ Ioi m).Nonempty := ⟨b, ⟨hbC, hmb.ne'⟩, hmb⟩
  obtain ⟨r, _, hr1, hr2⟩ := hconn (Iio m) (Ioi m) isOpen_Iio isOpen_Ioi hcov ha_mem hb_mem
  exact lt_asymm hr1 hr2

/-- Positive `[Nontrivial ℝ]` witness: `Set.Icc (0 : ℝ) 1` contains no Jordan curve, and every
injective path from `0` to `1` inside `Set.Icc (0 : ℝ) 1` has range equal to
`Set.Icc (0 : ℝ) 1`. -/
theorem no_isJordanCurve_Icc_and_unique_arc_real :
    (∀ C ⊆ Icc (0 : ℝ) 1, ¬ TauCeti.IsJordanCurve C) ∧
      ∀ α : Path (0 : ℝ) 1, Injective α → range α ⊆ Icc (0 : ℝ) 1 →
        range α = Icc (0 : ℝ) 1 := by
  have hno : ∀ C ⊆ Icc (0 : ℝ) 1, ¬ TauCeti.IsJordanCurve C := fun C _ ↦ not_isJordanCurve_real C
  refine ⟨hno, fun α hα hsub ↦ ?_⟩
  have heq := range_eq_of_no_isJordanCurve hno hα injective_unitArcPath hsub
    (by rw [range_unitArcPath])
  rwa [range_unitArcPath] at heq

/-- Negative/sharpness `[Nontrivial Circle]` witness: `Circle` is path-connected and admits two
injective paths from `1` to `-1` with distinct ranges, yielding a Jordan curve (and indeed
`TauCeti.IsJordanCurve Set.univ`). -/
theorem exists_distinct_arcs_circle :
    IsPathConnected (univ : Set Circle) ∧
      (∃ α₁ α₂ : Path (1 : Circle) (-1),
        Injective α₁ ∧ Injective α₂ ∧ range α₁ ≠ range α₂) ∧
      TauCeti.IsJordanCurve (univ : Set Circle) := by
  have hexp_pi : Circle.exp Real.pi = -1 := by
    apply Subtype.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  let α₁ : Path (1 : Circle) (-1) :=
    { toFun := fun t ↦ Circle.exp (Real.pi * t)
      continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
      source' := by simp
      target' := by simpa using hexp_pi }
  let α₂ : Path (1 : Circle) (-1) :=
    { toFun := fun t ↦ Circle.exp (-(Real.pi * t))
      continuous_toFun :=
        Circle.exp.continuous.comp ((continuous_const.mul continuous_subtypeVal).neg)
      source' := by simp
      target' := by simp [Circle.exp_neg, hexp_pi] }
  have hα₁ : Injective α₁ := by
    intro s t hst
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hst
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    have hdiff : (s : ℝ) - t = 2 * n := mul_left_cancel₀ hpi (by linarith)
    have hlo : (-1 : ℝ) ≤ 2 * n := by linarith [s.property.1, t.property.2]
    have hhi : (2 * n : ℝ) ≤ 1 := by linarith [s.property.2, t.property.1]
    have hn0 : n = 0 := by
      have h1 : (-1 : ℤ) ≤ 2 * n := by exact_mod_cast hlo
      have h2 : 2 * n ≤ (1 : ℤ) := by exact_mod_cast hhi
      omega
    exact Subtype.ext (by simp [hn0] at hdiff; linarith)
  have hα₂ : Injective α₂ := by
    intro s t hst
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hst
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    have hdiff : (t : ℝ) - s = 2 * n := mul_left_cancel₀ hpi (by linarith)
    have hlo : (-1 : ℝ) ≤ 2 * n := by linarith [s.property.2, t.property.1]
    have hhi : (2 * n : ℝ) ≤ 1 := by linarith [s.property.1, t.property.2]
    have hn0 : n = 0 := by
      have h1 : (-1 : ℤ) ≤ 2 * n := by exact_mod_cast hlo
      have h2 : 2 * n ≤ (1 : ℤ) := by exact_mod_cast hhi
      omega
    exact Subtype.ext (by simp [hn0] at hdiff; linarith)
  have hne : range α₁ ≠ range α₂ := by
    intro heq
    have hmem : α₁ ⟨1 / 2, by norm_num, by norm_num⟩ ∈ range α₂ :=
      heq ▸ mem_range_self _
    obtain ⟨t, ht⟩ := hmem
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) ht
    simp only [α₁, α₂, Path.coe_mk_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg] at him
    have hpos : (0 : ℝ) < Real.sin (Real.pi * (1 / 2 : ℝ)) := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact zero_lt_one
    have hnonneg : (0 : ℝ) ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
        (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
    linarith
  exact ⟨isPathConnected_univ, ⟨α₁, α₂, hα₁, hα₂, hne⟩,
    TauCeti.isJordanCurve_iff.mpr ⟨Homeomorph.Set.univ Circle⟩⟩

end Witnesses

end Path

namespace IsPathConnected

/-- Any two distinct points in a path-connected subset `Y` of a Hausdorff space are joined by an
injective path whose range lies inside `Y`. -/
theorem exists_injective_path {X : Type*} [TopologicalSpace X] [T2Space X]
    {Y : Set X} (hY : IsPathConnected Y) {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) (hxy : x ≠ y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ Y := by
  obtain ⟨γ, hγ⟩ := hY.joinedIn x hx y hy
  obtain ⟨α, hinj, hsub⟩ := γ.exists_injective_of_ne hxy
  exact ⟨α, hinj, hsub.trans (range_subset_iff.mpr hγ)⟩

end IsPathConnected

end
