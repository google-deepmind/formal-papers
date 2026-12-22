module

public import PaperLib.Topology.Baire.Pettis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Baire Decomposition, Multi-Translate Overlap, and the Category Quantifier

This module establishes four structural pillars of Baire category and descriptive set theory:

1. **$G_\delta$ kernels of Baire-measurable sets and Borel meagre envelopes**: every meagre set is
   covered by a countable union of closed nowhere dense sets (hence by a Borel meagre set in any
   `BorelSpace`), and every `BaireMeasurableSet` decomposes as $G \cup M$ for a $G_\delta$ kernel
   $G \subseteq s$ and a meagre remainder $M = s \setminus G$ (and dually as $F \setminus M$ for a
   countable union of closed sets $F \supseteq s$).
2. **Simultaneous multi-translate Piccard--Pettis overlap and progressions**: in any Baire
   topological group $G$, for every non-meagre `BaireMeasurableSet` $A \subseteq G$ and $k \in
   \mathbb{N}$, there exists a symmetric open neighborhood $V$ of $1$ such that
   $A \cap \bigcap_{i : \mathrm{Fin}\, k} u_i \cdot A$ remains non-meagre whenever all $u_i \in V$;
   consequently, for every $n \in \mathbb{N}$ there is a neighborhood $V \in \mathcal{N}(1)$ such
   that every $h \in V$ admits $x \in A$ with $x h^j \in A$ for all $j \le n$ (and additively
   $x + j \cdot h \in A$).
3. **The Novikov--Montgomery category quantifier theorem**: for Borel subsets $D \subseteq X \times
   Y$ of a Borel space $X$ and a second-countable Baire Borel space $Y$, localized meagreness
   $\{x \in X \mid \mathrm{IsMeagre}(U \cap D_x)\}$ ($U \subseteq Y$ open), section meagreness,
   section non-meagreness, and the category quantifier $\{x \in X \mid \forall^b y \in Y,\;
   (x, y) \in D\}$ are Borel in $X$, with symmetric vertical-section counterparts.
4. **Oxtoby's measure--category decomposition of $\mathbb{R}$ and concrete witnesses**: $\mathbb{R}$
   splits into a meagre Borel set $A$ and a disjoint dense $G_\delta$ Lebesgue null set $B$,
   complemented by positive and sharpness witnesses on $\mathbb{R}$, $\mathbb{Q}$, and
   $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `IsMeagre.exists_closed_isNowhereDense_iUnion_superset`, `IsMeagre.exists_measurableSet_superset`,
  `BaireMeasurableSet.exists_isGδ_subset_isMeagre_sdiff`,
  `BaireMeasurableSet.iff_exists_isGδ_union_isMeagre`,
  `BaireMeasurableSet.exists_iUnion_isClosed_superset_isMeagre_sdiff`,
  `BaireMeasurableSet.iff_exists_iUnion_isClosed_sdiff_isMeagre`,
  `BaireMeasurableSet.exists_isGδ_subset_not_isMeagre`: Borel meagre covers and Oxtoby's $G_\delta$
  and $F_\sigma$ characterizations of `BaireMeasurableSet`.
- `BaireMeasurableSet.exists_isOpen_symm_not_isMeagre_inter_iInter_smul`,
  `BaireMeasurableSet.exists_mem_nhds_one_forall_exists_mem_mul_pow`: `@[to_additive]` simultaneous
  multi-translate Piccard--Pettis overlap and progression neighborhoods.
- `BaireMeasurableSet.not_isMeagre_sdiff_iff_exists_countableBasis`,
  `BaireMeasurableSet.isMeagre_sdiff_iff_forall_countableBasis`,
  `MeasurableSet.isMeagre_inter_prodMk_left`, `MeasurableSet.not_isMeagre_inter_prodMk_left`,
  `MeasurableSet.isMeagre_prodMk_left`, `MeasurableSet.not_isMeagre_prodMk_left`,
  `MeasurableSet.eventually_residual_prodMk_left`,
  `MeasurableSet.isMeagre_inter_prodMk_right`, `MeasurableSet.not_isMeagre_inter_prodMk_right`,
  `MeasurableSet.isMeagre_prodMk_right`, `MeasurableSet.not_isMeagre_prodMk_right`,
  `MeasurableSet.eventually_residual_prodMk_right`: the Novikov--Montgomery category quantifier
  theorem for horizontal and vertical sections.
- `MeasureTheory.exists_dense_isGDelta_mem_residual_volume_zero` (with backward-compatible alias
  `MeasureTheory.exists_dense_isGδ_mem_residual_volume_zero`),
  `MeasureTheory.exists_disjoint_isGδ_isMeagre_and_volume_zero_univ`,
  `MeasureTheory.exists_disjoint_borel_isMeagre_and_volume_zero_univ`: Oxtoby's disjoint Borel
  measure--category decomposition of $\mathbb{R}$.
- `TopologicalSpace.isGδ_Ioo_sdiff_ratCast_range`,
  `TopologicalSpace.not_isMeagre_Ioo_sdiff_ratCast_range`,
  `TopologicalSpace.baireMeasurableSet_Ioo_sdiff_ratCast_union_singleton`,
  `TopologicalSpace.not_isOpen_Ioo_sdiff_ratCast_union_singleton`,
  `TopologicalSpace.not_isClosed_Ioo_sdiff_ratCast_union_singleton`,
  `TopologicalSpace.progression_mem_Ioo_union_singleton_of_abs_lt`,
  `TopologicalSpace.not_exists_progression_step_one_Ioo_union_singleton`,
  `TopologicalSpace.categoryQuantifierWitness`, `TopologicalSpace.categoryQuantifierWitness_def`,
  `TopologicalSpace.mem_categoryQuantifierWitness_iff`,
  `TopologicalSpace.measurableSet_categoryQuantifierWitness`,
  `TopologicalSpace.setOf_isMeagre_section_categoryQuantifierWitness`,
  `TopologicalSpace.setOf_not_isMeagre_section_categoryQuantifierWitness`,
  `TopologicalSpace.setOf_eventually_residual_section_categoryQuantifierWitness`,
  `TopologicalSpace.isMeagre_rat_subset`,
  `TopologicalSpace.exists_countableBasis_rat_not_iff_not_isMeagre_sdiff`,
  `TopologicalSpace.setOf_not_isMeagre_section_open_strip_rat_eq_empty`: concrete witnesses and
  sharpness checks on $\mathbb{R}$, $\mathbb{Q}$, and $\mathbb{R} \times \mathbb{R}$.

## References

* Marek Balcerzak, Michał Popławski, *Extending Theorems of Boros and Menzer*, arXiv:2603.25609
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology TopologicalSpace Pointwise
open scoped symmDiff ENNReal

/-! ### $G_\delta$ Kernels of Baire-Measurable Sets and Borel Meagre Covers -/

section GDeltaKernelAndBorelCover

variable {X : Type*} [TopologicalSpace X]

private lemma isMeagre_sdiff_of_residualEq {s t : Set X} (h : s =ᵇ t) : IsMeagre (s \ t) := by
  rw [IsMeagre]
  filter_upwards [Filter.eventuallyEqSet_iff.mp h] with x hx
  rintro ⟨hxs, hxt⟩
  exact hxt (hx.mp hxs)

/-- Every meagre subset of a topological space is contained in a countable union of closed nowhere
dense subsets. -/
theorem IsMeagre.exists_closed_isNowhereDense_iUnion_superset {s : Set X} (hs : IsMeagre s) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (∀ n, IsNowhereDense (F n)) ∧ s ⊆ ⋃ n, F n := by
  obtain ⟨S, hSnd, hSc, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hs
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, fun _ ↦ isNowhereDense_empty, ?_⟩
    simpa using hsub
  · obtain ⟨g, rfl⟩ := hSc.exists_eq_range hSne
    refine ⟨fun n ↦ closure (g n), fun _ ↦ isClosed_closure,
      fun n ↦ (hSnd (g n) (mem_range_self n)).closure, ?_⟩
    intro x hxs
    rcases mem_sUnion.mp (hsub hxs) with ⟨_, ⟨n, rfl⟩, hxn⟩
    exact mem_iUnion.mpr ⟨n, subset_closure hxn⟩

/-- In a Borel space, every meagre set is contained in a Borel-measurable meagre superset. -/
theorem IsMeagre.exists_measurableSet_superset [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : IsMeagre s) :
    ∃ B : Set X, MeasurableSet B ∧ s ⊆ B ∧ IsMeagre B := by
  obtain ⟨F, hFc, hFnd, hsub⟩ := hs.exists_closed_isNowhereDense_iUnion_superset
  refine ⟨⋃ n, F n, MeasurableSet.iUnion fun n ↦ (hFc n).measurableSet, hsub,
    isMeagre_iUnion fun n ↦ (hFnd n).isMeagre⟩

/-- **Oxtoby's $G_\delta$-kernel theorem**: every set $s$ with the property of Baire contains a
$G_\delta$ subset $G \subseteq s$ whose complement $s \setminus G$ in $s$ is meagre. -/
theorem BaireMeasurableSet.exists_isGδ_subset_isMeagre_sdiff {s : Set X}
    (hs : BaireMeasurableSet s) :
    ∃ G : Set X, IsGδ G ∧ G ⊆ s ∧ IsMeagre (s \ G) := by
  obtain ⟨U, hUo, hsU⟩ := hs.residualEq_isOpen
  have hUs : IsMeagre (U \ s) := isMeagre_sdiff_of_residualEq hsU.symm
  have hs_diff_U : IsMeagre (s \ U) := isMeagre_sdiff_of_residualEq hsU
  obtain ⟨F, hFc, hFnd, hFsub⟩ := hUs.exists_closed_isNowhereDense_iUnion_superset
  let G : Set X := U ∩ ⋂ n, (F n)ᶜ
  have hG_gδ : IsGδ G :=
    hUo.isGδ.inter (IsGδ.iInter_of_isOpen fun n ↦ (hFc n).isOpen_compl)
  have hGs : G ⊆ s := by
    rintro x ⟨hxU, hxF⟩
    by_contra hxs
    have hx_in : x ∈ ⋃ n, F n := hFsub ⟨hxU, hxs⟩
    rcases mem_iUnion.mp hx_in with ⟨n, hxn⟩
    exact (mem_iInter.mp hxF n) hxn
  have h_sdiff : IsMeagre (s \ G) := by
    refine (hs_diff_U.union (isMeagre_iUnion fun n ↦ (hFnd n).isMeagre)).mono ?_
    rintro x ⟨hxs, hxG⟩
    by_cases hxU : x ∈ U
    · right
      by_contra hxF
      apply hxG
      refine ⟨hxU, mem_iInter.mpr fun n hxn ↦ hxF (mem_iUnion.mpr ⟨n, hxn⟩)⟩
    · exact Or.inl ⟨hxs, hxU⟩
  exact ⟨G, hG_gδ, hGs, h_sdiff⟩

/-- A subset $s$ of a topological space has the property of Baire if and only if $s = G \cup M$ for
some $G_\delta$ set $G$ and some meagre set $M$. -/
theorem TopologicalSpace.BaireMeasurableSet.iff_exists_isGδ_union_isMeagre {s : Set X} :
    BaireMeasurableSet s ↔ ∃ G M : Set X, IsGδ G ∧ IsMeagre M ∧ s = G ∪ M := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨G, hG, hGs, hM⟩ := hs.exists_isGδ_subset_isMeagre_sdiff
    exact ⟨G, s \ G, hG, hM, (union_sdiff_cancel hGs).symm⟩
  · rintro ⟨G, M, hG, hM, rfl⟩
    borelize X
    exact hG.measurableSet.baireMeasurableSet.union hM.baireMeasurableSet

/-- **Oxtoby's $F_\sigma$-hull theorem**: every set $s$ with the property of Baire is contained in
a countable union $F = \bigcup_n C_n$ of closed sets such that $F \setminus s$ is meagre. -/
theorem BaireMeasurableSet.exists_iUnion_isClosed_superset_isMeagre_sdiff {s : Set X}
    (hs : BaireMeasurableSet s) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ s ⊆ (⋃ n, C n) ∧ IsMeagre ((⋃ n, C n) \ s) := by
  obtain ⟨G, hG, hGs, hM⟩ := hs.compl.exists_isGδ_subset_isMeagre_sdiff
  obtain ⟨V, hVo, rfl⟩ := hG.eq_iInter_nat
  refine ⟨fun n ↦ (V n)ᶜ, fun n ↦ (hVo n).isClosed_compl, ?_, ?_⟩
  · rw [← compl_iInter]
    exact subset_compl_comm.mp hGs
  · rw [← compl_iInter]
    refine hM.mono ?_
    rintro x ⟨hxV, hxs⟩
    exact ⟨hxs, fun hxI ↦ hxV hxI⟩

/-- A subset $s$ of a topological space has the property of Baire if and only if it can be written
as $(\bigcup_n C_n) \setminus M$ for a sequence of closed sets $C_n$ and a meagre set $M$. -/
theorem TopologicalSpace.BaireMeasurableSet.iff_exists_iUnion_isClosed_sdiff_isMeagre {s : Set X} :
    BaireMeasurableSet s ↔
      ∃ (C : ℕ → Set X) (M : Set X), (∀ n, IsClosed (C n)) ∧ IsMeagre M ∧ s = (⋃ n, C n) \ M := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨C, hCc, hsC, hM⟩ := hs.exists_iUnion_isClosed_superset_isMeagre_sdiff
    refine ⟨C, (⋃ n, C n) \ s, hCc, hM, ?_⟩
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun hxs ↦ ⟨hsC hxs, fun h ↦ h.2 hxs⟩,
      fun ⟨hxC, hxn⟩ ↦ by_contra fun hxs ↦ hxn ⟨hxC, hxs⟩⟩
  · rintro ⟨C, M, hCc, hM, rfl⟩
    borelize X
    exact (MeasurableSet.iUnion fun n ↦ (hCc n).measurableSet).baireMeasurableSet.diff
      hM.baireMeasurableSet

/-- Every non-meagre Baire-measurable subset of a topological space contains a non-meagre $G_\delta$
subset. -/
theorem BaireMeasurableSet.exists_isGδ_subset_not_isMeagre {s : Set X}
    (hs : BaireMeasurableSet s) (hnm : ¬ IsMeagre s) :
    ∃ G : Set X, IsGδ G ∧ G ⊆ s ∧ ¬ IsMeagre G := by
  obtain ⟨G, hG, hGs, hM⟩ := hs.exists_isGδ_subset_isMeagre_sdiff
  refine ⟨G, hG, hGs, fun hGm ↦ hnm ?_⟩
  rw [← union_sdiff_cancel hGs]
  exact hGm.union hM

end GDeltaKernelAndBorelCover

/-! ### Simultaneous Multi-Translate Overlap and Progression Neighborhoods -/

section MultiTranslateOverlap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

/-- **Simultaneous multi-translate Piccard--Pettis theorem**: in a Baire topological group $G$, for
every non-meagre Baire-measurable set $A \subseteq G$ and every $k \in \mathbb{N}$, there exists a
symmetric open neighborhood $V$ of $1$ such that for all $u : \mathrm{Fin}\, k \to G$ with values in
$V$, the simultaneous intersection $A \cap \bigcap_i u_i \cdot A$ is non-meagre. -/
@[to_additive /-- **Simultaneous multi-translate Piccard--Pettis theorem (additive)**: in a Baire
additive topological group $G$, for every non-meagre Baire-measurable set $A \subseteq G$ and every
$k \in \mathbb{N}$, there exists a symmetric open neighborhood $V$ of $0$ such that for all
$u : \mathrm{Fin}\, k \to G$ with values in $V$, the simultaneous intersection
$A \cap \bigcap_i (u_i +ᵥ A)$ is non-meagre. -/]
theorem BaireMeasurableSet.exists_isOpen_symm_not_isMeagre_inter_iInter_smul
    {A : Set G} (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) (k : ℕ) :
    ∃ V : Set G, (1 : G) ∈ V ∧ IsOpen V ∧ V⁻¹ = V ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ V) → ¬ IsMeagre (A ∩ ⋂ i : Fin k, u i • A) := by
  obtain ⟨U, hUo, hAU⟩ := hA.residualEq_isOpen
  have hUA_meagre : IsMeagre (U \ A) := isMeagre_sdiff_of_residualEq hAU.symm
  have hAs_meagre : IsMeagre (A \ U) := isMeagre_sdiff_of_residualEq hAU
  have hUne : U.Nonempty := by
    refine nonempty_of_not_isMeagre fun hUm ↦ hAm ?_
    refine (hUm.union hAs_meagre).mono fun x hxA ↦ ?_
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hxA, hxU⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  have hmul_nhds : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), x₀) :=
    continuous_mul.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa using hx₀))
  rw [nhds_prod_eq, mem_prod_iff] at hmul_nhds
  obtain ⟨V₁, hV₁_nhds, W₁, hW₁_nhds, hVW⟩ := hmul_nhds
  obtain ⟨V₀, hV₀_sub, hV₀o, h1V₀⟩ := mem_nhds_iff.mp hV₁_nhds
  obtain ⟨W₀, hW₀_sub, hW₀o, hx₀W₀⟩ := mem_nhds_iff.mp hW₁_nhds
  let V : Set G := V₀ ∩ V₀⁻¹
  let W : Set G := W₀ ∩ U
  have h1V : (1 : G) ∈ V := ⟨h1V₀, by simpa using h1V₀⟩
  have hVo : IsOpen V := hV₀o.inter hV₀o.inv
  have hVsymm : V⁻¹ = V := by
    ext g
    simp [V, and_comm]
  have hWo : IsOpen W := hW₀o.inter hUo
  have hWne : W.Nonempty := ⟨x₀, hx₀W₀, hx₀⟩
  have hW_nm : ¬ IsMeagre W := not_isMeagre_of_isOpen hWo hWne
  refine ⟨V, h1V, hVo, hVsymm, fun u hu h_inter_m ↦ hW_nm ?_⟩
  have hW_sub_smul : ∀ i : Fin k, W ⊆ u i • U := by
    intro i w ⟨hwW₀, hwU⟩
    have hu_inv : (u i)⁻¹ ∈ V₀ := by
      have hmem : (u i)⁻¹ ∈ V⁻¹ := Set.inv_mem_inv.mpr (hu i)
      rw [hVsymm] at hmem
      exact hmem.1
    have hprod : (u i)⁻¹ * w ∈ U := by
      have hmem_pre : ((u i)⁻¹, w) ∈ (fun p : G × G ↦ p.1 * p.2) ⁻¹' U :=
        hVW ⟨hV₀_sub hu_inv, hW₀_sub hwW₀⟩
      exact hmem_pre
    exact ⟨(u i)⁻¹ * w, hprod, mul_inv_cancel_left (u i) w⟩
  have herr_m : IsMeagre ((U \ A) ∪ ⋃ i : Fin k, u i • (U \ A)) :=
    hUA_meagre.union (isMeagre_iUnion fun i ↦ hUA_meagre.smul_set (u i))
  refine (h_inter_m.union herr_m).mono ?_
  intro w hwW
  by_cases hw_good : w ∈ A ∩ ⋂ i : Fin k, u i • A
  · exact Or.inl hw_good
  · right
    by_cases hwA : w ∈ A
    · right
      have hnot_all : ¬ ∀ i : Fin k, w ∈ u i • A := fun hall ↦
        hw_good ⟨hwA, mem_iInter.mpr hall⟩
      push Not at hnot_all
      obtain ⟨i, hwi⟩ := hnot_all
      rcases hW_sub_smul i hwW with ⟨y, hyU, rfl⟩
      refine mem_iUnion.mpr ⟨i, y, ⟨hyU, fun hyA ↦ hwi ⟨y, hyA, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨hwW.2, hwA⟩

/-- **Progression neighborhood corollary**: in a Baire topological group $G$, for every non-meagre
Baire-measurable set $A \subseteq G$ and every $n \in \mathbb{N}$, there exists a neighborhood $V$
of $1$ such that every $h \in V$ admits $x \in A$ with $x * h ^ j \in A$ for all $j \le n$. -/
@[to_additive /-- **Arithmetic progression neighborhood corollary**: in a Baire additive topological
group $G$, for every non-meagre Baire-measurable set $A \subseteq G$ and every $n \in \mathbb{N}$,
there exists a neighborhood $V$ of $0$ such that every $h \in V$ admits $x \in A$ with
$x + j • h \in A$ for all $j \le n$. -/]
theorem BaireMeasurableSet.exists_mem_nhds_one_forall_exists_mem_mul_pow
    {A : Set G} (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) (n : ℕ) :
    ∃ V ∈ 𝓝 (1 : G), ∀ h ∈ V, ∃ x ∈ A, ∀ j : ℕ, j ≤ n → x * h ^ j ∈ A := by
  have hAinv : BaireMeasurableSet A⁻¹ := hA.inv
  have hAinv_nm : ¬ IsMeagre A⁻¹ := mt IsMeagre.iff_inv.mp hAm
  obtain ⟨W, h1W, hWo, -, hW_ov⟩ :=
    hAinv.exists_isOpen_symm_not_isMeagre_inter_iInter_smul hAinv_nm (n + 1)
  let V : Set G := ⋂ i : Fin (n + 1), (fun h : G ↦ h ^ (i : ℕ)) ⁻¹' W
  have hV_nhds : V ∈ 𝓝 (1 : G) := by
    refine Filter.iInter_mem.mpr fun i ↦ ?_
    exact (continuous_pow (i : ℕ)).continuousAt.preimage_mem_nhds
      (hWo.mem_nhds (by simpa using h1W))
  refine ⟨V, hV_nhds, fun h hhV ↦ ?_⟩
  have hpow_mem : ∀ i : Fin (n + 1), h ^ (i : ℕ) ∈ W := fun i ↦ mem_iInter.mp hhV i
  obtain ⟨y, hyAinv, hy_inter⟩ :=
    nonempty_of_not_isMeagre (hW_ov (fun i ↦ h ^ (i : ℕ)) hpow_mem)
  refine ⟨y⁻¹, Set.mem_inv.mp hyAinv, fun j hj ↦ ?_⟩
  let idx : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hy_smul : y ∈ (h ^ j) • A⁻¹ := by
    simpa [idx] using mem_iInter.mp hy_inter idx
  rcases hy_smul with ⟨z, hzAinv, rfl⟩
  have hzA : z⁻¹ ∈ A := Set.mem_inv.mp hzAinv
  have h_eq : (h ^ j • z)⁻¹ * h ^ j = z⁻¹ := by
    change (h ^ j * z)⁻¹ * h ^ j = z⁻¹
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simpa only [h_eq] using hzA

end MultiTranslateOverlap

/-! ### The Novikov--Montgomery Category Quantifier Theorem -/

section NovikovMontgomery

/-- **Countable-basis localization of non-meagre differences**: in a second-countable Baire space
$Y$, for any open set $U \subseteq Y$ and any Baire-measurable set $S \subseteq Y$, the difference
$U \setminus S$ is non-meagre if and only if some nonempty basic open set $b \in
\mathrm{countableBasis}\, Y$ contained in $U$ meets $S$ in a meagre set. -/
theorem BaireMeasurableSet.not_isMeagre_sdiff_iff_exists_countableBasis
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
    {S U : Set Y} (hS : BaireMeasurableSet S) (hU : IsOpen U) :
    ¬ IsMeagre (U \ S) ↔
      ∃ b ∈ countableBasis Y, b.Nonempty ∧ b ⊆ U ∧ IsMeagre (b ∩ S) := by
  have hB := isBasis_countableBasis Y
  refine ⟨fun hnm ↦ ?_, ?_⟩
  · have hUS_bm : BaireMeasurableSet (U \ S) := hU.baireMeasurableSet.diff hS
    obtain ⟨W, hWo, hUS_W⟩ := hUS_bm.residualEq_isOpen
    have h_sdiff1 : IsMeagre ((U \ S) \ W) := isMeagre_sdiff_of_residualEq hUS_W
    have h_sdiff2 : IsMeagre (W \ (U \ S)) := isMeagre_sdiff_of_residualEq hUS_W.symm
    have hUW_ne : (U ∩ W).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      apply hnm
      refine h_sdiff1.mono fun y hyUS ↦ ?_
      refine ⟨hyUS, fun hyW ↦ ?_⟩
      have hmem : y ∈ U ∩ W := ⟨hyUS.1, hyW⟩
      rw [hempty] at hmem
      exact hmem
    obtain ⟨y₀, hy₀⟩ := hUW_ne
    obtain ⟨b, hbB, hy₀b, hbUW⟩ := hB.isOpen_iff.mp (hU.inter hWo) y₀ hy₀
    refine ⟨b, hbB, ⟨y₀, hy₀b⟩, hbUW.trans inter_subset_left, ?_⟩
    refine h_sdiff2.mono ?_
    rintro y ⟨hyb, hyS⟩
    exact ⟨(hbUW hyb).2, fun h ↦ h.2 hyS⟩
  · rintro ⟨b, hbB, hb_ne, hbU, hbS_m⟩ hUS_m
    have hb_open : IsOpen b := hB.isOpen hbB
    refine not_isMeagre_of_isOpen hb_open hb_ne ?_
    refine (hbS_m.union hUS_m).mono fun y hyb ↦ ?_
    by_cases hyS : y ∈ S
    · exact Or.inl ⟨hyb, hyS⟩
    · exact Or.inr ⟨hbU hyb, hyS⟩

/-- Dual form of `BaireMeasurableSet.not_isMeagre_sdiff_iff_exists_countableBasis`: $U \setminus S$
is meagre in a second-countable Baire space $Y$ if and only if every nonempty basic open subset
$b \subseteq U$ meets $S$ in a non-meagre set. -/
theorem BaireMeasurableSet.isMeagre_sdiff_iff_forall_countableBasis
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
    {S U : Set Y} (hS : BaireMeasurableSet S) (hU : IsOpen U) :
    IsMeagre (U \ S) ↔
      ∀ b ∈ countableBasis Y, b.Nonempty → b ⊆ U → ¬ IsMeagre (b ∩ S) := by
  rw [← not_iff_not, hS.not_isMeagre_sdiff_iff_exists_countableBasis hU]
  push Not
  rfl

section HorizontalSections

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **Novikov--Montgomery category quantifier theorem (localized horizontal form)**: if $X$ is a
Borel space and $Y$ is a second-countable Baire Borel space, then for every Borel subset
$D \subseteq X \times Y$ and every open subset $U \subseteq Y$, the set
$\{x \in X \mid \mathrm{IsMeagre}(U \cap (\mathrm{Prod.mk}\, x)^{-1}(D))\}$ is Borel measurable in
$X$. -/
theorem MeasurableSet.isMeagre_inter_prodMk_left {D : Set (X × Y)} (hD : MeasurableSet D)
    {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' D)} := by
  revert U
  induction D, hD using MeasurableSet.induction_on_open with
  | isOpen O hO =>
    intro U hU
    have hcompl_eq :
        {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' O)}ᶜ = Prod.fst '' (O ∩ (univ ×ˢ U)) := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, mem_image, Prod.exists]
      refine ⟨fun hnm ↦ ?_, ?_⟩
      · obtain ⟨y, hyU, hyO⟩ := nonempty_of_not_isMeagre hnm
        exact ⟨x, y, ⟨hyO, trivial, hyU⟩, rfl⟩
      · rintro ⟨x', y, ⟨hyO, -, hyU⟩, rfl⟩
        have hopen_sec : IsOpen (U ∩ Prod.mk x' ⁻¹' O) :=
          hU.inter (hO.preimage (by fun_prop))
        exact not_isMeagre_of_isOpen hopen_sec ⟨y, hyU, hyO⟩
    rw [← MeasurableSet.compl_iff, hcompl_eq]
    exact (isOpenMap_fst _ (hO.inter (isOpen_univ.prod hU))).measurableSet
  | compl E hEm ih =>
    intro U hU
    have hB := isBasis_countableBasis Y
    let B_U : Set (Set Y) := {b ∈ countableBasis Y | b.Nonempty ∧ b ⊆ U}
    have hBU_cnt : B_U.Countable := (countable_countableBasis Y).mono fun _ hb ↦ hb.1
    have hEq :
        {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' Eᶜ)} =
          ⋂ b ∈ B_U, {x : X | IsMeagre (b ∩ Prod.mk x ⁻¹' E)}ᶜ := by
      ext x
      have hEx_bm : BaireMeasurableSet (Prod.mk x ⁻¹' E) :=
        (measurable_prodMk_left hEm).baireMeasurableSet
      have h_inter_eq : U ∩ Prod.mk x ⁻¹' Eᶜ = U \ Prod.mk x ⁻¹' E := rfl
      simp only [mem_ofPred_eq, h_inter_eq, hEx_bm.isMeagre_sdiff_iff_forall_countableBasis hU,
        mem_iInter₂, mem_compl_iff, B_U]
      exact ⟨fun h b ⟨hbB, hbne, hbU⟩ ↦ h b hbB hbne hbU,
        fun h b hbB hbne hbU ↦ h b ⟨hbB, hbne, hbU⟩⟩
    rw [hEq]
    exact MeasurableSet.biInter hBU_cnt fun b hb ↦ (ih (hB.isOpen hb.1)).compl
  | iUnion f _ _ ihf =>
    intro U hU
    have hEq :
        {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' ⋃ n, f n)} =
          ⋂ n : ℕ, {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' f n)} := by
      ext x
      simp only [mem_ofPred_eq, preimage_iUnion, inter_iUnion, mem_iInter]
      exact ⟨fun hm n ↦ hm.mono (subset_iUnion (fun k ↦ U ∩ Prod.mk x ⁻¹' f k) n),
        isMeagre_iUnion⟩
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦ ihf n hU

/-- Localized non-meagreness form of the Novikov--Montgomery theorem: for Borel $D \subseteq X
\times Y$ and open $U \subseteq Y$, $\{x \in X \mid \neg \mathrm{IsMeagre}(U \cap D_x)\}$ is Borel
in $X$. -/
theorem MeasurableSet.not_isMeagre_inter_prodMk_left {D : Set (X × Y)} (hD : MeasurableSet D)
    {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {x : X | ¬ IsMeagre (U ∩ Prod.mk x ⁻¹' D)} :=
  (hD.isMeagre_inter_prodMk_left hU).compl

/-- **Novikov--Montgomery theorem (meagre horizontal sections)**: for Borel $D \subseteq X \times Y$
with $X$ a Borel space and $Y$ a second-countable Baire Borel space,
$\{x \in X \mid \mathrm{IsMeagre}(D_x)\}$ is Borel in $X$. -/
theorem MeasurableSet.isMeagre_prodMk_left {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet {x : X | IsMeagre (Prod.mk x ⁻¹' D)} := by
  simpa only [univ_inter] using hD.isMeagre_inter_prodMk_left isOpen_univ

/-- **Novikov--Montgomery theorem (non-meagre horizontal sections)**: for Borel $D \subseteq X
\times Y$ with $X$ a Borel space and $Y$ a second-countable Baire Borel space,
$\{x \in X \mid \neg \mathrm{IsMeagre}(D_x)\}$ is Borel in $X$. -/
theorem MeasurableSet.not_isMeagre_prodMk_left {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' D)} :=
  hD.isMeagre_prodMk_left.compl

/-- **Novikov--Montgomery category quantifier theorem**: for Borel $D \subseteq X \times Y$ with
$X$ a Borel space and $Y$ a second-countable Baire Borel space, the category-quantifier locus
$\{x \in X \mid \forall^b y \in Y,\; (x, y) \in D\}$ is Borel measurable in $X$. -/
theorem MeasurableSet.eventually_residual_prodMk_left {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet {x : X | ∀ᵇ y : Y, (x, y) ∈ D} := by
  have hEq : {x : X | ∀ᵇ y : Y, (x, y) ∈ D} = {x : X | IsMeagre (Prod.mk x ⁻¹' Dᶜ)} := by
    ext x
    simp only [mem_ofPred_eq, preimage_compl, IsMeagre, compl_compl]
    rfl
  rw [hEq]
  exact hD.compl.isMeagre_prodMk_left

end HorizontalSections

section VerticalSections

variable {X Y : Type*}
  [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Novikov--Montgomery theorem (localized vertical form)**: if $X$ is a second-countable Baire
Borel space and $Y$ is a Borel space, then for every Borel subset $D \subseteq X \times Y$ and every
open subset $W \subseteq X$, $\{y \in Y \mid \mathrm{IsMeagre}(W \cap \{x \mid (x, y) \in D\})\}$ is
Borel in $Y$. -/
theorem MeasurableSet.isMeagre_inter_prodMk_right {D : Set (X × Y)} (hD : MeasurableSet D)
    {W : Set X} (hW : IsOpen W) :
    MeasurableSet {y : Y | IsMeagre (W ∩ (·, y) ⁻¹' D)} :=
  (hD.preimage measurable_swap).isMeagre_inter_prodMk_left hW

/-- Localized non-meagreness vertical form of the Novikov--Montgomery theorem. -/
theorem MeasurableSet.not_isMeagre_inter_prodMk_right {D : Set (X × Y)} (hD : MeasurableSet D)
    {W : Set X} (hW : IsOpen W) :
    MeasurableSet {y : Y | ¬ IsMeagre (W ∩ (·, y) ⁻¹' D)} :=
  (hD.isMeagre_inter_prodMk_right hW).compl

/-- **Novikov--Montgomery theorem (meagre vertical sections)**: for Borel $D \subseteq X \times Y$
with $X$ a second-countable Baire Borel space and $Y$ a Borel space,
$\{y \in Y \mid \mathrm{IsMeagre}(D^y)\}$ is Borel in $Y$. -/
theorem MeasurableSet.isMeagre_prodMk_right {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet {y : Y | IsMeagre ((·, y) ⁻¹' D)} :=
  (hD.preimage measurable_swap).isMeagre_prodMk_left

/-- **Novikov--Montgomery theorem (non-meagre vertical sections)**: for Borel $D \subseteq X \times
Y$ with $X$ a second-countable Baire Borel space and $Y$ a Borel space,
$\{y \in Y \mid \neg \mathrm{IsMeagre}(D^y)\}$ is Borel in $Y$. -/
theorem MeasurableSet.not_isMeagre_prodMk_right {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet {y : Y | ¬ IsMeagre ((·, y) ⁻¹' D)} :=
  hD.isMeagre_prodMk_right.compl

/-- **Novikov--Montgomery category quantifier theorem (vertical form)**: for Borel
$D \subseteq X \times Y$ with $X$ a second-countable Baire Borel space and $Y$ a Borel space,
$\{y \in Y \mid \forall^b x \in X,\; (x, y) \in D\}$ is Borel measurable in $Y$. -/
theorem MeasurableSet.eventually_residual_prodMk_right {D : Set (X × Y)} (hD : MeasurableSet D) :
    MeasurableSet {y : Y | ∀ᵇ x : X, (x, y) ∈ D} :=
  (hD.preimage measurable_swap).eventually_residual_prodMk_left

end VerticalSections

end NovikovMontgomery

/-! ### Oxtoby's Measure--Category Decomposition of $\mathbb{R}$ -/

namespace MeasureTheory

/-- **Oxtoby's dense $G_\delta$ Lebesgue null set**: there exists a dense $G_\delta$ subset
$B \subseteq \mathbb{R}$ that is residual in $\mathbb{R}$ and has Lebesgue measure zero
(`volume B = 0`). -/
theorem exists_dense_isGDelta_mem_residual_volume_zero :
    ∃ B : Set ℝ, IsGδ B ∧ Dense B ∧ B ∈ residual ℝ ∧ volume B = 0 := by
  let S : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hSc : S.Countable := countable_range _
  have hS_meas : MeasurableSet S := hSc.measurableSet
  have hS_vol : volume S = 0 := Set.Countable.measure_zero hSc volume
  have hS_dense : Dense S := Rat.denseRange_cast
  have hex : ∀ n : ℕ, ∃ U : Set ℝ, S ⊆ U ∧ IsOpen U ∧ volume U < ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦
    S.exists_isOpen_lt_of_lt (((2 : ℝ≥0∞)⁻¹) ^ n) (by
      rw [hS_vol]
      exact ENNReal.pow_pos (by norm_num) n)
  choose U hSU hUo hUvol using hex
  let B : Set ℝ := ⋂ n : ℕ, U n
  have hB_gδ : IsGδ B := IsGδ.iInter_of_isOpen hUo
  have hU_dense : ∀ n, Dense (U n) := fun n ↦ hS_dense.mono (hSU n)
  have hB_dense : Dense B := dense_iInter_of_isOpen_nat hUo hU_dense
  have hB_res : B ∈ residual ℝ := residual_of_dense_Gδ hB_gδ hB_dense
  have hB_vol : volume B = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have hle : ∀ n : ℕ, volume B ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦
      (measure_mono (iInter_subset U n)).trans (hUvol n).le
    have hhalf_lt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
    exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hhalf_lt) hle
  exact ⟨B, hB_gδ, hB_dense, hB_res, hB_vol⟩

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `MeasureTheory.exists_dense_isGDelta_mem_residual_volume_zero`. -/
theorem exists_dense_isGδ_mem_residual_volume_zero :
    ∃ B : Set ℝ, IsGδ B ∧ Dense B ∧ B ∈ residual ℝ ∧ volume B = 0 :=
  exists_dense_isGDelta_mem_residual_volume_zero

/-- **Oxtoby's disjoint $G_\delta$/$F_\sigma$ decomposition of $\mathbb{R}$**: the real line splits
into a meagre Borel set $A$ and a disjoint dense $G_\delta$ set $B$ of Lebesgue measure zero. -/
theorem exists_disjoint_isGδ_isMeagre_and_volume_zero_univ :
    ∃ A B : Set ℝ, MeasurableSet A ∧ IsGδ B ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      IsMeagre A ∧ volume B = 0 := by
  obtain ⟨B, hBgδ, -, hBres, hBvol⟩ := exists_dense_isGDelta_mem_residual_volume_zero
  refine ⟨Bᶜ, B, hBgδ.measurableSet.compl, hBgδ, disjoint_compl_left, compl_union_self B, ?_, hBvol⟩
  rwa [IsMeagre, compl_compl]

/-- **Oxtoby's measure--category decomposition of $\mathbb{R}$**: there exist disjoint Borel subsets
$A, B \subseteq \mathbb{R}$ covering $\mathbb{R}$ such that $A$ is meagre in $\mathbb{R}$ and $B$
has Lebesgue measure zero. -/
theorem exists_disjoint_borel_isMeagre_and_volume_zero_univ :
    ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      IsMeagre A ∧ volume B = 0 := by
  obtain ⟨A, B, hAm, hBgδ, hdisj, hunion, hAmeagre, hBvol⟩ :=
    exists_disjoint_isGδ_isMeagre_and_volume_zero_univ
  exact ⟨A, B, hAm, hBgδ.measurableSet, hdisj, hunion, hAmeagre, hBvol⟩

end MeasureTheory

/-! ### Concrete Positive and Sharpness Witnesses on $\mathbb{R}$ and $\mathbb{Q}$ -/

namespace TopologicalSpace

section Witnesses

/-- Explicit $G_\delta$ witness on $\mathbb{R}$: $(0, 1) \setminus \mathbb{Q}$ is a $G_\delta$
subset of $\mathbb{R}$. -/
theorem isGδ_Ioo_sdiff_ratCast_range :
    IsGδ (Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) := by
  have hQ_gδ : IsGδ (Set.range ((↑) : ℚ → ℝ))ᶜ := by
    have hEq : (Set.range ((↑) : ℚ → ℝ))ᶜ = ⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ := by
      ext x
      simp [eq_comm]
    rw [hEq]
    exact IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl
  exact isOpen_Ioo.isGδ.inter hQ_gδ

/-- Positive witness on $\mathbb{R}$: the $G_\delta$ set $(0, 1) \setminus \mathbb{Q}$ is non-meagre
in $\mathbb{R}$. -/
theorem not_isMeagre_Ioo_sdiff_ratCast_range :
    ¬ IsMeagre (Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) := by
  intro hm
  have hQ_m : IsMeagre (Set.range ((↑) : ℚ → ℝ)) := by
    simpa using isMeagre_ratCast_range
  apply not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))
  refine (hm.union hQ_m).mono fun x hxI ↦ ?_
  by_cases hxQ : x ∈ Set.range ((↑) : ℚ → ℝ)
  · exact Or.inr hxQ
  · exact Or.inl ⟨hxI, hxQ⟩

/-- Positive witness for Oxtoby's $G_\delta$-kernel theorem on $\mathbb{R}$: the set
$((0, 1) \setminus \mathbb{Q}) \cup \{2\}$ has the property of Baire. -/
theorem baireMeasurableSet_Ioo_sdiff_ratCast_union_singleton :
    BaireMeasurableSet ((Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) ∪ {2}) :=
  BaireMeasurableSet.iff_exists_isGδ_union_isMeagre.mpr
    ⟨Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ), {2}, isGδ_Ioo_sdiff_ratCast_range,
      (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton (2 : ℝ))).isMeagre, rfl⟩

/-- The Baire-measurable witness $((0, 1) \setminus \mathbb{Q}) \cup \{2\}$ is not open in
$\mathbb{R}$. -/
theorem not_isOpen_Ioo_sdiff_ratCast_union_singleton :
    ¬ IsOpen ((Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) ∪ {2}) := by
  intro ho
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 2 (Or.inr rfl)
  set r : ℝ := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hmem : 2 - r ∈ (Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) ∪ {2} := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, show 2 - r - 2 = -r by ring, abs_neg, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rcases hmem with ⟨⟨_, hlt1⟩, -⟩ | heq
  · have hr_le : r ≤ 1 / 2 := min_le_right _ _
    linarith
  · linarith [mem_singleton_iff.mp heq]

/-- The Baire-measurable witness $((0, 1) \setminus \mathbb{Q}) \cup \{2\}$ is not closed in
$\mathbb{R}$. -/
theorem not_isClosed_Ioo_sdiff_ratCast_union_singleton :
    ¬ IsClosed ((Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) ∪ {2}) := by
  intro hc
  have hhalf_cl : (1 / 2 : ℝ) ∈ closure ((Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) ∪ {2}) := by
    rw [mem_closure_iff]
    intro U hUo hUmem
    have hI_open : IsOpen (U ∩ Set.Ioo (0 : ℝ) 1) := hUo.inter isOpen_Ioo
    have hI_ne : (U ∩ Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, hUmem, by norm_num, by norm_num⟩
    have hnm : ¬ IsMeagre (U ∩ Set.Ioo (0 : ℝ) 1) := not_isMeagre_of_isOpen hI_open hI_ne
    have hQ_m : IsMeagre (Set.range ((↑) : ℚ → ℝ)) := by simpa using isMeagre_ratCast_range
    have hdiff_ne : ((U ∩ Set.Ioo (0 : ℝ) 1) \ Set.range ((↑) : ℚ → ℝ)).Nonempty := by
      refine nonempty_of_not_isMeagre fun hm ↦ hnm ?_
      refine (hm.union hQ_m).mono fun x hx ↦ ?_
      by_cases hxQ : x ∈ Set.range ((↑) : ℚ → ℝ)
      · exact Or.inr hxQ
      · exact Or.inl ⟨hx, hxQ⟩
    obtain ⟨y, ⟨hyU, hyI⟩, hyQ⟩ := hdiff_ne
    exact ⟨y, hyU, Or.inl ⟨hyI, hyQ⟩⟩
  have hmem : (1 / 2 : ℝ) ∈ (Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) ∪ {2} :=
    hc.closure_eq ▸ hhalf_cl
  rcases hmem with ⟨-, hnotQ⟩ | h2
  · exact hnotQ ⟨1 / 2, by norm_num⟩
  · norm_num at h2

/-- Explicit arithmetic-progression witness on $\mathbb{R}$: for $n \ge 1$ and $|h| < (2 n)^{-1}$,
the basepoint $x = 1/2$ generates an $(n + 1)$-term progression $(1/2) + j \cdot h$ inside
$(0, 1) \cup \{2\}$. -/
theorem progression_mem_Ioo_union_singleton_of_abs_lt {n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    (hh : |h| < 1 / (2 * (n : ℝ))) :
    ∀ j : ℕ, j ≤ n → (1 / 2 : ℝ) + j • h ∈ Set.Ioo (0 : ℝ) 1 ∪ {2} := by
  intro j hj
  left
  rw [nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
  have hprod : |(j : ℝ) * h| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    calc (j : ℝ) * |h| ≤ (n : ℝ) * |h| := mul_le_mul_of_nonneg_right hj_le (abs_nonneg h)
      _ < (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hh hn_pos
      _ = 1 / 2 := by field_simp
  rw [abs_lt] at hprod
  exact ⟨by linarith [hprod.1], by linarith [hprod.2]⟩

/-- Sharpness of the small-step neighborhood in `exists_mem_nhds_zero_forall_exists_mem_add_nsmul`:
for step $h = 1$, no $x \in (0, 1) \cup \{2\}$ satisfies $x, x + 1, x + 2 \in (0, 1) \cup \{2\}$. -/
theorem not_exists_progression_step_one_Ioo_union_singleton :
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1 ∪ {2},
      ∀ j : ℕ, j ≤ 2 → x + j • (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ {2} := by
  rintro ⟨x, hxA, hprog⟩
  have hx1 : x + 1 ∈ Set.Ioo (0 : ℝ) 1 ∪ {2} := by
    simpa using hprog 1 (by decide)
  rcases hxA with ⟨hx0, hx1'⟩ | rfl
  · rcases hx1 with ⟨_, hlt⟩ | heq
    · linarith
    · linarith [mem_singleton_iff.mp heq]
  · rcases hx1 with ⟨_, hlt⟩ | heq
    · linarith
    · linarith [mem_singleton_iff.mp heq]

/-- Concrete planar Borel set witnessing the Novikov--Montgomery category quantifier theorem on
$\mathbb{R} \times \mathbb{R}$:
$((0, 1) \times (\mathbb{R} \setminus \mathbb{Q})) \cup ([1, 2] \times \mathbb{Q})$. -/
def categoryQuantifierWitness : Set (ℝ × ℝ) :=
  (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∪
    (Set.Icc (1 : ℝ) 2 ×ˢ Set.range ((↑) : ℚ → ℝ))

lemma categoryQuantifierWitness_def :
    categoryQuantifierWitness =
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∪
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.range ((↑) : ℚ → ℝ)) := by rfl

@[simp, grind =]
lemma mem_categoryQuantifierWitness_iff {p : ℝ × ℝ} :
    p ∈ categoryQuantifierWitness ↔
      (p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∉ Set.range ((↑) : ℚ → ℝ)) ∨
        (p.1 ∈ Set.Icc (1 : ℝ) 2 ∧ p.2 ∈ Set.range ((↑) : ℚ → ℝ)) := by exact Iff.rfl

/-- The planar witness `categoryQuantifierWitness` is Borel measurable in $\mathbb{R} \times
\mathbb{R}$. -/
theorem measurableSet_categoryQuantifierWitness :
    MeasurableSet categoryQuantifierWitness := by
  have hQ : MeasurableSet (Set.range ((↑) : ℚ → ℝ)) := (countable_range _).measurableSet
  exact (isOpen_Ioo.measurableSet.prod hQ.compl).union (isClosed_Icc.measurableSet.prod hQ)

/-- Exact evaluation of the meagre-section locus on `categoryQuantifierWitness`:
$\{x \in \mathbb{R} \mid \mathrm{IsMeagre}(D_x)\} = \mathbb{R} \setminus (0, 1)$. -/
theorem setOf_isMeagre_section_categoryQuantifierWitness :
    {x : ℝ | IsMeagre (Prod.mk x ⁻¹' categoryQuantifierWitness)} = (Set.Ioo (0 : ℝ) 1)ᶜ := by
  have hQ_m : IsMeagre (Set.range ((↑) : ℚ → ℝ)) := by simpa using isMeagre_ratCast_range
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff]
  refine ⟨fun hm hxI ↦ ?_, fun hx_notI ↦ ?_⟩
  · have hsec : Prod.mk x ⁻¹' categoryQuantifierWitness = (Set.range ((↑) : ℚ → ℝ))ᶜ := by
      ext y
      simp only [mem_preimage, mem_categoryQuantifierWitness_iff, hxI, true_and, mem_compl_iff]
      refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases h with hy | ⟨⟨h1, -⟩, -⟩
      · exact hy
      · linarith [hxI.2]
    rw [hsec] at hm
    exact not_isMeagre_of_mem_residual (by rwa [IsMeagre] at hQ_m) hm
  · refine hQ_m.mono ?_
    intro y hy
    simp only [mem_preimage, mem_categoryQuantifierWitness_iff] at hy
    rcases hy with ⟨hxI, -⟩ | ⟨-, hyQ⟩
    · exact False.elim (hx_notI hxI)
    · exact hyQ

/-- Exact evaluation of the non-meagre-section locus on `categoryQuantifierWitness`:
$\{x \in \mathbb{R} \mid \neg \mathrm{IsMeagre}(D_x)\} = (0, 1)$. -/
theorem setOf_not_isMeagre_section_categoryQuantifierWitness :
    {x : ℝ | ¬ IsMeagre (Prod.mk x ⁻¹' categoryQuantifierWitness)} = Set.Ioo (0 : ℝ) 1 := by
  change {x : ℝ | IsMeagre (Prod.mk x ⁻¹' categoryQuantifierWitness)}ᶜ = Set.Ioo (0 : ℝ) 1
  rw [setOf_isMeagre_section_categoryQuantifierWitness, compl_compl]

/-- Exact evaluation of the residual category-quantifier locus on `categoryQuantifierWitness`:
$\{x \in \mathbb{R} \mid \forall^b y \in \mathbb{R},\; (x, y) \in D\} = (0, 1)$. -/
theorem setOf_eventually_residual_section_categoryQuantifierWitness :
    {x : ℝ | ∀ᵇ y : ℝ, (x, y) ∈ categoryQuantifierWitness} = Set.Ioo (0 : ℝ) 1 := by
  have hQ_m : IsMeagre (Set.range ((↑) : ℚ → ℝ)) := by simpa using isMeagre_ratCast_range
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun hres ↦ ?_, fun hxI ↦ ?_⟩
  · by_contra hx_notI
    have hsub : {y : ℝ | (x, y) ∈ categoryQuantifierWitness} ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro y hy
      simp only [mem_ofPred_eq, mem_categoryQuantifierWitness_iff] at hy
      rcases hy with ⟨hxI, -⟩ | ⟨-, hyQ⟩
      · exact False.elim (hx_notI hxI)
      · exact hyQ
    exact not_isMeagre_of_mem_residual hres (hQ_m.mono hsub)
  · refine Filter.mem_of_superset (by rwa [IsMeagre] at hQ_m) ?_
    intro y hy
    exact Or.inl ⟨hxI, hy⟩

/-- Every subset of the rational topological space $\mathbb{Q}$ is meagre in $\mathbb{Q}$. -/
theorem isMeagre_rat_subset (s : Set ℚ) : IsMeagre s := by
  have hsingle : ∀ q : ℚ, IsMeagre ({q} : Set ℚ) := fun q ↦
    (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton q)).isMeagre
  exact (isMeagre_iUnion hsingle).mono fun q _ ↦ mem_iUnion.mpr ⟨q, rfl⟩

/-- Sharpness of `[BaireSpace Y]` in `not_isMeagre_sdiff_iff_exists_countableBasis`: on the
second-countable non-Baire space $\mathbb{Q}$ with $U = \mathrm{univ}$ and $S = \emptyset$, a
nonempty basic open set $b \subseteq U$ with $b \cap S$ meagre exists, yet $U \setminus S$ is
meagre. -/
theorem exists_countableBasis_rat_not_iff_not_isMeagre_sdiff :
    ¬ ((¬ IsMeagre ((Set.univ : Set ℚ) \ ∅)) ↔
      ∃ b ∈ countableBasis ℚ, b.Nonempty ∧ b ⊆ Set.univ ∧ IsMeagre (b ∩ (∅ : Set ℚ))) := by
  intro hiff
  obtain ⟨b, hbB, h0b, -⟩ :=
    (isBasis_countableBasis ℚ).isOpen_iff.mp isOpen_univ (0 : ℚ) (mem_univ 0)
  have hrhs : ∃ b ∈ countableBasis ℚ, b.Nonempty ∧ b ⊆ Set.univ ∧ IsMeagre (b ∩ (∅ : Set ℚ)) :=
    ⟨b, hbB, ⟨0, h0b⟩, subset_univ b, by simp [IsMeagre.empty]⟩
  exact hiff.mpr hrhs (isMeagre_rat_subset _)

/-- Sharpness of `[BaireSpace Y]` for open planar strips in $\mathbb{R} \times \mathbb{Q}$: for the
open set $D = (0, 1) \times \mathbb{Q}$, the non-meagre-section locus is empty rather than
$\pi_1(D) = (0, 1)$. -/
theorem setOf_not_isMeagre_section_open_strip_rat_eq_empty :
    {x : ℝ | ¬ IsMeagre (Prod.mk x ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℚ)))} = ∅ := by
  ext x
  simp [isMeagre_rat_subset]

end Witnesses

end TopologicalSpace

end
