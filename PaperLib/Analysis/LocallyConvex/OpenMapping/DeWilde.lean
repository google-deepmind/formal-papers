module

public import PaperLib.Analysis.LocallyConvex.OpenMapping.Ptak
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# De Wilde's Closed Graph and Open Mapping Theorems and Separation Witnesses

This module proves De Wilde's closed graph theorem (both for first-countable Baire domains and for
locally convex inductive limits of first-countable Baire domains) and De Wilde's open mapping
theorem for webbed locally convex spaces, together with `TauCeti.finestLocallyConvexTopology` and
nontrivial separation witnesses on $\mathbb{R}^2$ and $\ell^2(\mathbb{N}; \mathbb{R})$ separating
Pták B-completeness, webbedness, near openness, and almost weak-$*$ closedness.

## Main declarations

- `LinearMap.continuous_of_isClosed_graph_webbed`,
  `TauCeti.FinalLocallyConvexTopology.continuous_of_isClosed_graph_webbed`: De Wilde's closed
  graph theorem and its final locally convex inductive-limit form.
- `LinearMap.isOpenMap_of_webbedSpace`, `ContinuousLinearMap.isOpenMap_of_webbedSpace`: De Wilde's
  open mapping theorem for webbed locally convex spaces.
- `TauCeti.finestLocallyConvexTopology`, `TauCeti.finestLocallyConvexTopology_def`,
  `TauCeti.FinestLocallyConvexTopology.continuous`, `TauCeti.FinestLocallyConvexTopology.le`:
  the finest locally convex real vector topology.
- `separation_ptak_webbed_euclideanSpace_fin_two`, `exists_isNearlyOpen_euclideanSpace`,
  `exists_not_isNearlyOpen_lp_two`, `exists_isAlmostWeakStarClosed_euclideanSpace`,
  `exists_not_isAlmostWeakStarClosed_euclideanSpace`, `nontrivial_t2_locallyConvex_finest_lp_two`,
  `not_ptakSpace_finestLocallyConvex_lp_two`, `not_webbedSpace_finestLocallyConvex_lp_two`:
  separation witnesses on $\mathbb{R}^2$ and $\ell^2(\mathbb{N}; \mathbb{R})$.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

section InternalHelpers

private lemma locallyConvexSpace_quotient {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  let qR : E →ₗ[ℝ] E ⧸ N := N.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

private lemma AbsConvex.linear_preimage {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set F} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f ⁻¹' s) :=
  ⟨hs.1.mulActionHom_preimage f.toMulActionHom, hs.2.linear_preimage f⟩

private lemma sum_mem_of_dyadic_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E}
    (hUc : Convex ℝ U) (hU0 : (0 : E) ∈ U) {z : ℕ → E}
    (hz : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) • z j ∈ U) (N : ℕ) :
    ∑ j ∈ Finset.range N, z j ∈ U := by
  have haux : ∀ n m : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ) ^ m • z (m + j) ∈ U := fun n ↦ by
    induction n with
    | zero => intro _; simpa using hU0
    | succ n ih =>
      intro m; rw [Finset.sum_range_succ']
      convert hUc (hz m) (ih (m + 1)) (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
      rw [Finset.smul_sum, add_comm]
      congr 1
      · rw [smul_smul, pow_succ]; ring_nf
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : m + (j + 1) = m + 1 + j := by omega
        rw [smul_smul, pow_succ, hidx]; ring_nf
  simpa using haux N 0

end InternalHelpers

section DeWildeTheorems

private lemma closure_mem_nhds_zero_of_absConvex_not_isMeagre
    {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {A : Set F}
    (hA_abs : AbsConvex 𝕜 A) (hA_nm : ¬ IsMeagre A) :
    closure A ∈ 𝓝 (0 : F) := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have hne : (interior (closure A)).Nonempty := ne_empty_iff_nonempty.mp fun h ↦
    hA_nm (isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{A}, by simp [IsNowhereDense, h], countable_singleton A, by simp⟩)
  exact mem_interior_iff_mem_nhds.mp
    (((hA_abs.2.lift ℝ).closure.zero_mem_interior_iff_interior_nonempty
      fun _ hx ↦ by simpa using hA_abs.1.closure.smul_mem (a := (-1 : 𝕜)) (by simp) hx).mpr hne)

private lemma exists_nonmeagre_strand
    {𝕜 F E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [BaireSpace F]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (W : CompletingWeb 𝕜 E) (T : F →ₗ[𝕜] E) :
    ∃ s : ℕ → ℕ, ∀ k : ℕ, ¬ IsMeagre (T ⁻¹' W.strand s k) := by
  classical
  have h0_ex : ∃ n₀ : ℕ, ¬ IsMeagre (T ⁻¹' W.sets 0 (fun _ ↦ n₀)) := by
    by_contra! hall
    have : Nonempty F := ⟨0⟩
    refine not_isMeagre_of_isOpen (isOpen_univ (X := F)) univ_nonempty ?_
    have hcov : (⋃ n₀ : ℕ, T ⁻¹' W.sets 0 (fun _ ↦ n₀)) = univ := by
      rw [← preimage_iUnion, W.iUnion_zero, preimage_univ]
    exact hcov ▸ isMeagre_iUnion hall
  have hstep : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), ¬ IsMeagre (T ⁻¹' W.sets k t) →
      ∃ n : ℕ, ¬ IsMeagre (T ⁻¹' W.sets (k + 1) (Fin.snoc t n)) := fun k t hnm ↦ by
    by_contra! hall
    rw [← W.iUnion_succ, preimage_iUnion] at hnm
    exact hnm (isMeagre_iUnion hall)
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // ¬ IsMeagre (T ⁻¹' W.sets k t)} :=
    Nat.rec ⟨fun _ ↦ h0_ex.choose, h0_ex.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.val (hstep k prev.val prev.property).choose,
          (hstep k prev.val prev.property).choose_spec⟩
  let s : ℕ → ℕ := fun k ↦ (build k).val (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).val i = s i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).val _ j.castSucc = s j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨s, fun k ↦ ?_⟩
  have hfun : (fun i : Fin (k + 1) ↦ s i) = (build k).val := funext fun i ↦ (hbuild_eq k i).symm
  rw [W.strand_apply, hfun]; exact (build k).property

private lemma exists_strand_eventually_subset_nhds
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (W : CompletingWeb 𝕜 E)
    {s : ℕ → ℕ} {lam : ℕ → ℝ} (hsum : ∀ (y : ℕ → E) (α : ℕ → 𝕜),
      (∀ k, y k ∈ W.sets k (fun i ↦ s i)) → (∀ k, ‖α k‖ ≤ lam k) →
        ∃ v : E, HasSum (fun k ↦ α k • y k) v)
    (hlam_pos : ∀ k, 0 < lam k) (hzero : ∀ k, (0 : E) ∈ W.sets k (fun i ↦ s i))
    {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    ∃ K : ℕ, ∀ k ≥ K, (lam k : 𝕜) • W.sets k (fun i ↦ s i) ⊆ V := by
  by_contra! hbad
  have hex : ∀ k : ℕ, ∃ y ∈ W.sets k (fun i ↦ s i),
      ¬ (lam k : 𝕜) • W.sets k (fun i ↦ s i) ⊆ V → (lam k : 𝕜) • y ∉ V := fun k ↦ by
    by_cases hk : ¬ (lam k : 𝕜) • W.sets k (fun i ↦ s i) ⊆ V
    · obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := not_subset.mp hk; exact ⟨u, hu, fun _ ↦ hw⟩
    · exact ⟨0, hzero k, fun h ↦ absurd h hk⟩
  choose y hy_mem hy_out using hex
  obtain ⟨_, hv⟩ := hsum y (fun k ↦ (lam k : 𝕜)) hy_mem fun k ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (hlam_pos k)]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hv.summable.tendsto_atTop_zero.eventually_mem hV)
  obtain ⟨k, hkK, hk_bad⟩ := hbad K
  exact hy_out k hk_bad (hK k hkK)

/-- **De Wilde's Closed Graph Theorem**: every $\mathbb{K}$-linear map $T \colon F \to E$ with
closed graph from a first-countable Baire topological vector space $F$ into a webbed locally
convex topological vector space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is
continuous. -/
theorem LinearMap.continuous_of_isClosed_graph_webbed {𝕜 F E : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [FirstCountableTopology F] [BaireSpace F]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [WebbedSpace 𝕜 E]
    (T : F →ₗ[𝕜] E) (hT_closed : IsClosed (T.graph : Set (F × E))) :
    Continuous T := by
  classical
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  obtain ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := 𝕜) (E := E)
  obtain ⟨s, hs_nm⟩ := exists_nonmeagre_strand W T
  let A : ℕ → Set F := fun k ↦ T ⁻¹' W.strand s k
  have hA_abs : ∀ k, AbsConvex 𝕜 (A k) := fun k ↦ by
    simpa [A, W.strand_apply] using (W.absConvex k (fun i ↦ s i)).linear_preimage T
  have hW_zero : ∀ k, (0 : E) ∈ W.sets k (fun i ↦ s i) := fun k ↦ by
    obtain ⟨x, hx⟩ : (A k).Nonempty := ne_empty_iff_nonempty.mp fun h ↦ by
      have h' : T ⁻¹' W.strand s k = ∅ := h; exact hs_nm k (h' ▸ IsMeagre.empty)
    exact (W.absConvex k _).1.zero_mem ⟨T x, (W.strand_apply s k) ▸ hx⟩
  obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
  obtain ⟨B, hB_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, T.map_zero]
  refine (nhds_hasBasis_absConvex_closed 𝕜 E).tendsto_right_iff.mpr ?_
  rintro U ⟨hU_nhds, hU_closed, hU_abs⟩
  obtain ⟨K, hK_sub⟩ := exists_strand_eventually_subset_nhds W hlam_sum hlam_pos hW_zero hU_nhds
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k - K + 1) * lam k
  have hα_pos : ∀ k, 0 < α k := fun k ↦ mul_pos (by positivity) (hlam_pos k)
  let M : ℕ → Set F := fun k ↦ (α k : 𝕜) • A k
  have hclM_nhds : ∀ k, closure (M k) ∈ 𝓝 (0 : F) := fun k ↦ by
    have hα_ne : (α k : 𝕜) ≠ 0 := by exact_mod_cast (hα_pos k).ne'
    exact mem_of_superset ((set_smul_mem_nhds_zero_iff hα_ne).mpr
      (closure_mem_nhds_zero_of_absConvex_not_isMeagre (hA_abs k) (hs_nm k)))
      ((Homeomorph.smulOfNeZero (α k : 𝕜) hα_ne).image_closure (A k)).subset
  refine mem_of_superset (hclM_nhds K) fun x hx ↦ ?_
  have hstep_choice : ∀ (j : ℕ) (r : F), r ∈ closure (M (K + j)) →
      ∃ u ∈ A (K + j), r - (α (K + j) : 𝕜) • u ∈ closure (M (K + j + 1)) ∩ B j := fun j r hr ↦ by
    have hW_nhds : (fun z ↦ r - z) ⁻¹' (closure (M (K + j + 1)) ∩ B j) ∈ 𝓝 r :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using inter_mem (hclM_nhds (K + j + 1)) (hB_basis.mem_of_mem trivial))
    obtain ⟨_, hw_in, u, huA, rfl⟩ := mem_closure_iff_nhds.mp hr _ hW_nhds
    exact ⟨u, huA, hw_in⟩
  let stepRec : ∀ j : ℕ, {r : F // r ∈ closure (M (K + j))} :=
    Nat.rec ⟨x, by simpa using hx⟩ fun j prev ↦
      ⟨prev.val - (α (K + j) : 𝕜) • (hstep_choice j prev.val prev.property).choose,
       (hstep_choice j prev.val prev.property).choose_spec.2.1⟩
  let useq : ℕ → F := fun j ↦ (hstep_choice j (stepRec j).val (stepRec j).property).choose
  have huseq_A : ∀ j, useq j ∈ A (K + j) :=
    fun j ↦ (hstep_choice j (stepRec j).val (stepRec j).property).choose_spec.1
  have htele : ∀ n : ℕ, x - ∑ j ∈ Finset.range n, (α (K + j) : 𝕜) • useq j = (stepRec n).val :=
    Nat.rec (by simp [stepRec]) fun n ih ↦ by rw [Finset.sum_range_succ, ← sub_sub, ih]
  have hconv_F : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (α (K + j) : 𝕜) • useq j)
      atTop (𝓝 x) := by
    have hdiff : Tendsto (fun j ↦ x - ∑ i ∈ Finset.range (j + 1), (α (K + i) : 𝕜) • useq i)
        atTop (𝓝 0) := by
      simp_rw [htele]
      exact hB_basis.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ eventually_atTop.mpr
        ⟨i, fun j hj ↦ hB_basis.antitone hj
          (hstep_choice j (stepRec j).val (stepRec j).property).choose_spec.2.2⟩
    have h1 : Tendsto (fun j ↦ x - (x - ∑ i ∈ Finset.range (j + 1), (α (K + i) : 𝕜) • useq i))
        atTop (𝓝 (x - 0)) := tendsto_const_nhds.sub hdiff
    simp only [sub_sub_cancel, sub_zero] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  let yfull : ℕ → E := fun k ↦ if K ≤ k then T (useq (k - K)) else 0
  let αfull : ℕ → 𝕜 := fun k ↦ if K ≤ k then (α k : 𝕜) else 0
  have hyfull_mem : ∀ k, yfull k ∈ W.sets k (fun i ↦ s i) := fun k ↦ by
    by_cases hk : K ≤ k
    · simp only [yfull, hk, ↓reduceIte]
      have h1 : T (useq (k - K)) ∈ W.sets (K + (k - K)) (fun i ↦ s i) :=
        (W.strand_apply s (K + (k - K))) ▸ huseq_A (k - K)
      have hidx : K + (k - K) = k := by omega
      rwa [hidx] at h1
    · simp [yfull, hk, hW_zero k]
  have hαfull_le : ∀ k, ‖αfull k‖ ≤ lam k := fun k ↦ by
    by_cases hk : K ≤ k
    · simp only [αfull, hk, ↓reduceIte, RCLike.norm_ofReal, abs_of_pos (hα_pos k), α]
      exact mul_le_of_le_one_left (hlam_pos k).le (pow_le_one₀ (by positivity) (by norm_num))
    · simp [αfull, hk, (hlam_pos k).le]
  obtain ⟨y, hy_sum⟩ := hlam_sum yfull αfull hyfull_mem hαfull_le
  have hy_tail : HasSum (fun j ↦ αfull (j + K) • yfull (j + K)) y := by
    have hzero_init : ∑ i ∈ Finset.range K, αfull i • yfull i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [αfull, not_le.mpr (Finset.mem_range.mp hi)]
    simpa [hzero_init] using (hasSum_nat_add_iff' K).mpr hy_sum
  have hy_conv : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (α (K + j) : 𝕜) • T (useq j))
      atTop (𝓝 y) := by
    refine hy_tail.tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : K ≤ j + K := Nat.le_add_left K j
    simp only [αfull, yfull, hk, ↓reduceIte, Nat.add_sub_cancel, Nat.add_comm K j]
  have hy_in_U : y ∈ U := by
    refine hU_closed.mem_of_tendsto hy_conv (Eventually.of_forall fun n ↦ ?_)
    refine sum_mem_of_dyadic_mem (hU_abs.2.lift ℝ) (mem_of_mem_nhds hU_nhds) (fun j ↦ ?_) n
    have h1 : (lam (K + j) : 𝕜) • T (useq j) ∈ U :=
      hK_sub (K + j) (Nat.le_add_right K j)
        (smul_mem_smul_set ((W.strand_apply s (K + j)) ▸ huseq_A j))
    have hscale : (2 : ℝ) ^ (j + 1) • ((α (K + j) : 𝕜) • T (useq j)) =
        (lam (K + j) : 𝕜) • T (useq j) := by
      rw [← RCLike.real_smul_eq_coe_smul, ← RCLike.real_smul_eq_coe_smul, smul_smul]; congr 1
      simp only [α, Nat.add_sub_cancel_left, one_div, inv_pow]
      exact mul_inv_cancel_left₀ (by positivity) (lam (K + j))
    rwa [hscale]
  have hxy : (x, y) ∈ (T.graph : Set (F × E)) :=
    hT_closed.mem_of_tendsto (hconv_F.prodMk_nhds hy_conv) (Eventually.of_forall fun n ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff]; simp [map_sum])
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hxy
  change T x ∈ U; rwa [← hxy]

/-- Final locally convex inductive-limit consequence of De Wilde's closed graph theorem: if $F$
carries the final locally convex topology of linear maps $f_i \colon F_i \to F$ from
first-countable Baire real topological vector spaces $F_i$, every $\mathbb{R}$-linear map
$T \colon F \to E$ with closed graph into a webbed locally convex space $E$ is continuous. -/
theorem TauCeti.FinalLocallyConvexTopology.continuous_of_isClosed_graph_webbed
    {ι : Type*} {F_i : ι → Type*} {F E : Type*}
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module ℝ (F_i i)] [∀ i, TopologicalSpace (F_i i)]
    [∀ i, IsTopologicalAddGroup (F_i i)] [∀ i, ContinuousSMul ℝ (F_i i)]
    [∀ i, FirstCountableTopology (F_i i)] [∀ i, BaireSpace (F_i i)]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [WebbedSpace ℝ E]
    (f : ∀ i, F_i i →ₗ[ℝ] F) (T : F →ₗ[ℝ] E)
    (hT_closed : @IsClosed (F × E)
      (@instTopologicalSpaceProd F E (TauCeti.finalLocallyConvexTopology f) inferInstance)
      (T.graph : Set (F × E))) :
    @Continuous F E (TauCeti.finalLocallyConvexTopology f) inferInstance T := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp f T]
  intro i
  change Continuous (T.comp (f i))
  refine (T.comp (f i)).continuous_of_isClosed_graph_webbed ?_
  have hcont_prod : Continuous (fun p : F_i i × E ↦ (f i p.1, p.2)) :=
    ((TauCeti.FinalLocallyConvexTopology.continuous f i).comp continuous_fst).prodMk continuous_snd
  have hpre : ((T.comp (f i)).graph : Set (F_i i × E)) =
      (fun p : F_i i × E ↦ (f i p.1, p.2)) ⁻¹' (T.graph : Set (F × E)) := by
    ext ⟨x, y⟩; simp [LinearMap.mem_graph_iff]
  rw [hpre]
  exact hT_closed.preimage hcont_prod

section DeWildeOpenMapping
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [WebbedSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
  [T2Space F] [FirstCountableTopology F] [BaireSpace F]

/-- **De Wilde's Open Mapping Theorem**: every continuous $\mathbb{K}$-linear surjection from a
webbed locally convex space $E$ onto a Hausdorff first-countable Baire topological vector space $F$
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is an open mapping. -/
theorem LinearMap.isOpenMap_of_webbedSpace
    {S : E →ₗ[𝕜] F} (hS_cont : Continuous S) (hS_surj : Surjective S) :
    IsOpenMap S := by
  let N : Submodule 𝕜 E := LinearMap.ker S
  have : LocallyConvexSpace ℝ (E ⧸ N) := locallyConvexSpace_quotient N
  have : WebbedSpace 𝕜 (E ⧸ N) :=
    WebbedSpace.of_continuous_surjective N.mkQ N.continuous_mkQ N.mkQ_surjective
  let e : (E ⧸ N) ≃ₗ[𝕜] F := LinearEquiv.ofBijective (N.liftQ S le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N S le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hS_surj y; ⟨N.mkQ x, hx⟩⟩
  have he_cont : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr hS_cont
  have hgraph_closed : IsClosed (e.symm.toLinearMap.graph : Set (F × (E ⧸ N))) := by
    have heq : (e.symm.toLinearMap.graph : Set (F × (E ⧸ N))) = {p | e p.2 = p.1} := by
      ext ⟨y, q⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap,
          mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
    exact heq ▸ isClosed_eq (he_cont.comp continuous_snd) continuous_fst
  have hsymm_cont : Continuous e.symm :=
    e.symm.toLinearMap.continuous_of_isClosed_graph_webbed hgraph_closed
  exact (Homeomorph.mk e.toEquiv he_cont hsymm_cont).isOpenMap.comp N.isOpenMap_mkQ

/-- Bundled `ContinuousLinearMap` form of De Wilde's open mapping theorem. -/
theorem ContinuousLinearMap.isOpenMap_of_webbedSpace
    (S : E →L[𝕜] F) (hS_surj : Surjective S) :
    IsOpenMap S :=
  S.toLinearMap.isOpenMap_of_webbedSpace S.continuous hS_surj

end DeWildeOpenMapping

end DeWildeTheorems

section SeparationWitnesses

/-- The finest locally convex vector topology on a real vector space $E$, realized as
`TauCeti.finalLocallyConvexTopology` over the empty generating family. -/
@[instance_reducible]
noncomputable def TauCeti.finestLocallyConvexTopology (E : Type*) [AddCommGroup E] [Module ℝ E] :
    TopologicalSpace E :=
  TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] E)

/-- Definitional unfolding of `TauCeti.finestLocallyConvexTopology`. -/
lemma TauCeti.finestLocallyConvexTopology_def (E : Type*) [AddCommGroup E] [Module ℝ E] :
    TauCeti.finestLocallyConvexTopology E =
      TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] E) := rfl

/-- Every $\mathbb{R}$-linear map from `TauCeti.finestLocallyConvexTopology E` into a locally
convex real topological vector space is continuous. -/
theorem TauCeti.FinestLocallyConvexTopology.continuous {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (g : E →ₗ[ℝ] G) :
    @Continuous E G (TauCeti.finestLocallyConvexTopology E) inferInstance g :=
  (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp _ g).mpr fun i ↦ i.elim

/-- `TauCeti.finestLocallyConvexTopology E` refines every locally convex real vector topology on
$E$. -/
theorem TauCeti.FinestLocallyConvexTopology.le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : TopologicalSpace E) [@IsTopologicalAddGroup E t _] [@ContinuousSMul ℝ E _ _ t]
    [@LocallyConvexSpace ℝ E _ _ _ _ t] :
    TauCeti.finestLocallyConvexTopology E ≤ t :=
  (TauCeti.FinalLocallyConvexTopology.le_iff _ t).mpr fun i ↦ i.elim

/-- Separation witness on $\mathbb{R}^2$: `EuclideanSpace ℝ (Fin 2)` is a nontrivial Hausdorff
locally convex space over $\mathbb{R}$ that is both Pták and webbed. -/
theorem separation_ptak_webbed_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ T2Space (EuclideanSpace ℝ (Fin 2)) ∧
      LocallyConvexSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      PtakSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      WebbedSpace ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    (ptakSpace_iff ℝ (EuclideanSpace ℝ (Fin 2))).mpr fun Q _ ↦ ?_,
    WebbedSpace.of_complete_firstCountable_polynormable⟩
  have : FiniteDimensional ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ) ContinuousLinearMap.coe_injective
  have : FiniteDimensional ℝ (Q.map StrongDual.toWeakDual.toLinearMap) :=
    Module.Finite.map Q StrongDual.toWeakDual.toLinearMap
  exact (Q.map StrongDual.toWeakDual.toLinearMap).isClosed_of_finiteDimensional

/-- Positive witness for `LinearMap.IsNearlyOpen` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isNearlyOpen_euclideanSpace :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2), T.IsNearlyOpen :=
  ⟨LinearMap.id, LinearMap.IsNearlyOpen.of_isOpenMap IsOpenMap.id⟩

/-- Negative witness for `LinearMap.IsNearlyOpen`: the canonical bijection from
`lp (fun _ : ℕ ↦ ℝ) 2` onto `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` is not nearly open. -/
theorem exists_not_isNearlyOpen_lp_two :
    ∃ T : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ T.IsNearlyOpen := by
  let e := toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  refine ⟨e.toLinearMap, fun hnear ↦ ?_⟩
  have hmem := (LinearMap.isNearlyOpen_iff_of_surjective e.surjective).mp hnear
    (Metric.closedBall 0 1) (Metric.closedBall_mem_nhds 0 one_pos)
  have hcl : closure (e '' Metric.closedBall 0 1) = e '' Metric.closedBall 0 1 := by
    simpa [Metric.isClosed_closedBall.closure_eq] using
      ((convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).toWeakSpace_closure ℝ).symm
  rw [LinearEquiv.coe_toLinearMap, hcl] at hmem
  have hb : IsVonNBounded ℝ (e.symm '' (e '' Metric.closedBall 0 1)) :=
    (e.toEquiv.symm_image_image _).symm ▸
      NormedSpace.isVonNBounded_closedBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 1
  let esymmCLM : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    e.symm.toLinearMap.clmOfExistsBoundedImage ⟨_, hmem, hb⟩
  have hopen : IsOpenMap e.toLinearMap :=
    IsOpenMap.of_inverse esymmCLM.continuous e.left_inv e.right_inv
  exact not_barrelledSpace_weakSpace_lp_two (BarrelledSpace.of_isOpenMap_surjective e.toLinearMap
    (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).continuous hopen e.surjective)

/-- Positive witness for `StrongDual.IsAlmostWeakStarClosed` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isAlmostWeakStarClosed_euclideanSpace :
    ∃ Q : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), StrongDual.IsAlmostWeakStarClosed Q :=
  ⟨univ, StrongDual.IsAlmostWeakStarClosed.of_isClosed <| by
    rw [image_univ_of_surjective
      (StrongDual.toWeakDual (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).surjective]
    exact isClosed_univ⟩

/-- Negative witness for `StrongDual.IsAlmostWeakStarClosed` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isAlmostWeakStarClosed_euclideanSpace :
    ∃ Q : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), ¬ StrongDual.IsAlmostWeakStarClosed Q := by
  let φ₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let Q : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (fun t : ℝ ↦ t • φ₀) '' Set.Ioo 0 (1 / 2)
  refine ⟨Q, fun h ↦ ?_⟩
  have hclosed := (StrongDual.isAlmostWeakStarClosed_iff.mp h) (Metric.closedBall 0 1)
    (Metric.closedBall_mem_nhds 0 one_pos)
  let seq : ℕ → WeakDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ StrongDual.toWeakDual (((n : ℝ) + 3)⁻¹ • φ₀)
  have hmem : ∀ n, seq n ∈
      StrongDual.toWeakDual '' (Q ∩ StrongDual.polar ℝ (Metric.closedBall 0 1)) := fun n ↦ by
    refine ⟨((n : ℝ) + 3)⁻¹ • φ₀, ⟨⟨((n : ℝ) + 3)⁻¹, ⟨by positivity, ?_⟩, rfl⟩, ?_⟩, rfl⟩
    · rw [inv_lt_comm₀ (by positivity) (by positivity)]; linarith
    · intro x hx
      change ‖(((n : ℝ) + 3)⁻¹ • φ₀) x‖ ≤ 1
      rw [smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith))
        ((PiLp.norm_apply_le x 0).trans (by simpa using hx))
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have htend : Tendsto seq atTop (𝓝 0) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun x ↦ by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹ * φ₀ x) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (φ₀ x)
      exact hinv.congr fun _ ↦ rfl
  rcases hclosed.mem_of_tendsto htend (Eventually.of_forall hmem) with ⟨_, ⟨⟨t, ht, rfl⟩, -⟩, hψ0⟩
  have hzero_eq : t • φ₀ = 0 := StrongDual.toWeakDual.injective hψ0
  have ht0 : (t • φ₀) (EuclideanSpace.single 0 1) = 0 := by rw [hzero_eq]; rfl
  simp [φ₀] at ht0
  linarith [ht.1]

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` endowed with its finest locally convex
topology is nontrivial, Hausdorff, and locally convex over $\mathbb{R}$. -/
theorem nontrivial_t2_locallyConvex_finest_lp_two :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      @T2Space (lp (fun _ : ℕ ↦ ℝ) 2)
        (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      @LocallyConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ _ _ _
        (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  ⟨⟨0, lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, fun h ↦ by
      have h0 := congr_fun (lp.eq_zero_iff_coeFn_eq_zero.mp h.symm) 0; simp at h0⟩,
   @T2Space.of_injective_continuous _ _
     (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) inferInstance _
     LinearMap.id injective_id (TauCeti.FinestLocallyConvexTopology.continuous LinearMap.id),
   inferInstance⟩

private lemma not_isOpenMap_id_finest_lp_two :
    ¬ @IsOpenMap (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)
      (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) inferInstance
      (LinearMap.id : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := fun hopen ↦ by
  let t₀ : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  let idMap : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id
  have hquot := @IsOpenMap.isQuotientMap _ _ _
    (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) t₀
    hopen (TauCeti.FinestLocallyConvexTopology.continuous idMap) surjective_id
  obtain ⟨p, hp_not_born⟩ := exists_not_seminorm_isBornivorous_lp_two
  refine hp_not_born (Seminorm.isBornivorous_of_continuous (𝕜 := ℝ) ?_)
  let fam : SeminormFamily ℝ (lp (fun _ : ℕ ↦ ℝ) 2) Unit := fun _ ↦ p
  let t_p : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) 2) := fam.moduleFilterBasis.topology
  have hwp : WithSeminorms (topology := t_p) fam := ⟨rfl⟩
  have : @IsTopologicalAddGroup _ t_p _ := hwp.isTopologicalAddGroup
  have : @ContinuousSMul ℝ _ _ _ t_p := hwp.continuousSMul
  have : @LocallyConvexSpace ℝ _ _ _ _ _ t_p := hwp.toLocallyConvexSpace
  have hp_finest : @Continuous _ ℝ
      (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) inferInstance p :=
    @Continuous.comp _ _ _ (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) t_p
      inferInstance id p (hwp.continuous_seminorm ())
      ((@continuous_id_iff_le _ (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2))
        t_p).mpr (TauCeti.FinestLocallyConvexTopology.le t_p))
  exact (@Topology.IsQuotientMap.continuous_iff _ _ _ idMap p
    (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) t₀ inferInstance hquot).mpr
    hp_finest

/-- Separation witness: `lp (fun _ : ℕ ↦ ℝ) 2` endowed with its finest locally convex vector
topology is not a Pták space over $\mathbb{R}$. -/
theorem not_ptakSpace_finestLocallyConvex_lp_two :
    ¬ @PtakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ _ _ _ _
      (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hptak
  apply not_isOpenMap_id_finest_lp_two
  let idMap : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id
  exact @LinearMap.isOpenMap_of_barrelledSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)
    _ _ _ _ _ (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2))
    inferInstance inferInstance inferInstance hptak
    _ _ _ _ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    idMap (TauCeti.FinestLocallyConvexTopology.continuous idMap) surjective_id

/-- Separation witness: `lp (fun _ : ℕ ↦ ℝ) 2` endowed with its finest locally convex vector
topology is not a webbed space over $\mathbb{R}$. -/
theorem not_webbedSpace_finestLocallyConvex_lp_two :
    ¬ @WebbedSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hweb
  apply not_isOpenMap_id_finest_lp_two
  let idMap : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id
  exact @LinearMap.isOpenMap_of_webbedSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)
    _ _ _ _ _ (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2))
    inferInstance inferInstance inferInstance hweb
    _ _ _ _ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    idMap (TauCeti.FinestLocallyConvexTopology.continuous idMap) surjective_id

end SeparationWitnesses
