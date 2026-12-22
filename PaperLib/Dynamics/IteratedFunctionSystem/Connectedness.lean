/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite

/-!
# Connectedness and Total Disconnectedness of Hyperbolic IFS Attractors

This module develops branch fixed-point inclusion and general topological connectedness and total
disconnectedness criteria for attractors of finite hyperbolic iterated function systems (IFS)
`w : ι → X → X` on nonempty complete metric spaces, extending
`PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson` and
`PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite`:

1. **Branch fixed points in the attractor**: every branch fixed point $w_i(x) = x$ (and in
   particular the Banach fixed point of any contractive branch) belongs to the attractor
   `hw.attractor`.
2. **Overlap relation and Hata's connectedness theorem**: the branch overlap relation
   `Dynamics.IFSOverlapRel` ($w_i(K) \cap w_j(K) \ne \emptyset$), the full equivalence between
   connectedness of `hw.attractor` and overlap-chain connectivity
   `Dynamics.IsHyperbolicIFS.isConnected_attractor_iff_overlap_connected` (with one-sided
   criterion `Dynamics.IsHyperbolicIFS.isConnected_attractor_of_overlap_connected`), and the binary
   specialization `Dynamics.IsHyperbolicIFS.isConnected_attractor_fin_two`.
3. **Total disconnectedness and Barnsley's binary dichotomy**: pairwise disjointness of equal-length
   cells `Dynamics.IsHyperbolicIFS.disjoint_ifsCell_of_ne`, total disconnectedness under
   branchwise injectivity on the attractor and pairwise disjoint $1$-cells
   `Dynamics.IsHyperbolicIFS.isTotallyDisconnected_attractor_of_pairwise_disjoint`, the binary
   specialization `Dynamics.IsHyperbolicIFS.isTotallyDisconnected_attractor_fin_two`, and Barnsley's
   binary dichotomy `Dynamics.IsHyperbolicIFS.isConnected_or_isTotallyDisconnected_fin_two`.
4. **Concrete witnesses on $\mathbb{R}$**: connectedness of the attractor of
   `Dynamics.halfContractionIFS` via branch fixed points $0$ and $2$, and total disconnectedness
   of the middle-thirds Cantor IFS `Dynamics.cantorThirdIFS`.

## Main definitions

* `Dynamics.IFSOverlapRel`: branch overlap relation $w_i(K) \cap w_j(K) \ne \emptyset$ on index
  type $\iota$ relative to $K \subseteq X$.
* `Dynamics.cantorThirdIFS`: middle-thirds Cantor IFS on $\mathbb{R}$ given by
  $w_0(x) = x / 3$ and $w_1(x) = x / 3 + 2 / 3$.

## Main results

* `Dynamics.IsHyperbolicIFS.fixedPoint_mem_attractor`,
  `Dynamics.IsHyperbolicIFSWith.fixedPoint_mem_attractor`,
  `Dynamics.IsHyperbolicIFS.contractingFixedPoint_mem_attractor`,
  `Dynamics.IsHyperbolicIFSWith.contractingFixedPoint_mem_attractor`: branch fixed points belong to
  the attractor.
* `Dynamics.ifsOverlapRel_def`, `Dynamics.ifsOverlapRel_iff`, `Dynamics.IFSOverlapRel.refl`,
  `Dynamics.IFSOverlapRel.symm`, `Dynamics.ifsOverlapRel_comm`,
  `Dynamics.IsHyperbolicIFS.isConnected_attractor_of_overlap_connected`,
  `Dynamics.IsHyperbolicIFS.overlap_connected_of_isConnected_attractor`,
  `Dynamics.IsHyperbolicIFS.isConnected_attractor_iff_overlap_connected`,
  `Dynamics.IsHyperbolicIFS.isConnected_attractor_fin_two`,
  `Dynamics.IsHyperbolicIFS.isConnected_attractor_iff_fin_two`,
  `Dynamics.IsHyperbolicIFS.isConnected_attractor_fin_two_of_fixedPoints`: branch overlap
  relation and Hata's connectedness criterion.
* `Dynamics.IsHyperbolicIFS.disjoint_ifsCell_of_ne`,
  `Dynamics.IsHyperbolicIFS.isTotallyDisconnected_attractor_of_pairwise_disjoint`,
  `Dynamics.IsHyperbolicIFS.isTotallyDisconnected_attractor_fin_two`,
  `Dynamics.IsHyperbolicIFS.isConnected_or_isTotallyDisconnected_fin_two`,
  `Dynamics.IsHyperbolicIFS.isConnected_or_isTotallyDisconnected_attractor`: total
  disconnectedness under disjoint $1$-cells and Barnsley's binary dichotomy.
* `Dynamics.isConnected_attractor_halfContractionIFS`,
  `Dynamics.not_isTotallyDisconnected_attractor_halfContractionIFS`,
  `Dynamics.isContractingSimilarity_cantorThirdIFS`, `Dynamics.isHyperbolicIFSWith_cantorThirdIFS`,
  `Dynamics.isHyperbolicIFS_cantorThirdIFS`, `Dynamics.attractor_cantorThirdIFS_subset_Icc`,
  `Dynamics.disjoint_image_cantorThirdIFS`, `Dynamics.injOn_cantorThirdIFS`,
  `Dynamics.isTotallyDisconnected_attractor_cantorThirdIFS`,
  `Dynamics.not_isConnected_attractor_cantorThirdIFS`: positive and negative witnesses on
  $\mathbb{R}$.

## References

* M. Hata, *On the structure of self-similar sets*, Japan Journal of Applied Mathematics
  **2** (1985), no. 2, 381–414, Section 4.
* J. E. Hutchinson, *Fractals and Self Similarity*, Indiana University Mathematics Journal
  **30** (1981), no. 5, 713–747, Section 3, doi:10.1512/iumj.1981.30.30055.
* M. F. Barnsley, *Fractals Everywhere*, 2nd ed., Academic Press, 1993, Chapters III–IV,
  ISBN 978-0-12-079061-6.
* K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, Chichester, 2014, Chapter 9, ISBN 978-1-119-94239-9, MR3236784.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, Vol. 6,
  Heldermann Verlag, Berlin, 1989, Chapter 6, ISBN 3-88538-006-4, MR1039321.
* Lenka Ptackova, Franco Vivaldi, *Bézier curves and the Takagi function*, arXiv:2401.16178
  (2024) (source licensed under CC BY 4.0).

## Tags

iterated function system, attractor, connectedness, total disconnectedness, Hata theorem, Cantor set
-/

public section

namespace Dynamics

/-! ### Branch fixed points in the attractor -/

section BranchFixedPoints

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- Any fixed point $x \in X$ of a branch map $w_i$ of a finite nonempty hyperbolic IFS $w$ on a
nonempty complete metric space belongs to the attractor `hw.attractor`. -/
theorem IsHyperbolicIFS.fixedPoint_mem_attractor {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {i : ι} {x : X} (hx : w i x = x) : x ∈ (hw.attractor : Set X) := by
  let B₀ : NonemptyCompacts X := {x}
  have hmem : ∀ n : ℕ, x ∈ ((hutchinsonOp w hw.continuous)^[n] B₀ : Set X) := by
    intro n
    induction n with
    | zero => simp [B₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOp]
      exact ⟨i, x, ih, hx⟩
  rw [mem_iff_infEDist_zero_of_closed hw.attractor.isCompact.isClosed]
  have htend0 :
      Tendsto (fun n ↦ edist ((hutchinsonOp w hw.continuous)^[n] B₀) hw.attractor)
        atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      (EMetric.tendsto_nhds.mp (tendsto_iterate_hutchinsonOp hw B₀) ε hε).mono fun _ hn ↦ hn.le
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun n ↦ ?_) zero_le
  rw [NonemptyCompacts.edist_eq]
  exact infEDist_le_hausdorffEDist_of_mem (hmem n)

/-- Any fixed point of a branch map $w_i$ of a hyperbolic IFS with factor $r < 1$ belongs to
`hr.attractor`. -/
theorem IsHyperbolicIFSWith.fixedPoint_mem_attractor {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) {i : ι} {x : X} (hx : w i x = x) :
    x ∈ (hr.attractor : Set X) := by
  rw [hr.attractor_eq]
  exact hr.isHyperbolicIFS.fixedPoint_mem_attractor hx

/-- The Banach fixed point of any contractive branch map $w_i$ of a finite nonempty hyperbolic IFS
belongs to `hw.attractor`. -/
theorem IsHyperbolicIFS.contractingFixedPoint_mem_attractor {w : ι → X → X}
    (hw : IsHyperbolicIFS w) {r : ℝ≥0} {i : ι} (hc : ContractingWith r (w i)) :
    ContractingWith.fixedPoint (w i) hc ∈ (hw.attractor : Set X) :=
  hw.fixedPoint_mem_attractor hc.fixedPoint_isFixedPt

/-- The Banach fixed point of the $i$-th branch map of a hyperbolic IFS with factor $r < 1$ belongs
to `hr.attractor`. -/
theorem IsHyperbolicIFSWith.contractingFixedPoint_mem_attractor {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) (i : ι) :
    ContractingWith.fixedPoint (w i) (hr.contractingWith i) ∈ (hr.attractor : Set X) :=
  hr.fixedPoint_mem_attractor (hr.contractingWith i).fixedPoint_isFixedPt

end BranchFixedPoints

/-! ### Overlap relation and Hata's connectedness theorem -/

section OverlapAndConnectedness

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

section Relation

variable {ι X : Type*}

/-- The branch overlap relation on index type $\iota$ relative to a subset $K \subseteq X$:
$i \sim j \iff w_i(K) \cap w_j(K) \ne \emptyset$. -/
@[expose]
def IFSOverlapRel (w : ι → X → X) (K : Set X) (i j : ι) : Prop :=
  (w i '' K ∩ w j '' K).Nonempty

/-- Definitional equality for `Dynamics.IFSOverlapRel`. -/
lemma ifsOverlapRel_def (w : ι → X → X) (K : Set X) (i j : ι) :
    IFSOverlapRel w K i j = (w i '' K ∩ w j '' K).Nonempty :=
  rfl

/-- Simp characterization of `Dynamics.IFSOverlapRel`. -/
@[simp, grind =]
lemma ifsOverlapRel_iff {w : ι → X → X} {K : Set X} {i j : ι} :
    IFSOverlapRel w K i j ↔ (w i '' K ∩ w j '' K).Nonempty :=
  Iff.rfl

/-- Reflexivity of `Dynamics.IFSOverlapRel` when $K$ is nonempty. -/
lemma IFSOverlapRel.refl {w : ι → X → X} {K : Set X} (hK : K.Nonempty) (i : ι) :
    IFSOverlapRel w K i i := by
  rw [ifsOverlapRel_iff, inter_self]
  exact hK.image (w i)

/-- Symmetry of `Dynamics.IFSOverlapRel`. -/
lemma IFSOverlapRel.symm {w : ι → X → X} {K : Set X} {i j : ι}
    (h : IFSOverlapRel w K i j) : IFSOverlapRel w K j i := by
  rw [ifsOverlapRel_iff, inter_comm]
  exact h

/-- Commutativity of `Dynamics.IFSOverlapRel`. -/
lemma ifsOverlapRel_comm {w : ι → X → X} {K : Set X} {i j : ι} :
    IFSOverlapRel w K i j ↔ IFSOverlapRel w K j i :=
  ⟨IFSOverlapRel.symm, IFSOverlapRel.symm⟩

end Relation

private lemma exists_pow_mul_diam_lt {r : ℝ≥0} (hr : r < 1) (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (r : ℝ) ^ n * d < ε := by
  have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr)).mul_const d
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds hε)) with ⟨n, hn⟩
  exact ⟨n, hn n le_rfl⟩

private lemma dist_le_pow_mul_diam_of_mem_ifsCell {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) {u : Word ι} {x y : X}
    (hx : x ∈ ifsCell w (hr.isHyperbolicIFS.attractor : Set X) u)
    (hy : y ∈ ifsCell w (hr.isHyperbolicIFS.attractor : Set X) u) :
    dist x y ≤ (r : ℝ) ^ u.length * Metric.diam (hr.isHyperbolicIFS.attractor : Set X) := by
  have hw := hr.isHyperbolicIFS
  have hbdd : Bornology.IsBounded (ifsCell w (hw.attractor : Set X) u) :=
    (isCompact_ifsCell hw.continuous hw.attractor.isCompact u).isBounded
  calc dist x y
      ≤ Metric.diam (ifsCell w (hw.attractor : Set X) u) :=
        Metric.dist_le_diam_of_mem hbdd hx hy
    _ ≤ (r : ℝ) ^ u.length * Metric.diam (hw.attractor : Set X) :=
        diam_ifsCell_le hr hw.attractor.isCompact.isBounded u

private lemma ifsCell_eq_iUnion_append_singleton {ι X : Type*} {w : ι → X → X} {K : Set X}
    (hK : (⋃ i : ι, w i '' K) = K) (u : Word ι) :
    ifsCell w K u = ⋃ i : ι, ifsCell w K (u ++ [i]) := by
  simp_rw [ifsCell_append, ifsCell_singleton, ← image_iUnion, hK, ifsCell_def]

private lemma ifsCell_subset_dichotomy_of_overlap_chain {ι X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X}
    (hw : IsHyperbolicIFS w) {U V : Set X}
    (h_empty : ¬ ((hw.attractor : Set X) ∩ (U ∩ V)).Nonempty)
    (hchain : ∀ i j : ι, Relation.ReflTransGen (IFSOverlapRel w (hw.attractor : Set X)) i j)
    {n : ℕ}
    (hbase : ∀ u : Word ι, u.length = n →
      ifsCell w (hw.attractor : Set X) u ⊆ U ∨ ifsCell w (hw.attractor : Set X) u ⊆ V) :
    (hw.attractor : Set X) ⊆ U ∨ (hw.attractor : Set X) ⊆ V := by
  let A : Set X := (hw.attractor : Set X)
  have hpropag : ∀ {u : Word ι} {W₁ W₂ : Set X}, (∀ x ∈ A, ¬ (x ∈ W₁ ∧ x ∈ W₂)) →
      ∀ i j : ι, IFSOverlapRel w A i j → ifsCell w A (u ++ [i]) ⊆ W₁ →
      (ifsCell w A (u ++ [j]) ⊆ W₁ ∨ ifsCell w A (u ++ [j]) ⊆ W₂) →
      ifsCell w A (u ++ [j]) ⊆ W₁ := by
    intro u W₁ W₂ hdisjW i j hij hi_sub hj_dich
    refine hj_dich.resolve_right fun hj_sub ↦ ?_
    rcases hij with ⟨p, hpi, hpj⟩
    have hp_i : wordMap w u p ∈ ifsCell w A (u ++ [i]) := by
      rw [ifsCell_append, ifsCell_singleton]
      exact mem_image_of_mem _ hpi
    have hp_j : wordMap w u p ∈ ifsCell w A (u ++ [j]) := by
      rw [ifsCell_append, ifsCell_singleton]
      exact mem_image_of_mem _ hpj
    have hpA : wordMap w u p ∈ A :=
      ifsCell_subset_of_mapsTo (image_attractor_subset hw) (u ++ [j]) hp_j
    exact hdisjW (wordMap w u p) hpA ⟨hi_sub hp_i, hj_sub hp_j⟩
  have hstep : ∀ m : ℕ,
      (∀ v : Word ι, v.length = m + 1 → ifsCell w A v ⊆ U ∨ ifsCell w A v ⊆ V) →
      ∀ u : Word ι, u.length = m → ifsCell w A u ⊆ U ∨ ifsCell w A u ⊆ V := by
    intro m hm u hu_len
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hi₀_len : (u ++ [i₀]).length = m + 1 := by simp [hu_len]
    rw [ifsCell_eq_iUnion_append_singleton (iUnion_image_attractor hw) u]
    rcases hm (u ++ [i₀]) hi₀_len with hi₀U | hi₀V
    · refine Or.inl (iUnion_subset fun j ↦ ?_)
      induction hchain i₀ j with
      | refl => exact hi₀U
      | tail _ hij ih =>
        exact hpropag (fun x hxA hUV ↦ h_empty ⟨x, hxA, hUV⟩) _ _ hij ih
          (hm (u ++ [_]) (by simp [hu_len]))
    · refine Or.inr (iUnion_subset fun j ↦ ?_)
      induction hchain i₀ j with
      | refl => exact hi₀V
      | tail _ hij ih =>
        exact hpropag (fun x hxA hVU ↦ h_empty ⟨x, hxA, hVU.2, hVU.1⟩) _ _ hij ih
          ((hm (u ++ [_]) (by simp [hu_len])).symm)
  have hdown : ∀ d : ℕ, d ≤ n →
      ∀ u : Word ι, u.length = n - d → ifsCell w A u ⊆ U ∨ ifsCell w A u ⊆ V := by
    intro d hd
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      refine hstep (n - (d + 1)) ?_
      have heq : n - (d + 1) + 1 = n - d := by omega
      simpa only [heq] using ih (Nat.le_of_succ_le hd)
  simpa using hdown n le_rfl [] (by simp)

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- Hata's connectedness criterion: if $w : \iota \to X \to X$ is a finite nonempty hyperbolic IFS
on a nonempty complete metric space $X$ and any two indices $i, j \in \iota$ are joined by a finite
chain of overlapping $1$-cells $w_k(A) \cap w_\ell(A) \ne \emptyset$, then the attractor $A$ is
connected. -/
theorem IsHyperbolicIFS.isConnected_attractor_of_overlap_connected {w : ι → X → X}
    (hw : IsHyperbolicIFS w)
    (hchain : ∀ i j : ι, Relation.ReflTransGen (IFSOverlapRel w (hw.attractor : Set X)) i j) :
    IsConnected (hw.attractor : Set X) := by
  let A : Set X := (hw.attractor : Set X)
  refine ⟨hw.attractor.nonempty, fun U V hU hV hcov hAU hAV ↦ ?_⟩
  by_contra h_empty
  -- Step 1: separate the disjoint compact clopen pieces `A ∩ U` and `A ∩ V` by `δ > 0`.
  have hdisj : Disjoint (A ∩ U) (A ∩ V) :=
    Set.disjoint_left.mpr fun x hxU hxV ↦ h_empty ⟨x, hxU.1, hxU.2, hxV.2⟩
  have hAU_eq : A ∩ U = A ∩ Vᶜ := by
    ext x
    refine ⟨fun ⟨hxA, hxU⟩ ↦ ⟨hxA, fun hxV ↦ h_empty ⟨x, hxA, hxU, hxV⟩⟩,
      fun ⟨hxA, hxnV⟩ ↦ ⟨hxA, (hcov hxA).resolve_right hxnV⟩⟩
  have hAV_eq : A ∩ V = A ∩ Uᶜ := by
    ext x
    refine ⟨fun ⟨hxA, hxV⟩ ↦ ⟨hxA, fun hxU ↦ h_empty ⟨x, hxA, hxU, hxV⟩⟩,
      fun ⟨hxA, hxnU⟩ ↦ ⟨hxA, (hcov hxA).resolve_left hxnU⟩⟩
  have hAU_comp : IsCompact (A ∩ U) :=
    hAU_eq ▸ hw.attractor.isCompact.inter_right hV.isClosed_compl
  have hAV_comp : IsCompact (A ∩ V) :=
    hAV_eq ▸ hw.attractor.isCompact.inter_right hU.isClosed_compl
  obtain ⟨δ, hδ_pos, hδ_edist⟩ :=
    Metric.exists_pos_forall_lt_edist hAU_comp hAV_comp.isClosed hdisj
  have hδ_dist : ∀ x ∈ A ∩ U, ∀ y ∈ A ∩ V, (δ : ℝ) ≤ dist x y := fun x hx y hy ↦
    (ENNReal.coe_lt_coe.mp (eDist_nnDist x y ▸ hδ_edist x hx y hy)).le
  -- Step 2: pick level `n` with `r ^ n * diam A < δ` so every `n`-cell lies in `U` or `V`.
  have ⟨r, hr⟩ := hw
  obtain ⟨n, hn_lt⟩ := exists_pow_mul_diam_lt hr.lt_one (Metric.diam A) (NNReal.coe_pos.mpr hδ_pos)
  have hbase : ∀ u : Word ι, u.length = n → ifsCell w A u ⊆ U ∨ ifsCell w A u ⊆ V := by
    intro u hu_len
    by_contra hnot
    push Not at hnot
    rcases not_subset.mp hnot.1 with ⟨x, hxu, hxU⟩
    rcases not_subset.mp hnot.2 with ⟨y, hyu, hyV⟩
    have hxA : x ∈ A := ifsCell_subset_of_mapsTo (image_attractor_subset hw) u hxu
    have hyA : y ∈ A := ifsCell_subset_of_mapsTo (image_attractor_subset hw) u hyu
    have hxV : x ∈ A ∩ V := ⟨hxA, (hcov hxA).resolve_left hxU⟩
    have hyU : y ∈ A ∩ U := ⟨hyA, (hcov hyA).resolve_right hyV⟩
    have hdist_le : dist y x ≤ (r : ℝ) ^ n * Metric.diam A := by
      simpa only [hr.attractor_eq, hu_len] using dist_le_pow_mul_diam_of_mem_ifsCell hr hyu hxu
    linarith [hδ_dist y hyU x hxV]
  -- Step 3: propagate the dichotomy upward along overlap chains to `A ⊆ U ∨ A ⊆ V`.
  have hA_sub : A ⊆ U ∨ A ⊆ V :=
    ifsCell_subset_dichotomy_of_overlap_chain hw h_empty hchain hbase
  rcases hA_sub with hAU_sub | hAV_sub
  · rcases hAV with ⟨x, hxA, hxV⟩
    exact h_empty ⟨x, hxA, hAU_sub hxA, hxV⟩
  · rcases hAU with ⟨x, hxA, hxU⟩
    exact h_empty ⟨x, hxA, hxU, hAV_sub hxA⟩

/-- Necessary direction of Hata's connectedness theorem: if the attractor $A$ of a finite
nonempty hyperbolic IFS $w$ is connected, then any two branch indices $i, j \in \iota$ are joined
by a finite chain of overlapping $1$-cells $w_k(A) \cap w_\ell(A) \ne \emptyset$. -/
theorem IsHyperbolicIFS.overlap_connected_of_isConnected_attractor {w : ι → X → X}
    (hw : IsHyperbolicIFS w) (hconn : IsConnected (hw.attractor : Set X)) :
    ∀ i j : ι, Relation.ReflTransGen (IFSOverlapRel w (hw.attractor : Set X)) i j := by
  classical
  let A : Set X := (hw.attractor : Set X)
  intro i j
  let S₁ : Set ι := {k : ι | Relation.ReflTransGen (IFSOverlapRel w A) i k}
  let S₂ : Set ι := S₁ᶜ
  let C₁ : Set X := ⋃ k ∈ S₁, w k '' A
  let C₂ : Set X := ⋃ k ∈ S₂, w k '' A
  have hclosed : ∀ k : ι, IsClosed (w k '' A) := fun k ↦
    (hw.attractor.isCompact.image (hw.continuous k)).isClosed
  have hC₁_closed : IsClosed C₁ := (toFinite S₁).isClosed_biUnion fun k _ ↦ hclosed k
  have hC₂_closed : IsClosed C₂ := (toFinite S₂).isClosed_biUnion fun k _ ↦ hclosed k
  have hcov : A ⊆ C₁ ∪ C₂ := fun x hx ↦ by
    have hx' : x ∈ (hw.attractor : Set X) := hx
    rcases mem_iUnion.mp ((iUnion_image_attractor hw).symm ▸ hx') with ⟨k, hxk⟩
    by_cases hk : k ∈ S₁
    · exact Or.inl (mem_biUnion hk hxk)
    · exact Or.inr (mem_biUnion hk hxk)
  by_contra hj_not
  have hAC₁ : (A ∩ C₁).Nonempty := by
    rcases hw.attractor.nonempty.image (w i) with ⟨x, hx⟩
    exact ⟨x, image_attractor_subset hw i hx,
      mem_biUnion (Relation.ReflTransGen.refl : i ∈ S₁) hx⟩
  have hAC₂ : (A ∩ C₂).Nonempty := by
    rcases hw.attractor.nonempty.image (w j) with ⟨x, hx⟩
    exact ⟨x, image_attractor_subset hw j hx, mem_biUnion hj_not hx⟩
  rcases isPreconnected_closed_iff.mp hconn.isPreconnected C₁ C₂ hC₁_closed hC₂_closed hcov
      hAC₁ hAC₂ with
    ⟨x, _, hxC₁, hxC₂⟩
  rcases mem_iUnion₂.mp hxC₁ with ⟨k, hk, hxk⟩
  rcases mem_iUnion₂.mp hxC₂ with ⟨l, hl, hxl⟩
  exact hl (hk.tail ⟨x, hxk, hxl⟩)

/-- Hata's connectedness characterization for finite nonempty hyperbolic IFSs: the attractor $A$ is
connected if and only if any two branch indices are joined by a chain of overlapping $1$-cells. -/
theorem IsHyperbolicIFS.isConnected_attractor_iff_overlap_connected {w : ι → X → X}
    (hw : IsHyperbolicIFS w) :
    IsConnected (hw.attractor : Set X) ↔
      ∀ i j : ι, Relation.ReflTransGen (IFSOverlapRel w (hw.attractor : Set X)) i j :=
  ⟨hw.overlap_connected_of_isConnected_attractor, hw.isConnected_attractor_of_overlap_connected⟩

end OverlapAndConnectedness

/-! ### Two-branch connectedness criteria -/

section BinaryConnectedness

open Set

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

/-- Two-map specialization of Hata's connectedness theorem: for a hyperbolic IFS
$w : \mathrm{Fin}\,2 \to X \to X$, if $w_0(A) \cap w_1(A) \ne \emptyset$, then the attractor $A$
is connected. -/
theorem IsHyperbolicIFS.isConnected_attractor_fin_two {w : Fin 2 → X → X}
    (hw : IsHyperbolicIFS w)
    (hover : (w 0 '' (hw.attractor : Set X) ∩ w 1 '' (hw.attractor : Set X)).Nonempty) :
    IsConnected (hw.attractor : Set X) := by
  refine hw.isConnected_attractor_of_overlap_connected fun i j ↦ ?_
  have h01 : IFSOverlapRel w (hw.attractor : Set X) 0 1 := hover
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h01.symm
  · exact Relation.ReflTransGen.refl

/-- Characterization of connectedness for two-map hyperbolic IFSs: the attractor $A$ is connected
if and only if $w_0(A) \cap w_1(A) \ne \emptyset$. -/
theorem IsHyperbolicIFS.isConnected_attractor_iff_fin_two {w : Fin 2 → X → X}
    (hw : IsHyperbolicIFS w) :
    IsConnected (hw.attractor : Set X) ↔
      (w 0 '' (hw.attractor : Set X) ∩ w 1 '' (hw.attractor : Set X)).Nonempty := by
  refine ⟨fun hconn ↦ ?_, hw.isConnected_attractor_fin_two⟩
  have hchain := hw.overlap_connected_of_isConnected_attractor hconn 0 1
  have hcross : ∀ k : Fin 2,
      Relation.ReflTransGen (IFSOverlapRel w (hw.attractor : Set X)) 0 k →
      k = 0 ∨ IFSOverlapRel w (hw.attractor : Set X) 0 1 := by
    intro k hk
    induction hk with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | h01
      · rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hbc
      · exact Or.inr h01
  exact (hcross 1 hchain).resolve_left (by decide)

/-- Two-map fixed-point overlap connectedness criterion: for a hyperbolic IFS
$w : \mathrm{Fin}\,2 \to X \to X$, if $z_0$ is a fixed point of $w_0$, $z_1$ is a fixed point of
$w_1$, and $w_0(z_1) = w_1(z_0)$, then the attractor $A$ is connected. -/
theorem IsHyperbolicIFS.isConnected_attractor_fin_two_of_fixedPoints
    {w : Fin 2 → X → X} (hw : IsHyperbolicIFS w) {z₀ z₁ : X}
    (hz₀ : w 0 z₀ = z₀) (hz₁ : w 1 z₁ = z₁) (hmeet : w 0 z₁ = w 1 z₀) :
    IsConnected (hw.attractor : Set X) :=
  hw.isConnected_attractor_fin_two
    ⟨w 0 z₁, ⟨z₁, hw.fixedPoint_mem_attractor hz₁, rfl⟩,
      ⟨z₀, hw.fixedPoint_mem_attractor hz₀, hmeet.symm⟩⟩

end BinaryConnectedness

/-! ### Total disconnectedness and Barnsley's binary dichotomy -/

section TotalDisconnectednessAndDichotomy

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

section General

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- If every branch $w_i$ is injective on the attractor $A$ and the $1$-cells $w_i(A)$ are pairwise
disjoint, then any two distinct equal-length words $u \ne v$ yield disjoint cells $K_u$ and
$K_v$. -/
theorem IsHyperbolicIFS.disjoint_ifsCell_of_ne {w : ι → X → X} (hw : IsHyperbolicIFS w)
    (hinj : ∀ i : ι, Set.InjOn (w i) (hw.attractor : Set X))
    (hdisj : Pairwise (fun i j ↦
      Disjoint (w i '' (hw.attractor : Set X)) (w j '' (hw.attractor : Set X))))
    {u v : Word ι} (hlen : u.length = v.length) (hne : u ≠ v) :
    Disjoint (ifsCell w (hw.attractor : Set X) u) (ifsCell w (hw.attractor : Set X) v) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | cons i u' ih =>
    cases v with
    | nil => simp at hlen
    | cons j v' =>
      have hlen' : u'.length = v'.length := Nat.succ.inj hlen
      by_cases hij : i = j
      · subst hij
        have hne' : u' ≠ v' := fun h ↦ hne (congr_arg (i :: ·) h)
        have hdisj' := ih hlen' hne'
        rw [ifsCell_cons, ifsCell_cons]
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have haA : a ∈ (hw.attractor : Set X) :=
          ifsCell_subset_of_mapsTo (image_attractor_subset hw) u' ha
        have hbA : b ∈ (hw.attractor : Set X) :=
          ifsCell_subset_of_mapsTo (image_attractor_subset hw) v' hb
        have heq : a = b := hinj i haA hbA hab.symm
        exact Set.disjoint_left.mp hdisj' ha (heq ▸ hb)
      · rw [ifsCell_cons, ifsCell_cons]
        refine (hdisj hij).mono ?_ ?_
        · exact image_mono (ifsCell_subset_of_mapsTo (image_attractor_subset hw) u')
        · exact image_mono (ifsCell_subset_of_mapsTo (image_attractor_subset hw) v')

/-- Total disconnectedness criterion: if $w : \iota \to X \to X$ is a finite nonempty hyperbolic IFS
on a nonempty complete metric space such that each $w_i$ is injective on the attractor $A$ and the
$1$-cells $w_i(A)$ are pairwise disjoint, then $A$ is totally disconnected. -/
theorem IsHyperbolicIFS.isTotallyDisconnected_attractor_of_pairwise_disjoint
    {w : ι → X → X} (hw : IsHyperbolicIFS w)
    (hinj : ∀ i : ι, Set.InjOn (w i) (hw.attractor : Set X))
    (hdisj : Pairwise (fun i j ↦
      Disjoint (w i '' (hw.attractor : Set X)) (w j '' (hw.attractor : Set X)))) :
    IsTotallyDisconnected (hw.attractor : Set X) := by
  classical
  cases nonempty_fintype ι
  let A : Set X := (hw.attractor : Set X)
  have ⟨r, hr⟩ := hw
  intro S hSA hS x hxS y hyS
  by_contra hxy
  -- Step 1: choose level `n` with `r ^ n * diam A < dist x y` and locate `x` in an `n`-cell `K_u`.
  obtain ⟨n, hn_lt⟩ := exists_pow_mul_diam_lt hr.lt_one (Metric.diam A) (dist_pos.mpr hxy)
  have hdecomp := attractor_eq_iUnion_ifsCell (iUnion_image_attractor hw).symm n
  have hx_mem : x ∈ ⋃ w₁ ∈ wordsOfLength ι n, ifsCell w A w₁ := hdecomp ▸ hSA hxS
  rcases mem_iUnion₂.mp hx_mem with ⟨u, hu_len, hxu⟩
  rw [mem_wordsOfLength_iff] at hu_len
  -- Step 2: separate `S` by the disjoint closed union of `K_u` and the remaining `n`-cells.
  let C₁ : Set X := ifsCell w A u
  let C₂ : Set X := ⋃ v ∈ (wordsOfLengthFinset ι n).erase u, ifsCell w A v
  have hC₁_closed : IsClosed C₁ :=
    (isCompact_ifsCell hw.continuous hw.attractor.isCompact u).isClosed
  have hC₂_closed : IsClosed C₂ :=
    ((wordsOfLengthFinset ι n).erase u).finite_toSet.isClosed_biUnion fun v _ ↦
      (isCompact_ifsCell hw.continuous hw.attractor.isCompact v).isClosed
  have hcov : S ⊆ C₁ ∪ C₂ := by
    intro z hzS
    have hz_mem : z ∈ ⋃ w₁ ∈ wordsOfLength ι n, ifsCell w A w₁ := hdecomp ▸ hSA hzS
    rcases mem_iUnion₂.mp hz_mem with ⟨v, hv_len, hzv⟩
    rw [mem_wordsOfLength_iff] at hv_len
    by_cases hvu : v = u
    · subst hvu; exact Or.inl hzv
    · exact Or.inr
        (mem_biUnion (Finset.mem_erase.mpr ⟨hvu, mem_wordsOfLengthFinset_iff.mpr hv_len⟩) hzv)
  have hSC₁ : (S ∩ C₁).Nonempty := ⟨x, hxS, hxu⟩
  have hSC₂ : (S ∩ C₂).Nonempty := by
    have hy_mem : y ∈ ⋃ w₁ ∈ wordsOfLength ι n, ifsCell w A w₁ := hdecomp ▸ hSA hyS
    rcases mem_iUnion₂.mp hy_mem with ⟨v, hv_len, hyv⟩
    rw [mem_wordsOfLength_iff] at hv_len
    have hvu : v ≠ u := by
      intro hvu
      subst hvu
      have hle : dist x y ≤ (r : ℝ) ^ n * Metric.diam A := by
        simpa only [hr.attractor_eq, hu_len] using dist_le_pow_mul_diam_of_mem_ifsCell hr hxu hyv
      linarith
    exact ⟨y, hyS,
      mem_biUnion (Finset.mem_erase.mpr ⟨hvu, mem_wordsOfLengthFinset_iff.mpr hv_len⟩) hyv⟩
  rcases isPreconnected_closed_iff.mp hS C₁ C₂ hC₁_closed hC₂_closed hcov hSC₁ hSC₂ with
    ⟨_, _, hzC₁, hzC₂⟩
  rcases mem_iUnion₂.mp hzC₂ with ⟨v, hv_erase, hzv⟩
  rcases Finset.mem_erase.mp hv_erase with ⟨hvu, hv_fin⟩
  have hv_len : v.length = n := mem_wordsOfLengthFinset_iff.mp hv_fin
  exact Set.disjoint_left.mp
    (hw.disjoint_ifsCell_of_ne hinj hdisj (hu_len.trans hv_len.symm) hvu.symm) hzC₁ hzv

end General

section Binary

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

/-- Two-map total disconnectedness criterion: for a hyperbolic IFS $w : \mathrm{Fin}\,2 \to X \to
X$ whose branches are injective on the attractor $A$, if $w_0(A) \cap w_1(A) = \emptyset$, then
$A$ is totally disconnected. -/
theorem IsHyperbolicIFS.isTotallyDisconnected_attractor_fin_two
    {w : Fin 2 → X → X} (hw : IsHyperbolicIFS w)
    (hinj : ∀ i : Fin 2, Set.InjOn (w i) (hw.attractor : Set X))
    (hdisj : Disjoint (w 0 '' (hw.attractor : Set X)) (w 1 '' (hw.attractor : Set X))) :
    IsTotallyDisconnected (hw.attractor : Set X) := by
  refine hw.isTotallyDisconnected_attractor_of_pairwise_disjoint hinj fun i j hij ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact (hij rfl).elim
  · exact hdisj
  · exact hdisj.symm
  · exact (hij rfl).elim

/-- Barnsley's binary connectedness dichotomy: for a two-map hyperbolic IFS
$w : \mathrm{Fin}\,2 \to X \to X$ whose branches are injective on the attractor $A$, disjointness
$w_0(A) \cap w_1(A) = \emptyset$ implies that $A$ is totally disconnected, while overlap
$w_0(A) \cap w_1(A) \ne \emptyset$ implies that $A$ is connected. -/
theorem IsHyperbolicIFS.isConnected_or_isTotallyDisconnected_fin_two
    {w : Fin 2 → X → X} (hw : IsHyperbolicIFS w)
    (hinj : ∀ i : Fin 2, Set.InjOn (w i) (hw.attractor : Set X)) :
    (Disjoint (w 0 '' (hw.attractor : Set X)) (w 1 '' (hw.attractor : Set X)) →
        IsTotallyDisconnected (hw.attractor : Set X)) ∧
      ((w 0 '' (hw.attractor : Set X) ∩ w 1 '' (hw.attractor : Set X)).Nonempty →
        IsConnected (hw.attractor : Set X)) :=
  ⟨hw.isTotallyDisconnected_attractor_fin_two hinj, hw.isConnected_attractor_fin_two⟩

/-- Every two-map hyperbolic IFS whose branches are injective on the attractor $A$ has either a
connected attractor or a totally disconnected attractor. -/
theorem IsHyperbolicIFS.isConnected_or_isTotallyDisconnected_attractor
    {w : Fin 2 → X → X} (hw : IsHyperbolicIFS w)
    (hinj : ∀ i : Fin 2, Set.InjOn (w i) (hw.attractor : Set X)) :
    IsConnected (hw.attractor : Set X) ∨ IsTotallyDisconnected (hw.attractor : Set X) := by
  by_cases hover : (w 0 '' (hw.attractor : Set X) ∩ w 1 '' (hw.attractor : Set X)).Nonempty
  · exact Or.inl (hw.isConnected_attractor_fin_two hover)
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hover
    exact Or.inr (hw.isTotallyDisconnected_attractor_fin_two hinj hover)

end Binary

end TotalDisconnectednessAndDichotomy

/-! ### Concrete connectedness and total disconnectedness witnesses on $\mathbb{R}$ -/

section ConnectednessWitnesses

open Set
open scoped NNReal

/-- $0$ belongs to the attractor of `Dynamics.halfContractionIFS` as the fixed point of branch
$0$. -/
lemma zero_mem_attractor_halfContractionIFS :
    (0 : ℝ) ∈ (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) :=
  isHyperbolicIFS_halfContractionIFS.fixedPoint_mem_attractor (i := 0) (by
    simp only [halfContractionIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero, mul_zero])

/-- $2$ belongs to the attractor of `Dynamics.halfContractionIFS` as the fixed point of branch
$1$. -/
lemma two_mem_attractor_halfContractionIFS :
    (2 : ℝ) ∈ (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) :=
  isHyperbolicIFS_halfContractionIFS.fixedPoint_mem_attractor (i := 1) (by
    simp only [halfContractionIFS_apply, Fin.val_one, Nat.cast_one]; norm_num)

/-- Positive witness on $\mathbb{R}$: the attractor of `Dynamics.halfContractionIFS` is
connected, because $0$ and $2$ belong to the attractor and
$w_0(2) = 1 = w_1(0) \in w_0(A) \cap w_1(A)$. -/
theorem isConnected_attractor_halfContractionIFS :
    IsConnected (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) := by
  refine isHyperbolicIFS_halfContractionIFS.isConnected_attractor_fin_two ⟨1, ?_, ?_⟩
  · exact ⟨2, two_mem_attractor_halfContractionIFS, by
      simp only [halfContractionIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero]; norm_num⟩
  · exact ⟨0, zero_mem_attractor_halfContractionIFS, by
      simp only [halfContractionIFS_apply, Fin.val_one, Nat.cast_one]; norm_num⟩

/-- Negative witness on $\mathbb{R}$: the attractor of `Dynamics.halfContractionIFS` is not totally
disconnected. -/
theorem not_isTotallyDisconnected_attractor_halfContractionIFS :
    ¬ IsTotallyDisconnected (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) := by
  intro htd
  have hsub : (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ).Subsingleton :=
    htd _ Subset.rfl isConnected_attractor_halfContractionIFS.isPreconnected
  have h02 : (0 : ℝ) = 2 :=
    hsub zero_mem_attractor_halfContractionIFS two_mem_attractor_halfContractionIFS
  norm_num at h02

/-- The middle-thirds Cantor IFS on $\mathbb{R}$, given by $w_0(x) = x / 3$ and
$w_1(x) = x / 3 + 2 / 3$. -/
@[expose]
noncomputable def cantorThirdIFS (i : Fin 2) (x : ℝ) : ℝ :=
  (x + 2 * (i : ℝ)) / 3

/-- Definitional equality for `Dynamics.cantorThirdIFS`. -/
lemma cantorThirdIFS_def :
    cantorThirdIFS = fun (i : Fin 2) (x : ℝ) ↦ (x + 2 * (i : ℝ)) / 3 :=
  rfl

/-- Pointwise evaluation of `Dynamics.cantorThirdIFS`. -/
@[simp, grind =]
lemma cantorThirdIFS_apply (i : Fin 2) (x : ℝ) :
    cantorThirdIFS i x = (x + 2 * (i : ℝ)) / 3 :=
  rfl

/-- Branch $0$ of `Dynamics.cantorThirdIFS` is $x \mapsto x / 3$. -/
lemma cantorThirdIFS_zero (x : ℝ) : cantorThirdIFS 0 x = x / 3 := by
  simp

/-- Branch $1$ of `Dynamics.cantorThirdIFS` is $x \mapsto x / 3 + 2 / 3$. -/
lemma cantorThirdIFS_one (x : ℝ) : cantorThirdIFS 1 x = x / 3 + 2 / 3 := by
  simp only [cantorThirdIFS_apply, Fin.val_one, Nat.cast_one]
  ring

/-- Each branch of `Dynamics.cantorThirdIFS` is a contracting similarity on $\mathbb{R}$ with
ratio $1/3$. -/
theorem isContractingSimilarity_cantorThirdIFS (i : Fin 2) :
    IsContractingSimilarity (1 / 3) (cantorThirdIFS i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [cantorThirdIFS_apply, Real.dist_eq]
  have hsub : (x + 2 * (i : ℝ)) / 3 - (y + 2 * (i : ℝ)) / 3 = (1 / 3 : ℝ) * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- `Dynamics.cantorThirdIFS` is hyperbolic on $\mathbb{R}$ with contraction factor $1/3$. -/
theorem isHyperbolicIFSWith_cantorThirdIFS :
    IsHyperbolicIFSWith (1 / 3) cantorThirdIFS := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_cantorThirdIFS i).dist_eq x y]
  push_cast
  exact le_rfl

/-- `Dynamics.cantorThirdIFS` is hyperbolic on $\mathbb{R}$. -/
theorem isHyperbolicIFS_cantorThirdIFS : IsHyperbolicIFS cantorThirdIFS :=
  isHyperbolicIFSWith_cantorThirdIFS.isHyperbolicIFS

/-- The attractor of `Dynamics.cantorThirdIFS` is contained in $[0, 1] \subseteq \mathbb{R}$. -/
theorem attractor_cantorThirdIFS_subset_Icc :
    (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
  refine attractor_subset_of_mapsTo isHyperbolicIFS_cantorThirdIFS isClosed_Icc
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ fun i x hx ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [cantorThirdIFS_zero, mem_Icc]
    constructor <;> linarith [hx.1, hx.2]
  · rw [cantorThirdIFS_one, mem_Icc]
    constructor <;> linarith [hx.1, hx.2]

/-- The two $1$-cells of the middle-thirds Cantor attractor are disjoint:
$w_0(A) \cap w_1(A) = \emptyset$. -/
theorem disjoint_image_cantorThirdIFS :
    Disjoint (cantorThirdIFS 0 '' (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ))
      (cantorThirdIFS 1 '' (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hx' := attractor_cantorThirdIFS_subset_Icc hx
  have hy' := attractor_cantorThirdIFS_subset_Icc hy
  rw [cantorThirdIFS_zero, cantorThirdIFS_one] at hxy
  linarith [hx'.2, hy'.1]

/-- Each branch of `Dynamics.cantorThirdIFS` is injective on the Cantor attractor. -/
lemma injOn_cantorThirdIFS (i : Fin 2) :
    Set.InjOn (cantorThirdIFS i) (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ) := by
  intro x _ y _ hxy
  simp only [cantorThirdIFS_apply] at hxy
  linarith

/-- Positive witness on $\mathbb{R}$: the attractor of `Dynamics.cantorThirdIFS` is totally
disconnected. -/
theorem isTotallyDisconnected_attractor_cantorThirdIFS :
    IsTotallyDisconnected (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ) :=
  isHyperbolicIFS_cantorThirdIFS.isTotallyDisconnected_attractor_fin_two
    injOn_cantorThirdIFS disjoint_image_cantorThirdIFS

/-- Negative witness on $\mathbb{R}$: the attractor of `Dynamics.cantorThirdIFS` is not
connected. -/
theorem not_isConnected_attractor_cantorThirdIFS :
    ¬ IsConnected (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ) := by
  intro hconn
  have h0 : (0 : ℝ) ∈ (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ) :=
    isHyperbolicIFS_cantorThirdIFS.fixedPoint_mem_attractor (i := 0) (by
      rw [cantorThirdIFS_zero]; norm_num)
  have h1 : (1 : ℝ) ∈ (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ) :=
    isHyperbolicIFS_cantorThirdIFS.fixedPoint_mem_attractor (i := 1) (by
      rw [cantorThirdIFS_one]; norm_num)
  have hsub : (isHyperbolicIFS_cantorThirdIFS.attractor : Set ℝ).Subsingleton :=
    isTotallyDisconnected_attractor_cantorThirdIFS _ Subset.rfl hconn.isPreconnected
  have h01 : (0 : ℝ) = 1 := hsub h0 h1
  norm_num at h01

end ConnectednessWitnesses

end Dynamics
