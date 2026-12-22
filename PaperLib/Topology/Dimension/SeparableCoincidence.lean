module

public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Dimension.TotallyNormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.MetricCompactification
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Coincidence of Inductive and Covering Dimensions on Separable Metrizable Spaces

Coincidence of the three classical dimension functions $\mathrm{ind}(X)$, $\mathrm{Ind}(X)$, and
$\dim X$ on separable metrizable spaces, together with isolated-complement permanence on completely
normal spaces:
1. **Baire level-set cuts and Smirnov subtraction**: compact metric reduction via Hurewicz's
   dimension-preserving compactification, Baire-category level-set cuts of open-cover partition
   maps (`dim < m → ind < m`), and Smirnov's countable open subtraction (`ind < m → Ind < m`).
2. **Urysohn–Tumarkin–Hurewicz dimension coincidence**: mutual equivalence of `HasCoveringDimLT`,
   `HasSmallInductiveDimensionLT`, and `HasLargeInductiveDimensionLT` (and `LE` counterparts),
   equality $\mathrm{ind}(X) = \mathrm{Ind}(X) = \dim X$ across all universes on separable
   metrizable spaces, and exact evaluations on $\mathbb{R}^n$, `Fin n → ℝ`, and $[0, 1]^n$.
3. **Isolated-complement permanence**: `hasLargeInductiveDimensionLE_of_isClosed_isDiscrete_compl`
   on completely normal spaces, automatic $T_1$ separation on totally normal spaces with closed
   $T_1$ core and discrete complement, and the formulas $\mathrm{ind}(Y) = \mathrm{Ind}(Y) =
   \dim Y = \max(0, \dim A)$ (and $= \dim A$ when $A$ is nonempty).

## Main declarations

- `hasCoveringDimLT_separable_metrizable_tfae`,
  `hasCoveringDimLT_iff_hasSmallInductiveDimensionLT`,
  `hasCoveringDimLT_iff_hasLargeInductiveDimensionLT`,
  `hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT`.
- `smallInductiveDimension_eq_coveringDim`, `largeInductiveDimension_eq_coveringDim`,
  `smallInductiveDimension_eq_largeInductiveDimension`, `smallInductiveDimension_euclideanSpace`,
  `largeInductiveDimension_euclideanSpace`, `smallInductiveDimension_unitCube`,
  `largeInductiveDimension_unitCube`.
- `hasLargeInductiveDimensionLE_of_isClosed_isDiscrete_compl`,
  `largeInductiveDimension_le_max_zero_of_isClosed_isDiscrete_compl`,
  `smallInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl`,
  `largeInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl`,
  `coveringDim_eq_max_zero_of_isClosed_isDiscrete_compl`.

## References

* Vitalij A. Chatyrko, *On a modification of finite-dimensional Niemytzki spaces*,
  arXiv:2405.02708 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Order Set Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

universe u

section ClosedSubsetLargeInductive

variable {X : Type*} [TopologicalSpace X]

private lemma isClosedEmbedding_subtype_codRestrict {F M : Set X} (hF : IsClosed F) (hFM : F ⊆ M) :
    IsClosedEmbedding (Set.codRestrict (Subtype.val : F → X) M fun x ↦ hFM x.property) :=
  ⟨IsEmbedding.subtypeVal.codRestrict M fun x ↦ hFM x.property,
    (show range (Set.codRestrict (Subtype.val : F → X) M fun x ↦ hFM x.property) =
        (Subtype.val : M → X) ⁻¹' F by ext ⟨x, _⟩; simp) ▸ hF.preimage continuous_subtypeVal⟩

/-- Closed subsets $F \subseteq M \subseteq X$ inherit `HasLargeInductiveDimensionLT` from $M$. -/
theorem IsClosed.hasLargeInductiveDimensionLT_of_subset {F M : Set X} (hF : IsClosed F)
    (hFM : F ⊆ M) {n : ℕ} (hM : HasLargeInductiveDimensionLT M n) :
    HasLargeInductiveDimensionLT F n :=
  (isClosedEmbedding_subtype_codRestrict hF hFM).hasLargeInductiveDimensionLT hM

/-- Closed subsets $F \subseteq M \subseteq X$ inherit `HasLargeInductiveDimensionLE` from $M$. -/
theorem IsClosed.hasLargeInductiveDimensionLE_of_subset {F M : Set X} (hF : IsClosed F)
    (hFM : F ⊆ M) {n : ℕ} (hM : HasLargeInductiveDimensionLE M n) :
    HasLargeInductiveDimensionLE F n := hF.hasLargeInductiveDimensionLT_of_subset hFM hM

/-- If $F \subseteq M \subseteq X$ with $F$ closed in $X$, then
$\mathrm{Ind}(F) \le \mathrm{Ind}(M)$. -/
theorem IsClosed.largeInductiveDimension_le_of_subset {F M : Set X} (hF : IsClosed F)
    (hFM : F ⊆ M) : largeInductiveDimension F ≤ largeInductiveDimension M :=
  (isClosedEmbedding_subtype_codRestrict hF hFM).largeInductiveDimension_le

end ClosedSubsetLargeInductive

section SeparableMetrizableCoincidence

private lemma secondCountableTopology_of_metrizable_separable (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] : SecondCountableTopology X := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact UniformSpace.secondCountable_of_separable X

private lemma exists_homeomorph_type_zero (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      @MetrizableSpace Y tY ∧ @SeparableSpace Y tY ∧ Nonempty (@Homeomorph X Y _ tY) := by
  have : SecondCountableTopology X := secondCountableTopology_of_metrizable_separable X
  obtain ⟨e, he⟩ := TopologicalSpace.exists_embedding_l_infty X
  have : SecondCountableTopology (range e) :=
    he.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact ⟨range e, inferInstance, inferInstance, inferInstance, ⟨he.toHomeomorph⟩⟩

private lemma smirnov_hasLargeInductiveDimensionLT_succ {X : Type} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] {d : ℕ}
    (ih : ∀ S : Set X, IsClosed S →
      (HasCoveringDimLT S (d + 1) ↔ HasSmallInductiveDimensionLT S (d + 1)) ∧
        (HasSmallInductiveDimensionLT S (d + 1) ↔ HasLargeInductiveDimensionLT S (d + 1)))
    (hind : HasSmallInductiveDimensionLT X (d + 2)) :
    HasLargeInductiveDimensionLT X (d + 2) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · infer_instance
  have : SecondCountableTopology X := secondCountableTopology_of_metrizable_separable X
  rw [hasLargeInductiveDimensionLT_succ_iff]; intro E F hE hF hEF
  have hex (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      (Disjoint (closure V) F ∨ Disjoint (closure V) E) ∧
      HasSmallInductiveDimensionLT (frontier V) (d + 1) := by
    by_cases hxF : x ∈ F
    · obtain ⟨V, hVo, hxV, hVE, hfV⟩ := hasSmallInductiveDimensionLT_succ_iff_disjoint_closure.mp
        hind x E hE (Set.disjoint_right.mp hEF hxF)
      exact ⟨V, hVo, hxV, Or.inr hVE, hfV⟩
    · obtain ⟨V, hVo, hxV, hVF, hfV⟩ := hasSmallInductiveDimensionLT_succ_iff_disjoint_closure.mp
        hind x F hF hxF
      exact ⟨V, hVo, hxV, Or.inl hVF, hfV⟩
  choose V hVo hxV hVdisj hVf using hex
  obtain ⟨t, ht_cnt, ht_cov⟩ := isLindelof_univ.elim_countable_subcover V hVo
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  have ht_ne : t.Nonempty := let ⟨y, hy, _⟩ := mem_iUnion₂.mp (ht_cov (mem_univ hX.some)); ⟨y, hy⟩
  let _ : Countable t := ht_cnt.to_subtype; let _ : Nonempty t := ht_ne.to_subtype
  obtain ⟨c, hc⟩ := exists_surjective_nat t
  let xk (k : ℕ) : X := (c k).val
  have hVcov (x : X) : ∃ k : ℕ, x ∈ V (xk k) := by
    obtain ⟨y, hy, hxVy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    obtain ⟨k, hk⟩ := hc ⟨y, hy⟩; exact ⟨k, by simpa [xk, hk] using hxVy⟩
  let U (k : ℕ) : Set X := if Disjoint (closure (V (xk k))) F then V (xk k) else ∅
  let W (k : ℕ) : Set X := if Disjoint (closure (V (xk k))) F then ∅ else V (xk k)
  have hUo (k : ℕ) : IsOpen (U k) := by dsimp [U]; split_ifs <;> [exact hVo _; exact isOpen_empty]
  have hWo (k : ℕ) : IsOpen (W k) := by dsimp [W]; split_ifs <;> [exact isOpen_empty; exact hVo _]
  have hUF (k : ℕ) : Disjoint (closure (U k)) F := by
    dsimp [U]; split_ifs with h <;> [exact h; simp]
  have hWE (k : ℕ) : Disjoint (closure (W k)) E := by
    dsimp [W]; split_ifs with h <;> [simp; exact (hVdisj (xk k)).resolve_left h]
  have hUW (k : ℕ) : U k ∪ W k = V (xk k) := by dsimp [U, W]; split_ifs <;> simp
  have hfrU (k : ℕ) : frontier (U k) ⊆ frontier (V (xk k)) := by dsimp [U]; split_ifs <;> simp
  have hfrW (k : ℕ) : frontier (W k) ⊆ frontier (V (xk k)) := by dsimp [W]; split_ifs <;> simp
  let G : Set X := ⋃ k : ℕ, U k \ ⋃ j ≤ k, closure (W j)
  let H : Set X := ⋃ k : ℕ, W k \ ⋃ j < k, closure (U j)
  have hGo : IsOpen G := isOpen_iUnion fun k ↦
    (hUo k).sdiff ((Set.finite_le_nat k).isClosed_biUnion fun _ _ ↦ isClosed_closure)
  have hHo : IsOpen H := isOpen_iUnion fun k ↦
    (hWo k).sdiff ((Set.finite_lt_nat k).isClosed_biUnion fun _ _ ↦ isClosed_closure)
  have hGH : Disjoint G H := Set.disjoint_left.mpr fun x hxG hxH ↦ by
    obtain ⟨k, hxUk, hnotW⟩ := mem_iUnion.mp hxG; obtain ⟨m, hxWm, hnotU⟩ := mem_iUnion.mp hxH
    exact (le_or_gt m k).elim (fun hmk ↦ hnotW (mem_iUnion₂.mpr ⟨m, hmk, subset_closure hxWm⟩))
      fun hkm ↦ hnotU (mem_iUnion₂.mpr ⟨k, hkm, subset_closure hxUk⟩)
  have hEG : E ⊆ G := fun x hxE ↦ by
    obtain ⟨k, hxk⟩ := hVcov x; rw [← hUW k] at hxk
    exact mem_iUnion.mpr ⟨k, hxk.resolve_right fun hxWk ↦
      Set.disjoint_left.mp (hWE k) (subset_closure hxWk) hxE,
      fun hxcl ↦ let ⟨j, _, hxj⟩ := mem_iUnion₂.mp hxcl; Set.disjoint_left.mp (hWE j) hxj hxE⟩
  have hFH : F ⊆ H := fun x hxF ↦ by
    obtain ⟨k, hxk⟩ := hVcov x; rw [← hUW k] at hxk
    exact mem_iUnion.mpr ⟨k, hxk.resolve_left fun hxUk ↦
      Set.disjoint_left.mp (hUF k) (subset_closure hxUk) hxF,
      fun hxcl ↦ let ⟨j, _, hxj⟩ := mem_iUnion₂.mp hxcl; Set.disjoint_left.mp (hUF j) hxj hxF⟩
  have hclG_H : closure G ⊆ Hᶜ := closure_minimal hGH.subset_compl_right hHo.isClosed_compl
  have hfrG_sub : frontier G ⊆ ⋃ k : ℕ, frontier (V (xk k)) := fun x hxfr ↦ by
    rw [hGo.frontier_eq] at hxfr
    have hex_cl : ∃ n : ℕ, x ∈ closure (U n) ∪ closure (W n) := by
      obtain ⟨k, hxk⟩ := hVcov x; rw [← hUW k] at hxk
      exact ⟨k, hxk.imp (fun h ↦ subset_closure h) (fun h ↦ subset_closure h)⟩
    let n₀ := Nat.find hex_cl
    have hmin (j : ℕ) (hj : j < n₀) : x ∉ closure (U j) ∧ x ∉ closure (W j) :=
      ⟨fun hU ↦ Nat.find_min hex_cl hj (Or.inl hU), fun hW ↦ Nat.find_min hex_cl hj (Or.inr hW)⟩
    by_cases hxW : x ∈ closure (W n₀)
    · have hxnotW : x ∉ W n₀ := fun hxWn₀ ↦ hclG_H hxfr.1 <| mem_iUnion.mpr
        ⟨n₀, hxWn₀, fun hlt ↦ let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hlt; (hmin j hj).1 hxj⟩
      exact mem_iUnion.mpr ⟨n₀, hfrW n₀ ((hWo n₀).frontier_eq.symm ▸ ⟨hxW, hxnotW⟩)⟩
    · have hxU : x ∈ closure (U n₀) := (Nat.find_spec hex_cl).resolve_right hxW
      have hxnotU : x ∉ U n₀ := fun hxUn₀ ↦ hxfr.2 <| mem_iUnion.mpr ⟨n₀, hxUn₀, fun hle ↦
        let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hle
        (lt_or_eq_of_le hj).elim (fun hlt ↦ (hmin j hlt).2 hxj) fun heq ↦ hxW (heq ▸ hxj)⟩
      exact mem_iUnion.mpr ⟨n₀, hfrU n₀ ((hUo n₀).frontier_eq.symm ▸ ⟨hxU, hxnotU⟩)⟩
  refine ⟨G, hGo, hEG, Set.disjoint_left.mpr fun x hxcl hxF ↦ hclG_H hxcl (hFH hxF), ?_⟩
  let K (k : ℕ) : Set (frontier G) := (Subtype.val : frontier G → X) ⁻¹' frontier (V (xk k))
  have hK_cov : (⋃ k : ℕ, K k) = univ := eq_univ_of_forall fun z ↦
    let ⟨k, hzk⟩ := mem_iUnion.mp (hfrG_sub z.property); mem_iUnion.mpr ⟨k, hzk⟩
  have hdim_frG : HasCoveringDimLT (frontier G) (d + 1) :=
    hasCoveringDimLT_of_countable_isClosed_cover
      (fun k ↦ isClosed_frontier.preimage continuous_subtypeVal) hK_cov fun k ↦ by
        have himg_cl : IsClosed ((Subtype.val : frontier G → X) '' K k) := by
          rw [Subtype.image_preimage_coe]; exact isClosed_frontier.inter isClosed_frontier
        exact ((Set.subtypeImageHomeomorph (K k)).hasCoveringDimLT (d + 1)).mpr
          (himg_cl.hasCoveringDimLT_of_subset (by rintro _ ⟨_, hz, rfl⟩; exact hz)
            ((ih (frontier (V (xk k))) isClosed_frontier).1.mpr (hVf (xk k))))
  exact (ih (frontier G) isClosed_frontier).2.mp
    ((ih (frontier G) isClosed_frontier).1.mp hdim_frG)

private lemma isOpen_baireCutSet {M : Type} [MetricSpace M] [CompactSpace M]
    {x₀ : M} {O : Set M} (d r : ℕ) :
    IsOpen {f : {f : M →ᵇ ℝ | f x₀ = 0 ∧ ∀ y ∈ Oᶜ, f y = 1} |
      ∃ (s : ℕ) (U : Fin s → Set M), (∀ i, IsOpen (U i)) ∧
        (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / ((r : ℝ) + 1)) ∧
        f.val ⁻¹' {1 / 2} ⊆ ⋃ i, U i ∧ ∀ z : M, {i : Fin s | z ∈ U i}.ncard ≤ d + 1} := by
  rw [Metric.isOpen_iff]; rintro f ⟨s, U, hUo, hUdist, hUcov, hUcard⟩
  let W : Set M := ⋃ i, U i
  have hKc : IsClosed Wᶜ := (isOpen_iUnion hUo).isClosed_compl
  rcases Wᶜ.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun g _ ↦ ⟨s, U, hUo, hUdist, ?_, hUcard⟩⟩
    change g.val ⁻¹' {1 / 2} ⊆ W; rw [compl_empty_iff.mp hK_emp]; exact subset_univ _
  · obtain ⟨z₀, hz₀K, hmin⟩ := hKc.isCompact.exists_isMinOn hK_ne
      (f.val.continuous.sub continuous_const).abs.continuousOn
    let ε : ℝ := |f.val z₀ - 1 / 2|
    have hε_pos : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hz₀K (hUcov h))
    refine ⟨ε / 2, half_pos hε_pos, fun g hg ↦ ⟨s, U, hUo, hUdist, fun z hz ↦ ?_, hUcard⟩⟩
    by_contra hzW
    have hmin_z : ε ≤ |f.val z - 1 / 2| := hmin hzW
    have hdgf : dist g.val f.val < ε / 2 := by simpa [Subtype.dist_eq] using Metric.mem_ball.mp hg
    have hdpt : |g.val z - f.val z| < ε / 2 :=
      Real.dist_eq (g.val z) (f.val z) ▸
          (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt hdgf
    have hgz : g.val z = 1 / 2 := hz
    have habs : |f.val z - 1 / 2| = |g.val z - f.val z| := by rw [hgz, abs_sub_comm]
    linarith

private lemma exists_baireCut_vertex_values {M : Type} [MetricSpace M] {x₀ : M} {O : Set M}
    {f₀ : M →ᵇ ℝ} (hf₀_x0 : f₀ x₀ = 0) (hf₀_Oc : ∀ y ∈ Oᶜ, f₀ y = 1) {η' δ δ_f : ℝ}
    (hη' : 0 < η') (hδ_f : δ ≤ δ_f) (hδ_ρ : δ ≤ Metric.infDist x₀ Oᶜ / 2)
    (hρ_pos : 0 < Metric.infDist x₀ Oᶜ)
    (hosc : ∀ ⦃a b : M⦄, dist a b < δ_f → dist (f₀ a) (f₀ b) < η' / 2) {N : ℕ} {V : Fin N → Set M}
    (hVdist : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y < δ) :
    ∃ y : Fin N → ℝ, (∀ j, y j ≠ 1 / 2) ∧ (∀ j, x₀ ∈ V j → y j = 0) ∧
      (∀ j, ∀ z ∈ V j, z ∈ Oᶜ → y j = 1) ∧ ∀ j, ∀ z ∈ V j, |y j - f₀ z| < η' := by
  classical
  let y (j : Fin N) : ℝ :=
    if x₀ ∈ V j then 0
    else if (V j ∩ Oᶜ).Nonempty then 1
    else if hVj : (V j).Nonempty then
      if f₀ hVj.some = 1 / 2 then 1 / 2 + η' / 4 else f₀ hVj.some
    else 0
  refine ⟨y, fun j ↦ ?_, fun j hj ↦ by simp [y, hj], fun j z hzV hzO ↦ ?_, fun j z hzV ↦ ?_⟩
  · dsimp only [y]
    split_ifs with h1 h2 h3 h4 <;> [norm_num; norm_num; linarith; exact h4; norm_num]
  · have hx₀_not : x₀ ∉ V j := fun hx₀V ↦ by
      linarith [hVdist j x₀ hx₀V z hzV, Metric.infDist_le_dist_of_mem (x := x₀) hzO, hδ_ρ, hρ_pos]
    simp [y, hx₀_not, show (V j ∩ Oᶜ).Nonempty from ⟨z, hzV, hzO⟩]
  · dsimp only [y]; split_ifs with h1 h2 h3 h4
    · have hf := hosc ((hVdist j z hzV x₀ h1).trans_le hδ_f)
      rw [hf₀_x0, Real.dist_eq, sub_zero] at hf; rw [zero_sub, abs_neg]; linarith
    · obtain ⟨w, hwV, hwO⟩ := h2
      have hf := hosc ((hVdist j z hzV w hwV).trans_le hδ_f)
      rw [hf₀_Oc w hwO, Real.dist_eq, abs_sub_comm] at hf; linarith
    · have hf : |1 / 2 - f₀ z| < η' / 2 := by
        simpa [Real.dist_eq, h4] using hosc ((hVdist j h3.some h3.some_mem z hzV).trans_le hδ_f)
      rw [abs_lt] at hf ⊢; exact ⟨by linarith, by linarith⟩
    · have hf : |f₀ h3.some - f₀ z| < η' / 2 := by
        simpa [Real.dist_eq] using hosc ((hVdist j h3.some h3.some_mem z hzV).trans_le hδ_f)
      linarith
    · exact (h3 ⟨z, hzV⟩).elim

private lemma dense_baireCutSet {M : Type} [MetricSpace M] [CompactSpace M]
    {x₀ : M} {O : Set M} (hO : IsOpen O) (hx₀O : x₀ ∈ O) (hO_ne : O ≠ univ)
    {d : ℕ} (hM_dim : HasCoveringDimLT M (d + 2)) (r : ℕ) :
    Dense {f : {f : M →ᵇ ℝ | f x₀ = 0 ∧ ∀ y ∈ Oᶜ, f y = 1} |
      ∃ (s : ℕ) (U : Fin s → Set M), (∀ i, IsOpen (U i)) ∧
        (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / ((r : ℝ) + 1)) ∧
        f.val ⁻¹' {1 / 2} ⊆ ⋃ i, U i ∧ ∀ z : M, {i : Fin s | z ∈ U i}.ncard ≤ d + 1} := by
  classical
  rw [Metric.dense_iff]; intro f₀ η hη
  have hρ₀_pos : 0 < Metric.infDist x₀ Oᶜ :=
    (hO.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hO_ne)).mp
      (notMem_compl_iff.mpr hx₀O)
  let η' : ℝ := min (η / 2) (1 / 4)
  have hη'_pos : 0 < η' := lt_min (half_pos hη) (by norm_num)
  obtain ⟨δ_f, hδ_f_pos, hosc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f₀.val.continuous) (η' / 2) (half_pos hη'_pos)
  let δ : ℝ := min δ_f (min (Metric.infDist x₀ Oᶜ / 2) (1 / (2 * ((r : ℝ) + 1))))
  have hδ_pos : 0 < δ := lt_min hδ_f_pos (lt_min (half_pos hρ₀_pos) (by positivity))
  have hδ_r : δ < 1 / ((r : ℝ) + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt <| by
      rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]; linarith
  obtain ⟨N, V, hVo, hVc, hVcard, hVdist⟩ :=
    Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mp hM_dim δ hδ_pos
  obtain ⟨y, hy_ne, hy_x0, hy_Oc, hy_approx⟩ :=
      exists_baireCut_vertex_values f₀.property.1 f₀.property.2 hη'_pos
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hρ₀_pos hosc hVdist
  let φ := Metric.openCoverPartition V
  have hφ0 (j : Fin N) {z : M} (hj : z ∉ V j) : φ j z = 0 :=
    (Metric.openCoverPartition_eq_zero_iff hVo hVc).mpr hj
  have hφ_nn (j : Fin N) (z : M) : 0 ≤ φ j z := Metric.openCoverPartition_nonneg V j z
  have hφ_sum (z : M) : ∑ j : Fin N, φ j z = 1 := Metric.sum_openCoverPartition hVo hVc z
  let g_bcf : M →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ ∑ j : Fin N, φ j z * y j, continuous_finsetSum _ fun j _ ↦
      (Metric.continuous_openCoverPartition hVo hVc j).mul continuous_const⟩
  have hg_x0 : g_bcf x₀ = 0 := by
    change ∑ j : Fin N, φ j x₀ * y j = 0
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : x₀ ∈ V j <;> [rw [hy_x0 j hj, mul_zero]; rw [hφ0 j hj, zero_mul]]
  have hg_Oc : ∀ z ∈ Oᶜ, g_bcf z = 1 := fun z hzO ↦ by
    change ∑ j : Fin N, φ j z * y j = 1
    have hterm (j : Fin N) : φ j z * y j = φ j z := by
      by_cases hj : z ∈ V j <;> [rw [hy_Oc j z hj hzO, mul_one]; rw [hφ0 j hj, zero_mul]]
    simp_rw [hterm]; exact hφ_sum z
  let g : {f : M →ᵇ ℝ | f x₀ = 0 ∧ ∀ y ∈ Oᶜ, f y = 1} := ⟨g_bcf, hg_x0, hg_Oc⟩
  have hg_dist : dist g f₀ < η := by
    rw [Subtype.dist_eq]
    refine ((BoundedContinuousFunction.dist_le hη'_pos.le).mpr fun z ↦ ?_).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hη))
    rw [Real.dist_eq]
    have hdiff : g_bcf z - f₀.val z = ∑ j : Fin N, φ j z * (y j - f₀.val z) := by
      change (∑ j : Fin N, φ j z * y j) - f₀.val z = _
      have hf1 : f₀.val z = ∑ j : Fin N, φ j z * f₀.val z := by
          rw [← Finset.sum_mul, hφ_sum z, one_mul]
      nth_rw 1 [hf1]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
    rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hφ_sum z, one_mul])
    rw [abs_mul, abs_of_nonneg (hφ_nn j z)]
    by_cases hj : z ∈ V j
    · exact mul_le_mul_of_nonneg_left (hy_approx j z hj).le (hφ_nn j z)
    · rw [hφ0 j hj, zero_mul, zero_mul]
  refine ⟨g, Metric.mem_ball.mpr hg_dist, ?_⟩
  let J_pos : Finset (Fin N) := Finset.univ.filter fun j ↦ 1 / 2 < y j
  let J_neg : Finset (Fin N) := Finset.univ.filter fun j ↦ y j < 1 / 2
  let eqv := J_pos.equivFin
  let U (i : Fin J_pos.card) : Set M := V (eqv.symm i).val ∩ ⋃ k ∈ J_neg, V k
  refine ⟨J_pos.card, U, fun i ↦ (hVo _).inter (isOpen_biUnion fun k _ ↦ hVo k),
    fun i x₁ hx₁ x₂ hx₂ ↦ (hVdist _ x₁ hx₁.1 x₂ hx₂.1).trans hδ_r, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · have hgz : ∑ j : Fin N, φ j z * y j = 1 / 2 := hz
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hVc ▸ mem_univ z)
    have hφ_pos : 0 < φ j₀ z := (Metric.openCoverPartition_pos_iff hVo hVc).mpr hj₀
    have hex_pos : ∃ j₁ ∈ J_pos, z ∈ V j₁ := by
      by_contra! hall
      have hlt : ∑ j : Fin N, φ j z * y j < ∑ j : Fin N, φ j z * (1 / 2) :=
        Finset.sum_lt_sum (fun j _ ↦ by
          by_cases hj : z ∈ V j
          · exact mul_le_mul_of_nonneg_left (not_lt.mp fun hgt ↦
              hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩) hj) (hφ_nn j z)
          · rw [hφ0 j hj, zero_mul, zero_mul]) ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (not_lt.mp fun hgt ↦
              hall j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hgt⟩) hj₀) (hy_ne j₀)) hφ_pos⟩
      rw [← Finset.sum_mul, hφ_sum z, one_mul] at hlt; linarith
    have hex_neg : ∃ k₁ ∈ J_neg, z ∈ V k₁ := by
      by_contra! hall
      have hgt : ∑ j : Fin N, φ j z * (1 / 2) < ∑ j : Fin N, φ j z * y j :=
        Finset.sum_lt_sum (fun j _ ↦ by
          by_cases hj : z ∈ V j
          · exact mul_le_mul_of_nonneg_left (not_lt.mp fun hlt ↦
              hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) hj) (hφ_nn j z)
          · rw [hφ0 j hj, zero_mul, zero_mul]) ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (not_lt.mp fun hlt ↦
              hall j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩) hj₀) (hy_ne j₀).symm)
              hφ_pos⟩
      rw [← Finset.sum_mul, hφ_sum z, one_mul] at hgt; linarith
    obtain ⟨j₁, hj₁_pos, hzVj₁⟩ := hex_pos; obtain ⟨k₁, hk₁_neg, hzVk₁⟩ := hex_neg
    refine mem_iUnion.mpr ⟨eqv ⟨j₁, hj₁_pos⟩, ?_⟩
    simp only [U, Equiv.symm_apply_apply]; exact ⟨hzVj₁, mem_biUnion hk₁_neg hzVk₁⟩
  · rcases {i : Fin J_pos.card | z ∈ U i}.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
    · rw [hemp, Set.ncard_empty]; omega
    · obtain ⟨k₀, hk₀_neg, hzVk₀⟩ := mem_iUnion₂.mp hi₀.2
      have hk₀_not_pos : k₀ ∉ J_pos := fun hk₀_pos ↦ by
        linarith [(Finset.mem_filter.mp hk₀_pos).2, (Finset.mem_filter.mp hk₀_neg).2]
      let ι (i : Fin J_pos.card) : Fin N := (eqv.symm i).val
      have hι_inj : Injective ι := Subtype.val_injective.comp eqv.symm.injective
      have hk₀_not_img : k₀ ∉ ι '' {i : Fin J_pos.card | z ∈ U i} := by
        rintro ⟨i, -, rfl⟩; exact hk₀_not_pos (eqv.symm i).property
      have hins_sub : insert k₀ (ι '' {i : Fin J_pos.card | z ∈ U i}) ⊆
          {j : Fin N | z ∈ V j} := fun j hj ↦ by
        rcases mem_insert_iff.mp hj with rfl | ⟨i, hi, rfl⟩ <;> [exact hzVk₀; exact hi.1]
      have hle := (Set.ncard_le_ncard hins_sub).trans (hVcard z)
      rw [Set.ncard_insert_of_notMem hk₀_not_img, Set.ncard_image_of_injective _ hι_inj] at hle
      omega

private lemma exists_isOpen_hasCoveringDimLT_frontier_of_compactMetric {M : Type}
    [MetricSpace M] [CompactSpace M] {d : ℕ} (hM_dim : HasCoveringDimLT M (d + 2))
    {x₀ : M} {O : Set M} (hO : IsOpen O) (hx₀O : x₀ ∈ O) :
    ∃ G : Set M, IsOpen G ∧ x₀ ∈ G ∧ G ⊆ O ∧ HasCoveringDimLT (frontier G) (d + 1) := by
  by_cases hO_univ : O = univ
  · exact ⟨univ, isOpen_univ, mem_univ x₀, hO_univ ▸ Subset.rfl,
      by rw [frontier_univ]; exact hasCoveringDimLT_of_isEmpty _ _⟩
  let ℱ : Set (M →ᵇ ℝ) := {f : M →ᵇ ℝ | f x₀ = 0 ∧ ∀ y ∈ Oᶜ, f y = 1}
  have hℱ_eq : ℱ = {f : M →ᵇ ℝ | f x₀ = 0} ∩ ⋂ y ∈ Oᶜ, {f : M →ᵇ ℝ | f y = 1} := by ext f; simp [ℱ]
  have hℱ_closed : IsClosed ℱ := hℱ_eq ▸
    (isClosed_eq (continuous_eval_const x₀) continuous_const).inter
      (isClosed_biInter fun y _ ↦ isClosed_eq (continuous_eval_const y) continuous_const)
  let _ : CompleteSpace ℱ := hℱ_closed.completeSpace_coe
  have : BaireSpace ℱ :=
    have := PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace (X := ℱ)
    BaireSpace.of_completelyPseudoMetrizable
  obtain ⟨u₀, hu₀_0, hu₀_1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x₀)) hO.isClosed_compl
    (disjoint_singleton_left.mpr (notMem_compl_iff.mpr hx₀O))
  have : Nonempty ℱ := ⟨⟨BoundedContinuousFunction.mkOfCompact u₀, hu₀_0 rfl, fun y hy ↦ hu₀_1 hy⟩⟩
  obtain ⟨f, hf_mem⟩ := (dense_iInter_of_isOpen (fun r : ℕ ↦ isOpen_baireCutSet d r)
    (fun r : ℕ ↦ dense_baireCutSet hO hx₀O hO_univ hM_dim r)).nonempty
  let L : Set M := f.val ⁻¹' {1 / 2}
  have : CompactSpace L :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage f.val.continuous).isCompact
  have hL_dim : HasCoveringDimLT L (d + 1) :=
    Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mpr fun δ hδ ↦ by
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
      obtain ⟨s, U, hUo, hUdist, hUcov, hUcard⟩ := mem_iInter.mp hf_mem r
      exact ⟨s, fun i ↦ (Subtype.val : L → M) ⁻¹' U i,
        fun i ↦ (hUo i).preimage continuous_subtypeVal, eq_univ_of_forall fun z ↦
          let ⟨i, hzi⟩ := mem_iUnion.mp (hUcov z.property); mem_iUnion.mpr ⟨i, hzi⟩,
        fun z ↦ hUcard z.val, fun i z₁ hz₁ z₂ hz₂ ↦ (hUdist i z₁.val hz₁ z₂.val hz₂).trans hr⟩
  let G : Set M := {z : M | f.val z < 1 / 2}
  have hGo : IsOpen G := isOpen_lt f.val.continuous continuous_const
  have hx₀G : x₀ ∈ G := by change f.val x₀ < 1 / 2; rw [f.property.1]; norm_num
  have hGO : G ⊆ O := fun z hz ↦ by
    by_contra hzO; change f.val z < 1 / 2 at hz; linarith [f.property.2 z hzO]
  have hfrG_L : frontier G ⊆ L := fun z hz ↦ by
    rw [hGo.frontier_eq] at hz
    exact le_antisymm
      (closure_minimal (fun _ hw ↦ le_of_lt hw)
        (isClosed_le f.val.continuous continuous_const) hz.1)
      (not_lt.mp hz.2)
  exact ⟨G, hGo, hx₀G, hGO, isClosed_frontier.hasCoveringDimLT_of_subset hfrG_L hL_dim⟩

private lemma coincidence_type_zero : ∀ (m : ℕ) (X : Type) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X],
    (HasCoveringDimLT X m ↔ HasSmallInductiveDimensionLT X m) ∧
      (HasSmallInductiveDimensionLT X m ↔ HasLargeInductiveDimensionLT X m)
  | 0, X, _, _, _ =>
    ⟨hasCoveringDimLT_zero_iff.trans hasSmallInductiveDimensionLT_zero_iff.symm,
      hasSmallInductiveDimensionLT_zero_iff.trans hasLargeInductiveDimensionLT_zero_iff.symm⟩
  | 1, X, _, _, _ => by
    have : SecondCountableTopology X := secondCountableTopology_of_metrizable_separable X
    have h1 : HasCoveringDimLT X 1 ↔ HasSmallInductiveDimensionLT X 1 := by
      rw [show HasCoveringDimLT X 1 ↔ coveringDim X ≤ (0 : ℕ) from coveringDim_le_iff.symm,
        show HasSmallInductiveDimensionLT X 1 ↔ smallInductiveDimension X ≤ (0 : ℕ) from
          smallInductiveDimension_le_iff.symm]
      simpa using smallInductiveDimension_le_zero_iff_coveringDim_le_zero (X := X) |>.symm
    have h2 : HasSmallInductiveDimensionLT X 1 ↔ HasLargeInductiveDimensionLT X 1 := by
      rw [show HasSmallInductiveDimensionLT X 1 ↔ smallInductiveDimension X ≤ (0 : ℕ) from
          smallInductiveDimension_le_iff.symm,
        show HasLargeInductiveDimensionLT X 1 ↔ largeInductiveDimension X ≤ (0 : ℕ) from
          largeInductiveDimension_le_iff.symm]
      simpa using smallInductiveDimension_le_zero_iff_largeInductiveDimension_le_zero (X := X)
    exact ⟨h1, h2⟩
  | d + 2, X, _, _, _ => by
    have ih := coincidence_type_zero (d + 1)
    have : SecondCountableTopology X := secondCountableTopology_of_metrizable_separable X
    have hind_Ind : HasSmallInductiveDimensionLT X (d + 2) ↔
        HasLargeInductiveDimensionLT X (d + 2) :=
      ⟨smirnov_hasLargeInductiveDimensionLT_succ (fun S _ ↦ ih S) ,
        HasLargeInductiveDimensionLT.hasSmallInductiveDimensionLT⟩
    refine ⟨⟨fun hdim ↦ ?_, fun h ↦ (hind_Ind.mp h).hasCoveringDimLT⟩, hind_Ind⟩
    obtain ⟨M, _, _, j, hj_emb, -, hM_dim⟩ :=
      exists_compactMetric_denseEmbedding_hasCoveringDimLE (X := X) (k := d + 1) hdim
    have : SecondCountableTopology M := UniformSpace.secondCountable_of_separable M
    refine hj_emb.isInducing.hasSmallInductiveDimensionLT (hasSmallInductiveDimensionLT_succ_iff.mpr
      fun x₀ O hO hx₀O ↦ ?_)
    obtain ⟨G, hGo, hx₀G, hGO, hGdim⟩ :=
      exists_isOpen_hasCoveringDimLT_frontier_of_compactMetric hM_dim hO hx₀O
    exact ⟨G, hGo, hx₀G, hGO, (ih (frontier G)).1.mp hGdim⟩

section PredicateCoincidence
variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]

variable (X) in
/-- **Urysohn–Tumarkin–Hurewicz dimension coincidence** (`List.TFAE` form): on every separable
metrizable space $X$, `HasCoveringDimLT X m`, `HasSmallInductiveDimensionLT X m`, and
`HasLargeInductiveDimensionLT X m` are mutually equivalent for all $m \in \mathbb{N}$. -/
theorem hasCoveringDimLT_separable_metrizable_tfae (m : ℕ) :
    List.TFAE [HasCoveringDimLT X m, HasSmallInductiveDimensionLT X m,
      HasLargeInductiveDimensionLT X m] := by
  obtain ⟨Y, tY, mY, sY, ⟨e⟩⟩ := exists_homeomorph_type_zero X
  let _ := tY
  obtain ⟨h12, h23⟩ := @coincidence_type_zero m Y tY mY sY
  tfae_have 1 ↔ 2 :=
    (e.hasCoveringDimLT m).trans (h12.trans (e.hasSmallInductiveDimensionLT m).symm)
  tfae_have 2 ↔ 3 :=
    (e.hasSmallInductiveDimensionLT m).trans (h23.trans (e.hasLargeInductiveDimensionLT m).symm)
  tfae_finish

/-- On separable metrizable $X$, `HasCoveringDimLT X m ↔ HasSmallInductiveDimensionLT X m`. -/
theorem hasCoveringDimLT_iff_hasSmallInductiveDimensionLT {m : ℕ} :
    HasCoveringDimLT X m ↔ HasSmallInductiveDimensionLT X m :=
  (hasCoveringDimLT_separable_metrizable_tfae X m).out 1 2

/-- On separable metrizable $X$, `HasCoveringDimLT X m ↔ HasLargeInductiveDimensionLT X m`. -/
theorem hasCoveringDimLT_iff_hasLargeInductiveDimensionLT {m : ℕ} :
    HasCoveringDimLT X m ↔ HasLargeInductiveDimensionLT X m :=
  (hasCoveringDimLT_separable_metrizable_tfae X m).out 1 3

/-- On separable metrizable $X$, `HasSmallInductiveDimensionLT X m` iff
`HasLargeInductiveDimensionLT X m`. -/
theorem hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT {m : ℕ} :
    HasSmallInductiveDimensionLT X m ↔ HasLargeInductiveDimensionLT X m :=
  (hasCoveringDimLT_separable_metrizable_tfae X m).out 2 3

/-- On separable metrizable $X$, `HasCoveringDimLE X n ↔ HasSmallInductiveDimensionLE X n`. -/
theorem hasCoveringDimLE_iff_hasSmallInductiveDimensionLE {n : ℕ} :
    HasCoveringDimLE X n ↔ HasSmallInductiveDimensionLE X n :=
  hasCoveringDimLT_iff_hasSmallInductiveDimensionLT

/-- On separable metrizable $X$, `HasCoveringDimLE X n ↔ HasLargeInductiveDimensionLE X n`. -/
theorem hasCoveringDimLE_iff_hasLargeInductiveDimensionLE {n : ℕ} :
    HasCoveringDimLE X n ↔ HasLargeInductiveDimensionLE X n :=
  hasCoveringDimLT_iff_hasLargeInductiveDimensionLT

/-- On separable metrizable $X$, `HasSmallInductiveDimensionLE X n` iff
`HasLargeInductiveDimensionLE X n`. -/
theorem hasSmallInductiveDimensionLE_iff_hasLargeInductiveDimensionLE {n : ℕ} :
    HasSmallInductiveDimensionLE X n ↔ HasLargeInductiveDimensionLE X n :=
  hasSmallInductiveDimensionLT_iff_hasLargeInductiveDimensionLT
end PredicateCoincidence

/-- **Urysohn–Tumarkin–Hurewicz dimension coincidence** ($\mathrm{Ind}(X) = \dim X$): on every
separable metrizable space $X$, the large inductive dimension equals the Lebesgue covering
dimension. -/
theorem largeInductiveDimension_eq_coveringDim (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] :
    largeInductiveDimension X = coveringDim X := by
  have : SecondCountableTopology X := secondCountableTopology_of_metrizable_separable X
  refine le_antisymm ?_ (coveringDim_le_largeInductiveDimension X)
  rcases hd : coveringDim X with _ | _ | n
  · have := coveringDim_eq_bot_iff.mp hd; exact (largeInductiveDimension_of_isEmpty X).le
  · exact le_top
  · exact largeInductiveDimension_le_iff.mpr
      (hasCoveringDimLE_iff_hasLargeInductiveDimensionLE.mp (coveringDim_le_iff.mp hd.le))

/-- **Urysohn–Tumarkin–Hurewicz dimension coincidence** ($\mathrm{ind}(X) = \mathrm{Ind}(X)$): on
every separable metrizable space $X$, the small and large inductive dimensions coincide. -/
theorem smallInductiveDimension_eq_largeInductiveDimension (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] :
    smallInductiveDimension X = largeInductiveDimension X := by
  refine le_antisymm smallInductiveDimension_le_largeInductiveDimension ?_
  rcases hd : smallInductiveDimension X with _ | _ | n
  · have := smallInductiveDimension_eq_bot.mp hd; exact (largeInductiveDimension_of_isEmpty X).le
  · exact le_top
  · exact largeInductiveDimension_le_iff.mpr
      (hasSmallInductiveDimensionLE_iff_hasLargeInductiveDimensionLE.mp
        (smallInductiveDimension_le_iff.mp hd.le))

/-- **Urysohn–Tumarkin–Hurewicz dimension coincidence** ($\mathrm{ind}(X) = \dim X$): on every
separable metrizable space $X$, the small inductive dimension equals the Lebesgue covering
dimension. -/
theorem smallInductiveDimension_eq_coveringDim (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] :
    smallInductiveDimension X = coveringDim X :=
  (smallInductiveDimension_eq_largeInductiveDimension X).trans
    (largeInductiveDimension_eq_coveringDim X)

end SeparableMetrizableCoincidence

section EuclideanAndUnitCubeDimensions
/-- Euclidean $n$-space satisfies `HasSmallInductiveDimensionLE (EuclideanSpace ℝ (Fin n)) n`. -/
theorem hasSmallInductiveDimensionLE_euclideanSpace (n : ℕ) :
    HasSmallInductiveDimensionLE (EuclideanSpace ℝ (Fin n)) n :=
  hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mp (hasCoveringDimLE_euclideanSpace n)

/-- Euclidean $n$-space satisfies `HasLargeInductiveDimensionLE (EuclideanSpace ℝ (Fin n)) n`. -/
theorem hasLargeInductiveDimensionLE_euclideanSpace (n : ℕ) :
    HasLargeInductiveDimensionLE (EuclideanSpace ℝ (Fin n)) n :=
  hasCoveringDimLE_iff_hasLargeInductiveDimensionLE.mp (hasCoveringDimLE_euclideanSpace n)

/-- Euclidean $n$-space does not have small inductive dimension strictly less than $n$. -/
theorem not_hasSmallInductiveDimensionLT_euclideanSpace (n : ℕ) :
    ¬ HasSmallInductiveDimensionLT (EuclideanSpace ℝ (Fin n)) n :=
  hasCoveringDimLT_iff_hasSmallInductiveDimensionLT.not.mp (not_hasCoveringDimLT_euclideanSpace n)

/-- Euclidean $n$-space does not have large inductive dimension strictly less than $n$. -/
theorem not_hasLargeInductiveDimensionLT_euclideanSpace (n : ℕ) :
    ¬ HasLargeInductiveDimensionLT (EuclideanSpace ℝ (Fin n)) n :=
  hasCoveringDimLT_iff_hasLargeInductiveDimensionLT.not.mp (not_hasCoveringDimLT_euclideanSpace n)

/-- Exact small inductive dimension of Euclidean $n$-space: $\mathrm{ind}(\mathbb{R}^n) = n$. -/
@[simp, grind =_] theorem smallInductiveDimension_euclideanSpace (n : ℕ) :
    smallInductiveDimension (EuclideanSpace ℝ (Fin n)) = n :=
  (smallInductiveDimension_eq_coveringDim (EuclideanSpace ℝ (Fin n))).trans
    (coveringDim_euclideanSpace n)

/-- Exact large inductive dimension of Euclidean $n$-space: $\mathrm{Ind}(\mathbb{R}^n) = n$. -/
@[simp, grind =_] theorem largeInductiveDimension_euclideanSpace (n : ℕ) :
    largeInductiveDimension (EuclideanSpace ℝ (Fin n)) = n :=
  (largeInductiveDimension_eq_coveringDim (EuclideanSpace ℝ (Fin n))).trans
    (coveringDim_euclideanSpace n)

/-- Exact small inductive dimension of `Fin n → ℝ`: $\mathrm{ind}(\mathbb{R}^n) = n$. -/
@[simp, grind =_] theorem smallInductiveDimension_pi_real (n : ℕ) :
    smallInductiveDimension (Fin n → ℝ) = n :=
  (smallInductiveDimension_eq_coveringDim (Fin n → ℝ)).trans (coveringDim_pi_real n)

/-- Exact large inductive dimension of `Fin n → ℝ`: $\mathrm{Ind}(\mathbb{R}^n) = n$. -/
@[simp, grind =_] theorem largeInductiveDimension_pi_real (n : ℕ) :
    largeInductiveDimension (Fin n → ℝ) = n :=
  (largeInductiveDimension_eq_coveringDim (Fin n → ℝ)).trans (coveringDim_pi_real n)

/-- The Euclidean unit cube $[0, 1]^n$ satisfies `HasSmallInductiveDimensionLE` at $n$. -/
theorem hasSmallInductiveDimensionLE_unitCube (n : ℕ) :
    HasSmallInductiveDimensionLE {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} n :=
  hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mp (hasCoveringDimLE_unitCube n)

/-- The Euclidean unit cube $[0, 1]^n$ satisfies `HasLargeInductiveDimensionLE` at $n$. -/
theorem hasLargeInductiveDimensionLE_unitCube (n : ℕ) :
    HasLargeInductiveDimensionLE {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} n :=
  hasCoveringDimLE_iff_hasLargeInductiveDimensionLE.mp (hasCoveringDimLE_unitCube n)

/-- The Euclidean unit cube $[0, 1]^n$ does not satisfy `HasSmallInductiveDimensionLT` at $n$. -/
theorem not_hasSmallInductiveDimensionLT_unitCube (n : ℕ) :
    ¬ HasSmallInductiveDimensionLT
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} n :=
  hasCoveringDimLT_iff_hasSmallInductiveDimensionLT.not.mp (not_hasCoveringDimLT_unitCube n)

/-- The Euclidean unit cube $[0, 1]^n$ does not satisfy `HasLargeInductiveDimensionLT` at $n$. -/
theorem not_hasLargeInductiveDimensionLT_unitCube (n : ℕ) :
    ¬ HasLargeInductiveDimensionLT
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} n :=
  hasCoveringDimLT_iff_hasLargeInductiveDimensionLT.not.mp (not_hasCoveringDimLT_unitCube n)

/-- Exact small inductive dimension of the Euclidean unit cube: $\mathrm{ind}([0, 1]^n) = n$. -/
theorem smallInductiveDimension_unitCube (n : ℕ) :
    smallInductiveDimension {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = n :=
  (smallInductiveDimension_eq_coveringDim
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}).trans (coveringDim_unitCube n)

/-- Exact large inductive dimension of the Euclidean unit cube: $\mathrm{Ind}([0, 1]^n) = n$. -/
theorem largeInductiveDimension_unitCube (n : ℕ) :
    largeInductiveDimension {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = n :=
  (largeInductiveDimension_eq_coveringDim
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}).trans (coveringDim_unitCube n)

/-- Exact small inductive dimension of `Icc (0 : Fin n → ℝ) 1`: $\mathrm{ind}([0, 1]^n) = n$. -/
@[simp, grind =_] theorem smallInductiveDimension_unitCube_pi (n : ℕ) :
    smallInductiveDimension (Set.Icc (0 : Fin n → ℝ) 1) = n :=
  (smallInductiveDimension_eq_coveringDim (Set.Icc (0 : Fin n → ℝ) 1)).trans
    (coveringDim_unitCube_pi n)

/-- Exact large inductive dimension of `Icc (0 : Fin n → ℝ) 1`: $\mathrm{Ind}([0, 1]^n) = n$. -/
@[simp, grind =_] theorem largeInductiveDimension_unitCube_pi (n : ℕ) :
    largeInductiveDimension (Set.Icc (0 : Fin n → ℝ) 1) = n :=
  (largeInductiveDimension_eq_coveringDim (Set.Icc (0 : Fin n → ℝ) 1)).trans
    (coveringDim_unitCube_pi n)
end EuclideanAndUnitCubeDimensions

section IsolatedComplementPermanence

/-- **Isolated-complement permanence for large inductive dimension**: if $Y$ is completely normal
and $A \subseteq Y$ is a closed subset whose complement $Y \setminus A$ is discrete in the subspace
topology, then `HasLargeInductiveDimensionLE A n` implies `HasLargeInductiveDimensionLE Y n`. -/
theorem hasLargeInductiveDimensionLE_of_isClosed_isDiscrete_compl {Y : Type*}
    [TopologicalSpace Y] [CompletelyNormalSpace Y] {A : Set Y} (hA : IsClosed A)
    (hdisc : IsDiscrete Aᶜ) {n : ℕ} (hdim : HasLargeInductiveDimensionLE A n) :
    HasLargeInductiveDimensionLE Y n := by
  refine hasLargeInductiveDimensionLT_succ_iff.mpr fun E F hE hF hEF ↦ ?_
  let ι : A → Y := Subtype.val
  obtain ⟨WA, hWAo, hEWA, hWAclF, hfWA⟩ := hasLargeInductiveDimensionLT_succ_iff.mp hdim
    (hE.preimage continuous_subtypeVal) (hF.preimage continuous_subtypeVal) (hEF.preimage ι)
  obtain ⟨UW, hUWo, hUW_pre⟩ := isOpen_induced_iff.mp hWAo
  let W : Set Y := ι '' WA
  let C : Set Y := ι '' closure WA
  let D : Set Y := ι '' (closure WA)ᶜ
  have hCc : IsClosed C := hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  have hclW_C : closure W ⊆ C := closure_minimal (image_mono subset_closure) hCc
  have hW_UW : W ⊆ UW := by rintro _ ⟨a, ha, rfl⟩; rwa [← hUW_pre] at ha
  have hD_A : D ⊆ A := by rintro _ ⟨a, -, rfl⟩; exact a.property
  have hD_UWc : D ⊆ UWᶜ := by
    rintro _ ⟨a, ha_not, rfl⟩ haUW; exact ha_not (subset_closure (hUW_pre ▸ haUW))
  have hclD_sub : closure D ⊆ A ∩ UWᶜ :=
    subset_inter (closure_minimal hD_A hA) (closure_minimal hD_UWc hUWo.isClosed_compl)
  have hd₁ : Disjoint (closure (E ∪ W)) (F ∪ D) := by
    rw [closure_union, hE.closure_eq]
    refine Disjoint.mono_left (union_subset_union_right E hclW_C)
      (Disjoint.union_left (Disjoint.union_right hEF ?_) (Disjoint.union_right ?_ ?_))
    · refine Set.disjoint_left.mpr ?_; rintro _ hyE ⟨a, ha_not, rfl⟩
      exact ha_not (subset_closure (hEWA hyE))
    · refine Set.disjoint_left.mpr ?_; rintro _ ⟨a, ha_cl, rfl⟩ hyF
      exact Set.disjoint_left.mp hWAclF ha_cl hyF
    · refine Set.disjoint_left.mpr ?_; rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, heq⟩
      exact ha₂ (Subtype.ext heq ▸ ha₁)
  have hd₂ : Disjoint (E ∪ W) (closure (F ∪ D)) := by
    rw [closure_union, hF.closure_eq]
    refine Disjoint.mono_right (union_subset_union_right F hclD_sub)
      (Disjoint.union_left (Disjoint.union_right hEF ?_) (Disjoint.union_right ?_ ?_))
    · refine Set.disjoint_left.mpr fun y hyE ⟨hyA, hyUWc⟩ ↦ hyUWc ?_
      have hmem : (⟨y, hyA⟩ : A) ∈ WA := hEWA hyE; rwa [← hUW_pre] at hmem
    · refine Set.disjoint_left.mpr ?_; rintro _ ⟨a, haW, rfl⟩ hyF
      exact Set.disjoint_left.mp hWAclF (subset_closure haW) hyF
    · exact Disjoint.mono hW_UW inter_subset_right disjoint_compl_right
  obtain ⟨G, H, hGo, hHo, hMG, hNH, hGH⟩ :=
    separatedNhds_iff_disjoint.mpr (completely_normal hd₁ hd₂)
  have hclG_Hc : closure G ⊆ Hᶜ := closure_minimal hGH.subset_compl_right hHo.isClosed_compl
  have hfrG_sub : frontier G ⊆ ι '' frontier WA := fun y hyfr ↦ by
    rw [hGo.frontier_eq] at hyfr
    have hyA : y ∈ A := by
      by_contra hynotA
      obtain ⟨U₀, hU₀o, hU₀_eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc y hynotA
      have hy_open : IsOpen ({y} : Set Y) := hU₀_eq ▸ hU₀o.inter hA.isOpen_compl
      obtain ⟨z, hzy, hzG⟩ := _root_.mem_closure_iff.mp hyfr.1 {y} hy_open (mem_singleton y)
      exact hyfr.2 (mem_singleton_iff.mp hzy ▸ hzG)
    let a : A := ⟨y, hyA⟩
    have ha_not_W : a ∉ WA := fun haW ↦ hyfr.2 (hMG (Or.inr ⟨a, haW, rfl⟩))
    have ha_cl_W : a ∈ closure WA :=
      by_contradiction fun ha_not_cl ↦ hclG_Hc hyfr.1 (hNH (Or.inr ⟨a, ha_not_cl, rfl⟩))
    exact ⟨a, hWAo.frontier_eq.symm ▸ ⟨ha_cl_W, ha_not_W⟩, rfl⟩
  refine ⟨G, hGo, subset_union_left.trans hMG,
    Set.disjoint_left.mpr fun y hycl hyF ↦ hclG_Hc hycl (hNH (Or.inl hyF)), ?_⟩
  exact isClosed_frontier.hasLargeInductiveDimensionLT_of_subset hfrG_sub
    (((Set.subtypeImageHomeomorph (frontier WA)).hasLargeInductiveDimensionLT n).mp hfWA)

/-- On a completely normal space $Y$, if $A \subseteq Y$ is closed and $Y \setminus A$ is discrete,
then $\mathrm{Ind}(Y) \le \max(0, \mathrm{Ind}(A))$. -/
theorem largeInductiveDimension_le_max_zero_of_isClosed_isDiscrete_compl {Y : Type*}
    [TopologicalSpace Y] [CompletelyNormalSpace Y] {A : Set Y} (hA : IsClosed A)
    (hdisc : IsDiscrete Aᶜ) :
    largeInductiveDimension Y ≤ max 0 (largeInductiveDimension A) := by
  cases hd : largeInductiveDimension A using WithBot.recBotCoe with
  | bot =>
    have : IsEmpty A := largeInductiveDimension_eq_bot.mp hd
    exact (largeInductiveDimension_le_iff.mpr
      (hasLargeInductiveDimensionLE_of_isClosed_isDiscrete_compl hA hdisc
        (inferInstance : HasLargeInductiveDimensionLE A 0))).trans (le_max_left 0 _)
  | coe a =>
    cases a using WithTop.recTopCoe with
    | top => exact le_top
    | coe n =>
      exact (largeInductiveDimension_le_iff.mpr
        (hasLargeInductiveDimensionLE_of_isClosed_isDiscrete_compl hA hdisc
          (largeInductiveDimension_le_iff.mp hd.le))).trans (le_max_right 0 _)

private lemma smallInductiveDimension_nonneg_of_nonempty (X : Type*) [TopologicalSpace X]
    [Nonempty X] : 0 ≤ smallInductiveDimension X :=
  not_lt.mp <| smallInductiveDimension_lt_iff.not.mpr <|
    hasSmallInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X)

private lemma largeInductiveDimension_nonneg_of_nonempty (X : Type*) [TopologicalSpace X]
    [Nonempty X] : 0 ≤ largeInductiveDimension X :=
  not_lt.mp <| largeInductiveDimension_lt_iff.not.mpr <|
    hasLargeInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X)

/-- Every totally normal space $Y$ admitting a closed $T_1$ subset $A$ with discrete complement
$Y \setminus A$ is a $T_1$ space. -/
theorem t1Space_of_totallyNormalSpace_isClosed_isDiscrete_compl {Y : Type*} [TopologicalSpace Y]
    [TotallyNormalSpace Y] {A : Set Y} (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ) [T1Space A] :
    T1Space Y := by
  refine ⟨fun y ↦ ?_⟩
  by_cases hy : y ∈ A
  · simpa using hA.isClosedEmbedding_subtypeVal.isClosedMap {(⟨y, hy⟩ : A)} isClosed_singleton
  · obtain ⟨U, hUo, hU_eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc y hy
    obtain ⟨ι, H, -, hHF, hHy, -⟩ := TotallyNormalSpace.exists_isOpen_fsigma_locallyFinite {y}
      (hU_eq ▸ hUo.inter hA.isOpen_compl)
    obtain ⟨a, hya⟩ := mem_iUnion.mp (hHy.symm ▸ mem_singleton y)
    obtain ⟨F, hFc, hFH⟩ := hHF a
    obtain ⟨n, hyn⟩ := mem_iUnion.mp (hFH.symm ▸ hya)
    exact Subset.antisymm
      ((subset_iUnion F n).trans ((hFH.le.trans (subset_iUnion H a)).trans hHy.le))
      (singleton_subset_iff.mpr hyn) ▸ hFc n

/-- On a nonempty normal space $Y$, if $A \subseteq Y$ is closed and $Y \setminus A$ is discrete,
then $\dim Y = \max(0, \dim A)$. -/
theorem coveringDim_eq_max_zero_of_isClosed_isDiscrete_compl {Y : Type*} [TopologicalSpace Y]
    [NormalSpace Y] [Nonempty Y] {A : Set Y} (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ) :
    coveringDim Y = max 0 (coveringDim A) := by
  refine le_antisymm ?_ (max_le (coveringDim_nonneg_of_nonempty Y) hA.coveringDim_le)
  have : DiscreteTopology (Aᶜ : Set Y) := isDiscrete_iff_discreteTopology.mp hdisc
  exact (coveringDim_le_max_of_isClosed hA).trans ((max_le_max_left (coveringDim A)
    (coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_discreteTopology _))).trans_eq (max_comm _ _))

/-- On a normal space $Y$, if $A \subseteq Y$ is nonempty closed and $Y \setminus A$ is discrete,
then $\dim Y = \dim A$. -/
theorem coveringDim_eq_of_isClosed_isDiscrete_compl {Y : Type*} [TopologicalSpace Y]
    [NormalSpace Y] {A : Set Y} (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ) (hAne : A.Nonempty) :
    coveringDim Y = coveringDim A := by
  have : Nonempty A := hAne.to_subtype; have : Nonempty Y := ⟨hAne.some⟩
  rw [coveringDim_eq_max_zero_of_isClosed_isDiscrete_compl hA hdisc,
    max_eq_right (coveringDim_nonneg_of_nonempty A)]

/-- On a nonempty completely normal space $Y$, if $A \subseteq Y$ is closed and separable
metrizable with $Y \setminus A$ discrete, then $\mathrm{Ind}(Y) = \max(0, \dim A)$. -/
theorem largeInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl {Y : Type*}
    [TopologicalSpace Y] [CompletelyNormalSpace Y] [Nonempty Y] {A : Set Y} (hA : IsClosed A)
    (hdisc : IsDiscrete Aᶜ) [MetrizableSpace A] [SeparableSpace A] :
    largeInductiveDimension Y = max 0 (coveringDim A) := by
  rw [← largeInductiveDimension_eq_coveringDim A]
  exact le_antisymm (largeInductiveDimension_le_max_zero_of_isClosed_isDiscrete_compl hA hdisc)
    (max_le (largeInductiveDimension_nonneg_of_nonempty Y) hA.largeInductiveDimension_le)

/-- On a completely normal space $Y$, if $A \subseteq Y$ is nonempty, closed, and separable
metrizable with $Y \setminus A$ discrete, then $\mathrm{Ind}(Y) = \dim A$. -/
theorem largeInductiveDimension_eq_of_isClosed_isDiscrete_compl {Y : Type*} [TopologicalSpace Y]
    [CompletelyNormalSpace Y] {A : Set Y} (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ)
    (hAne : A.Nonempty) [MetrizableSpace A] [SeparableSpace A] :
    largeInductiveDimension Y = coveringDim A := by
  have : Nonempty A := hAne.to_subtype; have : Nonempty Y := ⟨hAne.some⟩
  rw [largeInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl hA hdisc,
    max_eq_right (coveringDim_nonneg_of_nonempty A)]

/-- On a nonempty completely normal $T_1$ space $Y$, if $A \subseteq Y$ is closed and separable
metrizable with $Y \setminus A$ discrete, then $\mathrm{ind}(Y) = \max(0, \dim A)$. -/
theorem smallInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl {Y : Type*}
    [TopologicalSpace Y] [CompletelyNormalSpace Y] [T1Space Y] [Nonempty Y] {A : Set Y}
    (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ) [MetrizableSpace A] [SeparableSpace A] :
    smallInductiveDimension Y = max 0 (coveringDim A) := by
  refine le_antisymm (smallInductiveDimension_le_largeInductiveDimension.trans_eq
    (largeInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl hA hdisc)) ?_
  rw [← smallInductiveDimension_eq_coveringDim A]
  exact max_le (smallInductiveDimension_nonneg_of_nonempty Y) smallInductiveDimension_subtype_le

/-- On a completely normal $T_1$ space $Y$, if $A \subseteq Y$ is nonempty, closed, and separable
metrizable with $Y \setminus A$ discrete, then $\mathrm{ind}(Y) = \dim A$. -/
theorem smallInductiveDimension_eq_of_isClosed_isDiscrete_compl {Y : Type*} [TopologicalSpace Y]
    [CompletelyNormalSpace Y] [T1Space Y] {A : Set Y} (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ)
    (hAne : A.Nonempty) [MetrizableSpace A] [SeparableSpace A] :
    smallInductiveDimension Y = coveringDim A := by
  have : Nonempty A := hAne.to_subtype; have : Nonempty Y := ⟨hAne.some⟩
  rw [smallInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl hA hdisc,
    max_eq_right (coveringDim_nonneg_of_nonempty A)]
namespace TotallyNormalSpace

/-- On a nonempty totally normal space $Y$, if $A \subseteq Y$ is closed and separable metrizable
with $Y \setminus A$ discrete, then $\mathrm{ind}(Y) = \max(0, \dim A)$ (with $T_1$ separation on
$Y$ deduced automatically). -/
theorem smallInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl {Y : Type*}
    [TopologicalSpace Y] [TotallyNormalSpace Y] [Nonempty Y] {A : Set Y} (hA : IsClosed A)
    (hdisc : IsDiscrete Aᶜ) [MetrizableSpace A] [SeparableSpace A] :
    smallInductiveDimension Y = max 0 (coveringDim A) := by
  have : T1Space Y := t1Space_of_totallyNormalSpace_isClosed_isDiscrete_compl hA hdisc
  exact _root_.smallInductiveDimension_eq_max_zero_of_isClosed_isDiscrete_compl hA hdisc

/-- On a totally normal space $Y$, if $A \subseteq Y$ is nonempty, closed, and separable metrizable
with $Y \setminus A$ discrete, then $\mathrm{ind}(Y) = \dim A$ (with $T_1$ separation on $Y$
deduced automatically). -/
theorem smallInductiveDimension_eq_of_isClosed_isDiscrete_compl {Y : Type*} [TopologicalSpace Y]
    [TotallyNormalSpace Y] {A : Set Y} (hA : IsClosed A) (hdisc : IsDiscrete Aᶜ)
    (hAne : A.Nonempty) [MetrizableSpace A] [SeparableSpace A] :
    smallInductiveDimension Y = coveringDim A := by
  have : T1Space Y := t1Space_of_totallyNormalSpace_isClosed_isDiscrete_compl hA hdisc
  exact _root_.smallInductiveDimension_eq_of_isClosed_isDiscrete_compl hA hdisc hAne

end TotallyNormalSpace

end IsolatedComplementPermanence
