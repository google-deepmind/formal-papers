module

public import PaperLib.Topology.CompactOpen.JacksonSubbasis
public import PaperLib.Topology.Homeomorph.Homogeneous
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.SetTheory.Descriptive.SuslinBaire
import PaperLib.Topology.Baire.Pettis
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Polish Homeomorphism Groups, Complete-Metric Open Maps, and the Effros Open Mapping Theorem

This module proves three foundational results linking Polish topology, compact-covering maps, and
transitive actions on Baire and compact homogeneous spaces:

1. **Polishness of homeomorphism spaces (`Homeomorph.instPolishSpace`,
   `Homeomorph.polishSpace_of_compact_t2_secondCountable`)**: when `X` and `Y` are compact Polish
   spaces (or compact Hausdorff second-countable spaces), `X ≃ₜ Y` equipped with the bilateral
   (equivalently forward) compact-open topology is Polish.
2. **Engelking's complete-metric compact-covering theorem
   (`IsOpenMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace`)**: every surjective continuous
   open map from a completely metrizable space `X` onto a Hausdorff space `Y` is compact-covering.
3. **Effros's open mapping theorem (`Homeomorph.isOpenMap_smul_of_polish_of_isPretransitive`,
   `Homeomorph.isCompactCoveringMap_smul_of_polish_of_isPretransitive`,
   `Homeomorph.isOpenMap_eval_of_isTopologicallyHomogeneous`,
   `Homeomorph.isCompactCoveringMap_eval_of_isTopologicallyHomogeneous`,
   `Homeomorph.exists_isCompact_image_eval_eq_of_isClosed`)**: if a Polish topological group `G`
   acts continuously and pretransitively on a Hausdorff Baire space `X`, then every orbit map
   `g ↦ g • x` is open (and compact-covering); in particular, for any compact Polish
   (equivalently, compact Hausdorff second-countable) topologically homogeneous space `X` and
   `x : X`, the evaluation map `h ↦ h x` on `X ≃ₜ X` is open and compact-covering, so every closed
   subset of `X` lifts to a compact subset of `X ≃ₜ X`.
4. **Positive and hypothesis-sharpness witnesses**: `Circle` illustrates the compact Polish
   homogeneous theorem; discrete `Multiplicative ℝ` on `ℝ` witnesses sharpness of second
   countability in Effros's theorem; discrete `Multiplicative ℚ` on `ℚ` witnesses sharpness of the
   Baire property in Effros's theorem; `Set.Icc (0 : ℝ) 1` witnesses sharpness of homogeneity; and
   the Arens-Fort space projection `Topology.arensFanMap : Topology.ArensFan → OnePoint ℕ`
   witnesses sharpness of complete metrizability in Engelking's compact-covering theorem.

## Main declarations

* `Homeomorph.instPolishSpace`
* `Homeomorph.polishSpace_of_compact_t2_secondCountable`
* `IsOpenMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace`
* `Homeomorph.isOpenMap_smul_of_polish_of_isPretransitive`
* `Homeomorph.isCompactCoveringMap_smul_of_polish_of_isPretransitive`
* `Homeomorph.isOpenMap_eval_of_isTopologicallyHomogeneous`
* `Homeomorph.isOpenMap_eval_of_compact_t2_secondCountable`
* `Homeomorph.isCompactCoveringMap_eval_of_isTopologicallyHomogeneous`
* `Homeomorph.isCompactCoveringMap_eval_of_compact_t2_secondCountable`
* `Homeomorph.exists_isCompact_image_eval_eq_of_isClosed`
* `Topology.ArensFan`
* `Topology.arensFanMap`
* `Topology.continuous_arensFanMap`
* `Topology.isOpenMap_arensFanMap`
* `Topology.surjective_arensFanMap`
* `Topology.not_isCompactCoveringMap_arensFanMap`
* `Topology.not_isCompletelyMetrizableSpace_ArensFan`
* `Homeomorph.isOpenMap_eval_circle`
* `Homeomorph.isCompactCoveringMap_eval_circle`
* `Homeomorph.not_isOpenMap_eval_Icc_zero_one`
* `Homeomorph.not_isOpenMap_smul_discrete_real`
* `Homeomorph.not_isOpenMap_smul_discrete_rat`
* `Homeomorph.not_isCompactCoveringMap_discreteToReal`

## References

* Paweł Krupski, *On the descriptive complexity of homogeneous continua*, arXiv:2103.01202
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology

/-! ### 1. Polishness of Homeomorphism Spaces Between Compact Polish Spaces -/

namespace Homeomorph

section PolishHomeomorph

/-- When `X` and `Y` are compact Polish spaces, `X ≃ₜ Y` (with the bilateral, equivalently forward,
compact-open topology) is a Polish space. -/
instance instPolishSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [PolishSpace X] [PolishSpace Y] :
    PolishSpace (X ≃ₜ Y) := by
  let : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  let : MetricSpace Y := TopologicalSpace.completelyMetrizableMetric Y
  have : CompleteSpace X := TopologicalSpace.complete_completelyMetrizableMetric X
  have : CompleteSpace Y := TopologicalSpace.complete_completelyMetrizableMetric Y
  have : PolishSpace C(X, Y) := inferInstance
  have : PolishSpace C(Y, X) := inferInstance
  exact isClosedEmbedding_bilateralEmbedding.polishSpace

/-- When `X` and `Y` are compact Hausdorff second-countable spaces, `X ≃ₜ Y` is a Polish space. -/
theorem polishSpace_of_compact_t2_secondCountable (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T2Space X] [SecondCountableTopology X]
    [T2Space Y] [SecondCountableTopology Y] : PolishSpace (X ≃ₜ Y) := by
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  have : PolishSpace Y := TopologicalSpace.polishSpace_of_compact_t2_secondCountable Y
  exact instPolishSpace

end PolishHomeomorph

end Homeomorph

/-! ### 2. Engelking's Complete-Metric Open Map Compact-Covering Theorem -/

section CompactCoveringCompleteMetric

private lemma refine_compact_cover {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {φ : X → Y} (hopen : IsOpenMap φ) {B : Set X} (hBo : IsOpen B) {rBound : ℝ} (hrB : 0 < rBound)
    {A : Set Y} (hAc : IsCompact A) (hAB : A ⊆ φ '' B) :
    ∃ F : Finset (X × ℝ × Set Y),
      (∀ p ∈ F, 0 < p.2.1 ∧ p.2.1 < rBound ∧ closedBall p.1 p.2.1 ⊆ B ∧
        IsClosed p.2.2 ∧ p.2.2 ⊆ A ∧ p.2.2 ⊆ φ '' ball p.1 p.2.1) ∧
      A ⊆ ⋃ p ∈ F, p.2.2 := by
  classical
  have hpt : ∀ y : A, ∃ (x : X) (ρ : ℝ) (U W : Set Y),
      0 < ρ ∧ ρ < rBound ∧ closedBall x ρ ⊆ B ∧ IsOpen U ∧ IsOpen W ∧
      A \ φ '' ball x ρ ⊆ U ∧ (y : Y) ∈ W ∧ Disjoint U W := by
    intro y
    obtain ⟨x, hxB, hfx⟩ := hAB y.property
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hBo x hxB
    let ρ : ℝ := min (ε / 2) (rBound / 2)
    have hρ0 : 0 < ρ := lt_min (half_pos hε) (half_pos hrB)
    have hρb : ρ < rBound := (min_le_right _ _).trans_lt (half_lt_self hrB)
    have hcball : closedBall x ρ ⊆ B := by
      intro z hz
      have hzx : dist z x ≤ ρ := mem_closedBall.mp hz
      have hzε : dist z x < ε := hzx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
      exact hball (mem_ball.mpr hzε)
    let V : Set Y := φ '' ball x ρ
    have hVo : IsOpen V := hopen _ isOpen_ball
    have hyV : (y : Y) ∈ V := ⟨x, mem_ball_self hρ0, hfx⟩
    obtain ⟨U, W, hUo, hWo, hAU, hyW, hdisj⟩ :=
      (hAc.diff hVo).separation_of_notMem (fun hyAV ↦ hyAV.2 hyV)
    exact ⟨x, ρ, U, W, hρ0, hρb, hcball, hUo, hWo, hAU, hyW, hdisj⟩
  choose x ρ U W hρ0 hρb hball hU hW hAU hyW hdisj using hpt
  obtain ⟨t, htcov⟩ :=
    hAc.elim_finite_subcover W hW (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩)
  refine ⟨t.image (fun y ↦ (x y, ρ y, A ∩ (U y)ᶜ)), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, _, rfl⟩
    refine ⟨hρ0 y, hρb y, hball y, hAc.isClosed.inter (hU y).isClosed_compl, inter_subset_left, ?_⟩
    intro z ⟨hzA, hzUc⟩
    by_contra hzV
    exact hzUc (hAU y ⟨hzA, hzV⟩)
  · intro z hzA
    obtain ⟨y, hy_t, hzW⟩ := mem_iUnion₂.mp (htcov hzA)
    refine mem_iUnion₂.mpr ⟨(x y, ρ y, A ∩ (U y)ᶜ), Finset.mem_image_of_mem _ hy_t, hzA, ?_⟩
    exact Set.disjoint_right.mp (hdisj y) hzW

/-- **Engelking's complete-metric compact-covering theorem**: every surjective continuous open map
from a completely metrizable space `X` onto a Hausdorff space `Y` is compact-covering. -/
theorem _root_.IsOpenMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsCompletelyMetrizableSpace X] [T2Space Y]
    {φ : X → Y} (hcont : Continuous φ) (hopen : IsOpenMap φ) (hsurj : Function.Surjective φ) :
    PaperLib.Topology.IsCompactCoveringMap φ := by
  classical
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨∅, isCompact_empty, image_empty φ⟩
  let : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  have : CompleteSpace X := TopologicalSpace.complete_completelyMetrizableMetric X
  let StageProp (n : ℕ) (F : Finset (X × ℝ × Set Y)) : Prop :=
    (∀ p ∈ F, 0 < p.2.1 ∧ p.2.1 < (1 / 2 : ℝ) ^ n ∧ IsClosed p.2.2 ∧
      p.2.2 ⊆ K ∧ p.2.2 ⊆ φ '' ball p.1 p.2.1) ∧ K ⊆ ⋃ p ∈ F, p.2.2
  have h0 : ∃ F : Finset (X × ℝ × Set Y), StageProp 0 F := by
    have hK_img : K ⊆ φ '' univ := by
      rw [image_univ, hsurj.range_eq]
      exact subset_univ K
    obtain ⟨F, hF, hcov⟩ := refine_compact_cover hopen isOpen_univ zero_lt_one hK hK_img
    exact ⟨F, ⟨fun p hp ↦
      let ⟨hr1, hr2, _, hcl, hsub, himg⟩ := hF p hp
      ⟨hr1, by simpa using hr2, hcl, hsub, himg⟩, hcov⟩⟩
  have hstep : ∀ (n : ℕ) (F : Finset (X × ℝ × Set Y)), StageProp n F →
      ∃ F' : Finset (X × ℝ × Set Y), StageProp (n + 1) F' ∧
        ∀ p ∈ F, ∀ y ∈ p.2.2, ∃ q ∈ F',
          y ∈ q.2.2 ∧ closedBall q.1 q.2.1 ⊆ closedBall p.1 p.2.1 := by
    intro n F ⟨hF, hFcov⟩
    have hchild : ∀ p : F, ∃ G : Finset (X × ℝ × Set Y),
        (∀ q ∈ G, 0 < q.2.1 ∧ q.2.1 < (1 / 2 : ℝ) ^ (n + 1) ∧
          closedBall q.1 q.2.1 ⊆ closedBall p.val.1 p.val.2.1 ∧
          IsClosed q.2.2 ∧ q.2.2 ⊆ K ∧ q.2.2 ⊆ φ '' ball q.1 q.2.1) ∧
        p.val.2.2 ⊆ ⋃ q ∈ G, q.2.2 := by
      rintro ⟨p, hpF⟩
      obtain ⟨_, _, hcl, hpK, hpφ⟩ := hF p hpF
      obtain ⟨G, hG, hGcov⟩ := refine_compact_cover hopen isOpen_ball
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)) (hK.of_isClosed_subset hcl hpK) hpφ
      refine ⟨G, fun q hq ↦ ?_, hGcov⟩
      obtain ⟨hq0, hqb, hqball, hqcl, hqA, hqφ⟩ := hG q hq
      exact ⟨hq0, hqb, hqball.trans ball_subset_closedBall, hqcl, hqA.trans hpK, hqφ⟩
    choose G hG hGcov using hchild
    let F' : Finset (X × ℝ × Set Y) := F.attach.biUnion G
    refine ⟨F', ⟨⟨fun q hq ↦ ?_, fun y hyK ↦ ?_⟩, fun p hpF y hyp ↦ ?_⟩⟩
    · rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqG⟩
      obtain ⟨hq0, hqb, _, hqcl, hqK, hqφ⟩ := hG p q hqG
      exact ⟨hq0, hqb, hqcl, hqK, hqφ⟩
    · obtain ⟨p, hpF, hyp⟩ := mem_iUnion₂.mp (hFcov hyK)
      obtain ⟨q, hqG, hyq⟩ := mem_iUnion₂.mp (hGcov ⟨p, hpF⟩ hyp)
      exact mem_iUnion₂.mpr ⟨q, Finset.mem_biUnion.mpr ⟨⟨p, hpF⟩, Finset.mem_attach _ _, hqG⟩, hyq⟩
    · obtain ⟨q, hqG, hyq⟩ := mem_iUnion₂.mp (hGcov ⟨p, hpF⟩ hyp)
      exact ⟨q, Finset.mem_biUnion.mpr ⟨⟨p, hpF⟩, Finset.mem_attach _ _, hqG⟩, hyq,
        (hG ⟨p, hpF⟩ q hqG).2.2.1⟩
  let S : ∀ n : ℕ, {F : Finset (X × ℝ × Set Y) // StageProp n F} :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩
      fun n prev ↦ ⟨(hstep n prev.val prev.property).choose,
          (hstep n prev.val prev.property).choose_spec.1⟩
  let L : Set X := φ ⁻¹' K ∩ ⋂ n : ℕ, ⋃ p ∈ (S n).val, closedBall p.1 p.2.1
  have hL_closed : IsClosed L := (hK.isClosed.preimage hcont).inter <|
    isClosed_iInter fun n ↦ isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
  have hL_tb : TotallyBounded L := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨((S n).val.image Prod.fst : Set X), Finset.finite_toSet _, fun x hxL ↦ ?_⟩
    obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp (mem_iInter.mp hxL.2 n)
    have hpr : p.2.1 < (1 / 2 : ℝ) ^ n := ((S n).property.1 p hpS).2.1
    exact mem_iUnion₂.mpr ⟨p.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpS),
      mem_ball.mpr ((mem_closedBall.mp hxp).trans_lt (hpr.trans hn))⟩
  refine ⟨L, hL_tb.isCompact_of_isClosed hL_closed, Subset.antisymm ?_ fun y hyK ↦ ?_⟩
  · rintro _ ⟨x, ⟨hxK, _⟩, rfl⟩
    exact hxK
  · let y0p := mem_iUnion₂.mp ((S 0).property.2 hyK)
    let b0 : {p : X × ℝ × Set Y // p ∈ (S 0).val ∧ y ∈ p.2.2} :=
      ⟨y0p.choose, y0p.choose_spec.1, y0p.choose_spec.2⟩
    let stepBranch (n : ℕ) (p : {p : X × ℝ × Set Y // p ∈ (S n).val ∧ y ∈ p.2.2}) :
        {q : X × ℝ × Set Y // q ∈ (S (n + 1)).val ∧ y ∈ q.2.2 ∧
          closedBall q.1 q.2.1 ⊆ closedBall p.val.1 p.val.2.1} := by
      have hex := (hstep n (S n).val (S n).property).choose_spec.2 p.val p.property.1 y p.property.2
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
    let branch : ∀ n : ℕ, {p : X × ℝ × Set Y // p ∈ (S n).val ∧ y ∈ p.2.2} :=
      Nat.rec b0 fun n prev ↦
        ⟨(stepBranch n prev).val, (stepBranch n prev).property.1, (stepBranch n prev).property.2.1⟩
    have hnest : ∀ n k : ℕ,
        closedBall (branch (n + k)).val.1 (branch (n + k)).val.2.1 ⊆
          closedBall (branch n).val.1 (branch n).val.2.1 := by
      intro n k
      induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact (stepBranch (n + k) (branch (n + k))).property.2.2.trans ih
    have hcenter_in : ∀ n m : ℕ, n ≤ m →
        (branch m).val.1 ∈ closedBall (branch n).val.1 (branch n).val.2.1 := by
      intro n m hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hrpos : 0 < (branch (n + k)).val.2.1 :=
          ((S (n + k)).property.1 _ (branch (n + k)).property.1).1
      exact hnest n k (mem_closedBall_self hrpos.le)
    have hcauchy : CauchySeq fun n : ℕ ↦ (branch n).val.1 := by
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ N) (fun n m N hNn hNm ↦ ?_) ?_
      · have h1 : dist (branch n).val.1 (branch N).val.1 ≤ (branch N).val.2.1 :=
          mem_closedBall.mp (hcenter_in N n hNn)
        have h2 : dist (branch N).val.1 (branch m).val.1 ≤ (branch N).val.2.1 := by
          rw [dist_comm]
          exact mem_closedBall.mp (hcenter_in N m hNm)
        have hr : (branch N).val.2.1 < (1 / 2 : ℝ) ^ N :=
            ((S N).property.1 _ (branch N).property.1).2.1
        calc dist (branch n).val.1 (branch m).val.1
            ≤ dist (branch n).val.1 (branch N).val.1 + dist (branch N).val.1 (branch m).val.1 :=
              dist_triangle _ _ _
          _ ≤ 2 * (branch N).val.2.1 := by linarith
          _ ≤ 2 * (1 / 2 : ℝ) ^ N := by linarith
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx_balls : ∀ N : ℕ, x ∈ closedBall (branch N).val.1 (branch N).val.2.1 := fun N ↦
      isClosed_closedBall.mem_of_tendsto hx
        (eventually_atTop.mpr ⟨N, fun m hm ↦ hcenter_in N m hm⟩)
    have hz_ex : ∀ n : ℕ, ∃ z : X, z ∈ ball (branch n).val.1 (branch n).val.2.1 ∧ φ z = y := fun n ↦
      ((S n).property.1 _ (branch n).property.1).2.2.2.2 (branch n).property.2
    choose z hzball hzφ using hz_ex
    have hzd : ∀ n : ℕ, dist (z n) x ≤ (1 / 2 : ℝ) ^ n + dist (branch n).val.1 x := fun n ↦ by
      have hz1 : dist (z n) (branch n).val.1 < (1 / 2 : ℝ) ^ n :=
        (mem_ball.mp (hzball n)).trans ((S n).property.1 _ (branch n).property.1).2.1
      exact (dist_triangle _ (branch n).val.1 x).trans (by linarith)
    have hz_tend : Tendsto z atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h0_pow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsum : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n + dist (branch n).val.1 x) atTop (𝓝 0) := by
        simpa using h0_pow.add (tendsto_iff_dist_tendsto_zero.mp hx)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ dist_nonneg) hzd
    have hφx : φ x = y := by
      have hφ_lim : Tendsto (φ ∘ z) atTop (𝓝 (φ x)) := hcont.continuousAt.tendsto.comp hz_tend
      have hφ_const : Tendsto (φ ∘ z) atTop (𝓝 y) := by
        simp [Function.comp_def, hzφ]
      exact tendsto_nhds_unique hφ_lim hφ_const
    refine ⟨x, ⟨show φ x ∈ K from hφx ▸ hyK, mem_iInter.mpr fun n ↦ ?_⟩, hφx⟩
    exact mem_iUnion₂.mpr ⟨(branch n).val, (branch n).property.1, hx_balls n⟩

end CompactCoveringCompleteMetric

/-! ### 3. Effros's Open Mapping Theorem and Compact-Covering Evaluation Maps -/

namespace Homeomorph

section EffrosOpenMap

private lemma not_isMeagre_image_smul_of_isOpen_nonempty {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [TopologicalSpace X]
    [BaireSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    {U : Set G} (hUo : IsOpen U) (hUne : U.Nonempty) (y : X) :
    ¬ IsMeagre ((fun g : G ↦ g • y) '' U) := by
  intro hM
  obtain ⟨g₀, hg₀⟩ := hUne
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense G
  have huniv_X : (univ : Set X) =
      ⋃ d ∈ D, (Homeomorph.smul d) '' ((fun g : G ↦ g • y) '' U) := by
    refine Subset.antisymm (fun x _ ↦ ?_) (subset_univ _)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y x
    let hφ : G ≃ₜ G := (Homeomorph.inv G).trans (Homeomorph.mulLeft g)
    let V : Set G := hφ '' U
    have hVo : IsOpen V := hφ.isOpen_image.mpr hUo
    have hVne : V.Nonempty := ⟨g * g₀⁻¹, g₀, hg₀, rfl⟩
    obtain ⟨d, ⟨u, huU, hdu⟩, hdD⟩ := hDdense.inter_open_nonempty V hVo hVne
    refine mem_iUnion₂.mpr ⟨d, hdD, u • y, ⟨u, huU, rfl⟩, ?_⟩
    change d • (u • y) = g • y
    change g * u⁻¹ = d at hdu
    rw [← mul_smul, ← hdu, mul_assoc, inv_mul_cancel, mul_one]
  have huniv_M : IsMeagre (univ : Set X) := by
    rw [huniv_X]
    exact isMeagre_biUnion hDcount fun d _ ↦ ((Homeomorph.smul d).isMeagre_image).2 hM
  exact not_isMeagre_of_isOpen isOpen_univ ⟨y, trivial⟩ huniv_M

/-- **Effros's open mapping theorem (Polish group action form)**: if a Polish topological group `G`
acts continuously and pretransitively on a Hausdorff Baire space `X`, then every orbit map
`g ↦ g • x` is open. -/
theorem isOpenMap_smul_of_polish_of_isPretransitive {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X] (x : X) :
    IsOpenMap fun g : G ↦ g • x := by
  have hnhds_one : ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
      ((fun g : G ↦ g • x) '' V) ∈ 𝓝 x := by
    intro V hVo h1V
    let f3 : G × G × G → G := fun p ↦ p.1⁻¹ * p.2.1⁻¹ * p.2.2
    have hf3_cont : Continuous f3 :=
      ((continuous_inv.comp continuous_fst).mul
        (continuous_inv.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_snd.comp continuous_snd)
    have hf3_nhds : f3 ⁻¹' V ∈ 𝓝 ((1 : G), ((1 : G), (1 : G))) := by
      refine (hVo.preimage hf3_cont).mem_nhds ?_
      change (1 : G)⁻¹ * (1 : G)⁻¹ * (1 : G) ∈ V
      simpa using h1V
    rw [nhds_prod_eq, nhds_prod_eq] at hf3_nhds
    rcases Filter.mem_prod_iff.mp hf3_nhds with ⟨W₁, hW₁, W₂₃, hW₂₃, hsub₁⟩
    rcases Filter.mem_prod_iff.mp hW₂₃ with ⟨W₂, hW₂, W₃, hW₃, hsub₂₃⟩
    let W : Set G := interior W₁ ∩ interior W₂ ∩ interior W₃
    have hWo : IsOpen W := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
    have h1W : (1 : G) ∈ W := ⟨⟨mem_interior_iff_mem_nhds.mpr hW₁,
      mem_interior_iff_mem_nhds.mpr hW₂⟩, mem_interior_iff_mem_nhds.mpr hW₃⟩
    have hW_triple : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a⁻¹ * b⁻¹ * c ∈ V := fun a ha b hb c hc ↦
      hsub₁ (Set.mk_mem_prod (interior_subset ha.1.1)
        (hsub₂₃ (Set.mk_mem_prod (interior_subset hb.1.2) (interior_subset hc.2))))
    let A : Set X := (fun g : G ↦ g • x) '' W
    have : PolishSpace W := hWo.polishSpace
    have hA_an : MeasureTheory.AnalyticSet A := by
      have hr : range (fun w : W ↦ (w : G) • x) = A := by
        ext z
        simp [A]
      rw [← hr]
      exact MeasureTheory.analyticSet_range_of_polishSpace
        ((continuous_subtypeVal).smul continuous_const)
    obtain ⟨O, hOo, hAO⟩ := hA_an.exists_isOpen_isMeagre_symmDiff
    have hA_notM : ¬ IsMeagre A := not_isMeagre_image_smul_of_isOpen_nonempty hWo ⟨1, h1W⟩ x
    have hO_notM : ¬ IsMeagre O := by
      intro hOM
      apply hA_notM
      refine (hOM.union hAO).mono fun z hz ↦ ?_
      by_cases hzO : z ∈ O
      · exact Or.inl hzO
      · exact Or.inr (Or.inl ⟨hz, hzO⟩)
    have hOA_ne : (O ∩ A).Nonempty := by
      by_contra hOA_e
      rw [not_nonempty_iff_eq_empty] at hOA_e
      apply hO_notM
      refine hAO.mono fun z hzO ↦ Or.inr ⟨hzO, fun hzA ↦ ?_⟩
      have hmem : z ∈ O ∩ A := ⟨hzO, hzA⟩
      rw [hOA_e] at hmem
      exact hmem
    rcases hOA_ne with ⟨_, hy₀O, w₀, hw₀W, rfl⟩
    let O' : Set X := (Homeomorph.smul w₀⁻¹) '' O
    have hO'_mem : O' ∈ 𝓝 x := by
      have hO'_eq : ((Homeomorph.smul w₀) ⁻¹' O) = O' := by
        ext z
        refine ⟨fun hz ↦ ⟨w₀ • z, hz, ?_⟩, fun ⟨w, hwO, hzw⟩ ↦ ?_⟩
        · change w₀⁻¹ • (w₀ • z) = z
          exact inv_smul_smul w₀ z
        · change w₀ • z ∈ O
          change w₀⁻¹ • w = z at hzw
          rwa [← hzw, smul_inv_smul]
      rw [← hO'_eq]
      exact (hOo.preimage (Homeomorph.smul w₀).continuous).mem_nhds hy₀O
    refine Filter.mem_of_superset hO'_mem fun z hzO' ↦ ?_
    obtain ⟨y, hyO, hyz⟩ := hzO'
    have hw₀z : w₀ • z = y := by
      change w₀⁻¹ • y = z at hyz
      rw [← hyz, smul_inv_smul]
    let U₀ : Set G := {g : G | g • y ∈ O} ∩ W
    have hU₀o : IsOpen U₀ := (hOo.preimage (continuous_id.smul continuous_const)).inter hWo
    have h1U₀ : (1 : G) ∈ U₀ := ⟨by simpa using hyO, h1W⟩
    have hU₀_notM : ¬ IsMeagre ((fun g : G ↦ g • y) '' U₀) :=
      not_isMeagre_image_smul_of_isOpen_nonempty hU₀o ⟨1, h1U₀⟩ y
    have hU₀_sub_O : (fun g : G ↦ g • y) '' U₀ ⊆ O := by
      rintro _ ⟨g, hgU₀, rfl⟩
      exact hgU₀.1
    have hU₀A_ne : (((fun g : G ↦ g • y) '' U₀) ∩ A).Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty] at h_empty
      apply hU₀_notM
      refine hAO.mono fun p hp ↦ Or.inr ⟨hU₀_sub_O hp, fun hpA ↦ ?_⟩
      have hmem : p ∈ ((fun g : G ↦ g • y) '' U₀) ∩ A := ⟨hp, hpA⟩
      rw [h_empty] at hmem
      exact hmem
    rcases hU₀A_ne with ⟨_, ⟨w₁, hw₁U₀, hw₁y⟩, w₂, hw₂W, hw₂x⟩
    refine ⟨w₀⁻¹ * w₁⁻¹ * w₂, hW_triple w₀ hw₀W w₁ hw₁U₀.2 w₂ hw₂W, ?_⟩
    change (w₀⁻¹ * w₁⁻¹ * w₂) • x = z
    dsimp only at hw₁y hw₂x
    rw [mul_assoc, mul_smul, mul_smul, hw₂x, ← hw₁y, inv_smul_smul, ← hw₀z, inv_smul_smul]
  intro U hUo
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨g, hgU, rfl⟩
  let V : Set G := (Homeomorph.mulLeft g⁻¹) '' U
  have hVo : IsOpen V := (Homeomorph.mulLeft g⁻¹).isOpen_image.mpr hUo
  have h1V : (1 : G) ∈ V := ⟨g, hgU, inv_mul_cancel g⟩
  have hVnhds : (Homeomorph.smul g) '' ((fun h : G ↦ h • x) '' V) ∈ 𝓝 (g • x) :=
    (Homeomorph.smul g).isOpenMap.image_mem_nhds (hnhds_one V hVo h1V)
  refine Filter.mem_of_superset hVnhds ?_
  rintro _ ⟨_, ⟨h, ⟨u, huU, hgu⟩, rfl⟩, rfl⟩
  refine ⟨u, huU, ?_⟩
  change g⁻¹ * u = h at hgu
  rw [← hgu, Homeomorph.smul_apply, ← mul_smul, mul_inv_cancel_left]

/-- **Effros's open mapping theorem (compact-covering form)**: if a Polish topological group `G`
acts continuously and pretransitively on a Hausdorff Baire space `X`, then every orbit map
`g ↦ g • x` is compact-covering. -/
theorem isCompactCoveringMap_smul_of_polish_of_isPretransitive {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [TopologicalSpace X] [T2Space X]
    [BaireSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X] (x : X) :
    PaperLib.Topology.IsCompactCoveringMap fun g : G ↦ g • x :=
  (isOpenMap_smul_of_polish_of_isPretransitive
    x).isCompactCoveringMap_of_isCompletelyMetrizableSpace
    (continuous_id.smul continuous_const) (fun y ↦ MulAction.exists_smul_eq G x y)

/-- **Effros's open mapping theorem for homeomorphism groups**: for any compact Polish
topologically homogeneous space `X` and `x : X`, evaluation `h ↦ h x` on `X ≃ₜ X` is open. -/
theorem isOpenMap_eval_of_isTopologicallyHomogeneous {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PolishSpace X] [TopologicalSpace.IsTopologicallyHomogeneous X] (x : X) :
    IsOpenMap fun h : X ≃ₜ X ↦ h x :=
  isOpenMap_smul_of_polish_of_isPretransitive x

/-- **Effros's open mapping theorem** for compact Hausdorff second-countable homogeneous spaces. -/
theorem isOpenMap_eval_of_compact_t2_secondCountable {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (x : X) :
    IsOpenMap fun h : X ≃ₜ X ↦ h x := by
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  exact isOpenMap_eval_of_isTopologicallyHomogeneous x

/-- **Effros's compact-covering evaluation theorem**: for any compact Polish topologically
homogeneous space `X` and `x : X`, the evaluation map `h ↦ h x` on `X ≃ₜ X` is compact-covering. -/
theorem isCompactCoveringMap_eval_of_isTopologicallyHomogeneous {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PolishSpace X] [TopologicalSpace.IsTopologicallyHomogeneous X] (x : X) :
    PaperLib.Topology.IsCompactCoveringMap fun h : X ≃ₜ X ↦ h x :=
  isCompactCoveringMap_smul_of_polish_of_isPretransitive x

/-- Compact-Hausdorff second-countable form of
`Homeomorph.isCompactCoveringMap_eval_of_isTopologicallyHomogeneous`. -/
theorem isCompactCoveringMap_eval_of_compact_t2_secondCountable {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace.IsTopologicallyHomogeneous X] (x : X) :
    PaperLib.Topology.IsCompactCoveringMap fun h : X ≃ₜ X ↦ h x := by
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  exact isCompactCoveringMap_eval_of_isTopologicallyHomogeneous x

/-- **Closed-set lifting under Effros evaluation**: on a compact Polish topologically homogeneous
space `X`, every closed subset `K ⊆ X` is the evaluation image `(fun h ↦ h x) '' L` of some
compact subset `L ⊆ X ≃ₜ X`. -/
theorem exists_isCompact_image_eval_eq_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PolishSpace X] [TopologicalSpace.IsTopologicallyHomogeneous X]
    (x : X) {K : Set X} (hK : IsClosed K) :
    ∃ L : Set (X ≃ₜ X), IsCompact L ∧ (fun h : X ≃ₜ X ↦ h x) '' L = K :=
  isCompactCoveringMap_eval_of_isTopologicallyHomogeneous x hK.isCompact

end EffrosOpenMap

end Homeomorph

/-! ### 4. Positive Witnesses and Hypothesis-Sharpness Counterexamples -/

namespace Topology

section ArensFanCounterexample

/-- The Arens-Fort space `ArensFan` on `ℕ × ℕ` with a single non-isolated point `infty`. -/
inductive ArensFan : Type
  | infty
  | pt (n m : ℕ)
  deriving DecidableEq

instance : TopologicalSpace ArensFan where
  IsOpen s :=
    ArensFan.infty ∈ s → {n : ℕ | ¬ {m : ℕ | ArensFan.pt n m ∉ s}.Finite}.Finite
  isOpen_univ _ := by simp
  isOpen_inter s t hs ht hst := by
    refine ((hs hst.1).union (ht hst.2)).subset ?_
    intro n hn
    by_contra hnot
    apply hn
    have hn_s : n ∉ {k : ℕ | ¬ {m : ℕ | ArensFan.pt k m ∉ s}.Finite} := fun hk ↦ hnot (Or.inl hk)
    have hn_t : n ∉ {k : ℕ | ¬ {m : ℕ | ArensFan.pt k m ∉ t}.Finite} := fun hk ↦ hnot (Or.inr hk)
    rw [mem_ofPred_eq, not_not] at hn_s hn_t
    have heq : {m : ℕ | ArensFan.pt n m ∉ s ∩ t} =
        {m : ℕ | ArensFan.pt n m ∉ s} ∪ {m : ℕ | ArensFan.pt n m ∉ t} := by
      ext m
      simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
      tauto
    rw [heq]
    exact hn_s.union hn_t
  isOpen_sUnion S hS hU := by
    rcases mem_sUnion.mp hU with ⟨s, hsS, hInftys⟩
    refine (hS s hsS hInftys).subset fun n hn hs_fin ↦ hn ?_
    exact hs_fin.subset fun m hm hms ↦ hm (mem_sUnion.mpr ⟨s, hsS, hms⟩)

/-- Characterization of open sets in the Arens-Fort space `ArensFan`. -/
theorem isOpen_arensFan_iff {s : Set ArensFan} :
    IsOpen s ↔
      (ArensFan.infty ∈ s → {n : ℕ | ¬ {m : ℕ | ArensFan.pt n m ∉ s}.Finite}.Finite) :=
  Iff.rfl

private lemma isOpen_singleton_pt (n m : ℕ) : IsOpen ({ArensFan.pt n m} : Set ArensFan) := by
  rw [isOpen_arensFan_iff]
  intro h
  cases h

private lemma isOpen_compl_singleton_pt (n m : ℕ) :
    IsOpen ({ArensFan.pt n m}ᶜ : Set ArensFan) := by
  rw [isOpen_arensFan_iff]
  intro _
  have heq : {k : ℕ | ¬ {j : ℕ | ArensFan.pt k j ∉ ({ArensFan.pt n m}ᶜ : Set ArensFan)}.Finite} =
      ∅ := by
    ext k
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not, mem_empty_iff_false,
      iff_false]
    exact (finite_singleton m).subset fun j hj ↦ (ArensFan.pt.inj hj).2
  rw [heq]
  exact finite_empty

instance : T2Space ArensFan where
  t2 x y hxy := by
    cases x with
    | infty =>
      cases y with
      | infty => exact absurd rfl hxy
      | pt n m =>
        exact ⟨{ArensFan.pt n m}ᶜ, {ArensFan.pt n m},
          isOpen_compl_singleton_pt n m, isOpen_singleton_pt n m,
          (by rintro ⟨⟩), rfl, disjoint_compl_left⟩
    | pt n m =>
      exact ⟨{ArensFan.pt n m}, {ArensFan.pt n m}ᶜ,
        isOpen_singleton_pt n m, isOpen_compl_singleton_pt n m,
        rfl, hxy.symm, disjoint_compl_right⟩

/-- Projection from the Arens-Fort space `ArensFan` onto the one-point compactification
`OnePoint ℕ`. -/
@[expose] def arensFanMap : ArensFan → OnePoint ℕ
  | .infty => OnePoint.infty
  | .pt n _ => (n : OnePoint ℕ)

/-- Definitional evaluation of `arensFanMap` at `ArensFan.infty`. -/
@[simp, grind =]
theorem arensFanMap_infty : arensFanMap .infty = OnePoint.infty := rfl

/-- Definitional evaluation of `arensFanMap` at `ArensFan.pt n m`. -/
@[simp, grind =]
theorem arensFanMap_pt (n m : ℕ) : arensFanMap (.pt n m) = (n : OnePoint ℕ) := rfl

/-- `Topology.arensFanMap` is surjective onto `OnePoint ℕ`. -/
theorem surjective_arensFanMap : Function.Surjective arensFanMap := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨.infty, rfl⟩
  | coe n => exact ⟨.pt n 0, rfl⟩

/-- `Topology.arensFanMap` is continuous. -/
theorem continuous_arensFanMap : Continuous arensFanMap := by
  rw [continuous_def]
  intro V hVo
  rw [isOpen_arensFan_iff]
  intro hInfty
  have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' V)ᶜ.Finite :=
    isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hInfty).mp hVo).2
  refine hfin.subset fun n hn ↦ ?_
  intro hnV
  apply hn
  have heq : {m : ℕ | ArensFan.pt n m ∉ arensFanMap ⁻¹' V} = ∅ := by
    ext m
    simpa [mem_compl_iff] using hnV
  rw [heq]
  exact finite_empty

/-- `Topology.arensFanMap` is an open map. -/
theorem isOpenMap_arensFanMap : IsOpenMap arensFanMap := by
  intro W hWo
  by_cases hInfty : (OnePoint.infty : OnePoint ℕ) ∈ arensFanMap '' W
  · have hInftyW : ArensFan.infty ∈ W := by
      rcases hInfty with ⟨x, hxW, hx⟩
      cases x with
      | infty => exact hxW
      | pt n m => cases hx
    rw [OnePoint.isOpen_iff_of_mem hInfty]
    refine ⟨isClosed_discrete _, Set.Finite.isCompact ?_⟩
    refine ((isOpen_arensFan_iff.mp hWo) hInftyW).subset fun n hn hfin ↦ ?_
    change ¬ (n : OnePoint ℕ) ∈ arensFanMap '' W at hn
    have hsub : {m : ℕ | ArensFan.pt n m ∉ W} = univ := by
      ext m
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro hmW
      exact hn ⟨.pt n m, hmW, rfl⟩
    rw [hsub] at hfin
    exact infinite_univ hfin
  · rw [OnePoint.isOpen_iff_of_notMem hInfty]
    exact isOpen_discrete _

/-- `Topology.arensFanMap` is not compact-covering, showing that `IsCompletelyMetrizableSpace`
cannot be omitted from `IsOpenMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace`. -/
theorem not_isCompactCoveringMap_arensFanMap :
    ¬ PaperLib.Topology.IsCompactCoveringMap arensFanMap := by
  intro hcc
  obtain ⟨L, hLc, hL_eq⟩ := hcc isCompact_univ
  have hex : ∀ n : ℕ, ∃ m : ℕ, ArensFan.pt n m ∈ L := by
    intro n
    have hn : (n : OnePoint ℕ) ∈ arensFanMap '' L := hL_eq ▸ mem_univ _
    rcases hn with ⟨x, hxL, hx⟩
    cases x with
    | infty => cases hx
    | pt k m =>
      have hkn : k = n := OnePoint.coe_eq_coe.mp hx
      exact ⟨m, hkn ▸ hxL⟩
  choose m hm using hex
  let U₀ : Set ArensFan := univ \ range fun n : ℕ ↦ ArensFan.pt n (m n)
  let U : Option ℕ → Set ArensFan
    | none => U₀
    | some n => {ArensFan.pt n (m n)}
  have hUo : ∀ i : Option ℕ, IsOpen (U i) := by
    rintro (_ | n)
    · rw [isOpen_arensFan_iff]
      intro _
      have heq : {n : ℕ | ¬ {j : ℕ | ArensFan.pt n j ∉ U₀}.Finite} = ∅ := by
        ext n
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        refine (finite_singleton (m n)).subset fun j hj ↦ ?_
        have hj' : ArensFan.pt n j ∈ range fun k : ℕ ↦ ArensFan.pt k (m k) :=
          of_not_not fun h ↦ hj ⟨trivial, h⟩
        rcases hj' with ⟨k, hk⟩
        have hkn := (ArensFan.pt.inj hk).1
        have hjm := (ArensFan.pt.inj hk).2
        subst hkn
        exact hjm.symm
      rw [heq]
      exact finite_empty
    · exact isOpen_singleton_pt n (m n)
  have hLcov : L ⊆ ⋃ i : Option ℕ, U i := by
    intro x _
    by_cases hx : x ∈ range fun n : ℕ ↦ ArensFan.pt n (m n)
    · rcases hx with ⟨n, rfl⟩
      exact mem_iUnion.mpr ⟨some n, rfl⟩
    · exact mem_iUnion.mpr ⟨none, trivial, hx⟩
  obtain ⟨F, hF⟩ := hLc.elim_finite_subcover U hUo hLcov
  let N : ℕ := F.sup (Option.elim · 0 (· + 1))
  have hNL : ArensFan.pt N (m N) ∈ L := hm N
  obtain ⟨i, hiF, hi_mem⟩ := mem_iUnion₂.mp (hF hNL)
  cases i with
  | none => exact hi_mem.2 ⟨N, rfl⟩
  | some k =>
    have hle : k + 1 ≤ N := Finset.le_sup (f := fun o : Option ℕ ↦ o.elim 0 (· + 1)) hiF
    have hkN : k = N := (ArensFan.pt.inj hi_mem).1.symm
    omega

/-- As a corollary of `IsOpenMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace`, `ArensFan`
is Hausdorff yet not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace_ArensFan : ¬ IsCompletelyMetrizableSpace ArensFan := by
  intro hcm
  exact not_isCompactCoveringMap_arensFanMap
    (isOpenMap_arensFanMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace
      continuous_arensFanMap surjective_arensFanMap)

end ArensFanCounterexample

end Topology

namespace Homeomorph

section Witnesses

/-- Positive witness for Effros's theorem: evaluation at `1 : Circle` on `Circle ≃ₜ Circle` is an
open map. -/
theorem isOpenMap_eval_circle : IsOpenMap fun h : Circle ≃ₜ Circle ↦ h (1 : Circle) := by
  have : PolishSpace Circle := TopologicalSpace.polishSpace_of_compact_t2_secondCountable Circle
  exact isOpenMap_eval_of_isTopologicallyHomogeneous (1 : Circle)

/-- Positive witness for Effros's compact-covering evaluation theorem on `Circle`. -/
theorem isCompactCoveringMap_eval_circle :
    PaperLib.Topology.IsCompactCoveringMap fun h : Circle ≃ₜ Circle ↦ h (1 : Circle) := by
  have : PolishSpace Circle := TopologicalSpace.polishSpace_of_compact_t2_secondCountable Circle
  exact isCompactCoveringMap_eval_of_isTopologicallyHomogeneous (1 : Circle)

/-- Sharpness of topological homogeneity in Effros's theorem: on `[0, 1]`, evaluation at `0` maps
the open set `univ` to a subset omitting `1 / 2` and therefore fails to be open. -/
theorem not_isOpenMap_eval_Icc_zero_one :
    ¬ IsOpenMap fun h : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 ↦ h ⟨0, by norm_num⟩ := by
  intro hopen
  have hU_open : IsOpen ((fun h : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 ↦ h ⟨0, by norm_num⟩) '' univ) :=
    hopen univ isOpen_univ
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hx₀ : x₀ ∈ (fun h : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 ↦ h x₀) '' univ :=
    ⟨Homeomorph.refl _, trivial, rfl⟩
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  let δ : ℝ := min r (1 / 2)
  have hδ0 : 0 < δ := lt_min hr (by norm_num)
  have hδhalf : δ / 2 ∈ Icc (0 : ℝ) 1 := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hmem : (⟨δ / 2, hδhalf⟩ : Icc (0 : ℝ) 1) ∈
      (fun h : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 ↦ h x₀) '' univ := by
    refine hrball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]
    exact (half_lt_self hδ0).trans_le (min_le_left _ _)
  rcases hmem with ⟨h, _, hh⟩
  dsimp only at hh
  have hIoc_conn : IsPreconnected (Ioc (0 : ℝ) 1) := isPreconnected_Ioc
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp hIoc_conn
  let inc : Ioc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨t.val, Ioc_subset_Icc_self t.property⟩
  have hrange_inc : range inc = ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) := by
    ext y
    exact ⟨fun ⟨t, ht⟩ h0 ↦ t.property.1.ne' (congrArg Subtype.val (ht.trans h0)), fun hy0 ↦
      ⟨⟨y.val, lt_of_le_of_ne y.property.1 fun h0 ↦ hy0 (Subtype.ext h0.symm), y.property.2⟩, rfl⟩⟩
  have hS_pre : IsPreconnected ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) :=
    hrange_inc ▸ isPreconnected_range (continuous_subtypeVal.subtype_mk _)
  let xh : Icc (0 : ℝ) 1 := ⟨δ / 2, hδhalf⟩
  have himg : h '' ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) = {xh}ᶜ := by
    ext z
    refine ⟨fun ⟨y, hy0, hyz⟩ hzh ↦ hy0 (h.injective (hyz.trans (hzh.trans hh.symm))), fun hzh ↦
      ⟨h.symm z, fun hy0 ↦ hzh ?_, h.apply_symm_apply z⟩⟩
    have hz := congrArg h hy0
    rwa [h.apply_symm_apply, hh] at hz
  have hT_pre : IsPreconnected (Subtype.val '' ({xh}ᶜ : Set (Icc (0 : ℝ) 1))) :=
    himg ▸ (hS_pre.image h h.continuous.continuousOn).image Subtype.val
      continuous_subtypeVal.continuousOn
  have h0_mem : (0 : ℝ) ∈ Subtype.val '' ({xh}ᶜ : Set (Icc (0 : ℝ) 1)) :=
    ⟨x₀, fun h0 ↦ by have := congrArg Subtype.val h0; norm_num [x₀, xh] at this; linarith, rfl⟩
  have h1_mem : (1 : ℝ) ∈ Subtype.val '' ({xh}ᶜ : Set (Icc (0 : ℝ) 1)) :=
    ⟨⟨1, by norm_num⟩, fun h1 ↦ by
      have h1val := congrArg Subtype.val h1
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      dsimp [xh] at h1val
      linarith, rfl⟩
  rcases hT_pre.Icc_subset h0_mem h1_mem hδhalf with ⟨y, hy_ne, hy_val⟩
  exact hy_ne (Subtype.ext hy_val)

private lemma isCompletelyMetrizableSpace_bot (α : Type*) :
    @IsCompletelyMetrizableSpace α ⊥ := by
  classical
  let _t : TopologicalSpace α := ⊥
  have _hd : DiscreteTopology α := ⟨rfl⟩
  let m : MetricSpace α :=
    @MetricSpace.ofT0PseudoMetricSpace α
      { dist := fun x y ↦ if x = y then 0 else 1
        dist_self := fun _ ↦ by simp
        dist_comm := fun x y ↦ by
          by_cases h : x = y
          · simp [h]
          · simp [h, Ne.symm h]
        dist_triangle := fun x y z ↦ by
          by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
        toUniformSpace := ⊥
        uniformity_dist := by
          change 𝓟 SetRel.id = ⨅ ε > 0, 𝓟 {p : α × α | (if p.1 = p.2 then (0 : ℝ) else 1) < ε}
          refine le_antisymm ?_ ?_
          · rw [le_iInf_iff]
            intro ε
            rw [le_iInf_iff]
            intro hε
            refine Filter.principal_mono.mpr ?_
            rintro ⟨x, y⟩ hxy
            have hxy' : x = y := hxy
            simp [hxy', hε]
          · simp only [Filter.le_principal_iff]
            refine Filter.mem_iInf_of_mem (1 / 2 : ℝ)
              (Filter.mem_iInf_of_mem (by norm_num : (0 : ℝ) < 1 / 2) ?_)
            rintro ⟨x, y⟩ hxy
            change (if x = y then (0 : ℝ) else 1) < 1 / 2 at hxy
            by_contra hne
            have hne' : x ≠ y := hne
            simp [hne'] at hxy
            linarith }
      inferInstance
  have hcomp : @CompleteSpace α m.toUniformSpace := by
    refine @Metric.complete_of_cauchySeq_tendsto α m.toPseudoMetricSpace fun f hf ↦ ?_
    obtain ⟨N, hN⟩ := @Metric.cauchySeq_iff α ℕ m.toPseudoMetricSpace _ _ _ |>.mp hf (1 / 2)
      (by norm_num)
    refine ⟨f N, @Metric.tendsto_atTop α ℕ m.toPseudoMetricSpace _ |>.mpr
      fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    have hlt := hN n hn N le_rfl
    have heq : f n = f N := by
      by_contra hne
      change (if f n = f N then (0 : ℝ) else 1) < 1 / 2 at hlt
      simp [hne] at hlt
      linarith
    change (if f n = f N then (0 : ℝ) else 1) < ε
    simp [heq, hε]
  exact ⟨⟨m, rfl, hcomp⟩⟩

private lemma isTopologicalGroup_bot (G : Type*) [Group G] :
    @IsTopologicalGroup G ⊥ _ := by
  let _t : TopologicalSpace G := ⊥
  have _hd : DiscreteTopology G := ⟨rfl⟩
  exact { toContinuousMul := ⟨continuous_of_discreteTopology⟩, toContinuousInv := ⟨continuous_bot⟩ }

private lemma polishSpace_bot_of_countable (α : Type*) [Countable α] :
    @PolishSpace α ⊥ := by
  let _t : TopologicalSpace α := ⊥
  have _hd : DiscreteTopology α := ⟨rfl⟩
  have _hcm : IsCompletelyMetrizableSpace α := isCompletelyMetrizableSpace_bot α
  exact ⟨⟩

private lemma continuousSMul_bot_of_continuous_const_smul {M X : Type*} [SMul M X]
    [TopologicalSpace X] (h : ∀ m : M, Continuous fun x : X ↦ m • x) :
    @ContinuousSMul M X _ ⊥ inferInstance := by
  let _tM : TopologicalSpace M := ⊥
  have _hdM : DiscreteTopology M := ⟨rfl⟩
  exact ⟨continuous_prod_of_discrete_left.mpr h⟩

/-- Sharpness of `SecondCountableTopology G` (`PolishSpace G`) in Effros's open mapping theorem:
`(Multiplicative ℝ, ⊥)` is a completely metrizable topological group acting continuously and
pretransitively on `ℝ`, yet its orbit map at `0` fails to be open. -/
theorem not_isOpenMap_smul_discrete_real :
    @IsTopologicalGroup (Multiplicative ℝ) ⊥ _ ∧
      @TopologicalSpace.IsCompletelyMetrizableSpace (Multiplicative ℝ) ⊥ ∧
      @ContinuousSMul (Multiplicative ℝ) ℝ _ ⊥ inferInstance ∧
      MulAction.IsPretransitive (Multiplicative ℝ) ℝ ∧
      ¬ @IsOpenMap (Multiplicative ℝ) ℝ ⊥ inferInstance
          (fun g : Multiplicative ℝ ↦ g • (0 : ℝ)) := by
  refine ⟨isTopologicalGroup_bot (Multiplicative ℝ),
    isCompletelyMetrizableSpace_bot (Multiplicative ℝ),
    continuousSMul_bot_of_continuous_const_smul fun g : Multiplicative ℝ ↦ by
      change Continuous fun x : ℝ ↦ g.toAdd + x
      exact continuous_const_add g.toAdd,
    inferInstance, ?_⟩
  intro hopen
  have hsing : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    have heq : (fun g : Multiplicative ℝ ↦ g • (0 : ℝ)) ''
        ({(1 : Multiplicative ℝ)} : Set (Multiplicative ℝ)) = {(0 : ℝ)} := by
      ext y
      simp
    exact heq ▸ hopen {(1 : Multiplicative ℝ)} (@isOpen_discrete _ ⊥ (@discreteTopology_bot _) _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsing (0 : ℝ) rfl
  have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h0 : ε / 2 = 0 := hball hmem
  linarith

/-- Sharpness of `BaireSpace X` in Effros's open mapping theorem: discrete countable
`(Multiplicative ℚ, ⊥)` is a Polish topological group acting continuously and pretransitively on
Euclidean `ℚ` (`T2Space ℚ`, not Baire), yet its orbit map at `0` fails to be open. -/
theorem not_isOpenMap_smul_discrete_rat :
    @IsTopologicalGroup (Multiplicative ℚ) ⊥ _ ∧
      @PolishSpace (Multiplicative ℚ) ⊥ ∧
      @ContinuousSMul (Multiplicative ℚ) ℚ _ ⊥ inferInstance ∧
      MulAction.IsPretransitive (Multiplicative ℚ) ℚ ∧
      ¬ @IsOpenMap (Multiplicative ℚ) ℚ ⊥ inferInstance
          (fun g : Multiplicative ℚ ↦ g • (0 : ℚ)) := by
  have : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
  refine ⟨isTopologicalGroup_bot (Multiplicative ℚ),
    polishSpace_bot_of_countable (Multiplicative ℚ),
    continuousSMul_bot_of_continuous_const_smul fun g : Multiplicative ℚ ↦ by
      change Continuous fun x : ℚ ↦ g.toAdd + x
      exact continuous_const_add g.toAdd,
    inferInstance, ?_⟩
  intro hopen
  have hsing : IsOpen ({(0 : ℚ)} : Set ℚ) := by
    have heq : (fun g : Multiplicative ℚ ↦ g • (0 : ℚ)) ''
        ({(1 : Multiplicative ℚ)} : Set (Multiplicative ℚ)) = {(0 : ℚ)} := by
      ext y
      simp
    exact heq ▸ hopen {(1 : Multiplicative ℚ)} (@isOpen_discrete _ ⊥ (@discreteTopology_bot _) _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsing (0 : ℚ) rfl
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hmem : (1 / ((n : ℚ) + 1) : ℚ) ∈ ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq]
    push_cast
    rw [sub_zero, abs_of_pos (by positivity)]
    exact hn
  have h0 : (1 / ((n : ℚ) + 1) : ℚ) = 0 := hball hmem
  exact one_div_ne_zero (by positivity) h0

/-- Sharpness of `IsOpenMap` in `IsOpenMap.isCompactCoveringMap_of_isCompletelyMetrizableSpace`:
the identity from discrete `ℝ` (`⊥`, completely metrizable) to Euclidean `ℝ` is continuous and
bijective, yet fails to be compact-covering. -/
theorem not_isCompactCoveringMap_discreteToReal :
    @IsCompletelyMetrizableSpace ℝ ⊥ ∧
      @Continuous ℝ ℝ ⊥ inferInstance id ∧
      Function.Bijective (id : ℝ → ℝ) ∧
      ¬ @PaperLib.Topology.IsCompactCoveringMap ℝ ℝ ⊥ inferInstance id :=
  ⟨isCompletelyMetrizableSpace_bot ℝ, show @Continuous ℝ ℝ ⊥ inferInstance id from continuous_bot,
    Function.bijective_id, PaperLib.Topology.not_isCompactCoveringMap_discreteToReal⟩

end Witnesses

end Homeomorph
