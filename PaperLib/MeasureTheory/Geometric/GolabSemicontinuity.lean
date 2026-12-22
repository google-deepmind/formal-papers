module

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import PaperLib.Topology.Hyperspace.ConnectedLimits
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.MeasureTheory.Geometric.KirchheimRectifiable
import PaperLib.MeasureTheory.Geometric.WazewskiContinuum
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Gołąb's Lower Semicontinuity Theorem for One-Dimensional Hausdorff Measure

Formalization of Gołąb's classical lower semicontinuity theorem (1929) for one-dimensional
Hausdorff measure along Hausdorff-metric and Vietoris limits of compact continua in arbitrary
metric Borel spaces, together with hyperspace lower semicontinuity, direct-method existence of
minimum-length continua, and concrete sharpness and strict-inequality witnesses:

1. **Boundary-bumping for compact continua**:
   `IsConnected.nonempty_connectedComponentIn_diff_of_isCompact` and
   `IsConnected.nonempty_connectedComponentIn_inter_sphere`
.
2. **Gołąb's lower semicontinuity theorem**:
   `MeasureTheory.hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist` and
   `MeasureTheory.hausdorffMeasure_le_of_tendsto_hausdorffDist`
.
3. **Hyperspace lower semicontinuity on `NonemptyCompacts`**:
   `TopologicalSpace.NonemptyCompacts.hausdorffMeasure_le_liminf_of_tendsto` and
   `TopologicalSpace.NonemptyCompacts.lowerSemicontinuousOn_hausdorffMeasure_one`
.
4. **Direct-method existence of minimum-`μH[1]` continua**:
   `MeasureTheory.exists_isCompact_isConnected_hausdorffMeasure_eq_iInf`,
   `MeasureTheory.exists_isCompact_isConnected_superset_hausdorffMeasure_eq_iInf`, and
   `TopologicalSpace.NonemptyCompacts.exists_isMinOn_hausdorffMeasure_one`
.
5. **Sharpness and strict-inequality witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`**:
   `MeasureTheory.dyadicUnitGrid`,
   `MeasureTheory.tendsto_hausdorffDist_dyadicUnitGrid_and_hausdorffMeasure`,
   `MeasureTheory.isCompact_planarUnitSegment`,
   `MeasureTheory.isConnected_planarUnitSegment`,
   `MeasureTheory.hausdorffMeasure_planarUnitSegment`,
   `MeasureTheory.planarZigzagArc`, and
   `MeasureTheory.tendsto_hausdorffDist_planarZigzagArc_and_hausdorffMeasure`
   (
 ).

## References

- S. Gołąb (1929), *Sur quelques points de la théorie de la longueur*, Ann. Soc. Polon. Math. 7,
  227–241.
- L. Ambrosio and P. Tilli (2004), *Topics on Analysis in Metric Spaces*, Oxford Univ. Press,
  Theorem 4.4.17.
- K. J. Falconer (1985), *The Geometry of Fractal Sets*, Cambridge Univ. Press, Theorem 3.18.
* Enrique G Alvarado, Louisa Catalano, Tomás Merchán, Lisa Naples, *Asymptotics of maximum
  distance minimizers*, arXiv:2309.08055 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Boundary-Bumping for Compact Continua -/

section BoundaryBumping

/-- **Boundary-bumping lemma for compact continua**: in a Hausdorff space `X`, if `K ⊆ X` is
compact and connected, `B ⊆ X` is closed with `(K \ B).Nonempty`, `U ⊆ X` is open with
`K ∩ U ⊆ K ∩ B`, and `z ∈ K ∩ B`, then the connected component of `z` in `K ∩ B` contains a point
outside `U`. -/
theorem IsConnected.nonempty_connectedComponentIn_diff_of_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] {K B U : Set X} {z : X}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hB : IsClosed B) (hU : IsOpen U)
    (hKUB : K ∩ U ⊆ K ∩ B) (hKB_compl : (K \ B).Nonempty) (hz : z ∈ K ∩ B) :
    (connectedComponentIn (K ∩ B) z \ U).Nonempty := by
  by_contra h_empty
  have hM_sub_U : connectedComponentIn (K ∩ B) z ⊆ U :=
    fun w hw ↦ by_contra fun hwU ↦ h_empty ⟨w, hw, hwU⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK_conn
  let BK : Set K := (↑) ⁻¹' B
  let UK : Set K := (↑) ⁻¹' U
  have hBK_closed : IsClosed BK := hB.preimage continuous_subtypeVal
  have hUK_open : IsOpen UK := hU.preimage continuous_subtypeVal
  have hUK_sub : UK ⊆ BK := fun q hq ↦ (hKUB ⟨q.property, hq⟩).2
  have : CompactSpace BK := isCompact_iff_compactSpace.mp hBK_closed.isCompact
  let zB : BK := ⟨⟨z, hz.1⟩, hz.2⟩
  let UB : Set BK := (↑) ⁻¹' UK
  have hUB_open : IsOpen UB := hUK_open.preimage continuous_subtypeVal
  have hcomp_sub_UB : connectedComponent zB ⊆ UB := by
    intro q hq
    have hq_mem : (q.val.val : X) ∈ connectedComponentIn (K ∩ B) z := by
      have h_eq : ((↑) : BK → K) '' connectedComponent zB =
          connectedComponentIn BK ⟨z, hz.1⟩ :=
        (connectedComponentIn_eq_image (F := BK) (x := ⟨z, hz.1⟩) hz.2).symm
      have h1 : q.val ∈ connectedComponentIn BK ⟨z, hz.1⟩ := h_eq ▸ mem_image_of_mem _ hq
      exact (isPreconnected_connectedComponentIn.image _
        continuous_subtypeVal.continuousOn).subset_connectedComponentIn
        ⟨⟨z, hz.1⟩, mem_connectedComponentIn hz.2, rfl⟩
        (fun _ ⟨r, hr, hreq⟩ ↦ hreq ▸ ⟨r.property, connectedComponentIn_subset BK ⟨z, hz.1⟩ hr⟩)
        ⟨q.val, h1, rfl⟩
    exact hM_sub_U hq_mem
  obtain ⟨u, hu_disj⟩ := hUB_open.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : {s : Set BK // IsClopen s ∧ zB ∈ s} ↦ s.val) (fun s ↦ s.property.1.1)
    (by rw [← connectedComponent_eq_iInter_isClopen, disjoint_compl_left_iff_subset]
        exact hcomp_sub_UB)
  let sB : Set BK := ⋂ i ∈ u, i.val
  have hsB_clopen : IsClopen sB := isClopen_biInter_finset fun i _ ↦ i.property.1
  have hzB_mem : zB ∈ sB := mem_iInter₂.mpr fun i _ ↦ i.property.2
  have hsB_sub : sB ⊆ UB := disjoint_compl_left_iff_subset.mp hu_disj
  let sK : Set K := (↑) '' sB
  have hsK_closed : IsClosed sK :=
    (hsB_clopen.isClosed.isCompact.image continuous_subtypeVal).isClosed
  obtain ⟨O, hO_open, hO_pre⟩ := isOpen_induced_iff.mp hsB_clopen.isOpen
  have hsK_eq : sK = UK ∩ O := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hsB_sub hp, by change p ∈ (↑) ⁻¹' O; rwa [hO_pre]⟩
    · rintro ⟨hqU, hqO⟩
      exact ⟨⟨q, hUK_sub hqU⟩, by rw [← hO_pre]; exact hqO, rfl⟩
  have hsK_clopen : IsClopen sK := ⟨hsK_closed, hsK_eq ▸ hUK_open.inter hO_open⟩
  have hsK_univ : sK = univ := hsK_clopen.eq_univ ⟨zB.val, zB, hzB_mem, rfl⟩
  obtain ⟨w, hwK, hwB⟩ := hKB_compl
  have hw_sK : (⟨w, hwK⟩ : K) ∈ sK := hsK_univ ▸ mem_univ _
  rcases hw_sK with ⟨p, _, hp_eq⟩
  have hpw : p.val.val = w := congrArg Subtype.val hp_eq
  exact hwB (hpw ▸ p.property)

/-- In a metric space `X`, if a compact connected set `K ⊆ X` contains a point outside
`Metric.closedBall x r`, then every connected component of `K ∩ Metric.closedBall x r` intersects
`Metric.sphere x r`. -/
theorem IsConnected.nonempty_connectedComponentIn_inter_sphere
    {X : Type*} [MetricSpace X] {K : Set X} {x z : X} {r : ℝ}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hout : (K \ closedBall x r).Nonempty) (hz : z ∈ K ∩ closedBall x r) :
    (connectedComponentIn (K ∩ closedBall x r) z ∩ sphere x r).Nonempty := by
  obtain ⟨p, hpM, hpU⟩ := hK_conn.nonempty_connectedComponentIn_diff_of_isCompact hK_comp
    isClosed_closedBall isOpen_ball (inter_subset_inter_right K ball_subset_closedBall) hout hz
  have hpB : p ∈ closedBall x r := (connectedComponentIn_subset _ _ hpM).2
  exact ⟨p, hpM, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hpB)
    (not_lt.mp (mem_ball.not.mp hpU)))⟩

end BoundaryBumping

/-! ### 2. Gołąb's Lower Semicontinuity Theorem -/

namespace MeasureTheory
section GolabTheorem

private lemma lipschitzWith_dist_to_pt {Y : Type*} [PseudoMetricSpace Y] (x : Y) :
    LipschitzWith 1 (fun z : Y ↦ dist z x) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa [dist_comm] using (LipschitzWith.dist_right x).dist_le_mul y z

private lemma exists_dist_le_hausdorffDist_of_isCompact {Y : Type*} [MetricSpace Y]
    {A B : Set Y} (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ hausdorffDist A B) ∧
      (∀ b ∈ B, ∃ a ∈ A, dist b a ≤ hausdorffDist A B) := by
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_comp.isBounded hB_comp.isBounded
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hbB, hdist⟩ := hB_comp.exists_infDist_eq_dist hB_ne a
    exact ⟨b, hbB, hdist ▸ infDist_le_hausdorffDist_of_mem ha hfin⟩
  · obtain ⟨a, haA, hdist⟩ := hA_comp.exists_infDist_eq_dist hA_ne b
    exact ⟨a, haA, hdist ▸ (infDist_le_hausdorffDist_of_mem hb hfin').trans_eq hausdorffDist_comm⟩

private lemma coarse_closedBall_hausdorffMeasure_lower
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K₀ : Set Y} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    {a b : Y} (ha : a ∈ K₀) (hb : b ∈ K₀) {S : ℕ → Set Y}
    (hS : ∀ k, (S k).Nonempty ∧ IsCompact (S k) ∧ IsConnected (S k))
    (htend : Tendsto (fun k ↦ hausdorffDist (S k) K₀) atTop (𝓝 0))
    {x : Y} (hx : x ∈ K₀) {r : ℝ} (hr0 : 0 < r) (hr_lt : r < dist a b / 2) :
    ∀ᶠ k in atTop, ENNReal.ofReal (r - hausdorffDist (S k) K₀) ≤ μH[1] (closedBall x r ∩ S k) := by
  obtain ⟨q, hqK₀, hqx⟩ : ∃ q ∈ K₀, dist a b / 2 ≤ dist q x := by
    by_cases hax : dist a b / 2 ≤ dist a x
    · exact ⟨a, ha, hax⟩
    · refine ⟨b, hb, ?_⟩; linarith [dist_triangle_right a b x]
  have hgap : 0 < min r (dist q x - r) := lt_min hr0 (by linarith)
  filter_upwards [htend.eventually (gt_mem_nhds hgap)] with k hk_lt
  set ε := hausdorffDist (S k) K₀
  have hε_lt_r : ε < r := hk_lt.trans_le (min_le_left _ _)
  have hε_lt_q : ε < dist q x - r := hk_lt.trans_le (min_le_right _ _)
  have hnear := (exists_dist_le_hausdorffDist_of_isCompact (hS k).1 (hS k).2.1 hK₀_ne hK₀_comp).2
  obtain ⟨xk, hxkS, hxk_dist⟩ := hnear x hx
  obtain ⟨yk, hykS, hyk_dist⟩ := hnear q hqK₀
  rw [dist_comm] at hxk_dist
  have hyk_gt : r < dist yk x := by linarith [dist_triangle q yk x]
  let g : Y → ℝ := fun z ↦ min r (dist z x)
  have hg_cont : Continuous g := continuous_const.min (continuous_id.dist continuous_const)
  have hg_conn : IsPreconnected (g '' S k) :=
    (hS k).2.2.isPreconnected.image g hg_cont.continuousOn
  have hgx : g xk = dist xk x := min_eq_right (hxk_dist.trans_lt hε_lt_r).le
  have hgy : g yk = r := min_eq_left hyk_gt.le
  have hIco_sub : Ico ε r ⊆ (fun z ↦ dist z x) '' (closedBall x r ∩ S k) := by
    intro t ht
    have ht_mem : t ∈ g '' S k :=
      hg_conn.Icc_subset (mem_image_of_mem g hxkS) (mem_image_of_mem g hykS)
        ⟨hgx ▸ hxk_dist.trans ht.1, hgy ▸ ht.2.le⟩
    obtain ⟨z, hzS, hgz⟩ := ht_mem
    have hzx_eq : dist z x = t := by
      by_contra hne
      have hmin : min r (dist z x) = r := min_eq_left (not_lt.mp fun hlt ↦ hne
        ((min_eq_right hlt.le).symm.trans hgz))
      linarith [ht.2, hgz.symm.trans hmin]
    exact ⟨z, ⟨mem_closedBall.mpr (hzx_eq.trans_le ht.2.le), hzS⟩, hzx_eq⟩
  have hlip := lipschitzWith_dist_to_pt x
  calc ENNReal.ofReal (r - ε)
      = μH[1] (Ico ε r) := by rw [hausdorffMeasure_real, Real.volume_Ico]
    _ ≤ μH[1] ((fun z ↦ dist z x) '' (closedBall x r ∩ S k)) := measure_mono hIco_sub
    _ ≤ (1 : ℝ≥0) ^ (1 : ℝ) * μH[1] (closedBall x r ∩ S k) :=
          hlip.hausdorffMeasure_image_le zero_le_one _
    _ = μH[1] (closedBall x r ∩ S k) := by simp

private lemma exists_clean_sphere_radius
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K₀ Cx : Set Y} {x : Y} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hbad : μH[1] ((closedBall x r ∩ K₀) \ Cx) < ENNReal.ofReal (η / 2 * r)) :
    ∃ r' ∈ Icc ((1 - 2 * η) * r) ((1 - η) * r), K₀ ∩ sphere x r' ⊆ Cx := by
  let dx : Y → ℝ := fun z ↦ dist z x
  have hdx_lip : LipschitzWith 1 dx := lipschitzWith_dist_to_pt x
  let B : Set ℝ := dx '' ((closedBall x r ∩ K₀) \ Cx)
  have hB_lt : volume B < volume (Icc ((1 - 2 * η) * r) ((1 - η) * r)) := by
    calc volume B = μH[1] B := by rw [hausdorffMeasure_real]
      _ ≤ (1 : ℝ≥0) ^ (1 : ℝ) * μH[1] ((closedBall x r ∩ K₀) \ Cx) :=
            hdx_lip.hausdorffMeasure_image_le zero_le_one _
      _ = μH[1] ((closedBall x r ∩ K₀) \ Cx) := by simp
      _ < ENNReal.ofReal (η / 2 * r) := hbad
      _ < ENNReal.ofReal (η * r) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
      _ = volume (Icc ((1 - 2 * η) * r) ((1 - η) * r)) := by
            rw [Real.volume_Icc]; congr 1; ring
  have hnot_sub : ¬ Icc ((1 - 2 * η) * r) ((1 - η) * r) ⊆ B :=
    fun hsub ↦ hB_lt.not_ge (measure_mono hsub)
  obtain ⟨r', hr'I, hr'B⟩ := not_subset.mp hnot_sub
  refine ⟨r', hr'I, fun w ⟨hwK₀, hw_sph⟩ ↦ ?_⟩
  by_contra hwC
  have hw_ball : w ∈ closedBall x r :=
    mem_closedBall.mpr ((mem_sphere.mp hw_sph).le.trans (hr'I.2.trans (by nlinarith)))
  exact hr'B ⟨w, ⟨⟨hw_ball, hwK₀⟩, hwC⟩, mem_sphere.mp hw_sph⟩

private lemma eventually_sphere_abs_gt_of_compactSpace
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {K₀ : Set Y} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    {S : ℕ → Set Y} (hS : ∀ k, (S k).Nonempty ∧ IsCompact (S k))
    (htend : Tendsto (fun k ↦ hausdorffDist (S k) K₀) atTop (𝓝 0))
    {u : Y → ℝ} (hu : Continuous u) {x : Y} {r' a₀ : ℝ}
    (hsph : ∀ w ∈ K₀ ∩ sphere x r', a₀ < |u w|) :
    ∀ᶠ k in atTop, ∀ z ∈ S k ∩ sphere x r', a₀ < |u z| := by
  let Bbad : Set Y := sphere x r' ∩ {z : Y | |u z| ≤ a₀}
  have hBbad_closed : IsClosed Bbad :=
    isClosed_sphere.inter (isClosed_le (continuous_abs.comp hu) continuous_const)
  rcases Bbad.eq_empty_or_nonempty with hemp | hne
  · refine Eventually.of_forall fun k z ⟨_, hz_sph⟩ ↦ not_le.mp fun hle ↦ ?_
    exact notMem_empty z (hemp ▸ ⟨hz_sph, hle⟩)
  · obtain ⟨z₀, hz₀B, hz₀_min⟩ :=
      hBbad_closed.isCompact.exists_isMinOn hne (continuous_infDist_pt K₀).continuousOn
    have hz₀_notMem : z₀ ∉ K₀ := fun hz₀K ↦ (hsph z₀ ⟨hz₀K, hz₀B.1⟩).not_ge hz₀B.2
    have hδ_pos : 0 < infDist z₀ K₀ :=
      (hK₀_comp.isClosed.notMem_iff_infDist_pos hK₀_ne).mp hz₀_notMem
    filter_upwards [htend.eventually (gt_mem_nhds hδ_pos)] with k hk z ⟨hzS, hz_sph⟩
    by_contra hle; push Not at hle
    have hzB : z ∈ Bbad := ⟨hz_sph, hle⟩
    have hfin : hausdorffEDist (S k) K₀ ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
      (hS k).1 hK₀_ne (hS k).2.isBounded hK₀_comp.isBounded
    have h1 : infDist z₀ K₀ ≤ infDist z K₀ := hz₀_min hzB
    have h2 : infDist z K₀ ≤ hausdorffDist (S k) K₀ := infDist_le_hausdorffDist_of_mem hzS hfin
    linarith

private lemma bilipschitzOn_real_image_volume_lower
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (hA_ne : A.Nonempty) {u : Y → ℝ} {c : ℝ} (hc : 0 < c)
    (hu_low : ∀ y ∈ A, ∀ z ∈ A, c * dist y z ≤ |u y - u z|) :
    ENNReal.ofReal c * μH[1] A ≤ volume (u '' A) := by
  let T := ↥(u '' A)
  have _ : Nonempty Y := hA_ne.nonempty
  let ψ : T → Y := fun t ↦ t.property.choose
  have hψ_mem : ∀ t : T, ψ t ∈ A := fun t ↦ t.property.choose_spec.1
  have hψ_eq : ∀ t : T, u (ψ t) = t.val := fun t ↦ t.property.choose_spec.2
  have hinj : InjOn u A := fun y hy z hz hyz ↦ dist_le_zero.mp <| by
    have h := hu_low y hy z hz; rw [hyz, sub_self, abs_zero] at h
    exact nonpos_of_mul_nonpos_right h hc
  have hψ_surj : ψ '' univ = A := by
    ext w; simp only [mem_image, mem_univ, true_and]
    refine ⟨by rintro ⟨t, rfl⟩; exact hψ_mem t, fun hw ↦ ?_⟩
    let t : T := ⟨u w, ⟨w, hw, rfl⟩⟩
    exact ⟨t, hinj (hψ_mem t) hw (hψ_eq t)⟩
  have hψ_lip : LipschitzWith (Real.toNNReal c⁻¹) ψ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le), Subtype.dist_eq, Real.dist_eq,
      ← hψ_eq s, ← hψ_eq t]
    exact (le_inv_mul_iff₀ hc).mpr (hu_low (ψ s) (hψ_mem s) (ψ t) (hψ_mem t))
  have himg : μH[1] A ≤ ENNReal.ofReal c⁻¹ * volume (u '' A) := by
    calc μH[1] A = μH[1] (ψ '' univ) := by rw [hψ_surj]
      _ ≤ (Real.toNNReal c⁻¹ : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (univ : Set T) :=
            hψ_lip.hausdorffMeasure_image_le zero_le_one univ
      _ = ENNReal.ofReal c⁻¹ * μH[1] (u '' A) := by
            rw [ENNReal.rpow_one,
              ← isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_one) (univ : Set T),
              image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
            rfl
      _ = ENNReal.ofReal c⁻¹ * volume (u '' A) := by rw [hausdorffMeasure_real]
  calc ENNReal.ofReal c * μH[1] A
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * volume (u '' A)) := by gcongr
    _ = volume (u '' A) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
            ENNReal.ofReal_one, one_mul]

private lemma image_volume_lower_of_ray_dichotomy
    {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {B' Cs : Set Y} {r η ε : ℝ}
    (hr0 : 0 < r) (hη0 : 0 < η) (hη_small : η < 1 / 25) (hε_nn : 0 ≤ ε) (hε_ηr : ε < η * r)
    (hu_dist : ∀ y z : Y, |u y - u z| ≤ (1 + η) * dist y z)
    (hray : ∀ z ∈ B',
      Icc (-((1 - 4 * η) * r)) (u z) ⊆ u '' B' ∨ Icc (u z) ((1 - 4 * η) * r) ⊆ u '' B')
    (huCs_vol : ENNReal.ofReal (2 * (1 - 5 * η) * r) ≤ volume (u '' Cs))
    (huCs_sub : u '' Cs ⊆ Icc (-(1 + η) * r) ((1 + η) * r))
    (hprox : ∀ w ∈ Cs, ∃ z ∈ B', dist z w ≤ ε) :
    ENNReal.ofReal (2 * (1 - 12 * η) * r) ≤ volume (u '' B') := by
  let a₀ : ℝ := (1 - 4 * η) * r
  let Gap : Set ℝ := Icc (-a₀) a₀ \ (u '' B')
  have hGap_width : ∀ t₁ ∈ Gap, ∀ t₂ ∈ Gap, t₂ - t₁ ≤ 15 * η * r := by
    intro t₁ ht₁ t₂ ht₂
    let δk : ℝ := (1 + η) * ε
    have h2δk : 2 * δk ≤ 3 * η * r := by change 2 * ((1 + η) * ε) ≤ 3 * η * r; nlinarith
    by_cases hle : t₂ - t₁ ≤ 2 * δk
    · linarith
    push Not at hle
    let J : Set ℝ := Ioo (t₁ + δk) (t₂ - δk)
    have ht₁_lo : -((1 - 4 * η) * r) ≤ t₁ := ht₁.1.1
    have ht₂_hi : t₂ ≤ (1 - 4 * η) * r := ht₂.1.2
    have hδk_nn : 0 ≤ δk := mul_nonneg (by linarith) hε_nn
    have hJ_sub : J ⊆ Icc (-(1 + η) * r) ((1 + η) * r) := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdisj : Disjoint (u '' Cs) J := disjoint_left.mpr <| by
      rintro _ ⟨w, hwCs, rfl⟩ hwJ
      obtain ⟨z, hzB', hzw⟩ := hprox w hwCs
      have huz_close : |u z - u w| ≤ δk :=
        (hu_dist z w).trans (mul_le_mul_of_nonneg_left hzw (by linarith))
      have huz_btwn : t₁ ≤ u z ∧ u z ≤ t₂ :=
        ⟨by linarith [hwJ.1, (abs_le.mp huz_close).1],
         by linarith [hwJ.2, (abs_le.mp huz_close).2]⟩
      rcases hray z hzB' with hleft | hright
      · exact ht₁.2 (hleft ⟨ht₁_lo, huz_btwn.1⟩)
      · exact ht₂.2 (hright ⟨huz_btwn.2, ht₂_hi⟩)
    have hCs_compl : u '' Cs ⊆ Icc (-(1 + η) * r) ((1 + η) * r) \ J :=
      subset_sdiff.mpr ⟨huCs_sub, hdisj⟩
    have hvol_sum : volume (u '' Cs) + volume J ≤ ENNReal.ofReal (2 * (1 + η) * r) := by
      calc volume (u '' Cs) + volume J
          ≤ volume (Icc (-(1 + η) * r) ((1 + η) * r) \ J) + volume J := by gcongr
        _ = volume ((Icc (-(1 + η) * r) ((1 + η) * r) \ J) ∪ J) :=
            (measure_union disjoint_sdiff_left isOpen_Ioo.measurableSet).symm
        _ = volume (Icc (-(1 + η) * r) ((1 + η) * r)) := by rw [sdiff_union_of_subset hJ_sub]
        _ = ENNReal.ofReal (2 * (1 + η) * r) := by rw [Real.volume_Icc]; congr 1; ring
    have hvol_J : volume J = ENNReal.ofReal ((t₂ - t₁) - 2 * δk) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hreal : 2 * (1 - 5 * η) * r + ((t₂ - t₁) - 2 * δk) ≤ 2 * (1 + η) * r := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_add (by nlinarith) (by linarith), ← hvol_J]
      exact (add_le_add huCs_vol le_rfl).trans hvol_sum
    linarith
  have hGap_vol : volume Gap ≤ ENNReal.ofReal (15 * η * r) := by
    rcases Gap.eq_empty_or_nonempty with hemp | hGap_ne
    · simp [hemp]
    · have hbddB : BddBelow Gap := ⟨-a₀, fun _ ht ↦ ht.1.1⟩
      have hbddA : BddAbove Gap := ⟨a₀, fun _ ht ↦ ht.1.2⟩
      have hsSup_le : ∀ t₁ ∈ Gap, sSup Gap - 15 * η * r ≤ t₁ := fun t₁ ht₁ ↦ by
        have : sSup Gap ≤ t₁ + 15 * η * r := csSup_le hGap_ne fun t₂ ht₂ ↦ by
          linarith [hGap_width t₁ ht₁ t₂ ht₂]
        linarith
      have hdiff_le : sSup Gap - sInf Gap ≤ 15 * η * r := by linarith [le_csInf hGap_ne hsSup_le]
      have hsub_Icc : Gap ⊆ Icc (sInf Gap) (sSup Gap) :=
        fun t ht ↦ ⟨csInf_le hbddB ht, le_csSup hbddA ht⟩
      calc volume Gap ≤ volume (Icc (sInf Gap) (sSup Gap)) := measure_mono hsub_Icc
        _ = ENNReal.ofReal (sSup Gap - sInf Gap) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (15 * η * r) := ENNReal.ofReal_le_ofReal hdiff_le
  have hcov_Icc : Icc (-a₀) a₀ ⊆ (u '' B') ∪ Gap := fun t ht ↦ by
    by_cases htm : t ∈ u '' B' <;> [exact Or.inl htm; exact Or.inr ⟨ht, htm⟩]
  have hsum : ENNReal.ofReal (2 * (1 - 4 * η) * r) ≤ volume (u '' B') + volume Gap := by
    calc ENNReal.ofReal (2 * (1 - 4 * η) * r)
        = volume (Icc (-a₀) a₀) := by rw [Real.volume_Icc]; dsimp [a₀]; congr 1; ring
      _ ≤ volume ((u '' B') ∪ Gap) := measure_mono hcov_Icc
      _ ≤ volume (u '' B') + volume Gap := measure_union_le _ _
  have hsum' : ENNReal.ofReal (2 * (1 - 12 * η) * r) + ENNReal.ofReal (15 * η * r) ≤
      volume (u '' B') + ENNReal.ofReal (15 * η * r) := by
    calc ENNReal.ofReal (2 * (1 - 12 * η) * r) + ENNReal.ofReal (15 * η * r)
        = ENNReal.ofReal ((2 - 9 * η) * r) := by
            rw [← ENNReal.ofReal_add (by nlinarith) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (2 * (1 - 4 * η) * r) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ volume (u '' B') + volume Gap := hsum
      _ ≤ volume (u '' B') + ENNReal.ofReal (15 * η * r) := by gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum'

private lemma sharp_closedBall_hausdorffMeasure_lower
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K₀ Cx : Set Y} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    {a b : Y} (ha : a ∈ K₀) (hb : b ∈ K₀) (hCx_sub : Cx ⊆ K₀)
    {S : ℕ → Set Y} (hS : ∀ k, (S k).Nonempty ∧ IsCompact (S k) ∧ IsConnected (S k))
    (htend : Tendsto (fun k ↦ hausdorffDist (S k) K₀) atTop (𝓝 0))
    {x : Y} (hxC : x ∈ Cx)
    {Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin 1))} {gx : Y → EuclideanSpace ℝ (Fin 1)}
    (hgx0 : gx x = 0) {r η : ℝ} (hr0 : 0 < r) (hr_lt : r < dist a b / 2)
    (hη0 : 0 < η) (hη_small : η < 1 / 25)
    (happr : ∀ y ∈ Cx ∩ closedBall x r, ∀ z ∈ Cx ∩ closedBall x r,
      y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ η)
    (hdensC : ENNReal.ofReal (2 * (1 - 4 * η) * r) ≤ μH[1] (closedBall x ((1 - 3 * η) * r) ∩ Cx))
    (hdens0 : μH[1] ((closedBall x r ∩ K₀) \ Cx) < ENNReal.ofReal (η / 2 * r)) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal ((1 - 12 * η) / (1 + η)) * ENNReal.ofReal (2 * r) ≤
        μH[1] (closedBall x r ∩ S k) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f₀ : Y → ℝ := fun y ↦ Nx e₀ * (gx y) 0
  have hf₀_diff : ∀ y z : Y, |f₀ y - f₀ z| = Nx (gx y - gx z) := fun y z ↦ by
    have hv : gx y - gx z = ((gx y - gx z) 0) • e₀ := by ext i; fin_cases i; simp [e₀]
    calc |f₀ y - f₀ z| = |Nx e₀ * ((gx y - gx z) 0)| := by simp [f₀, mul_sub]
      _ = |Nx e₀| * |(gx y - gx z) 0| := abs_mul _ _
      _ = ‖(gx y - gx z) 0‖ * Nx e₀ := by
            rw [abs_of_nonneg (apply_nonneg Nx e₀), Real.norm_eq_abs, mul_comm]
      _ = Nx (gx y - gx z) := by conv_rhs => rw [hv, map_smul_eq_mul]
  let Ar : Set Y := Cx ∩ closedBall x r
  have hxAr : x ∈ Ar := ⟨hxC, mem_closedBall_self hr0.le⟩
  have hf₀_bds : ∀ y ∈ Ar, ∀ z ∈ Ar,
      (1 - η) * dist y z ≤ |f₀ y - f₀ z| ∧ |f₀ y - f₀ z| ≤ (1 + η) * dist y z := by
    intro y hy z hz; rw [hf₀_diff]
    rcases eq_or_ne y z with rfl | hyz
    · simp
    · have hd : 0 < dist y z := dist_pos.mpr hyz
      have h := abs_le.mp (happr y hy z hz hyz)
      exact ⟨(le_div_iff₀ hd).mp (by linarith [h.2]), (div_le_iff₀ hd).mp (by linarith [h.1])⟩
  have hf₀_lip : LipschitzOnWith (Real.toNNReal (1 + η)) f₀ Ar :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.coe_toNNReal (1 + η) (by positivity), Real.dist_eq]
      exact (hf₀_bds y hy z hz).2
  obtain ⟨u, hu_lip, hu_eq⟩ := hf₀_lip.extend_real
  have hux : u x = 0 := by rw [← hu_eq hxAr]; simp [f₀, hgx0]
  have hu_dist : ∀ y z : Y, |u y - u z| ≤ (1 + η) * dist y z := fun y z ↦ by
    simpa [Real.dist_eq, Real.coe_toNNReal (1 + η) (by positivity)] using hu_lip.dist_le_mul y z
  obtain ⟨r', hr'I, hr'_clean⟩ := exists_clean_sphere_radius hr0 hη0 hdens0
  have hsph_K₀ : ∀ w ∈ K₀ ∩ sphere x r', (1 - 4 * η) * r < |u w| := fun w ⟨hwK₀, hw_sph⟩ ↦ by
    have hwAr : w ∈ Ar := ⟨hr'_clean ⟨hwK₀, hw_sph⟩,
      mem_closedBall.mpr ((mem_sphere.mp hw_sph).le.trans (hr'I.2.trans (by nlinarith)))⟩
    have hlow := (hf₀_bds w hwAr x hxAr).1
    rw [hu_eq hwAr, hu_eq hxAr, hux, sub_zero, mem_sphere.mp hw_sph] at hlow
    have h1 : (1 - η) * (1 - 2 * η) * r ≤ |u w| := by
      have := (mul_le_mul_of_nonneg_left hr'I.1 (by linarith)).trans hlow
      linarith
    have hlt : 1 - 4 * η < (1 - η) * (1 - 2 * η) := by nlinarith
    exact (mul_lt_mul_of_pos_right hlt hr0).trans_le h1
  obtain ⟨q, hqK₀, hqx⟩ : ∃ q ∈ K₀, dist a b / 2 ≤ dist q x := by
    by_cases hax : dist a b / 2 ≤ dist a x
    · exact ⟨a, ha, hax⟩
    · refine ⟨b, hb, ?_⟩; linarith [dist_triangle_right a b x]
  let Cs : Set Y := closedBall x ((1 - 3 * η) * r) ∩ Cx
  have hxCs : x ∈ Cs := ⟨mem_closedBall_self (by nlinarith), hxC⟩
  have hCs_sub_Ar : Cs ⊆ Ar := fun w ⟨hw1, hw2⟩ ↦
    ⟨hw2, mem_closedBall.mpr ((mem_closedBall.mp hw1).trans (by nlinarith))⟩
  have huCs_vol : ENNReal.ofReal (2 * (1 - 5 * η) * r) ≤ volume (u '' Cs) := by
    have h1 := bilipschitzOn_real_image_volume_lower ⟨x, hxCs⟩ (u := u) (c := 1 - η) (by linarith)
      fun y hy z hz ↦ by
        rw [← hu_eq (hCs_sub_Ar hy), ← hu_eq (hCs_sub_Ar hz)]
        exact (hf₀_bds y (hCs_sub_Ar hy) z (hCs_sub_Ar hz)).1
    have hcoef : 2 * (1 - 5 * η) ≤ (1 - η) * (2 * (1 - 4 * η)) := by nlinarith
    have hmul : 2 * (1 - 5 * η) * r ≤ (1 - η) * (2 * (1 - 4 * η) * r) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hr0.le
    calc ENNReal.ofReal (2 * (1 - 5 * η) * r)
        ≤ ENNReal.ofReal ((1 - η) * (2 * (1 - 4 * η) * r)) := ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 * (1 - 4 * η) * r) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 - η) * μH[1] Cs := by gcongr
      _ ≤ volume (u '' Cs) := h1
  have huCs_sub : u '' Cs ⊆ Icc (-(1 + η) * r) ((1 + η) * r) := by
    rintro _ ⟨w, ⟨hwB, _⟩, rfl⟩
    have hw_le : |u w| ≤ (1 + η) * r := by
      have h := hu_dist w x; rw [hux, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        ((mem_closedBall.mp hwB).trans (by nlinarith)) (by positivity))
    exact ⟨by linarith [(abs_le.mp hw_le).1], (abs_le.mp hw_le).2⟩
  have hev_sph := eventually_sphere_abs_gt_of_compactSpace hK₀_ne hK₀_comp
    (fun k ↦ ⟨(hS k).1, (hS k).2.1⟩) htend hu_lip.continuous hsph_K₀
  have hpos_out : 0 < min (η * r) (dist q x - r) := lt_min (by positivity) (by linarith)
  have hr'_le_r : r' ≤ r := hr'I.2.trans (by nlinarith)
  filter_upwards [hev_sph, htend.eventually (gt_mem_nhds hpos_out)] with k hk_sph hk_dist
  set ε := hausdorffDist (S k) K₀
  have hnear := (exists_dist_le_hausdorffDist_of_isCompact (hS k).1 (hS k).2.1 hK₀_ne hK₀_comp).2
  obtain ⟨yk, hykS, hyk_dist⟩ := hnear q hqK₀
  have hout_r' : (S k \ closedBall x r').Nonempty := ⟨yk, hykS, fun hyB ↦ by
    have hε_lt : hausdorffDist (S k) K₀ < dist q x - r := hk_dist.trans_le (min_le_right _ _)
    linarith [mem_closedBall.mp hyB, dist_triangle q yk x, hyk_dist, hε_lt, hr'_le_r]⟩
  let B' : Set Y := S k ∩ closedBall x r'
  have hray : ∀ z ∈ B',
      Icc (-((1 - 4 * η) * r)) (u z) ⊆ u '' B' ∨ Icc (u z) ((1 - 4 * η) * r) ⊆ u '' B' := by
    intro z hz
    obtain ⟨p, hpM, hp_sph⟩ :=
      (hS k).2.2.nonempty_connectedComponentIn_inter_sphere (hS k).2.1 hout_r' hz
    have hp_gt := hk_sph p ⟨(connectedComponentIn_subset _ _ hpM).1, hp_sph⟩
    have hM_conn : IsPreconnected (u '' connectedComponentIn B' z) :=
      isPreconnected_connectedComponentIn.image u hu_lip.continuous.continuousOn
    have hM_sub : u '' connectedComponentIn B' z ⊆ u '' B' :=
      image_mono (connectedComponentIn_subset _ _)
    have huzM := mem_image_of_mem u (mem_connectedComponentIn hz)
    have hupM := mem_image_of_mem u hpM
    rcases lt_abs.mp hp_gt with hpos | hneg
    · exact Or.inr fun t ht ↦ hM_sub (hM_conn.Icc_subset huzM hupM ⟨ht.1, ht.2.trans hpos.le⟩)
    · refine Or.inl fun t ht ↦ hM_sub (hM_conn.Icc_subset hupM huzM ⟨?_, ht.2⟩); linarith [ht.1]
  have hprox : ∀ w ∈ Cs, ∃ z ∈ B', dist z w ≤ ε := fun w hwCs ↦ by
    obtain ⟨z, hzS, hzw⟩ := hnear w (hCx_sub hwCs.2)
    rw [dist_comm] at hzw
    refine ⟨z, ⟨hzS, mem_closedBall.mpr ?_⟩, hzw⟩
    calc dist z x ≤ dist z w + dist w x := dist_triangle z w x
      _ ≤ ε + (1 - 3 * η) * r := add_le_add hzw (mem_closedBall.mp hwCs.1)
      _ ≤ (1 - 2 * η) * r := by linarith [hk_dist.trans_le (min_le_left _ _)]
      _ ≤ r' := hr'I.1
  have huB'_vol := image_volume_lower_of_ray_dichotomy hr0 hη0 hη_small hausdorffDist_nonneg
    (hk_dist.trans_le (min_le_left _ _)) hu_dist hray huCs_vol huCs_sub hprox
  have huB'_upper : volume (u '' B') ≤ ENNReal.ofReal (1 + η) * μH[1] (closedBall x r ∩ S k) := by
    have hB'_sub : B' ⊆ closedBall x r ∩ S k := fun z ⟨hzS, hzB⟩ ↦
      ⟨mem_closedBall.mpr ((mem_closedBall.mp hzB).trans hr'_le_r), hzS⟩
    calc volume (u '' B') = μH[1] (u '' B') := by rw [hausdorffMeasure_real]
      _ ≤ (Real.toNNReal (1 + η) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] B' :=
            hu_lip.hausdorffMeasure_image_le zero_le_one B'
      _ = ENNReal.ofReal (1 + η) * μH[1] B' := by rw [ENNReal.rpow_one]; rfl
      _ ≤ ENNReal.ofReal (1 + η) * μH[1] (closedBall x r ∩ S k) := by gcongr
  have hdiv : ENNReal.ofReal ((1 - 12 * η) / (1 + η)) * ENNReal.ofReal (2 * r) =
      ENNReal.ofReal (2 * (1 - 12 * η) * r) / ENNReal.ofReal (1 + η) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)),
      ← ENNReal.ofReal_div_of_pos (by linarith)]
    congr 1; field_simp
  rw [hdiv]
  exact ENNReal.div_le_of_le_mul' (huB'_vol.trans huB'_upper)

private lemma exists_frequently_sharp_ball
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K₀ Cx : Set Y} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    {a b : Y} (ha : a ∈ K₀) (hb : b ∈ K₀) (hd_pos : 0 < dist a b)
    (hCx_cl : IsClosed Cx) (hCx_sub : Cx ⊆ K₀)
    {S : ℕ → Set Y} (hS : ∀ k, (S k).Nonempty ∧ IsCompact (S k) ∧ IsConnected (S k))
    (htend : Tendsto (fun k ↦ hausdorffDist (S k) K₀) atTop (𝓝 0))
    {x : Y} {Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin 1))} {gx : Y → EuclideanSpace ℝ (Fin 1)}
    (hgx0 : gx x = 0)
    (hdensC : Tendsto (fun r ↦ μH[(1 : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ 1)
      (𝓝[>] 0) (𝓝 1))
    (hdens0 : Tendsto (fun r ↦ μH[(1 : ℝ)] ((closedBall x r ∩ K₀) \ Cx) /
      (2 * ENNReal.ofReal r) ^ 1) (𝓝[>] 0) (𝓝 0))
    (happr : ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
      y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε)
    {η : ℝ} (hη0 : 0 < η) (hη_small : η < 1 / 25) :
    ∃ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      ENNReal.ofReal ((1 - 12 * η) / (1 + η)) * ENNReal.ofReal (2 * r) ≤
        μH[1] (closedBall x r ∩ S k) := by
  obtain ⟨r₀, hr₀, happr_r₀⟩ := happr η hη0
  have hxC : x ∈ Cx := by
    by_contra hx_notC
    obtain ⟨δ, hδ, hball_disj⟩ := Metric.mem_nhds_iff.mp (hCx_cl.isOpen_compl.mem_nhds hx_notC)
    have hzero : (fun _ : ℝ ↦ (0 : ℝ≥0∞)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun r ↦ μH[(1 : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ 1 := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r ⟨_, hr_lt⟩
      have hemp : closedBall x r ∩ Cx = ∅ := eq_empty_iff_forall_notMem.mpr fun w ⟨hwB, hwC⟩ ↦
        hball_disj (mem_ball.mpr ((mem_closedBall.mp hwB).trans_lt (by linarith))) hwC
      simp [hemp]
    exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' hzero) hdensC)
  have hscale_tend : Tendsto (fun r : ℝ ↦ (1 - 3 * η) * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
        mem_of_superset self_mem_nhdsWithin fun r hr ↦ mul_pos (by linarith) hr⟩
    simpa using (tendsto_const_nhds (x := 1 - 3 * η)).mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _)
  have hC_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - η) <
        μH[(1 : ℝ)] (closedBall x ((1 - 3 * η) * r) ∩ Cx) /
          (2 * ENNReal.ofReal ((1 - 3 * η) * r)) ^ 1 :=
    (hdensC.comp hscale_tend).eventually (lt_mem_nhds (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)))
  have h0_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μH[(1 : ℝ)] ((closedBall x r ∩ K₀) \ Cx) / (2 * ENNReal.ofReal r) ^ 1 <
        ENNReal.ofReal (η / 4) :=
    hdens0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ (half_pos hd_pos)), hC_ev, h0_ev]
    with r ⟨hr0, hr_min⟩ hrC hr0_bad
  have hr_le_r₀ : r ≤ r₀ := hr_min.le.trans (min_le_left _ _)
  have hr_lt_d : r < dist a b / 2 := hr_min.trans_le (min_le_right _ _)
  have hdensC_r :
      ENNReal.ofReal (2 * (1 - 4 * η) * r) ≤ μH[1] (closedBall x ((1 - 3 * η) * r) ∩ Cx) := by
    have hden_pos : 2 * ENNReal.ofReal ((1 - 3 * η) * r) ≠ 0 :=
      mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr (by nlinarith)).ne'
    have hden_top : 2 * ENNReal.ofReal ((1 - 3 * η) * r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    rw [pow_one, ENNReal.lt_div_iff_mul_lt (Or.inl hden_pos) (Or.inl hden_top)] at hrC
    have hcoef_C : 2 * (1 - 4 * η) ≤ (1 - η) * (2 * (1 - 3 * η)) := by nlinarith
    calc ENNReal.ofReal (2 * (1 - 4 * η) * r)
        ≤ ENNReal.ofReal ((1 - η) * (2 * ((1 - 3 * η) * r))) :=
          ENNReal.ofReal_le_ofReal (by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef_C hr0.le)
      _ = ENNReal.ofReal (1 - η) * (2 * ENNReal.ofReal ((1 - 3 * η) * r)) := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
      _ ≤ μH[1] (closedBall x ((1 - 3 * η) * r) ∩ Cx) := hrC.le
  have hdens0_r : μH[1] ((closedBall x r ∩ K₀) \ Cx) < ENNReal.ofReal (η / 2 * r) := by
    have hden_pos : 2 * ENNReal.ofReal r ≠ 0 :=
      mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr hr0).ne'
    have hden_top : 2 * ENNReal.ofReal r ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    rw [pow_one, ENNReal.div_lt_iff (Or.inl hden_pos) (Or.inl hden_top)] at hr0_bad
    refine hr0_bad.trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have happr_r : ∀ y ∈ Cx ∩ closedBall x r, ∀ z ∈ Cx ∩ closedBall x r,
      y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ η := fun y hy z hz ↦
    happr_r₀ y ⟨hy.1, closedBall_subset_closedBall hr_le_r₀ hy.2⟩
      z ⟨hz.1, closedBall_subset_closedBall hr_le_r₀ hz.2⟩
  exact sharp_closedBall_hausdorffMeasure_lower hK₀_ne hK₀_comp ha hb hCx_sub hS htend hxC hgx0 hr0
    hr_lt_d hη0 hη_small happr_r hdensC_r hdens0_r

private lemma hausdorffMeasure_le_of_tendsto_hausdorffDist_compactSpace
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K₀ : Set Y} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀) (hK₀_conn : IsConnected K₀)
    {S : ℕ → Set Y} (hS : ∀ k, (S k).Nonempty ∧ IsCompact (S k) ∧ IsConnected (S k))
    (hS_fin : ∀ k, μH[1] (S k) ≠ ⊤) {M : ℝ≥0}
    (hM_tend : Tendsto (fun k ↦ (μH[1] (S k)).toNNReal) atTop (𝓝 M))
    (htend : Tendsto (fun k ↦ hausdorffDist (S k) K₀) atTop (𝓝 0)) :
    μH[1] K₀ ≤ (M : ℝ≥0∞) := by
  have := Measure.nullSingletonClass_hausdorff Y one_pos
  by_cases hsub : K₀.Subsingleton
  · obtain ⟨x₀, hx₀⟩ := hK₀_ne
    have hK₀_eq : K₀ = {x₀} :=
      Subset.antisymm (fun x hx ↦ hsub hx hx₀) (singleton_subset_iff.mpr hx₀)
    simp [hK₀_eq]
  obtain ⟨a, ha, b, hb, hab⟩ := not_subsingleton_iff.mp hsub
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  let μs : ℕ → FiniteMeasure Y := fun k ↦
    ⟨μH[1].restrict (S k), ⟨by rw [restrict_apply_univ]; exact (hS_fin k).lt_top⟩⟩
  have hμs_mass : ∀ k, (μs k).mass = (μH[1] (S k)).toNNReal := fun k ↦ by
    simp [FiniteMeasure.mass, μs]
  have hμs_ball : ∀ (k : ℕ) (x : Y) (r : ℝ),
      (μs k : Measure Y) (closedBall x r) = μH[1] (closedBall x r ∩ S k) := fun _ _ _ ↦
    Measure.restrict_apply measurableSet_closedBall
  let ℱ : Ultrafilter ℕ := Ultrafilter.of atTop
  have hℱ_le : (ℱ : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmass_bdd : {k : ℕ | (μs k).mass ≤ M + 1} ∈ (ℱ : Filter ℕ) :=
    hℱ_le ((hM_tend.eventually (gt_mem_nhds (lt_add_one M))).mono fun k hk ↦ by
      rw [hμs_mass]; exact hk.le)
  obtain ⟨μ, -, hμ_lim⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Y (M + 1)) (ℱ.map μs) hmass_bdd
  have hμ_tend : Tendsto μs (ℱ : Filter ℕ) (𝓝 μ) := hμ_lim
  have hμ_mass : μ.mass = M := tendsto_nhds_unique hμ_tend.mass
    ((by simpa only [hμs_mass] using hM_tend : Tendsto (fun k ↦ (μs k).mass) atTop (𝓝 M)).mono_left
      hℱ_le)
  have hμ_univ : (μ : Measure Y) univ = (M : ℝ≥0∞) := by
    rw [← FiniteMeasure.ennreal_mass, hμ_mass]
  have hport : ∀ (x : Y) (r : ℝ) (c : ℕ → ℝ≥0∞) (c₀ : ℝ≥0∞),
      Tendsto c atTop (𝓝 c₀) →
      (∀ᶠ k in atTop, c k ≤ μH[1] (closedBall x r ∩ S k)) →
      c₀ ≤ (μ : Measure Y) (closedBall x r) := by
    intro x r c c₀ hc_tend hc_le
    calc c₀ = limsup c (ℱ : Filter ℕ) := (hc_tend.mono_left hℱ_le).limsup_eq.symm
      _ ≤ limsup (fun k ↦ (μs k : Measure Y) (closedBall x r)) (ℱ : Filter ℕ) :=
            limsup_le_limsup (hℱ_le (hc_le.mono fun k hk ↦ by rwa [hμs_ball]))
      _ ≤ (μ : Measure Y) (closedBall x r) :=
            FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ_tend isClosed_closedBall
  have hK₀_fin : μH[1] K₀ ≠ ⊤ := by
    have hcoarse : ∀ x ∈ K₀, ∃ᶠ r in 𝓝[>] 0,
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ (1 : ℝ) ≤ (μ : Measure Y) (closedBall x r) := by
      intro x hx
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hd_pos)] with r ⟨hr0, hr_lt⟩
      have h1 : ENNReal.ofReal r ≤ (μ : Measure Y) (closedBall x r) :=
        hport x r (fun k ↦ ENNReal.ofReal (r - hausdorffDist (S k) K₀)) (ENNReal.ofReal r)
          (by simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub htend))
          (coarse_closedBall_hausdorffMeasure_lower hK₀_ne hK₀_comp ha hb hS htend hx hr0 hr_lt)
      have h12 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
        rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
      calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ (1 : ℝ)
          = ENNReal.ofReal r := by
              rw [ENNReal.rpow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
                ← mul_assoc, h12, one_mul]
        _ ≤ (μ : Measure Y) (closedBall x r) := h1
    have hhalf_le : (1 / 2 : ℝ≥0∞) * μH[1] K₀ ≤ (M : ℝ≥0∞) := by
      simpa [hμ_univ] using Measure.mul_hausdorffMeasure_le_measure_of_isOpen (μ : Measure Y)
        isOpen_univ (subset_univ K₀) hcoarse
    intro htop
    rw [htop, ENNReal.mul_top (by simp)] at hhalf_le
    exact ENNReal.coe_ne_top (top_unique hhalf_le)
  have hrect : TauCeti.CountablyRectifiable 1 K₀ :=
    countablyRectifiable_one_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
      hK₀_comp hK₀_conn hK₀_fin
  have hae := hrect.ae_exists_closed_norm_approx_and_density
    (by simpa only [Nat.cast_one] using hK₀_comp.isClosed.measurableSet.nullMeasurableSet)
    (by simpa only [Nat.cast_one] using hK₀_fin)
  have hae_null := ae_iff.mp hae
  rw [Nat.cast_one] at hae_null
  let GoodProp (x : Y) : Prop :=
    ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin 1))) (gx : Y → EuclideanSpace ℝ (Fin 1))
      (Cx : Set Y), (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧
      IsClosed Cx ∧ TotallyBounded Cx ∧ Cx ⊆ K₀ ∧
      Tendsto (fun r ↦ μH[(1 : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ 1)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r ↦ μH[(1 : ℝ)] ((closedBall x r ∩ K₀) \ Cx) / (2 * ENNReal.ofReal r) ^ 1)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ μH[(1 : ℝ)] (closedBall x r ∩ K₀) / (2 * ENNReal.ofReal r) ^ 1)
        (𝓝[>] 0) (𝓝 1) ∧
      ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
        y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε
  let G : Set Y := {x ∈ K₀ | GoodProp x}
  have hK₀_eq_G : μH[1] K₀ = μH[1] G := by
    have hnull : μH[1] (K₀ \ G) = 0 := by
      refine measure_mono_null ?_ hae_null
      rintro x ⟨hxK, hxG⟩ h
      exact hxG ⟨hxK, h hxK⟩
    exact le_antisymm
      ((measure_mono (fun x hx ↦ by
        by_cases hxG : x ∈ G <;> [exact Or.inl hxG; exact Or.inr ⟨hx, hxG⟩] :
          K₀ ⊆ G ∪ (K₀ \ G))).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
      (measure_mono fun _ hx ↦ hx.1)
  have hsharp_η : ∀ {η : ℝ}, 0 < η → η < 1 / 25 →
      ENNReal.ofReal ((1 - 12 * η) / (1 + η)) * μH[1] K₀ ≤ (M : ℝ≥0∞) := by
    intro η hη0 hη_small
    rw [hK₀_eq_G]
    suffices h : ENNReal.ofReal ((1 - 12 * η) / (1 + η)) * μH[1] G ≤ (μ : Measure Y) univ by
      rwa [hμ_univ] at h
    refine Measure.mul_hausdorffMeasure_le_measure_of_isOpen (μ : Measure Y)
      isOpen_univ (subset_univ G) fun x ⟨_, Nx, gx, Cx, _, hgx0, hCx_cl, _, hCx_sub,
        hdensC, hdens0, _, happr⟩ ↦ ?_
    refine (exists_frequently_sharp_ball hK₀_ne hK₀_comp ha hb hd_pos hCx_cl hCx_sub hS htend hgx0
      hdensC hdens0 happr hη0 hη_small).mono fun r hr_ev ↦ ?_
    rw [ENNReal.rpow_one]
    exact hport x r _ _ tendsto_const_nhds hr_ev
  let ηseq : ℕ → ℝ := fun m ↦ 1 / (26 * ((m : ℝ) + 1))
  have hη_tend : Tendsto ηseq atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 26 : ℝ)
    simpa [ηseq, div_eq_mul_inv, mul_comm, mul_left_comm] using this
  have hcoef_tend :
      Tendsto (fun m ↦ ENNReal.ofReal ((1 - 12 * ηseq m) / (1 + ηseq m)) * μH[1] K₀)
        atTop (𝓝 (μH[1] K₀)) := by
    have hreal : Tendsto (fun m ↦ (1 - 12 * ηseq m) / (1 + ηseq m)) atTop (𝓝 1) := by
      have hdiv := Filter.Tendsto.div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hη_tend.const_mul 12))
        ((tendsto_const_nhds (x := (1 : ℝ))).add hη_tend) (by norm_num)
      simpa [Pi.div_def] using hdiv
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hreal) (Or.inr hK₀_fin)
  exact le_of_tendsto hcoef_tend (Eventually.of_forall fun m ↦
    hsharp_η (by dsimp [ηseq]; positivity) (by
      dsimp [ηseq]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))

private lemma hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist_nat
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : ℕ → Set X} {K₀ : Set X}
    (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀) (hK₀_conn : IsConnected K₀)
    (hK : ∀ᶠ n in atTop, (K n).Nonempty ∧ IsCompact (K n) ∧ IsConnected (K n))
    (htend : Tendsto (fun n ↦ hausdorffDist (K n) K₀) atTop (𝓝 0)) :
    μH[1] K₀ ≤ liminf (fun n ↦ μH[1] (K n)) atTop := by
  set L := liminf (fun n ↦ μH[1] (K n)) atTop
  rcases eq_or_ne L ⊤ with htop | hL_fin
  · rw [htop]; exact le_top
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let ε : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (δ k)
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
      ((K n).Nonempty ∧ IsCompact (K n) ∧ IsConnected (K n)) ∧
        L - ε k ≤ μH[1] (K n) ∧ μH[1] (K n) < L + ε k := by
    intro k
    have hε_pos : 0 < ε k := ENNReal.ofReal_pos.mpr (by dsimp [δ]; positivity)
    have hlow : ∀ᶠ n in atTop, L - ε k ≤ μH[1] (K n) := by
      rcases eq_or_ne L 0 with hL0 | hL0
      · simp [hL0]
      · exact (eventually_lt_of_lt_liminf
          (ENNReal.sub_lt_self hL_fin hL0 hε_pos.ne')).mono fun _ ↦ le_of_lt
    have hhigh : ∃ᶠ n in atTop, μH[1] (K n) < L + ε k :=
      frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right hL_fin hε_pos.ne')
    exact (hhigh.and_eventually (hK.and hlow)).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩
  have hstep : ∀ (k m : ℕ), ∃ n > m,
      ((K n).Nonempty ∧ IsCompact (K n) ∧ IsConnected (K n)) ∧
        L - ε k ≤ μH[1] (K n) ∧ μH[1] (K n) < L + ε k := fun k m ↦ by
    obtain ⟨n, hn, hp⟩ := frequently_atTop.mp (hfreq k) (m + 1)
    exact ⟨n, Nat.lt_of_succ_le hn, hp⟩
  have h0 := (hfreq 0).exists
  let φ : ℕ → ℕ := Nat.rec h0.choose fun k prev ↦ (hstep (k + 1) prev).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (φ k)).choose_spec.1
  have hφ_spec : ∀ k, ((K (φ k)).Nonempty ∧ IsCompact (K (φ k)) ∧ IsConnected (K (φ k))) ∧
      L - ε k ≤ μH[1] (K (φ k)) ∧ μH[1] (K (φ k)) < L + ε k := fun k ↦ by
    cases k <;> [exact h0.choose_spec; exact (hstep (_ + 1) (φ _)).choose_spec.2]
  let S : ℕ → Set X := fun k ↦ K (φ k)
  have hS_fin : ∀ k, μH[1] (S k) ≠ ⊤ := fun k ↦
    ne_top_of_lt (lt_trans (hφ_spec k).2.2
      (ENNReal.add_lt_top.mpr ⟨hL_fin.lt_top, ENNReal.ofReal_lt_top⟩))
  have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hreal_tend : Tendsto (fun k ↦ (μH[1] (S k)).toReal) atTop (𝓝 L.toReal) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := L.toReal)).sub hδ_tend)
      (by simpa using (tendsto_const_nhds (x := L.toReal)).add hδ_tend) (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 : L ≤ μH[1] (S k) + ε k := tsub_le_iff_right.mp (hφ_spec k).2.1
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS_fin k, ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_add (hS_fin k) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by dsimp [δ]; positivity)] at h2
      linarith
    · have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hL_fin, ENNReal.ofReal_ne_top⟩)
        (hφ_spec k).2.2.le
      rw [ENNReal.toReal_add hL_fin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by dsimp [δ]; positivity)] at h2
      exact h2
  have hM_tend : Tendsto (fun k ↦ (μH[1] (S k)).toNNReal) atTop (𝓝 L.toNNReal) :=
    NNReal.tendsto_coe.mp (by simpa only [ENNReal.coe_toNNReal_eq_toReal] using hreal_tend)
  have htend_S : Tendsto (fun k ↦ hausdorffDist (S k) K₀) atTop (𝓝 0) :=
    htend.comp hφ_mono.tendsto_atTop
  let C₀ : NonemptyCompacts X := ⟨⟨K₀, hK₀_comp⟩, hK₀_ne⟩
  let C : ℕ → NonemptyCompacts X := fun k ↦ ⟨⟨S k, (hφ_spec k).1.2.1⟩, (hφ_spec k).1.1⟩
  have hC_tend : Tendsto (fun k ↦ (C k).toCompacts) atTop (𝓝 C₀.toCompacts) :=
    NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp
      (NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mpr htend_S)
  let Yset : Set X := C₀.toCompacts.tailUnion (fun k ↦ (C k).toCompacts) 0
  let Y := ↥Yset
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (Compacts.isCompact_tailUnion hC_tend 0)
  let K₀Y : Set Y := (↑) ⁻¹' K₀
  let SY : ℕ → Set Y := fun k ↦ (↑) ⁻¹' S k
  have hK₀_sub : K₀ ⊆ Yset :=
    Compacts.subset_tailUnion_left C₀.toCompacts (fun k ↦ (C k).toCompacts) 0
  have hS_sub : ∀ k, S k ⊆ Yset := fun k ↦
    Compacts.subset_tailUnion_of_le C₀.toCompacts (fun k ↦ (C k).toCompacts) (Nat.zero_le k)
  have himg_K₀ : ((↑) : Y → X) '' K₀Y = K₀ :=
    (Subtype.image_preimage_coe Yset K₀).trans (inter_eq_self_of_subset_right hK₀_sub)
  have himg_S : ∀ k, ((↑) : Y → X) '' SY k = S k := fun k ↦
    (Subtype.image_preimage_coe Yset (S k)).trans (inter_eq_self_of_subset_right (hS_sub k))
  have hconn_pre : ∀ {A : Set X}, A ⊆ Yset → IsConnected A → IsConnected ((↑) ⁻¹' A : Set Y) := by
    intro A hA_sub hA_conn
    have : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA_conn
    let f : A → Y := fun a ↦ ⟨a.val, hA_sub a.property⟩
    have hf : Continuous f := continuous_subtypeVal.subtype_mk _
    have heq_f : f '' univ = ((↑) ⁻¹' A : Set Y) := by
      ext y; simp only [mem_image, mem_univ, true_and, mem_preimage, f]
      exact ⟨by rintro ⟨a, rfl⟩; exact a.property, fun hy ↦ ⟨⟨y.val, hy⟩, Subtype.ext rfl⟩⟩
    exact heq_f ▸ isConnected_univ.image f hf.continuousOn
  have hK₀Y_conn : IsConnected K₀Y := hconn_pre hK₀_sub hK₀_conn
  have hK₀Y_ne : K₀Y.Nonempty := hK₀Y_conn.nonempty
  have hK₀Y_comp : IsCompact K₀Y := (hK₀_comp.isClosed.preimage continuous_subtypeVal).isCompact
  have hSY_prop : ∀ k, (SY k).Nonempty ∧ IsCompact (SY k) ∧ IsConnected (SY k) := fun k ↦ by
    have hc := hconn_pre (hS_sub k) (hφ_spec k).1.2.2
    exact ⟨hc.nonempty, ((hφ_spec k).1.2.1.isClosed.preimage continuous_subtypeVal).isCompact, hc⟩
  have hmeas_K₀ : μH[1] K₀Y = μH[1] K₀ := by
    rw [← himg_K₀, isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hmeas_S : ∀ k, μH[1] (SY k) = μH[1] (S k) := fun k ↦ by
    rw [← himg_S k, isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hhd_le : ∀ k, hausdorffDist (SY k) K₀Y ≤ hausdorffDist (S k) K₀ := fun k ↦ by
    obtain ⟨h1, h2⟩ := exists_dist_le_hausdorffDist_of_isCompact
      (hφ_spec k).1.1 (hφ_spec k).1.2.1 hK₀_ne hK₀_comp
    refine hausdorffDist_le_of_mem_dist hausdorffDist_nonneg
      (fun y hy ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨z, hzK, hyz⟩ := h1 y.val hy
      exact ⟨⟨z, hK₀_sub hzK⟩, hzK, hyz⟩
    · obtain ⟨y, hyS, hzy⟩ := h2 z.val hz
      refine ⟨⟨y, hS_sub k hyS⟩, hyS, ?_⟩
      rw [Subtype.dist_eq]; linarith [dist_comm y z.val, hzy]
  have htend_SY : Tendsto (fun k ↦ hausdorffDist (SY k) K₀Y) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hausdorffDist_nonneg) hhd_le htend_S
  have hle := hausdorffMeasure_le_of_tendsto_hausdorffDist_compactSpace
    hK₀Y_ne hK₀Y_comp hK₀Y_conn hSY_prop (fun k ↦ by rw [hmeas_S]; exact hS_fin k)
    (by simpa only [hmeas_S] using hM_tend) htend_SY
  rwa [hmeas_K₀, ENNReal.coe_toNNReal hL_fin] at hle

/-- **Gołąb's Lower Semicontinuity Theorem**: in any metric Borel space `X`, if a family of sets
`K : ι → Set X` is eventually nonempty, compact, and connected along a `NeBot` filter `l` and
converges to a nonempty compact set `K₀ ⊆ X` in Hausdorff distance (`Metric.hausdorffDist`), then
`K₀` is connected and `μH[1] K₀ ≤ liminf (fun i ↦ μH[1] (K i)) l`. -/
theorem hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → Set X} {K₀ : Set X}
    (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    (hK : ∀ᶠ i in l, (K i).Nonempty ∧ IsCompact (K i) ∧ IsConnected (K i))
    (htend : Tendsto (fun i ↦ hausdorffDist (K i) K₀) l (𝓝 0)) :
    IsConnected K₀ ∧ μH[1] K₀ ≤ liminf (fun i ↦ μH[1] (K i)) l := by
  classical
  let C₀ : NonemptyCompacts X := ⟨⟨K₀, hK₀_comp⟩, hK₀_ne⟩
  let C : ι → NonemptyCompacts X := fun i ↦
    if h : (K i).Nonempty ∧ IsCompact (K i) then ⟨⟨K i, h.2⟩, h.1⟩ else C₀
  have hC_eq : ∀ᶠ i in l, (C i : Set X) = K i ∧ IsConnected (C i : Set X) :=
    hK.mono fun i hi ↦ by
      have h1 : (K i).Nonempty ∧ IsCompact (K i) := ⟨hi.1, hi.2.1⟩
      simp [C, h1, hi.2.2]
  have hK₀_conn : IsConnected K₀ := NonemptyCompacts.isConnected_of_tendsto_hausdorffDist
    (K := C) (K₀ := C₀) (hC_eq.mono fun _ h ↦ h.2)
    (htend.congr' (hC_eq.mono fun _ h ↦ by dsimp only; rw [h.1]; rfl))
  refine ⟨hK₀_conn, ?_⟩
  set L := liminf (fun i ↦ μH[1] (K i)) l
  rcases eq_or_ne L ⊤ with htop | hL_fin
  · rw [htop]; exact le_top
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let ε : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (δ n)
  have hex : ∀ n : ℕ, ∃ i : ι,
      ((K i).Nonempty ∧ IsCompact (K i) ∧ IsConnected (K i)) ∧
        hausdorffDist (K i) K₀ < δ n ∧ μH[1] (K i) < L + ε n := fun n ↦ by
    have hδ_pos : 0 < δ n := by dsimp [δ]; positivity
    have hε_pos : 0 < ε n := ENNReal.ofReal_pos.mpr hδ_pos
    have h1 : ∀ᶠ i in l, hausdorffDist (K i) K₀ < δ n := htend.eventually (gt_mem_nhds hδ_pos)
    have h2 : ∃ᶠ i in l, μH[1] (K i) < L + ε n :=
      frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right hL_fin hε_pos.ne')
    obtain ⟨i, hi_m, hi_k, hi_d⟩ := (h2.and_eventually (hK.and h1)).exists
    exact ⟨i, hi_k, hi_d, hi_m⟩
  choose idx hidx using hex
  have htend_idx : Tendsto (fun n ↦ hausdorffDist (K (idx n)) K₀) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hausdorffDist_nonneg) (fun n ↦ (hidx n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hle_seq := hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist_nat hK₀_ne hK₀_comp
    hK₀_conn (Eventually.of_forall fun n ↦ (hidx n).1) htend_idx
  have hε_tend : Tendsto (fun n ↦ L + ε n) atTop (𝓝 L) := by
    simpa [ε, δ] using tendsto_const_nhds.add
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
  exact hle_seq.trans ((liminf_le_liminf (Eventually.of_forall fun n ↦ (hidx n).2.2.le)).trans_eq
    hε_tend.liminf_eq)

/-- Uniform-bound corollary of Gołąb's theorem: if `K i` is eventually a compact continuum with
`μH[1] (K i) ≤ M` along a `NeBot` filter `l` and `Metric.hausdorffDist (K i) K₀ → 0` for nonempty
compact `K₀`, then `K₀` is connected and `μH[1] K₀ ≤ M`. -/
theorem hausdorffMeasure_le_of_tendsto_hausdorffDist
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → Set X} {K₀ : Set X} {M : ℝ≥0∞}
    (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    (hK : ∀ᶠ i in l, (K i).Nonempty ∧ IsCompact (K i) ∧ IsConnected (K i))
    (hM : ∀ᶠ i in l, μH[1] (K i) ≤ M)
    (htend : Tendsto (fun i ↦ hausdorffDist (K i) K₀) l (𝓝 0)) :
    IsConnected K₀ ∧ μH[1] K₀ ≤ M := by
  obtain ⟨hconn, hle⟩ :=
    hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist hK₀_ne hK₀_comp hK htend
  exact ⟨hconn, hle.trans ((liminf_le_liminf hM).trans_eq (liminf_const M))⟩

end GolabTheorem
end MeasureTheory

/-! ### 3. Hyperspace Lower Semicontinuity and Direct-Method Variational Existence -/

namespace MeasureTheory
section DirectMethod

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Direct method of the calculus of variations for one-dimensional Hausdorff measure**: let
`C ⊆ X` be compact and let `𝓕` be a nonempty family of nonempty compact connected subsets of `C`
that is sequentially closed under Hausdorff-distance convergence among continua in `C`. Then `𝓕`
contains a continuum `K₀` attaining `⨅ K ∈ 𝓕, μH[1] K`. -/
theorem exists_isCompact_isConnected_hausdorffMeasure_eq_iInf
    {C : Set X} (hC : IsCompact C) {𝓕 : Set (Set X)} (h𝓕_ne : 𝓕.Nonempty)
    (h𝓕_mem : ∀ K ∈ 𝓕, K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ C)
    (h𝓕_closed : ∀ (K : ℕ → Set X) (K₀ : Set X), (∀ n, K n ∈ 𝓕) → K₀.Nonempty → IsCompact K₀ →
      IsConnected K₀ → K₀ ⊆ C → Tendsto (fun n ↦ hausdorffDist (K n) K₀) atTop (𝓝 0) → K₀ ∈ 𝓕) :
    ∃ K₀ ∈ 𝓕, K₀.Nonempty ∧ IsCompact K₀ ∧ IsConnected K₀ ∧ K₀ ⊆ C ∧
      μH[1] K₀ = ⨅ K ∈ 𝓕, μH[1] K := by
  set m : ℝ≥0∞ := ⨅ K ∈ 𝓕, μH[1] K
  rcases eq_or_ne m ⊤ with hm_top | hm_fin
  · obtain ⟨K₀, hK₀⟩ := h𝓕_ne
    obtain ⟨h1, h2, h3, h4⟩ := h𝓕_mem K₀ hK₀
    have hle : m ≤ μH[1] K₀ := iInf₂_le K₀ hK₀
    rw [hm_top] at hle
    exact ⟨K₀, hK₀, h1, h2, h3, h4, (top_unique hle).trans hm_top.symm⟩
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let ε : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (δ n)
  have hex : ∀ n : ℕ, ∃ K ∈ 𝓕, μH[1] K < m + ε n := fun n ↦ by
    have hlt : m < m + ε n :=
      ENNReal.lt_add_right hm_fin (ENNReal.ofReal_pos.mpr (by dsimp [δ]; positivity)).ne'
    by_contra! hge
    exact hlt.not_ge (le_iInf₂ hge)
  choose Kseq hKseq_mem hKseq_lt using hex
  let KC : ℕ → NonemptyCompacts X := fun n ↦
    ⟨⟨Kseq n, (h𝓕_mem _ (hKseq_mem n)).2.1⟩, (h𝓕_mem _ (hKseq_mem n)).1⟩
  obtain ⟨K₀, φ, hK₀C, hK₀_conn, hφ_mono, htend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist (K := KC) hC
      (fun n ↦ (h𝓕_mem _ (hKseq_mem n)).2.2.2)
      (Eventually.of_forall fun n ↦ (h𝓕_mem _ (hKseq_mem n)).2.2.1)
  have hK₀_in : (K₀ : Set X) ∈ 𝓕 := h𝓕_closed (fun k ↦ Kseq (φ k)) (K₀ : Set X)
    (fun k ↦ hKseq_mem (φ k)) K₀.nonempty K₀.isCompact hK₀_conn hK₀C htend
  have hgolab := (hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist K₀.nonempty K₀.isCompact
    (Eventually.of_forall fun k ↦
      ⟨(KC (φ k)).nonempty, (KC (φ k)).isCompact, (h𝓕_mem _ (hKseq_mem (φ k))).2.2.1⟩) htend).2
  have hε_tend : Tendsto (fun k ↦ m + ε (φ k)) atTop (𝓝 m) := by
    simpa [ε, δ] using tendsto_const_nhds.add
      ((ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).comp
        hφ_mono.tendsto_atTop)
  have hle_m : μH[1] (K₀ : Set X) ≤ m :=
    hgolab.trans ((liminf_le_liminf (Eventually.of_forall fun k ↦ (hKseq_lt (φ k)).le)).trans_eq
      hε_tend.liminf_eq)
  exact ⟨K₀, hK₀_in, K₀.nonempty, K₀.isCompact, hK₀_conn, hK₀C,
    le_antisymm hle_m (iInf₂_le (K₀ : Set X) hK₀_in)⟩

/-- **Minimum-length spanning continuum (Steiner existence) inside a compact ambient set**: if
`C ⊆ X` is compact, `S ⊆ C`, and at least one nonempty compact connected set `K` satisfies
`S ⊆ K ⊆ C`, then there exists a nonempty compact connected set `K₀` with `S ⊆ K₀ ⊆ C` minimizing
`μH[1]` among all such continua. -/
theorem exists_isCompact_isConnected_superset_hausdorffMeasure_eq_iInf
    {C S : Set X} (hC : IsCompact C)
    (hne : ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ S ⊆ K ∧ K ⊆ C) :
    let 𝓕 := {K : Set X | K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ S ⊆ K ∧ K ⊆ C}
    ∃ K₀ ∈ 𝓕, μH[1] K₀ = ⨅ K ∈ 𝓕, μH[1] K := by
  intro 𝓕
  obtain ⟨K₁, hK₁⟩ := hne
  obtain ⟨K₀, hK₀, -, -, -, -, heq⟩ := exists_isCompact_isConnected_hausdorffMeasure_eq_iInf hC
    (𝓕 := 𝓕) ⟨K₁, hK₁⟩ (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
    fun K K₀ hK_mem hK₀_ne hK₀_comp hK₀_conn hK₀C htend ↦ by
      refine ⟨hK₀_ne, hK₀_comp, hK₀_conn, fun s hs ↦ ?_, hK₀C⟩
      rw [hK₀_comp.isClosed.mem_iff_infDist_zero hK₀_ne]
      refine tendsto_nhds_unique (f := fun _ : ℕ ↦ infDist s K₀) (l := atTop)
        tendsto_const_nhds (squeeze_zero (fun _ ↦ infDist_nonneg) (fun n ↦ ?_) htend)
      have hfin : hausdorffEDist (K n) K₀ ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
        (hK_mem n).1 hK₀_ne (hK_mem n).2.1.isBounded hK₀_comp.isBounded
      exact infDist_le_hausdorffDist_of_mem ((hK_mem n).2.2.2.1 hs) hfin
  exact ⟨K₀, hK₀, heq⟩

end DirectMethod
end MeasureTheory

namespace TopologicalSpace.NonemptyCompacts
section HyperspaceGolab

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Gołąb's theorem on `NonemptyCompacts X`**: if `K : ι → NonemptyCompacts X` is eventually
connected along a `NeBot` filter `l` and converges to `K₀ : NonemptyCompacts X`, then `K₀` is
connected and `μH[1] (K₀ : Set X) ≤ liminf (fun i ↦ μH[1] (K i : Set X)) l`. -/
theorem hausdorffMeasure_le_liminf_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → NonemptyCompacts X} {K₀ : NonemptyCompacts X}
    (hK : ∀ᶠ i in l, IsConnected (K i : Set X)) (htend : Tendsto K l (𝓝 K₀)) :
    IsConnected (K₀ : Set X) ∧
      μH[1] (K₀ : Set X) ≤ liminf (fun i ↦ μH[1] (K i : Set X)) l :=
  MeasureTheory.hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist K₀.nonempty K₀.isCompact
    (hK.mono fun i hi ↦ ⟨(K i).nonempty, (K i).isCompact, hi⟩)
    (tendsto_iff_tendsto_hausdorffDist.mp htend)

/-- One-dimensional Hausdorff measure `K ↦ μH[1] (K : Set X)` is lower semicontinuous on the
closed subspace of connected compacta `{K : NonemptyCompacts X | IsConnected (K : Set X)}`. -/
theorem lowerSemicontinuousOn_hausdorffMeasure_one :
    LowerSemicontinuousOn (fun K : NonemptyCompacts X ↦ μH[1] (K : Set X))
      {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
  intro K₀ _
  let s : Set (NonemptyCompacts X) := {K | IsConnected (K : Set X)}
  change LowerSemicontinuousWithinAt (fun K : NonemptyCompacts X ↦ μH[1] (K : Set X)) s K₀
  rw [lowerSemicontinuousWithinAt_iff_le_liminf]
  rcases eq_or_ne (𝓝[s] K₀) ⊥ with hbot | hne
  · rw [hbot, liminf_bot]; exact le_top
  · have : (𝓝[s] K₀).NeBot := ⟨hne⟩
    exact (hausdorffMeasure_le_liminf_of_tendsto (l := 𝓝[s] K₀) (K := fun K ↦ K)
      self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).2

/-- Direct-method existence on `NonemptyCompacts X`: any nonempty closed family `𝓐` of connected
elements of `NonemptyCompacts X` all contained in a fixed compact set `C ⊆ X` attains its minimum
one-dimensional Hausdorff measure. -/
theorem exists_isMinOn_hausdorffMeasure_one {C : Set X} (hC : IsCompact C)
    {𝓐 : Set (NonemptyCompacts X)} (h𝓐_ne : 𝓐.Nonempty) (h𝓐_closed : IsClosed 𝓐)
    (h𝓐_sub : ∀ K ∈ 𝓐, (K : Set X) ⊆ C ∧ IsConnected (K : Set X)) :
    ∃ K₀ ∈ 𝓐, IsMinOn (fun K : NonemptyCompacts X ↦ μH[1] (K : Set X)) 𝓐 K₀ ∧
      μH[1] (K₀ : Set X) = ⨅ K ∈ 𝓐, μH[1] (K : Set X) := by
  let 𝓕 : Set (Set X) := (fun K : NonemptyCompacts X ↦ (K : Set X)) '' 𝓐
  obtain ⟨S₀, ⟨K₀, hK₀𝓐, rfl⟩, -, -, -, -, heq⟩ :=
    MeasureTheory.exists_isCompact_isConnected_hausdorffMeasure_eq_iInf hC (h𝓐_ne.image _)
      (by rintro _ ⟨K, hK, rfl⟩
          exact ⟨K.nonempty, K.isCompact, (h𝓐_sub K hK).2, (h𝓐_sub K hK).1⟩)
      (fun S S₀ hS_mem hS₀_ne hS₀_comp _ _ htend ↦ by
        choose A hA𝓐 hAS using hS_mem
        let A₀ : NonemptyCompacts X := ⟨⟨S₀, hS₀_comp⟩, hS₀_ne⟩
        have hAtend' : Tendsto (fun n ↦ hausdorffDist (A n : Set X) (A₀ : Set X)) atTop (𝓝 0) := by
          change Tendsto (fun n ↦ hausdorffDist (A n : Set X) S₀) atTop (𝓝 0)
          simpa only [hAS] using htend
        have hAtend : Tendsto A atTop (𝓝 A₀) := tendsto_iff_tendsto_hausdorffDist.mpr hAtend'
        exact ⟨A₀, h𝓐_closed.mem_of_tendsto hAtend (Eventually.of_forall hA𝓐), rfl⟩)
  have hiInf : (⨅ S ∈ 𝓕, μH[1] S) = ⨅ K ∈ 𝓐, μH[1] (K : Set X) :=
    le_antisymm (le_iInf₂ fun K hK ↦ iInf₂_le (K : Set X) ⟨K, hK, rfl⟩)
      (le_iInf₂ fun S hS ↦ by rcases hS with ⟨K, hK, rfl⟩; exact iInf₂_le K hK)
  rw [hiInf] at heq
  exact ⟨K₀, hK₀𝓐, fun K hK ↦ heq.le.trans (iInf₂_le K hK), heq⟩

end HyperspaceGolab
end TopologicalSpace.NonemptyCompacts

/-! ### 4. Hypothesis Sharpness and Strict-Inequality Witnesses -/

namespace MeasureTheory
section Witnesses

/-- The `n`-th dyadic grid `{k / 2^n | 0 ≤ k ≤ 2^n}` in `[0, 1] ⊆ ℝ`. -/
@[expose] def dyadicUnitGrid (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k : ℕ, k ≤ 2 ^ n ∧ x = (k : ℝ) / (2 : ℝ) ^ n}

/-- Explicit set unfolding of `MeasureTheory.dyadicUnitGrid`. -/
theorem dyadicUnitGrid_def (n : ℕ) :
    dyadicUnitGrid n = {x : ℝ | ∃ k : ℕ, k ≤ 2 ^ n ∧ x = (k : ℝ) / (2 : ℝ) ^ n} := rfl

/-- Membership characterization for `MeasureTheory.dyadicUnitGrid`. -/
@[simp, grind =]
theorem mem_dyadicUnitGrid_iff {n : ℕ} {x : ℝ} :
    x ∈ dyadicUnitGrid n ↔ ∃ k : ℕ, k ≤ 2 ^ n ∧ x = (k : ℝ) / (2 : ℝ) ^ n := Iff.rfl

/-- **Necessity of connectedness in Gołąb's theorem**: the finite disconnected dyadic grids
`dyadicUnitGrid n ⊆ [0, 1]` are nonempty and compact with `μH[1] (dyadicUnitGrid n) = 0` and
converge in `Metric.hausdorffDist` to `[0, 1]`, whereas `μH[1] (Set.Icc (0 : ℝ) 1) = 1`. -/
theorem tendsto_hausdorffDist_dyadicUnitGrid_and_hausdorffMeasure :
    (∀ n, (dyadicUnitGrid n).Nonempty ∧ IsCompact (dyadicUnitGrid n) ∧
      dyadicUnitGrid n ⊆ Icc (0 : ℝ) 1 ∧ ¬ IsConnected (dyadicUnitGrid n) ∧
      μH[1] (dyadicUnitGrid n) = 0) ∧
    Tendsto (fun n ↦ hausdorffDist (dyadicUnitGrid n) (Icc (0 : ℝ) 1)) atTop (𝓝 0) ∧
    liminf (fun n ↦ μH[1] (dyadicUnitGrid n)) atTop = 0 ∧
    μH[1] (Icc (0 : ℝ) 1) = 1 := by
  have := Measure.nullSingletonClass_hausdorff ℝ one_pos
  have hIcc_meas : μH[1] (Icc (0 : ℝ) 1) = 1 := by
    rw [hausdorffMeasure_real, Real.volume_Icc]; norm_num
  have hfin : ∀ n, (dyadicUnitGrid n).Finite := fun n ↦ by
    have heq : dyadicUnitGrid n = (fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ n) '' Iic (2 ^ n) := by
      ext x; simp [dyadicUnitGrid, eq_comm]
    rw [heq]; exact (finite_le_nat (2 ^ n)).image _
  have hmeas0 : ∀ n, μH[1] (dyadicUnitGrid n) = 0 := fun n ↦ (hfin n).measure_zero μH[1]
  have hsub : ∀ n, dyadicUnitGrid n ⊆ Icc (0 : ℝ) 1 := by
    rintro n _ ⟨k, hk, rfl⟩
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
    exact ⟨by positivity, (div_le_one hpow).mpr hk_le⟩
  have h0_mem : ∀ n, (0 : ℝ) ∈ dyadicUnitGrid n := fun n ↦ ⟨0, Nat.zero_le _, by simp⟩
  have h1_mem : ∀ n, (1 : ℝ) ∈ dyadicUnitGrid n := fun n ↦
    ⟨2 ^ n, le_rfl, by push_cast; exact (div_self (by positivity)).symm⟩
  have hnconn : ∀ n, ¬ IsConnected (dyadicUnitGrid n) := fun n hconn ↦ by
    have hIcc_sub : Icc (0 : ℝ) 1 ⊆ dyadicUnitGrid n :=
      hconn.isPreconnected.Icc_subset (h0_mem n) (h1_mem n)
    have hle : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = μH[1] (Icc (0 : ℝ) 1) := hIcc_meas.symm
        _ ≤ μH[1] (dyadicUnitGrid n) := measure_mono hIcc_sub
        _ = 0 := hmeas0 n
    exact one_ne_zero (le_bot_iff.mp hle)
  have hhd_le : ∀ n : ℕ, hausdorffDist (dyadicUnitGrid n) (Icc (0 : ℝ) 1) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hr_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    refine hausdorffDist_le_of_mem_dist hr_nn
      (fun x hx ↦ ⟨x, hsub n hx, by rw [dist_self]; exact hr_nn⟩) fun x hx ↦ ?_
    let k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
    have hk_le : k ≤ 2 ^ n := Nat.floor_le_of_le (by
      calc x * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hx.2 hpow.le
        _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring)
    refine ⟨(k : ℝ) / (2 : ℝ) ^ n, ⟨k, hk_le, rfl⟩, ?_⟩
    have hlo : (k : ℝ) / (2 : ℝ) ^ n ≤ x :=
      (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hx.1 hpow.le))
    have hhi : x < ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
      (lt_div_iff₀ hpow).mpr (Nat.lt_floor_add_one _)
    rw [add_div] at hhi
    rw [Real.dist_eq, one_div_pow 2 n, abs_le]
    exact ⟨by linarith, by linarith⟩
  have htend : Tendsto (fun n ↦ hausdorffDist (dyadicUnitGrid n) (Icc (0 : ℝ) 1)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hausdorffDist_nonneg) hhd_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact ⟨fun n ↦ ⟨⟨0, h0_mem n⟩, (hfin n).isCompact, hsub n, hnconn n, hmeas0 n⟩,
    htend, by simp only [hmeas0, liminf_const], hIcc_meas⟩

private lemma isometry_single_zero_fin_two :
    Isometry (EuclideanSpace.single (0 : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2)) :=
  fun t₁ t₂ ↦ PiLp.edist_single_same 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) t₁ t₂

private lemma planarUnitSegment_eq_single_image :
    planarUnitSegment = EuclideanSpace.single (0 : Fin 2) '' Icc (0 : ℝ) 1 := by
  ext v; rw [mem_planarUnitSegment_iff, mem_image]
  refine ⟨fun ⟨hv0, hv1⟩ ↦ ⟨v 0, hv0, ?_⟩, by rintro ⟨t, ht, rfl⟩; simp [ht]⟩
  ext i; fin_cases i <;> [simp; simpa using hv1.symm]

/-- The horizontal unit segment `MeasureTheory.planarUnitSegment` is compact in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_planarUnitSegment : IsCompact planarUnitSegment :=
  planarUnitSegment_eq_single_image ▸ isCompact_Icc.image isometry_single_zero_fin_two.continuous

/-- The horizontal unit segment `MeasureTheory.planarUnitSegment` is connected in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_planarUnitSegment : IsConnected planarUnitSegment :=
  planarUnitSegment_eq_single_image ▸
    (isConnected_Icc zero_le_one).image _ isometry_single_zero_fin_two.continuous.continuousOn

/-- The horizontal unit segment `MeasureTheory.planarUnitSegment` has exact one-dimensional
Hausdorff measure `1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hausdorffMeasure_planarUnitSegment : μH[1] planarUnitSegment = 1 := by
  rw [planarUnitSegment_eq_single_image,
    isometry_single_zero_fin_two.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]
  norm_num

/-- The `n`-th oscillating planar sawtooth / zigzag continuum over `[0, 1] × {0}` in
`EuclideanSpace ℝ (Fin 2)` with `n + 1` symmetric `45°` teeth of height `1 / (2 * (n + 1))`. -/
@[expose] def planarZigzagArc (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ j < n + 1, v 0 ∈ Icc ((j : ℝ) / ((n : ℝ) + 1)) (((j : ℝ) + 1) / ((n : ℝ) + 1)) ∧
    v 1 = 1 / (2 * ((n : ℝ) + 1)) - |v 0 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)|}

/-- Explicit set unfolding of `MeasureTheory.planarZigzagArc`. -/
theorem planarZigzagArc_def (n : ℕ) :
    planarZigzagArc n =
      {v : EuclideanSpace ℝ (Fin 2) | ∃ j < n + 1,
        v 0 ∈ Icc ((j : ℝ) / ((n : ℝ) + 1)) (((j : ℝ) + 1) / ((n : ℝ) + 1)) ∧
        v 1 = 1 / (2 * ((n : ℝ) + 1)) - |v 0 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)|} := rfl

/-- Membership characterization for `MeasureTheory.planarZigzagArc`. -/
@[simp, grind =]
theorem mem_planarZigzagArc_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarZigzagArc n ↔
      ∃ j < n + 1, v 0 ∈ Icc ((j : ℝ) / ((n : ℝ) + 1)) (((j : ℝ) + 1) / ((n : ℝ) + 1)) ∧
        v 1 = 1 / (2 * ((n : ℝ) + 1)) - |v 0 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)| := Iff.rfl

private noncomputable def zigzagUp (a u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a + u / √2, u / √2]

private noncomputable def zigzagDown (a b u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a + u / √2, b - u / √2]

private lemma isometry_zigzagUp (a : ℝ) : Isometry (zigzagUp a) :=
  Isometry.of_dist_eq fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hsq : ((a + u₁ / √2) - (a + u₂ / √2)) ^ 2 + (u₁ / √2 - u₂ / √2) ^ 2 = (u₁ - u₂) ^ 2 := by
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      field_simp [hne]; rw [h2]; ring
    simpa [zigzagUp, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

private lemma isometry_zigzagDown (a b : ℝ) : Isometry (zigzagDown a b) :=
  Isometry.of_dist_eq fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hsq : ((a + u₁ / √2) - (a + u₂ / √2)) ^ 2 + ((b - u₁ / √2) - (b - u₂ / √2)) ^ 2 =
        (u₁ - u₂) ^ 2 := by
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      field_simp [hne]; rw [h2]; ring
    simpa [zigzagDown, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

private def zigzagTooth (n j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Icc ((j : ℝ) / ((n : ℝ) + 1)) (((j : ℝ) + 1) / ((n : ℝ) + 1)) ∧
    v 1 = 1 / (2 * ((n : ℝ) + 1)) - |v 0 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)|}

private lemma zigzagTooth_properties (n j : ℕ) :
    let N : ℝ := (n : ℝ) + 1
    IsCompact (zigzagTooth n j) ∧ IsConnected (zigzagTooth n j) ∧
      WithLp.toLp 2 ![(j : ℝ) / N, 0] ∈ zigzagTooth n j ∧
      WithLp.toLp 2 ![((j : ℝ) + 1) / N, 0] ∈ zigzagTooth n j ∧
      μH[1] (zigzagTooth n j) = ENNReal.ofReal (√2 / N) := by
  intro N
  have hN : 0 < N := by dsimp [N]; positivity
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  set h : ℝ := 1 / (2 * N)
  set L₀ : ℝ := √2 * h
  set aj : ℝ := (j : ℝ) / N
  set mj : ℝ := ((j : ℝ) + 1 / 2) / N
  set bj : ℝ := ((j : ℝ) + 1) / N
  have hmj : mj = aj + h := by dsimp [mj, aj, h]; field_simp [hN.ne']
  have hbj : bj = mj + h := by dsimp [bj, mj, h]; field_simp [hN.ne']; ring
  have hL₀_nn : 0 ≤ L₀ := by positivity
  have hL₀_div : L₀ / √2 = h := mul_div_cancel_left₀ h hsqrt2.ne'
  let U := zigzagUp aj '' Icc 0 L₀
  let D := zigzagDown mj h '' Icc 0 L₀
  have heq : zigzagTooth n j = U ∪ D := by
    ext v; constructor
    · rintro ⟨⟨hv_lo, hv_hi⟩, hv1⟩
      change aj ≤ v 0 at hv_lo; change v 0 ≤ bj at hv_hi
      change v 1 = h - |v 0 - mj| at hv1
      rcases le_total (v 0) mj with hle | hge
      · refine Or.inl ⟨√2 * (v 0 - aj), ⟨by nlinarith, ?_⟩, ?_⟩
        · dsimp [L₀]; nlinarith [hmj]
        · have hu : √2 * (v 0 - aj) / √2 = v 0 - aj := mul_div_cancel_left₀ _ hsqrt2.ne'
          have habs : |v 0 - mj| = mj - v 0 := by rw [abs_of_nonpos (by linarith)]; ring
          have hv1' : v 1 = v 0 - aj := by linarith [hv1, habs, hmj]
          ext i; fin_cases i <;> simp [zigzagUp, hu, hv1']
      · refine Or.inr ⟨√2 * (v 0 - mj), ⟨by nlinarith, ?_⟩, ?_⟩
        · dsimp [L₀]; nlinarith [hbj]
        · have hu : √2 * (v 0 - mj) / √2 = v 0 - mj := mul_div_cancel_left₀ _ hsqrt2.ne'
          have habs : |v 0 - mj| = v 0 - mj := abs_of_nonneg (by linarith)
          have hv1' : v 1 = h - (v 0 - mj) := by linarith [hv1, habs]
          ext i; fin_cases i <;> simp [zigzagDown, hu, hv1']
    · rintro (⟨u, ⟨hu0, huL⟩, rfl⟩ | ⟨u, ⟨hu0, huL⟩, rfl⟩)
      · have hud0 : 0 ≤ u / √2 := div_nonneg hu0 hsqrt2.le
        have hudh : u / √2 ≤ h := by rw [← hL₀_div]; exact div_le_div_of_nonneg_right huL hsqrt2.le
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change aj ≤ aj + u / √2; linarith
        · change aj + u / √2 ≤ bj; linarith [hmj, hbj]
        · change u / √2 = h - |(aj + u / √2) - mj|
          rw [show (aj + u / √2) - mj = u / √2 - h by linarith [hmj],
            abs_of_nonpos (by linarith)]; ring
      · have hud0 : 0 ≤ u / √2 := div_nonneg hu0 hsqrt2.le
        have hudh : u / √2 ≤ h := by rw [← hL₀_div]; exact div_le_div_of_nonneg_right huL hsqrt2.le
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change aj ≤ mj + u / √2; linarith [hmj]
        · change mj + u / √2 ≤ bj; linarith [hbj]
        · change h - u / √2 = h - |(mj + u / √2) - mj|
          rw [show (mj + u / √2) - mj = u / √2 by ring, abs_of_nonneg hud0]
  let apex : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![mj, h]
  have hapex_U : apex ∈ U := ⟨L₀, ⟨hL₀_nn, le_rfl⟩, by
    ext i; fin_cases i <;> simp [zigzagUp, apex, hL₀_div, hmj]⟩
  have hapex_D : apex ∈ D := ⟨0, ⟨le_rfl, hL₀_nn⟩, by
    ext i; fin_cases i <;> simp [zigzagDown, apex]⟩
  have hinter : U ∩ D = {apex} := Subset.antisymm
    (by rintro v ⟨⟨u₁, ⟨_, hu₁L⟩, rfl⟩, ⟨u₂, ⟨hu₂0, _⟩, heq_v⟩⟩
        have h1 : u₁ / √2 ≤ h := by rw [← hL₀_div]; exact div_le_div_of_nonneg_right hu₁L hsqrt2.le
        have h2 : 0 ≤ u₂ / √2 := div_nonneg hu₂0 hsqrt2.le
        have hx0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq_v
        change mj + u₂ / √2 = aj + u₁ / √2 at hx0
        have hu1_eq : u₁ / √2 = h := by linarith [hmj]
        ext i; fin_cases i <;> simp [zigzagUp, apex, hu1_eq, hmj])
    (singleton_subset_iff.mpr ⟨hapex_U, hapex_D⟩)
  have hU_comp : IsCompact U := isCompact_Icc.image (isometry_zigzagUp aj).continuous
  have hD_comp : IsCompact D := isCompact_Icc.image (isometry_zigzagDown mj h).continuous
  have hU_conn : IsConnected U :=
    (isConnected_Icc hL₀_nn).image _ (isometry_zigzagUp aj).continuous.continuousOn
  have hD_conn : IsConnected D :=
    (isConnected_Icc hL₀_nn).image _ (isometry_zigzagDown mj h).continuous.continuousOn
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
  have hmeas_UD : μH[1] (U ∪ D) = ENNReal.ofReal (√2 / N) := by
    have hun := measure_union_add_inter U hD_comp.isClosed.measurableSet (μ := μH[1])
    rw [hinter, measure_singleton, add_zero] at hun
    rw [hun, (isometry_zigzagUp aj).hausdorffMeasure_image (Or.inl zero_le_one),
      (isometry_zigzagDown mj h).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_add hL₀_nn hL₀_nn]
    congr 1; dsimp [L₀, h]; field_simp [hN.ne']; ring
  have hleft : WithLp.toLp 2 ![aj, 0] ∈ U := ⟨0, ⟨le_rfl, hL₀_nn⟩, by
    ext i; fin_cases i <;> simp [zigzagUp]⟩
  have hright : WithLp.toLp 2 ![bj, 0] ∈ D := ⟨L₀, ⟨hL₀_nn, le_rfl⟩, by
    ext i; fin_cases i <;> simp [zigzagDown, hL₀_div, hbj]⟩
  exact ⟨heq ▸ hU_comp.union hD_comp, heq ▸ hU_conn.union ⟨apex, hapex_U, hapex_D⟩ hD_conn,
    heq ▸ Or.inl hleft, heq ▸ Or.inr hright, heq ▸ hmeas_UD⟩

private lemma planarZigzagArc_properties (n : ℕ) :
    (planarZigzagArc n).Nonempty ∧ IsCompact (planarZigzagArc n) ∧
      IsConnected (planarZigzagArc n) ∧ μH[1] (planarZigzagArc n) = ENNReal.ofReal √2 := by
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let P : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ ⋃ j ≤ m, zigzagTooth n j
  have hind : ∀ m : ℕ, IsCompact (P m) ∧ IsConnected (P m) ∧
      WithLp.toLp 2 ![((m : ℝ) + 1) / N, 0] ∈ P m ∧
      (∀ v ∈ P m, v 0 ≤ ((m : ℝ) + 1) / N) ∧
      μH[1] (P m) = ENNReal.ofReal (((m : ℝ) + 1) * (√2 / N)) := by
    intro m; induction m with
    | zero =>
      obtain ⟨hc, hconn, _, hr, hm⟩ := zigzagTooth_properties n 0
      have hP0 : P 0 = zigzagTooth n 0 := by ext v; simp [P]
      refine ⟨hP0 ▸ hc, hP0 ▸ hconn, hP0 ▸ by simpa using hr,
        fun v hv ↦ by have hv' : v ∈ zigzagTooth n 0 := hP0 ▸ hv; simpa using hv'.1.2,
        hP0 ▸ by simpa using hm⟩
    | succ m ih =>
      obtain ⟨hc_m, hconn_m, hr_m, hhi_m, hm_m⟩ := ih
      obtain ⟨hc_t, hconn_t, hl_t, hr_t, hm_t⟩ := zigzagTooth_properties n (m + 1)
      have hP_succ : P (m + 1) = P m ∪ zigzagTooth n (m + 1) := by
        ext v; simp only [P, mem_iUnion, mem_union]
        exact ⟨fun ⟨j, hj, hv⟩ ↦ (Nat.le_or_eq_of_le_succ hj).elim
          (fun h ↦ Or.inl ⟨j, h, hv⟩) (fun h ↦ Or.inr (by subst h; exact hv)),
          fun h ↦ h.elim (fun ⟨j, hj, hv⟩ ↦ ⟨j, Nat.le_succ_of_le hj, hv⟩)
            (fun hv ↦ ⟨m + 1, le_rfl, hv⟩)⟩
      let joint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((m : ℝ) + 1) / N, 0]
      have hjoint_t : joint ∈ zigzagTooth n (m + 1) := by
        convert hl_t using 2; push_cast; rfl
      have hinter : P m ∩ zigzagTooth n (m + 1) = {joint} := Subset.antisymm
        (fun v ⟨hvP, hvT⟩ ↦ by
          have hle := hhi_m v hvP
          have hge : ((m + 1 : ℕ) : ℝ) / N ≤ v 0 := hvT.1.1
          have hv0 : v 0 = ((m : ℝ) + 1) / N := by push_cast at hge; linarith
          have hv1 : v 1 = 0 := by
            have h1 : v 1 = 1 / (2 * N) - |v 0 - (((m + 1 : ℕ) : ℝ) + 1 / 2) / N| := hvT.2
            rw [hv0] at h1; push_cast at h1
            have hdiff : ((m : ℝ) + 1) / N - ((m : ℝ) + 1 + 1 / 2) / N = -(1 / (2 * N)) := by
              field_simp [hN.ne']; ring
            rw [hdiff, abs_neg, abs_of_pos (by positivity)] at h1; linarith
          ext i; fin_cases i <;> simp [joint, hv0, hv1])
        (singleton_subset_iff.mpr ⟨hr_m, hjoint_t⟩)
      have hmeas_u : μH[1] (P m ∪ zigzagTooth n (m + 1)) =
          ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) * (√2 / N)) := by
        have hun := measure_union_add_inter (P m) hc_t.isClosed.measurableSet (μ := μH[1])
        rw [hinter, measure_singleton, add_zero] at hun
        rw [hun, hm_m, hm_t, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; push_cast; ring
      have hr_t' : WithLp.toLp 2 ![(((m + 1 : ℕ) : ℝ) + 1) / N, 0] ∈ zigzagTooth n (m + 1) :=
        hr_t
      refine ⟨hP_succ ▸ hc_m.union hc_t,
        hP_succ ▸ hconn_m.union ⟨joint, hr_m, hjoint_t⟩ hconn_t,
        hP_succ ▸ Or.inr hr_t', fun v hv ↦ ?_, hP_succ ▸ hmeas_u⟩
      rcases hP_succ ▸ hv with hvP | hvT
      · exact (hhi_m v hvP).trans (div_le_div_of_nonneg_right (by push_cast; linarith) hN.le)
      · exact hvT.1.2
  obtain ⟨hc, hconn, _, _, hm⟩ := hind n
  have hPn_eq : P n = planarZigzagArc n := by
    ext v; simp only [P, zigzagTooth, planarZigzagArc, mem_iUnion, mem_ofPred_eq, Nat.lt_succ_iff,
      exists_prop]
  rw [hPn_eq] at hc hconn hm
  have hm' : ENNReal.ofReal (((n : ℝ) + 1) * (√2 / N)) = ENNReal.ofReal √2 := by
    congr 1; dsimp [N]; exact mul_div_cancel₀ √2 hN.ne'
  exact ⟨hconn.nonempty, hc, hconn, hm.trans hm'⟩

/-- **Strict inequality in Gołąb's theorem**: the oscillating planar sawtooth continua
`planarZigzagArc n` are nonempty, compact, and connected with constant Hausdorff length
`μH[1] (planarZigzagArc n) = ENNReal.ofReal √2`, and converge in `Metric.hausdorffDist` to
`planarUnitSegment`, whereas `μH[1] planarUnitSegment = 1 < ENNReal.ofReal √2`. -/
theorem tendsto_hausdorffDist_planarZigzagArc_and_hausdorffMeasure :
    (∀ n, (planarZigzagArc n).Nonempty ∧ IsCompact (planarZigzagArc n) ∧
      IsConnected (planarZigzagArc n) ∧ μH[1] (planarZigzagArc n) = ENNReal.ofReal √2) ∧
    Tendsto (fun n ↦ hausdorffDist (planarZigzagArc n) planarUnitSegment) atTop (𝓝 0) ∧
    μH[1] planarUnitSegment = 1 ∧
    μH[1] planarUnitSegment < liminf (fun n ↦ μH[1] (planarZigzagArc n)) atTop := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have htooth_height : ∀ {N x : ℝ} (j : ℕ), 0 < N →
      x ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) →
      0 ≤ 1 / (2 * N) - |x - ((j : ℝ) + 1 / 2) / N| ∧
        1 / (2 * N) - |x - ((j : ℝ) + 1 / 2) / N| ≤ 1 / (2 * N) := by
    intro N x j hN ⟨hx_lo, hx_hi⟩
    have hlo_eq : (j : ℝ) / N = ((j : ℝ) + 1 / 2) / N - 1 / (2 * N) := by
      field_simp [hN.ne']; ring
    have hhi_eq : ((j : ℝ) + 1) / N = ((j : ℝ) + 1 / 2) / N + 1 / (2 * N) := by
      field_simp [hN.ne']; ring
    have hmid : |x - ((j : ℝ) + 1 / 2) / N| ≤ 1 / (2 * N) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith [abs_nonneg (x - ((j : ℝ) + 1 / 2) / N)]⟩
  have hhd_le : ∀ n : ℕ,
      hausdorffDist (planarZigzagArc n) planarUnitSegment ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    intro n
    let N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by dsimp [N]; positivity
    refine hausdorffDist_le_of_mem_dist (by positivity) (fun v hv ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨j, hj, hv_j, hv1⟩ := hv
      have hj_le : (j : ℝ) + 1 ≤ N := by dsimp [N]; exact_mod_cast hj
      have hv0_Icc : v 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg j) hN.le).trans hv_j.1,
         hv_j.2.trans ((div_le_one hN).mpr hj_le)⟩
      have hv1_bds := htooth_height j hN hv_j
      rw [← hv1] at hv1_bds
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v 0, 0]
      refine ⟨w, ⟨hv0_Icc, rfl⟩, le_trans ?_ hv1_bds.2⟩
      rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      apply le_of_eq
      simp [w, Real.sqrt_sq_eq_abs, abs_of_nonneg hv1_bds.1]
    · obtain ⟨hw0, hw1⟩ := hw
      let j : ℕ := min ⌊w 0 * N⌋₊ n
      have hj_lt : j < n + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      have hw0_j : w 0 ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
        rcases le_or_gt ⌊w 0 * N⌋₊ n with hle | hgt
        · rw [show j = ⌊w 0 * N⌋₊ from min_eq_left hle]
          exact ⟨(div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hw0.1 hN.le)),
            (le_div_iff₀ hN).mpr (Nat.lt_floor_add_one _).le⟩
        · have hj_eq : j = n := min_eq_right hgt.le
          have hge : ((n : ℝ) + 1) ≤ w 0 * N := by
            have h2 : ((n + 1 : ℕ) : ℝ) ≤ (⌊w 0 * N⌋₊ : ℝ) := by exact_mod_cast hgt
            push_cast at h2; exact h2.trans (Nat.floor_le (mul_nonneg hw0.1 hN.le))
          have hw0_eq1 : w 0 = 1 := le_antisymm hw0.2 (by dsimp [N] at hge; nlinarith)
          rw [hj_eq, hw0_eq1]
          exact ⟨(div_le_one hN).mpr (by dsimp [N]; linarith),
            by dsimp [N]; rw [div_self hN.ne']⟩
      set y : ℝ := 1 / (2 * N) - |w 0 - ((j : ℝ) + 1 / 2) / N|
      have hy_bds : 0 ≤ y ∧ y ≤ 1 / (2 * N) := htooth_height j hN hw0_j
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w 0, y]
      have hv0 : v 0 = w 0 := rfl
      have hv1 : v 1 = y := rfl
      refine ⟨v, ⟨j, hj_lt, hw0_j, rfl⟩, le_trans ?_ hy_bds.2⟩
      rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      apply le_of_eq
      simp [hv0, hv1, hw1, Real.sqrt_sq_eq_abs, abs_of_nonneg hy_bds.1]
  have htend : Tendsto (fun n ↦ hausdorffDist (planarZigzagArc n) planarUnitSegment) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hausdorffDist_nonneg) hhd_le (by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using this)
  have hlt_liminf : μH[1] planarUnitSegment < liminf (fun n ↦ μH[1] (planarZigzagArc n)) atTop := by
    rw [hausdorffMeasure_planarUnitSegment]
    have hconst : (fun n ↦ μH[1] (planarZigzagArc n)) = fun _ ↦ ENNReal.ofReal √2 :=
      funext fun n ↦ (planarZigzagArc_properties n).2.2.2
    rw [hconst, liminf_const, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hsqrt2).mpr (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  exact ⟨planarZigzagArc_properties, htend, hausdorffMeasure_planarUnitSegment, hlt_liminf⟩

end Witnesses
end MeasureTheory

end
