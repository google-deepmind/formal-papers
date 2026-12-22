module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.HausdorffMeasure
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
public import TauCeti.Topology.Path.Variation

import PaperLib.MeasureTheory.Geometric.Kirchheim
import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.Path.Variation
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.EMetricSpace.CurveLength
import TauCeti.Topology.LocallyConnected

/-!
# Ważewski's Continuum Parametrization Theorem and One-Dimensional Hausdorff Measure

Formalization of Ważewski's continuum parametrization theorem on general metric Borel spaces,
curve-length identities, closure-boundary `μH[1]`-nullity for preconnected sets of finite length,
and planar tripod and hypothesis-sharpness witnesses:

1. **Connected distance and diameter bounds**: `IsPreconnected.dist_le_toReal_hausdorffMeasure`.
2. **Total variation and trace Hausdorff length**: `Path.hausdorffMeasure_range_le_eVariationOn`.
3. **Ważewski's continuum parametrization**.
4. **Closure-boundary `μH[1]`-nullity**.
5. **Planar tripod and sharpness witnesses**.

## References

- T. Ważewski (1927), *Kontinua prostowalne w związku z funkcjami i odwzorowaniami absolutnie
  ciągłymi*, Dodatek do Rocznika Polskiego Towarzystwa Matematycznego.
- L. Ambrosio and P. Tilli (2004), *Topics on Analysis in Metric Spaces*, Oxford Univ. Press, Ch. 4.
* Enrique G Alvarado, Louisa Catalano, Tomás Merchán, Lisa Naples, *Asymptotics of maximum
  distance minimizers*, arXiv:2309.08055 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Connected Distance and Diameter Lower Bounds -/

section ConnectedBounds

section EMetric
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {C : Set X} {x y : X}

/-- In an extended metric Borel space, `edist x y ≤ μH[1] C` for `x, y ∈ C` on connected `C`. -/
theorem IsConnected.edist_le_hausdorffMeasure (hC : IsConnected C) (hx : x ∈ C) (hy : y ∈ C) :
    edist x y ≤ μH[1] C := hC.isPreconnected.edist_le_hausdorffMeasure hx hy

/-- In an extended metric Borel space, `ediam C ≤ μH[1] C` when `C` is connected. -/
theorem IsConnected.ediam_le_hausdorffMeasure (hC : IsConnected C) : ediam C ≤ μH[1] C :=
  hC.isPreconnected.ediam_le_hausdorffMeasure
end EMetric

section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {C : Set X} {x y : X}

/-- `dist x y ≤ (μH[1] C).toReal` for `x, y ∈ C` when `C` is preconnected with `μH[1] C ≠ ∞`. -/
theorem IsPreconnected.dist_le_toReal_hausdorffMeasure (hC : IsPreconnected C)
    (hfin : μH[1] C ≠ ∞) (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ (μH[1] C).toReal := by
  rw [dist_edist]; exact ENNReal.toReal_mono hfin (hC.edist_le_hausdorffMeasure hx hy)

/-- `dist x y ≤ (μH[1] C).toReal` for `x, y ∈ C` when `C` is connected with `μH[1] C ≠ ∞`. -/
theorem IsConnected.dist_le_toReal_hausdorffMeasure (hC : IsConnected C)
    (hfin : μH[1] C ≠ ∞) (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ (μH[1] C).toReal :=
  hC.isPreconnected.dist_le_toReal_hausdorffMeasure hfin hx hy

/-- `Metric.diam C ≤ (μH[1] C).toReal` when `C` is preconnected with `μH[1] C ≠ ∞`. -/
theorem IsPreconnected.diam_le_toReal_hausdorffMeasure (hC : IsPreconnected C)
    (hfin : μH[1] C ≠ ∞) : diam C ≤ (μH[1] C).toReal :=
  diam_le_of_forall_dist_le ENNReal.toReal_nonneg fun _ hx _ hy ↦
    hC.dist_le_toReal_hausdorffMeasure hfin hx hy

/-- `Metric.diam C ≤ (μH[1] C).toReal` when `C` is connected with `μH[1] C ≠ ∞`. -/
theorem IsConnected.diam_le_toReal_hausdorffMeasure (hC : IsConnected C)
    (hfin : μH[1] C ≠ ∞) : diam C ≤ (μH[1] C).toReal :=
  hC.isPreconnected.diam_le_toReal_hausdorffMeasure hfin
end Metric
end ConnectedBounds

/-! ### 2. Variation and Hausdorff Measure of Curves and Injective Arcs -/

section VariationAndArcs
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- For any bundled path `γ : Path x y`, `μH[1] (Set.range γ) ≤ eVariationOn γ Set.univ`. -/
theorem Path.hausdorffMeasure_range_le_eVariationOn {x y : X} (γ : Path x y) :
    μH[1] (range γ) ≤ eVariationOn γ univ := by
  rw [← image_univ]; exact eVariationOn.hausdorffMeasure_image_le γ univ

/-- For any curve `γ : ℝ → X`, `μH[1] (γ '' Set.Icc a b) ≤ eVariationOn γ (Set.Icc a b)`. -/
theorem MeasureTheory.hausdorffMeasure_image_Icc_le_eVariationOn (γ : ℝ → X) (a b : ℝ) :
    μH[1] (γ '' Icc a b) ≤ eVariationOn γ (Icc a b) :=
  eVariationOn.hausdorffMeasure_image_le γ (Icc a b)

/-- If `γ : ℝ → X` is continuous and injective on `Set.Icc a b`,
`μH[1] (γ '' Set.Icc a b) = eVariationOn γ (Set.Icc a b)`. -/
theorem Set.InjOn.hausdorffMeasure_image_Icc_eq_eVariationOn {γ : ℝ → X} {a b : ℝ}
    (hinj : InjOn γ (Icc a b)) (hγ : ContinuousOn γ (Icc a b)) :
    μH[1] (γ '' Icc a b) = eVariationOn γ (Icc a b) :=
  (hγ.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Icc_self)).symm

private lemma path_extend_image_Icc {Y : Type*} [TopologicalSpace Y] {x y : Y} (γ : Path x y) :
    γ.extend '' Icc 0 1 = range γ := by
  ext z; simp only [mem_image, mem_Icc, mem_range]
  exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (γ.extend_apply ht).symm⟩,
    by rintro ⟨t, rfl⟩; exact ⟨t.val, t.property, γ.extend_apply t.property⟩⟩

/-- For injective `γ : Path x y`, `μH[1] (Set.range γ) = eVariationOn γ Set.univ`. -/
theorem Path.hausdorffMeasure_range_eq_eVariationOn_of_injective {x y : X} {γ : Path x y}
    (hinj : Injective γ) : μH[1] (range γ) = eVariationOn γ univ := by
  have hinj_ext : InjOn γ.extend (Icc 0 1) := fun s hs t ht hst ↦ by
    rw [γ.extend_apply hs, γ.extend_apply ht] at hst; exact congrArg Subtype.val (hinj hst)
  rw [← path_extend_image_Icc γ, ← γ.eVariationOn_extend]
  exact hinj_ext.hausdorffMeasure_image_Icc_eq_eVariationOn γ.continuous_extend.continuousOn

/-- An injective bundled path `γ : Path x y` has bounded variation on `Set.univ` iff
`μH[1] (Set.range γ) < ∞`. -/
theorem Path.boundedVariationOn_iff_hausdorffMeasure_range_lt_top {x y : X} {γ : Path x y}
    (hinj : Injective γ) : BoundedVariationOn γ univ ↔ μH[1] (range γ) < ∞ := by
  rw [BoundedVariationOn, Path.hausdorffMeasure_range_eq_eVariationOn_of_injective hinj,
    lt_top_iff_ne_top]
end VariationAndArcs

/-! ### 3. Ważewski's Continuum Parametrization Theorem -/

namespace MeasureTheory
section Wazewski

private lemma lipschitzWith_projIcc_zero_one : LipschitzWith 1 (projIcc (0 : ℝ) 1 zero_le_one) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, coe_projIcc, coe_projIcc]
    simpa using (((LipschitzWith.const 1).min LipschitzWith.id).const_max (0 : ℝ)).dist_le_mul x y

/-- Discrete / continuous Arzelà–Ascoli extraction on `I`. -/
private lemma exists_lipschitz_subseq_limit_unitInterval {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] (K : ℝ≥0) {g : ℕ → I → Y} {δ : ℕ → ℝ}
    (hδ_tendsto : Tendsto δ atTop (𝓝 0))
    (hg_osc : ∀ (k : ℕ) (s t : I), dist (g k s) (g k t) ≤ K * dist s t + δ k) :
    ∃ (f : I → Y) (φ : ℕ → ℕ), LipschitzWith K f ∧ StrictMono φ ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : I, dist (g (φ k) t) (f t) < ε := by
  let C : ℝ := (K : ℝ) + 1; have hC_pos : 0 < C := by positivity
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq I
  obtain ⟨h, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (x := fun k m ↦ g k (q m)) (fun _ ↦ mem_univ _)
  have hh_pt : ∀ m : ℕ, Tendsto (fun k ↦ g (φ k) (q m)) atTop (𝓝 (h m)) :=
    fun m ↦ ((continuous_apply m).tendsto h).comp hφ_lim
  have hh_lip : ∀ m₁ m₂ : ℕ, dist (h m₁) (h m₂) ≤ K * dist (q m₁) (q m₂) := fun m₁ m₂ ↦ by
    simpa using le_of_tendsto_of_tendsto ((hh_pt m₁).dist (hh_pt m₂))
      (tendsto_const_nhds.add (hδ_tendsto.comp hφ_mono.tendsto_atTop))
      (Filter.Eventually.of_forall fun k ↦ hg_osc (φ k) (q m₁) (q m₂))
  have hdense_seq : ∀ t : I, ∃ idx : ℕ → ℕ, Tendsto (fun j ↦ q (idx j)) atTop (𝓝 t) := fun t ↦ by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hq_dense.closure_eq ▸ mem_univ t)
    choose idx hidx using fun j ↦ mem_range.mp (hu_mem j)
    exact ⟨idx, by simpa only [hidx] using hu_lim⟩
  have hex_lim : ∀ t : I, ∃ y : Y,
      ∀ u : ℕ → ℕ, Tendsto (fun j ↦ q (u j)) atTop (𝓝 t) →
        Tendsto (fun j ↦ h (u j)) atTop (𝓝 y) := fun t ↦ by
    obtain ⟨idx₀, hidx₀_lim⟩ := hdense_seq t
    have hcauchy : CauchySeq (fun j ↦ h (idx₀ j)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hidx₀_lim.cauchySeq (ε / C) (div_pos hε hC_pos)
      refine ⟨M, fun i hi j hj ↦ ?_⟩
      calc dist (h (idx₀ i)) (h (idx₀ j))
          ≤ K * dist (q (idx₀ i)) (q (idx₀ j)) := hh_lip _ _
        _ ≤ C * dist (q (idx₀ i)) (q (idx₀ j)) := by
            dsimp [C]; nlinarith [dist_nonneg (x := q (idx₀ i)) (y := q (idx₀ j))]
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (hM i hi j hj) hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy; refine ⟨y, fun u hu ↦ ?_⟩
    have hdist0 : Tendsto (fun j ↦ dist (h (u j)) (h (idx₀ j))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ hh_lip (u j) (idx₀ j))
        (by simpa using (hu.dist hidx₀_lim).const_mul (K : ℝ))
    exact Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp hdist0 (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)] with j hj1 hj2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj1
      linarith [dist_triangle (h (u j)) (h (idx₀ j)) y]
  choose f hf using hex_lim; have hf_q : ∀ m : ℕ, f (q m) = h m := fun m ↦
    tendsto_nhds_unique (hf (q m) (fun _ ↦ m) tendsto_const_nhds) tendsto_const_nhds
  have hf_lip : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun s t ↦ by
    obtain ⟨is, his_lim⟩ := hdense_seq s; obtain ⟨it, hit_lim⟩ := hdense_seq t
    exact le_of_tendsto_of_tendsto ((hf s is his_lim).dist (hf t it hit_lim))
      ((his_lim.dist hit_lim).const_mul (K : ℝ))
      (Filter.Eventually.of_forall fun j ↦ hh_lip (is j) (it j))
  refine ⟨f, φ, hf_lip, hφ_mono, fun ε hε ↦ ?_⟩
  let η : ℝ := ε / (4 * C); have hη : 0 < η := div_pos hε (by positivity)
  have hcov_I : (univ : Set I) ⊆ ⋃ m : ℕ, ball (q m) η := fun t _ ↦ by
    obtain ⟨_, ⟨m, rfl⟩, htm⟩ := Metric.mem_closure_iff.mp (hq_dense.closure_eq ▸ mem_univ t) η hη
    exact mem_iUnion.mpr ⟨m, mem_ball.mpr htm⟩
  obtain ⟨M_set, hM_cov⟩ :=
    isCompact_univ.elim_finite_subcover (fun m ↦ ball (q m) η) (fun _ ↦ isOpen_ball) hcov_I
  have h_unif_M : ∀ᶠ k in atTop, ∀ m ∈ M_set, dist (g (φ k) (q m)) (f (q m)) < ε / 4 := by
    rw [Finset.eventually_all]; intro m _; rw [hf_q m]
    exact Metric.tendsto_nhds.mp (hh_pt m) (ε / 4) (by positivity)
  have hδ_small : ∀ᶠ k in atTop, δ (φ k) < ε / 4 :=
    (hδ_tendsto.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (by positivity))
  filter_upwards [h_unif_M, hδ_small] with k hkM hkδ t
  obtain ⟨m, hmM, htm⟩ := mem_iUnion₂.mp (hM_cov (mem_univ t))
  have htq : dist t (q m) < η := mem_ball.mp htm
  have hCη : C * η = ε / 4 := by dsimp [η]; field_simp [hC_pos.ne']
  have h1 : dist (g (φ k) t) (g (φ k) (q m)) < ε / 4 + ε / 4 := by
    have := hg_osc (φ k) t (q m)
    dsimp [C] at hCη; nlinarith [dist_nonneg (x := t) (y := q m), K.coe_nonneg]
  have h2 : dist (f (q m)) (f t) ≤ ε / 4 := by
    have := hf_lip.dist_le_mul (q m) t; rw [dist_comm (q m) t] at this
    dsimp [C] at hCη; nlinarith [dist_nonneg (x := t) (y := q m), K.coe_nonneg]
  linarith [hkM m hmM, dist_triangle (g (φ k) t) (g (φ k) (q m)) (f t),
    dist_triangle (g (φ k) (q m)) (f (q m)) (f t)]

private lemma exists_r_net_card_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Γ : Set X} (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) (hΓ_fin : μH[1] Γ ≠ ∞)
    (p₀ : Γ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset Γ, p₀ ∈ F ∧ (F.card : ℝ) ≤ 2 * (μH[1] Γ).toReal / r + 1 ∧
      ∀ z : Γ, ∃ x ∈ F, dist z x < r := by
  classical
  let L := (μH[1] Γ).toReal
  have hsep_card_le : ∀ S : Finset Γ, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) →
      (∃ z : Γ, ∀ x ∈ S, r ≤ dist z x) → S.card ≤ ⌊2 * L / r⌋₊ := by
    intro S hsep ⟨z, hz⟩
    have hball_le : ∀ x ∈ S, ENNReal.ofReal (r / 2) ≤ μH[1] (Γ ∩ ball x.val (r / 2)) :=
        fun x hx ↦ by
      have hrz : ENNReal.ofReal (r / 2) ≤ edist x.val z.val := by
        rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
        have hxz := hz x hx; rw [Subtype.dist_eq, dist_comm] at hxz; linarith
      simpa only [Metric.eball_ofReal] using
        hΓ_conn.isPreconnected.le_hausdorffMeasure_of_le_edist x.property z.property hrz
    have hdisj : (S : Set Γ).PairwiseDisjoint (fun x : Γ ↦ Γ ∩ ball x.val (r / 2)) :=
      fun x hx y hy hxy ↦ Disjoint.mono inter_subset_right inter_subset_right
        (Metric.ball_disjoint_ball (by
          have := hsep x hx y hy hxy; rw [Subtype.dist_eq] at this; linarith))
    have hsum : (S.card : ℝ≥0∞) * ENNReal.ofReal (r / 2) ≤ μH[1] Γ := by
      calc (S.card : ℝ≥0∞) * ENNReal.ofReal (r / 2)
          = ∑ _x ∈ S, ENNReal.ofReal (r / 2) := by simp
        _ ≤ ∑ x ∈ S, μH[1] (Γ ∩ ball x.val (r / 2)) := Finset.sum_le_sum hball_le
        _ = μH[1] (⋃ x ∈ S, Γ ∩ ball x.val (r / 2)) := (measure_biUnion_finset hdisj fun _ _ ↦
              hΓ_comp.isClosed.measurableSet.inter measurableSet_ball).symm
        _ ≤ μH[1] Γ := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    have hreal : (S.card : ℝ) * (r / 2) ≤ L :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal hΓ_fin]; exact hsum)
    refine Nat.le_floor ?_; rw [le_div_iff₀ hr]; linarith
  have hbuild : ∀ k : ℕ, ∃ S : Finset Γ, p₀ ∈ S ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) ∧ S.card ≤ k + 1 ∧
      (k + 1 ≤ S.card ∨ ∀ z : Γ, ∃ x ∈ S, dist z x < r) := by
    intro k; induction k with
    | zero =>
      refine ⟨{p₀}, Finset.mem_singleton_self p₀, ?_, by simp, Or.inl (by simp)⟩
      intro x hx y hy hxy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact (hxy rfl).elim
    | succ k ih =>
      obtain ⟨S, hp₀S, hsep, hcard, hor⟩ := ih; by_cases hcov : ∀ z : Γ, ∃ x ∈ S, dist z x < r
      · exact ⟨S, hp₀S, hsep, hcard.trans (Nat.le_succ _), Or.inr hcov⟩
      · push Not at hcov; obtain ⟨z, hz⟩ := hcov; have hnotMem : z ∉ S := fun hzS ↦
          (lt_irrefl (0 : ℝ)) (hr.trans_le (by simpa using hz z hzS))
        refine ⟨insert z S, Finset.mem_insert_of_mem hp₀S, ?_,
          by rw [Finset.card_insert_of_notMem hnotMem]; omega, ?_⟩
        · intro x hx y hy hxy; rcases Finset.mem_insert.mp hx with rfl | hxS <;>
            rcases Finset.mem_insert.mp hy with rfl | hyS
          exacts [(hxy rfl).elim, hz y hyS, by rw [dist_comm]; exact hz x hxS, hsep x hxS y hyS hxy]
        · rcases hor with hge | hcov'
          · left; rw [Finset.card_insert_of_notMem hnotMem]; omega
          · exact Or.inr fun w ↦ let ⟨x, hx, hwx⟩ := hcov' w; ⟨x, Finset.mem_insert_of_mem hx, hwx⟩
  obtain ⟨F, hp₀F, hsepF, hcardF, horF⟩ := hbuild ⌊2 * L / r⌋₊
  have hcard_real : (F.card : ℝ) ≤ 2 * L / r + 1 := by
    have hcard' : (F.card : ℝ) ≤ (⌊2 * L / r⌋₊ : ℝ) + 1 := by exact_mod_cast hcardF
    linarith [Nat.floor_le (show 0 ≤ 2 * L / r by positivity)]
  rcases horF with _ | hcov
  · by_cases hcov : ∀ z : Γ, ∃ x ∈ F, dist z x < r
    · exact ⟨F, hp₀F, hcard_real, hcov⟩
    · push Not at hcov; exact absurd (hsep_card_le F hsepF hcov) (by omega)
  · exact ⟨F, hp₀F, hcard_real, hcov⟩

private lemma exists_discrete_walk_on_net {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    {F : Finset Y} {p₀ : Y} (hp₀ : p₀ ∈ F) {r : ℝ} (hr : 0 < r)
    (hcov : ∀ z : Y, ∃ x ∈ F, dist z x < r) :
    ∃ (N : ℕ) (w : ℕ → Y), 1 ≤ N ∧ N ≤ 2 * F.card ∧ w 0 = p₀ ∧
      (∀ x ∈ F, ∃ i ≤ N, w i = x) ∧ ∀ i, dist (w i) (w (i + 1)) ≤ 2 * r := by
  classical
  have hstep : ∀ k : ℕ, k < F.card →
      ∃ (A : Finset Y) (m : ℕ) (w : ℕ → Y),
        A ⊆ F ∧ p₀ ∈ A ∧ A.card = k + 1 ∧ m = 2 * k ∧ w 0 = p₀ ∧
        (∀ j, m ≤ j → w j = p₀) ∧ (∀ x ∈ A, ∃ i ≤ m, w i = x) ∧
        ∀ i, dist (w i) (w (i + 1)) ≤ 2 * r := by
    intro k hk; induction k with
    | zero =>
      refine ⟨{p₀}, 0, fun _ ↦ p₀, Finset.singleton_subset_iff.mpr hp₀,
        Finset.mem_singleton_self p₀, by simp, rfl, rfl, fun _ _ ↦ rfl,
        fun x hx ↦ ⟨0, le_rfl, (Finset.mem_singleton.mp hx).symm⟩,
        fun _ ↦ by rw [dist_self]; positivity⟩
    | succ k ih =>
      obtain ⟨A, m, w, hAF, hp₀A, hAcard, hm_eq, hw0, hwend, hAvisit, hwstep⟩ :=
        ih (Nat.lt_of_succ_lt hk)
      obtain ⟨y₀, hy₀F, hy₀A⟩ := Finset.not_subset.mp fun hsub : F ⊆ A ↦ by
        have hle := Finset.card_le_card hsub; omega
      let U₁ : Set Y := ⋃ x ∈ A, ball x r; let U₂ : Set Y := ⋃ y ∈ F \ A, ball y r
      obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_univ U₁ U₂
        (isOpen_biUnion fun _ _ ↦ isOpen_ball) (isOpen_biUnion fun _ _ ↦ isOpen_ball)
        (fun z _ ↦ by
          obtain ⟨x, hxF, hzx⟩ := hcov z; by_cases hxA : x ∈ A
          · exact Or.inl (mem_biUnion hxA hzx)
          · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨hxF, hxA⟩) hzx))
        ⟨p₀, mem_univ _, mem_biUnion hp₀A (mem_ball_self hr)⟩
        ⟨y₀, mem_univ _, mem_biUnion (Finset.mem_sdiff.mpr ⟨hy₀F, hy₀A⟩) (mem_ball_self hr)⟩
      obtain ⟨a, haA, hza⟩ := mem_iUnion₂.mp hz₁; obtain ⟨b, hbFA, hzb⟩ := mem_iUnion₂.mp hz₂
      obtain ⟨hbF, hbA⟩ := Finset.mem_sdiff.mp hbFA; have hab : dist a b ≤ 2 * r := by
        have h1 := mem_ball.mp hza; have h2 := mem_ball.mp hzb; linarith [dist_triangle_left a b z]
      obtain ⟨i₀, hi₀, hwi₀⟩ := hAvisit a haA
      let w' : ℕ → Y := fun j ↦ if j ≤ i₀ then w j else if j = i₀ + 1 then b else w (j - 2)
      refine ⟨insert b A, m + 2, w', Finset.insert_subset_iff.mpr ⟨hbF, hAF⟩,
        Finset.mem_insert_of_mem hp₀A, by rw [Finset.card_insert_of_notMem hbA, hAcard], by omega,
        by simp [w', hw0], ?_, ?_, ?_⟩
      · intro j hj; simp only [w', show ¬ j ≤ i₀ by omega, show j ≠ i₀ + 1 by omega, ↓reduceIte]
        exact hwend (j - 2) (by omega)
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact ⟨i₀ + 1, by omega, by simp [w']⟩
        · obtain ⟨i, hi, rfl⟩ := hAvisit x hxA; by_cases hii₀ : i ≤ i₀
          · exact ⟨i, by omega, by simp [w', hii₀]⟩
          · exact ⟨i + 2, by omega, by
              simp [w', show ¬ i + 2 ≤ i₀ by omega, show i + 2 ≠ i₀ + 1 by omega]⟩
      · intro j; by_cases hj_lt : j < i₀
        · simpa [w', hj_lt.le, hj_lt] using hwstep j
        · by_cases hj_eq : j = i₀
          · subst hj_eq; simpa [w', le_rfl, show ¬ j + 1 ≤ j by omega, hwi₀] using hab
          · by_cases hj_eq1 : j = i₀ + 1
            · subst hj_eq1; simp only [w', show ¬ i₀ + 1 ≤ i₀ by omega, ↓reduceIte,
                show ¬ i₀ + 2 ≤ i₀ by omega, show i₀ + 2 ≠ i₀ + 1 by omega,
                show i₀ + 2 - 2 = i₀ by omega, hwi₀]
              rwa [dist_comm]
            · simp only [w', show ¬ j ≤ i₀ by omega, show j ≠ i₀ + 1 by omega,
                show ¬ j + 1 ≤ i₀ by omega, show j + 1 ≠ i₀ + 1 by omega, ↓reduceIte,
                show j + 1 - 2 = (j - 2) + 1 by omega]
              exact hwstep (j - 2)
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
  obtain ⟨A, m, w, hAF, -, hAcard, hm_eq, hw0, _, hAvisit, hwstep⟩ :=
    hstep (F.card - 1) (Nat.sub_lt hFpos zero_lt_one)
  have hAF_eq : A = F := Finset.eq_of_subset_of_card_le hAF (by omega)
  refine ⟨max m 1, w, le_max_right m 1, by omega, hw0, fun x hxF ↦ ?_, hwstep⟩
  obtain ⟨i, hi, rfl⟩ := hAvisit x (hAF_eq.symm ▸ hxF); exact ⟨i, hi.trans (le_max_left m 1), rfl⟩

private lemma dist_walk_le_mul {Y : Type*} [PseudoMetricSpace Y] {w : ℕ → Y} {c : ℝ}
    (hw : ∀ i, dist (w i) (w (i + 1)) ≤ c) :
    ∀ i j : ℕ, dist (w i) (w j) ≤ |(i : ℝ) - (j : ℝ)| * c := by
  have hmono : ∀ i k : ℕ, dist (w i) (w (i + k)) ≤ (k : ℝ) * c := fun i k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc dist (w i) (w (i + (k + 1)))
          ≤ dist (w i) (w (i + k)) + dist (w (i + k)) (w (i + k + 1)) := dist_triangle _ _ _
        _ ≤ (k : ℝ) * c + c := add_le_add ih (hw (i + k))
        _ = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring
  intro i j; rcases le_total i j with hij | hji
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hd : |(i : ℝ) - ((i + k : ℕ) : ℝ)| = (k : ℝ) := by
      push_cast; rw [show (i : ℝ) - ((i : ℝ) + k) = -(k : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)]
    rw [hd]; exact hmono i k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
    have hd : |((j + k : ℕ) : ℝ) - (j : ℝ)| = (k : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [hd, dist_comm]; exact hmono j k

/-- Coarse Lipschitz Peano surjection from `I` onto a compact connected subset `Γ` of finite
`μH[1]`. -/
private lemma exists_coarse_lipschitz_surjective {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {Γ : Set X} (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ)
    (hΓ_fin : μH[1] Γ ≠ ∞) :
    ∃ (K₀ : ℝ≥0) (f₀ : I → Γ), LipschitzWith K₀ f₀ ∧ Surjective f₀ := by
  classical
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_comp
  have : ConnectedSpace Γ := isConnected_iff_connectedSpace.mp hΓ_conn
  let p₀ : Γ := ⟨hΓ_conn.nonempty.some, hΓ_conn.nonempty.some_mem⟩
  let L : ℝ := (μH[1] Γ).toReal; have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  let C₀ : ℝ := 8 * L + 6; have hC₀_nonneg : 0 ≤ C₀ := by positivity
  let K₀ : ℝ≥0 := Real.toNNReal C₀; let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun _ ↦ by positivity
  have hr_le_one : ∀ k : ℕ, r k ≤ 1 := fun _ ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hp₀F hFcard hFcov using fun k ↦ exists_r_net_card_le hΓ_comp hΓ_conn hΓ_fin p₀ (hr_pos k)
  choose N w hN_ge_one hN_le _ hw_visit hw_step using fun k ↦
    exists_discrete_walk_on_net (hp₀F k) (hr_pos k) (hFcov k)
  have h2rN : ∀ k : ℕ, 2 * r k * (N k : ℝ) ≤ C₀ := fun k ↦ by
    have hNk : (N k : ℝ) ≤ 2 * (F k).card := by exact_mod_cast hN_le k
    have h1 : 2 * r k * (N k : ℝ) ≤ 2 * r k * (2 * (2 * L / r k + 1)) := by
      gcongr; exact hNk.trans (by linarith [hFcard k])
    have h2 : 2 * r k * (2 * (2 * L / r k + 1)) = 8 * L + 4 * r k := by
      have hrne := (hr_pos k).ne'; field_simp [hrne]; ring
    linarith [hr_le_one k]
  let idx : ℕ → I → ℕ := fun k t ↦ min ⌊(N k : ℝ) * (t : ℝ)⌋₊ (N k)
  let g : ℕ → I → Γ := fun k t ↦ w k (idx k t); have hidx_dist : ∀ (k : ℕ) (s t : I),
      |(idx k s : ℝ) - (idx k t : ℝ)| ≤ (N k : ℝ) * dist s t + 1 := by
    intro k s t; wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm, dist_comm]; exact this t s (le_of_not_ge hst)
    have hmono : idx k s ≤ idx k t :=
      min_le_min_right (N k) (Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmono))]
    have hidx_eq : ∀ u : I, idx k u = ⌊(N k : ℝ) * (u : ℝ)⌋₊ := fun u ↦
      min_eq_left (Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) u.property.2))
    have ha_gt : (N k : ℝ) * (s : ℝ) < (idx k s : ℝ) + 1 := by
      rw [hidx_eq s]; exact Nat.lt_floor_add_one _
    have hb_le : (idx k t : ℝ) ≤ (N k : ℝ) * (t : ℝ) := by
      rw [hidx_eq t]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.property.1)
    have hsd : dist s t = (t : ℝ) - s := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]
    rw [hsd]; linarith
  have hg_osc : ∀ (k : ℕ) (s t : I),
      dist (g k s) (g k t) ≤ (K₀ : ℝ) * dist s t + 2 * r k := fun k s t ↦ by
    rw [Real.coe_toNNReal C₀ hC₀_nonneg]
    calc dist (g k s) (g k t)
        ≤ |(idx k s : ℝ) - (idx k t : ℝ)| * (2 * r k) := dist_walk_le_mul (hw_step k) _ _
      _ ≤ ((N k : ℝ) * dist s t + 1) * (2 * r k) := by gcongr; exact hidx_dist k s t
      _ = (2 * r k * (N k : ℝ)) * dist s t + 2 * r k := by ring
      _ ≤ C₀ * dist s t + 2 * r k := by gcongr; exact h2rN k
  obtain ⟨f₀, φ, hf₀_lip, hφ_mono, hf₀_unif⟩ :=
    exists_lipschitz_subseq_limit_unitInterval K₀ (by simpa using hr_tendsto.const_mul 2) hg_osc
  refine ⟨K₀, f₀, hf₀_lip, fun z ↦ ?_⟩
  have hclosed_range : IsClosed (range f₀) := (isCompact_range hf₀_lip.continuous).isClosed
  change z ∈ range f₀; rw [← hclosed_range.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨k, hkunif, hkr⟩ := ((hf₀_unif (ε / 2) (half_pos hε)).and
    ((hr_tendsto.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨x, hxF, hzx⟩ := hFcov (φ k) z; obtain ⟨i, hiN, hwi⟩ := hw_visit (φ k) x hxF
  have hNpos : (0 : ℝ) < N (φ k) := by exact_mod_cast hN_ge_one (φ k)
  let t₀ : I := ⟨(i : ℝ) / N (φ k), div_nonneg (Nat.cast_nonneg _) hNpos.le,
    (div_le_one hNpos).mpr (by exact_mod_cast hiN)⟩
  have hgt₀ : g (φ k) t₀ = x := by
    dsimp only [g, idx, t₀]
    rw [mul_div_cancel₀ _ hNpos.ne', Nat.floor_natCast, min_eq_left hiN, hwi]
  refine ⟨f₀ t₀, mem_range_self t₀, ?_⟩
  have h1 := hkunif t₀; rw [hgt₀] at h1; change r (φ k) < ε / 2 at hkr
  linarith [dist_triangle z x (f₀ t₀)]

/-- Every compact connected subset `Γ` of a metric Borel space with `μH[1] Γ ≠ ∞` is
path-connected. -/
theorem isPathConnected_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Set X}
    (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) (hΓ_fin : μH[1] Γ ≠ ∞) :
    IsPathConnected Γ := by
  obtain ⟨_, f₀, hf₀_lip, hf₀_surj⟩ := exists_coarse_lipschitz_surjective hΓ_comp hΓ_conn hΓ_fin
  refine ⟨hΓ_conn.nonempty.some, hΓ_conn.nonempty.some_mem, fun y hy ↦ ?_⟩
  obtain ⟨s, hs⟩ := hf₀_surj ⟨hΓ_conn.nonempty.some, hΓ_conn.nonempty.some_mem⟩
  obtain ⟨t, ht⟩ := hf₀_surj ⟨y, hy⟩; let φ : I → I := fun u ↦ ⟨(s : ℝ) * (1 - u) + (t : ℝ) * u,
    ⟨by nlinarith [s.property.1, t.property.1, u.property.1, u.property.2], by nlinarith
        [s.property.2, t.property.2, u.property.1, u.property.2]⟩⟩
  refine ⟨{ toFun := fun u ↦ (f₀ (φ u) : X)
            continuous_toFun := continuous_subtypeVal.comp
              (hf₀_lip.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
            source' := ?_, target' := ?_ }, fun u ↦ (f₀ (φ u)).property⟩
  · rw [show φ 0 = s by ext; simp [φ], hs]
  · rw [show φ 1 = t by ext; simp [φ], ht]

private lemma locallyConnectedSpace_unitInterval : LocallyConnectedSpace I := by
  rw [locallyConnectedSpace_iff_connected_subsets]; intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball x ε, ball_mem_nhds x hε, ?_, hball⟩; have heq : (ball x ε : Set I) =
      projIcc 0 1 zero_le_one '' (Icc (0 : ℝ) 1 ∩ ball (x : ℝ) ε) := by
    ext y; simp only [mem_ball, Subtype.dist_eq, mem_image, mem_inter_iff]
    exact ⟨fun hy ↦ ⟨y.val, ⟨y.property, hy⟩, projIcc_of_mem zero_le_one y.property⟩,
      by rintro ⟨r, ⟨hrI, hrε⟩, rfl⟩; rwa [projIcc_of_mem zero_le_one hrI]⟩
  rw [heq]; exact ((convex_Icc (0 : ℝ) 1).inter (convex_ball (x : ℝ) ε)).isPreconnected.image _
    lipschitzWith_projIcc_zero_one.continuous.continuousOn

/-- Every compact connected subset `Γ` of a metric Borel space with `μH[1] Γ ≠ ∞` is locally
connected in the subspace topology. -/
theorem locallyConnectedSpace_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Set X}
    (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) (hΓ_fin : μH[1] Γ ≠ ∞) :
    LocallyConnectedSpace Γ := by
  have : LocallyConnectedSpace I := locallyConnectedSpace_unitInterval
  obtain ⟨_, f₀, hf₀_lip, hf₀_surj⟩ := exists_coarse_lipschitz_surjective hΓ_comp hΓ_conn hΓ_fin
  exact TauCeti.locallyConnectedSpace_of_continuous_surjective hf₀_lip.continuous hf₀_surj

private structure TreeLoopApprox {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (Γ : Set X) (x₀ : X) where
  loop : Path x₀ x₀
  range_sub : range loop ⊆ Γ
  var_le : eVariationOn loop univ ≤ 2 * μH[1] (range loop)

private noncomputable def treeLoopStep {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {Γ : Set X} (hΓ_path : IsPathConnected Γ) {x₀ : X} (hx₀ : x₀ ∈ Γ)
    (T : TreeLoopApprox Γ x₀) {z : X} (hz : z ∈ Γ) :
    {T' : TreeLoopApprox Γ x₀ // range T.loop ⊆ range T'.loop ∧ z ∈ range T'.loop ∧
      (z ∉ range T.loop → ∃ (p : X) (α : Path p z), p ≠ z ∧
        Injective α ∧ range α ⊆ Γ ∧ range T'.loop = range T.loop ∪ range α)} := by
  classical
  by_cases hz_mem : z ∈ range T.loop
  · exact ⟨T, Subset.rfl, hz_mem, fun h ↦ (h hz_mem).elim⟩
  · have hT_closed : IsClosed (range T.loop) := (isCompact_range T.loop.continuous).isClosed
    let hjoin := hΓ_path.joinedIn z hz x₀ hx₀; let β : Path z x₀ := hjoin.somePath
    have hβ_range : range β ⊆ Γ := range_subset_iff.mpr (JoinedIn.somePath_mem hjoin)
    have hne : (range β ∩ range T.loop).Nonempty :=
      ⟨x₀, β.target_mem_range, T.loop.source_mem_range⟩
    let τ : I := β.firstHit hT_closed hne; let p : X := β τ
    have hp_mem : p ∈ range T.loop := β.firstHit_mem hT_closed hne
    have hpz_ne : p ≠ z := fun hpz ↦ hz_mem (hpz ▸ hp_mem)
    let pref : Path p z := ((β.subpath 0 τ).symm).cast rfl β.source.symm
    have hpref_sub : range pref ⊆ range β := by
      rintro _ ⟨u, rfl⟩; simp only [pref, Path.cast_coe, Path.symm_apply]; exact mem_range_self _
    have hpref_inter : range pref ∩ range T.loop ⊆ {p} := by
      rintro w ⟨⟨u, rfl⟩, hwT⟩; simp only [pref, Path.cast_coe, Path.symm_apply] at hwT ⊢
      have hu1 := (β.subpath_zero_firstHit_mem_iff hT_closed hne hz_mem (σ u)).mp hwT
      change (β.subpath 0 τ) (σ u) ∈ {p}; rw [hu1, (β.subpath 0 τ).target]; exact mem_singleton p
    let hex_arc := Path.exists_injective_of_ne hpz_ne pref; let α : Path p z := hex_arc.choose
    have hα_inj := hex_arc.choose_spec.1; have hα_sub := hex_arc.choose_spec.2
    have hα_Γ : range α ⊆ Γ := hα_sub.trans (hpref_sub.trans hβ_range)
    have hα_inter : range T.loop ∩ range α = {p} := Subset.antisymm
      (fun w ⟨hwT, hwα⟩ ↦ hpref_inter ⟨hα_sub hwα, hwT⟩)
      (by rintro w rfl; exact ⟨hp_mem, α.source_mem_range⟩)
    let s₀ : I := hp_mem.choose; have hs₀ : T.loop s₀ = p := hp_mem.choose_spec
    have h0s₀ : (0 : I) ≤ s₀ := s₀.property.1; have hs₀1 : s₀ ≤ (1 : I) := s₀.property.2
    let leftP : Path x₀ (T.loop s₀) := (T.loop.subpath 0 s₀).cast T.loop.source.symm rfl
    let midP : Path (T.loop s₀) (T.loop s₀) := (α.trans α.symm).cast hs₀ hs₀
    let rightP : Path (T.loop s₀) x₀ := (T.loop.subpath s₀ 1).cast rfl T.loop.target.symm
    let w' : Path x₀ x₀ := (leftP.trans midP).trans rightP
    have hrange_lr : range leftP ∪ range rightP = range T.loop := by
      rw [show ⇑leftP = T.loop ∘ Icc.convexComb 0 s₀ from rfl,
        show ⇑rightP = T.loop ∘ Icc.convexComb s₀ 1 from rfl, range_comp, range_comp,
        Path.range_subpathAux, Path.range_subpathAux, uIcc_of_le h0s₀, uIcc_of_le hs₀1,
        ← image_union, Icc_union_Icc_eq_Icc h0s₀ hs₀1, ← unitInterval.univ_eq_Icc, image_univ]
    have hrange_w' : range w' = range T.loop ∪ range α := by
      have hmid : range midP = range α := by
        change range ⇑(α.trans α.symm) = range α; rw [Path.trans_range, Path.symm_range, union_self]
      calc range w' = (range leftP ∪ range rightP) ∪ range midP := by
            simp [w', Path.trans_range]; ac_rfl
        _ = range T.loop ∪ range α := by rw [hrange_lr, hmid]
    have hvar_w' : eVariationOn w' univ ≤ 2 * μH[1] (range w') := by
      have hvar_lr :
          eVariationOn leftP univ + eVariationOn rightP univ = eVariationOn T.loop univ := by
        simp only [leftP, rightP, Path.cast_coe, Path.eVariationOn_subpath, uIcc_of_le h0s₀,
          uIcc_of_le hs₀1]
        simpa only [univ_inter, ← unitInterval.univ_eq_Icc] using
          eVariationOn.Icc_add_Icc T.loop (s := univ) (a := (0 : I)) (b := s₀) (c := (1 : I))
            h0s₀ hs₀1 (mem_univ s₀)
      have hvar_mid : eVariationOn midP univ = 2 * μH[1] (range α) := by
        simp only [midP, Path.cast_coe, Path.eVariationOn_trans, Path.eVariationOn_symm, two_mul]
        rw [Path.hausdorffMeasure_range_eq_eVariationOn_of_injective hα_inj]
      have hmeas_union :
          μH[1] (range T.loop ∪ range α) = μH[1] (range T.loop) + μH[1] (range α) := by
        have := Measure.nullSingletonClass_hausdorff X (show (0 : ℝ) < 1 by norm_num)
        have h := measure_union_add_inter (μ := μH[1]) (range T.loop)
          (isCompact_range α.continuous).isClosed.measurableSet
        rwa [hα_inter, measure_singleton, add_zero] at h
      calc eVariationOn w' univ
          = (eVariationOn leftP univ + eVariationOn rightP univ) + eVariationOn midP univ := by
              simp [w', Path.eVariationOn_trans]; ac_rfl
        _ = eVariationOn T.loop univ + 2 * μH[1] (range α) := by rw [hvar_lr, hvar_mid]
        _ ≤ 2 * (μH[1] (range T.loop) + μH[1] (range α)) := by
              rw [mul_add]; gcongr; exact T.var_le
        _ = 2 * μH[1] (range w') := by rw [hrange_w', hmeas_union]
    refine ⟨⟨w', hrange_w' ▸ union_subset T.range_sub hα_Γ, hvar_w'⟩,
      by change range T.loop ⊆ range w'; rw [hrange_w']; exact subset_union_left,
      by change z ∈ range w'; rw [hrange_w']; exact Or.inr α.target_mem_range,
      fun _ ↦ ⟨p, α, hpz_ne, hα_inj, hα_Γ, hrange_w'⟩⟩

private lemma exists_tree_loop_seq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Γ : Set X} (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) (hΓ_fin : μH[1] Γ ≠ ∞) :
    ∃ (z : ℕ → Γ) (T : ℕ → TreeLoopApprox Γ (z 0).val),
      DenseRange z ∧ range (T 0).loop = {(z 0).val} ∧
      (∀ n, range (T n).loop ⊆ range (T (n + 1)).loop) ∧
      (∀ k n, k ≤ n → (z k).val ∈ range (T n).loop) ∧
      (∀ n, range (T (n + 1)).loop = range (T n).loop ∨
        ∃ (p : X) (α : Path p (z (n + 1)).val), p ≠ (z (n + 1)).val ∧
          Injective α ∧ range α ⊆ Γ ∧ range (T (n + 1)).loop = range (T n).loop ∪ range α) := by
  classical
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_comp
  have : Nonempty Γ := hΓ_conn.nonempty.to_subtype
  obtain ⟨z, hz_dense⟩ := TopologicalSpace.exists_dense_seq Γ
  have hΓ_path := isPathConnected_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
    hΓ_comp hΓ_conn hΓ_fin
  let T₀ : TreeLoopApprox Γ (z 0).val :=
    { loop := Path.refl (z 0).val, range_sub := by simp [(z 0).property], var_le := by simp }
  let T : ℕ → TreeLoopApprox Γ (z 0).val := fun n ↦
    Nat.recOn n T₀ (fun m Tm ↦ (treeLoopStep hΓ_path (z 0).property Tm (z (m + 1)).property).val)
  have hmono : ∀ n, range (T n).loop ⊆ range (T (n + 1)).loop := fun n ↦
    (treeLoopStep hΓ_path (z 0).property (T n) (z (n + 1)).property).property.1
  refine ⟨z, T, hz_dense, by simp [T, T₀], hmono, fun k n hkn ↦ ?_, fun n ↦ ?_⟩
  · induction hkn with
    | refl =>
      cases k with
      | zero => exact (T 0).loop.source_mem_range
      | succ m =>
        exact (treeLoopStep hΓ_path (z 0).property (T m) (z (m + 1)).property).property.2.1
    | step _ ih => exact hmono _ ih
  · by_cases hz_in : (z (n + 1)).val ∈ range (T n).loop
    · left; change range (treeLoopStep hΓ_path (z 0).property (T n) (z (n +
        1)).property).val.loop = _
      simp only [treeLoopStep, hz_in, ↓reduceDIte]
    · right; exact (treeLoopStep hΓ_path (z 0).property (T n) (z (n +
        1)).property).property.2.2 hz_in

/-- **Ważewski's Continuum Parametrization Theorem**: every compact connected subset `Γ` of a
metric Borel space with `μH[1] Γ ≠ ∞` admits a closed Lipschitz curve `γ : ℝ → X` with Lipschitz
constant `2 * (μH[1] Γ).toNNReal`, `γ 0 = γ 1`, `γ '' Set.Icc 0 1 = Γ`, and
`eVariationOn γ (Set.Icc 0 1) ≤ 2 * μH[1] Γ`. -/
theorem exists_lipschitzWith_surjOn_Icc_of_isCompact_isConnected
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Set X}
    (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) (hΓ_fin : μH[1] Γ ≠ ∞) :
    ∃ γ : ℝ → X, LipschitzWith (2 * (μH[1] Γ).toNNReal) γ ∧
      γ 0 = γ 1 ∧ γ '' Icc 0 1 = Γ ∧ eVariationOn γ (Icc 0 1) ≤ 2 * μH[1] Γ := by
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_comp
  have : Nonempty Γ := hΓ_conn.nonempty.to_subtype
  obtain ⟨z, T, hz_dense, _, _, hz_mem, _⟩ := exists_tree_loop_seq hΓ_comp hΓ_conn hΓ_fin
  let K : ℝ≥0 := 2 * (μH[1] Γ).toNNReal
  have hvar_le_Γ : ∀ n, eVariationOn (T n).loop univ ≤ 2 * μH[1] Γ := fun n ↦
    (T n).var_le.trans (by gcongr; exact (T n).range_sub)
  have hbv : ∀ n, BoundedVariationOn (T n).loop univ := fun n ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hΓ_fin) (hvar_le_Γ n)
  let c : ℕ → Path (z 0).val (z 0).val := fun n ↦ (T n).loop.constantSpeed (hbv n)
  have hc_range : ∀ n, range (c n) = range (T n).loop :=
    fun n ↦ (T n).loop.range_constantSpeed (hbv n)
  let g : ℕ → I → Γ := fun n u ↦ ⟨c n u, (T n).range_sub (hc_range n ▸ mem_range_self u)⟩
  have hg_lip : ∀ n, LipschitzWith K (g n) := fun n ↦ by
    have hK_le : Real.toNNReal (eVariationOn (T n).loop univ).toReal ≤ K := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hΓ_fin) (hvar_le_Γ n)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1; apply Real.toNNReal_le_iff_le_coe.mpr
      simpa only [K, NNReal.coe_mul, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal] using h1
    exact LipschitzWith.of_dist_le_mul fun u v ↦
      (((T n).loop.lipschitzWith_constantSpeed (hbv n)).weaken hK_le).dist_le_mul u v
  obtain ⟨f_lim, φ, hf_lip, hφ_mono, hf_unif⟩ :=
    exists_lipschitz_subseq_limit_unitInterval K (δ := fun _ ↦ 0) tendsto_const_nhds
      (fun k s t ↦ by simpa using (hg_lip k).dist_le_mul s t)
  have hf_end : ∀ t : I, (∀ n, g n t = z 0) → f_lim t = z 0 := fun t ht ↦
    eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨k, hk⟩ := (hf_unif ε hε).exists
      have h := hk t; rw [ht (φ k), dist_comm] at h; exact h.le
  have hf_surj : Surjective f_lim := by
    have hcl : IsClosed (range f_lim) := (isCompact_range hf_lip.continuous).isClosed
    have hdense_sub : range z ⊆ range f_lim := by
      rintro _ ⟨m, rfl⟩; rw [← hcl.closure_eq, Metric.mem_closure_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf_unif ε hε); let k := max m N
      obtain ⟨t, ht⟩ : (z m).val ∈ range (c (φ k)) := by
        rw [hc_range]; exact hz_mem m (φ k) ((le_max_left m N).trans (hφ_mono.id_le k))
      refine ⟨f_lim t, mem_range_self t, ?_⟩
      simpa only [show g (φ k) t = z m from Subtype.ext ht] using hN k (le_max_right m N) t
    intro y; change y ∈ range f_lim
    exact hcl.closure_eq ▸ closure_mono hdense_sub (hz_dense.closure_eq ▸ mem_univ y)
  let γ : ℝ → X := ((Subtype.val : Γ → X) ∘ f_lim) ∘ projIcc 0 1 zero_le_one
  refine ⟨γ, by simpa [γ] using
      ((LipschitzWith.subtypeVal Γ).comp hf_lip).comp lipschitzWith_projIcc_zero_one, ?_, ?_, ?_⟩
  · have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    simp only [γ, comp_apply, h0, h1, hf_end 0 fun n ↦ Subtype.ext (c n).source,
      hf_end 1 fun n ↦ Subtype.ext (c n).target]
  · ext x; simp only [γ, comp_apply, mem_image, mem_Icc]
    refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ (f_lim _).property, fun hx ↦ ?_⟩; obtain ⟨u, hu⟩ := hf_surj ⟨x, hx⟩
    exact ⟨u.val, u.property, by rw [projIcc_of_mem zero_le_one u.property, hu]⟩
  · calc eVariationOn γ (Icc 0 1)
        = eVariationOn ((Subtype.val : Γ → X) ∘ f_lim) (projIcc 0 1 zero_le_one '' Icc 0 1) :=
            eVariationOn.comp_eq_of_monotoneOn _ _ ((monotone_projIcc zero_le_one).monotoneOn _)
      _ ≤ eVariationOn ((Subtype.val : Γ → X) ∘ f_lim) univ := eVariationOn.mono _ (subset_univ _)
      _ ≤ K := by simpa using
        ((LipschitzWith.subtypeVal Γ).comp hf_lip).lipschitzOnWith.eVariationOn_unitInterval_le
      _ = 2 * μH[1] Γ := by
            simp only [K, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hΓ_fin]

/-- For compact connected `Γ`, `μH[1] Γ < ∞` iff `Γ = γ '' Set.Icc 0 1` for some Lipschitz `γ`. -/
theorem hausdorffMeasure_lt_top_iff_exists_lipschitzWith_surjOn_Icc
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Set X}
    (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) :
    μH[1] Γ < ∞ ↔ ∃ (K : ℝ≥0) (γ : ℝ → X), LipschitzWith K γ ∧ γ '' Icc 0 1 = Γ := by
  refine ⟨fun hlt ↦ let ⟨γ, hlip, _, himg, _⟩ :=
    exists_lipschitzWith_surjOn_Icc_of_isCompact_isConnected hΓ_comp hΓ_conn hlt.ne
    ⟨2 * (μH[1] Γ).toNNReal, γ, hlip, himg⟩, ?_⟩
  rintro ⟨K, γ, hlip, rfl⟩
  calc μH[1] (γ '' Icc 0 1) ≤ (K : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (0 : ℝ) 1) :=
        hlip.hausdorffMeasure_image_le zero_le_one (Icc 0 1)
    _ = K := by rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]; norm_num
    _ < ∞ := ENNReal.coe_lt_top

/-- `Γ` is compact, connected, and `μH[1] Γ < ∞` iff `Γ = γ '' Set.Icc 0 1` for Lipschitz `γ`. -/
theorem isCompact_and_isConnected_and_hausdorffMeasure_lt_top_iff
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Set X} :
    IsCompact Γ ∧ IsConnected Γ ∧ μH[1] Γ < ∞ ↔
      ∃ (K : ℝ≥0) (γ : ℝ → X), LipschitzWith K γ ∧ γ '' Icc 0 1 = Γ := by
  refine ⟨fun ⟨hcomp, hconn, hlt⟩ ↦
      (hausdorffMeasure_lt_top_iff_exists_lipschitzWith_surjOn_Icc hcomp hconn).mp hlt, ?_⟩
  rintro ⟨K, γ, hlip, rfl⟩
  have hcomp : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image hlip.continuous
  have hconn : IsConnected (γ '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image γ hlip.continuous.continuousOn
  exact ⟨hcomp, hconn,
    (hausdorffMeasure_lt_top_iff_exists_lipschitzWith_surjOn_Icc hcomp hconn).mpr ⟨K, γ, hlip, rfl⟩⟩

/-- Compact connected `Γ` with `μH[1] Γ ≠ ∞` is countably `1`-rectifiable. -/
theorem countablyRectifiable_one_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Set X}
    (hΓ_comp : IsCompact Γ) (hΓ_conn : IsConnected Γ) (hΓ_fin : μH[1] Γ ≠ ∞) :
    TauCeti.CountablyRectifiable 1 Γ := by
  obtain ⟨γ, hlip, -, himg, -⟩ :=
    exists_lipschitzWith_surjOn_Icc_of_isCompact_isConnected hΓ_comp hΓ_conn hΓ_fin
  let coord : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v 0
  have hcoord_lip : LipschitzWith 1 coord := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (u - v) 0
  have hf_img : (γ ∘ coord) '' {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Icc (0 : ℝ) 1} = Γ := by
    rw [← himg]; ext x; simp only [comp_apply, coord, mem_image, mem_ofPred_eq]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v 0, hv, rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨EuclideanSpace.single 0 t, by simpa using ht, by simp⟩⟩
  rw [← hf_img]
  exact TauCeti.CountablyRectifiable.of_lipschitzOnWith (hlip.comp hcoord_lip).lipschitzOnWith
end Wazewski
end MeasureTheory

/-! ### 4. Closure-Boundary Nullity for Preconnected Sets of Finite Length -/

section ClosureNullity

private lemma hausdorffMeasure_closure_diff_eq_zero_of_nullMeasurableSet
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {C M : Set X}
    (hC : IsPreconnected C) (hM_sub : C ⊆ M) (hM_meas : NullMeasurableSet M μH[1])
    (hM_fin : μH[1] M ≠ ∞) : μH[1] (closure C \ M) = 0 := by
  by_cases hsub : C.Subsingleton
  · rw [hsub.isClosed.closure_eq]
    exact measure_mono_null (fun _ hx ↦ (hx.2 (hM_sub hx.1)).elim) measure_empty
  obtain ⟨p, hpC, q, hqC, hpq⟩ := not_subsingleton_iff.mp hsub
  let d₀ : ℝ := dist p q; have hd₀ : 0 < d₀ := dist_pos.mpr hpq
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by norm_num)
  have hlow : ∀ x ∈ closure C, ∀ r ∈ Ioo (0 : ℝ) (d₀ / 2),
      c₀ ≤ μH[1] (M ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (1 : ℝ) := by
    intro x hx r ⟨hr0, hrd⟩
    obtain ⟨z, hzC, hxz⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr0)
    obtain ⟨w, hwC, hxw⟩ : ∃ w ∈ C, d₀ / 2 ≤ dist x w := by
      have htri : d₀ ≤ dist x p + dist x q := by
        simpa only [d₀, dist_comm x p] using dist_triangle p x q
      rcases le_total (d₀ / 2) (dist x p) with hp | hp
      exacts [⟨p, hpC, hp⟩, ⟨q, hqC, by linarith⟩]
    have hrzw : ENNReal.ofReal (r / 2) ≤ edist z w := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle x z w])
    have hmeas_ball : ENNReal.ofReal (r / 2) ≤ μH[1] (M ∩ closedBall x r) := by
      have h1 := hC.le_hausdorffMeasure_of_le_edist hzC hwC hrzw; rw [Metric.eball_ofReal] at h1
      refine h1.trans (measure_mono fun u ⟨huC, huz⟩ ↦ ⟨hM_sub huC, ?_⟩)
      rw [mem_closedBall]; linarith [mem_ball.mp huz, dist_triangle u z x, dist_comm x z]
    rw [ENNReal.rpow_one, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top)]
    rwa [show c₀ * ENNReal.ofReal (2 * r) = ENNReal.ofReal (r / 2) by
      dsimp only [c₀]; rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring]
  have hae := TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div hM_meas hM_fin
  rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae] with x hx ⟨hxcl, hxM⟩
  obtain ⟨r, hr1, hr2⟩ :=
    (((hx hxM).eventually (gt_mem_nhds hc₀_pos)).and (Ioo_mem_nhdsGT (half_pos hd₀))).exists
  exact hr1.not_ge (hlow x hxcl r hr2)

/-- In a metric Borel space, `μH[1] (closure C) = μH[1] C` for any preconnected set `C`
unconditionally (with no measurability, finiteness, or completeness assumptions). -/
theorem IsPreconnected.hausdorffMeasure_closure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {C : Set X} (hC : IsPreconnected C) : μH[1] (closure C) = μH[1] C := by
  rcases eq_or_ne (μH[1] C) ∞ with htop | hfin
  · rw [htop]; exact top_unique (htop ▸ measure_mono subset_closure)
  refine le_antisymm ?_ (measure_mono subset_closure)
  let M : Set X := toMeasurable μH[1] C; have hM_eq : μH[1] M = μH[1] C := measure_toMeasurable C
  have hnull : μH[1] (closure C \ M) = 0 :=
    hausdorffMeasure_closure_diff_eq_zero_of_nullMeasurableSet hC (subset_toMeasurable μH[1] C)
      (measurableSet_toMeasurable μH[1] C).nullMeasurableSet (hM_eq ▸ hfin)
  calc μH[1] (closure C)
      ≤ μH[1] (M ∪ (closure C \ M)) := measure_mono fun x hx ↦ by
          by_cases hxM : x ∈ M; exacts [Or.inl hxM, Or.inr ⟨hx, hxM⟩]
    _ ≤ μH[1] M + μH[1] (closure C \ M) := measure_union_le _ _
    _ = μH[1] C := by rw [hM_eq, hnull, add_zero]

/-- In a metric Borel space, `μH[1] (closure C) = μH[1] C` for any connected set `C`. -/
theorem IsConnected.hausdorffMeasure_closure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {C : Set X} (hC : IsConnected C) : μH[1] (closure C) = μH[1] C :=
  hC.isPreconnected.hausdorffMeasure_closure

private lemma exists_positive_volume_metricDeriv_locus {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {p q : Y} {c : Path p q} {L₀ : ℝ≥0}
    (hc_lip : LipschitzWith L₀ c) {C E₁ : Set Y} (hE₁ : μH[1] E₁ = 0)
    (hpos : μH[1] (range c \ C) ≠ 0) :
    ∃ (c₁ δ₁ : ℝ) (S₀ : Set ℝ), 0 < c₁ ∧ 0 < δ₁ ∧ volume S₀ ≠ 0 ∧ S₀ ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ u ∈ S₀, c (projIcc 0 1 zero_le_one u) ∉ C ∪ E₁) ∧
      ∀ u ∈ S₀, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, r ≤ u → u ≤ s → s - r < δ₁ →
        c₁ * (s - r) ≤ dist (c (projIcc 0 1 zero_le_one r)) (c (projIcc 0 1 zero_le_one s)) := by
  let E1 := EuclideanSpace ℝ (Fin 1); let e : ℝ → E1 := fun s ↦ WithLp.toLp 2 (fun _ ↦ s)
  have he_norm : ∀ s : ℝ, ‖e s‖ = |s| := fun s ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [e, Real.sqrt_sq_eq_abs]
  have he_isom : Isometry e := Isometry.of_dist_eq fun s t ↦ he_norm (s - t)
  let coord : E1 → ℝ := fun v ↦ v 0
  have hcoord_lip : LipschitzWith 1 coord := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (u - v) 0
  let F : E1 → Y := ⇑c ∘ projIcc 0 1 zero_le_one ∘ coord; have hF_lip : LipschitzWith L₀ F := by
    simpa [F] using hc_lip.comp (MeasureTheory.lipschitzWith_projIcc_zero_one.comp hcoord_lip)
  let S_good : Set ℝ := {u ∈ Ioo (0 : ℝ) 1 | F (e u) ∉ C ∪ E₁ ∧
    MetricDifferentiableAt F (e u) ∧ metricDeriv F (e u) (e 1) ≠ 0}
  have hS_good_pos : volume S_good ≠ 0 := fun hS0 ↦ by
    have := Measure.nullSingletonClass_hausdorff Y (show (0 : ℝ) < 1 by norm_num)
    have hpair0 : μH[1] ({c 0, c 1} : Set Y) = 0 :=
      (Set.toFinite ({c 0, c 1} : Set Y)).measure_zero μH[1]
    have h_nmd : μH[1] (F '' {v : E1 | ¬ MetricDifferentiableAt F v}) = 0 := by
      let B_nmd : Set E1 := {v : E1 | ¬ MetricDifferentiableAt F v}
      have hH0 : μH[1] B_nmd = 0 := by
        have h := Measure.hausdorffMeasure_eq_mul_addHaar_normed (E := E1) volume B_nmd
        rwa [finrank_euclideanSpace_fin, Nat.cast_one,
          ae_iff.mp (hF_lip.ae_metricDifferentiableAt volume), mul_zero] at h
      exact nonpos_iff_eq_zero.mp ((hF_lip.hausdorffMeasure_image_le zero_le_one B_nmd).trans_eq
        (by rw [hH0, mul_zero]))
    have h_sing :
        μH[1] (F '' {v : E1 | MetricDifferentiableAt F v ∧ ∃ w ≠ 0, metricDeriv F v w = 0}) = 0 :=
      by simpa using hF_lip.hausdorffMeasure_image_singular_eq_zero
    have h_im_good : μH[1] ((F ∘ e) '' S_good) = 0 := nonpos_iff_eq_zero.mp
      (((hF_lip.comp he_isom.lipschitzWith).hausdorffMeasure_image_le zero_le_one S_good).trans_eq
        (by rw [hausdorffMeasure_real, hS0, mul_zero]))
    have hcov : range c \ C ⊆ ({c 0, c 1} : Set Y) ∪ E₁ ∪
        F '' {v : E1 | ¬ MetricDifferentiableAt F v} ∪
        F '' {v : E1 | MetricDifferentiableAt F v ∧ ∃ w ≠ 0, metricDeriv F v w = 0} ∪
        (F ∘ e) '' S_good := by
      rintro y ⟨⟨t, rfl⟩, hyC⟩; rcases eq_or_lt_of_le (t.property.1 : (0 : ℝ) ≤
          t.val) with ht0 | ht0
      · rw [show t = (0 : I) from Subtype.ext ht0.symm]
        exact Or.inl (Or.inl (Or.inl (Or.inl (mem_insert (c 0) {c 1}))))
      rcases eq_or_lt_of_le (t.property.2 : t.val ≤ 1) with ht1 | ht1
      · rw [show t = (1 : I) from Subtype.ext ht1]
        exact Or.inl (Or.inl (Or.inl (Or.inl (mem_insert_of_mem (c 0) rfl))))
      have hFt : F (e t.val) = c t := by
        change c (projIcc 0 1 zero_le_one t.val) = c t; rw [projIcc_of_mem zero_le_one t.property]
      by_cases hyE : c t ∈ E₁
      · exact Or.inl (Or.inl (Or.inl (Or.inr hyE)))
      by_cases hmd : MetricDifferentiableAt F (e t.val)
      · by_cases hker : metricDeriv F (e t.val) (e 1) = 0
        · refine Or.inl (Or.inr ⟨e t.val, ⟨hmd, e 1, fun he1 ↦ ?_, hker⟩, hFt⟩)
          have : (1 : ℝ) = 0 := congrArg coord he1; norm_num at this
        · exact Or.inr ⟨t.val, ⟨⟨ht0, ht1⟩, hFt ▸ fun h ↦ h.elim hyC hyE, hmd, hker⟩, hFt⟩
      · exact Or.inl (Or.inl (Or.inr ⟨e t.val, hmd, hFt⟩))
    refine hpos (nonpos_iff_eq_zero.mp ((measure_mono hcov).trans ?_))
    refine (measure_union_le _ _).trans ?_; rw [h_im_good, add_zero]
    refine (measure_union_le _ _).trans ?_; rw [h_sing, add_zero]
    refine (measure_union_le _ _).trans ?_; rw [h_nmd, add_zero]
    exact (measure_union_le _ _).trans_eq (by rw [hpair0, hE₁, add_zero])
  let c₀ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1); let δ₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let S_mk : ℕ × ℕ → Set ℝ := fun p ↦ {u ∈ S_good | ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    r ≤ u → u ≤ s → s - r < δ₀ p.2 → c₀ p.1 * (s - r) ≤ dist (F (e r)) (F (e s))}
  have hS_cov : S_good ⊆ ⋃ p : ℕ × ℕ, S_mk p := by
    intro u ⟨hu_Ioo, hu_not, hu_md, hu_ne⟩; let N := metricDeriv F (e u)
    have hN_pos : 0 < N (e 1) := lt_of_le_of_ne (apply_nonneg N (e 1)) (Ne.symm hu_ne)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hN_pos)
    obtain ⟨δ, hδ_pos, hδ_md⟩ := hasMetricDerivAt_iff.mp hu_md.hasMetricDerivAt (c₀ m)
      (by dsimp [c₀]; positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
    refine mem_iUnion.mpr ⟨(m, k), ⟨hu_Ioo, hu_not, hu_md, hu_ne⟩, fun r hr s hs hru hus hsr ↦ ?_⟩
    have hsr_δ : s - r < δ := hsr.trans hk
    have hru_norm : ‖e r - e u‖ < δ := by
      rw [← dist_eq_norm, he_isom.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hsu_norm : ‖e s - e u‖ < δ := by
      rw [← dist_eq_norm, he_isom.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hmd_ineq := hδ_md hsu_norm hru_norm
    rw [(by rw [← dist_eq_norm, ← dist_eq_norm, he_isom.dist_eq, he_isom.dist_eq, Real.dist_eq,
      Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring :
        ‖e s - e u‖ + ‖e r - e u‖ = s - r),
      (by rw [show e s - e r = (s - r) • e 1 by ext; change s - r = (s - r) * 1; ring,
        map_smul_eq_mul, Real.norm_of_nonneg (by linarith)] : N (e s - e r) = (s - r) * N (e 1)),
      dist_comm (F (e s)) (F (e r))] at hmd_ineq
    have hmul : 2 * c₀ m * (s - r) ≤ (s - r) * N (e 1) := by dsimp [c₀] at hm ⊢; nlinarith
    linarith [(abs_le.mp hmd_ineq).1]
  obtain ⟨⟨m₀, k₀⟩, hS₀_pos⟩ : ∃ p : ℕ × ℕ, volume (S_mk p) ≠ 0 := by
    by_contra hno; push Not at hno
    exact hS_good_pos (measure_mono_null hS_cov (measure_iUnion_null hno))
  exact ⟨c₀ m₀, δ₀ k₀, S_mk (m₀, k₀), by dsimp [c₀]; positivity, by dsimp [δ₀]; positivity,
    hS₀_pos, fun u hu ↦ hu.1.1, fun u hu ↦ hu.1.2.1, fun u hu ↦ hu.2⟩

private lemma exists_cluster_pair_of_countable_intervals {ι : Type*} [Countable ι] {S₀ : Set ℝ}
    (hS₀_pos : volume S₀ ≠ 0) {J : ι → Set ℝ} (htsum : (∑' i : ι, volume (J i)) ≠ ∞) :
    ∃ (F_set : Set ι) (u₁ : ℝ), F_set.Finite ∧ u₁ ∈ S₀ ∧ (∀ i : ι, u₁ ∈ J i ↔ i ∈ F_set) ∧
      ∀ ε > 0, ∃ u₂ ∈ S₀, u₂ ≠ u₁ ∧ dist u₂ u₁ < ε ∧ ∀ i : ι, u₂ ∈ J i ↔ i ∈ F_set := by
  classical
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat ι
  let s_bc : ℕ → Set ℝ := fun n ↦ ⋃ (i : ι) (_ : enc i = n), J i
  have hs_bc_enc : ∀ i : ι, s_bc (enc i) = J i := fun i ↦ by
    ext u; simp only [s_bc, mem_iUnion]
    exact ⟨fun ⟨j, hj, hu⟩ ↦ henc_inj hj ▸ hu, fun hu ↦ ⟨i, rfl, hu⟩⟩
  have htsum_bc : (∑' n : ℕ, volume (s_bc n)) ≠ ∞ := by
    rw [show (∑' n : ℕ, volume (s_bc n)) = ∑' i : ι, volume (J i) by
      rw [← henc_inj.tsum_eq]
      · exact tsum_congr fun i ↦ by rw [hs_bc_enc]
      · intro n hn; by_contra hnr; refine hn ?_
        have hemp : s_bc n = ∅ := by
          ext u; simp only [s_bc, mem_iUnion, mem_empty_iff_false, iff_false]
          rintro ⟨i, rfl, -⟩; exact hnr (mem_range_self i)
        change volume (s_bc n) = 0; rw [hemp, measure_empty]]
    exact htsum
  have hae_bc := ae_eventually_notMem (μ := volume) htsum_bc
  let S₁ : Set ℝ := {u ∈ S₀ | ∃ N : ℕ, ∀ n ≥ N, u ∉ s_bc n}
  have hS₁_uncount : ¬ S₁.Countable := fun hcount ↦ by
    have hdiff0 : volume (S₀ \ S₁) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae_bc] with u hu ⟨huS₀, huS₁⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu; exact huS₁ ⟨huS₀, N, hN⟩
    have hcov0 : S₀ ⊆ S₁ ∪ (S₀ \ S₁) := fun x hx ↦
      if hx₁ : x ∈ S₁ then Or.inl hx₁ else Or.inr ⟨hx, hx₁⟩
    exact hS₀_pos (nonpos_iff_eq_zero.mp ((measure_mono hcov0).trans
      ((measure_union_le S₁ (S₀ \ S₁)).trans_eq
        (by rw [hcount.measure_zero volume, hdiff0, add_zero]))))
  let sig : S₁ → Finset ℕ :=
      fun u ↦ (Finset.range u.property.2.choose).filter (fun n ↦ u.val ∈ s_bc n)
  have hsig_iff : ∀ (u : S₁) (i : ι), u.val ∈ J i ↔ enc i ∈ sig u := fun u i ↦ by
    simp only [sig, Finset.mem_filter, Finset.mem_range, hs_bc_enc]
    exact ⟨fun huJ ↦ ⟨lt_of_not_ge fun hge ↦ u.property.2.choose_spec (enc i) hge
      (by rwa [hs_bc_enc]), huJ⟩, fun h ↦ h.2⟩
  obtain ⟨F_sig, hSF_uncount⟩ : ∃ F_sig : Finset ℕ,
      ¬ {u ∈ S₀ | ∀ i : ι, u ∈ J i ↔ enc i ∈ F_sig}.Countable := by
    by_contra hno; push Not at hno
    refine hS₁_uncount ((countable_iUnion (fun F_sig : Finset ℕ ↦ hno F_sig)).mono fun u hu ↦ ?_)
    exact mem_iUnion.mpr ⟨sig ⟨u, hu⟩, hu.1, fun i ↦ hsig_iff ⟨u, hu⟩ i⟩
  let F_set : Set ι := {i : ι | enc i ∈ F_sig}
  have hF_fin : F_set.Finite := Finite.of_injective
    (f := fun i : F_set ↦ (⟨enc i.val, i.property⟩ : F_sig))
    fun i₁ i₂ h ↦ Subtype.ext (henc_inj (congrArg Subtype.val h))
  let S_F : Set ℝ := {u ∈ S₀ | ∀ i : ι, u ∈ J i ↔ i ∈ F_set}
  obtain ⟨u₁, hu₁_SF, hu₁_acc⟩ : ∃ u₁ ∈ S_F, ∀ ε > 0, ∃ u₂ ∈ S_F, u₂ ≠ u₁ ∧ dist u₂ u₁ < ε := by
    by_contra hno; push Not at hno; have hdisc : ∀ x : S_F, IsOpen ({x} : Set S_F) := fun x ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := hno x.val x.property
      rw [Metric.isOpen_iff]; intro y hy; rw [mem_singleton_iff.mp hy]
      exact ⟨r, hr_pos, fun z hz ↦ by
        by_contra hzx; exact (mem_ball.mp hz).not_ge (hr_sub z.val z.property
            (Subtype.coe_ne_coe.mpr hzx))⟩
    exact hSF_uncount (Set.countable_coe_iff.mp (Pairwise.countable_of_isOpen_disjoint
      (fun x y hxy ↦ Set.disjoint_singleton.mpr hxy) hdisc (fun x ↦ ⟨x, rfl⟩)))
  exact ⟨F_set, u₁, hF_fin, hu₁_SF.1, hu₁_SF.2, fun ε hε ↦ by
    obtain ⟨u₂, hu₂_SF, hne, hd⟩ := hu₁_acc ε hε; exact ⟨u₂, hu₂_SF.1, hne, hd, hu₂_SF.2⟩⟩

private lemma isOpen_arc_component_union {Z : Type*} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    {A_K Q M : Set Z} (hA_closed : IsClosed A_K) (hQ_closed : IsClosed Q)
    (P_comp : (connectedComponentIn A_Kᶜ '' A_Kᶜ) → Prop)
    (hM_eq : M = (A_K \ Q) ∪ ⋃ (G : connectedComponentIn A_Kᶜ '' A_Kᶜ) (_ : P_comp G), (G : Set Z))
    (hP_hit : ∀ G : connectedComponentIn A_Kᶜ '' A_Kᶜ,
      (closure (G : Set Z) ∩ (A_K \ Q)).Nonempty → P_comp G) : IsOpen M := by
  rw [isOpen_iff_mem_nhds]; intro x hxM; rw [hM_eq] at hxM; rcases hxM with ⟨hxA, hxQ⟩ | hx_comp
  · obtain ⟨O, hOQ, hO_open, hxO, hO_conn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x Qᶜ
        (hQ_closed.isOpen_compl.mem_nhds hxQ)
    refine Filter.mem_of_superset (hO_open.mem_nhds hxO) fun y hyO ↦ ?_; rw [hM_eq]
    by_cases hyA : y ∈ A_K
    · exact Or.inl ⟨hyA, hOQ hyO⟩
    · let G : connectedComponentIn A_Kᶜ '' A_Kᶜ := ⟨connectedComponentIn A_Kᶜ y, y, hyA, rfl⟩
      have hnot_x : x ∉ connectedComponentIn (O \ A_K) y := fun hx_cc ↦
        (connectedComponentIn_subset (O \ A_K) y hx_cc).2 hxA
      obtain ⟨z, ⟨hzA, hzO⟩, hz_cl⟩ :=
        hO_conn.isPreconnected.exists_mem_inter_closure_connectedComponentIn_sdiff
          (hO_open.sdiff hA_closed) ⟨hyO, hyA⟩ hxO hnot_x
      have hcc_sub : connectedComponentIn (O \ A_K) y ⊆ (G : Set Z) :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨hyO, hyA⟩)
          (fun _ hw ↦ (connectedComponentIn_subset (O \ A_K) y hw).2)
      exact Or.inr (mem_biUnion (hP_hit G ⟨z, closure_mono hcc_sub hz_cl, hzA, hOQ hzO⟩)
        (mem_connectedComponentIn hyA))
  · obtain ⟨⟨_, y₀, _, rfl⟩, hPG, hxG⟩ := mem_iUnion₂.mp hx_comp
    refine Filter.mem_of_superset (hA_closed.isOpen_compl.connectedComponentIn.mem_nhds hxG)
      fun y hyG ↦ by rw [hM_eq]; exact Or.inr (mem_biUnion hPG hyG)

private lemma hausdorffMeasure_arc_diff_eq_zero {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {C : Set Y} (hC : IsPreconnected C) (hK_comp : IsCompact (closure C))
    (hK_fin : μH[1] (closure C) ≠ ∞) {p q : Y} {α : Path p q} (hα_inj : Injective α)
    (hα_sub : range α ⊆ closure C) : μH[1] (range α \ C) = 0 := by
  classical
  let K : Set Y := closure C
  have hK_conn : IsConnected K := ⟨⟨p, hα_sub α.source_mem_range⟩, hC.closure⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : LocallyConnectedSpace K :=
    MeasureTheory.locallyConnectedSpace_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
      hK_comp hK_conn hK_fin
  have hbv : BoundedVariationOn α univ := by
    rw [BoundedVariationOn, ← Path.hausdorffMeasure_range_eq_eVariationOn_of_injective hα_inj]
    exact ne_top_of_le_ne_top hK_fin (measure_mono hα_sub)
  let c : Path p q := α.constantSpeed hbv
  have hc_range : range c = range α := α.range_constantSpeed hbv
  have hc_inj : Injective c := by
    have hφ_surj : Surjective (α.normalizedArclength hbv) := fun u ↦ by
      have hu : u ∈ Icc (α.normalizedArclength hbv 0) (α.normalizedArclength hbv 1) := by
        rw [α.normalizedArclength_zero hbv, α.normalizedArclength_one hbv]; exact ⟨u.property.1,
            u.property.2⟩
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
        (α.continuous_normalizedArclength hbv).continuousOn hu
      exact ⟨s, hs⟩
    intro u₁ u₂ h12; obtain ⟨s₁, rfl⟩ := hφ_surj u₁; obtain ⟨s₂, rfl⟩ := hφ_surj u₂
    rw [α.constantSpeed_normalizedArclength hbv, α.constantSpeed_normalizedArclength hbv] at h12
    rw [hα_inj h12]
  rw [← hc_range]; by_contra hpos
  let cK : I → K := fun t ↦ ⟨c t, hα_sub (hc_range ▸ mem_range_self t)⟩
  have hcK_cont : Continuous cK := Continuous.subtype_mk c.continuous _
  have hcK_inj : Injective cK := fun s t h ↦ hc_inj (congrArg Subtype.val h)
  let A_K : Set K := range cK; let U_K : Set K := A_Kᶜ
  have hA_K_closed : IsClosed A_K := (isCompact_range hcK_cont).isClosed
  let Comp : Set (Set K) := connectedComponentIn U_K '' U_K
  have hG_open : ∀ G : Comp, IsOpen (G : Set K) := by
    rintro ⟨_, _, _, rfl⟩; exact hA_K_closed.isOpen_compl.connectedComponentIn
  have hG_ne : ∀ G : Comp, (G : Set K).Nonempty := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩
  have hG_pre : ∀ G : Comp, IsPreconnected (G : Set K) := by
    rintro ⟨_, _, _, rfl⟩; exact isPreconnected_connectedComponentIn
  have hG_sub : ∀ G : Comp, (G : Set K) ⊆ U_K := by
    rintro ⟨_, x, _, rfl⟩; exact connectedComponentIn_subset U_K x
  have hComp_disj : Pairwise (Disjoint on (fun G : Comp ↦ (G : Set K))) := by
    rintro ⟨_, x₁, _, rfl⟩ ⟨_, x₂, _, rfl⟩ hne
    change Disjoint (connectedComponentIn U_K x₁) (connectedComponentIn U_K x₂)
    rw [Set.disjoint_left]; intro y hy₁ hy₂
    exact hne (Subtype.ext ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm))
  have : Countable Comp := Pairwise.countable_of_isOpen_disjoint hComp_disj hG_open hG_ne
  have hGY_meas : ∀ G : Comp, MeasurableSet ((Subtype.val : K → Y) '' (G : Set K)) := fun G ↦ by
    obtain ⟨V, hVo, hGV⟩ := isOpen_induced_iff.mp (hG_open G)
    rw [show (Subtype.val : K → Y) '' (G : Set K) = K ∩ V by rw [← hGV, Subtype.image_preimage_coe]]
    exact hK_comp.isClosed.measurableSet.inter hVo.measurableSet
  have htsum_ediam : (∑' G : Comp, ediam (G : Set K)) ≠ ∞ := by
    have hdisjY : Pairwise (Disjoint on (fun G : Comp ↦ (Subtype.val : K → Y) '' (G : Set K))) := by
      intro G₁ G₂ hne; rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact Set.disjoint_left.mp (hComp_disj hne) ha (Subtype.val_injective hab ▸ hb)
    have hisom_K : Isometry (Subtype.val : K → Y) := Isometry.of_dist_eq fun _ _ ↦ rfl
    have hle : (∑' G : Comp, ediam (G : Set K)) ≤ μH[1] K :=
      calc ∑' G : Comp, ediam (G : Set K)
          = ∑' G : Comp, ediam ((Subtype.val : K → Y) '' (G : Set K)) :=
            tsum_congr fun G ↦ (hisom_K.ediam_image (G : Set K)).symm
        _ ≤ ∑' G : Comp, μH[1] ((Subtype.val : K → Y) '' (G : Set K)) := tsum_le_tsum fun G ↦
            ((hG_pre G).image _ continuous_subtypeVal.continuousOn).ediam_le_hausdorffMeasure
        _ = μH[1] (⋃ G : Comp, (Subtype.val : K → Y) '' (G : Set K)) :=
            (measure_iUnion hdisjY hGY_meas).symm
        _ ≤ μH[1] K := measure_mono (iUnion_subset fun _ ↦ Subtype.coe_image_subset K _)
    exact ne_top_of_le_ne_top hK_fin hle
  let E₁ : Set Y := ⋃ G : Comp, (Subtype.val : K → Y) '' (closure (G : Set K) ∩ A_K)
  have hE₁_null : μH[1] E₁ = 0 := measure_iUnion_null fun G ↦ by
    have hnull := hausdorffMeasure_closure_diff_eq_zero_of_nullMeasurableSet
      ((hG_pre G).image _ continuous_subtypeVal.continuousOn) Subset.rfl
      (hGY_meas G).nullMeasurableSet
      (ne_top_of_le_ne_top hK_fin (measure_mono (Subtype.coe_image_subset K _)))
    refine measure_mono_null ?_ hnull; rintro _ ⟨x, ⟨hx_cl, hx_A⟩, rfl⟩
    refine ⟨image_closure_subset_closure_image continuous_subtypeVal ⟨x, hx_cl, rfl⟩, ?_⟩
    rintro ⟨w, hwG, hwx⟩; exact hG_sub G (Subtype.val_injective hwx ▸ hwG) hx_A
  obtain ⟨c₁, δ₁, S₀, hc₁_pos, hδ₁_pos, hS₀_pos, hS₀_Ioo, hS₀_avoid, hS₀_lip⟩ :=
    exists_positive_volume_metricDeriv_locus (α.lipschitzWith_constantSpeed hbv) hE₁_null hpos
  let D_δ : Set (I × I) := {q : I × I | δ₁ ≤ |(q.1 : ℝ) - q.2|}
  have hD_closed : IsClosed D_δ := isClosed_le continuous_const
    ((continuous_subtypeVal.comp continuous_fst).sub
      (continuous_subtypeVal.comp continuous_snd)).abs
  obtain ⟨η₁, hη₁_pos, hη₁_le⟩ : ∃ η₁ > 0, ∀ q ∈ D_δ, η₁ ≤ dist (cK q.1) (cK q.2) := by
    rcases D_δ.eq_empty_or_nonempty with hD_emp | hD_ne
    · exact ⟨1, one_pos, fun _ hq ↦ (hD_emp ▸ hq).elim⟩
    · obtain ⟨q₀, hq₀D, hq₀_min⟩ := hD_closed.isCompact.exists_isMinOn hD_ne
        ((hcK_cont.comp continuous_fst).dist (hcK_cont.comp continuous_snd)).continuousOn
      have hne_q₀ : q₀.1 ≠ q₀.2 := fun heq ↦ by
        have hle0 : δ₁ ≤ 0 := by simpa [D_δ, heq] using hq₀D
        linarith
      exact ⟨dist (cK q₀.1) (cK q₀.2), dist_pos.mpr (hcK_inj.ne hne_q₀), fun q hq ↦ hq₀_min hq⟩
  let C_real : ℝ := max (1 / c₁) (1 / η₁)
  have hC_pos : 0 < C_real := lt_max_of_lt_left (div_pos one_pos hc₁_pos)
  let P_G : Comp → Set ℝ := fun G ↦ (Subtype.val : I → ℝ) '' (cK ⁻¹' closure (G : Set K))
  let a_G : Comp → ℝ := fun G ↦ sInf (P_G G); let b_G : Comp → ℝ := fun G ↦ sSup (P_G G)
  let J : Comp → Set ℝ := fun G ↦
    if (P_G G).Nonempty ∧ (Icc (a_G G) (b_G G) ∩ S₀).Nonempty then Icc (a_G G) (b_G G) else ∅
  have hP_comp : ∀ G : Comp, IsCompact (P_G G) := fun G ↦
    ((isClosed_closure.preimage hcK_cont).isCompact).image continuous_subtypeVal
  have hP_sub : ∀ G : Comp, P_G G ⊆ Icc (0 : ℝ) 1 := by rintro G _ ⟨t, _, rfl⟩; exact t.property
  have hvol_J_le : ∀ G : Comp, volume (J G) ≤ ENNReal.ofReal C_real * ediam (G : Set K) := by
    intro G; dsimp only [J]; split_ifs with hcond
    · rcases hcond with ⟨hP_ne, u_star, ⟨hau, hub⟩, huS₀⟩
      have ha_mem := (hP_comp G).sInf_mem hP_ne; have hb_mem := (hP_comp G).sSup_mem hP_ne
      have ha_Icc := hP_sub G ha_mem; have hb_Icc := hP_sub G hb_mem
      obtain ⟨ta, hta_cl, hta_eq⟩ := ha_mem; obtain ⟨tb, htb_cl, htb_eq⟩ := hb_mem
      have hdist_ediam : ENNReal.ofReal (dist (cK ta) (cK tb)) ≤ ediam (G : Set K) := by
        rw [← edist_dist, ← ediam_closure]; exact edist_le_ediam_of_mem hta_cl htb_cl
      have hba_le : b_G G - a_G G ≤ C_real * dist (cK ta) (cK tb) := by
        by_cases hlt : b_G G - a_G G < δ₁
        · have hc_le : c₁ * (b_G G - a_G G) ≤ dist (cK ta) (cK tb) := by
            have h := hS₀_lip u_star huS₀ (a_G G) ha_Icc (b_G G) hb_Icc hau hub hlt
            rwa [(projIcc_of_mem zero_le_one ha_Icc).trans (Subtype.ext hta_eq.symm),
              (projIcc_of_mem zero_le_one hb_Icc).trans (Subtype.ext htb_eq.symm)] at h
          exact ((le_inv_mul_iff₀ hc₁_pos).mpr hc_le).trans
            (mul_le_mul_of_nonneg_right (by rw [← one_div]; exact le_max_left _ _) dist_nonneg)
        · push Not at hlt; have hqD : (ta, tb) ∈ D_δ := by
            dsimp only [D_δ]; rw [mem_ofPred_eq, hta_eq, htb_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (hau.trans hub))]; exact hlt
          exact ((by linarith [ha_Icc.1, hb_Icc.2] : b_G G - a_G G ≤ 1).trans
            ((le_inv_mul_iff₀ hη₁_pos).mpr (by linarith [hη₁_le _ hqD]))).trans
            (mul_le_mul_of_nonneg_right (by rw [← one_div]; exact le_max_right _ _) dist_nonneg)
      rw [Real.volume_Icc]; exact (ENNReal.ofReal_le_ofReal hba_le).trans
        ((ENNReal.ofReal_mul hC_pos.le).trans_le (by gcongr))
    · simp
  obtain ⟨F_set, u₁, hF_fin, hu₁_S₀, hu₁_iff, hu₁_acc⟩ :=
    exists_cluster_pair_of_countable_intervals hS₀_pos (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htsum_ediam)
      ((tsum_le_tsum hvol_J_le).trans_eq ENNReal.tsum_mul_left))
  have hu₁_Ioo : u₁ ∈ Ioo (0 : ℝ) 1 := hS₀_Ioo hu₁_S₀
  let B_F : Set K := ⋃ G ∈ F_set, closure (G : Set K)
  let τ_u₁ : I := ⟨u₁, Ioo_subset_Icc_self hu₁_Ioo⟩
  have hc_u₁_not_BF : cK τ_u₁ ∉ B_F := fun hmem ↦ by
    obtain ⟨G, -, hxcl⟩ := mem_iUnion₂.mp hmem; refine hS₀_avoid u₁ hu₁_S₀ (Or.inr ?_)
    rw [projIcc_of_mem zero_le_one τ_u₁.property]
    exact mem_iUnion.mpr ⟨G, cK τ_u₁, ⟨hxcl, mem_range_self τ_u₁⟩, rfl⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp
    ((hF_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl.preimage hcK_cont)
    τ_u₁ hc_u₁_not_BF
  let ε₁ : ℝ := min ε₀ (min u₁ (1 - u₁))
  obtain ⟨u₂, hu₂_S₀, hu₂_ne, hu₂_dist, hu₂_iff⟩ :=
    hu₁_acc ε₁ (lt_min hε₀_pos (lt_min hu₁_Ioo.1 (sub_pos.mpr hu₁_Ioo.2)))
  let t₁ : ℝ := min u₁ u₂; let t₂ : ℝ := max u₁ u₂
  have ht₁_lt_t₂ : t₁ < t₂ := min_lt_max.mpr hu₂_ne.symm
  have ht_Ioo : ∀ t ∈ Icc t₁ t₂, t ∈ Ioo (0 : ℝ) 1 ∧ |t - u₁| < ε₀ := fun t ⟨ht1, ht2⟩ ↦ by
    have h_abs_u₂ : |u₂ - u₁| < ε₁ := by rwa [Real.dist_eq] at hu₂_dist
    have hε₁_u₁ : ε₁ ≤ u₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hε₁_1 : ε₁ ≤ 1 - u₁ := (min_le_right _ _).trans (min_le_right _ _)
    have ht_abs : |t - u₁| < ε₁ := by
      rw [abs_lt] at h_abs_u₂ ⊢; have : u₁ - ε₁ < t₁ := lt_min (by linarith) (by linarith)
      have : t₂ < u₁ + ε₁ := max_lt (by linarith) (by linarith); exact ⟨by linarith, by linarith⟩
    exact ⟨⟨by linarith [(abs_lt.mp ht_abs).1], by linarith [(abs_lt.mp ht_abs).2]⟩,
      ht_abs.trans_le (min_le_left _ _)⟩
  have ht₁_S₀ : t₁ ∈ S₀ ∧ ∀ G : Comp, t₁ ∈ J G ↔ G ∈ F_set := by
    rcases min_choice u₁ u₂ with h | h <;> simp only [t₁, h]
    exacts [⟨hu₁_S₀, hu₁_iff⟩, ⟨hu₂_S₀, hu₂_iff⟩]
  have ht₂_S₀ : t₂ ∈ S₀ ∧ ∀ G : Comp, t₂ ∈ J G ↔ G ∈ F_set := by
    rcases max_choice u₁ u₂ with h | h <;> simp only [t₂, h]
    exacts [⟨hu₁_S₀, hu₁_iff⟩, ⟨hu₂_S₀, hu₂_iff⟩]
  let τ₁ : I := ⟨t₁, Ioo_subset_Icc_self (ht_Ioo t₁ (left_mem_Icc.mpr ht₁_lt_t₂.le)).1⟩
  let τ₂ : I := ⟨t₂, Ioo_subset_Icc_self (ht_Ioo t₂ (right_mem_Icc.mpr ht₁_lt_t₂.le)).1⟩
  let J_K : Set K := cK '' Ioo τ₁ τ₂; let I_out : Set K := cK '' {τ : I | τ < τ₁ ∨ τ₂ < τ}
  have hcut : ∀ G : Comp, (closure (G : Set K) ∩ J_K).Nonempty →
      closure (G : Set K) ∩ A_K ⊆ J_K := by
    rintro G ⟨_, hy_cl, s, hs_Ioo, rfl⟩ _ ⟨hz_cl, r, rfl⟩
    have hs_not_BF : cK s ∉ B_F := hε₀_ball (mem_ball.mpr (by
      rw [Subtype.dist_eq, Real.dist_eq]; exact (ht_Ioo s.val (Ioo_subset_Icc_self hs_Ioo)).2))
    have hG_not_F : G ∉ F_set := fun hmem ↦ hs_not_BF (mem_biUnion hmem hy_cl)
    have hsP : s.val ∈ P_G G := ⟨s, hy_cl, rfl⟩; have hrP : r.val ∈ P_G G := ⟨r, hz_cl, rfl⟩
    have hP_lo : BddBelow (P_G G) := ⟨0, fun _ hx ↦ (hP_sub G hx).1⟩
    have hP_hi : BddAbove (P_G G) := ⟨1, fun _ hx ↦ (hP_sub G hx).2⟩
    refine ⟨r, ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩, rfl⟩
    · have ht₁_in : t₁ ∈ Icc (a_G G) (b_G G) := ⟨(csInf_le hP_lo hrP).trans hle,
        (Subtype.coe_lt_coe.mpr hs_Ioo.1).le.trans (le_csSup hP_hi hsP)⟩
      have ht₁_J : t₁ ∈ J G := by
        dsimp only [J]; rw [ite_eq_left ⟨⟨s.val, hsP⟩, t₁, ht₁_in, ht₁_S₀.1⟩]; exact ht₁_in
      exact hG_not_F ((ht₁_S₀.2 G).mp ht₁_J)
    · have ht₂_in : t₂ ∈ Icc (a_G G) (b_G G) :=
        ⟨(csInf_le hP_lo hsP).trans (Subtype.coe_lt_coe.mpr hs_Ioo.2).le,
          (Subtype.coe_le_coe.mpr hge).trans (le_csSup hP_hi hrP)⟩
      have ht₂_J : t₂ ∈ J G := by
        dsimp only [J]; rw [ite_eq_left ⟨⟨s.val, hsP⟩, t₂, ht₂_in, ht₂_S₀.1⟩]; exact ht₂_in
      exact hG_not_F ((ht₂_S₀.2 G).mp ht₂_J)
  let W : Set K := J_K ∪ ⋃ (G : Comp) (_ : (closure (G : Set K) ∩ J_K).Nonempty), (G : Set K)
  let W' : Set K := I_out ∪ ⋃ (G : Comp) (_ : Disjoint (closure (G : Set K)) J_K), (G : Set K)
  have hAK_diff₁ : A_K \ cK '' (Iic τ₁ ∪ Ici τ₂) = J_K := by
    ext x; simp only [A_K, J_K, Set.mem_sdiff, mem_range, mem_image, mem_union, mem_Iic, mem_Ici,
      mem_Ioo]
    refine ⟨fun ⟨⟨t, htx⟩, hn⟩ ↦ ⟨t, ⟨lt_of_not_ge fun h ↦ hn ⟨t, Or.inl h, htx⟩,
      lt_of_not_ge fun h ↦ hn ⟨t, Or.inr h, htx⟩⟩, htx⟩, fun ⟨t, ⟨h1, h2⟩, htx⟩ ↦ ⟨⟨t, htx⟩, ?_⟩⟩
    rintro ⟨s, hs, hsx⟩; rcases hcK_inj (hsx.trans htx.symm) with rfl
    exact hs.elim (not_lt_of_ge · h1) (not_lt_of_ge · h2)
  have hAK_diff₂ : A_K \ cK '' Icc τ₁ τ₂ = I_out := by
    ext x; simp only [A_K, I_out, Set.mem_sdiff, mem_range, mem_image, mem_Icc, mem_ofPred_eq]
    refine ⟨fun ⟨⟨t, htx⟩, hn⟩ ↦ ?_, fun ⟨t, ht, htx⟩ ↦ ⟨⟨t, htx⟩, ?_⟩⟩
    · by_cases h1 : t < τ₁
      · exact ⟨t, Or.inl h1, htx⟩
      · exact ⟨t, Or.inr (lt_of_not_ge fun h2 ↦ hn ⟨t, ⟨not_lt.mp h1, h2⟩, htx⟩), htx⟩
    · rintro ⟨s, hs, hsx⟩; rcases hcK_inj (hsx.trans htx.symm) with rfl
      exact ht.elim (not_lt_of_ge hs.1) (not_lt_of_ge hs.2)
  have hW_open : IsOpen W := isOpen_arc_component_union hA_K_closed
    ((isClosed_Iic.union isClosed_Ici).isCompact.image hcK_cont).isClosed
    (fun G ↦ (closure (G : Set K) ∩ J_K).Nonempty)
    (by rw [hAK_diff₁]) (by rw [hAK_diff₁]; exact fun _ h ↦ h)
  have hW'_open : IsOpen W' := isOpen_arc_component_union hA_K_closed
    (isCompact_Icc.image hcK_cont).isClosed (fun G ↦ Disjoint (closure (G : Set K)) J_K)
    (by rw [hAK_diff₂]) (by
      rw [hAK_diff₂]; rintro G ⟨z, hz_cl, r, hr_out, hrz⟩
      rw [Set.disjoint_left]; intro w hw_cl hw_J
      obtain ⟨s, hs_in, hsz⟩ := hcut G ⟨w, hw_cl, hw_J⟩ ⟨hz_cl, r, hrz⟩
      rcases hcK_inj (hsz.trans hrz.symm) with rfl
      exact hr_out.elim (fun h ↦ (lt_irrefl s) (h.trans hs_in.1))
        (fun h ↦ (lt_irrefl s) (hs_in.2.trans h)))
  have hW_disj : Disjoint W W' := by
    rw [Set.disjoint_left]; intro x hxW hxW'
    rcases hxW with hxJ | hxG₁ <;> rcases hxW' with hxOut | hxG₂
    · rw [← hAK_diff₂] at hxOut; obtain ⟨t, ht, htx⟩ := hxJ
      exact hxOut.2 ⟨t, Ioo_subset_Icc_self ht, htx⟩
    · obtain ⟨G, -, hxG⟩ := mem_iUnion₂.mp hxG₂; obtain ⟨t, -, htx⟩ := hxJ
      exact hG_sub G hxG ⟨t, htx⟩
    · obtain ⟨G, -, hxG⟩ := mem_iUnion₂.mp hxG₁; obtain ⟨t, -, htx⟩ := hxOut
      exact hG_sub G hxG ⟨t, htx⟩
    · obtain ⟨G₁, ⟨y, hy₁, hy₂⟩, hx₁⟩ := mem_iUnion₂.mp hxG₁
      obtain ⟨G₂, hdisj₂, hx₂⟩ := mem_iUnion₂.mp hxG₂; by_cases hG12 : G₁ = G₂
      · subst hG12; exact Set.disjoint_left.mp hdisj₂ hy₁ hy₂
      · exact Set.disjoint_left.mp (hComp_disj hG12) hx₁ hx₂
  let C_K : Set K := Subtype.val ⁻¹' C
  have hCK_pre : IsPreconnected C_K := fun U V hUo hVo hcov ⟨u₀, hu₀C, hu₀U⟩ ⟨v₀, hv₀C, hv₀V⟩ ↦ by
    obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hVo
    obtain ⟨y, hyC, hyU, hyV⟩ := hC U' V' hU'o hV'o (fun y hy ↦ @hcov ⟨y, subset_closure hy⟩ hy)
      ⟨u₀.val, hu₀C, hu₀U⟩ ⟨v₀.val, hv₀C, hv₀V⟩
    exact ⟨⟨y, subset_closure hyC⟩, hyC, hyU, hyV⟩
  have hCK_dense : Dense C_K := fun x ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨y, hyC, hxy⟩ := Metric.mem_closure_iff.mp x.property ε hε
    exact ⟨⟨y, subset_closure hyC⟩, hyC, hxy⟩
  have hCK_cov : C_K ⊆ W ∪ W' := fun x hxC ↦ by
    have hx_ne₁ : x ≠ cK τ₁ := fun heq ↦ hS₀_avoid t₁ ht₁_S₀.1 (Or.inl (by
      rw [projIcc_of_mem zero_le_one τ₁.property]; rw [heq] at hxC; exact hxC))
    have hx_ne₂ : x ≠ cK τ₂ := fun heq ↦ hS₀_avoid t₂ ht₂_S₀.1 (Or.inl (by
      rw [projIcc_of_mem zero_le_one τ₂.property]; rw [heq] at hxC; exact hxC))
    by_cases hxA : x ∈ A_K
    · obtain ⟨t, htx⟩ := hxA; subst htx; rcases lt_trichotomy t τ₁ with ht1 | rfl | ht1
      · exact Or.inr (Or.inl ⟨t, Or.inl ht1, rfl⟩)
      · exact (hx_ne₁ rfl).elim
      · rcases lt_trichotomy t τ₂ with ht2 | rfl | ht2
        exacts [Or.inl (Or.inl ⟨t, ⟨ht1, ht2⟩, rfl⟩), (hx_ne₂ rfl).elim,
          Or.inr (Or.inl ⟨t, Or.inr ht2, rfl⟩)]
    · let G : Comp := ⟨connectedComponentIn U_K x, x, hxA, rfl⟩
      by_cases hhit : (closure (G : Set K) ∩ J_K).Nonempty
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨G, hhit, mem_connectedComponentIn hxA⟩))
      · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hhit
        exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨G, hhit, mem_connectedComponentIn hxA⟩))
  let τ_mid : I :=
      ⟨(t₁ + t₂) / 2, by linarith [τ₁.property.1, τ₂.property.1], by linarith [τ₁.property.2,
          τ₂.property.2]⟩
  have hW_ne : W.Nonempty := ⟨cK τ_mid, Or.inl ⟨τ_mid,
    ⟨by change t₁ < (t₁ + t₂) / 2; linarith, by change (t₁ + t₂) / 2 < t₂; linarith⟩, rfl⟩⟩
  have hW'_ne : W'.Nonempty := ⟨cK 0, Or.inl ⟨0, Or.inl
    (by change (0 : ℝ) < t₁; exact (ht_Ioo t₁ (left_mem_Icc.mpr ht₁_lt_t₂.le)).1.1), rfl⟩⟩
  obtain ⟨x₀, -, hx₀W, hx₀W'⟩ := hCK_pre W W' hW_open hW'_open hCK_cov
    (inter_comm W C_K ▸ hCK_dense.inter_open_nonempty W hW_open hW_ne)
    (inter_comm W' C_K ▸ hCK_dense.inter_open_nonempty W' hW'_open hW'_ne)
  exact Set.disjoint_left.mp hW_disj hx₀W hx₀W'

private lemma hausdorffMeasure_closure_diff_eq_zero_of_completeSpace
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] {C : Set Y}
    (hC : IsPreconnected C) (hfin : μH[1] C ≠ ∞) : μH[1] (closure C \ C) = 0 := by
  by_cases hsub : C.Subsingleton
  · rw [hsub.isClosed.closure_eq, Set.sdiff_self, measure_empty]
  have hne : C.Nonempty := (not_subsingleton_iff.mp hsub).nonempty; let K : Set Y := closure C
  have hK_conn : IsConnected K := ⟨hne.closure, hC.closure⟩
  have hK_fin : μH[1] K ≠ ∞ := by rwa [hC.hausdorffMeasure_closure]
  have hK_comp : IsCompact K := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hC.totallyBounded_of_hausdorffMeasure_lt_top hfin.lt_top).closure,
      isClosed_closure.isComplete⟩
  obtain ⟨z, T, hz_dense, hT0, _, hz_mem, hT_step⟩ :=
    MeasureTheory.exists_tree_loop_seq hK_comp hK_conn hK_fin
  let T_inf : Set Y := ⋃ n : ℕ, range (T n).loop; have hT_inf_meas : MeasurableSet T_inf :=
    MeasurableSet.iUnion fun n ↦ (isCompact_range (T n).loop.continuous).isClosed.measurableSet
  have hT_inf_pre : IsPreconnected T_inf := isPreconnected_iUnion
    ⟨(z 0).val, mem_iInter.mpr fun n ↦ (T n).loop.source_mem_range⟩ fun n ↦ by
      rw [← image_univ]; exact isPreconnected_univ.image _ (T n).loop.continuous.continuousOn
  have hT_inf_sub : T_inf ⊆ K := iUnion_subset fun n ↦ (T n).range_sub
  have hT_inf_cl : closure T_inf = K := Subset.antisymm
    (closure_minimal hT_inf_sub isClosed_closure) fun y hy ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ by
        obtain ⟨_, ⟨m, rfl⟩, hyw⟩ :=
          Metric.mem_closure_iff.mp (hz_dense.closure_eq ▸ mem_univ (⟨y, hy⟩ : K)) ε hε
        exact ⟨(z m).val, mem_iUnion.mpr ⟨m, hz_mem m m le_rfl⟩, hyw⟩
  have hK_diff_T : μH[1] (K \ T_inf) = 0 := by
    rw [← hT_inf_cl]
    exact hausdorffMeasure_closure_diff_eq_zero_of_nullMeasurableSet hT_inf_pre Subset.rfl
      hT_inf_meas.nullMeasurableSet (ne_top_of_le_ne_top hK_fin (measure_mono hT_inf_sub))
  have hTn_diff : ∀ n : ℕ, μH[1] (range (T n).loop \ C) = 0 := fun n ↦ by
    induction n with
    | zero =>
      have := Measure.nullSingletonClass_hausdorff Y (show (0 : ℝ) < 1 by norm_num)
      rw [hT0]; exact measure_mono_null sdiff_subset (measure_singleton _)
    | succ n ih =>
      rcases hT_step n with heq | ⟨_, α, _, hα_inj, hα_sub, hrange⟩
      · rwa [heq]
      · rw [hrange, union_sdiff_distrib]
        have hα0 := hausdorffMeasure_arc_diff_eq_zero hC hK_comp hK_fin hα_inj hα_sub
        exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq (by rw [ih, hα0, add_zero]))
  have hcov : K \ C ⊆ (K \ T_inf) ∪ ⋃ n : ℕ, (range (T n).loop \ C) := fun y ⟨hyK, hyC⟩ ↦ by
    by_cases hyT : y ∈ T_inf
    · obtain ⟨n, hyn⟩ := mem_iUnion.mp hyT; exact Or.inr (mem_iUnion.mpr ⟨n, hyn, hyC⟩)
    · exact Or.inl ⟨hyK, hyT⟩
  exact nonpos_iff_eq_zero.mp ((measure_mono hcov).trans
    ((measure_union_le _ _).trans_eq (by rw [hK_diff_T, measure_iUnion_null hTn_diff, add_zero])))

/-- In any metric Borel space (with no measurability or completeness assumption on `C` or `X`), if
a preconnected set `C` satisfies `μH[1] C ≠ ∞`, then `μH[1] (closure C \ C) = 0`. -/
theorem IsPreconnected.hausdorffMeasure_closure_diff_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set X} (hC : IsPreconnected C)
    (hfin : μH[1] C ≠ ∞) : μH[1] (closure C \ C) = 0 := by
  let Y := UniformSpace.Completion X
  let _ : MeasurableSpace Y := borel Y; have _ : BorelSpace Y := ⟨rfl⟩
  let ι : X → Y := ((↑) : X → UniformSpace.Completion X)
  have hι : Isometry ι := UniformSpace.Completion.coe_isometry
  let C' : Set Y := ι '' C; have hC' : IsPreconnected C' := hC.image ι hι.continuous.continuousOn
  have hfin' : μH[1] C' ≠ ∞ := by rwa [hι.hausdorffMeasure_image (Or.inl zero_le_one)]
  rw [← hι.hausdorffMeasure_image (Or.inl zero_le_one) (closure C \ C)]
  refine measure_mono_null (fun _ ⟨x, ⟨hx_cl, hxC⟩, hx_eq⟩ ↦ hx_eq ▸
    ⟨image_closure_subset_closure_image hι.continuous ⟨x, hx_cl, rfl⟩,
      fun ⟨w, hwC, hwx⟩ ↦ hxC (hι.injective hwx ▸ hwC)⟩)
    (hausdorffMeasure_closure_diff_eq_zero_of_completeSpace hC' hfin')

/-- In any metric Borel space, if a connected set `C` has `μH[1] C ≠ ∞`, then
`μH[1] (closure C \ C) = 0`. -/
theorem IsConnected.hausdorffMeasure_closure_diff_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set X} (hC : IsConnected C) (hfin : μH[1] C ≠ ∞) :
    μH[1] (closure C \ C) = 0 := hC.isPreconnected.hausdorffMeasure_closure_diff_eq_zero hfin
end ClosureNullity

/-! ### 5. Planar Tripod Continuum and Hypothesis Sharpness -/

namespace MeasureTheory
section Witnesses

/-- The planar tripod continuum `([-1, 1] × {0}) ∪ ({0} × [0, 1])` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarTripod : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 ∈ Icc (0 : ℝ) 1)}

/-- Explicit set unfolding of `MeasureTheory.planarTripod`. -/
theorem planarTripod_def : planarTripod = {v : EuclideanSpace ℝ (Fin 2) |
    (v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 ∈ Icc (0 : ℝ) 1)} := rfl

/-- Membership characterization for `MeasureTheory.planarTripod`. -/
@[simp, grind =] theorem mem_planarTripod_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarTripod ↔ (v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 ∈ Icc (0 : ℝ) 1) := Iff.rfl

private def tripodHoriz (x : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]

private def tripodVert (y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]

private lemma isometry_tripodHoriz : Isometry tripodHoriz := Isometry.of_dist_eq fun _ _ ↦ by
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [tripodHoriz, Real.sqrt_sq_eq_abs]

private lemma isometry_tripodVert : Isometry tripodVert := Isometry.of_dist_eq fun _ _ ↦ by
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [tripodVert, Real.sqrt_sq_eq_abs]

private lemma tripodHoriz_zero : tripodHoriz 0 = 0 := by ext i; fin_cases i <;> simp [tripodHoriz]

private lemma tripodVert_zero : tripodVert 0 = 0 := by ext i; fin_cases i <;> simp [tripodVert]

private lemma planarTripod_eq_union :
    planarTripod = tripodHoriz '' Icc (-1 : ℝ) 1 ∪ tripodVert '' Icc (0 : ℝ) 1 := by
  ext v; simp only [mem_planarTripod_iff, mem_union, mem_image]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨_, hx, h⟩ ↦ h ▸ Or.inl ⟨hx, rfl⟩)
    (fun ⟨_, hy, h⟩ ↦ h ▸ Or.inr ⟨rfl, hy⟩)⟩
  rintro (⟨hv0, hv1⟩ | ⟨hv0, hv1⟩)
  · refine Or.inl ⟨v 0, hv0, ?_⟩; ext i; fin_cases i <;> simp [tripodHoriz, hv1]
  · refine Or.inr ⟨v 1, hv1, ?_⟩; ext i; fin_cases i <;> simp [tripodVert, hv0]

/-- On `ℝ`, `Set.Icc 0 1` is compact and connected with `μH[1] = 1` and admits a `2`-Lipschitz
closed loop `γ : ℝ → ℝ` onto `Set.Icc 0 1` of variation `≤ 2`. -/
theorem hausdorffMeasure_Icc_zero_one_and_wazewski :
    IsCompact (Icc (0 : ℝ) 1) ∧ IsConnected (Icc (0 : ℝ) 1) ∧ μH[1] (Icc (0 : ℝ) 1) = 1 ∧
      ∃ γ : ℝ → ℝ, LipschitzWith 2 γ ∧ γ 0 = γ 1 ∧ γ '' Icc 0 1 = Icc 0 1 ∧
        eVariationOn γ (Icc 0 1) ≤ 2 := by
  have hmeas : μH[1] (Icc (0 : ℝ) 1) = 1 := by rw [hausdorffMeasure_real, Real.volume_Icc]; norm_num
  obtain ⟨γ, hlip, h01, himg, hvar⟩ := exists_lipschitzWith_surjOn_Icc_of_isCompact_isConnected
    isCompact_Icc (isConnected_Icc zero_le_one) (by rw [hmeas]; exact ENNReal.one_ne_top)
  rw [hmeas] at hlip hvar; norm_num at hlip hvar
  exact ⟨isCompact_Icc, isConnected_Icc zero_le_one, hmeas, γ, hlip, h01, himg, hvar⟩

/-- The planar tripod `planarTripod` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_planarTripod : IsCompact planarTripod :=
  planarTripod_eq_union ▸ (isCompact_Icc.image isometry_tripodHoriz.continuous).union
    (isCompact_Icc.image isometry_tripodVert.continuous)

/-- The planar tripod `planarTripod` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_planarTripod : IsConnected planarTripod :=
  planarTripod_eq_union ▸ ((isConnected_Icc (by norm_num)).image _
    isometry_tripodHoriz.continuous.continuousOn).union
    ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, tripodHoriz_zero⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, tripodVert_zero⟩⟩
    ((isConnected_Icc zero_le_one).image _ isometry_tripodVert.continuous.continuousOn)

/-- The planar tripod `planarTripod` has exact one-dimensional Hausdorff measure `3`. -/
theorem hausdorffMeasure_planarTripod : μH[1] planarTripod = 3 := by
  rw [planarTripod_eq_union]
  let H := tripodHoriz '' Icc (-1 : ℝ) 1; let V := tripodVert '' Icc (0 : ℝ) 1
  have hinter : H ∩ V = {0} := by
    ext v; simp only [H, V, mem_inter_iff, mem_image, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, ⟨by norm_num, by norm_num⟩, tripodHoriz_zero⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, tripodVert_zero⟩⟩⟩
    rintro ⟨⟨x, _, rfl⟩, ⟨_, _, hxy⟩⟩
    have hx0 : x = 0 := by simpa [tripodHoriz, tripodVert] using (congrArg (fun w ↦ w 0) hxy).symm
    simpa [hx0] using tripodHoriz_zero
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
  have hVm : MeasurableSet V :=
    (isCompact_Icc.image isometry_tripodVert.continuous).isClosed.measurableSet
  have hunion := measure_union_add_inter H hVm (μ := μH[1])
  rw [hinter, measure_singleton, add_zero] at hunion; rw [hunion]
  rw [isometry_tripodHoriz.hausdorffMeasure_image (Or.inl zero_le_one),
    isometry_tripodVert.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc, Real.volume_Icc]; norm_num

/-- No injective continuous path in `EuclideanSpace ℝ (Fin 2)` has range equal to `planarTripod`. -/
theorem not_exists_injective_path_range_eq_planarTripod :
    ¬ ∃ (p q : EuclideanSpace ℝ (Fin 2)) (α : Path p q), Injective α ∧ range α = planarTripod := by
  rintro ⟨p, q, α, hα_inj, hα_range⟩
  obtain ⟨t₀, ht₀⟩ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ range α := by rw [hα_range]; simp
  obtain ⟨t₁, ht₁⟩ : tripodHoriz 1 ∈ range α := by rw [hα_range]; simp [tripodHoriz]
  obtain ⟨t₂, ht₂⟩ : tripodHoriz (-1) ∈ range α := by rw [hα_range]; simp [tripodHoriz]
  obtain ⟨t₃, ht₃⟩ : tripodVert 1 ∈ range α := by rw [hα_range]; simp [tripodVert]
  have hsep : ∀ (s₁ s₂ : I) (U V : Set (EuclideanSpace ℝ (Fin 2))),
      ((s₁ < t₀ ∧ s₂ < t₀) ∨ (t₀ < s₁ ∧ t₀ < s₂)) →
      IsOpen U → IsOpen V → Disjoint (planarTripod ∩ U) (planarTripod ∩ V) →
      planarTripod \ {0} ⊆ U ∪ V → α s₁ ∈ U → α s₂ ∈ V → False := by
    intro s₁ s₂ U V hside hUo hVo hdisj hcov hs₁U hs₂V; have ht₀_not : t₀ ∉ uIcc s₁ s₂ := by
      rw [mem_uIcc]; rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      exacts [not_lt_of_ge hb h2, not_lt_of_ge hb h1, not_lt_of_ge ha h1, not_lt_of_ge ha h2]
    have hA_sub : α '' uIcc s₁ s₂ ⊆ U ∪ V := fun _ ⟨u, hu, hux⟩ ↦ hux ▸
      hcov ⟨hα_range ▸ mem_range_self u, fun hu0 ↦ ht₀_not (hα_inj (hu0.trans ht₀.symm) ▸ hu)⟩
    obtain ⟨_, ⟨u, _, rfl⟩, hyU, hyV⟩ := (isPreconnected_uIcc.image _ α.continuous.continuousOn)
      U V hUo hVo hA_sub ⟨α s₁, ⟨s₁, left_mem_uIcc, rfl⟩, hs₁U⟩
      ⟨α s₂, ⟨s₂, right_mem_uIcc, rfl⟩, hs₂V⟩
    exact Set.disjoint_left.mp hdisj ⟨hα_range ▸ mem_range_self u, hyU⟩
      ⟨hα_range ▸ mem_range_self u, hyV⟩
  let c0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
  let c1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 1
  have hc0 : Continuous c0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous c1 := PiLp.continuous_apply 2 _ 1
  have htrip_sep : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ (s₁ s₂ : I),
      ((s₁ < t₀ ∧ s₂ < t₀) ∨ (t₀ < s₁ ∧ t₀ < s₂)) →
      0 < sgn * c0 (α s₁) → sgn * c0 (α s₂) < 0 ∨ 0 < c1 (α s₂) → False := by
    intro sgn hsgn s₁ s₂ hside hs₁ hs₂
    let U := {v : EuclideanSpace ℝ (Fin 2) | 0 < sgn * c0 v}
    let V := {v : EuclideanSpace ℝ (Fin 2) | sgn * c0 v < 0} ∪
      {v : EuclideanSpace ℝ (Fin 2) | 0 < c1 v}
    refine hsep s₁ s₂ U V hside (isOpen_lt continuous_const (continuous_const.mul hc0))
      ((isOpen_lt (continuous_const.mul hc0) continuous_const).union
        (isOpen_lt continuous_const hc1)) ?_ ?_ hs₁ hs₂
    · rw [Set.disjoint_left]; rintro v ⟨hvT, hvU⟩ ⟨_, hvV⟩; change 0 < sgn * v 0 at hvU
      rcases hvT with ⟨_, hv1⟩ | ⟨hv0, _⟩
      · rcases hvV with hlt | hgt
        · exact lt_irrefl _ (hvU.trans hlt)
        · change 0 < v 1 at hgt; linarith
      · simp [hv0] at hvU
    · rintro v ⟨hvT, hv0_ne⟩; rcases lt_trichotomy (sgn * v 0) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · refine Or.inr (Or.inr ?_)
        have hv0 : v 0 = 0 := by rcases hsgn with rfl | rfl <;> linarith
        rcases hvT with ⟨_, hv1⟩ | ⟨_, hv1⟩
        · exfalso; apply hv0_ne; ext i; fin_cases i <;> simp [hv0, hv1]
        · refine lt_of_le_of_ne hv1.1 fun h10 ↦ hv0_ne ?_
          ext i; fin_cases i <;> simp [hv0, h10.symm]
      · exact Or.inl hgt
  have hne0 : ∀ {s : I}, c0 (α s) ≠ 0 ∨ c1 (α s) ≠ 0 → s ≠ t₀ := fun hne h ↦
    hne.elim (fun hc ↦ hc (by simp [c0, h, ht₀])) (fun hc ↦ hc (by simp [c1, h, ht₀]))
  have ht₁_ne : t₁ ≠ t₀ := hne0 (Or.inl (by simp [c0, ht₁, tripodHoriz]))
  have ht₂_ne : t₂ ≠ t₀ := hne0 (Or.inl (by simp [c0, ht₂, tripodHoriz]))
  have ht₃_ne : t₃ ≠ t₀ := hne0 (Or.inr (by simp [c1, ht₃, tripodVert]))
  have h1_pos : 0 < 1 * c0 (α t₁) := by rw [ht₁]; change (0 : ℝ) < 1 * 1; norm_num
  have h2_neg : 1 * c0 (α t₂) < 0 := by rw [ht₂]; change (1 : ℝ) * (-1) < 0; norm_num
  have h3_up : 0 < c1 (α t₃) := by rw [ht₃]; change (0 : ℝ) < 1; norm_num
  have h2_pos : 0 < (-1) * c0 (α t₂) := by rw [ht₂]; change (0 : ℝ) < (-1) * (-1); norm_num
  rcases lt_or_gt_of_ne ht₁_ne with h1lt | h1gt
  · exact htrip_sep (-1) (Or.inr rfl) t₂ t₃ (Or.inr ⟨
      (lt_or_gt_of_ne ht₂_ne).resolve_left fun h2lt ↦
        htrip_sep 1 (Or.inl rfl) t₁ t₂ (Or.inl ⟨h1lt, h2lt⟩) h1_pos (Or.inl h2_neg),
      (lt_or_gt_of_ne ht₃_ne).resolve_left fun h3lt ↦
        htrip_sep 1 (Or.inl rfl) t₁ t₃ (Or.inl ⟨h1lt, h3lt⟩) h1_pos (Or.inr h3_up)⟩)
      h2_pos (Or.inr h3_up)
  · exact htrip_sep (-1) (Or.inr rfl) t₂ t₃ (Or.inl ⟨
      (lt_or_gt_of_ne ht₂_ne).resolve_right fun h2gt ↦
        htrip_sep 1 (Or.inl rfl) t₁ t₂ (Or.inr ⟨h1gt, h2gt⟩) h1_pos (Or.inl h2_neg),
      (lt_or_gt_of_ne ht₃_ne).resolve_right fun h3gt ↦
        htrip_sep 1 (Or.inl rfl) t₁ t₃ (Or.inr ⟨h1gt, h3gt⟩) h1_pos (Or.inr h3_up)⟩)
      h2_pos (Or.inr h3_up)

/-- `planarTripod` admits a `6`-Lipschitz closed loop `γ : ℝ → EuclideanSpace ℝ (Fin 2)` onto
`planarTripod` with `eVariationOn γ (Set.Icc 0 1) ≤ 6`. -/
theorem exists_lipschitzWith_six_surjOn_planarTripod :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), LipschitzWith 6 γ ∧ γ 0 = γ 1 ∧
      γ '' Icc 0 1 = planarTripod ∧ eVariationOn γ (Icc 0 1) ≤ 6 := by
  obtain ⟨γ, hlip, h01, himg, hvar⟩ :=
    exists_lipschitzWith_surjOn_Icc_of_isCompact_isConnected isCompact_planarTripod
      isConnected_planarTripod (by rw [hausdorffMeasure_planarTripod]; exact ENNReal.ofNat_ne_top)
  rw [hausdorffMeasure_planarTripod] at hlip hvar
  rw [show (3 : ℝ≥0∞).toNNReal = 3 from rfl] at hlip; norm_num at hlip
  rw [show (2 : ℝ≥0∞) * 3 = 6 by norm_num] at hvar
  exact ⟨γ, hlip, h01, himg, hvar⟩

/-- Sharpness of connectedness: `{0, 1} ⊆ ℝ` is compact with `μH[1] = 0`, yet disconnected and not
the continuous image of `Set.Icc 0 1`. -/
theorem not_exists_continuousOn_surjOn_pair_real :
    IsCompact ({0, 1} : Set ℝ) ∧ μH[1] ({0, 1} : Set ℝ) = 0 ∧ ¬ IsConnected ({0, 1} : Set ℝ) ∧
      ¬ ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = {0, 1} := by
  have := Measure.nullSingletonClass_hausdorff ℝ one_pos
  have hnconn : ¬ IsConnected ({0, 1} : Set ℝ) := fun hconn ↦ by
    have hhalf : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
      hconn.isPreconnected.Icc_subset (mem_insert (0 : ℝ) {1}) (mem_insert_of_mem 0 rfl)
        ⟨by norm_num, by norm_num⟩
    norm_num at hhalf
  exact ⟨(Set.toFinite ({0, 1} : Set ℝ)).isCompact,
    (Set.toFinite ({0, 1} : Set ℝ)).measure_zero μH[1], hnconn,
    fun ⟨_, hcont, himg⟩ ↦ hnconn (himg ▸ (isConnected_Icc zero_le_one).image _ hcont)⟩

/-- Sharpness of compactness: `Set.Ioo 0 1 ⊆ ℝ` is connected with `μH[1] = 1` and null closure
boundary, yet non-compact and not the continuous image of `Set.Icc 0 1`. -/
theorem not_exists_continuousOn_surjOn_Ioo_real :
    IsConnected (Ioo (0 : ℝ) 1) ∧ μH[1] (Ioo (0 : ℝ) 1) = 1 ∧
      μH[1] (closure (Ioo (0 : ℝ) 1) \ Ioo (0 : ℝ) 1) = 0 ∧
      μH[1] (closure (Ioo (0 : ℝ) 1)) = 1 ∧ ¬ IsCompact (Ioo (0 : ℝ) 1) ∧
      ¬ ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = Ioo 0 1 := by
  have hconn : IsConnected (Ioo (0 : ℝ) 1) := isConnected_Ioo zero_lt_one
  have hmeas : μH[1] (Ioo (0 : ℝ) 1) = 1 := by rw [hausdorffMeasure_real, Real.volume_Ioo]; norm_num
  have hncomp : ¬ IsCompact (Ioo (0 : ℝ) 1) := fun hcomp ↦ by
    have hclosed := hcomp.isClosed.closure_eq; rw [closure_Ioo zero_ne_one] at hclosed
    exact (lt_irrefl (0 : ℝ)) (hclosed ▸ left_mem_Icc.mpr zero_le_one : (0 : ℝ) ∈ Ioo 0 1).1
  exact ⟨hconn, hmeas,
    hconn.hausdorffMeasure_closure_diff_eq_zero (by rw [hmeas]; exact ENNReal.one_ne_top),
    by rw [hconn.hausdorffMeasure_closure, hmeas], hncomp,
    fun ⟨_, hcont, himg⟩ ↦ hncomp (himg ▸ isCompact_Icc.image_of_continuousOn hcont)⟩
end Witnesses
end MeasureTheory
end
