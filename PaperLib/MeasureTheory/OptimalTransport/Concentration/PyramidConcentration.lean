module

public import PaperLib.MeasureTheory.OptimalTransport.Concentration.PyramidSpace
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.CouplingDistance
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.SphereConcentration

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Pyramid Concentration Equivalence and Convergence of Spheres to the Gaussian Pyramid

This module formalizes two foundational theorems of metric measure concentration theory:

1. **Weak convergence of associated pyramids vs. observable convergence**: for a sequence of
   isomorphism classes $X_n \in \mathcal{X}$ and $X_0 \in \mathcal{X}$, the associated pyramids
   $\mathcal{P}_{X_n}$ converge weakly to $\mathcal{P}_{X_0}$ in $(\Pi, \tau_W)$ if and only if
   $X_n$ concentrates to $X_0$ in Gromov's observable distance (`obsEDist` / `obsDist`).
2. **The Gaussian pyramid and sphere limit**: the monotone limit
   $\mathcal{P}_{\gamma^\infty} = \overline{\bigcup_{k \in \mathbb{N}} \mathcal{P}_{\gamma^k}}$
   of finite-dimensional standard Gaussian spaces forms a pyramid `MetricMeasure.gaussianPyramid`,
   and the associated pyramids of the canonical spheres $S^{n+1}(\sqrt{n+1})$ converge weakly to
   `gaussianPyramid` as $n \to \infty$.

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MetricMeasure

/-! ### Part 1: Shared Coupling, Projection, Clamp, and Median Helpers -/

private lemma mmClass_ofProbMeasure_probMeasure (A : FullProbMMSpace) :
    MMClass.ofProbMeasure A.probMeasure = MMClass.mk A := by
  refine le_antisymm ?_ ?_ <;> rw [MMClass.ofProbMeasure_def, MMClass.mk_le_mk_iff]
  · exact FullProbMMSpace.exists_map_ofProbMeasure_of_eq A LipschitzWith.id A.probMeasure
      (by rw [FullProbMMSpace.toMeasure_probMeasure, Measure.map_id])
  · exact ⟨FullProbMMSpace.ofProbMeasureInclusion A.probMeasure,
      (FullProbMMSpace.ofProbMeasureInclusion_isometry A.probMeasure).lipschitzWith,
      FullProbMMSpace.ofProbMeasureInclusion_measurePreserving A.probMeasure⟩

private lemma ofProbMeasure_map_le {A : FullProbMMSpace} {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {f : A.carrier → Y} (hf : LipschitzWith 1 f) :
    MMClass.ofProbMeasure (A.space.reference.map f).toProbabilityMeasure ≤ MMClass.mk A := by
  rw [MMClass.ofProbMeasure_def, MMClass.mk_le_mk_iff]
  exact FullProbMMSpace.exists_map_ofProbMeasure_of_eq A hf _
    (Measure.coe_toProbabilityMeasure _).symm

private lemma dist_ofProbMeasure_le_two_mul_levyProkhorovDist {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (μ ν : ProbabilityMeasure Y) :
    dist (MMClass.ofProbMeasure μ) (MMClass.ofProbMeasure ν) ≤
      2 * MeasureTheory.levyProkhorovDist (μ : Measure Y) (ν : Measure Y) := by
  simpa only [← MMClass.dist_mk, ← MMClass.ofProbMeasure_def] using
    boxDist_ofProbMeasure_le_two_mul_levyProkhorovDist μ ν

private lemma boxInfDist_le_dist_add {X Y : MMClass} {A : Set MMClass} :
    boxInfDist X A ≤ dist X Y + boxInfDist Y A := by
  rw [boxInfDist_def, boxInfDist_def]
  exact (Metric.infDist_le_infDist_add_dist (y := Y)).trans_eq (add_comm _ _)

private lemma exists_cube_map_of_orientedBoxDist_lt {A : FullProbMMSpace} {T : MMClass}
    (hTfin : T.IsFinite) {r : ℝ} (hT_box : (MMClass.mk A).orientedBoxDist T < r)
    (hr1 : r < 1) :
    ∃ (ν : ProbabilityMeasure (Fin T.supportCard → Set.Icc (0 : ℝ) T.diam))
      (u : A.carrier → Fin T.supportCard → Set.Icc (0 : ℝ) T.diam),
      LipschitzWith 1 u ∧ MeasurePreserving u A.space.reference (ν : Measure _) ∧
      dist T (MMClass.ofProbMeasure ν) ≤ r := by
  obtain ⟨Z, hZ_cube, hZA, hTZ⟩ :=
    MMClass.exists_mem_cubeClass_le_of_orientedBoxDist_lt hTfin hT_box hr1
  rw [MMClass.cubeClass_def, Set.mem_range] at hZ_cube; obtain ⟨ν, rfl⟩ := hZ_cube
  obtain ⟨u₀, hu₀_lip, hu₀_mp⟩ := (MMClass.mk_le_mk_iff).mp (MMClass.ofProbMeasure_def ν ▸ hZA)
  exact ⟨ν, FullProbMMSpace.ofProbMeasureInclusion ν ∘ u₀,
    by simpa using (FullProbMMSpace.ofProbMeasureInclusion_isometry ν).lipschitzWith.comp hu₀_lip,
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν).comp hu₀_mp, hTZ⟩

private lemma comap_prodMap_isCoupling {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [SecondCountableTopology X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [MeasurableSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [SecondCountableTopology Y₂] [MeasurableSpace Y₂] [BorelSpace Y₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {ν₁ : Measure Y₁} {ν₂ : Measure Y₂}
    {f : X₁ → Y₁} (hf_cl : Topology.IsClosedEmbedding f) (hf_mp : MeasurePreserving f μ₁ ν₁)
    {g : X₂ → Y₂} (hg_cl : Topology.IsClosedEmbedding g) (hg_mp : MeasurePreserving g μ₂ ν₂)
    {γ : Measure (Y₁ × Y₂)} (hγ : TauCeti.IsCoupling γ ν₁ ν₂) :
    TauCeti.IsCoupling (γ.comap (Prod.map f g)) μ₁ μ₂ := by
  have hF := (hf_cl.prodMap hg_cl).measurableEmbedding
  have hnull₁ : γ (Set.range f ×ˢ Set.univ)ᶜ = 0 := by
    rw [show (Set.range f ×ˢ Set.univ)ᶜ = (Set.range f)ᶜ ×ˢ Set.univ by ext ⟨_, _⟩; simp,
      hγ.measure_prod_univ hf_cl.isClosed_range.measurableSet.compl,
      ← hf_mp.measure_preimage hf_cl.isClosed_range.measurableSet.compl.nullMeasurableSet,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty]
  have hnull₂ : γ (Set.univ ×ˢ Set.range g)ᶜ = 0 := by
    rw [show (Set.univ ×ˢ Set.range g)ᶜ = Set.univ ×ˢ (Set.range g)ᶜ by ext ⟨_, _⟩; simp,
      hγ.measure_univ_prod hg_cl.isClosed_range.measurableSet.compl,
      ← hg_mp.measure_preimage hg_cl.isClosed_range.measurableSet.compl.nullMeasurableSet,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty]
  refine ⟨Measure.ext fun s hs ↦ ?_, Measure.ext fun t ht ↦ ?_⟩
  · have hi := hf_cl.measurableEmbedding.measurableSet_image.mpr hs
    rw [Measure.fst_apply hs, hF.comap_apply, show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext; simp,
      Set.prodMap_image_prod, Set.image_univ, show (f '' s) ×ˢ Set.range g =
        ((f '' s) ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.range g) by ext ⟨_, _⟩; simp,
      measure_inter_conull hnull₂, hγ.measure_prod_univ hi,
      ← hf_mp.measure_preimage hi.nullMeasurableSet, hf_cl.injective.preimage_image s]
  · have hi := hg_cl.measurableEmbedding.measurableSet_image.mpr ht
    rw [Measure.snd_apply ht, hF.comap_apply, show Prod.snd ⁻¹' t = Set.univ ×ˢ t by ext; simp,
      Set.prodMap_image_prod, Set.image_univ, show Set.range f ×ˢ (g '' t) =
        (Set.univ ×ˢ (g '' t)) ∩ (Set.range f ×ˢ Set.univ) by ext ⟨_, _⟩; simp [and_comm],
      measure_inter_conull hnull₁, hγ.measure_univ_prod hi,
      ← hg_mp.measure_preimage hi.nullMeasurableSet, hg_cl.injective.preimage_image t]

private lemma exists_coupling_pullback_right (A : FullProbMMSpace) {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (ν : ProbabilityMeasure Y) (γ : Measure (A.carrier × Y))
    (hγ : TauCeti.IsCoupling γ A.space.reference ν)
    {R : Set (A.carrier × Y)} (hR : IsClosed R) {δ : ℝ≥0∞} (hcompl : γ Rᶜ ≤ δ) :
    ∃ (π : TauCeti.Coupling A.probMeasure (FullProbMMSpace.ofProbMeasure ν).probMeasure)
      (S' : Set (A.carrier × (FullProbMMSpace.ofProbMeasure ν).carrier)),
      IsClosed S' ∧ (∀ p ∈ S', (p.1, FullProbMMSpace.ofProbMeasureInclusion ν p.2) ∈ R) ∧
        1 - (π : Measure (A.carrier × (FullProbMMSpace.ofProbMeasure ν).carrier)) S' ≤ δ := by
  let ι := FullProbMMSpace.ofProbMeasureInclusion ν
  have hι_cl := (FullProbMMSpace.ofProbMeasureInclusion_isometry ν).isClosedEmbedding
  have hF_emb :=
    ((Topology.IsClosedEmbedding.id (X := A.carrier)).prodMap hι_cl).measurableEmbedding
  have hc := comap_prodMap_isCoupling (Topology.IsClosedEmbedding.id (X := A.carrier))
    (MeasurePreserving.id A.space.reference) hι_cl
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν) hγ
  have hprob : IsProbabilityMeasure (γ.comap (Prod.map id ι)) :=
    ⟨by rw [← Measure.fst_univ, hc.fst_eq, measure_univ]⟩
  have hS'_cl : IsClosed (Prod.map id ι ⁻¹' R) :=
    hR.preimage (continuous_id.prodMap hι_cl.continuous)
  refine ⟨⟨⟨γ.comap (Prod.map id ι), hprob⟩, hc⟩, Prod.map id ι ⁻¹' R, hS'_cl, fun _ hp ↦ hp, ?_⟩
  rw [← prob_compl_eq_one_sub hS'_cl.measurableSet, ← Set.preimage_compl]
  exact (hF_emb.comap_apply _ _).symm ▸
    (measure_mono (Set.image_preimage_subset _ _)).trans hcompl

private lemma boxEDist_ofProbMeasure_le_of_isClosed_coupling {Y₁ Y₂ : Type}
    [MetricSpace Y₁] [MeasurableSpace Y₁] [CompleteSpace Y₁] [SecondCountableTopology Y₁]
    [BorelSpace Y₁] [MetricSpace Y₂] [MeasurableSpace Y₂] [CompleteSpace Y₂]
    [SecondCountableTopology Y₂] [BorelSpace Y₂]
    (μ : ProbabilityMeasure Y₁) (ν : ProbabilityMeasure Y₂)
    {π : Measure (Y₁ × Y₂)} (hπ : TauCeti.IsCoupling π (μ : Measure Y₁) (ν : Measure Y₂))
    {T : Set (Y₁ × Y₂)} (hT : IsClosed T) {ε δ : ℝ≥0∞} (hδ : δ < 1) (hcompl : π Tᶜ ≤ δ)
    (hdist : ∀ p ∈ T, ∀ q ∈ T, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ ε) :
    boxEDist (FullProbMMSpace.ofProbMeasure μ) (FullProbMMSpace.ofProbMeasure ν) ≤ max ε δ := by
  let f := FullProbMMSpace.ofProbMeasureInclusion μ
  let g := FullProbMMSpace.ofProbMeasureInclusion ν
  have hf_iso := FullProbMMSpace.ofProbMeasureInclusion_isometry μ
  have hg_iso := FullProbMMSpace.ofProbMeasureInclusion_isometry ν
  have hF_emb := (hf_iso.isClosedEmbedding.prodMap hg_iso.isClosedEmbedding).measurableEmbedding
  have hc := comap_prodMap_isCoupling hf_iso.isClosedEmbedding
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving μ) hg_iso.isClosedEmbedding
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν) hπ
  have hprob : IsProbabilityMeasure (π.comap (Prod.map f g)) :=
    ⟨by rw [← Measure.fst_univ, hc.fst_eq, measure_univ]⟩
  let S := Prod.map f g ⁻¹' T
  have hS_cl : IsClosed S :=
    hT.preimage (hf_iso.isClosedEmbedding.continuous.prodMap hg_iso.isClosedEmbedding.continuous)
  have hS_compl : (π.comap (Prod.map f g)) Sᶜ ≤ δ := by
    rw [← Set.preimage_compl, hF_emb.comap_apply]
    exact (measure_mono (Set.image_preimage_subset (Prod.map f g) Tᶜ)).trans hcompl
  have hS_ne : S ≠ ∅ := fun h ↦
    hδ.not_ge (by simpa [h, measure_univ] using hS_compl : (1 : ℝ≥0∞) ≤ δ)
  have hS_dist : setDistortion S ≤ ε := by
    simp only [setDistortion_def, hS_ne, ↓reduceIte, iSup_le_iff]
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
    rw [← hf_iso.dist_eq a₁ a₂, ← hg_iso.dist_eq b₁ b₂]
    exact hdist (f a₁, g b₁) h₁ (f a₂, g b₂) h₂
  exact (boxEDist_le_of_isClosed ⟨⟨π.comap (Prod.map f g), hprob⟩, hc⟩ hS_cl).trans
    (max_le_max hS_dist (by rwa [← prob_compl_eq_one_sub hS_cl.measurableSet]))

private lemma levyProkhorovEDist_map_le_of_lipschitzWith_one {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ ν : Measure X} {h : X → Y} (hh : LipschitzWith 1 h) :
    MeasureTheory.levyProkhorovEDist (μ.map h) (ν.map h) ≤
      MeasureTheory.levyProkhorovEDist μ ν := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε _ hB ↦ ?_
  have hhm : Measurable h := hh.continuous.measurable
  have hth : Metric.thickening ε.toReal (h ⁻¹' B) ⊆ h ⁻¹' Metric.thickening ε.toReal B := by
    intro x hx; obtain ⟨x', hx', hdx⟩ := Metric.mem_thickening_iff.mp hx
    exact Metric.mem_thickening_iff.mpr ⟨h x', hx',
      (by simpa using hh.dist_le_mul x x' : dist (h x) (h x') ≤ dist x x').trans_lt hdx⟩
  simp only [Measure.map_apply hhm hB,
    Measure.map_apply hhm Metric.isOpen_thickening.measurableSet]
  exact ⟨(left_measure_le_of_levyProkhorovEDist_lt hε (hhm hB)).trans
      (add_le_add_left (measure_mono hth) _),
    (right_measure_le_of_levyProkhorovEDist_lt hε (hhm hB)).trans
      (add_le_add_left (measure_mono hth) _)⟩

private lemma levyProkhorovEDist_map_le_of_measure_dist_gt_le {Ω X : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {r : ℝ} (hr : 0 < r) (hprob : P {ω | r ≤ dist (f ω) (g ω)} ≤ ENNReal.ofReal r) :
    MeasureTheory.levyProkhorovEDist (P.map f) (P.map g) ≤ ENNReal.ofReal r := by
  have : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf .univ]; simp⟩
  have : IsProbabilityMeasure (P.map g) := ⟨by rw [Measure.map_apply hg .univ]; simp⟩
  refine levyProkhorovEDist_le_of_forall _ _ (ENNReal.ofReal r) fun ε B hε hεtop hB ↦ ?_
  have hεr : r < ε.toReal := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
    ((ENNReal.ofReal_pos.mpr hr).trans hε).ne' hεtop.ne)).mp (by simpa [hεtop.ne] using hε)
  have hsub {u v : Ω → X} :
      u ⁻¹' B ⊆ v ⁻¹' Metric.thickening ε.toReal B ∪ {ω | r ≤ dist (u ω) (v ω)} := fun ω hω ↦
    if hd : r ≤ dist (u ω) (v ω) then Or.inr hd else Or.inl <| Metric.mem_thickening_iff.mpr
      ⟨u ω, hω, by rw [dist_comm]; exact (lt_of_not_ge hd).trans hεr⟩
  rw [Measure.map_apply hf hB, Measure.map_apply hg Metric.isOpen_thickening.measurableSet,
    Measure.map_apply hg hB, Measure.map_apply hf Metric.isOpen_thickening.measurableSet]
  exact ⟨(measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
      (hprob.trans hε.le))), (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (by simpa only [dist_comm] using hprob.trans hε.le)))⟩

private lemma exists_mem_ball_of_isClosed {X Y : FullProbMMSpace} {δ : ℝ} (hδ : 0 < δ)
    (hdist : dist (MMClass.mk X) (MMClass.mk Y) < δ) :
    ∃ (π : TauCeti.Coupling X.probMeasure Y.probMeasure) (S : Set (X.carrier × Y.carrier)),
      IsClosed S ∧ (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| < δ) ∧
        1 - (π : Measure (X.carrier × Y.carrier)) S < ENNReal.ofReal δ := by
  have hed : boxEDist X Y < ENNReal.ofReal δ := by
    rw [MMClass.dist_mk, boxDist_def] at hdist
    rwa [← ENNReal.ofReal_toReal (boxEDist_ne_top X Y), ENNReal.ofReal_lt_ofReal_iff hδ]
  obtain ⟨π, S, hS_cl, hS_lt⟩ := by simpa only [boxEDist_def, iInf_lt_iff, exists_prop] using hed
  have hSne : S ≠ ∅ := by rintro rfl; simp at hS_lt
  have hdist_le (p q : X.carrier × Y.carrier) (hp : p ∈ S) (hq : q ∈ S) :
      ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ setDistortion S := by
    rw [setDistortion_def, ite_eq_right_iff.mpr fun h ↦ absurd h hSne]
    exact le_iSup₂ (f := fun (a : S) (b : S) ↦
      ENNReal.ofReal |dist a.val.1 b.val.1 - dist a.val.2 b.val.2|) ⟨p, hp⟩ ⟨q, hq⟩
  exact ⟨π, S, hS_cl, fun p hp q hq ↦ (ENNReal.ofReal_lt_ofReal_iff hδ).mp
    ((hdist_le p q hp hq).trans_lt ((le_max_left _ _).trans_lt hS_lt)),
    (le_max_right _ _).trans_lt hS_lt⟩

private lemma exists_median {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    ∃ m : ℝ, (2 : ℝ≥0∞)⁻¹ ≤ μ {x | f x ≤ m} ∧ (2 : ℝ≥0∞)⁻¹ ≤ μ {x | m ≤ f x} := by
  let S : Set ℝ := {t | (2 : ℝ≥0∞)⁻¹ ≤ μ (f ⁻¹' Set.Iic t)}
  have hdec (a : ℕ → ℝ) (ha : Antitone a) :
      Tendsto (fun k ↦ μ (f ⁻¹' Set.Iic (a k))) atTop (𝓝 (μ (⋂ k, f ⁻¹' Set.Iic (a k)))) :=
    tendsto_measure_iInter_atTop (fun _ ↦ (hf measurableSet_Iic).nullMeasurableSet)
      (fun _ _ h ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr (ha h))) ⟨0, measure_ne_top μ _⟩
  have hS_ne : S.Nonempty := by
    have huniv : (⋃ n : ℕ, f ⁻¹' Set.Iic (n : ℝ)) = Set.univ :=
      Set.iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_ge (f x)
    have hlim : Tendsto (fun n : ℕ ↦ μ (f ⁻¹' Set.Iic (n : ℝ))) atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n : ℕ ↦ f ⁻¹' Set.Iic (n : ℝ))
        fun _ _ hij ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
      rwa [huniv, measure_univ] at h
    obtain ⟨N, hN⟩ := (hlim.eventually (le_mem_nhds (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))).exists
    exact ⟨N, hN⟩
  have hS_bdd : BddBelow S := by
    have h0 : (⋂ n : ℕ, f ⁻¹' Set.Iic (-(n : ℝ))) = ∅ := Set.eq_empty_of_forall_notMem
      fun x hx ↦ let ⟨N, hN⟩ := exists_nat_gt (-f x)
      (Set.mem_iInter.mp hx N).not_gt (by linarith)
    have hlim : Tendsto (fun n : ℕ ↦ μ (f ⁻¹' Set.Iic (-(n : ℝ)))) atTop (𝓝 0) := by
      simpa only [h0, measure_empty] using
        hdec (fun n : ℕ ↦ -(n : ℝ)) fun (i j : ℕ) hij ↦ neg_le_neg (Nat.cast_le.mpr hij)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))).exists
    exact ⟨-(N : ℝ), fun t ht ↦ not_lt.mp fun hlt ↦ ((measure_mono (Set.preimage_mono
      (Set.Iic_subset_Iic.mpr hlt.le))).trans_lt hN).not_ge ht⟩
  let m : ℝ := sInf S; let inv (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hinv (k : ℕ) : 0 < inv k := by positivity
  refine ⟨m, ?_, ?_⟩
  · have hEq : (⋂ k : ℕ, f ⁻¹' Set.Iic (m + inv k)) = f ⁻¹' Set.Iic m := Subset.antisymm
      (fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε
        by linarith [show f x ≤ m + inv k from Set.mem_iInter.mp hx k])
      (Set.subset_iInter fun k x hx ↦ le_add_of_le_of_nonneg hx (hinv k).le)
    refine ge_of_tendsto (hEq ▸ hdec (fun k ↦ m + inv k) fun _ _ h ↦ by dsimp [inv]; gcongr)
      (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨t, htS, htm⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right m (hinv k))
    exact htS.trans (measure_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr htm.le)))
  · have hEq : (⋂ k : ℕ, f ⁻¹' Set.Ioi (m - inv k)) = {x | m ≤ f x} := Subset.antisymm
      (fun x hx ↦ show m ≤ f x from le_of_forall_pos_lt_add fun ε hε ↦
        let ⟨k, hk⟩ := exists_nat_one_div_lt hε
        by linarith [show m - inv k < f x from Set.mem_iInter.mp hx k])
      (Set.subset_iInter fun k x (hx : m ≤ f x) ↦ show m - inv k < f x by linarith [hinv k])
    have hlim : Tendsto (fun k : ℕ ↦ μ (f ⁻¹' Set.Ioi (m - inv k))) atTop (𝓝 (μ {x | m ≤ f x})) :=
      hEq ▸ tendsto_measure_iInter_atTop (fun _ ↦ (hf measurableSet_Ioi).nullMeasurableSet)
        (fun _ _ h ↦ Set.preimage_mono (Set.Ioi_subset_Ioi (by dsimp [inv]; gcongr)))
        ⟨0, measure_ne_top μ _⟩
    refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hcompl : μ (f ⁻¹' Set.Iic (m - inv k)) < (2 : ℝ≥0∞)⁻¹ :=
      not_le.mp fun hmem ↦ (csInf_le hS_bdd hmem).not_gt (by linarith [hinv k])
    rw [show f ⁻¹' Set.Ioi (m - inv k) = (f ⁻¹' Set.Iic (m - inv k))ᶜ by ext; simp,
      prob_compl_eq_one_sub (hf measurableSet_Iic)]
    exact (ENNReal.add_sub_cancel_left (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).symm.trans_le
      (by rw [ENNReal.inv_two_add_inv_two]; exact tsub_le_tsub_left hcompl.le 1)

private def clampIcc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : Set.Icc a b :=
  ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma lipschitzWith_clampIcc {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith 1 (clampIcc hab) := by
  have h1 (u v : ℝ) : max a (min b u) - max a (min b v) ≤ |u - v| := by
    refine sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left a (min b v), abs_nonneg (u - v)]) ?_)
    rcases le_total b v with hbv | hvb
    · rw [min_eq_left hbv]; linarith [min_le_left b u, le_max_right a b, abs_nonneg (u - v)]
    · rw [min_eq_right hvb]; linarith [min_le_right b u, le_max_right a v, le_abs_self (u - v)]
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp only [clampIcc]
  exact abs_sub_le_iff.mpr ⟨h1 x y, by simpa only [abs_sub_comm] using h1 y x⟩

private lemma abs_sub_clampIcc_le {a b : ℝ} (hab : a ≤ b) (s : Set.Icc a b) (t : ℝ) :
    |(s : ℝ) - (clampIcc hab t : ℝ)| ≤ |(s : ℝ) - t| := by
  have hs : clampIcc hab (s : ℝ) = s :=
    Subtype.ext (by dsimp [clampIcc]; rw [min_eq_right s.property.2, max_eq_right s.property.1])
  simpa only [Subtype.dist_eq, Real.dist_eq, hs, NNReal.coe_one, one_mul] using
    (lipschitzWith_clampIcc hab).dist_le_mul (s : ℝ) t

private lemma clampIcc_eq_self {a b t : ℝ} (hab : a ≤ b)
    (ht : (clampIcc hab t : ℝ) ∈ Set.Ioo a b) : (clampIcc hab t : ℝ) = t := by
  dsimp only [clampIcc] at ht ⊢
  have hmin : min b t < b := (le_max_right a (min b t)).trans_lt ht.2
  rw [min_eq_right (le_of_not_gt fun h ↦ (min_eq_left h.le ▸ hmin).false)] at ht ⊢
  exact max_eq_right (le_of_not_gt fun h ↦ by simp [max_eq_left h.le] at ht)

/-! ### Part 2: Weak Convergence of Associated Pyramids and Observable Convergence -/

private lemma orientedBoxDist_ofProbMeasure_map_le {A B : FullProbMMSpace}
    {p : A.carrier → B.carrier} (hp_meas : Measurable p) {K : Set A.carrier}
    {ε : ℝ} (hε : 0 < ε) (hK_lip : ∀ x ∈ K, ∀ x' ∈ K, dist (p x) (p x') ≤ dist x x' + ε)
    (hK_compl : A.space.reference Kᶜ ≤ ENNReal.ofReal ε) :
    (MMClass.mk A).orientedBoxDist
      (MMClass.ofProbMeasure (A.space.reference.map p).toProbabilityMeasure) ≤ ε := by
  let ν : ProbabilityMeasure B.carrier := (A.space.reference.map p).toProbabilityMeasure
  let γ : Measure (A.carrier × B.carrier) := A.space.reference.map fun x ↦ (x, p x)
  have hγ : TauCeti.IsCoupling γ A.space.reference (ν : Measure B.carrier) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_id'.prodMk hp_meas)]
        exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd (measurable_id'.prodMk hp_meas),
          Measure.coe_toProbabilityMeasure]; rfl⟩
  let S₀ : Set (A.carrier × B.carrier) := (fun x ↦ (x, p x)) '' K
  have hR_compl : γ (closure S₀)ᶜ ≤ ENNReal.ofReal ε := by
    rw [Measure.map_apply (measurable_id'.prodMk hp_meas) isClosed_closure.measurableSet.compl,
      Set.preimage_compl]
    exact (measure_mono (Set.compl_subset_compl.mpr fun x (hx : x ∈ K) ↦
      show (x, p x) ∈ closure S₀ from subset_closure ⟨x, hx, rfl⟩)).trans hK_compl
  have hR_dist : ∀ q₁ ∈ closure S₀, ∀ q₂ ∈ closure S₀, dist q₁.2 q₂.2 - dist q₁.1 q₂.1 ≤ ε :=
    fun q₁ h₁ q₂ h₂ ↦ (by
      rw [← closure_prod_eq]
      refine (isClosed_le (((continuous_snd.comp continuous_fst).dist
        (continuous_snd.comp continuous_snd)).sub ((continuous_fst.comp continuous_fst).dist
        (continuous_fst.comp continuous_snd))) continuous_const).closure_subset_iff.mpr ?_
      rintro ⟨_, _⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
      change dist (p x₁) (p x₂) - dist x₁ x₂ ≤ ε; linarith [hK_lip x₁ hx₁ x₂ hx₂] :
      closure S₀ ×ˢ closure S₀ ⊆ {z | dist z.1.2 z.2.2 - dist z.1.1 z.2.1 ≤ ε})
      (Set.mk_mem_prod h₁ h₂)
  obtain ⟨π, S', hS'_cl, hS'_sub, hS'_compl⟩ :=
    exists_coupling_pullback_right A ν γ hγ isClosed_closure hR_compl
  rw [MMClass.ofProbMeasure_def, MMClass.orientedBoxDist_mk, MetricMeasure.orientedBoxDist_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((orientedBoxEDist_le_of_isClosed π
    hS'_cl).trans (max_le ?_ hS'_compl))).trans_eq (ENNReal.toReal_ofReal hε.le)
  simp only [orientedSetDistortion_def, iSup_le_iff]
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
  refine ENNReal.ofReal_le_ofReal ((FullProbMMSpace.ofProbMeasureInclusion_isometry ν).dist_eq _ _
    ▸ hR_dist _ (hS'_sub (a₁, b₁) h₁) _ (hS'_sub (a₂, b₂) h₂))

private lemma tendsto_orientedBoxDist_of_tendsto_obsEDist {A : ℕ → FullProbMMSpace}
    {A₀ : FullProbMMSpace} (hconc : Tendsto (fun n ↦ (A n).obsEDist A₀) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (MMClass.mk (A n)).orientedBoxDist (MMClass.mk A₀)) atTop (𝓝 0) := by
  obtain ⟨p, K, ε, _, hp_meas, _, hε_pos, hε_tend, _, hLP_tend, hK_lip, hK_compl, _⟩ :=
    FullProbMMSpace.exists_lipschitz_of_tendsto_obsEDist hconc
  let νs := fun n ↦ ((A n).space.reference.map (p n)).toProbabilityMeasure
  have hbox_tend : Tendsto (fun n ↦ dist (MMClass.ofProbMeasure (νs n)) (MMClass.mk A₀))
      atTop (𝓝 0) := by
    rw [← mmClass_ofProbMeasure_probMeasure A₀]
    exact tendsto_iff_dist_tendsto_zero.mp
      (MMClass.tendsto_ofProbMeasure_of_tendsto_probabilityMeasure hLP_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hε_tend.add hbox_tend)
    (fun _ ↦ MMClass.orientedBoxDist_nonneg _ _) fun n ↦
    (MMClass.orientedBoxDist_triangle _ (MMClass.ofProbMeasure (νs n)) _).trans (add_le_add
      (orientedBoxDist_ofProbMeasure_map_le (hp_meas n) (hε_pos n) (hK_lip n) (hK_compl n))
      (MMClass.orientedBoxDist_le_boxDist _ _))

namespace Pyramid

/-- Forward direction of Shioya's concentration–pyramid equivalence: observable convergence
$X_n \to X_0$ implies weak convergence of associated pyramids $\mathcal{P}_{X_n} \to
\mathcal{P}_{X_0}$. -/
theorem tendsto_associated_of_tendsto_obsEDist {X : ℕ → MMClass} {X₀ : MMClass}
    (hconc : Tendsto (fun n ↦ (X n).obsEDist X₀) atTop (𝓝 0)) :
    Tendsto (fun n ↦ associated (X n)) atTop (𝓝 (associated X₀)) := by
  choose A hA using fun n ↦ MMClass.mk_surjective (X n)
  obtain ⟨A₀, hA₀⟩ := MMClass.mk_surjective X₀
  have hconcA : Tendsto (fun n ↦ (A n).obsEDist A₀) atTop (𝓝 0) := by
    simpa only [← hA, ← hA₀, MMClass.obsEDist_mk] using hconc
  have horient : Tendsto (fun n ↦ (X n).orientedBoxDist X₀) atTop (𝓝 0) := by
    simpa only [← hA, ← hA₀] using tendsto_orientedBoxDist_of_tendsto_obsEDist hconcA
  refine tendsto_weakTop_iff_isWeakLimit.mpr (isWeakLimit_iff.mpr ⟨fun Y hY ↦ ?_, fun Y hY ↦ ?_⟩)
  · have hX₀Y : X₀.orientedBoxDist Y = 0 :=
      (MMClass.orientedBoxDist_eq_zero_iff X₀ Y).mpr (mem_associated_iff.mp hY)
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨T, hTY, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite Y (δ / 3) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hTY
    filter_upwards [(Metric.tendsto_nhds.mp horient) (δ / 3) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MMClass.orientedBoxDist_nonneg _ _)] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg]
    have htri := boxInfDist_le_dist_add (X := Y) (Y := T) (A := (associated (X n) : Set MMClass))
    rw [coe_associated, ← MMClass.orientedBoxDist_eq_boxInfDist_associated hTfin] at htri
    rw [coe_associated]
    linarith [MMClass.orientedBoxDist_triangle X₀ Y T, MMClass.orientedBoxDist_le_boxDist Y T,
      MMClass.orientedBoxDist_triangle (X n) X₀ T]
  · by_contra hnot; have hlim_zero : liminf (fun n ↦ boxInfDist Y
        (associated (X n) : Set MMClass)) atTop ≤ 0 := not_lt.mp hnot
    have hpos_Y : 0 < X₀.orientedBoxDist Y := lt_of_le_of_ne (MMClass.orientedBoxDist_nonneg X₀ Y)
      (fun h ↦ hY (mem_associated_iff.mpr ((MMClass.orientedBoxDist_eq_zero_iff X₀ Y).mp h.symm)))
    obtain ⟨T, hTY, hTfin⟩ :=
      Metric.dense_iff.mp MMClass.dense_isFinite Y (X₀.orientedBoxDist Y / 4) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hTY
    have hXT_gt : dist Y T < X₀.orientedBoxDist T := by
      linarith [MMClass.orientedBoxDist_triangle X₀ T Y,
        (MMClass.orientedBoxDist_le_boxDist T Y).trans_eq (dist_comm T Y)]
    let r : ℝ := (dist Y T + X₀.orientedBoxDist T) / 2; let r₀ : ℝ := (dist Y T + r) / 2
    have hr_lt1 : r < 1 := by have := MMClass.orientedBoxDist_le_one X₀ T; dsimp [r]; linarith
    have ⟨hr0_lt, hr0_lt_r, hr_lt_X₀⟩ : dist Y T < r₀ ∧ r₀ < r ∧ r < X₀.orientedBoxDist T :=
      ⟨by dsimp [r₀, r]; linarith, by dsimp [r₀, r]; linarith, by dsimp [r]; linarith⟩
    let m : ℕ := T.supportCard; let D : ℝ := T.diam; let Q := Fin m → Set.Icc (0 : ℝ) D
    have hm_pos : 1 ≤ m := MMClass.one_le_supportCard_of_isFinite hTfin
    have hD0 : 0 ≤ D := MMClass.diam_nonneg T
    obtain ⟨p, _, ε, _, hp_meas, _, hε_pos, hε_tend, hkf, hLP_p, _, _, _⟩ :=
      FullProbMMSpace.exists_lipschitz_of_tendsto_obsEDist hconcA
    have hLP_dist : Tendsto (fun n ↦ MeasureTheory.levyProkhorovDist
        ((A n).space.reference.map (p n)) A₀.space.reference) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, MeasureTheory.LevyProkhorov.dist_probabilityMeasure_def,
        Measure.coe_toProbabilityMeasure, FullProbMMSpace.toMeasure_probMeasure] using
        tendsto_iff_dist_tendsto_zero.mp
          ((MeasureTheory.LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto
            A₀.probMeasure).comp hLP_p)
    have herr_tend : Tendsto (fun n ↦ 2 * ((2 * (m : ℝ) + 1) * ε n +
        MeasureTheory.levyProkhorovDist ((A n).space.reference.map (p n)) A₀.space.reference))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hε_tend).add hLP_dist))
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (herr_tend.eventually (gt_mem_nhds (sub_pos.mpr hr0_lt_r)))
    have hfreq : ∃ᶠ n in atTop, boxInfDist Y (associated (X n) : Set MMClass) < r₀ - dist Y T :=
      frequently_lt_of_liminf_lt (Filter.isCoboundedUnder_ge_of_le atTop fun _ ↦
        boxInfDist_le_one_of_point_mem (associated _).point_mem)
        (hlim_zero.trans_lt (sub_pos.mpr hr0_lt))
    obtain ⟨n, hn_lt, hnN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
    have hbox_T_lt : (X n).orientedBoxDist T < r₀ := by
      rw [MMClass.orientedBoxDist_eq_boxInfDist_associated hTfin, ← coe_associated (X n)]
      linarith [boxInfDist_le_dist_add (X := T) (Y := Y)
        (A := (associated (X n) : Set MMClass)), dist_comm T Y]
    obtain ⟨ν, u, hu_lip, hu_mp, hTZ⟩ :=
      exists_cube_map_of_orientedBoxDist_lt hTfin (hA n ▸ hbox_T_lt) (hr0_lt_r.trans hr_lt1)
    have hcoord : ∀ i : Fin m, ∃ g : A₀.carrier → ℝ, LipschitzWith 1 g ∧
        kyFanEDist (A n).space.reference (fun x ↦ (u x i : ℝ)) (g ∘ p n) <
          ENNReal.ofReal (2 * ε n) := fun i ↦ by
      have hui : LipschitzWith 1 (fun x ↦ (u x i : ℝ)) := LipschitzWith.mk_one fun x₁ x₂ ↦ by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (dist_le_pi_dist (u x₁) (u x₂) i).trans (by simpa using hu_lip.dist_le_mul x₁ x₂)
      have hlt : (⨅ v ∈ (· ∘ p n) '' {g : A₀.carrier → ℝ | LipschitzWith 1 g},
          kyFanEDist (A n).space.reference (fun x ↦ (u x i : ℝ)) v) <
            ENNReal.ofReal (2 * ε n) :=
        (le_iSup₂ (f := fun f (_ : f ∈ {f : (A n).carrier → ℝ | LipschitzWith 1 f}) ↦
          ⨅ v ∈ (· ∘ p n) '' {g : A₀.carrier → ℝ | LipschitzWith 1 g},
            kyFanEDist (A n).space.reference f v) (fun x ↦ (u x i : ℝ)) hui).trans_lt <|
          ((le_max_left _ _).trans (by simpa only [kyFanHausdorffEDist_def] using hkf n)).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hε_pos n])).mpr
              (by linarith [hε_pos n]))
      obtain ⟨_, ⟨g, hg, rfl⟩, hgf⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt
      exact ⟨g, hg, hgf⟩
    choose g hg_lip hg_kf using hcoord
    let h : A₀.carrier → Q := fun a i ↦ clampIcc hD0 (g i a)
    have hh_lip : LipschitzWith 1 h := LipschitzWith.mk_one fun a₁ a₂ ↦
      (dist_pi_le_iff dist_nonneg).mpr fun i ↦
        (by simpa using (lipschitzWith_clampIcc hD0).dist_le_mul (g i a₁) (g i a₂) :
          dist (h a₁ i) (h a₂ i) ≤ dist (g i a₁) (g i a₂)).trans
          (by simpa using (hg_lip i).dist_le_mul a₁ a₂)
    let E : Set (A n).carrier := ⋃ i : Fin m,
      {x | ENNReal.ofReal (2 * ε n) < edist (u x i : ℝ) (g i (p n x))}
    have hE_meas : (A n).space.reference E ≤ ENNReal.ofReal (2 * (m : ℝ) * ε n) := by
      refine (measure_iUnion_fintype_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ kyFanEDist_le_iff.mp (hg_kf i).le).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
        show (m : ℝ) * (2 * ε n) = 2 * (m : ℝ) * ε n by ring]
    let rLP : ℝ := (2 * (m : ℝ) + 1) * ε n
    have hrLP_pos : 0 < rLP := mul_pos (by positivity) (hε_pos n)
    have hLP₁ : MeasureTheory.levyProkhorovEDist (ν : Measure Q)
        ((A n).space.reference.map (h ∘ p n)) ≤ ENNReal.ofReal rLP := by
      rw [← hu_mp.map_eq]
      refine levyProkhorovEDist_map_le_of_measure_dist_gt_le (A n).space.reference
        hu_lip.continuous.measurable (hh_lip.continuous.measurable.comp (hp_meas n)) hrLP_pos ?_
      have hsub : {x | rLP ≤ dist (u x) (h (p n x))} ⊆ E := fun x hx ↦ by_contra fun hxE ↦ by
        have hle_i : ∀ i : Fin m, dist (u x i) (h (p n x) i) ≤ 2 * ε n := fun i ↦ by
          have hed : edist (u x i : ℝ) (g i (p n x)) ≤ ENNReal.ofReal (2 * ε n) :=
            not_lt.mp fun hmem ↦ hxE (Set.mem_iUnion.mpr ⟨i, hmem⟩)
          rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith [hε_pos n]),
            Real.dist_eq] at hed
          rw [Subtype.dist_eq, Real.dist_eq]
          exact (abs_sub_clampIcc_le hD0 (u x i) (g i (p n x))).trans hed
        have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
        have h2lt : 2 * ε n < rLP := by dsimp [rLP]; nlinarith [hε_pos n]
        exact absurd (hx.trans ((dist_pi_le_iff (by linarith [hε_pos n])).mpr hle_i)) h2lt.not_ge
      exact (measure_mono hsub).trans (hE_meas.trans (ENNReal.ofReal_le_ofReal
        (by dsimp [rLP]; nlinarith [hε_pos n])))
    let η : ProbabilityMeasure Q := (A₀.space.reference.map h).toProbabilityMeasure
    have hLP_tot : MeasureTheory.levyProkhorovEDist (ν : Measure Q) (η : Measure Q) ≤
        ENNReal.ofReal rLP + MeasureTheory.levyProkhorovEDist
          ((A n).space.reference.map (p n)) A₀.space.reference := by
      refine (levyProkhorovEDist_triangle _ _ _).trans (add_le_add hLP₁ ?_)
      rw [Measure.coe_toProbabilityMeasure, ← Measure.map_map hh_lip.continuous.measurable
        (hp_meas n)]
      exact levyProkhorovEDist_map_le_of_lipschitzWith_one hh_lip
    have hbox_νη : dist (MMClass.ofProbMeasure ν) (MMClass.ofProbMeasure η) < r - r₀ := by
      have htop₂ := levyProkhorovEDist_ne_top ((A n).space.reference.map (p n)) A₀.space.reference
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, htop₂⟩) hLP_tot
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top htop₂,
        ENNReal.toReal_ofReal hrLP_pos.le] at htoReal
      exact ((dist_ofProbMeasure_le_two_mul_levyProkhorovDist ν η).trans
        (mul_le_mul_of_nonneg_left htoReal (by norm_num))).trans_lt (hN n hnN)
    have hX₀_bd : X₀.orientedBoxDist T < r := by
      rw [MMClass.orientedBoxDist_eq_boxInfDist_associated hTfin, ← coe_associated X₀]
      exact (boxInfDist_le_dist_of_mem (mem_associated_iff.mpr (hA₀ ▸ ofProbMeasure_map_le
        hh_lip))).trans_lt ((dist_triangle T _ (MMClass.ofProbMeasure η)).trans_lt (by linarith))
    exact absurd hX₀_bd hr_lt_X₀.not_gt

private lemma exists_graph_of_ofProbMeasure_le_and_fst {A₀ : FullProbMMSpace} {R : ℝ}
    (ζ : ProbabilityMeasure (A₀.carrier × Set.Icc (-R) R))
    (hle : MMClass.ofProbMeasure ζ ≤ MMClass.mk A₀)
    (hfst : (ζ : Measure (A₀.carrier × Set.Icc (-R) R)).fst = A₀.space.reference) :
    ∃ h : A₀.carrier → Set.Icc (-R) R, LipschitzWith 1 h ∧
      (ζ : Measure (A₀.carrier × Set.Icc (-R) R)) =
        A₀.space.reference.map fun a ↦ (a, h a) := by
  obtain ⟨Φ₀, hΦ₀_lip, hΦ₀_mp⟩ := (MMClass.mk_le_mk_iff).mp (MMClass.ofProbMeasure_def ζ ▸ hle)
  let Φ := FullProbMMSpace.ofProbMeasureInclusion ζ ∘ Φ₀
  have hΦ_lip : LipschitzWith 1 Φ := by
    simpa using (FullProbMMSpace.ofProbMeasureInclusion_isometry ζ).lipschitzWith.comp hΦ₀_lip
  have hΦ_mp : MeasurePreserving Φ A₀.space.reference (ζ : Measure _) :=
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ζ).comp hΦ₀_mp
  let f₀ : A₀.carrier → A₀.carrier := Prod.fst ∘ Φ
  have hf₀_lip : LipschitzWith 1 f₀ := LipschitzWith.mk_one fun a₁ a₂ ↦
    ((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans
      (by simpa using hΦ_lip.dist_le_mul a₁ a₂)
  have hf₀_mp : MeasurePreserving f₀ A₀.space.reference A₀.space.reference :=
    (⟨measurable_fst, by rw [← Measure.fst, hfst]⟩ :
      MeasurePreserving Prod.fst (ζ : Measure _) A₀.space.reference).comp hΦ_mp
  have hf₀_iso := FullProbMMSpace.isometry_of_self_lipschitzWith_measurePreserving hf₀_lip hf₀_mp
  let e : A₀.carrier ≃ A₀.carrier := Equiv.ofBijective f₀
    ⟨hf₀_iso.injective, FullProbMMSpace.surjective_of_isometry_measurePreserving hf₀_iso hf₀_mp⟩
  have he_symm_iso : Isometry e.symm := hf₀_iso.right_inv e.right_inv
  have he_symm_mp : MeasurePreserving e.symm A₀.space.reference A₀.space.reference := by
    refine ⟨he_symm_iso.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply he_symm_iso.continuous.measurable hs,
      ← hf₀_mp.measure_preimage (he_symm_iso.continuous.measurable hs).nullMeasurableSet,
      show f₀ ⁻¹' (e.symm ⁻¹' s) = s by ext x; change e.symm (e x) ∈ s ↔ x ∈ s; simp]
  let h : A₀.carrier → Set.Icc (-R) R := fun a ↦ (Φ (e.symm a)).2
  have hh_lip : LipschitzWith 1 h := LipschitzWith.mk_one fun a₁ a₂ ↦
    (((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans
      (by simpa using hΦ_lip.dist_le_mul (e.symm a₁) (e.symm a₂))).trans_eq
      (he_symm_iso.dist_eq a₁ a₂)
  exact ⟨h, hh_lip, by rw [show (fun a ↦ (a, h a)) = Φ ∘ e.symm from funext fun a ↦
    Prod.ext (e.apply_symm_apply a).symm rfl, (hΦ_mp.comp he_symm_mp).map_eq]⟩

private lemma exists_lipschitz_median_zero_kyFanEDist_gt {A B : FullProbMMSpace}
    {p : A.carrier → B.carrier} (hp_lip : LipschitzWith 1 p)
    (hp_mp : MeasurePreserving p A.space.reference B.space.reference)
    {ε : ℝ} (hed : ENNReal.ofReal ε < A.obsEDist B) :
    ∃ g : A.carrier → ℝ, LipschitzWith 1 g ∧
      (2 : ℝ≥0∞)⁻¹ ≤ A.space.reference {x | g x ≤ 0} ∧
      (2 : ℝ≥0∞)⁻¹ ≤ A.space.reference {x | 0 ≤ g x} ∧
      ∀ h : B.carrier → ℝ, LipschitzWith 1 h →
        ENNReal.ofReal ε < kyFanEDist A.space.reference g (h ∘ p) := by
  obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval A.space.reference
  have hH := (FullProbMMSpace.obsEDist_def _ _ ▸ hed).trans_le
    (MeasureTheory.obsEDist_le hΦ (hp_mp.comp hΦ))
  rw [kyFanHausdorffEDist_def] at hH
  have hzero : (⨆ v ∈ (· ∘ (p ∘ Φ)) '' {g : B.carrier → ℝ | LipschitzWith 1 g},
      ⨅ u ∈ (· ∘ Φ) '' {f : A.carrier → ℝ | LipschitzWith 1 f}, kyFanEDist volume u v) = 0 := by
    rw [← nonpos_iff_eq_zero, iSup₂_le_iff]; rintro _ ⟨h, hh, rfl⟩
    exact iInf₂_le_of_le ((h ∘ p) ∘ Φ) ⟨h ∘ p, by simpa using hh.comp hp_lip, rfl⟩
      (by rw [Function.comp_assoc, kyFanEDist_self])
  rw [hzero, max_eq_left zero_le] at hH
  obtain ⟨_, ⟨f, hf_lip, rfl⟩, hf_gt⟩ := by simpa only [lt_iSup_iff, exists_prop] using hH
  obtain ⟨med, hm₁, hm₂⟩ := exists_median A.space.reference hf_lip.continuous.measurable
  refine ⟨fun x ↦ f x - med, LipschitzWith.mk_one fun x₁ x₂ ↦
    by simpa [Real.dist_eq] using hf_lip.dist_le_mul x₁ x₂,
    by simpa [sub_nonpos] using hm₁, by simpa [sub_nonneg] using hm₂, fun h hh_lip ↦ ?_⟩
  have hh'_lip : LipschitzWith 1 (fun y ↦ h y + med) :=
    LipschitzWith.mk_one fun y₁ y₂ ↦ by simpa [Real.dist_eq] using hh_lip.dist_le_mul y₁ y₂
  have hkf_eq : kyFanEDist volume (f ∘ Φ) (((fun y ↦ h y + med) ∘ p) ∘ Φ) =
      kyFanEDist A.space.reference (fun x ↦ f x - med) (h ∘ p) := by
    rw [kyFanEDist_comp_measurePreserving hΦ hf_lip.continuous.measurable
      (hh'_lip.continuous.measurable.comp hp_lip.continuous.measurable)]
    refine iInf_congr fun ε' ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    rw [show {x | ε' < edist (f x) (((fun y ↦ h y + med) ∘ p) x)} =
      {x | ε' < edist (f x - med) ((h ∘ p) x)} by ext x; simp [Real.dist_eq, edist_dist]]
  exact hkf_eq ▸ lt_of_lt_of_le hf_gt (iInf₂_le _ ⟨fun y ↦ h y + med, hh'_lip, rfl⟩)

private lemma boxDist_glued_prod_le {B A₀ : Type}
    [MetricSpace B] [MeasurableSpace B] [CompleteSpace B] [SecondCountableTopology B]
    [BorelSpace B] [MetricSpace A₀] [MeasurableSpace A₀] [CompleteSpace A₀]
    [SecondCountableTopology A₀] [BorelSpace A₀]
    {R d : ℝ} (hd : 0 < d) (σ : ProbabilityMeasure (B × Set.Icc (-R) R))
    (ζ : ProbabilityMeasure (A₀ × Set.Icc (-R) R)) (Γ : Measure (B × Set.Icc (-R) R × A₀))
    (hΓ_σ : Γ.map (Prod.map id Prod.fst) = (σ : Measure (B × Set.Icc (-R) R)))
    (hΓ_ζ : Γ.map (fun q ↦ (q.2.2, q.2.1)) = (ζ : Measure (A₀ × Set.Icc (-R) R)))
    {S : Set (B × A₀)} (hS_cl : IsClosed S)
    (hS_dist : ∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| < d)
    (hS_compl : (Γ.map (Prod.map id Prod.snd)) Sᶜ ≤ ENNReal.ofReal d) :
    dist (MMClass.ofProbMeasure σ) (MMClass.ofProbMeasure ζ) ≤ d := by
  let F : B × Set.Icc (-R) R × A₀ → (B × Set.Icc (-R) R) × (A₀ × Set.Icc (-R) R) :=
    fun q ↦ ((q.1, q.2.1), (q.2.2, q.2.1))
  have hF : Measurable F := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hμ_c : TauCeti.IsCoupling (Γ.map F) (σ : Measure _) (ζ : Measure _) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hF]; exact hΓ_σ,
     by rw [Measure.snd, Measure.map_map measurable_snd hF]; exact hΓ_ζ⟩
  let T : Set ((B × Set.Icc (-R) R) × (A₀ × Set.Icc (-R) R)) :=
    {p | (p.1.1, p.2.1) ∈ S ∧ p.1.2 = p.2.2}
  have hT_cl : IsClosed T := (hS_cl.preimage ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).inter
    (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))
  have hT_compl : (Γ.map F) Tᶜ ≤ ENNReal.ofReal d := by
    rwa [Measure.map_apply hF hT_cl.measurableSet.compl,
      show F ⁻¹' Tᶜ = Prod.map id Prod.snd ⁻¹' Sᶜ by ext ⟨y, t, a⟩; simp [F, T],
      ← Measure.map_apply (measurable_id.prodMap measurable_snd) hS_cl.measurableSet.compl]
  have hT_dist : ∀ p₁ ∈ T, ∀ p₂ ∈ T,
      ENNReal.ofReal |dist p₁.1 p₂.1 - dist p₁.2 p₂.2| ≤ ENNReal.ofReal d := by
    rintro ⟨⟨y₁, t₁⟩, ⟨a₁, t₁'⟩⟩ ⟨hS₁, ht₁⟩ ⟨⟨y₂, t₂⟩, ⟨a₂, t₂'⟩⟩ ⟨hS₂, ht₂⟩
    dsimp only [T] at hS₁ hS₂ ht₁ ht₂; subst ht₁ ht₂
    refine ENNReal.ofReal_le_ofReal ?_; rw [Prod.dist_eq, Prod.dist_eq]
    have hm1 (u v w : ℝ) : max u w ≤ max v w + |u - v| :=
      max_le (by linarith [le_max_left v w, le_abs_self (u - v)])
        (by linarith [le_max_right v w, abs_nonneg (u - v)])
    have hmax : |max (dist y₁ y₂) (dist t₁ t₂) - max (dist a₁ a₂) (dist t₁ t₂)| ≤
        |dist y₁ y₂ - dist a₁ a₂| := abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (by linarith [hm1 (dist y₁ y₂) (dist a₁ a₂) (dist t₁ t₂)]),
       sub_le_iff_le_add.mpr (by
         rw [abs_sub_comm]; linarith [hm1 (dist a₁ a₂) (dist y₁ y₂) (dist t₁ t₂)])⟩
    exact hmax.trans (hS_dist (y₁, a₁) hS₁ (y₂, a₂) hS₂).le
  have hbox : boxEDist (FullProbMMSpace.ofProbMeasure σ) (FullProbMMSpace.ofProbMeasure ζ) ≤
      ENNReal.ofReal d := if h1 : 1 ≤ d then
    (boxEDist_le_one _ _).trans (ENNReal.one_le_ofReal.mpr h1)
  else by
    simpa only [max_self] using boxEDist_ofProbMeasure_le_of_isClosed_coupling σ ζ hμ_c hT_cl
      (ENNReal.ofReal_lt_one.mpr (not_le.mp h1)) hT_compl hT_dist
  rw [MMClass.ofProbMeasure_def, MMClass.ofProbMeasure_def, MMClass.dist_mk, boxDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbox).trans_eq (ENNReal.toReal_ofReal hd.le)

private lemma exists_mcshane_approx {B A₀ : Type*} [PseudoMetricSpace B] [PseudoMetricSpace A₀]
    {R d : ℝ} (hd : 0 ≤ d) {S₀ : Set (B × A₀)} (hS₀_ne : S₀.Nonempty)
    (hS₀_dist : ∀ p ∈ S₀, ∀ q ∈ S₀, |dist p.1 q.1 - dist p.2 q.2| < d)
    {h : A₀ → Set.Icc (-R) R} (hh_lip : LipschitzWith 1 h) :
    ∃ h_B : B → ℝ, LipschitzWith 1 h_B ∧ ∀ q ∈ S₀, |h_B q.1 - (h q.2 : ℝ)| ≤ d := by
  have : Nonempty S₀ := hS₀_ne.to_subtype
  let h_B : B → ℝ := fun y ↦ ⨅ q : S₀, ((h q.val.2 : ℝ) + dist y q.val.1)
  have hh_B_bdd (y : B) : BddBelow (Set.range fun q : S₀ ↦ (h q.val.2 : ℝ) + dist y q.val.1) :=
    ⟨-R, by
      rintro _ ⟨q, rfl⟩
      linarith [(h q.val.2).property.1, dist_nonneg (x := y) (y := q.val.1)]⟩
  refine ⟨h_B, LipschitzWith.mk_one fun y₁ y₂ ↦ ?_, fun ⟨y, a⟩ hya ↦ ?_⟩
  · have hstep (u v : B) : h_B u ≤ h_B v + dist u v := sub_le_iff_le_add.mp (le_ciInf fun q ↦
      sub_le_iff_le_add.mpr (ciInf_le_of_le (hh_B_bdd u) q
        (by linarith [dist_triangle u v q.val.1])))
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [hstep y₁ y₂], by rw [dist_comm y₁ y₂]; linarith [hstep y₂ y₁]⟩
  · dsimp only; rw [abs_sub_le_iff]
    have hle : h_B y ≤ (h a : ℝ) := (ciInf_le (hh_B_bdd y) ⟨(y, a), hya⟩).trans_eq (by simp)
    have hge : (h a : ℝ) - d ≤ h_B y := le_ciInf fun q' ↦ by
      have hd_ha : (h a : ℝ) - (h q'.val.2 : ℝ) ≤ dist a q'.val.2 := (le_abs_self _).trans
        (by simpa [Subtype.dist_eq, Real.dist_eq] using hh_lip.dist_le_mul a q'.val.2)
      have hlt := (abs_lt.mp (hS₀_dist (y, a) hya q'.val q'.property)).1
      dsimp only at hlt; linarith
    exact ⟨by linarith, by linarith⟩

private lemma exists_glued_triple (B A₀ : FullProbMMSpace) {R d : ℝ} (hd : 0 < d)
    (hdist : dist (MMClass.mk B) (MMClass.mk A₀) < d)
    (σ : ProbabilityMeasure (B.carrier × Set.Icc (-R) R))
    (hfst : (σ : Measure (B.carrier × Set.Icc (-R) R)).fst = B.space.reference) :
    ∃ (π : TauCeti.Coupling B.probMeasure A₀.probMeasure) (S : Set (B.carrier × A₀.carrier))
      (Γ : Measure (B.carrier × Set.Icc (-R) R × A₀.carrier)),
      IsClosed S ∧ (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| < d) ∧
      1 - (π : Measure (B.carrier × A₀.carrier)) S < ENNReal.ofReal d ∧ IsProbabilityMeasure Γ ∧
      Γ.map (Prod.map id Prod.fst) = (σ : Measure (B.carrier × Set.Icc (-R) R)) ∧
      Γ.map (Prod.map id Prod.snd) = (π : Measure (B.carrier × A₀.carrier)) := by
  obtain ⟨π, S, hS_cl, hS_dist, hS_compl⟩ := exists_mem_ball_of_isClosed hd hdist
  obtain ⟨Γ, hΓ_σ, hΓ_π⟩ := MeasureTheory.Measure.exists_glue_of_fst_eq
    (σ : Measure (B.carrier × Set.Icc (-R) R))
    (ρ := (π : Measure (B.carrier × A₀.carrier))) (hfst.trans π.property.fst_eq.symm)
  refine ⟨π, S, Γ, hS_cl, hS_dist, hS_compl, ⟨?_⟩, hΓ_σ, hΓ_π⟩
  have h := congrArg (fun m : Measure _ ↦ m Set.univ) hΓ_σ
  rw [Measure.map_apply (measurable_id.prodMap measurable_fst) .univ, Set.preimage_univ] at h
  exact h.trans measure_univ

private lemma exists_subseq_graph_limit {X : ℕ → MMClass} {X₀ : MMClass}
    (hpyr : Tendsto (fun n ↦ associated (X n)) atTop (𝓝 (associated X₀)))
    {A₀ : FullProbMMSpace} (hA₀ : MMClass.mk A₀ = X₀) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {R : ℝ} (ζ : ℕ → ProbabilityMeasure (A₀.carrier × Set.Icc (-R) R))
    (hζ_fst : ∀ k, (ζ k : Measure (A₀.carrier × Set.Icc (-R) R)).fst = A₀.space.reference)
    (hζ_dist : Tendsto (fun k ↦
      boxInfDist (MMClass.ofProbMeasure (ζ k)) (associated (X (φ k)) : Set MMClass))
      atTop (𝓝 0)) :
    ∃ (ζ_lim : ProbabilityMeasure (A₀.carrier × Set.Icc (-R) R)) (ψ : ℕ → ℕ)
      (h : A₀.carrier → Set.Icc (-R) R),
      StrictMono ψ ∧ LipschitzWith 1 h ∧ Tendsto (fun j ↦ ζ (ψ j)) atTop (𝓝 ζ_lim) ∧
      (ζ_lim : Measure _) = A₀.space.reference.map fun a ↦ (a, h a) := by
  let I_R := Set.Icc (-R) R
  have hζ_tight : IsTightMeasureSet {((μ : ProbabilityMeasure (A₀.carrier × I_R)) :
      Measure (A₀.carrier × I_R)) | μ ∈ Set.range ζ} := IsTightMeasureSet.prodMk
    ((isTightMeasureSet_singleton (μ := A₀.space.reference)).subset <| by
      rintro - ⟨-, ⟨μ, ⟨k, rfl⟩, rfl⟩, rfl⟩; exact (hζ_fst k).symm ▸ rfl)
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
      fun _ _ ↦ ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩)
  obtain ⟨ζ_lim, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closure_of_isTightMeasureSet (S := Set.range ζ) hζ_tight).isSeqCompact
      fun k ↦ subset_closure ⟨k, rfl⟩
  have hζ_lim_fst : (ζ_lim : Measure (A₀.carrier × I_R)).fst = A₀.space.reference := by
    have hmap := ((ProbabilityMeasure.continuous_map_of_measurable continuous_fst
      measurable_fst).tendsto ζ_lim).comp hψ_tend
    have hconst : ((fun μ : ProbabilityMeasure (A₀.carrier × I_R) ↦ μ.map Prod.fst) ∘
        fun j ↦ ζ (ψ j)) = fun _ ↦ A₀.probMeasure :=
      funext fun j ↦ Subtype.ext (by simpa [Measure.fst] using hζ_fst (ψ j))
    have h_eq := congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique (hconst ▸ hmap) tendsto_const_nhds)
    rwa [ProbabilityMeasure.toMeasure_map, FullProbMMSpace.toMeasure_probMeasure] at h_eq
  have hζ_lim_le : MMClass.ofProbMeasure ζ_lim ≤ X₀ := by_contra fun hnot_mem ↦ by
    have hlim_pos : 0 < liminf (fun n ↦ boxInfDist (MMClass.ofProbMeasure ζ_lim)
        (associated (X n) : Set MMClass)) atTop :=
      (isWeakLimit_iff.mp (tendsto_weakTop_iff_isWeakLimit.mp hpyr)).2
        (MMClass.ofProbMeasure ζ_lim) fun hmem ↦ hnot_mem (mem_associated_iff.mp hmem)
    have hlim₂ : Tendsto (fun j ↦
        dist (MMClass.ofProbMeasure (ζ (ψ j))) (MMClass.ofProbMeasure ζ_lim) +
        boxInfDist (MMClass.ofProbMeasure (ζ (ψ j))) (associated (X (φ (ψ j))) : Set MMClass))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_iff_dist_tendsto_zero.mp
          (MMClass.tendsto_ofProbMeasure_of_tendsto_probabilityMeasure hψ_tend)).add
          (hζ_dist.comp hψ_mono.tendsto_atTop)
    have hsub_lim : Tendsto (fun j ↦ boxInfDist (MMClass.ofProbMeasure ζ_lim)
        (associated (X (φ (ψ j))) : Set MMClass)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₂
        (fun _ ↦ boxInfDist_nonneg) fun j ↦ (boxInfDist_le_dist_add
          (Y := MMClass.ofProbMeasure (ζ (ψ j)))).trans_eq (by rw [dist_comm])
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf (half_lt_self hlim_pos)
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ boxInfDist_nonneg)⟩)
    obtain ⟨j, hj₁, hj₂⟩ := ((hsub_lim.eventually (gt_mem_nhds (half_pos hlim_pos))).and
      ((hφ_mono.comp hψ_mono).tendsto_atTop.eventually (eventually_ge_atTop N))).exists
    exact absurd (hN _ hj₂) hj₁.asymm
  obtain ⟨h, hh_lip, hζ_lim_eq⟩ :=
    exists_graph_of_ofProbMeasure_le_and_fst ζ_lim (hA₀ ▸ hζ_lim_le) hζ_lim_fst
  exact ⟨ζ_lim, ψ, h, hψ_mono, hh_lip, hψ_tend, hζ_lim_eq⟩

/-- Reverse direction of Shioya's concentration–pyramid equivalence: weak convergence of
associated pyramids $\mathcal{P}_{X_n} \to \mathcal{P}_{X_0}$ implies observable convergence
$X_n \to X_0$. -/
theorem tendsto_obsEDist_of_tendsto_associated {X : ℕ → MMClass} {X₀ : MMClass}
    (hpyr : Tendsto (fun n ↦ associated (X n)) atTop (𝓝 (associated X₀))) :
    Tendsto (fun n ↦ (X n).obsEDist X₀) atTop (𝓝 0) := by
  choose A hA using fun n ↦ MMClass.mk_surjective (X n)
  obtain ⟨A₀, hA₀⟩ := MMClass.mk_surjective X₀
  have hX₀_tend := (isWeakLimit_iff.mp (tendsto_weakTop_iff_isWeakLimit.mp hpyr)).1
    X₀ (self_mem_associated X₀)
  choose Y hY_mem hY_dist using fun n : ℕ ↦ (Metric.infDist_lt_iff (associated (X n)).nonempty).mp
    (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hY_tend : Tendsto (fun n ↦ dist (Y n) X₀) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hX₀_tend.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun _ ↦ dist_nonneg) fun n ↦ by rw [dist_comm]; exact (hY_dist n).le
  choose B hB using fun n ↦ MMClass.mk_surjective (Y n)
  suffices hobsB : Tendsto (fun n ↦ (A n).obsDist (B n)) atTop (𝓝 0) by
    have hX_dist : Tendsto (fun n ↦ (X n).obsDist X₀) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hobsB.add hY_tend) (fun _ ↦ MMClass.obsDist_nonneg _ _)
        fun n ↦ (MMClass.obsDist_triangle (X n) (Y n) X₀).trans (add_le_add
          (le_of_eq (by rw [← hA n, ← hB n, MMClass.obsDist_mk]))
          (MMClass.obsDist_le_boxDist _ _))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, MMClass.obsDist_eq_toReal_obsEDist,
      ENNReal.ofReal_toReal (MMClass.obsEDist_ne_top _ _)] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hX_dist
  choose p hp_lip hp_mp using fun n : ℕ ↦ (MMClass.mk_le_mk_iff).mp (by
    rw [hA n, hB n]; exact mem_associated_iff.mp (hY_mem n) : MMClass.mk (B n) ≤ MMClass.mk (A n))
  by_contra hnot; obtain ⟨s, hs, hf⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp hs
  have hfreq : ∃ᶠ n in atTop, ε₀ ≤ (A n).obsDist (B n) := hf.mono fun n hn ↦ not_lt.mp fun hlt ↦
    hn (hε₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (FullProbMMSpace.obsDist_nonneg _ _)]; exact hlt))
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
  let ε₁ : ℝ := min (ε₀ / 2) (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀_pos) (by norm_num)
  have hε₁_lt : ε₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  choose g hg_lip hg_le0 hg_ge0 hg_kf using fun k : ℕ ↦
    exists_lipschitz_median_zero_kyFanEDist_gt (hp_lip (φ k)) (hp_mp (φ k)) (by
      have hle : ε₁ < (A (φ k)).obsDist (B (φ k)) :=
        ((min_le_left _ _).trans_lt (half_lt_self hε₀_pos)).trans_le (hφ_ge k)
      rwa [← ENNReal.ofReal_toReal (FullProbMMSpace.obsEDist_ne_top _ _),
        ← FullProbMMSpace.obsDist_def, ENNReal.ofReal_lt_ofReal_iff (hε₁_pos.trans hle)])
  let δ₀ : ℝ := min (ε₁ / 8) (1 / 8); have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨K₀, -, hK₀_comp, hK₀_lt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (measure_ne_top A₀.space.reference Set.univ) (ENNReal.ofReal_pos.mpr hδ₀_pos).ne'
  have hK₀_compl : A₀.space.reference K₀ᶜ < ENNReal.ofReal δ₀ := by
    rw [← measure_add_measure_compl hK₀_comp.measurableSet] at hK₀_lt
    exact (ENNReal.add_lt_add_iff_left (measure_ne_top _ K₀)).mp hK₀_lt
  let D₀ : ℝ := Metric.diam K₀; let R : ℝ := 2 * D₀ + 10; let I_R := Set.Icc (-R) R
  have hR_neg_le : -R ≤ R := by linarith [Metric.diam_nonneg (s := K₀)]
  have : Nonempty I_R := ⟨⟨0, by linarith, by linarith⟩⟩
  let Ψ : ∀ k, (A (φ k)).carrier → (B (φ k)).carrier × I_R :=
    fun k x ↦ (p (φ k) x, clampIcc hR_neg_le (g k x))
  have hΨ_lip (k : ℕ) : LipschitzWith 1 (Ψ k) := by
    simpa using (hp_lip (φ k)).prodMk ((lipschitzWith_clampIcc hR_neg_le).comp (hg_lip k))
  let σ : ∀ k, ProbabilityMeasure ((B (φ k)).carrier × I_R) := fun k ↦
    ((A (φ k)).space.reference.map (Ψ k)).toProbabilityMeasure
  have hσ_fst (k : ℕ) : (σ k : Measure (_ × I_R)).fst = (B (φ k)).space.reference := by
    rw [Measure.coe_toProbabilityMeasure, Measure.fst,
      Measure.map_map measurable_fst (hΨ_lip k).continuous.measurable]; exact (hp_mp (φ k)).map_eq
  let d : ℕ → ℝ := fun k ↦ dist (Y (φ k)) X₀ + 1 / ((k : ℝ) + 1)
  have hd_pos (k : ℕ) : 0 < d k := by positivity
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    simpa only [d, Function.comp_apply, add_zero] using
      (hY_tend.comp hφ_mono.tendsto_atTop).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose π S Γ hS_cl hS_dist hS_compl hΓ_prob hΓ_σ hΓ_π using fun k ↦
    exists_glued_triple (B (φ k)) A₀ (hd_pos k) (by
      rw [hB (φ k), hA₀]; exact lt_add_of_pos_right _ (by positivity)) (σ k) (hσ_fst k)
  let toA₀I : ∀ k, (B (φ k)).carrier × I_R × A₀.carrier → A₀.carrier × I_R :=
    fun _ q ↦ (q.2.2, q.2.1)
  have htoA₀I_meas (k : ℕ) : Measurable (toA₀I k) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  let ζ : ℕ → ProbabilityMeasure (A₀.carrier × I_R) := fun k ↦ ⟨(Γ k).map (toA₀I k), ⟨by
    rw [Measure.map_apply (htoA₀I_meas k) .univ, Set.preimage_univ]
    exact (hΓ_prob k).measure_univ⟩⟩
  have hζ_fst (k : ℕ) : (ζ k : Measure (A₀.carrier × I_R)).fst = A₀.space.reference := by
    change ((Γ k).map (toA₀I k)).fst = A₀.space.reference
    rw [Measure.fst, Measure.map_map measurable_fst (htoA₀I_meas k),
      show Prod.fst ∘ toA₀I k = Prod.snd ∘ Prod.map id Prod.snd from rfl,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hΓ_π k,
      ← Measure.snd, (π k).property.snd_eq, FullProbMMSpace.toMeasure_probMeasure]
  have hζ_dist : Tendsto (fun k ↦ boxInfDist (MMClass.ofProbMeasure (ζ k))
      (associated (X (φ k)) : Set MMClass)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_tend
      (fun _ ↦ boxInfDist_nonneg) fun k ↦ ?_
    have hσ_mem : MMClass.ofProbMeasure (σ k) ∈ associated (X (φ k)) := by
      rw [Pyramid.mem_associated_iff, ← hA (φ k)]; exact ofProbMeasure_map_le (hΨ_lip k)
    have hdist_σζ := boxDist_glued_prod_le (hd_pos k) (σ k) (ζ k) (Γ k) (hΓ_σ k) rfl (hS_cl k)
      (hS_dist k) (by
        rw [hΓ_π k, prob_compl_eq_one_sub (hS_cl k).measurableSet]; exact (hS_compl k).le)
    rw [dist_comm] at hdist_σζ; exact (boxInfDist_le_dist_of_mem hσ_mem).trans hdist_σζ
  obtain ⟨ζ_lim, ψ, h, hψ_mono, hh_lip, hψ_tend, hζ_lim_eq⟩ :=
    exists_subseq_graph_limit hpyr hA₀ hφ_mono ζ hζ_fst hζ_dist
  have hmed_lim : ∀ {I_s : Set I_R}, IsClosed I_s →
      (∀ k, (2 : ℝ≥0∞)⁻¹ ≤ (A (φ k)).space.reference {x | clampIcc hR_neg_le (g k x) ∈ I_s}) →
      (2 : ℝ≥0∞)⁻¹ ≤ A₀.space.reference {a | h a ∈ I_s} := fun {I_s} hIs hbound ↦ by
    let F : Set (A₀.carrier × I_R) := Set.univ ×ˢ I_s
    have hF_cl : IsClosed F := isClosed_univ.prod hIs
    have hstep (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ≤ (ζ k : Measure (A₀.carrier × I_R)) F := by
      change (2 : ℝ≥0∞)⁻¹ ≤ ((Γ k).map (toA₀I k)) F
      rw [Measure.map_apply (htoA₀I_meas k) hF_cl.measurableSet,
        show toA₀I k ⁻¹' F = Prod.map id Prod.fst ⁻¹' (Set.univ ×ˢ I_s) by
          ext ⟨y, t, a⟩; simp [toA₀I, F],
        ← Measure.map_apply (measurable_id.prodMap measurable_fst)
          (MeasurableSet.univ.prod hIs.measurableSet), hΓ_σ k]
      dsimp only [σ]; rw [Measure.coe_toProbabilityMeasure, Measure.map_apply
        (hΨ_lip k).continuous.measurable (MeasurableSet.univ.prod hIs.measurableSet)]
      exact (hbound k).trans (measure_mono fun x hx ↦ ⟨trivial, hx⟩)
    rw [show {a | h a ∈ I_s} = (fun a ↦ (a, h a)) ⁻¹' F by ext; simp [F],
      ← Measure.map_apply (measurable_id'.prodMk hh_lip.continuous.measurable)
        hF_cl.measurableSet, ← hζ_lim_eq]
    exact (le_limsup_of_frequently_le (Eventually.of_forall fun j ↦ hstep (ψ j)).frequently).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hψ_tend hF_cl)
  have hmem_K₀ : ∀ {s : Set A₀.carrier}, (2 : ℝ≥0∞)⁻¹ ≤ A₀.space.reference s →
      ∃ a ∈ K₀, a ∈ s := fun {s} hs ↦ by_contra fun hnone ↦ by
    have hlt : ENNReal.ofReal δ₀ < (2 : ℝ≥0∞)⁻¹ := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by simp]
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    exact (hs.trans ((measure_mono (show s ⊆ K₀ᶜ from fun a ha hK ↦
      hnone ⟨a, hK, ha⟩)).trans hK₀_compl.le)).not_gt hlt
  obtain ⟨a₁, ha₁K, ha₁_le⟩ := hmem_K₀ (hmed_lim (isClosed_le continuous_subtypeVal
    continuous_const) fun k ↦ (hg_le0 k).trans (measure_mono fun x (hx : g k x ≤ 0) ↦
    max_le (by linarith) ((min_le_right R (g k x)).trans hx)))
  obtain ⟨a₂, ha₂K, ha₂_ge⟩ := hmem_K₀ (hmed_lim (isClosed_le continuous_const
    continuous_subtypeVal) fun k ↦ (hg_ge0 k).trans (measure_mono fun x (hx : 0 ≤ g k x) ↦
    le_max_of_le_right (le_min (by linarith) hx)))
  have hh_bd : ∀ a ∈ K₀, |(h a : ℝ)| ≤ D₀ := fun a haK ↦ by
    have h1 := abs_le.mp (by simpa [Subtype.dist_eq, Real.dist_eq] using hh_lip.dist_le_mul a a₁)
    have h2 := abs_le.mp (by simpa [Subtype.dist_eq, Real.dist_eq] using hh_lip.dist_le_mul a a₂)
    have ha₁' : (h a₁ : ℝ) ≤ 0 := ha₁_le; have ha₂' : 0 ≤ (h a₂ : ℝ) := ha₂_ge
    exact abs_le.mpr ⟨by linarith [Metric.dist_le_diam_of_mem hK₀_comp.isBounded haK ha₂K],
      by linarith [Metric.dist_le_diam_of_mem hK₀_comp.isBounded haK ha₁K]⟩
  let r : ℝ := min (ε₁ / 4) (1 / 2); have hr_pos : 0 < r := by positivity
  let U : Set (A₀.carrier × I_R) := {q | |(q.2 : ℝ) - (h q.1 : ℝ)| < r}
  have hU_open : IsOpen U := isOpen_lt (((continuous_subtypeVal.comp continuous_snd).sub
    (continuous_subtypeVal.comp (hh_lip.continuous.comp continuous_fst))).abs) continuous_const
  have hU_lim : (ζ_lim : Measure (A₀.carrier × I_R)) U = 1 := by
    rw [hζ_lim_eq, Measure.map_apply (measurable_id'.prodMk hh_lip.continuous.measurable)
      hU_open.measurableSet, show (fun a ↦ (a, h a)) ⁻¹' U = Set.univ by
        ext a; exact ⟨fun _ ↦ trivial, fun _ ↦ show |(h a : ℝ) - (h a : ℝ)| < r by
          simpa using hr_pos⟩, measure_univ]
  obtain ⟨j, hjU, hjd⟩ := ((eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self ENNReal.one_ne_top
    one_ne_zero (ENNReal.ofReal_pos.mpr hδ₀_pos).ne').trans_le
    (hU_lim ▸ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hψ_tend hU_open))).and
    ((hd_tend.comp hψ_mono.tendsto_atTop).eventually (gt_mem_nhds hδ₀_pos))).exists
  let m : ℕ := ψ j; let n : ℕ := φ m
  have hU_compl : (ζ m : Measure _) Uᶜ < ENNReal.ofReal δ₀ := by
    rw [prob_compl_eq_one_sub hU_open.measurableSet]
    exact (ENNReal.sub_lt_iff_lt_right (measure_ne_top _ _) prob_le_one).mpr (by
      rw [add_comm]; exact (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top
        (ENNReal.ofReal_le_one.mpr ((min_le_right _ _).trans (by norm_num)))).mp hjU)
  let G : Set ((B n).carrier × I_R × A₀.carrier) :=
    {q | (q.1, q.2.2) ∈ S m ∧ q.2.2 ∈ K₀ ∧ |(q.2.1 : ℝ) - (h q.2.2 : ℝ)| < r}
  have hG_compl : Γ m Gᶜ < ENNReal.ofReal ε₁ := by
    classical
    have hsub : Gᶜ ⊆ (Prod.map id Prod.snd ⁻¹' (S m)ᶜ) ∪
        ((Prod.snd ∘ Prod.map id Prod.snd) ⁻¹' K₀ᶜ) ∪ (toA₀I m ⁻¹' Uᶜ) := by
      rintro ⟨y, t, a⟩ hq; by_cases h1 : (y, a) ∈ S m
      · exact if h2 : a ∈ K₀ then Or.inr fun hu ↦ hq ⟨h1, h2, hu⟩ else Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    have h1 : Γ m (Prod.map id Prod.snd ⁻¹' (S m)ᶜ) < ENNReal.ofReal δ₀ := by
      rw [← Measure.map_apply (measurable_id.prodMap measurable_snd)
        (hS_cl m).measurableSet.compl, hΓ_π m, prob_compl_eq_one_sub (hS_cl m).measurableSet]
      exact (hS_compl m).trans ((ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mpr hjd)
    have h2 : Γ m ((Prod.snd ∘ Prod.map id Prod.snd) ⁻¹' K₀ᶜ) < ENNReal.ofReal δ₀ := by
      rwa [Set.preimage_comp, ← Measure.map_apply (measurable_id.prodMap measurable_snd)
          (measurable_snd hK₀_comp.measurableSet.compl), hΓ_π m,
        ← Measure.map_apply measurable_snd hK₀_comp.measurableSet.compl,
        ← Measure.snd, (π m).property.snd_eq, FullProbMMSpace.toMeasure_probMeasure]
    refine (((measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))).trans_lt (ENNReal.add_lt_add
      (ENNReal.add_lt_add h1 h2) (by
        rwa [← Measure.map_apply (htoA₀I_meas m) hU_open.measurableSet.compl]))).trans_le ?_
    rw [← ENNReal.ofReal_add hδ₀_pos.le hδ₀_pos.le,
      ← ENNReal.ofReal_add (by positivity) hδ₀_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (ε₁ / 8) (1 / 8)])
  have hG_ne : G.Nonempty := by_contra fun hne ↦ ((by rw [Set.not_nonempty_iff_eq_empty.mp hne,
    Set.compl_empty, (hΓ_prob m).measure_univ] : Γ m Gᶜ = 1) ▸ hG_compl).not_ge
    (ENNReal.ofReal_lt_one.mpr (hε₁_lt.trans (by norm_num))).le
  let S₀ : Set ((B n).carrier × A₀.carrier) := S m ∩ (Set.univ ×ˢ K₀)
  obtain ⟨h_B, hh_B_lip, hh_B_close⟩ := exists_mcshane_approx (hd_pos m).le
    (let ⟨q, hq⟩ := hG_ne; ⟨(q.1, q.2.2), hq.1, trivial, hq.2.1⟩ : S₀.Nonempty)
    (fun p hp q hq ↦ hS_dist m p hp.1 q hq.1) hh_lip
  let G_B : Set ((B n).carrier × I_R) := {z | |(z.2 : ℝ)| < R ∧ |h_B z.1 - (z.2 : ℝ)| < ε₁}
  have hG_B_open : IsOpen G_B := (isOpen_lt (continuous_subtypeVal.comp continuous_snd).abs
    continuous_const).inter (isOpen_lt ((hh_B_lip.continuous.comp continuous_fst).sub
      (continuous_subtypeVal.comp continuous_snd)).abs continuous_const)
  have hG_sub : G ⊆ Prod.map id Prod.fst ⁻¹' G_B := fun ⟨y, t, a⟩ ⟨hSm, haK, htr⟩ ↦ by
    have hbd_a := abs_le.mp (hh_bd a haK); have htr_lt := abs_lt.mp htr
    have hclose := abs_le.mp (hh_B_close (y, a) ⟨hSm, trivial, haK⟩); dsimp only at htr_lt hclose
    have hr1 : r ≤ 1 / 2 := min_le_right _ _; have hr2 : r ≤ ε₁ / 4 := min_le_left _ _
    have hd_lt : d m < ε₁ / 8 := hjd.trans_le (min_le_left _ _); have hR : R = 2 * D₀ + 10 := rfl
    change |(t : ℝ)| < R ∧ |h_B y - (t : ℝ)| < ε₁
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hσ_compl : (σ m : Measure _) G_Bᶜ < ENNReal.ofReal ε₁ := by
    rw [← hΓ_σ m, Measure.map_apply (measurable_id.prodMap measurable_fst)
      hG_B_open.measurableSet.compl, Set.preimage_compl]
    exact (measure_mono (Set.compl_subset_compl.mpr hG_sub)).trans_lt hG_compl
  refine (hg_kf m h_B hh_B_lip).not_ge (kyFanEDist_le_iff.mpr ((measure_mono
      (t := Ψ m ⁻¹' G_Bᶜ) fun x hx hxG ↦ ?_).trans ?_))
  · dsimp only [Set.mem_ofPred_eq, G_B, Ψ] at hx hxG
    have h2 := hxG.2; rw [clampIcc_eq_self hR_neg_le (abs_lt.mp hxG.1), abs_sub_comm] at h2
    exact not_lt.mpr
      (by rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal h2.le) hx
  · rw [← Measure.map_apply (hΨ_lip m).continuous.measurable hG_B_open.measurableSet.compl]
    rw [Measure.coe_toProbabilityMeasure] at hσ_compl; exact hσ_compl.le

/-- Shioya's concentration–pyramid equivalence (extended observable distance):
$\mathcal{P}_{X_n} \to \mathcal{P}_{X_0}$ weakly iff $d_{\mathrm{obs}}(X_n, X_0) \to 0$. -/
theorem tendsto_associated_iff_tendsto_obsEDist {X : ℕ → MMClass} {X₀ : MMClass} :
    Tendsto (fun n ↦ associated (X n)) atTop (𝓝 (associated X₀)) ↔
      Tendsto (fun n ↦ (X n).obsEDist X₀) atTop (𝓝 0) :=
  ⟨tendsto_obsEDist_of_tendsto_associated, tendsto_associated_of_tendsto_obsEDist⟩

/-- Shioya's concentration–pyramid equivalence (real observable distance):
$\mathcal{P}_{X_n} \to \mathcal{P}_{X_0}$ weakly iff $d_{\mathrm{obs}}(X_n, X_0) \to 0$. -/
theorem tendsto_associated_iff_tendsto_obsDist {X : ℕ → MMClass} {X₀ : MMClass} :
    Tendsto (fun n ↦ associated (X n)) atTop (𝓝 (associated X₀)) ↔
      Tendsto (fun n ↦ (X n).obsDist X₀) atTop (𝓝 0) := by
  rw [tendsto_associated_iff_tendsto_obsEDist]
  choose A hA using fun n ↦ MMClass.mk_surjective (X n)
  obtain ⟨A₀, hA₀⟩ := MMClass.mk_surjective X₀
  simpa only [← hA, ← hA₀, MMClass.obsEDist_mk, MMClass.obsDist_mk] using
    FullProbMMSpace.tendsto_obsEDist_iff_tendsto_obsDist (X := A) (Y := fun _ ↦ A₀)

end Pyramid

/-! ### Part 3: The Gaussian Pyramid and Sphere Concentration Limit -/

/-- The standard Gaussian mm-spaces satisfy $\gamma^k \prec \gamma^{k+1}$ in Gromov's Lipschitz
order. -/
theorem stdGaussianMM_le_succ (k : ℕ) :
    MMClass.mk (stdGaussianMM k) ≤ MMClass.mk (stdGaussianMM (k + 1)) := by
  let proj : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ x (Fin.castSucc i))
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.mk_one fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hproj_map : (stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).map proj =
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).map proj) :=
      ⟨by simp [Measure.map_apply hproj_lip.continuous.measurable .univ]⟩
    refine Measure.ext_of_charFun ?_; ext t
    rw [charFun_stdGaussian, charFun_apply,
      integral_map hproj_lip.continuous.measurable.aemeasurable (by fun_prop)]
    let t' : EuclideanSpace ℝ (Fin (k + 1)) :=
      WithLp.toLp 2 (fun j : Fin (k + 1) ↦ if h : j.val < k then t ⟨j.val, h⟩ else 0)
    have hinner (x : EuclideanSpace ℝ (Fin (k + 1))) : ⟪proj x, t⟫ = ⟪x, t'⟫ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_castSucc, proj, t']
    have hnorm : ‖t'‖ = ‖t‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, t']
    simp_rw [hinner]; rw [← charFun_apply, charFun_stdGaussian, hnorm]
  rw [MMClass.mk_le_mk_iff]
  exact ⟨proj, hproj_lip, hproj_lip.continuous.measurable, by
    change Measure.map proj (stdGaussianMM (k + 1)).space.reference =
      (stdGaussianMM k).space.reference
    rw [stdGaussianMM_reference, stdGaussianMM_reference]; exact hproj_map⟩

private lemma exists_gaussianPyramid :
    ∃ P : Pyramid, (P : Set MMClass) =
      closure (⋃ k : ℕ, (MMClass.mk (stdGaussianMM k)).associatedPyramid) := by
  let Pseq : ℕ → Pyramid := fun k ↦ Pyramid.associated (MMClass.mk (stdGaussianMM k))
  have hmono : Monotone fun k ↦ (Pseq k : Set MMClass) := monotone_nat_of_le_succ fun k _ hX ↦
    Pyramid.mem_associated_iff.mpr
      ((Pyramid.mem_associated_iff.mp hX).trans (stdGaussianMM_le_succ k))
  obtain ⟨φ, A, hφ_mono, hPK⟩ :=
    open PaperLib.TopologicalSpace.Closeds in
    exists_isPainleveKuratowskiLimit_subseq_of_secondCountableTopology
      fun k ↦ (Pseq k).toCloseds.toCloseds
  obtain ⟨P₀, hP₀⟩ := Pyramid.exists_directed_of_isPainleveKuratowskiLimit hPK
  refine ⟨P₀, hP₀.trans (Set.Subset.antisymm (fun X hXA ↦ mem_closure_iff_nhds.mpr fun U hUx ↦ ?_)
    (A.isClosed.closure_subset_iff.mpr (Set.iUnion_subset fun k X hXk ↦
      (hPK X).1.mpr fun U hUx ↦ ?_)))⟩
  · obtain ⟨j, Y, hYP, hYU⟩ := ((hPK X).2.mp hXA U hUx).exists
    change Y ∈ (Pseq (φ j) : Set MMClass) at hYP
    rw [Pyramid.coe_associated] at hYP; exact ⟨Y, hYU, Set.mem_iUnion.mpr ⟨φ j, hYP⟩⟩
  · obtain ⟨J, hJ⟩ := (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop k)).exists
    exact eventually_atTop.mpr ⟨J, fun j hj ↦ ⟨X, hmono (hJ.trans (hφ_mono.monotone hj))
      (Pyramid.mem_associated_iff.mpr (MMClass.mem_associatedPyramid_iff.mp hXk)),
      mem_of_mem_nhds hUx⟩⟩

/-- The **Gaussian pyramid**, defined as the Box-closure of the union of the associated pyramids
of finite-dimensional standard Gaussian mm-spaces $\gamma^k$. -/
def gaussianPyramid : Pyramid where
  toCloseds := ⟨⟨closure (⋃ k : ℕ, (MMClass.mk (stdGaussianMM k)).associatedPyramid),
    isClosed_closure⟩, ⟨MMClass.point, subset_closure (Set.mem_iUnion.mpr
      ⟨0, MMClass.mem_associatedPyramid_iff.mpr (MMClass.point_le _)⟩)⟩⟩
  downward := fun X Y hX hYX ↦ by
    obtain ⟨P, hP⟩ := exists_gaussianPyramid
    change X ∈ closure _ at hX
    exact show Y ∈ closure _ from
      hP ▸ SetLike.mem_coe.mpr (P.downward_mem (SetLike.mem_coe.mp (hP.symm ▸ hX)) hYX)
  directed := fun X Y hX hY ↦ by
    obtain ⟨P, hP⟩ := exists_gaussianPyramid
    change X ∈ closure _ at hX; change Y ∈ closure _ at hY
    obtain ⟨Z, hZP, hXZ, hYZ⟩ := P.directed_mem
      (SetLike.mem_coe.mp (hP.symm ▸ hX)) (SetLike.mem_coe.mp (hP.symm ▸ hY))
    exact ⟨Z, show Z ∈ closure _ from hP ▸ SetLike.mem_coe.mpr hZP, hXZ, hYZ⟩

/-- The underlying set of `gaussianPyramid` is the Box-closure of
$\bigcup_k \mathcal{P}_{\gamma^k}$. -/
theorem coe_gaussianPyramid : (gaussianPyramid : Set MMClass) =
    closure (⋃ k : ℕ, (MMClass.mk (stdGaussianMM k)).associatedPyramid) := by
  rw [← Pyramid.coe_toCloseds]; rfl

/-- Membership characterization for `gaussianPyramid`. -/
@[simp] theorem mem_gaussianPyramid_iff {X : MMClass} : X ∈ gaussianPyramid ↔
    X ∈ closure (⋃ k : ℕ, (MMClass.mk (stdGaussianMM k)).associatedPyramid) := by
  rw [← SetLike.mem_coe, coe_gaussianPyramid]

/-- Every finite-dimensional standard Gaussian space $\gamma^k$ belongs to `gaussianPyramid`. -/
theorem mem_gaussianPyramid_stdGaussianMM (k : ℕ) :
    MMClass.mk (stdGaussianMM k) ∈ (gaussianPyramid : Set MMClass) :=
  mem_gaussianPyramid_iff.mpr
    (subset_closure (Set.mem_iUnion.mpr ⟨k, MMClass.mem_associatedPyramid_self _⟩))

/-- The associated pyramids of $\gamma^k$ converge weakly to `gaussianPyramid` as $k \to \infty$.
-/
theorem tendsto_associated_stdGaussianMM :
    Tendsto (fun k : ℕ ↦ Pyramid.associated (MMClass.mk (stdGaussianMM k)))
      atTop (𝓝 gaussianPyramid) := by
  have hmono : Monotone fun k : ℕ ↦ (MMClass.mk (stdGaussianMM k)).associatedPyramid :=
    monotone_nat_of_le_succ fun k _ hX ↦ le_trans hX (stdGaussianMM_le_succ k)
  refine Pyramid.tendsto_weakTop_iff_isWeakLimit.mpr (Pyramid.isWeakLimit_iff.mpr ⟨fun X hX ↦ ?_,
    fun X hX ↦ ?_⟩)
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨Y, hY_mem, hXY⟩ := Metric.mem_closure_iff.mp (coe_gaussianPyramid ▸ hX) ε hε
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hY_mem
    refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg, Pyramid.coe_associated]
    exact (boxInfDist_le_dist_of_mem (hmono hk hk₀)).trans_lt hXY
  · refine ((gaussianPyramid.isClosed.notMem_iff_infDist_pos gaussianPyramid.nonempty).mp
      hX).trans_le (le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun k ↦
        boxInfDist_le_one_of_point_mem (Pyramid.associated _).point_mem)
      (Eventually.of_forall fun k ↦ Metric.infDist_le_infDist_of_subset ?_
        (Pyramid.associated _).nonempty))
    rw [Pyramid.coe_associated, coe_gaussianPyramid]
    exact (Set.subset_iUnion (fun i : ℕ ↦
      (MMClass.mk (stdGaussianMM i)).associatedPyramid) k).trans subset_closure

/-- **Shioya's sphere-to-Gaussian pyramid convergence**: the associated pyramids of the
normalized spheres $S^{n+1}(\sqrt{n+1})$ converge weakly to `gaussianPyramid` as $n \to \infty$.
-/
theorem tendsto_associated_sphereMM :
    Tendsto (fun n : ℕ ↦ Pyramid.associated (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))))
      atTop (𝓝 gaussianPyramid) := by
  refine Pyramid.tendsto_weakTop_iff_isWeakLimit.mpr (Pyramid.isWeakLimit_iff.mpr ⟨fun X hX ↦ ?_,
    fun X hX ↦ ?_⟩)
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨Y, hY_mem, hXY⟩ :=
      Metric.mem_closure_iff.mp (coe_gaussianPyramid ▸ hX) (ε / 4) (by positivity)
    obtain ⟨k, hYk⟩ := Set.mem_iUnion.mp hY_mem
    obtain ⟨T, hTY, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite Y (ε / 4) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hTY
    let νs := fun n ↦ ((sphereMM (n + 1) (Nat.succ_pos n)).space.reference.map
      (projSphereToEuclidean (n + 1) k)).toProbabilityMeasure
    let γk : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) := (stdGaussianMM k).probMeasure
    have hγk : (γk : Measure _) = stdGaussian (EuclideanSpace ℝ (Fin k)) :=
      (FullProbMMSpace.toMeasure_probMeasure (stdGaussianMM k)).trans (stdGaussianMM_reference k)
    have hbox_tend : Tendsto (fun n ↦ dist (MMClass.ofProbMeasure (νs n))
        (MMClass.mk (stdGaussianMM k))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul ((ENNReal.tendsto_toReal
            ENNReal.zero_ne_top).comp (tendsto_levyProkhorovEDist_proj_sphereMM_stdGaussian k)))
        (fun _ ↦ dist_nonneg) fun n ↦ ?_
      rw [← mmClass_ofProbMeasure_probMeasure (stdGaussianMM k)]
      refine (dist_ofProbMeasure_le_two_mul_levyProkhorovDist (νs n) γk).trans_eq ?_
      dsimp only [νs]; rw [Measure.coe_toProbabilityMeasure, hγk, MeasureTheory.levyProkhorovDist]
    filter_upwards [(Metric.tendsto_nhds.mp hbox_tend) (ε / 4) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg, Pyramid.coe_associated]
    have hS_ν : (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))).orientedBoxDist
        (MMClass.ofProbMeasure (νs n)) = 0 := (MMClass.orientedBoxDist_eq_zero_iff _ _).mpr
      (ofProbMeasure_map_le (lipschitzWith_projSphereToEuclidean (n + 1) k
        (hn := Nat.succ_pos n)))
    have hG_Y := (MMClass.orientedBoxDist_eq_zero_iff _ _).mpr hYk
    have htri₁ := boxInfDist_le_dist_add (X := X) (Y := T)
      (A := (Pyramid.associated (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))) : Set MMClass))
    rw [Pyramid.coe_associated, ← MMClass.orientedBoxDist_eq_boxInfDist_associated hTfin] at htri₁
    linarith [dist_triangle X Y T, MMClass.orientedBoxDist_triangle
        (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))) (MMClass.ofProbMeasure (νs n)) T,
      MMClass.orientedBoxDist_triangle (MMClass.ofProbMeasure (νs n))
        (MMClass.mk (stdGaussianMM k)) T, MMClass.orientedBoxDist_triangle
        (MMClass.mk (stdGaussianMM k)) Y T, MMClass.orientedBoxDist_le_boxDist
        (MMClass.ofProbMeasure (νs n)) (MMClass.mk (stdGaussianMM k)),
      MMClass.orientedBoxDist_le_boxDist Y T]
  · let δ : ℝ := boxInfDist X (gaussianPyramid : Set MMClass)
    have hδ : 0 < δ :=
      (gaussianPyramid.isClosed.notMem_iff_infDist_pos gaussianPyramid.nonempty).mp hX
    have hδ_le1 : δ ≤ 1 := boxInfDist_le_one_of_point_mem gaussianPyramid.point_mem
    obtain ⟨T, hXT, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite X (δ / 4) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hXT
    obtain ⟨N, -, hN⟩ := exists_lipschitz_cube_map_stdGaussian_of_sphereMM T.supportCard
      (MMClass.diam_nonneg T) (ε := δ / 8) (by positivity)
    have hev : ∀ᶠ n in atTop, δ / 4 ≤ boxInfDist X (Pyramid.associated (MMClass.mk
        (sphereMM (n + 1) (Nat.succ_pos n))) : Set MMClass) := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ by_contra fun hlt ↦ ?_⟩
      have hT_box :
          (MMClass.mk (sphereMM (n + 1) (Nat.succ_pos n))).orientedBoxDist T < δ / 2 := by
        rw [MMClass.orientedBoxDist_eq_boxInfDist_associated hTfin, ← Pyramid.coe_associated]
        linarith [boxInfDist_le_dist_add (X := T) (Y := X) (A := (Pyramid.associated (MMClass.mk
          (sphereMM (n + 1) (Nat.succ_pos n))) : Set MMClass)), not_le.mp hlt, dist_comm T X]
      obtain ⟨ν, u, hu_lip, hu_mp, hTZ⟩ :=
        exists_cube_map_of_orientedBoxDist_lt hTfin hT_box (by linarith)
      obtain ⟨v, hv_lip, hv_LP⟩ := hN (n + 1) (Nat.succ_pos n) (by omega) u hu_lip
      let Q := Fin T.supportCard → Set.Icc (0 : ℝ) T.diam
      let η : ProbabilityMeasure Q := ⟨(stdGaussian (EuclideanSpace ℝ (Fin (n + 1 + 1)))).map v,
        ⟨by simp [Measure.map_apply hv_lip.continuous.measurable .univ]⟩⟩
      have hη_mem : MMClass.ofProbMeasure η ∈ (gaussianPyramid : Set MMClass) := by
        refine gaussianPyramid.downward_mem (mem_gaussianPyramid_stdGaussianMM (n + 2)) ?_
        rw [MMClass.ofProbMeasure_def, MMClass.mk_le_mk_iff]
        exact FullProbMMSpace.exists_map_ofProbMeasure_of_eq (stdGaussianMM (n + 2))
          (hv_lip : LipschitzWith 1 (v : (stdGaussianMM (n + 2)).carrier → Q)) η
          (by rw [stdGaussianMM_reference]; rfl)
      have hLP_real : MeasureTheory.levyProkhorovDist (η : Measure Q) (ν : Measure Q) ≤ δ / 8 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu_mp.map_eq ▸ hv_LP)).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have htri := (dist_triangle X (MMClass.ofProbMeasure ν) (MMClass.ofProbMeasure η)).trans
        (add_le_add (dist_triangle X T (MMClass.ofProbMeasure ν)) le_rfl)
      linarith [htri, dist_comm (MMClass.ofProbMeasure ν) (MMClass.ofProbMeasure η),
        dist_ofProbMeasure_le_two_mul_levyProkhorovDist η ν,
        boxInfDist_le_dist_of_mem (X := X) hη_mem]
    exact (by positivity : (0 : ℝ) < δ / 4).trans_le (le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le atTop fun n ↦
        boxInfDist_le_one_of_point_mem (Pyramid.associated _).point_mem) hev)

end MetricMeasure
