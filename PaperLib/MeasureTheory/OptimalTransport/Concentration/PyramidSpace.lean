module

public import PaperLib.MeasureTheory.OptimalTransport.BoxCompactness
public import PaperLib.Topology.Hyperspace.Wijsman
public import Mathlib.Topology.Metrizable.Basic

import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# The Compact Metrizable Space of Metric Measure Pyramids

This module formalizes Shioya's theory of metric measure pyramids on `MetricMeasure.MMClass`:
point-to-set Box distance `MetricMeasure.boxInfDist`, finite cube realization below a finite
space (`exists_mem_cubeClass_le_of_orientedBoxEDist_lt`), `DownwardFamily` and `Pyramid`,
associated pyramids `Pyramid.associated`, weak convergence (`Pyramid.IsWeakLimit`) and the
Wijsman topology (`Pyramid.weakTop`), compactness, Hausdorffness, second countability, and
metrizability of `Pyramid`, and density of associated pyramids (`Pyramid.denseRange_associated`).

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MetricMeasure

/-! ### Part 1: Point-to-Set Box Distance and Finite Cube Realization -/

/-- Point-to-set Box distance `d_Box(X, A)` on `MMClass`. -/
@[expose] def boxInfDist (X : MMClass) (A : Set MMClass) : ℝ := Metric.infDist X A

theorem boxInfDist_def (X : MMClass) (A : Set MMClass) :
    boxInfDist X A = Metric.infDist X A := rfl

theorem boxInfDist_nonneg {X : MMClass} {A : Set MMClass} : 0 ≤ boxInfDist X A :=
  Metric.infDist_nonneg

theorem boxInfDist_le_dist_of_mem {X Y : MMClass} {A : Set MMClass} (hY : Y ∈ A) :
    boxInfDist X A ≤ dist X Y := Metric.infDist_le_dist_of_mem hY

theorem boxInfDist_zero_of_mem {X : MMClass} {A : Set MMClass} (hX : X ∈ A) :
    boxInfDist X A = 0 := Metric.infDist_zero_of_mem hX

theorem boxInfDist_le_one_of_point_mem {X : MMClass} {A : Set MMClass} (hp : MMClass.point ∈ A) :
    boxInfDist X A ≤ 1 :=
  (boxInfDist_le_dist_of_mem hp).trans (MMClass.boxDist_le_one X MMClass.point)

theorem abs_boxInfDist_sub_le (X Y : MMClass) (A : Set MMClass) :
    |boxInfDist X A - boxInfDist Y A| ≤ dist X Y :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)),
     sub_le_iff_le_add.mpr (by
       rw [dist_comm X Y, add_comm]; exact Metric.infDist_le_infDist_add_dist)⟩

theorem boxInfDist_eq_zero_iff_mem {X : MMClass} {A : Set MMClass}
    (hA : IsClosed A) (hAne : A.Nonempty) : boxInfDist X A = 0 ↔ X ∈ A :=
  (hA.mem_iff_infDist_zero hAne).symm

private lemma exists_coupling_pullback_of_right (A : FullProbMMSpace) {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (ν : ProbabilityMeasure Y) (γ : Measure (A.carrier × Y))
    (hγ : TauCeti.IsCoupling γ A.space.reference ν)
    {R : Set (A.carrier × Y)} (hR : IsClosed R) {δ : ℝ≥0∞} (hcompl : γ Rᶜ ≤ δ) :
    ∃ (π : TauCeti.Coupling A.probMeasure (FullProbMMSpace.ofProbMeasure ν).probMeasure)
      (S' : Set (A.carrier × (FullProbMMSpace.ofProbMeasure ν).carrier)),
      IsClosed S' ∧ (∀ p ∈ S', (p.1, FullProbMMSpace.ofProbMeasureInclusion ν p.2) ∈ R) ∧
        1 - (π : Measure (A.carrier × (FullProbMMSpace.ofProbMeasure ν).carrier)) S' ≤ δ := by
  let B := FullProbMMSpace.ofProbMeasure ν; let ι := FullProbMMSpace.ofProbMeasureInclusion ν
  have hι_iso := FullProbMMSpace.ofProbMeasureInclusion_isometry ν
  have hι_mp := FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν
  have hι_cl := hι_iso.isClosedEmbedding
  have hF_emb : MeasurableEmbedding (Prod.map (id : A.carrier → A.carrier) ι) :=
    (Topology.IsClosedEmbedding.id.prodMap hι_cl).measurableEmbedding
  let π₀ : Measure (A.carrier × B.carrier) := γ.comap (Prod.map id ι)
  have hnull : γ (Set.univ ×ˢ Set.range ι)ᶜ = 0 := by
    rw [show (Set.univ ×ˢ Set.range ι)ᶜ = Set.univ ×ˢ (Set.range ι)ᶜ by ext; simp,
      hγ.measure_univ_prod hι_cl.isClosed_range.measurableSet.compl, ← hι_mp.measure_preimage
      hι_cl.isClosed_range.measurableSet.compl.nullMeasurableSet, Set.preimage_compl,
      Set.preimage_range, Set.compl_univ, measure_empty]
  have hfst : π₀.fst = A.space.reference := by
    ext s hs; rw [Measure.fst_apply hs, hF_emb.comap_apply,
      show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext; simp, Set.prodMap_image_prod, Set.image_id,
      Set.image_univ, show s ×ˢ Set.range ι = (s ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.range ι) by
        ext ⟨_, _⟩; simp, measure_inter_conull hnull, hγ.measure_prod_univ hs]
  have hsnd : π₀.snd = B.space.reference := by
    ext t ht; have himg := hι_cl.measurableEmbedding.measurableSet_image.mpr ht
    rw [Measure.snd_apply ht, hF_emb.comap_apply,
      show Prod.snd ⁻¹' t = Set.univ ×ˢ t by ext; simp, Set.prodMap_image_prod, Set.image_id,
      hγ.measure_univ_prod himg, ← hι_mp.measure_preimage himg.nullMeasurableSet,
      hι_iso.injective.preimage_image t]
  have hprob : IsProbabilityMeasure π₀ := ⟨by rw [← Measure.fst_univ, hfst, measure_univ]⟩
  let S' : Set (A.carrier × B.carrier) := Prod.map id ι ⁻¹' R
  have hS'_cl : IsClosed S' := hR.preimage (continuous_id.prodMap hι_cl.continuous)
  refine ⟨⟨⟨π₀, hprob⟩, ⟨hfst, hsnd⟩⟩, S', hS'_cl, fun _ hp ↦ hp, ?_⟩
  rw [← prob_compl_eq_one_sub hS'_cl.measurableSet, ← Set.preimage_compl]
  exact (hF_emb.comap_apply _ _).symm ▸ (measure_mono (Set.image_preimage_subset _ _)).trans hcompl

/-- Finite cube approximation lemma (Shioya): whenever a finite space `T` lies within oriented
Box distance `< ε < 1` of `X`, pushing `X` forward along the `1`-Lipschitz truncation map
$u_i(x) = \min(D, \inf_{(x',t')\in S} (d_X(x,x') + d_T(t',t_i)))$ realizes a probability measure
`ν` on `[0, D]^m` whose isomorphism class satisfies `[ν] ≤ [X]` and `dist [T] [ν] ≤ ε`. -/
theorem exists_mem_cubeClass_le_of_orientedBoxEDist_lt {T X : FullProbMMSpace}
    (hT : Finite T.carrier) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbox : orientedBoxEDist X T < ENNReal.ofReal ε) :
    ∃ ν : ProbabilityMeasure
      (Fin (Nat.card T.carrier) → Set.Icc (0 : ℝ) (FullProbMMSpace.diam T)),
      MMClass.ofProbMeasure ν ≤ MMClass.mk X ∧
        dist (MMClass.mk T) (MMClass.ofProbMeasure ν) ≤ ε := by
  rw [orientedBoxEDist_def] at hbox
  obtain ⟨π, S, hS_cl, hS_lt⟩ := by simpa only [iInf_lt_iff, exists_prop] using hbox
  have hS_ne : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦
    ((ENNReal.ofReal_lt_one.mpr hε1).trans
      (by simpa [h] using (le_max_right _ _).trans_lt hS_lt)).false
  have : Nonempty S := hS_ne.to_subtype; have : Finite T.carrier := hT
  let m := Nat.card T.carrier; have : Nonempty (Fin m) := ⟨⟨0, Nat.card_pos⟩⟩
  let φ : Fin m ≃ T.carrier := (Finite.equivFinOfCardEq rfl).symm
  let D : ℝ := FullProbMMSpace.diam T; have hD0 : 0 ≤ D := Metric.diam_nonneg
  let u₀ : Fin m → X.carrier → ℝ := fun i x ↦ min D (⨅ p : S, dist x p.val.1 + dist p.val.2 (φ i))
  have hu₀_bdd (i : Fin m) (x : X.carrier) :
      BddBelow (Set.range fun p : S ↦ dist x p.val.1 + dist p.val.2 (φ i)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; positivity⟩
  have hu₀_mem (i : Fin m) (x : X.carrier) : u₀ i x ∈ Set.Icc (0 : ℝ) D :=
    ⟨le_min hD0 (le_ciInf fun _ ↦ by positivity), min_le_left _ _⟩
  let Y := Fin m → Set.Icc (0 : ℝ) D; let u : X.carrier → Y := fun x i ↦ ⟨u₀ i x, hu₀_mem i x⟩
  have hu_lip : LipschitzWith 1 u := LipschitzWith.mk_one fun x y ↦
    (dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
      have hle (a b : X.carrier) : u₀ i a ≤ u₀ i b + dist a b :=
        (min_le_min (le_add_of_nonneg_right dist_nonneg) (sub_le_iff_le_add.mp (le_ciInf fun p ↦
          sub_le_iff_le_add.mpr (ciInf_le_of_le (hu₀_bdd i a) p
            (by linarith [dist_triangle a b p.val.1]))))).trans_eq (min_add_add_right D _
                (dist a b))
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [hle x y], by rw [dist_comm x y]; linarith [hle y x]⟩
  have hu_meas : Measurable u := hu_lip.continuous.measurable
  let ν : ProbabilityMeasure Y := ⟨X.space.reference.map u,
    ⟨by rw [Measure.map_apply hu_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hS_dist : ∀ p₁ ∈ S, ∀ p₂ ∈ S, dist p₁.2 p₂.2 - dist p₁.1 p₂.1 ≤ ε := fun p₁ hp₁ p₂ hp₂ ↦
    ((ENNReal.ofReal_lt_ofReal_iff hε0).mp ((le_iSup₂ (f := fun (q₁ : S) (q₂ : S) ↦
      ENNReal.ofReal (dist q₁.val.2 q₂.val.2 -
          dist q₁.val.1 q₂.val.1)) ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).trans_lt
      ((le_max_left _ _).trans_lt hS_lt))).le
  have hu_upper {x t} (hxt : (x, t) ∈ S) (i : Fin m) : u₀ i x ≤ dist t (φ i) :=
    (min_le_right _ _).trans ((ciInf_le (hu₀_bdd i _) ⟨(_, _), hxt⟩).trans_eq (by simp))
  have hu_lower {x t} (hxt : (x, t) ∈ S) (i : Fin m) : dist t (φ i) ≤ u₀ i x + ε := by
    have hinf : dist t (φ i) ≤ (⨅ q : S, dist x q.val.1 + dist q.val.2 (φ i)) + ε :=
      sub_le_iff_le_add.mp (le_ciInf fun q ↦ by
        have := dist_triangle t q.val.2 (φ i); have :=
            hS_dist (x, t) hxt q.val q.property; linarith)
    exact (le_min ((MMClass.dist_le_diam_of_isFinite hT t (φ i)).trans
      (le_add_of_nonneg_right hε0.le)) hinf).trans_eq (min_add_add_right D _ ε)
  have hu_box : ∀ p₁ ∈ S, ∀ p₂ ∈ S, |dist (u p₁.1) (u p₂.1) - dist p₁.2 p₂.2| ≤ ε := by
    rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂; dsimp only; rw [abs_sub_le_iff]; constructor
    · rw [sub_le_iff_le_add, dist_pi_le_iff (by positivity)]; intro i
      have ht₁ := abs_sub_le_iff.mp (abs_dist_sub_le t₁ t₂ (φ i))
      have ht₂ := abs_sub_le_iff.mp (abs_dist_sub_le t₂ t₁ (φ i)); rw [dist_comm t₂ t₁] at ht₂
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [hu_upper h₁ i, hu_lower h₂ i, ht₁.1],
             by linarith [hu_upper h₂ i, hu_lower h₁ i, ht₂.1]⟩
    · let j := φ.symm t₂; have hj : φ j = t₂ := φ.apply_symm_apply t₂
      have h0 : u₀ j x₂ = 0 :=
        le_antisymm ((hu_upper h₂ j).trans_eq (by simp [hj])) (hu₀_mem j x₂).1
      have hlow := (hu_lower h₁ j).trans_eq' (congrArg (dist t₁) hj)
      have hpi : dist (u x₁ j) (u x₂ j) ≤ dist (u x₁) (u x₂) := dist_le_pi_dist _ _ j
      change |u₀ j x₁ - u₀ j x₂| ≤ dist (u x₁) (u x₂) at hpi
      rw [h0, sub_zero, abs_of_nonneg (hu₀_mem j x₁).1] at hpi; linarith
  let g : X.carrier × T.carrier → T.carrier × Y := fun p ↦ (p.2, u p.1)
  have hg_cont : Continuous g := continuous_snd.prodMk (hu_lip.continuous.comp continuous_fst)
  let γ : Measure (T.carrier × Y) := (π : Measure (X.carrier × T.carrier)).map g
  have hγ : TauCeti.IsCoupling γ T.space.reference ν := ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst hg_cont.measurable]; exact π.property.snd_eq, by
    rw [Measure.snd, Measure.map_map measurable_snd hg_cont.measurable,
      show Prod.snd ∘ g = u ∘ Prod.fst from rfl, ← Measure.map_map hu_meas measurable_fst]
    change (π.val : Measure (X.carrier × T.carrier)).fst.map u = _; rw [π.property.fst_eq]; rfl⟩
  let R : Set (T.carrier × Y) := closure (g '' S)
  have hcompl : γ Rᶜ ≤ ENNReal.ofReal ε := by
    rw [Measure.map_apply hg_cont.measurable isClosed_closure.measurableSet.compl]
    refine (measure_mono (show g ⁻¹' Rᶜ ⊆ Sᶜ from
      fun p hp hS ↦ hp (subset_closure ⟨p, hS, rfl⟩))).trans ?_
    rw [prob_compl_eq_one_sub hS_cl.measurableSet]; exact ((le_max_right _ _).trans_lt hS_lt).le
  have hR_dist : ∀ q₁ ∈ R, ∀ q₂ ∈ R, |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤ ε := fun q₁ h₁ q₂ h₂ ↦
    (show R ×ˢ R ⊆ {z : (T.carrier × Y) × (T.carrier × Y) |
        |dist z.1.1 z.2.1 - dist z.1.2 z.2.2| ≤ ε} by
      rw [show R ×ˢ R = closure ((g '' S) ×ˢ (g '' S)) from closure_prod_eq.symm]
      refine (isClosed_Iic.preimage (((continuous_fst.comp continuous_fst).dist
        (continuous_fst.comp continuous_snd)).sub ((continuous_snd.comp continuous_fst).dist
        (continuous_snd.comp continuous_snd))).abs).closure_subset_iff.mpr ?_
      rintro ⟨_, _⟩ ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩⟩
      simpa [g, abs_sub_comm] using hu_box p₁ hp₁ p₂ hp₂) (Set.mk_mem_prod h₁ h₂)
  obtain ⟨π', S', hS'_cl, hS'_sub, hS'_compl⟩ :=
    exists_coupling_pullback_of_right T ν γ hγ isClosed_closure hcompl
  have hSne : S' ≠ ∅ := fun h ↦
    (ENNReal.ofReal_lt_one.mpr hε1).not_ge (by simpa [h] using hS'_compl)
  have hed : boxEDist T (FullProbMMSpace.ofProbMeasure ν) ≤ ENNReal.ofReal ε := by
    refine (boxEDist_le_of_isClosed π' hS'_cl).trans (max_le ?_ hS'_compl)
    simp only [setDistortion_def, hSne, ↓reduceIte, iSup_le_iff]; rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [(FullProbMMSpace.ofProbMeasureInclusion_isometry ν).dist_eq]
        using hR_dist _ (hS'_sub p hp) _ (hS'_sub q hq))
  refine ⟨ν, FullProbMMSpace.exists_map_ofProbMeasure_of_eq X hu_lip ν rfl, ?_⟩
  rw [MMClass.ofProbMeasure_def, MMClass.dist_mk, boxDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hε0.le)

namespace MMClass

/-- Lift of the finite cube approximation lemma to `MMClass`. -/
theorem exists_mem_cubeClass_le_of_orientedBoxDist_lt {T X : MMClass} (hT : T.IsFinite)
    {ε : ℝ} (hbox : X.orientedBoxDist T < ε) (hε1 : ε < 1) :
    ∃ Z ∈ cubeClass T.supportCard T.diam, Z ≤ X ∧ dist T Z ≤ ε := by
  have hε0 : 0 < ε := (orientedBoxDist_nonneg X T).trans_lt hbox
  induction T using MMClass.ind with | _ T₀ =>
  induction X using MMClass.ind with | _ X₀ =>
  have hED : MetricMeasure.orientedBoxEDist X₀ T₀ < ENNReal.ofReal ε := by
    rw [orientedBoxDist_mk, MetricMeasure.orientedBoxDist_def] at hbox
    rwa [← ENNReal.ofReal_toReal (MetricMeasure.orientedBoxEDist_ne_top X₀ T₀),
      ENNReal.ofReal_lt_ofReal_iff hε0]
  obtain ⟨ν, hle, hdist⟩ := exists_mem_cubeClass_le_of_orientedBoxEDist_lt hT hε0 hε1 hED
  exact ⟨ofProbMeasure ν, ⟨ν, rfl⟩, hle, hdist⟩

/-- For every `X` and finite `T` in `MMClass`, `X.orientedBoxDist T` coincides with the
point-to-set Box distance `boxInfDist T X.associatedPyramid`. -/
theorem orientedBoxDist_eq_boxInfDist_associated {X T : MMClass} (hT : T.IsFinite) :
    X.orientedBoxDist T = boxInfDist T X.associatedPyramid := by
  refine le_antisymm ?_ ?_
  · rw [boxInfDist_def]
    refine (Metric.le_infDist ⟨X, mem_associatedPyramid_self X⟩).mpr fun Z hZ ↦ ?_
    have hXZ := (orientedBoxDist_eq_zero_iff X Z).mpr hZ
    linarith [orientedBoxDist_triangle X Z T,
      (orientedBoxDist_le_boxDist Z T).trans_eq (dist_comm Z T)]
  · by_cases h1 : X.orientedBoxDist T = 1
    · rw [h1]; exact boxInfDist_le_one_of_point_mem (point_le X)
    · have hlt1 : X.orientedBoxDist T < 1 := (orientedBoxDist_le_one X T).lt_of_ne h1
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := min (X.orientedBoxDist T + δ) ((X.orientedBoxDist T + 1) / 2)
      obtain ⟨Z, -, hZX, hTZ⟩ := exists_mem_cubeClass_le_of_orientedBoxDist_lt hT
        (lt_min (by linarith) (by linarith) : X.orientedBoxDist T < ε)
        ((min_le_right _ _).trans_lt (by linarith) : ε < 1)
      exact (boxInfDist_le_dist_of_mem (mem_associatedPyramid_iff.mpr hZX)).trans
        (hTZ.trans (min_le_left _ _))

end MMClass

/-! ### Part 2: Closed Downward Families and Pyramids -/

/-- A closed downward-closed nonempty subset of `(MMClass, ≤)`. -/
structure DownwardFamily where
  /-- The underlying nonempty closed subset of `MMClass`. -/
  toCloseds : TopologicalSpace.NonemptyCloseds MMClass
  /-- Downward closure under Gromov's Lipschitz order. -/
  downward : ∀ ⦃X Y : MMClass⦄,
    X ∈ (toCloseds : Set MMClass) → Y ≤ X → Y ∈ (toCloseds : Set MMClass)

namespace DownwardFamily

/-- `SetLike` instance viewing a `DownwardFamily` as a set of isomorphism classes. -/
instance instSetLike : SetLike DownwardFamily MMClass where
  coe A := (A.toCloseds : Set MMClass)
  coe_injective A B h := by cases A; cases B; congr; exact SetLike.coe_injective h

@[ext] protected theorem ext {A B : DownwardFamily} (h : (A : Set MMClass) = B) : A = B :=
  SetLike.ext' h

theorem toCloseds_injective : Function.Injective DownwardFamily.toCloseds := fun A B h ↦ by
  cases A; cases B; cases h; rfl

@[simp] theorem coe_toCloseds (A : DownwardFamily) : (A.toCloseds : Set MMClass) = A := rfl

@[simp] theorem mem_toCloseds {A : DownwardFamily} {X : MMClass} :
    X ∈ A.toCloseds ↔ X ∈ A := Iff.rfl

theorem isClosed (A : DownwardFamily) : IsClosed (A : Set MMClass) := A.toCloseds.isClosed

theorem nonempty (A : DownwardFamily) : (A : Set MMClass).Nonempty := A.toCloseds.nonempty

theorem point_mem (A : DownwardFamily) : MMClass.point ∈ (A : Set MMClass) :=
  let ⟨_, hX⟩ := A.nonempty; A.downward hX (MMClass.point_le _)

theorem downward_mem {A : DownwardFamily} {X Y : MMClass} (hX : X ∈ A) (hYX : Y ≤ X) :
    Y ∈ A := A.downward hX hYX

/-- Realization of point-to-family distance for any finite `T` in the compact intersection
`A ∩ cubeClass T.supportCard T.diam`. -/
theorem exists_mem_inter_cubeClass_eq_boxInfDist (A : DownwardFamily) {T : MMClass}
    (hT : T.IsFinite) :
    ∃ Z ∈ (A : Set MMClass) ∩ MMClass.cubeClass T.supportCard T.diam,
      dist T Z = boxInfDist T (A : Set MMClass) := by
  obtain ⟨Z₀, hZ₀K, hZ₀min⟩ :=
    ((MMClass.isCompact_cubeClass T.supportCard T.diam).inter_left A.isClosed).exists_isMinOn
      ⟨MMClass.point, A.point_mem, MMClass.point_mem_cubeClass _ (MMClass.diam_nonneg T)⟩
      (continuous_const.dist continuous_id).continuousOn
  refine ⟨Z₀, hZ₀K, le_antisymm ?_ (boxInfDist_le_dist_of_mem hZ₀K.1)⟩
  by_cases h1 : boxInfDist T (A : Set MMClass) = 1
  · rw [h1]; exact MMClass.boxDist_le_one T Z₀
  · have hlt1 := (boxInfDist_le_one_of_point_mem A.point_mem).lt_of_ne h1
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε := min (boxInfDist T (A : Set MMClass) + δ) ((boxInfDist T (A : Set MMClass) + 1) / 2)
    obtain ⟨X, hXA, hTX⟩ := (Metric.infDist_lt_iff A.nonempty).mp
      (lt_min (by linarith) (by linarith) : boxInfDist T (A : Set MMClass) < ε)
    obtain ⟨Z, hZcube, hZX, hTZ⟩ := MMClass.exists_mem_cubeClass_le_of_orientedBoxDist_lt hT
      ((MMClass.orientedBoxDist_le_boxDist X T).trans_lt (by rwa [dist_comm]))
      ((min_le_right _ _).trans_lt (by linarith) : ε < 1)
    exact (hZ₀min ⟨A.downward hXA hZX, hZcube⟩).trans (hTZ.trans (min_le_left _ _))

end DownwardFamily

/-- A **metric measure pyramid**: a closed, nonempty, downward-closed, and upward-directed
subset of `(MMClass, ≤)`. -/
structure Pyramid extends DownwardFamily where
  /-- Upward directedness under Gromov's Lipschitz order. -/
  directed : ∀ ⦃X Y : MMClass⦄,
    X ∈ (toCloseds : Set MMClass) → Y ∈ (toCloseds : Set MMClass) →
      ∃ Z ∈ (toCloseds : Set MMClass), X ≤ Z ∧ Y ≤ Z

namespace Pyramid

/-- `SetLike` instance viewing a `Pyramid` as a set of isomorphism classes. -/
instance instSetLike : SetLike Pyramid MMClass where
  coe P := (P.toCloseds : Set MMClass)
  coe_injective P Q h := by cases P; cases Q; congr; exact SetLike.coe_injective h

@[ext] protected theorem ext {P Q : Pyramid} (h : (P : Set MMClass) = Q) : P = Q := SetLike.ext' h

theorem toDownwardFamily_injective : Function.Injective Pyramid.toDownwardFamily := fun P Q h ↦ by
  cases P; cases Q; cases h; rfl

theorem toCloseds_injective : Function.Injective (fun P : Pyramid ↦ P.toCloseds) := fun _ _ h ↦
  toDownwardFamily_injective (DownwardFamily.toCloseds_injective h)

@[simp] theorem coe_toDownwardFamily (P : Pyramid) : (P.toDownwardFamily : Set MMClass) = P := rfl

@[simp] theorem coe_toCloseds (P : Pyramid) : (P.toCloseds : Set MMClass) = P := rfl

theorem isClosed (P : Pyramid) : IsClosed (P : Set MMClass) := P.toDownwardFamily.isClosed

theorem nonempty (P : Pyramid) : (P : Set MMClass).Nonempty := P.toDownwardFamily.nonempty

theorem point_mem (P : Pyramid) : MMClass.point ∈ (P : Set MMClass) := P.toDownwardFamily.point_mem

theorem downward_mem {P : Pyramid} {X Y : MMClass} (hX : X ∈ P) (hYX : Y ≤ X) :
    Y ∈ P := P.downward hX hYX

theorem directed_mem {P : Pyramid} {X Y : MMClass} (hX : X ∈ P) (hY : Y ∈ P) :
    ∃ Z ∈ P, X ≤ Z ∧ Y ≤ Z := P.directed hX hY

/-- The associated pyramid $\mathcal{P}_X = \{Y \in \mathcal{X} \mid Y \le X\}$. -/
def associated (X : MMClass) : Pyramid where
  toCloseds := ⟨⟨X.associatedPyramid, X.isClosed_associatedPyramid⟩,
    ⟨X, X.mem_associatedPyramid_self⟩⟩
  downward _ _ hZX hYZ := le_trans hYZ hZX
  directed _ _ h₁ h₂ := ⟨X, X.mem_associatedPyramid_self, h₁, h₂⟩

@[simp] theorem mem_associated_iff {X Y : MMClass} : Y ∈ associated X ↔ Y ≤ X := Iff.rfl

theorem coe_associated (X : MMClass) : (associated X : Set MMClass) = X.associatedPyramid := by
  ext Y; simp

theorem self_mem_associated (X : MMClass) : X ∈ associated X := mem_associated_iff.mpr le_rfl

theorem associated_injective : Function.Injective associated := fun X Y h ↦
  le_antisymm (mem_associated_iff.mp (h ▸ self_mem_associated X))
    (mem_associated_iff.mp (h.symm ▸ self_mem_associated Y))

/-! ### Part 3: Weak Convergence, Compactness, Metrizability, and Density -/

/-- Shioya's weak convergence of pyramids: `P i` converges weakly to `P₀` along `l` iff
`boxInfDist X (P i) → 0` for every `X ∈ P₀` and `0 < liminf (boxInfDist X (P i)) l` for
every `X ∉ P₀`. -/
def IsWeakLimit {ι : Type*} (l : Filter ι) (P : ι → Pyramid) (P₀ : Pyramid) : Prop :=
  (∀ X : MMClass, X ∈ (P₀ : Set MMClass) →
      Tendsto (fun i ↦ boxInfDist X (P i : Set MMClass)) l (𝓝 0)) ∧
    (∀ X : MMClass, X ∉ (P₀ : Set MMClass) →
      0 < liminf (fun i ↦ boxInfDist X (P i : Set MMClass)) l)

theorem isWeakLimit_iff {ι : Type*} {l : Filter ι} {P : ι → Pyramid} {P₀ : Pyramid} :
    IsWeakLimit l P P₀ ↔
      (∀ X : MMClass, X ∈ (P₀ : Set MMClass) →
        Tendsto (fun i ↦ boxInfDist X (P i : Set MMClass)) l (𝓝 0)) ∧
      (∀ X : MMClass, X ∉ (P₀ : Set MMClass) →
        0 < liminf (fun i ↦ boxInfDist X (P i : Set MMClass)) l) := Iff.rfl

private lemma isWeakLimit_of_isPainleveKuratowskiLimit {P : ℕ → Pyramid} {P₀ : Pyramid}
    (hPK : PaperLib.TopologicalSpace.Closeds.IsPainleveKuratowskiLimit atTop
      (fun n ↦ (P n).toCloseds.toCloseds) P₀.toCloseds.toCloseds) :
    IsWeakLimit atTop P P₀ := by
  refine ⟨fun X hX ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun X hX ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((hPK X).1.mp hX _ (Metric.ball_mem_nhds X hε))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨Y, hYP, hYX⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg]
    exact (boxInfDist_le_dist_of_mem hYP).trans_lt (by simpa [dist_comm] using hYX)
  · have hnot : ¬ ∀ U ∈ 𝓝 X, ∃ᶠ n in atTop,
        (((P n).toCloseds.toCloseds : Set MMClass) ∩ U).Nonempty := fun h ↦ hX ((hPK X).2.mpr h)
    push Not at hnot; obtain ⟨U, hUx, hdisj⟩ := hnot
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hUx
    have hev : ∀ᶠ n in atTop, r ≤ boxInfDist X (P n : Set MMClass) := by
      filter_upwards [hdisj] with n hn
      refine (Metric.le_infDist (P n).nonempty).mpr fun Y hY ↦ not_lt.mp fun hlt ↦
        Set.eq_empty_iff_forall_notMem.mp hn Y ⟨hY, hr_sub (by simpa [dist_comm] using hlt)⟩
    exact hr_pos.trans_le (le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun n ↦
      boxInfDist_le_one_of_point_mem (P n).point_mem) hev)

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
  refine ⟨π, S, hS_cl, fun p hp q hq ↦ (ENNReal.ofReal_lt_ofReal_iff hδ).mp
    (((by simp only [setDistortion_def, hSne, ↓reduceIte]; exact le_iSup₂ (f := fun (a : S)
      (b : S) ↦ ENNReal.ofReal |dist a.val.1 b.val.1 - dist a.val.2 b.val.2|) ⟨p, hp⟩ ⟨q, hq⟩) :
        ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ setDistortion S).trans_lt
      ((le_max_left _ _).trans_lt hS_lt)), (le_max_right _ _).trans_lt hS_lt⟩

private lemma exists_lift_coupling {B A' A : FullProbMMSpace} {f : B.carrier → A'.carrier}
    (hf_lip : LipschitzWith 1 f)
    (hf_mp : MeasurePreserving f B.space.reference A'.space.reference)
    (π : TauCeti.Coupling A'.probMeasure A.probMeasure)
    {S : Set (A'.carrier × A.carrier)} (hS : IsClosed S)
    {δ : ℝ} (hcompl : 1 - (π : Measure (A'.carrier × A.carrier)) S < ENNReal.ofReal δ) :
    ∃ (α : Measure (B.carrier × A.carrier)) (E : Set (B.carrier × A.carrier)),
      α.fst = B.space.reference ∧ α.snd = A.space.reference ∧ IsClosed E ∧
      (∀ p ∈ E, (f p.1, p.2) ∈ S) ∧ α Eᶜ < ENNReal.ofReal δ := by
  let μ_b : Measure (B.carrier × A'.carrier) := B.space.reference.map fun b ↦ (b, f b)
  let πm : Measure (A'.carrier × A.carrier) := (π.val : Measure (A'.carrier × A.carrier))
  have hμ_b_snd : μ_b.snd = πm.fst := by
    rw [Measure.snd, Measure.map_map measurable_snd
      (measurable_id'.prodMk hf_lip.continuous.measurable),
      show Prod.snd ∘ (fun b ↦ (b, f b)) = f from rfl, hf_mp.map_eq, π.property.fst_eq]; rfl
  obtain ⟨γ, hγ_fst, hγ_snd⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right μ_b πm hμ_b_snd
  have : IsProbabilityMeasure γ := ⟨by rw [← Measure.snd_univ, hγ_snd]; exact measure_univ⟩
  let E : Set (B.carrier × A.carrier) := (fun p ↦ (f p.1, p.2)) ⁻¹' S
  have hE_cl : IsClosed E :=
    hS.preimage ((hf_lip.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨γ.map (Prod.map id Prod.snd), E, ?_, ?_, hE_cl, fun _ hp ↦ hp, ?_⟩
  · rw [Measure.fst_map_prodMap_id_snd hγ_fst, Measure.fst,
      Measure.map_map measurable_fst (measurable_id'.prodMk hf_lip.continuous.measurable),
      show Prod.fst ∘ (fun b ↦ (b, f b)) = id from rfl, Measure.map_id]
  · rw [Measure.snd_map_prodMap_id_snd hγ_snd]; exact π.property.snd_eq
  · have hopen : IsOpen {q : B.carrier × A'.carrier | q.2 ≠ f q.1} :=
      (isClosed_eq continuous_snd (hf_lip.continuous.comp continuous_fst)).isOpen_compl
    have hm1 : γ (Prod.map id Prod.fst ⁻¹' {q | q.2 ≠ f q.1}) = 0 := by
      rw [← Measure.map_apply (continuous_id.prodMap continuous_fst).measurable hopen.measurableSet,
        hγ_fst, Measure.map_apply (measurable_id'.prodMk hf_lip.continuous.measurable)
          hopen.measurableSet, show (fun b ↦ (b, f b)) ⁻¹' {q | q.2 ≠ f q.1} = ∅ by ext; simp,
        measure_empty]
    rw [Measure.map_apply (continuous_id.prodMap continuous_snd).measurable
      hE_cl.measurableSet.compl]
    refine (measure_mono ?_).trans_lt ((measure_union_le (Prod.map id Prod.fst ⁻¹'
      {q | q.2 ≠ f q.1}) (Prod.snd ⁻¹' Sᶜ)).trans_lt ?_)
    · rintro ⟨b, a', a⟩ h; by_cases heq : a' = f b <;> [exact Or.inr (heq ▸ h); exact Or.inl heq]
    · rw [hm1, zero_add, ← Measure.snd_apply hS.measurableSet.compl, hγ_snd,
        prob_compl_eq_one_sub hS.measurableSet]; exact hcompl

private lemma exists_oriented_glue_step {A₁ A₂ : FullProbMMSpace} {Y₁ Y₂ W : MMClass}
    {δ : ℝ} (hδ0 : 0 < δ) (h₁ : dist (MMClass.mk A₁) Y₁ < δ) (h₂ : dist Y₂ (MMClass.mk A₂) < δ)
    (hY₁W : Y₁ ≤ W) (hY₂W : Y₂ ≤ W) :
    ∃ σ : TauCeti.Coupling A₁.probMeasure A₂.probMeasure,
      W.orientedBoxDist (MMClass.ofProbMeasure σ.val) ≤ 2 * δ := by
  induction Y₁ using MMClass.ind with | _ A₁' =>
  induction Y₂ using MMClass.ind with | _ A₂' =>
  induction W using MMClass.ind with | _ B =>
  obtain ⟨f₁, hf₁_lip, hf₁_mp⟩ := (MMClass.mk_le_mk_iff).mp hY₁W
  obtain ⟨f₂, hf₂_lip, hf₂_mp⟩ := (MMClass.mk_le_mk_iff).mp hY₂W
  obtain ⟨π₁, S₁, hS₁_cl, hS₁_dist, hS₁_compl⟩ :=
    exists_mem_ball_of_isClosed hδ0 (by rw [dist_comm]; exact h₁)
  obtain ⟨π₂, S₂, hS₂_cl, hS₂_dist, hS₂_compl⟩ := exists_mem_ball_of_isClosed hδ0 h₂
  obtain ⟨α₁, E₁, hα₁_fst, hα₁_snd, hE₁_cl, hE₁_sub, hE₁_compl⟩ :=
    exists_lift_coupling hf₁_lip hf₁_mp π₁ hS₁_cl hS₁_compl
  obtain ⟨α₂, E₂, hα₂_fst, hα₂_snd, hE₂_cl, hE₂_sub, hE₂_compl⟩ :=
    exists_lift_coupling hf₂_lip hf₂_mp π₂ hS₂_cl hS₂_compl
  have : IsFiniteMeasure α₁ := ⟨by rw [← Measure.fst_univ, hα₁_fst]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure α₂ := ⟨by rw [← Measure.fst_univ, hα₂_fst]; exact measure_lt_top _ _⟩
  obtain ⟨Γ, hΓ₁, hΓ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_fst_eq α₁ (ρ := α₂) (hα₁_fst.trans hα₂_fst.symm)
  have hΓ_fst : Γ.fst = B.space.reference := by
    rw [Measure.fst, show (Prod.fst : B.carrier × A₁.carrier × A₂.carrier → B.carrier) =
      Prod.fst ∘ Prod.map id Prod.fst from rfl, ← Measure.map_map measurable_fst
      (continuous_id.prodMap continuous_fst).measurable, hΓ₁, ← Measure.fst, hα₁_fst]
  have : IsProbabilityMeasure Γ := ⟨by rw [← Measure.fst_univ, hΓ_fst, measure_univ]⟩
  have hσ_fst : Γ.snd.fst = A₁.space.reference := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd,
      show Prod.fst ∘ Prod.snd = Prod.snd ∘ (Prod.map id Prod.fst :
        B.carrier × A₁.carrier × A₂.carrier → _) from rfl, ← Measure.map_map measurable_snd
      (continuous_id.prodMap continuous_fst).measurable, ← Measure.snd, hΓ₁, hα₁_snd]
  have hσ_snd : Γ.snd.snd = A₂.space.reference := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd,
      show Prod.snd ∘ Prod.snd = Prod.snd ∘ (Prod.map id Prod.snd :
        B.carrier × A₁.carrier × A₂.carrier → _) from rfl, ← Measure.map_map measurable_snd
      (continuous_id.prodMap continuous_snd).measurable, ← Measure.snd, hΓ₂, hα₂_snd]
  let σ : TauCeti.Coupling A₁.probMeasure A₂.probMeasure :=
    ⟨⟨Γ.snd, ⟨by rw [← Measure.fst_univ, hσ_fst, measure_univ]⟩⟩, ⟨hσ_fst, hσ_snd⟩⟩
  let R := (Prod.map id Prod.fst ⁻¹' E₁) ∩ (Prod.map id Prod.snd ⁻¹' E₂)
  have hR_cl : IsClosed R := (hE₁_cl.preimage (continuous_id.prodMap continuous_fst)).inter
    (hE₂_cl.preimage (continuous_id.prodMap continuous_snd))
  have hR_compl : Γ Rᶜ ≤ ENNReal.ofReal (2 * δ) := by
    rw [show Rᶜ = (Prod.map id Prod.fst ⁻¹' E₁ᶜ) ∪ (Prod.map id Prod.snd ⁻¹' E₂ᶜ) by ext; simp [R]]
    refine (measure_union_le _ _).trans ?_
    rw [← Measure.map_apply (continuous_id.prodMap continuous_fst).measurable
      hE₁_cl.measurableSet.compl, ← Measure.map_apply (continuous_id.prodMap
      continuous_snd).measurable hE₂_cl.measurableSet.compl, hΓ₁, hΓ₂, two_mul,
      ENNReal.ofReal_add hδ0.le hδ0.le]
    exact add_le_add hE₁_compl.le hE₂_compl.le
  obtain ⟨π', S', hS'_cl, hS'_sub, hS'_compl⟩ :=
    exists_coupling_pullback_of_right B σ.val Γ ⟨hΓ_fst, rfl⟩ hR_cl hR_compl
  have hed : orientedBoxEDist B (FullProbMMSpace.ofProbMeasure σ.val) ≤ ENNReal.ofReal (2 * δ) := by
    refine (orientedBoxEDist_le_of_isClosed π' hS'_cl).trans (max_le ?_ hS'_compl)
    simp only [orientedSetDistortion_def, iSup_le_iff]; rintro ⟨p, hp⟩ ⟨q, hq⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← (FullProbMMSpace.ofProbMeasureInclusion_isometry σ.val).dist_eq p.2 q.2, Prod.dist_eq]
    have h1 := abs_lt.mp (hS₁_dist _ (hE₁_sub _ (hS'_sub p hp).1) _ (hE₁_sub _ (hS'_sub q hq).1))
    have h2 := abs_lt.mp (hS₂_dist _ (hE₂_sub _ (hS'_sub p hp).2) _ (hE₂_sub _ (hS'_sub q hq).2))
    dsimp only [Set.mem_preimage, Prod.map_apply, id_eq] at h1 h2
    have hl₁ : dist (f₁ p.1) (f₁ q.1) ≤ dist p.1 q.1 := by simpa using hf₁_lip.dist_le_mul p.1 q.1
    have hl₂ : dist (f₂ p.1) (f₂ q.1) ≤ dist p.1 q.1 := by simpa using hf₂_lip.dist_le_mul p.1 q.1
    exact sub_le_iff_le_add.mpr (max_le (by linarith [h1.1]) (by linarith [h2.1]))
  refine ⟨σ, ?_⟩
  rw [MMClass.ofProbMeasure_def, MMClass.orientedBoxDist_mk, MetricMeasure.orientedBoxDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma exists_mem_ball_of_orientedBoxDist_lt {P : Pyramid} {W Y : MMClass} {r : ℝ}
    (hr : 0 < r) (hW : W ∈ P) (hWY : W.orientedBoxDist Y < min (r / 4) (1 / 2) / 2) :
    ∃ Z ∈ (P : Set MMClass), Z ∈ Metric.ball Y r := by
  let ε := min (r / 4) (1 / 2)
  obtain ⟨T, hTY, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite Y (ε / 2)
    (half_pos (lt_min (by positivity) (by norm_num)))
  have hbox : W.orientedBoxDist T < ε := by
    have := MMClass.orientedBoxDist_triangle W Y T
    have := (MMClass.orientedBoxDist_le_boxDist Y T).trans_eq (dist_comm Y T)
    rw [Metric.mem_ball] at hTY; linarith
  obtain ⟨Z, _, hZW, hTZ⟩ := MMClass.exists_mem_cubeClass_le_of_orientedBoxDist_lt hTfin hbox
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨Z, P.downward hW hZW, ?_⟩
  rw [Metric.mem_ball] at hTY ⊢; have : ε ≤ r / 4 := min_le_left _ _
  linarith [dist_comm Z T, dist_triangle Z T Y]

/-- Any Painlevé–Kuratowski limit of a sequence of pyramids is itself a pyramid (nonempty,
downward closed, and upward directed). -/
theorem exists_directed_of_isPainleveKuratowskiLimit {P : ℕ → Pyramid}
    {A : TopologicalSpace.Closeds MMClass}
    (hPK : PaperLib.TopologicalSpace.Closeds.IsPainleveKuratowskiLimit atTop
      (fun n ↦ (P n).toCloseds.toCloseds) A) :
    ∃ P₀ : Pyramid, (P₀ : Set MMClass) = A := by
  have hAne : (A : Set MMClass).Nonempty :=
    ⟨MMClass.point, (hPK MMClass.point).1.mpr fun U hU ↦
      Eventually.of_forall fun n ↦ ⟨MMClass.point, (P n).point_mem, mem_of_mem_nhds hU⟩⟩
  have hdown : ∀ ⦃X Y : MMClass⦄, X ∈ (A : Set MMClass) → Y ≤ X → Y ∈ (A : Set MMClass) := by
    intro X Y hXA hYX; refine (hPK Y).1.mpr fun U hU ↦ ?_
    obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [(hPK X).1.mp hXA (Metric.ball X (min (r / 4) (1 / 2) / 2))
      (Metric.ball_mem_nhds X (half_pos (lt_min (by positivity) (by norm_num))))] with n ⟨Xn, hXnP,
      hXnX⟩
    have hXY : X.orientedBoxDist Y = 0 := (MMClass.orientedBoxDist_eq_zero_iff X Y).mpr hYX
    have hlt : Xn.orientedBoxDist Y < min (r / 4) (1 / 2) / 2 := by
      have := MMClass.orientedBoxDist_triangle Xn X Y
      have := MMClass.orientedBoxDist_le_boxDist Xn X; rw [Metric.mem_ball] at hXnX; linarith
    obtain ⟨Z, hZP, hZY⟩ := exists_mem_ball_of_orientedBoxDist_lt hr0 hXnP hlt
    exact ⟨Z, hZP, hr_sub hZY⟩
  have hdir : ∀ ⦃Y₁ Y₂ : MMClass⦄, Y₁ ∈ (A : Set MMClass) → Y₂ ∈ (A : Set MMClass) →
      ∃ Z ∈ (A : Set MMClass), Y₁ ≤ Z ∧ Y₂ ≤ Z := by
    intro Y₁ Y₂ hY₁ hY₂
    induction Y₁ using MMClass.ind with | _ A₁ =>
    induction Y₂ using MMClass.ind with | _ A₂ =>
    have hchoose (k : ℕ) : ∃ n ≥ k, ∃ Y₁' Y₂' W : MMClass,
        Y₁' ∈ P n ∧ Y₂' ∈ P n ∧ W ∈ P n ∧ Y₁' ≤ W ∧ Y₂' ≤ W ∧
        dist (MMClass.mk A₁) Y₁' < 1 / ((k : ℝ) + 5) ∧
        dist Y₂' (MMClass.mk A₂) < 1 / ((k : ℝ) + 5) := by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 5) := by positivity
      obtain ⟨n, hnk, ⟨Y₁', hY₁'P, hY₁'d⟩, ⟨Y₂', hY₂'P, hY₂'d⟩⟩ := ((eventually_ge_atTop k).and
        (((hPK _).1.mp hY₁ _ (Metric.ball_mem_nhds _ hk)).and
          ((hPK _).1.mp hY₂ _ (Metric.ball_mem_nhds _ hk)))).exists
      obtain ⟨W, hWP, hY₁'W, hY₂'W⟩ := (P n).directed hY₁'P hY₂'P
      rw [Metric.mem_ball, dist_comm] at hY₁'d hY₂'d
      exact ⟨n, hnk, Y₁', Y₂', W, hY₁'P, hY₂'P, hWP, hY₁'W, hY₂'W, hY₁'d, by rwa [dist_comm]⟩
    choose n hnk Y₁' Y₂' W hY₁'P hY₂'P hWP hY₁'W hY₂'W hd₁ hd₂ using hchoose
    choose σ hσ using fun k ↦
      exists_oriented_glue_step (by positivity) (hd₁ k) (hd₂ k) (hY₁'W k) (hY₂'W k)
    obtain ⟨σ₀, -, hσ₀_cl⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
      (f := σ) (l := atTop) (Filter.Frequently.of_forall fun _ ↦ Set.mem_univ _)
    obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hσ₀_cl
    let Z := MMClass.ofProbMeasure σ₀.val; let ι := FullProbMMSpace.ofProbMeasureInclusion σ₀.val
    have hι_iso := FullProbMMSpace.ofProbMeasureInclusion_isometry σ₀.val
    have hι_mp := FullProbMMSpace.ofProbMeasureInclusion_measurePreserving σ₀.val
    have hZ_Y₁ : MMClass.mk A₁ ≤ Z := MMClass.mk_le_mk_iff.mpr ⟨fun p ↦ (ι p).1,
      LipschitzWith.mk_one fun p q ↦ (le_max_left _ _).trans_eq
        ((Prod.dist_eq (x := ι p) (y := ι q)).symm.trans (hι_iso.dist_eq p q)),
      ⟨(continuous_fst.comp hι_iso.continuous).measurable, by
        rw [show (fun p ↦ (ι p).1) = Prod.fst ∘ ι from rfl, ← Measure.map_map
          continuous_fst.measurable hι_iso.continuous.measurable, hι_mp.map_eq]; exact
              σ₀.property.fst_eq⟩⟩
    have hZ_Y₂ : MMClass.mk A₂ ≤ Z := MMClass.mk_le_mk_iff.mpr ⟨fun p ↦ (ι p).2,
      LipschitzWith.mk_one fun p q ↦ (le_max_right _ _).trans_eq
        ((Prod.dist_eq (x := ι p) (y := ι q)).symm.trans (hι_iso.dist_eq p q)),
      ⟨(continuous_snd.comp hι_iso.continuous).measurable, by
        rw [show (fun p ↦ (ι p).2) = Prod.snd ∘ ι from rfl, ← Measure.map_map
          continuous_snd.measurable hι_iso.continuous.measurable, hι_mp.map_eq]; exact
              σ₀.property.snd_eq⟩⟩
    refine ⟨Z, (hPK Z).2.mpr fun V hV ↦ ?_, hZ_Y₁, hZ_Y₂⟩
    obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    let ε := min (r / 4) (1 / 2); have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have hev_dist : ∀ᶠ k in U, dist (MMClass.ofProbMeasure (σ k).val) Z < ε / 4 :=
      (Metric.tendsto_nhds.mp ((MMClass.continuous_ofProbMeasure.tendsto σ₀.val).comp
        (continuous_subtypeVal.tendsto σ₀ |>.comp hU_tend))) (ε / 4) (by positivity)
    have hev_k : ∀ᶠ k : ℕ in U, 2 * (1 / ((k : ℝ) + 5)) < ε / 4 :=
      (((mul_zero (2 : ℝ) ▸ (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4))).congr
          (fun k ↦ by simp [add_assoc, show (4 : ℝ) + 1 = 5 by norm_num])).mono_left
            hU_le).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨k, hkN, hk_dist, hk_bd⟩ := (((tendsto_id.mono_left hU_le).eventually
      (eventually_ge_atTop N)).and (hev_dist.and hev_k)).exists
    have hlt : (W k).orientedBoxDist Z < ε / 2 := by
      have := MMClass.orientedBoxDist_triangle (W k) (MMClass.ofProbMeasure (σ k).val) Z
      have := MMClass.orientedBoxDist_le_boxDist (MMClass.ofProbMeasure
          (σ k).val) Z; linarith [hσ k]
    obtain ⟨Z', hZ'P, hZ'Z⟩ := exists_mem_ball_of_orientedBoxDist_lt hr0 (hWP k) hlt
    exact ⟨n k, hkN.trans (hnk k), Z', hZ'P, hr_sub hZ'Z⟩
  exact ⟨{ toCloseds := ⟨A, hAne⟩, downward := hdown, directed := hdir }, rfl⟩

/-- The weak topology on `Pyramid`, defined as the topology induced from
`PaperLib.TopologicalSpace.NonemptyCloseds.wijsman MMClass` via `toCloseds`. -/
@[instance_reducible, expose] def weakTop : TopologicalSpace Pyramid :=
  (PaperLib.TopologicalSpace.NonemptyCloseds.wijsman MMClass).induced fun P : Pyramid ↦ P.toCloseds

theorem weakTop_def : weakTop =
    (PaperLib.TopologicalSpace.NonemptyCloseds.wijsman MMClass).induced
      fun P : Pyramid ↦ P.toCloseds := rfl

/-- Registered weak topology on `Pyramid`. -/
instance instTopologicalSpace : TopologicalSpace Pyramid := weakTop

/-- Convergence in `(Pyramid, weakTop)` is pointwise convergence of `boxInfDist X P`. -/
theorem tendsto_weakTop_iff {ι : Type*} {l : Filter ι} {P : ι → Pyramid} {P₀ : Pyramid} :
    Tendsto P l (𝓝 P₀) ↔
      ∀ X : MMClass, Tendsto (fun i ↦ boxInfDist X (P i : Set MMClass)) l
        (𝓝 (boxInfDist X (P₀ : Set MMClass))) := by
  let _ := PaperLib.TopologicalSpace.NonemptyCloseds.wijsman MMClass
  change @Tendsto ι Pyramid P l (@nhds _ weakTop P₀) ↔ _
  rw [weakTop, nhds_induced, tendsto_comap_iff]
  exact PaperLib.TopologicalSpace.NonemptyCloseds.tendsto_wijsman_iff

theorem continuous_weakTop_iff {Z : Type*} [TopologicalSpace Z] {φ : Z → Pyramid} :
    Continuous φ ↔ ∀ X : MMClass, Continuous fun z ↦ boxInfDist X (φ z : Set MMClass) := by
  let _ := PaperLib.TopologicalSpace.NonemptyCloseds.wijsman MMClass
  change Continuous[‹TopologicalSpace Z›, weakTop] φ ↔ _
  rw [weakTop, continuous_induced_rng]
  exact PaperLib.TopologicalSpace.NonemptyCloseds.continuous_wijsman_iff

theorem continuous_boxInfDist (X : MMClass) :
    Continuous fun P : Pyramid ↦ boxInfDist X (P : Set MMClass) :=
  continuous_weakTop_iff.mp continuous_id X

/-- Equivalence between `Tendsto P atTop (𝓝 P₀)` in the weak topology and Shioya's weak
limit condition `IsWeakLimit atTop P P₀` (Shioya Theorem 6.22 / Lemma 6.20). -/
theorem tendsto_weakTop_iff_isWeakLimit {P : ℕ → Pyramid} {P₀ : Pyramid} :
    Tendsto P atTop (𝓝 P₀) ↔ IsWeakLimit atTop P P₀ := by
  constructor
  · intro h; rw [tendsto_weakTop_iff] at h
    refine ⟨fun X hX ↦ by simpa [boxInfDist_zero_of_mem hX] using h X, fun X hX ↦ ?_⟩
    simpa only [(h X).liminf_eq, ← boxInfDist_def] using
      (P₀.isClosed.notMem_iff_infDist_pos P₀.nonempty).mp hX
  · rintro ⟨hmem, hnmem⟩
    rw [tendsto_weakTop_iff]; intro X; rw [Metric.tendsto_nhds]; intro ε hε
    have hupper (Z : MMClass) {δ : ℝ} (hδ : 0 < δ) :
        ∀ᶠ n in atTop, boxInfDist Z (P n : Set MMClass) < boxInfDist Z (P₀ : Set MMClass) + δ := by
      obtain ⟨Y, hYP₀, hZY⟩ := (Metric.infDist_lt_iff P₀.nonempty).mp
        (lt_add_of_pos_right (boxInfDist Z (P₀ : Set MMClass)) (half_pos hδ))
      filter_upwards [(Metric.tendsto_nhds.mp (hmem Y hYP₀)) (δ / 2) (half_pos hδ)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg] at hn
      have htri : boxInfDist Z (P n : Set MMClass) ≤ boxInfDist Y (P n : Set MMClass) + dist Z Y :=
        Metric.infDist_le_infDist_add_dist
      linarith
    have hlower_fin (T : MMClass) (hT : T.IsFinite) {δ : ℝ} (hδ : 0 < δ) :
        ∀ᶠ n in atTop, boxInfDist T (P₀ : Set MMClass) - δ < boxInfDist T (P n : Set MMClass) := by
      by_contra hnot
      obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop (by
        simpa only [not_eventually, not_lt] using hnot)
      choose Z hZK hZT using
        fun k ↦ (P (φ k)).toDownwardFamily.exists_mem_inter_cubeClass_eq_boxInfDist hT
      obtain ⟨Z₀, _, ψ, hψ_mono, hψ_tend⟩ :=
        (MMClass.isCompact_cubeClass T.supportCard T.diam).isSeqCompact fun k ↦ (hZK k).2
      have hdist_le : dist T Z₀ ≤ boxInfDist T (P₀ : Set MMClass) - δ :=
        le_of_tendsto (((continuous_const.dist continuous_id).tendsto Z₀).comp hψ_tend)
          (Eventually.of_forall fun k ↦ by
            change dist T (Z (ψ k)) ≤ _; rw [hZT (ψ k)]; exact hφ_le (ψ k))
      have hlim_pos := hnmem Z₀ fun hmem' ↦ by linarith [boxInfDist_le_dist_of_mem (X := T) hmem']
      have hev_pos := eventually_lt_of_lt_liminf (half_lt_self hlim_pos)
        ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ boxInfDist_nonneg)⟩
      have hev_k : ∀ᶠ k in atTop,
          (liminf (fun i ↦ boxInfDist Z₀ (P i : Set MMClass)) atTop) / 2 < dist Z₀ (Z (ψ k)) :=
        ((hφ_mono.comp hψ_mono).tendsto_atTop.eventually hev_pos).mono fun k hk ↦
          hk.trans_le (boxInfDist_le_dist_of_mem (hZK (ψ k)).1)
      have htend0 : Tendsto (fun k ↦ dist Z₀ (Z (ψ k))) atTop (𝓝 0) :=
        (tendsto_iff_dist_tendsto_zero.mp hψ_tend).congr fun k ↦ dist_comm _ _
      obtain ⟨k, hk1, hk2⟩ :=
        (hev_k.and (htend0.eventually (gt_mem_nhds (half_pos hlim_pos)))).exists
      exact (hk1.trans hk2).false
    obtain ⟨T, hXT, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite X (ε / 3) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hXT
    filter_upwards [hupper X hε, hlower_fin T hTfin (by positivity : (0 : ℝ) < ε / 3)] with
      n hup hlow
    have hdiff0 := abs_lt.mp ((abs_boxInfDist_sub_le X T (P₀ : Set MMClass)).trans_lt hXT)
    have hdiffn := abs_lt.mp ((abs_boxInfDist_sub_le X T (P n : Set MMClass)).trans_lt hXT)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private def cubeEval (P : Pyramid) (m : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨boxInfDist (TopologicalSpace.denseSeq MMClass m) (P : Set MMClass),
    boxInfDist_nonneg, boxInfDist_le_one_of_point_mem P.point_mem⟩

private lemma isEmbedding_cubeEval : Topology.IsEmbedding cubeEval := by
  have hd_dense := TopologicalSpace.denseRange_denseSeq MMClass
  have hΦ_inj : Function.Injective cubeEval := fun P Q hPQ ↦ Pyramid.ext <| Set.ext fun X ↦ by
    have h_eq (Y : MMClass) : boxInfDist Y (P : Set MMClass) = boxInfDist Y (Q : Set MMClass) :=
      eq_of_forall_dist_le fun ε hε ↦ by
        obtain ⟨m, hm⟩ := hd_dense.exists_dist_lt Y (half_pos hε)
        have hdm : boxInfDist (TopologicalSpace.denseSeq MMClass m) (P : Set MMClass) =
            boxInfDist (TopologicalSpace.denseSeq MMClass m) (Q : Set MMClass) :=
          congrArg (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) (congrFun hPQ m)
        have h1 := abs_lt.mp ((abs_boxInfDist_sub_le Y _ (P : Set MMClass)).trans_lt hm)
        have h2 := abs_lt.mp ((abs_boxInfDist_sub_le Y _ (Q : Set MMClass)).trans_lt hm)
        rw [Real.dist_eq, abs_le]; constructor <;> linarith
    rw [← boxInfDist_eq_zero_iff_mem P.isClosed P.nonempty, h_eq X,
      boxInfDist_eq_zero_iff_mem Q.isClosed Q.nonempty]
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (continuous_pi fun m ↦
    Continuous.subtype_mk (continuous_boxInfDist _) _)) ?_⟩, hΦ_inj⟩
  let tΦ : TopologicalSpace Pyramid := TopologicalSpace.induced cubeEval inferInstance
  rw [← @continuous_id_iff_le Pyramid tΦ instTopologicalSpace,
    @continuous_weakTop_iff Pyramid tΦ id]
  intro X; rw [@continuous_iff_continuousAt _ _ tΦ _]; intro P₀
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := hd_dense.exists_dist_lt X (by positivity : (0 : ℝ) < ε / 3)
  have hcont_m : Continuous[tΦ, inferInstance] fun P ↦
      boxInfDist (TopologicalSpace.denseSeq MMClass m) (P : Set MMClass) :=
    (continuous_subtypeVal : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)).comp
      ((continuous_apply m).comp
        (@continuous_induced_dom Pyramid (ℕ → Set.Icc (0 : ℝ) 1) cubeEval Pi.topologicalSpace))
  filter_upwards [(Metric.tendsto_nhds.mp (hcont_m.continuousAt (x := P₀)))
    (ε / 3) (by positivity)] with P hP
  change |boxInfDist X ↑P - boxInfDist X ↑P₀| < ε; rw [Real.dist_eq, abs_lt] at hP; rw [abs_lt]
  have h1 := abs_lt.mp ((abs_boxInfDist_sub_le X _ (P : Set MMClass)).trans_lt hm)
  have h2 := abs_lt.mp ((abs_boxInfDist_sub_le X _ (P₀ : Set MMClass)).trans_lt hm)
  exact ⟨by linarith, by linarith⟩

private lemma isEmbedding_cubeEval_top : Topology.IsClosedEmbedding cubeEval := by
  refine ⟨isEmbedding_cubeEval, IsSeqClosed.isClosed fun {f y₀} hf htend ↦ ?_⟩
  choose P hP using hf
  obtain ⟨φ, A, hφ_mono, hPK⟩ :=
    open PaperLib.TopologicalSpace.Closeds in
    exists_isPainleveKuratowskiLimit_subseq_of_secondCountableTopology
      (fun n ↦ (P n).toCloseds.toCloseds)
  obtain ⟨P₀, hP₀_eq⟩ := exists_directed_of_isPainleveKuratowskiLimit hPK
  have hPK' := (SetLike.ext' hP₀_eq.symm : A = P₀.toCloseds.toCloseds) ▸ hPK
  exact ⟨P₀, tendsto_nhds_unique ((isEmbedding_cubeEval.continuous.tendsto P₀).comp
      (tendsto_weakTop_iff_isWeakLimit.mpr (isWeakLimit_of_isPainleveKuratowskiLimit hPK')))
    ((htend.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hP (φ k)).symm)⟩

/-- `Pyramid` is metrizable in the weak topology. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace Pyramid :=
  isEmbedding_cubeEval.metrizableSpace

/-- `Pyramid` is Hausdorff in the weak topology. -/
instance instT2Space : T2Space Pyramid := inferInstance

/-- `Pyramid` is second countable in the weak topology. -/
instance instSecondCountableTopology : SecondCountableTopology Pyramid :=
  isEmbedding_cubeEval.secondCountableTopology

/-- `Pyramid` is compact in the weak topology. -/
instance instCompactSpace : CompactSpace Pyramid :=
  isEmbedding_cubeEval_top.compactSpace

/-- Associated pyramids form a dense subset of `Pyramid` in the weak topology
(Shioya Lemma 7.14). -/
theorem denseRange_associated : DenseRange Pyramid.associated := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro P₀
  let S₀ := (P₀ : Set MMClass); have : Nonempty S₀ := P₀.nonempty.to_subtype
  let y := TopologicalSpace.denseSeq S₀; have hy_dense := TopologicalSpace.denseRange_denseSeq S₀
  let Zs : ℕ → S₀ := Nat.rec (y 0) fun n prev ↦
    let h := P₀.directed prev.property (y (n + 1)).property; ⟨h.choose, h.choose_spec.1⟩
  have hZs_le {m n : ℕ} (hmn : m ≤ n) : (Zs m).val ≤ (Zs n).val := by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (P₀.directed (Zs k).property (y (k +
        1)).property).choose_spec.2.1
  have hy_le : ∀ n : ℕ, (y n).val ≤ (Zs n).val
    | 0 => le_rfl
    | m + 1 => (P₀.directed (Zs m).property (y (m + 1)).property).choose_spec.2.2
  have htend : Tendsto (fun n ↦ associated (Zs n).val) atTop (𝓝 P₀) := by
    rw [tendsto_weakTop_iff_isWeakLimit]
    refine ⟨fun X hX ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun X hX ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hy_dense.exists_dist_lt ⟨X, hX⟩ hε; refine ⟨k, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg]
      exact (boxInfDist_le_dist_of_mem (mem_associated_iff.mpr ((hy_le k).trans (hZs_le hn))))
        |>.trans_lt (by simpa [Subtype.dist_eq, dist_comm] using hk)
    · refine ((P₀.isClosed.notMem_iff_infDist_pos P₀.nonempty).mp hX).trans_le (le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_le atTop fun n ↦
          boxInfDist_le_one_of_point_mem (associated _).point_mem)
        (Eventually.of_forall fun n ↦ Metric.infDist_le_infDist_of_subset
          (fun _ hW ↦ P₀.downward (Zs n).property (mem_associated_iff.mp hW))
              (associated _).nonempty))
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨(Zs n).val, rfl⟩)

end Pyramid

end MetricMeasure

end
