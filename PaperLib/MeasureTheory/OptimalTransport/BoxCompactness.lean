module

public import PaperLib.MeasureTheory.OptimalTransport.BoxOrder
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Box–Prokhorov Comparison, Separability, and Compactness on `MMClass`

Topological and compactness foundations for Gromov's Box metric $\Box$ on `MetricMeasure.MMClass`:
the Box–Prokhorov inequality $\Box(\mu, \nu) \le 2\,d_{\mathrm{LP}}(\mu, \nu)$, weak-to-Box
continuity of `MetricMeasure.MMClass.ofProbMeasure`, finiteness/cardinality/diameter invariants,
density of finite spaces, separability and second countability of `MMClass`, and compactness of
$\mathcal{X}(N, D)$ and cube classes $\mathscr{C}_{m, D}$.

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MetricMeasure

/-! ### Part 1: Box–Prokhorov Comparison and Weak-to-Box Continuity -/

private lemma abs_dist_sub_dist_le {Z : Type*} [PseudoMetricSpace Z]
    {x₁ x₂ y₁ y₂ : Z} {r : ℝ} (h₁ : dist x₁ y₁ ≤ r) (h₂ : dist x₂ y₂ ≤ r) :
    |dist x₁ x₂ - dist y₁ y₂| ≤ 2 * r := by
  have t₁ := dist_triangle4 x₁ y₁ y₂ x₂; have t₂ := dist_triangle4 y₁ x₁ x₂ y₂
  rw [dist_comm y₁ x₁] at t₂; rw [dist_comm y₂ x₂] at t₁
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma boxEDist_le_of_isometry_coupling {A B : FullProbMMSpace} {Y₁ Y₂ : Type}
    [MetricSpace Y₁] [MeasurableSpace Y₁] [BorelSpace Y₁]
    [MetricSpace Y₂] [MeasurableSpace Y₂] [SecondCountableTopology Y₂] [BorelSpace Y₂]
    {ν₁ : Measure Y₁} {ν₂ : Measure Y₂} {f : A.carrier → Y₁} {g : B.carrier → Y₂}
    (hf_iso : Isometry f) (hf_mp : MeasurePreserving f A.space.reference ν₁)
    (hg_iso : Isometry g) (hg_mp : MeasurePreserving g B.space.reference ν₂)
    {π : Measure (Y₁ × Y₂)} (hπ : TauCeti.IsCoupling π ν₁ ν₂)
    {T : Set (Y₁ × Y₂)} (hT : IsClosed T) {ε δ : ℝ≥0∞} (hδ : δ < 1) (hcompl : π Tᶜ ≤ δ)
    (hdist : ∀ p ∈ T, ∀ q ∈ T, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ ε) :
    boxEDist A B ≤ max ε δ := by
  have hf_cl := hf_iso.isClosedEmbedding; have hg_cl := hg_iso.isClosedEmbedding
  have hF_emb : MeasurableEmbedding (Prod.map f g) := (hf_cl.prodMap hg_cl).measurableEmbedding
  let π'₀ : Measure (A.carrier × B.carrier) := π.comap (Prod.map f g)
  have hnull_g : π (Set.univ ×ˢ Set.range g)ᶜ = 0 := by
    simp [Set.compl_prod_eq_union, hπ.measure_univ_prod hg_cl.isClosed_range.measurableSet.compl,
      ← hg_mp.map_eq, Measure.map_apply hg_cl.continuous.measurable
        hg_cl.isClosed_range.measurableSet.compl]
  have hnull_f : π (Set.range f ×ˢ Set.univ)ᶜ = 0 := by
    simp [Set.compl_prod_eq_union, hπ.measure_prod_univ hf_cl.isClosed_range.measurableSet.compl,
      ← hf_mp.map_eq, Measure.map_apply hf_cl.continuous.measurable
        hf_cl.isClosed_range.measurableSet.compl]
  have hfst : π'₀.fst = A.space.reference := by
    ext s hs; have himg := hf_cl.measurableEmbedding.measurableSet_image.mpr hs
    rw [Measure.fst_apply hs, hF_emb.comap_apply, show Prod.fst ⁻¹' s = s ×ˢ Set.univ from
      by ext; simp, Set.prodMap_image_prod, Set.image_univ, show (f '' s) ×ˢ Set.range g =
      ((f '' s) ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.range g) by ext ⟨_, _⟩; simp,
      measure_inter_conull hnull_g, hπ.measure_prod_univ himg, ← hf_mp.map_eq,
      Measure.map_apply hf_cl.continuous.measurable himg, hf_iso.injective.preimage_image s]
  have hsnd : π'₀.snd = B.space.reference := by
    ext t ht; have himg := hg_cl.measurableEmbedding.measurableSet_image.mpr ht
    rw [Measure.snd_apply ht, hF_emb.comap_apply, show Prod.snd ⁻¹' t = Set.univ ×ˢ t from
      by ext; simp, Set.prodMap_image_prod, Set.image_univ, show Set.range f ×ˢ (g '' t) =
      (Set.univ ×ˢ (g '' t)) ∩ (Set.range f ×ˢ Set.univ) by ext ⟨_, _⟩; simp [and_comm],
      measure_inter_conull hnull_f, hπ.measure_univ_prod himg, ← hg_mp.map_eq,
      Measure.map_apply hg_cl.continuous.measurable himg, hg_iso.injective.preimage_image t]
  have hprob : IsProbabilityMeasure π'₀ := ⟨by rw [← Measure.fst_univ, hfst, measure_univ]⟩
  let S := (Prod.map f g) ⁻¹' T
  have hS_cl : IsClosed S := hT.preimage (hf_cl.continuous.prodMap hg_cl.continuous)
  have hS_compl : π'₀ Sᶜ ≤ δ := by
    rw [← Set.preimage_compl, hF_emb.comap_apply]
    exact (measure_mono (Set.image_preimage_subset (Prod.map f g) Tᶜ)).trans hcompl
  have hS_ne : S ≠ ∅ := fun h ↦
    hδ.not_ge (by simpa [h, measure_univ] using hS_compl : (1 : ℝ≥0∞) ≤ δ)
  have hS_dist : setDistortion S ≤ ε := by
    simp only [setDistortion_def, hS_ne, ↓reduceIte, iSup_le_iff]
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
    rw [← hf_iso.dist_eq a₁ a₂, ← hg_iso.dist_eq b₁ b₂]; exact hdist (f a₁, g b₁) h₁ (f a₂, g b₂) h₂
  exact (boxEDist_le_of_isClosed ⟨⟨π'₀, hprob⟩, ⟨hfst, hsnd⟩⟩ hS_cl).trans
    (max_le_max hS_dist (by rwa [← prob_compl_eq_one_sub hS_cl.measurableSet]))

/-- **Box–Prokhorov inequality** (extended version): on any Polish metric space `Y`, the Box
distance between the support restrictions of two Borel probability measures is at most twice their
Lévy–Prokhorov distance. -/
theorem boxEDist_ofProbMeasure_le_two_mul_levyProkhorovEDist {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (μ ν : ProbabilityMeasure Y) :
    boxEDist (FullProbMMSpace.ofProbMeasure μ) (FullProbMMSpace.ofProbMeasure ν) ≤
      2 * MeasureTheory.levyProkhorovEDist (μ : Measure Y) (ν : Measure Y) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set L := MeasureTheory.levyProkhorovEDist (μ : Measure Y) (ν : Measure Y)
  by_cases h1 : 1 ≤ 2 * L + ε
  · exact (boxEDist_le_one _ _).trans h1
  have h2δ : 2 * (L + (ε : ℝ≥0∞) / 2) = 2 * L + ε := by
    rw [mul_add, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  set δ : ℝ≥0∞ := L + (ε : ℝ≥0∞) / 2
  have hδ_lt : δ < 1 :=
    (show δ ≤ 2 * δ by rw [two_mul]; exact le_self_add).trans_lt (h2δ.symm ▸ not_le.mp h1)
  have hδ_top : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ_lt.le
  obtain ⟨π, hπ, hkf⟩ := MeasureTheory.exists_isCoupling_kyFanEDist_le_of_levyProkhorovEDist_lt
    (ENNReal.lt_add_right (MeasureTheory.levyProkhorovEDist_ne_top (μ : Measure Y) ν)
      (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') ENNReal.ofNat_ne_top).ne') hδ_top
  let T : Set (Y × Y) := {z | dist z.1 z.2 ≤ δ.toReal}
  have hcompl : π Tᶜ ≤ δ := (show Tᶜ = {z : Y × Y | δ < edist z.1 z.2} by
    ext z; simp only [T, mem_compl_iff, mem_ofPred_eq, not_le, edist_dist,
      ← ENNReal.ofReal_le_iff_le_toReal hδ_top]) ▸ MeasureTheory.kyFanEDist_le_iff.mp hkf
  refine (boxEDist_le_of_isometry_coupling (FullProbMMSpace.ofProbMeasureInclusion_isometry μ)
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving μ)
    (FullProbMMSpace.ofProbMeasureInclusion_isometry ν)
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν)
    hπ (isClosed_le continuous_dist continuous_const) hδ_lt hcompl fun p hp q hq ↦ ?_).trans_eq
    ((max_eq_left (by rw [two_mul]; exact le_self_add)).trans h2δ)
  exact (ENNReal.ofReal_le_ofReal (abs_dist_sub_dist_le hp hq)).trans_eq
    (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hδ_top])

/-- **Box–Prokhorov inequality** (real-valued version). -/
theorem boxDist_ofProbMeasure_le_two_mul_levyProkhorovDist {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (μ ν : ProbabilityMeasure Y) :
    boxDist (FullProbMMSpace.ofProbMeasure μ) (FullProbMMSpace.ofProbMeasure ν) ≤
      2 * MeasureTheory.levyProkhorovDist (μ : Measure Y) (ν : Measure Y) := by
  have htop : 2 * MeasureTheory.levyProkhorovEDist (μ : Measure Y) ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (MeasureTheory.levyProkhorovEDist_ne_top _ _)
  simpa [boxDist_def, MeasureTheory.levyProkhorovDist, ENNReal.toReal_mul] using
    ENNReal.toReal_mono htop (boxEDist_ofProbMeasure_le_two_mul_levyProkhorovEDist μ ν)

namespace MMClass

/-- Pushing Borel probability measures on a Polish metric space `Y` into $\mathcal{X}$ is
continuous with respect to weak convergence of probability measures and the Box metric. -/
theorem continuous_ofProbMeasure {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] :
    Continuous (ofProbMeasure : ProbabilityMeasure Y → MMClass) := by
  have hf_lip : LipschitzWith 2 (fun μ : MeasureTheory.LevyProkhorov (ProbabilityMeasure Y) ↦
      ofProbMeasure μ.toMeasure) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro μ ν
    simpa [dist_def, ofProbMeasure_def, MeasureTheory.LevyProkhorov.dist_probabilityMeasure_def]
      using boxDist_ofProbMeasure_le_two_mul_levyProkhorovDist μ.toMeasure ν.toMeasure
  exact hf_lip.continuous.comp
    (MeasureTheory.LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := Y))

/-- Weak convergence of probability measures on a Polish metric space `Y` implies Box convergence
of their isomorphism classes in $\mathcal{X}$. -/
theorem tendsto_ofProbMeasure_of_tendsto_probabilityMeasure {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (h : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i ↦ ofProbMeasure (νs i)) l (𝓝 (ofProbMeasure ν)) :=
  (continuous_ofProbMeasure.tendsto ν).comp h

end MMClass

/-! ### Part 2: Finite Spaces, Invariants, Density, and Separability -/

namespace FullProbMMSpace

/-- A full-support probability mm-space is finite if its carrier type is finite. -/
@[expose] def IsFinite (X : FullProbMMSpace) : Prop := Finite X.carrier

theorem isFinite_def (X : FullProbMMSpace) : X.IsFinite ↔ Finite X.carrier := Iff.rfl

theorem isFinite_eq_of_mmIso {X Y : FullProbMMSpace} (h : MMIso X Y) :
    X.IsFinite = Y.IsFinite := propext (Equiv.finite_iff h.some.toEquiv)

/-- Cardinality of the full topological support of `X`. -/
@[expose] def supportCard (X : FullProbMMSpace) : ℕ := Nat.card X.carrier

theorem supportCard_def (X : FullProbMMSpace) : X.supportCard = Nat.card X.carrier := rfl

theorem supportCard_eq_of_mmIso {X Y : FullProbMMSpace} (h : MMIso X Y) :
    X.supportCard = Y.supportCard := Nat.card_congr h.some.toEquiv

/-- Diameter of the full topological support of `X`. -/
@[expose] def diam (X : FullProbMMSpace) : ℝ := Metric.diam (Set.univ : Set X.carrier)

theorem diam_def (X : FullProbMMSpace) : X.diam = Metric.diam (Set.univ : Set X.carrier) := rfl

theorem diam_eq_of_mmIso {X Y : FullProbMMSpace} (h : MMIso X Y) : X.diam = Y.diam := by
  have he_surj : Function.Surjective h.some := h.some.bijective.2
  rw [diam_def, diam_def, ← he_surj.range_eq, h.some.isometry.diam_range]

end FullProbMMSpace

namespace MMClass

/-- Finiteness of the full topological support lifted to $\mathcal{X}$. -/
@[expose] def IsFinite : MMClass → Prop :=
  Quotient.lift FullProbMMSpace.IsFinite fun _ _ h ↦ FullProbMMSpace.isFinite_eq_of_mmIso h

theorem isFinite_def (X : MMClass) : X.IsFinite = Quotient.lift FullProbMMSpace.IsFinite
    (fun _ _ h ↦ FullProbMMSpace.isFinite_eq_of_mmIso h) X := rfl

@[simp] theorem isFinite_mk (A : FullProbMMSpace) : (mk A).IsFinite ↔ A.IsFinite := Iff.rfl

/-- Support cardinality lifted to $\mathcal{X}$. -/
@[expose] def supportCard : MMClass → ℕ :=
  Quotient.lift FullProbMMSpace.supportCard fun _ _ h ↦ FullProbMMSpace.supportCard_eq_of_mmIso h

theorem supportCard_def (X : MMClass) : X.supportCard = Quotient.lift FullProbMMSpace.supportCard
    (fun _ _ h ↦ FullProbMMSpace.supportCard_eq_of_mmIso h) X := rfl

@[simp] theorem supportCard_mk (A : FullProbMMSpace) : (mk A).supportCard = A.supportCard := rfl

theorem one_le_supportCard_of_isFinite {X : MMClass} (hX : X.IsFinite) : 1 ≤ X.supportCard := by
  induction X using MMClass.ind with | _ A => have : Finite A.carrier := hX; exact Nat.card_pos

/-- Diameter lifted to $\mathcal{X}$. -/
@[expose] def diam : MMClass → ℝ :=
  Quotient.lift FullProbMMSpace.diam fun _ _ h ↦ FullProbMMSpace.diam_eq_of_mmIso h

theorem diam_def (X : MMClass) : X.diam = Quotient.lift FullProbMMSpace.diam
    (fun _ _ h ↦ FullProbMMSpace.diam_eq_of_mmIso h) X := rfl

@[simp] theorem diam_mk (A : FullProbMMSpace) : (mk A).diam = A.diam := rfl

theorem diam_nonneg (X : MMClass) : 0 ≤ X.diam := by
  induction X using MMClass.ind with | _ A => exact Metric.diam_nonneg

theorem dist_le_diam_of_isFinite {A : FullProbMMSpace} (hA : A.IsFinite) (x y : A.carrier) :
    dist x y ≤ (mk A).diam := by
  have : Finite A.carrier := hA
  exact Metric.dist_le_diam_of_mem (Set.toFinite (Set.univ : Set A.carrier)).isBounded
    (Set.mem_univ x) (Set.mem_univ y)

theorem one_le_supportCard_add_diam_of_isFinite {X : MMClass} (hX : X.IsFinite) :
    1 ≤ (X.supportCard : ℝ) + X.diam := by
  have hcard : (1 : ℝ) ≤ X.supportCard := by exact_mod_cast one_le_supportCard_of_isFinite hX
  linarith [diam_nonneg X]

private lemma ofProbMeasure_eq_mk_of_map_isometry {A : FullProbMMSpace} {Y : Type}
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] {g : A.carrier → Y} (hg_iso : Isometry g)
    (ν : ProbabilityMeasure Y) (hν : (ν : Measure Y) = A.space.reference.map g) :
    ofProbMeasure ν = mk A := by
  rw [ofProbMeasure_def, eq_comm, mk_eq_iff, ← boxEDist_eq_zero_iff, ← nonpos_iff_eq_zero]
  let T : Set (A.carrier × Y) := {p | p.2 = g p.1}
  have hT_cl : IsClosed T := isClosed_eq continuous_snd (hg_iso.continuous.comp continuous_fst)
  have hcompl : (A.space.reference.map fun a ↦ (a, g a)) Tᶜ ≤ 0 := by
    rw [Measure.map_apply (measurable_id'.prodMk hg_iso.continuous.measurable)
      hT_cl.measurableSet.compl, show (fun a ↦ (a, g a)) ⁻¹' Tᶜ = ∅ from by ext a; simp [T],
      measure_empty]
  exact (boxEDist_le_of_isometry_coupling isometry_id (MeasurePreserving.id _)
    (FullProbMMSpace.ofProbMeasureInclusion_isometry ν)
    (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν)
    (TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id _)
      ⟨hg_iso.continuous.measurable, hν.symm⟩)
    hT_cl zero_lt_one hcompl fun p (hp : p.2 = g p.1) q (hq : q.2 = g q.1) ↦ by
      simp [hp, hq, hg_iso.dist_eq]).trans_eq (max_self 0)

private lemma ofProbMeasure_dirac_eq_point {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (y : Y) :
    ofProbMeasure (⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure Y) =
      point :=
  le_antisymm (FullProbMMSpace.exists_map_ofProbMeasure_of_eq
    (FullProbMMSpace.ofProbMeasure ⟨Measure.dirac (0 : ℝ), inferInstance⟩)
    (LipschitzWith.const' y) ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩
    (by rw [Measure.map_const, measure_univ, one_smul]; rfl)) (point_le _)

private lemma exists_inj_of_support_subset_range {Y ι : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y)
    (κ : ι → Y) (hsupp : (ν : Measure Y).support ⊆ Set.range κ) :
    ∃ ψ : (FullProbMMSpace.ofProbMeasure ν).carrier → ι,
      Function.Injective ψ ∧ ∀ x, FullProbMMSpace.ofProbMeasureInclusion ν x = κ (ψ x) := by
  have hm : ∀ x, FullProbMMSpace.ofProbMeasureInclusion ν x ∈ Set.range κ := fun x ↦
    hsupp (by rw [← FullProbMMSpace.range_ofProbMeasureInclusion ν]; exact ⟨x, rfl⟩)
  exact ⟨fun x ↦ (hm x).choose, fun _ _ h ↦ (FullProbMMSpace.ofProbMeasureInclusion_isometry
    ν).injective ((hm _).choose_spec.symm.trans ((congrArg κ h).trans (hm _).choose_spec)),
    fun x ↦ (hm x).choose_spec.symm⟩

/-- Finite full-support probability mm-spaces are Box-dense in $\mathcal{X}$. -/
theorem dense_isFinite : Dense {X : MMClass | X.IsFinite} := by
  classical
  rw [Metric.dense_iff]; intro X r hr
  induction X using MMClass.ind with | _ A =>
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  let μ := A.space.reference
  obtain ⟨K, -, hK_comp, hK_lt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (measure_ne_top μ Set.univ) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hK_compl : μ Kᶜ < ENNReal.ofReal δ := by
    rw [prob_compl_eq_one_sub hK_comp.measurableSet]
    exact ENNReal.sub_lt_of_lt_add prob_le_one (by simpa [measure_univ, add_comm] using hK_lt)
  obtain ⟨t, hK_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : A.carrier ↦ Metric.ball x (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ_pos)⟩
  let t' := insert (Classical.arbitrary A.carrier) t
  have hm_pos : 0 < t'.card := Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
  let c : Fin t'.card → A.carrier := fun i ↦ (t'.equivFin.symm i).val
  let b : A.carrier → Fin t'.card → Bool :=
    fun x j ↦ if x ∈ Metric.ball (c j) (δ / 2) then true else false
  let pick : (Fin t'.card → Bool) → Fin t'.card := fun v ↦
    if h : (Finset.univ.filter fun j ↦ v j = true).Nonempty
    then (Finset.univ.filter fun j ↦ v j = true).min' h else ⟨0, hm_pos⟩
  let f : A.carrier → A.carrier := fun x ↦ c (pick (b x))
  have hf_meas : Measurable f := (measurable_of_finite (c ∘ pick)).comp (measurable_pi_iff.mpr
    fun _ ↦ measurable_const.ite Metric.isOpen_ball.measurableSet measurable_const)
  let ν : ProbabilityMeasure A.carrier := ⟨μ.map f, ⟨by
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  let B := FullProbMMSpace.ofProbMeasure ν
  have hB_fin : (mk B).IsFinite := by
    have hsupp : (ν : Measure A.carrier).support ⊆ Set.range c := by
      refine Measure.support_subset_of_isClosed (Set.finite_range c).isClosed (mem_ae_iff.mpr ?_)
      rw [show (ν : Measure A.carrier) = μ.map f from rfl,
        Measure.map_apply hf_meas (Set.finite_range c).isClosed.measurableSet.compl,
        show f ⁻¹' (Set.range c)ᶜ = ∅ from by ext x; simp [f], measure_empty]
    obtain ⟨ψ, hψ, _⟩ := exists_inj_of_support_subset_range ν c hsupp
    exact Finite.of_injective ψ hψ
  let T : Set (A.carrier × A.carrier) := {p | dist p.1 p.2 ≤ δ / 2}
  have hT_cl : IsClosed T := isClosed_le continuous_dist continuous_const
  have hcompl : (μ.map fun x ↦ (x, f x)) Tᶜ ≤ ENNReal.ofReal δ := by
    have hK_sub : K ⊆ (fun x ↦ (x, f x)) ⁻¹' T := fun x hxK ↦ by
      obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hK_cov hxK)
      have hne : (Finset.univ.filter fun j ↦ b x j = true).Nonempty :=
        ⟨t'.equivFin ⟨y, Finset.mem_insert_of_mem hyt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [b, c] using hxy⟩⟩
      have hmem : pick (b x) ∈ Finset.univ.filter fun j ↦ b x j = true := by
        dsimp [pick]; split_ifs; exact Finset.min'_mem _ _
      exact (show dist x (c (pick (b x))) < δ / 2 by
        simpa [b] using (Finset.mem_filter.mp hmem).2).le
    rw [Measure.map_apply (measurable_id'.prodMk hf_meas) hT_cl.measurableSet.compl]
    exact (measure_mono (Set.compl_subset_compl.mpr hK_sub)).trans hK_compl.le
  refine ⟨mk B, ?_, hB_fin⟩
  rw [Metric.mem_ball, dist_comm, dist_mk, MetricMeasure.boxDist_def]
  have hed : MetricMeasure.boxEDist A B ≤ ENNReal.ofReal δ :=
    (boxEDist_le_of_isometry_coupling isometry_id (MeasurePreserving.id _)
      (FullProbMMSpace.ofProbMeasureInclusion_isometry ν)
      (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν)
      (TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id _) ⟨hf_meas, rfl⟩)
      hT_cl (ENNReal.ofReal_lt_one.mpr ((min_le_right _ _).trans_lt (by norm_num))) hcompl
      fun p hp q hq ↦ ENNReal.ofReal_le_ofReal
        ((abs_dist_sub_dist_le hp hq).trans_eq (mul_div_cancel₀ δ two_ne_zero))).trans_eq
      (max_self _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_lt
    ((ENNReal.toReal_ofReal hδ_pos.le).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))

private lemma dist_kuratowski {n : ℕ} (d : Fin n → Fin n → ℝ)
    (hd_nn : ∀ i j, 0 ≤ d i j) (hd_self : ∀ i, d i i = 0)
    (hd_symm : ∀ i j, d i j = d j i) (hd_tri : ∀ i j k, d i k ≤ d i j + d j k)
    (i j : Fin n) : dist (fun k ↦ d i k) (fun k ↦ d j k) = d i j :=
  le_antisymm ((dist_pi_le_iff (hd_nn i j)).mpr fun k ↦ Real.dist_eq _ _ ▸ abs_sub_le_iff.mpr
      ⟨by linarith [hd_tri i j k], by linarith [hd_tri j i k, hd_symm j i]⟩)
    ((by rw [hd_self j, Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn i j)] :
      d i j = dist (d i j) (d j j)).trans_le (dist_le_pi_dist _ _ j))

private lemma dist_kuratowski_icc {n : ℕ} {D : ℝ} (d : Fin n → Fin n → Set.Icc (0 : ℝ) D)
    (hd_self : ∀ i, (d i i : ℝ) = 0) (hd_symm : ∀ i j, (d i j : ℝ) = (d j i : ℝ))
    (hd_tri : ∀ i j k, (d i k : ℝ) ≤ (d i j : ℝ) + (d j k : ℝ)) (i j : Fin n) :
    dist (fun k ↦ d i k) (fun k ↦ d j k) = (d i j : ℝ) :=
  le_antisymm ((dist_pi_le_iff (d i j).property.1).mpr fun k ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [hd_tri i j k], by linarith [hd_tri j i k, hd_symm j i]⟩)
    ((by rw [Subtype.dist_eq (d i j) (d j j), hd_self j, Real.dist_eq, sub_zero,
      abs_of_nonneg (d i j).property.1] : (d i j : ℝ) = dist (d i j) (d j j)).trans_le
        (dist_le_pi_dist _ _ j))

private lemma isProbabilityMeasure_sum_dirac {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : ι → Y) :
    IsProbabilityMeasure (Measure.sum fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (x i)) := ⟨by
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [smul_apply, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum]⟩

private lemma reference_eq_sum_dirac {A : FullProbMMSpace} {m : ℕ} (e : A.carrier ≃ Fin m) :
    A.space.reference =
      Measure.sum fun i : Fin m ↦ A.space.reference {e.symm i} • Measure.dirac (e.symm i) := by
  classical
  ext s hs; rw [Measure.sum_apply _ hs, tsum_fintype]
  have hterm : ∀ i : Fin m, (A.space.reference {e.symm i} • Measure.dirac (e.symm i)) s =
      if e.symm i ∈ s then A.space.reference {e.symm i} else 0 := fun i ↦ by
    by_cases hi : e.symm i ∈ s <;> simp [smul_apply, Measure.dirac_apply' _ hs, hi]
  simp_rw [hterm, ← Finset.sum_filter]
  rw [← measure_biUnion_finset _ (fun i _ ↦ measurableSet_singleton _)]
  · congr 1; ext a
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun ha ↦ ⟨e a, by simpa using ha, (e.symm_apply_apply a).symm⟩,
      fun ⟨i, hi, hai⟩ ↦ hai ▸ hi⟩
  · intro i _ j _ hij; simp [Function.onFun, e.symm.injective.ne hij]

private lemma sum_toReal_singleton_eq_one {A : FullProbMMSpace} {m : ℕ} (e : A.carrier ≃ Fin m) :
    ∑ i : Fin m, (A.space.reference {e.symm i}).toReal = 1 := by
  have href := congrArg (fun μ : Measure A.carrier ↦ (μ Set.univ).toReal)
    (reference_eq_sum_dirac e)
  rw [measure_univ, ENNReal.toReal_one, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ by simp [measure_ne_top])] at href
  simpa using href.symm

private lemma fst_smul_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (a : α) (b : β) :
    (c • Measure.dirac (a, b)).fst = c • Measure.dirac a := by
  ext s hs; by_cases ha : a ∈ s <;> simp [Measure.fst_apply hs, smul_apply,
    Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs, ha]

private lemma snd_smul_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (a : α) (b : β) :
    (c • Measure.dirac (a, b)).snd = c • Measure.dirac b := by
  ext t ht; by_cases hb : b ∈ t <;> simp [Measure.snd_apply ht, smul_apply,
    Measure.dirac_apply' _ (ht.preimage measurable_snd), Measure.dirac_apply' _ ht, hb]

/-- $\mathcal{X}$ is separable with respect to the Box metric. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace MMClass := by
  let P := Σ m : ℕ, {p : (Fin (m + 1) → Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ) //
    (∀ i, p.1 i i = 0) ∧ (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i j, p.1 i j = p.1 j i) ∧
    (∀ i j k, p.1 i k ≤ p.1 i j + p.1 j k) ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.2 i = 1)}
  let F : P → MMClass := fun ⟨m, ⟨⟨d, w⟩, _, _, _, _, hw_nn, hw_sum⟩⟩ ↦
    ofProbMeasure ⟨Measure.sum fun i ↦ ENNReal.ofReal (w i : ℝ) • Measure.dirac fun k ↦ (d i k : ℝ),
      isProbabilityMeasure_sum_dirac (fun i ↦ (w i : ℝ))
        (fun i ↦ Rat.cast_nonneg.mpr (hw_nn i)) (by exact_mod_cast hw_sum) _⟩
  refine ⟨Set.range F, Set.countable_range F, ?_⟩
  rw [Metric.dense_iff]; intro X r hr
  obtain ⟨Y, hYX, hY_fin⟩ := Metric.dense_iff.mp dense_isFinite X (r / 2) (half_pos hr)
  induction Y using MMClass.ind with | _ A =>
  have hA_fin : Finite A.carrier := hY_fin
  let m := Nat.card A.carrier - 1
  let φ : A.carrier ≃ Fin (m + 1) :=
    Finite.equivFinOfCardEq (Nat.sub_add_cancel Nat.card_pos).symm
  let x := φ.symm; let δ : ℝ := min (r / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((m + 1 : ℝ) / δ)
  let M := N + 1; have hM_pos : (0 : ℝ) < M := by positivity
  have hm_div_M : ((m : ℝ) + 1) / M < δ := (div_lt_iff₀ hM_pos).mpr (((div_lt_iff₀ hδ_pos).mp
    (hN.trans (by exact_mod_cast Nat.lt_succ_self N))).trans_eq (mul_comm _ _))
  have h1M : (1 : ℝ) / M < δ :=
    (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ m + 1) hM_pos.le).trans_lt hm_div_M
  let d : Fin (m + 1) → Fin (m + 1) → ℚ :=
    fun i j ↦ (Nat.ceil ((M : ℝ) * dist (x i) (x j)) : ℚ) / M
  have hd_tri : ∀ i j k, d i k ≤ d i j + d j k := fun i j k ↦ by
    dsimp only [d]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.ceil_le.mpr (by
      push_cast; have := mul_le_mul_of_nonneg_left (dist_triangle (x i) (x j) (x k)) hM_pos.le
      linarith [Nat.le_ceil ((M : ℝ) * dist (x i) (x j)),
        Nat.le_ceil ((M : ℝ) * dist (x j) (x k))])
  have hd_diff : ∀ i j, |dist (x i) (x j) - (d i j : ℝ)| ≤ δ := fun i j ↦ by
    have hc : (d i j : ℝ) = (Nat.ceil ((M : ℝ) * dist (x i) (x j)) : ℝ) / M := by
      push_cast [d]; rfl
    have h1 : dist (x i) (x j) ≤ (d i j : ℝ) :=
      hc ▸ (le_div_iff₀ hM_pos).mpr ((Nat.le_ceil _).trans_eq' (mul_comm _ _))
    have h2 : (d i j : ℝ) < dist (x i) (x j) + 1 / M := hc ▸ (div_lt_iff₀ hM_pos).mpr
      ((Nat.ceil_lt_add_one (by positivity)).trans_eq (by field_simp [hM_pos.ne']))
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let p : Fin (m + 1) → ℝ := fun i ↦ (A.space.reference {x i}).toReal
  have hp_sum : ∑ i : Fin (m + 1), p i = 1 := sum_toReal_singleton_eq_one φ
  let w' : Fin (m + 1) → ℚ := fun i ↦ (Nat.floor ((M : ℝ) * p i) : ℚ) / M
  let Δ : ℚ := 1 - ∑ j : Fin (m + 1), w' j
  let w : Fin (m + 1) → ℚ := fun i ↦ w' i + if i = 0 then Δ else 0
  have hw'_le : ∀ i, (w' i : ℝ) ≤ p i := fun i ↦ by
    rw [show (w' i : ℝ) = (Nat.floor ((M : ℝ) * p i) : ℝ) / M by push_cast [w']; rfl]
    exact (div_le_iff₀ hM_pos).mpr ((Nat.floor_le (by positivity)).trans (by rw [mul_comm]))
  have hw'_lt : ∀ i, p i - (w' i : ℝ) < 1 / M := fun i ↦ by
    rw [show p i - (w' i : ℝ) = ((M : ℝ) * p i - (Nat.floor ((M : ℝ) * p i) : ℝ)) / M by
      push_cast [w']; field_simp [hM_pos.ne']]
    exact div_lt_div_of_pos_right (by linarith [Nat.lt_floor_add_one ((M : ℝ) * p i)]) hM_pos
  have hΔ_eq : (Δ : ℝ) = ∑ j : Fin (m + 1), (p j - (w' j : ℝ)) := by
    simp only [Δ, Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Finset.sum_sub_distrib, hp_sum]
  have hΔ_nn : 0 ≤ Δ :=
    Rat.cast_nonneg.mp (hΔ_eq ▸ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hw'_le j))
  have hΔ_lt : (Δ : ℝ) < δ :=
    ((hΔ_eq ▸ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hw'_lt j).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv])).trans hm_div_M
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    add_nonneg (by positivity) (by by_cases hi : i = 0 <;> simp [hi, hΔ_nn])
  have hw_sum : ∑ i : Fin (m + 1), w i = 1 := by simp [w, Finset.sum_add_distrib, Δ]
  let q : P := ⟨m, ⟨⟨d, w⟩, fun i ↦ by simp [d], fun i j ↦ by positivity,
    fun i j ↦ by simp [d, dist_comm], hd_tri, hw_nn, hw_sum⟩⟩
  let κ : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun i k ↦ (d i k : ℝ)
  let νμ := Measure.sum fun i ↦ ENNReal.ofReal (w i : ℝ) • Measure.dirac (κ i)
  let ν : ProbabilityMeasure (Fin (m + 1) → ℝ) := ⟨νμ, isProbabilityMeasure_sum_dirac
    (fun i ↦ (w i : ℝ)) (fun i ↦ Rat.cast_nonneg.mpr (hw_nn i)) (by exact_mod_cast hw_sum) κ⟩
  let π₀ : Measure (A.carrier × (Fin (m + 1) → ℝ)) :=
    Measure.sum (fun i ↦ ENNReal.ofReal (w' i : ℝ) • Measure.dirac (x i, κ i)) +
    Measure.sum (fun j ↦ ENNReal.ofReal (p j - (w' j : ℝ)) • Measure.dirac (x j, κ 0))
  have hfst : π₀.fst = A.space.reference := by
    rw [Measure.fst_add, Measure.fst_sum, Measure.fst_sum, reference_eq_sum_dirac φ]
    simp_rw [fst_smul_dirac, Measure.sum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (hw'_le i)),
      add_sub_cancel, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsnd : π₀.snd = νμ := by
    rw [Measure.snd_add, Measure.snd_sum, Measure.snd_sum]
    simp_rw [snd_smul_dirac, νμ, Measure.sum_fintype, ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hw'_le j)), ← hΔ_eq]
    rw [show ENNReal.ofReal (Δ : ℝ) • Measure.dirac (κ 0) = ∑ i : Fin (m + 1),
      if i = 0 then ENNReal.ofReal (Δ : ℝ) • Measure.dirac (κ 0) else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [show (w 0 : ℝ) = (w' 0 : ℝ) + (Δ : ℝ) by simp [w],
        ENNReal.ofReal_add (by positivity) (Rat.cast_nonneg.mpr hΔ_nn), add_smul]; simp
    · simp [w, hi]
  let T : Set (A.carrier × (Fin (m + 1) → ℝ)) := Set.range fun i : Fin (m + 1) ↦ (x i, κ i)
  have hT_cl : IsClosed T := (Set.finite_range _).isClosed
  have hcompl : π₀ Tᶜ ≤ ENNReal.ofReal δ := by
    rw [add_apply, Measure.sum_apply _ hT_cl.measurableSet.compl,
      Measure.sum_apply _ hT_cl.measurableSet.compl, tsum_fintype, tsum_fintype, Finset.sum_eq_zero
      fun i _ ↦ by simp [smul_apply, Measure.dirac_apply' _ hT_cl.measurableSet.compl,
        show (x i, κ i) ∈ T from ⟨i, rfl⟩], zero_add]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      ((by rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hw'_le j)), hΔ_eq] :
        (∑ j : Fin (m + 1), ENNReal.ofReal (p j - (w' j : ℝ))) =
          ENNReal.ofReal (Δ : ℝ)).trans_le (ENNReal.ofReal_le_ofReal hΔ_lt.le))
    simp only [smul_apply, smul_eq_mul]; exact mul_le_of_le_one_right (by positivity) prob_le_one
  have hdist : ∀ p₁ ∈ T, ∀ p₂ ∈ T,
      ENNReal.ofReal |dist p₁.1 p₂.1 - dist p₁.2 p₂.2| ≤ ENNReal.ofReal δ := by
    rintro p₁ ⟨i, rfl⟩ p₂ ⟨j, rfl⟩
    rw [dist_kuratowski (fun a b ↦ (d a b : ℝ)) (fun a b ↦ Rat.cast_nonneg.mpr (by positivity))
      (fun a ↦ by simp [d]) (fun a b ↦ by simp [d, dist_comm])
      (fun a b c ↦ by exact_mod_cast hd_tri a b c) i j]
    exact ENNReal.ofReal_le_ofReal (hd_diff i j)
  have hed : MetricMeasure.boxEDist A (FullProbMMSpace.ofProbMeasure ν) ≤ ENNReal.ofReal δ :=
    (boxEDist_le_of_isometry_coupling isometry_id (MeasurePreserving.id _)
      (FullProbMMSpace.ofProbMeasureInclusion_isometry ν)
      (FullProbMMSpace.ofProbMeasureInclusion_measurePreserving ν) ⟨hfst, hsnd⟩ hT_cl
      (ENNReal.ofReal_lt_one.mpr ((min_le_right _ _).trans_lt (by norm_num))) hcompl
      hdist).trans_eq (max_self _)
  refine ⟨F q, (dist_triangle (F q) (mk A) X).trans_lt ?_, q, rfl⟩
  have hFA : dist (ofProbMeasure ν) (mk A) < r / 2 := by
    rw [dist_comm, ofProbMeasure_def, dist_mk, MetricMeasure.boxDist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_lt ((ENNReal.toReal_ofReal
      hδ_pos.le).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  linarith [Metric.mem_ball.mp hYX]

/-- $\mathcal{X}$ is second countable with respect to the Box metric. -/
instance instSecondCountableTopology : SecondCountableTopology MMClass := inferInstance

/-! ### Part 3: Compactness of Bounded Finite Classes and Cube Measure Classes -/

/-- Bounded finite mm-classes $\mathcal{X}(N, D)$: classes admitting a representative on at most
`N` points with diameter at most `D`. -/
@[expose] def finiteBounded (N : ℕ) (D : ℝ) : Set MMClass :=
  {X | ∃ A : FullProbMMSpace, X = mk A ∧ Finite A.carrier ∧
    Nat.card A.carrier ≤ N ∧ ∀ x y : A.carrier, dist x y ≤ D}

theorem finiteBounded_def (N : ℕ) (D : ℝ) :
    finiteBounded N D = {X | ∃ A : FullProbMMSpace, X = mk A ∧ Finite A.carrier ∧
      Nat.card A.carrier ≤ N ∧ ∀ x y : A.carrier, dist x y ≤ D} := rfl

private lemma sum_fin_dite_zero {M : Type*} [AddCommMonoid M] {n N : ℕ} (hn : n ≤ N)
    (f : Fin n → M) :
    (∑ i : Fin N, if h : (i : ℕ) < n then f ⟨i, h⟩ else 0) = ∑ k : Fin n, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hn)))
    (fun i _ hi ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castLE,
        not_exists] at hi
      split_ifs with hlt <;> [exact (hi ⟨i, hlt⟩ rfl).elim; rfl]),
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hn h]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs with h <;> [rfl; exact (h k.isLt).elim]

/-- $\mathcal{X}(N, D)$ is compact in $(\mathcal{X}, \Box)$ for every `N : ℕ` and `D : ℝ`. -/
theorem isCompact_finiteBounded (N : ℕ) (D : ℝ) :
    IsCompact (finiteBounded N D) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · suffices finiteBounded 0 D = ∅ by rw [this]; exact isCompact_empty
    ext X; simp only [finiteBounded_def, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro A _ hfin _ _; have : 0 < Nat.card A.carrier := @Nat.card_pos A.carrier _ hfin; omega
  let K := Set.Icc (0 : ℝ) D; let I := Set.Icc (0 : ℝ) 1
  let Ambient := (Fin N × Fin N → K) × (Fin N → I)
  let Param : Set Ambient :=
    {p | (∀ i, (p.1 (i, i) : ℝ) = 0) ∧ (∀ i j, (p.1 (i, j) : ℝ) = (p.1 (j, i) : ℝ)) ∧
      (∀ i j k, (p.1 (i, k) : ℝ) ≤ (p.1 (i, j) : ℝ) + (p.1 (j, k) : ℝ)) ∧
      (∑ i : Fin N, (p.2 i : ℝ) = 1)}
  have hcont_d : ∀ i j, Continuous fun p : Ambient ↦ (p.1 (i, j) : ℝ) := fun i j ↦
    continuous_subtypeVal.comp ((continuous_apply (i, j)).comp continuous_fst)
  have hParam_closed : IsClosed Param := by
    simp only [Param, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_eq (hcont_d i i) continuous_const).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (hcont_d i j) (hcont_d j i)).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        isClosed_le (hcont_d i k) ((hcont_d i j).add (hcont_d j k))).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦
        continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)) continuous_const)))
  have hcomp_param : CompactSpace Param := isCompact_iff_compactSpace.mp hParam_closed.isCompact
  let Φ : Param → ProbabilityMeasure (Fin N → K) := fun p ↦
    ⟨Measure.sum fun i : Fin N ↦
        ENNReal.ofReal (p.val.2 i : ℝ) • Measure.dirac fun k ↦ p.val.1 (i, k),
      isProbabilityMeasure_sum_dirac (fun i ↦ (p.val.2 i : ℝ))
        (fun i ↦ (p.val.2 i).property.1) p.property.2.2.2 _⟩
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun p ↦ by
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hint : ∀ q : Param, (∫ ω, f ω ∂(Φ q : Measure (Fin N → K))) =
        ∑ i : Fin N, (q.val.2 i : ℝ) * f (fun k ↦ q.val.1 (i, k)) := fun q ↦ by
      let μq := Measure.sum fun i : Fin N ↦
        ENNReal.ofReal (q.val.2 i : ℝ) • Measure.dirac (fun k ↦ q.val.1 (i, k))
      have _ : IsFiniteMeasure μq :=
        show IsFiniteMeasure (Φ q : Measure (Fin N → K)) from inferInstance
      rw [show (Φ q : Measure (Fin N → K)) = μq from rfl, integral_sum_measure (f.integrable _),
        tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, integral_dirac, smul_eq_mul,
          ENNReal.toReal_ofReal (q.val.2 i).property.1]
    simp_rw [hint]
    exact (continuous_finsetSum _ fun i _ ↦ (continuous_subtypeVal.comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_subtypeVal))).mul (f.continuous.comp (continuous_pi fun k ↦
        (continuous_apply (i, k)).comp (continuous_fst.comp continuous_subtypeVal)))).tendsto p
  have h_eq : finiteBounded N D = Set.range (fun p : Param ↦ ofProbMeasure (Φ p)) := by
    ext X; constructor
    · rintro ⟨A, rfl, hA_fin, hA_card, hA_diam⟩
      let n := Nat.card A.carrier
      have hn_pos : 0 < n := @Nat.card_pos A.carrier _ hA_fin; have hn_le : n ≤ N := hA_card
      let e : A.carrier ≃ Fin n := @Finite.equivFinOfCardEq A.carrier hA_fin n rfl
      let σ : Fin N → A.carrier := fun i ↦
        if h : (i : ℕ) < n then e.symm ⟨i, h⟩ else e.symm ⟨0, hn_pos⟩
      let d : Fin N × Fin N → K := fun ij ↦ ⟨dist (σ ij.1) (σ ij.2), dist_nonneg, hA_diam _ _⟩
      let w : Fin N → I := fun i ↦ if h : (i : ℕ) < n then
        ⟨(A.space.reference {σ i}).toReal, ENNReal.toReal_nonneg,
          ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using measure_mono (μ := A.space.reference) (Set.subset_univ {σ i}))⟩
        else ⟨0, le_rfl, zero_le_one⟩
      have hw_sum : ∑ i : Fin N, (w i : ℝ) = 1 := by
        rw [show (∑ i : Fin N, (w i : ℝ)) = ∑ i : Fin N, if h : (i : ℕ) < n then
            (A.space.reference {e.symm ⟨i, h⟩}).toReal else 0 from Finset.sum_congr rfl fun i _ ↦
              by by_cases h : (i : ℕ) < n <;> simp [w, σ, h],
          sum_fin_dite_zero hn_le fun k ↦ (A.space.reference {e.symm k}).toReal,
          sum_toReal_singleton_eq_one e]
      let p : Param := ⟨(d, w), fun i ↦ by simp [d], fun i j ↦ by simp [d, dist_comm],
        fun i j k ↦ by simpa [d] using dist_triangle (σ i) (σ j) (σ k), hw_sum⟩
      let g : A.carrier → (Fin N → K) := fun a k ↦ d (Fin.castLE hn_le (e a), k)
      have hg_iso : Isometry g := isometry_iff_dist_eq.mpr fun a₁ a₂ ↦ by
        rw [dist_kuratowski_icc (fun i j ↦ d (i, j)) (fun i ↦ by simp [d])
          (fun i j ↦ by simp [d, dist_comm])
          (fun i j k ↦ by simpa [d] using dist_triangle (σ i) (σ j) (σ k))]
        have hσ : ∀ a, σ (Fin.castLE hn_le (e a)) = a := fun a ↦ by simp [σ, (e a).isLt]
        simp [d, hσ]
      have hν : (Φ p : Measure (Fin N → K)) = A.space.reference.map g := by
        rw [reference_eq_sum_dirac e, Measure.map_sum hg_iso.continuous.measurable.aemeasurable]
        simp_rw [Measure.map_smul _ hg_iso.continuous.measurable.aemeasurable, Measure.map_dirac]
        change (Measure.sum fun i : Fin N ↦
            ENNReal.ofReal (w i : ℝ) • Measure.dirac (fun k ↦ d (i, k))) =
          Measure.sum fun k : Fin n ↦ A.space.reference {e.symm k} • Measure.dirac (g (e.symm k))
        simp_rw [Measure.sum_fintype]; rw [← sum_fin_dite_zero hn_le]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h
        · have hg_eq : g (e.symm ⟨i, h⟩) = fun k ↦ d (i, k) := by funext k; simp [g]
          simp [w, σ, h, hg_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        · simp [w, h]
      exact ⟨p, ofProbMeasure_eq_mk_of_map_isometry hg_iso (Φ p) hν⟩
    · rintro ⟨p, rfl⟩
      let B := FullProbMMSpace.ofProbMeasure (Φ p)
      let κ : Fin N → (Fin N → K) := fun i k ↦ p.val.1 (i, k)
      have hsupp : (Φ p : Measure (Fin N → K)).support ⊆ Set.range κ := by
        refine Measure.support_subset_of_isClosed (Set.finite_range κ).isClosed (mem_ae_iff.mpr ?_)
        rw [show (Φ p : Measure (Fin N → K)) = Measure.sum fun i : Fin N ↦
          ENNReal.ofReal (p.val.2 i : ℝ) • Measure.dirac (κ i) from rfl,
          Measure.sum_apply _ (Set.finite_range κ).isClosed.measurableSet.compl, tsum_fintype]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [smul_apply, Measure.dirac_apply' _
          (Set.finite_range κ).isClosed.measurableSet.compl, show κ i ∈ Set.range κ from ⟨i, rfl⟩]
      obtain ⟨ψ, hψ_inj, hψ_eq⟩ := exists_inj_of_support_subset_range (Φ p) κ hsupp
      refine ⟨B, rfl, Finite.of_injective ψ hψ_inj,
        (Nat.card_le_card_of_injective ψ hψ_inj).trans_eq (Nat.card_fin N), fun x y ↦ ?_⟩
      rw [← (FullProbMMSpace.ofProbMeasureInclusion_isometry (Φ p)).dist_eq x y,
        hψ_eq x, hψ_eq y, dist_kuratowski_icc (fun a b ↦ p.val.1 (a, b))
          p.property.1 p.property.2.1 p.property.2.2.1 (ψ x) (ψ y)]
      exact (p.val.1 (ψ x, ψ y)).property.2
  rw [h_eq]; exact isCompact_range (continuous_ofProbMeasure.comp hΦ_cont)

/-- The cube class $\mathscr{C}_{m, D}$ of isomorphism classes represented by probability measures
on `[0, D]^m`. -/
@[expose] def cubeClass (m : ℕ) (D : ℝ) : Set MMClass :=
  Set.range (fun ν : ProbabilityMeasure (Fin m → Set.Icc (0 : ℝ) D) ↦ ofProbMeasure ν)

theorem cubeClass_def (m : ℕ) (D : ℝ) : cubeClass m D =
    Set.range (fun ν : ProbabilityMeasure (Fin m → Set.Icc (0 : ℝ) D) ↦ ofProbMeasure ν) := rfl

/-- The cube class $\mathscr{C}_{m, D}$ is compact in $(\mathcal{X}, \Box)$. -/
theorem isCompact_cubeClass (m : ℕ) (D : ℝ) : IsCompact (cubeClass m D) :=
  isCompact_range continuous_ofProbMeasure

/-- The canonical one-point class belongs to $\mathscr{C}_{m, D}$ whenever `0 ≤ D`. -/
theorem point_mem_cubeClass (m : ℕ) {D : ℝ} (hD : 0 ≤ D) : point ∈ cubeClass m D := by
  let y₀ : Fin m → Set.Icc (0 : ℝ) D := fun _ ↦ ⟨0, le_rfl, hD⟩
  exact ⟨⟨Measure.dirac y₀, Measure.dirac.isProbabilityMeasure⟩, ofProbMeasure_dirac_eq_point y₀⟩

end MMClass

end MetricMeasure
