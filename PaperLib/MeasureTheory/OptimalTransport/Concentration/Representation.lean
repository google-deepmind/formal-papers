module

public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Concentration Representation, Diameter Lower Semicontinuity, and Local Lifts

Deep Gromov–Shioya, Ozawa–Yokota, and Funano–Shioya theorems on the concentration topology of
Polish probability metric measure spaces:
1. Triangle inequality for `MeasureTheory.obsEDist` via plan gluing (`obsEDist_triangle`).
2. Ozawa–Yokota–Shioya representation (`exists_almostLipschitz_of_tendsto_obsEDist`,
   `tendsto_obsEDist_of_kyFanHausdorff_and_tendsto_map`).
3. Support diameter lower semicontinuity (`ediam_support_le_liminf_of_tendsto_obsEDist`,
   `ediam_univ_le_liminf_of_tendsto_obsEDist`).
4. Funano–Shioya local transport lift via two-parameter Strassen duality
   (`exists_isCoupling_dist_gt_le_of_thickening`, `exists_local_lift_coupling_of_tendsto_obsEDist`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace MeasureTheory

/-! ### 1. Ky Fan Pullback Invariance and Triangle Inequality for `obsEDist` -/

section ObsEDistTriangle

/-- Pushing forward along a measure-preserving map preserves `kyFanEDist`. -/
theorem kyFanEDist_comp_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {f g : β → E} (hf : Measurable f) (hg : Measurable g) :
    kyFanEDist μ (f ∘ φ) (g ∘ φ) = kyFanEDist ν f g := by
  rw [kyFanEDist_def, kyFanEDist_def]
  exact iInf_congr fun ε ↦ by
    have heq := hφ.measure_preimage
      (measurableSet_lt (f := fun _ : β ↦ ε) measurable_const (hf.edist hg)).nullMeasurableSet
    simp only [preimage_ofPred_eq] at heq; simp only [Function.comp_apply, heq]

/-- Triangle inequality for `kyFanHausdorffEDist` on any measure space. -/
theorem kyFanHausdorffEDist_triangle {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B C : Set (α → ℝ)) :
    kyFanHausdorffEDist μ A C ≤ kyFanHausdorffEDist μ A B + kyFanHausdorffEDist μ B C := by
  have hside : ∀ U V W : Set (α → ℝ), (⨆ f ∈ U, ⨅ h ∈ W, kyFanEDist μ f h) ≤
      (⨆ f ∈ U, ⨅ g ∈ V, kyFanEDist μ f g) + (⨆ g ∈ V, ⨅ h ∈ W, kyFanEDist μ g h) := by
    intro U V W; refine iSup₂_le fun f hf ↦ ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofNat_ne_top
    obtain ⟨g, hg, hfg⟩ := by
      simpa only [iInf_lt_iff, exists_prop] using
        (le_iSup₂ (f := fun u (_ : u ∈ U) ↦ ⨅ g ∈ V, kyFanEDist μ u g) f hf).trans_lt
          (ENNReal.lt_add_right (ne_top_of_le_ne_top hlt.ne le_self_add) hε2.ne')
    obtain ⟨h, hh, hgh⟩ := by
      simpa only [iInf_lt_iff, exists_prop] using
        (le_iSup₂ (f := fun v (_ : v ∈ V) ↦ ⨅ h ∈ W, kyFanEDist μ v h) g hg).trans_lt
          (ENNReal.lt_add_right (ne_top_of_le_ne_top hlt.ne le_add_self) hε2.ne')
    exact (iInf₂_le h hh).trans ((kyFanEDist_triangle μ f g h).trans <|
      (add_le_add hfg.le hgh.le).trans_eq <| by rw [add_add_add_comm, ENNReal.add_halves])
  refine max_le ((hside A B C).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  have h1 := hside C B A
  have hcomm : ∀ P Q : Set (α → ℝ), (⨆ f ∈ P, ⨅ g ∈ Q, kyFanEDist μ f g) =
      ⨆ f ∈ P, ⨅ g ∈ Q, kyFanEDist μ g f := fun _ _ ↦ iSup_congr fun f ↦ iSup_congr fun _ ↦
    iInf_congr fun g ↦ iInf_congr fun _ ↦ kyFanEDist_comm μ f g
  rw [hcomm C A, hcomm C B, hcomm B A] at h1
  exact h1.trans ((add_le_add (le_max_right _ _) (le_max_right _ _)).trans_eq (add_comm _ _))

/-- Helper: `kyFanHausdorffEDist` between pullbacks along `φ, ψ` depends only on `(φ, ψ)_# λ`. -/
private lemma kyFanHausdorffEDist_eq_of_map_prod_eq {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {φ₁ φ₂ : I → X} {ψ₁ ψ₂ : I → Y} (hφ₁ : Measurable φ₁) (hψ₁ : Measurable ψ₁)
    (hφ₂ : Measurable φ₂) (hψ₂ : Measurable ψ₂)
    (heq : volume.map (fun s : I ↦ (φ₁ s, ψ₁ s)) = volume.map (fun s : I ↦ (φ₂ s, ψ₂ s))) :
    kyFanHausdorffEDist volume ((· ∘ φ₁) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ ψ₁) '' {g : Y → ℝ | LipschitzWith 1 g}) =
      kyFanHausdorffEDist volume ((· ∘ φ₂) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ ψ₂) '' {g : Y → ℝ | LipschitzWith 1 g}) := by
  have hkf : ∀ (f : X → ℝ) (_ : LipschitzWith 1 f) (g : Y → ℝ) (_ : LipschitzWith 1 g),
      kyFanEDist volume (f ∘ φ₁) (g ∘ ψ₁) = kyFanEDist volume (f ∘ φ₂) (g ∘ ψ₂) :=
    fun _ hf _ hg ↦
      (kyFanEDist_comp_measurePreserving ((hφ₁.prodMk hψ₁).measurePreserving volume)
        (hf.continuous.measurable.comp measurable_fst)
        (hg.continuous.measurable.comp measurable_snd)).trans
      (kyFanEDist_comp_measurePreserving ⟨hφ₂.prodMk hψ₂, heq.symm⟩
        (hf.continuous.measurable.comp measurable_fst)
        (hg.continuous.measurable.comp measurable_snd)).symm
  rw [kyFanHausdorffEDist_def, kyFanHausdorffEDist_def]; simp only [iSup_image, iInf_image]
  exact congrArg₂ max
    (iSup_congr fun f ↦ iSup_congr fun hf ↦ iInf_congr fun g ↦ iInf_congr fun hg ↦ hkf f hf g hg)
    (iSup_congr fun g ↦ iSup_congr fun hg ↦ iInf_congr fun f ↦ iInf_congr fun hf ↦ hkf f hf g hg)

/-- Helper: pulling back `Lip₁(X)` and `Lip₁(Y) ∘ p` along `φ` preserves `kyFanHausdorffEDist`. -/
private lemma kyFanHausdorffEDist_comp_param {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {φ : I → X} (hφ : MeasurePreserving φ volume μ)
    {p : X → Y} (hp : Measurable p) :
    kyFanHausdorffEDist volume ((· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ (p ∘ φ)) '' {g : Y → ℝ | LipschitzWith 1 g}) =
      kyFanHausdorffEDist μ {f : X → ℝ | LipschitzWith 1 f}
        ((· ∘ p) '' {g : Y → ℝ | LipschitzWith 1 g}) := by
  have hkf : ∀ (f : X → ℝ) (_ : LipschitzWith 1 f) (g : Y → ℝ) (_ : LipschitzWith 1 g),
      kyFanEDist volume (f ∘ φ) (g ∘ (p ∘ φ)) = kyFanEDist μ f (g ∘ p) := fun f hf g hg ↦ by
    rw [← Function.comp_assoc g p φ]
    exact kyFanEDist_comp_measurePreserving hφ hf.continuous.measurable
      (hg.continuous.measurable.comp hp)
  rw [kyFanHausdorffEDist_def, kyFanHausdorffEDist_def]; simp only [iSup_image, iInf_image]
  exact congrArg₂ max
    (iSup_congr fun f ↦ iSup_congr fun hf ↦ iInf_congr fun g ↦ iInf_congr fun hg ↦ hkf f hf g hg)
    (iSup_congr fun g ↦ iSup_congr fun hg ↦ iInf_congr fun f ↦ iInf_congr fun hf ↦ hkf f hf g hg)

/-- Helper: unpack `obsEDist μ ν < c` into explicit parameters `(φ, ψ)`. -/
private lemma exists_param_of_obsEDist_lt {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {c : ℝ≥0∞} (h : obsEDist μ ν < c) :
    ∃ (φ : I → X) (ψ : I → Y), MeasurePreserving φ volume μ ∧ MeasurePreserving ψ volume ν ∧
      kyFanHausdorffEDist volume ((· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g}) < c := by
  by_contra hno; push Not at hno
  exact (not_le.mpr h) <|
    le_iInf fun φ ↦ le_iInf fun ψ ↦ le_iInf fun hφ ↦ le_iInf fun hψ ↦ hno φ ψ hφ hψ

/-- **Triangle inequality for `MeasureTheory.obsEDist`** on standard Borel probability spaces,
proved via plan gluing (`TauCeti.Measure.exists_glue_of_standardBorel_right`). -/
theorem obsEDist_triangle {X Y Z : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [StandardBorelSpace Y]
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [StandardBorelSpace Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) :
    obsEDist μ ξ ≤ obsEDist μ ν + obsEDist ν ξ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofNat_ne_top
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hH₁⟩ := exists_param_of_obsEDist_lt <|
    ENNReal.lt_add_right (ne_top_of_le_ne_top hlt.ne le_self_add) hε2.ne'
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hH₂⟩ := exists_param_of_obsEDist_lt <|
    ENNReal.lt_add_right (ne_top_of_le_ne_top hlt.ne le_add_self) hε2.ne'
  let π := volume.map fun s : I ↦ (φ₁ s, ψ₁ s); let ρ := volume.map fun s : I ↦ (φ₂ s, ψ₂ s)
  obtain ⟨γ, hγπ, hγρ⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π ρ (by
    rw [Measure.snd, Measure.fst,
      Measure.map_map measurable_snd (hφ₁.measurable.prodMk hψ₁.measurable),
      Measure.map_map measurable_fst (hφ₂.measurable.prodMk hψ₂.measurable)]
    exact hψ₁.map_eq.trans hφ₂.map_eq.symm)
  have : IsProbabilityMeasure γ := ⟨by
    have h1 := congrArg (fun m : Measure (X × Y) ↦ m univ) hγπ
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      preimage_univ] at h1; exact h1.trans (measure_univ (μ := π))⟩
  obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval γ
  have hαm : Measurable (fun s ↦ (Φ s).1) := hΦ.measurable.fst
  have hβm : Measurable (fun s ↦ (Φ s).2.1) := hΦ.measurable.snd.fst
  have hδm : Measurable (fun s ↦ (Φ s).2.2) := hΦ.measurable.snd.snd
  have hαβ : volume.map (fun s : I ↦ ((Φ s).1, (Φ s).2.1)) = π := by
    rw [← hγπ, ← hΦ.map_eq, Measure.map_map (measurable_id.prodMap measurable_fst) hΦ.measurable]
    rfl
  have hβδ : volume.map (fun s : I ↦ ((Φ s).2.1, (Φ s).2.2)) = ρ := by
    rw [← hγρ, Measure.snd, ← hΦ.map_eq, Measure.map_map measurable_snd hΦ.measurable]; rfl
  refine (obsEDist_le ⟨hαm, by
    rw [← hφ₁.map_eq, show (fun s ↦ (Φ s).1) = Prod.fst ∘ fun s ↦ ((Φ s).1, (Φ s).2.1) from rfl,
      ← Measure.map_map measurable_fst (hαm.prodMk hβm), hαβ,
      Measure.map_map measurable_fst (hφ₁.measurable.prodMk hψ₁.measurable)]; rfl⟩ ⟨hδm, by
    rw [← hψ₂.map_eq,
      show (fun s ↦ (Φ s).2.2) = Prod.snd ∘ fun s ↦ ((Φ s).2.1, (Φ s).2.2) from rfl,
      ← Measure.map_map measurable_snd (hβm.prodMk hδm), hβδ,
      Measure.map_map measurable_snd (hφ₂.measurable.prodMk hψ₂.measurable)]; rfl⟩).trans <|
    (kyFanHausdorffEDist_triangle volume _
      ((· ∘ fun s ↦ (Φ s).2.1) '' {g : Y → ℝ | LipschitzWith 1 g}) _).trans ?_
  rw [kyFanHausdorffEDist_eq_of_map_prod_eq hαm hβm hφ₁.measurable hψ₁.measurable hαβ,
    kyFanHausdorffEDist_eq_of_map_prod_eq hβm hδm hφ₂.measurable hψ₂.measurable hβδ]
  exact (add_le_add hH₁.le hH₂.le).trans_eq (by rw [add_add_add_comm, ENNReal.add_halves])

end ObsEDistTriangle

/-! ### 2. Ozawa–Yokota–Shioya Representation of Concentration -/

section Representation

/-- Auxiliary Lévy–Prokhorov bound from a common-space parametrization close on a large set. -/
private lemma levyProkhorovEDist_le_of_param_close {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ ν : Measure Y}
    {a b : I → Y} (ha : MeasurePreserving a volume μ) (hb : MeasurePreserving b volume ν)
    {I' : Set I} {r : ℝ} (hdist : ∀ s ∈ I', dist (a s) (b s) ≤ r)
    (hvol : volume I'ᶜ ≤ ENNReal.ofReal r) : levyProkhorovEDist μ ν ≤ ENNReal.ofReal r := by
  refine levyProkhorovEDist_le_of_forall μ ν (ENNReal.ofReal r) fun ε B hε hεtop hB ↦ ?_
  have hlt : r < ε.toReal :=
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (bot_le.trans_lt hε).ne' hεtop.ne)).mp
      (by rwa [ENNReal.ofReal_toReal hεtop.ne])
  have hstep : ∀ {u w : I → Y} {ρ₁ ρ₂ : Measure Y}, MeasurePreserving u volume ρ₁ →
      MeasurePreserving w volume ρ₂ → (∀ s ∈ I', dist (u s) (w s) ≤ r) →
      ρ₁ B ≤ ρ₂ (Metric.thickening ε.toReal B) + ε := fun {u w _ _} hu hw hduw ↦ by
    rw [← hu.measure_preimage hB.nullMeasurableSet,
      ← hw.measure_preimage Metric.isOpen_thickening.measurableSet.nullMeasurableSet]
    refine (measure_mono (t := w ⁻¹' Metric.thickening ε.toReal B ∪ I'ᶜ) fun s hs ↦
      (em (s ∈ I')).elim (fun hsI' ↦ Or.inl <| Metric.mem_thickening_iff.mpr
        ⟨u s, hs, by rw [dist_comm]; exact (hduw s hsI').trans_lt hlt⟩) Or.inr).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (hvol.trans hε.le)))
  exact ⟨hstep ha hb hdist, hstep hb ha fun s hs ↦ by rw [dist_comm]; exact hdist s hs⟩

/-- Single-step quantitative Ozawa–Yokota representation from a compact `η`-net of `(Y, ν)` and
`obsEDist μ ν < δ`. -/
private lemma exists_almostLipschitz_step {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {m : ℕ} (hm : 0 < m) (y : Fin m → Y) {L : Set Y} (hL_meas : MeasurableSet L)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hL_cov : ∀ z ∈ L, ∃ j : Fin m, dist z (y j) ≤ η)
    (hL_mass : ν Lᶜ ≤ ENNReal.ofReal η) (hobs : obsEDist μ ν < ENNReal.ofReal δ) :
    ∃ (p : X → Y) (K : Set X), Measurable p ∧ IsCompact K ∧
      kyFanHausdorffEDist μ {f : X → ℝ | LipschitzWith 1 f}
          ((· ∘ p) '' {g : Y → ℝ | LipschitzWith 1 g}) ≤
        ENNReal.ofReal (4 * η + (2 * m + 3) * δ) ∧
      levyProkhorovEDist (μ.map p) ν ≤ ENNReal.ofReal (3 * η + (2 * m + 2) * δ) ∧
      (∀ x ∈ K, ∀ x' ∈ K, dist (p x) (p x') ≤ dist x x' + (2 * η + 4 * δ)) ∧
      μ Kᶜ ≤ ENNReal.ofReal (2 * η + m * δ) ∧ (∀ x ∈ Kᶜ, p x = y ⟨0, hm⟩) := by
  have : PolishSpace X := inferInstance; have : PolishSpace Y := inferInstance
  have : StandardBorelSpace X := inferInstance; have : μ.InnerRegularCompactLTTop := inferInstance
  obtain ⟨φ, ψ, hφ, hψ, hH⟩ := exists_param_of_obsEDist_lt hobs
  have happrox : ∀ j : Fin m, ∃ f : X → ℝ, LipschitzWith 1 f ∧
      kyFanEDist volume (f ∘ φ) ((fun z ↦ dist z (y j)) ∘ ψ) < ENNReal.ofReal δ := fun j ↦ by
    have hgj : LipschitzWith 1 (fun z : Y ↦ dist z (y j)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_dist_sub_le a b (y j)
    obtain ⟨_, ⟨f, hf, rfl⟩, hkf⟩ := by
      simpa only [iInf_lt_iff, exists_prop] using
        (le_iSup₂ (f := fun v (_ : v ∈ (· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g}) ↦
          ⨅ u ∈ (· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f}, kyFanEDist volume u v)
        ((fun z ↦ dist z (y j)) ∘ ψ) ⟨_, hgj, rfl⟩).trans_lt ((le_max_right _ _).trans_lt hH)
    exact ⟨f, hf, hkf⟩
  choose f hf_lip hf_kf using happrox
  let mval : X → ℝ := fun x ↦ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ f j x)
  have hmval_cont : Continuous mval := by
    have hcont : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Continuous fun x ↦ s.inf' hs (fun j ↦ f j x) := fun s hs ↦
      Finset.Nonempty.cons_induction (fun j ↦ (hf_lip j).continuous)
        (fun a _ _ ht hct ↦ by simpa only [Finset.inf'_cons ht] using (hf_lip a).continuous.min hct)
        hs
    exact hcont Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmval_meas : Measurable mval := hmval_cont.measurable
  classical
  have hex_nat : ∀ x : X, ∃ k : ℕ, ∃ hk : k < m, f ⟨k, hk⟩ x = mval x := fun x ↦
    let ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ f j x)
    ⟨j.val, j.isLt, hj.symm⟩
  let idx : X → Fin m := fun x ↦ ⟨Nat.find (hex_nat x), (Nat.find_spec (hex_nat x)).1⟩
  have hidx_eq : ∀ x, f (idx x) x = mval x := fun x ↦ (Nat.find_spec (hex_nat x)).2
  have hidx_meas : Measurable idx := measurable_to_countable' fun j : Fin m ↦ by
    rw [show idx ⁻¹' {j} = {x : X | f j x = mval x} ∩
        ⋂ k ∈ {k : Fin m | k.val < j.val}, {x : X | f k x ≠ mval x} by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      refine ⟨fun h ↦ ⟨h ▸ hidx_eq x, fun k hk hfk ↦ ?_⟩, fun ⟨hfj, hlt⟩ ↦ Fin.ext ?_⟩
      · have hle : Nat.find (hex_nat x) ≤ k.val := Nat.find_min' (hex_nat x) ⟨k.isLt, hfk⟩
        have hj : Nat.find (hex_nat x) = j.val := congrArg Fin.val h; omega
      · by_contra hne
        exact hlt (idx x) (lt_of_le_of_ne (Nat.find_min' (hex_nat x) ⟨j.isLt, hfj⟩) hne)
          (hidx_eq x)]
    exact (measurableSet_eq_fun (hf_lip j).continuous.measurable hmval_meas).inter
      (MeasurableSet.biInter (to_countable _) fun k _ ↦
        (measurableSet_eq_fun (hf_lip k).continuous.measurable hmval_meas).compl)
  let p₀ : X → Y := fun x ↦ y (idx x)
  have hp₀_meas : Measurable p₀ := (measurable_of_countable y).comp hidx_meas
  let I' : Set I :=
    ψ ⁻¹' L ∩ ⋂ j : Fin m, {s : I | dist (f j (φ s)) (dist (ψ s) (y j)) ≤ δ}
  have hI'_compl : volume I'ᶜ ≤ ENNReal.ofReal (η + m * δ) :=
    (measure_mono (t := (ψ ⁻¹' L)ᶜ ∪ ⋃ j : Fin m,
        {s : I | ENNReal.ofReal δ < edist (f j (φ s)) (dist (ψ s) (y j))}) fun s hs ↦
      (em (s ∈ ψ ⁻¹' L)).elim (fun hL ↦ by
        simp only [I', mem_compl_iff, mem_inter_iff, hL, true_and, mem_iInter, not_forall,
          mem_ofPred_eq, not_le] at hs; obtain ⟨j, hj⟩ := hs
        exact Or.inr <| mem_iUnion.mpr ⟨j, by
          rw [mem_ofPred_eq, edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans hj)).mpr hj⟩) Or.inl).trans <|
      (measure_union_le _ _).trans <|
      (add_le_add (by rwa [← preimage_compl, hψ.measure_preimage hL_meas.compl.nullMeasurableSet])
        ((measure_iUnion_fintype_le _ _).trans <|
          (Finset.sum_le_sum fun j _ ↦ kyFanEDist_le_iff.mp (hf_kf j).le).trans_eq <| by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast])).trans_eq
        (ENNReal.ofReal_add hη.le (by positivity)).symm
  have hI'_prop : ∀ s ∈ I', f (idx (φ s)) (φ s) ≤ η + δ ∧
      dist (p₀ (φ s)) (ψ s) ≤ η + 2 * δ ∧
      ∀ j : Fin m, |f j (φ s) - dist (ψ s) (y j)| ≤ δ := fun s hs ↦ by
    obtain ⟨j₀, hj₀⟩ := hL_cov (ψ s) hs.1
    have hmem : ∀ j : Fin m, |f j (φ s) - dist (ψ s) (y j)| ≤ δ := fun j ↦ by
      rw [← Real.dist_eq]; exact mem_iInter.mp hs.2 j
    have hfm : f (idx (φ s)) (φ s) ≤ η + δ := by
      rw [hidx_eq]
      exact (Finset.inf'_le (fun j ↦ f j (φ s)) (Finset.mem_univ j₀)).trans
        (by linarith [(abs_le.mp (hmem j₀)).2])
    exact ⟨hfm, by rw [dist_comm]; dsimp only [p₀]; linarith [(abs_le.mp (hmem (idx (φ s)))).1],
      hmem⟩
  let G : Set X := {x | f (idx x) x ≤ η + δ} ∩
    ⋂ k : Fin m, {x | |f k x - dist (p₀ x) (y k)| ≤ η + 3 * δ}
  have hG_meas : MeasurableSet G :=
    (measurableSet_le (show Measurable fun x ↦ f (idx x) x by
      simpa only [hidx_eq] using hmval_meas) measurable_const).inter <|
    MeasurableSet.iInter fun k ↦ measurableSet_le (continuous_abs.measurable.comp
      ((hf_lip k).continuous.measurable.sub
        ((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable.comp
          hp₀_meas))) measurable_const
  have hG_compl : μ Gᶜ ≤ ENNReal.ofReal (η + m * δ) := by
    rw [← hφ.measure_preimage hG_meas.compl.nullMeasurableSet]
    refine (measure_mono (t := I'ᶜ) fun s hs hsI' ↦ (show φ s ∉ G from hs) ?_).trans hI'_compl
    obtain ⟨hfm, hcl, hmem⟩ := hI'_prop s hsI'
    refine ⟨hfm, mem_iInter.mpr fun k ↦ ?_⟩
    have htri : |dist (ψ s) (y k) - dist (p₀ (φ s)) (y k)| ≤ dist (p₀ (φ s)) (ψ s) := by
      rw [dist_comm (p₀ (φ s)) (ψ s)]; exact abs_dist_sub_le (ψ s) (p₀ (φ s)) (y k)
    change |f k (φ s) - dist (p₀ (φ s)) (y k)| ≤ η + 3 * δ
    rw [show f k (φ s) - dist (p₀ (φ s)) (y k) =
      (f k (φ s) - dist (ψ s) (y k)) + (dist (ψ s) (y k) - dist (p₀ (φ s)) (y k)) by ring]
    linarith [abs_add_le (f k (φ s) - dist (ψ s) (y k))
      (dist (ψ s) (y k) - dist (p₀ (φ s)) (y k)), hmem k]
  obtain ⟨K, hKG, hK_comp, hK_lt⟩ := hG_meas.exists_isCompact_lt_add (measure_ne_top μ G)
    (ENNReal.ofReal_pos.mpr hη).ne'
  have hK_compl : μ Kᶜ ≤ ENNReal.ofReal (2 * η + m * δ) := by
    have hdiff : μ (G \ K) ≤ ENNReal.ofReal η := by
      rw [← union_sdiff_cancel hKG, measure_union disjoint_sdiff_self_right
        (hG_meas.diff hK_comp.measurableSet)] at hK_lt
      exact (ENNReal.add_lt_add_iff_left (measure_ne_top μ K)).mp hK_lt |>.le
    refine ((measure_mono fun x hx ↦ (em (x ∈ G)).elim (fun h ↦ Or.inl ⟨h, hx⟩) Or.inr).trans
      (measure_union_le _ _)).trans <| (add_le_add hdiff hG_compl).trans_eq <| by
        rw [← ENNReal.ofReal_add hη.le (by positivity)]; congr 1; ring
  let p : X → Y := fun x ↦ if x ∈ K then p₀ x else y ⟨0, hm⟩
  have hp_meas : Measurable p := hp₀_meas.ite hK_comp.measurableSet measurable_const
  let I'' : Set I := I' ∩ φ ⁻¹' K
  have hI''_compl : volume I''ᶜ ≤ ENNReal.ofReal (3 * η + 2 * m * δ) := by
    refine ((measure_mono (t := I'ᶜ ∪ φ ⁻¹' Kᶜ) fun s hs ↦ by
        simpa only [I'', mem_compl_iff, mem_inter_iff, not_and_or, mem_preimage, mem_union]
          using hs).trans (measure_union_le _ _)).trans ?_
    rw [hφ.measure_preimage hK_comp.measurableSet.compl.nullMeasurableSet]
    exact (add_le_add hI'_compl hK_compl).trans_eq <| by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hp_close : ∀ s ∈ I'', dist (p (φ s)) (ψ s) ≤ η + 2 * δ := fun s hs ↦ by
    have hmemK : φ s ∈ K := hs.2; simp only [p, hmemK, ↓reduceIte]; exact (hI'_prop s hs.1).2.1
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hkf_shift : kyFanHausdorffEDist volume
      ((· ∘ (p ∘ φ)) '' {g : Y → ℝ | LipschitzWith 1 g})
      ((· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g}) ≤
      ENNReal.ofReal (3 * η + (2 * m + 2) * δ) := by
    set R := 3 * η + (2 * m + 2) * δ
    have hstep : ∀ g : Y → ℝ, LipschitzWith 1 g →
        kyFanEDist volume (g ∘ p ∘ φ) (g ∘ ψ) ≤ ENNReal.ofReal R := fun g hg ↦
      kyFanEDist_le_iff.mpr <| (measure_mono (t := I''ᶜ) fun s hs hsI'' ↦
        (not_le.mpr (show ENNReal.ofReal R < edist (g (p (φ s))) (g (ψ s)) from hs)) <| by
          have hdg : dist (g (p (φ s))) (g (ψ s)) ≤ η + 2 * δ :=
            (by simpa using hg.dist_le_mul (p (φ s)) (ψ s) :
              dist (g (p (φ s))) (g (ψ s)) ≤ dist (p (φ s)) (ψ s)).trans (hp_close s hsI'')
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by nlinarith)).trans
        (hI''_compl.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
    exact kyFanHausdorffEDist_le
      (fun _ ⟨g, hg, h⟩ ↦ h ▸ ⟨g ∘ ψ, ⟨g, hg, rfl⟩, hstep g hg⟩)
      (fun _ ⟨g, hg, h⟩ ↦ h ▸ ⟨g ∘ p ∘ φ, ⟨g, hg, rfl⟩, hstep g hg⟩)
  refine ⟨p, K, hp_meas, hK_comp, ?_,
    levyProkhorovEDist_le_of_param_close ((hp_meas.measurePreserving μ).comp hφ) hψ
      (fun s hs ↦ (hp_close s hs).trans (by nlinarith))
      (hI''_compl.trans (ENNReal.ofReal_le_ofReal (by nlinarith))),
    ?_, hK_compl, fun x hx ↦ by rw [mem_compl_iff] at hx; simp only [p, hx, ↓reduceIte]⟩
  · rw [← kyFanHausdorffEDist_comp_param hφ hp_meas]
    refine (kyFanHausdorffEDist_triangle volume _
      ((· ∘ ψ) '' {g : Y → ℝ | LipschitzWith 1 g}) _).trans ?_
    rw [kyFanHausdorffEDist_comm volume ((· ∘ ψ) '' _)]
    exact (add_le_add hH.le hkf_shift).trans <| by
      rw [← ENNReal.ofReal_add hδ.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · intro x hx x' hx'; simp only [p, hx, hx', ↓reduceIte]
    have h1 := (abs_le.mp (show |f (idx x') x - dist (p₀ x) (y (idx x'))| ≤ η + 3 * δ from
      mem_iInter.mp (hKG hx).2 (idx x'))).1
    have h2 : f (idx x') x - f (idx x') x' ≤ dist x x' :=
      (le_abs_self _).trans <| by simpa [Real.dist_eq] using (hf_lip (idx x')).dist_le_mul x x'
    have h3 : f (idx x') x' ≤ η + δ := (hKG hx').1; dsimp only [p₀] at h1 ⊢; linarith

/-- **Ozawa–Yokota–Shioya representation of concentration** (forward direction): if `(X_n, μ_n)`
concentrates to `(Y, ν)` in `obsEDist`, then there exist Borel maps `p_n : X_n → Y`, compact sets
`K_n ⊆ X_n`, and `ε_n > 0` with `ε_n → 0` satisfying all five concentration-representation
properties (uniformly bounded outside `K_n` via a basepoint `y₀`). -/
theorem exists_almostLipschitz_of_tendsto_obsEDist
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompleteSpace (X n)]
    [∀ n, SecondCountableTopology (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    (hconc : Tendsto (fun n ↦ obsEDist (μ n) ν) atTop (𝓝 0)) :
    ∃ (p : ∀ n, X n → Y) (K : ∀ n, Set (X n)) (ε : ℕ → ℝ) (y₀ : Y),
      (∀ n, Measurable (p n)) ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, kyFanHausdorffEDist (μ n) {f : X n → ℝ | LipschitzWith 1 f}
        ((· ∘ p n) '' {g : Y → ℝ | LipschitzWith 1 g}) ≤ ENNReal.ofReal (ε n)) ∧
      Tendsto (fun n ↦ ((μ n).map (p n)).toProbabilityMeasure)
        atTop (𝓝 ν.toProbabilityMeasure) ∧
      (∀ n, ∀ x ∈ K n, ∀ x' ∈ K n, dist (p n x) (p n x') ≤ dist x x' + ε n) ∧
      (∀ n, μ n (K n)ᶜ ≤ ENNReal.ofReal (ε n)) ∧
      (∀ n, ∀ x ∈ (K n)ᶜ, p n x = y₀) := by
  have : PolishSpace Y := inferInstance; have : ν.InnerRegularCompactLTTop := inferInstance
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν; let y₀ : Y := Classical.arbitrary Y
  have hnet : ∀ k : ℕ, ∃ (m : ℕ) (hm : 0 < m) (y : Fin m → Y) (L : Set Y),
      y ⟨0, hm⟩ = y₀ ∧ MeasurableSet L ∧
      (∀ z ∈ L, ∃ j : Fin m, dist z (y j) ≤ (1 : ℝ) / (k + 1)) ∧
      ν Lᶜ ≤ ENNReal.ofReal ((1 : ℝ) / (k + 1)) := fun k ↦ by
    have hη : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨L, _, hL_comp, hL_lt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
      (measure_ne_top ν univ) (ENNReal.ofReal_pos.mpr hη).ne'
    obtain ⟨t, _, ht_fin, ht_cov⟩ := hL_comp.finite_cover_balls (e := 1 / (k + 1)) hη; classical
    let s : Finset Y := insert y₀ ht_fin.toFinset
    have hs_pos : 0 < s.card := Finset.card_pos.mpr ⟨y₀, Finset.mem_insert_self y₀ _⟩
    let e := s.equivFin; let j₀ : Fin s.card := e ⟨y₀, Finset.mem_insert_self y₀ _⟩
    let y : Fin s.card → Y := fun j ↦ (e.symm (Equiv.swap ⟨0, hs_pos⟩ j₀ j)).val
    refine ⟨s.card, hs_pos, y, L, by simp [y, j₀], hL_comp.measurableSet, fun z hz ↦ ?_, by
      rw [← measure_add_measure_compl hL_comp.measurableSet] at hL_lt
      exact (ENNReal.add_lt_add_iff_left (measure_ne_top ν L)).mp hL_lt |>.le⟩
    obtain ⟨w, hwt, hzw⟩ := by simpa only [mem_iUnion, Metric.mem_ball] using ht_cov hz
    refine ⟨Equiv.swap ⟨0, hs_pos⟩ j₀
      (e ⟨w, Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hwt)⟩), ?_⟩
    simp only [y, Equiv.swap_apply_self, Equiv.symm_apply_apply]; exact hzw.le
  choose m hm y L hy0 hL_meas hL_cov hL_mass using hnet
  let δseq : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + 1) * (2 * m k + 3))
  have hδ_pos : ∀ k, 0 < δseq k := fun k ↦ by positivity
  choose N₀ hN₀ using fun k ↦
    eventually_atTop.mp (hconc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (hδ_pos k))))
  let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun k prev ↦ max (prev + 1) (N₀ (k + 1)))
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k, N₀ k ≤ N k := fun k ↦ by cases k <;> simp [N]
  have hk_step : ∀ n : ℕ, ∃ (p : X n → Y) (K : Set (X n)) (ε : ℝ),
      Measurable p ∧ IsCompact K ∧ 0 < ε ∧ (∀ k, N k ≤ n → ε ≤ (5 : ℝ) / (k + 1)) ∧
      kyFanHausdorffEDist (μ n) {f : X n → ℝ | LipschitzWith 1 f}
        ((· ∘ p) '' {g : Y → ℝ | LipschitzWith 1 g}) ≤ ENNReal.ofReal ε ∧
      levyProkhorovEDist ((μ n).map p) ν ≤ ENNReal.ofReal ε ∧
      (∀ x ∈ K, ∀ x' ∈ K, dist (p x) (p x') ≤ dist x x' + ε) ∧
      μ n Kᶜ ≤ ENNReal.ofReal ε ∧ (∀ x ∈ Kᶜ, p x = y₀) := fun n ↦ by
    by_cases hn0 : N 0 ≤ n
    · have hfin : (Finset.range (n + 1)).filter (fun k ↦ N k ≤ n) |>.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn0⟩⟩
      let k := ((Finset.range (n + 1)).filter (fun k ↦ N k ≤ n)).max' hfin
      obtain ⟨p, K, hp, hK, hkf, hLP, hLip, hKc, hpc⟩ :=
        exists_almostLipschitz_step (hm k) (y k) (hL_meas k) (by positivity) (hδ_pos k)
          (hL_cov k) (hL_mass k)
          (hN₀ k n ((hN_ge k).trans (Finset.mem_filter.mp (Finset.max'_mem _ hfin)).2))
      have hprod : (2 * (m k : ℝ) + 3) * δseq k = 1 / (k + 1) := by
        have : (2 * (m k : ℝ) + 3) ≠ 0 := by positivity
        dsimp only [δseq]; field_simp
      have hm1 : (1 : ℝ) ≤ m k := by exact_mod_cast hm k
      have h5 : (5 : ℝ) / ((k : ℝ) + 1) = 5 * (1 / ((k : ℝ) + 1)) := by ring
      have hkpos : (0 : ℝ) < 1 / (k + 1) := by positivity
      refine ⟨p, K, 5 / (k + 1), hp, hK, by positivity,
        fun j hj ↦ div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
          gcongr; exact Finset.le_max' _ j (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_strict.id_le j).trans hj)), hj⟩)),
        (show 4 * ((1 : ℝ) / (k + 1)) + (2 * (m k : ℝ) + 3) * δseq k = 5 / (k + 1) by
          rw [hprod]; ring) ▸ hkf,
        hLP.trans (ENNReal.ofReal_le_ofReal (by nlinarith [hδ_pos k, hprod, h5, hkpos])),
        fun x hx x' hx' ↦ (hLip x hx x' hx').trans (by nlinarith [hδ_pos k, hprod, hm1, h5, hkpos]),
        hKc.trans (ENNReal.ofReal_le_ofReal (by nlinarith [hδ_pos k, hprod, hm1, h5, hkpos])),
        fun x hx ↦ (hpc x hx).trans (hy0 k)⟩
    · refine ⟨fun _ ↦ y₀, ∅, 1, measurable_const, isCompact_empty, zero_lt_one,
        fun k hk ↦ absurd ((hN_strict.monotone (Nat.zero_le k)).trans hk) hn0,
        kyFanHausdorffEDist_le
          (fun u _ ↦ ⟨(fun _ ↦ 0) ∘ (fun _ ↦ y₀),
            ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩,
            (kyFanEDist_le_measure_univ (μ n) u _).trans (by simp)⟩)
          (fun v _ ↦ ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one,
            (kyFanEDist_le_measure_univ (μ n) _ v).trans (by simp)⟩),
        by simpa using levyProkhorovEDist_le_max_measure_univ ((μ n).map fun _ ↦ y₀) ν,
        fun _ h ↦ h.elim, by simp, fun _ _ ↦ rfl⟩
  choose p K ε hp hK hε_pos hε_bound hkf hLP hLip hKc hpc using hk_step
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun r hr ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (5 / r); refine ⟨N k, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)]
    refine (hε_bound n k hn).trans_lt ?_; rw [div_lt_iff₀ (by positivity)]
    have hk' : 5 < r * k := by rwa [div_lt_iff₀ hr, mul_comm] at hk
    nlinarith
  have hLP_lim : Tendsto (fun n ↦ levyProkhorovEDist ((μ n).map (p n)) ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hε_tendsto) (fun _ ↦ bot_le) hLP
  have hLP_dist : Tendsto (fun n ↦ dist
      (LevyProkhorov.ofMeasure ((μ n).map (p n)).toProbabilityMeasure)
      (LevyProkhorov.ofMeasure ν.toProbabilityMeasure)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, LevyProkhorov.dist_probabilityMeasure_def,
      levyProkhorovDist, Measure.coe_toProbabilityMeasure] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLP_lim
  exact ⟨p, K, ε, y₀, hp, hK, hε_pos, hε_tendsto, hkf,
    (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp
      (tendsto_iff_dist_tendsto_zero.mpr hLP_dist), hLip, hKc, hpc⟩

/-- **Converse of Ozawa–Yokota–Shioya representation**: if Borel maps `p_n : X_n → Y` pull
`Lip₁(Y)` back within `ε_n → 0` of `Lip₁(X_n)` in `kyFanHausdorffEDist (μ n)` and
`(p_n)_# μ_n ⇀ ν`, then `obsEDist (μ n) ν → 0`. -/
theorem tendsto_obsEDist_of_kyFanHausdorff_and_tendsto_map
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompleteSpace (X n)]
    [∀ n, SecondCountableTopology (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {p : ∀ n, X n → Y} (hp : ∀ n, Measurable (p n))
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (hkf : ∀ n, kyFanHausdorffEDist (μ n) {f : X n → ℝ | LipschitzWith 1 f}
      ((· ∘ p n) '' {g : Y → ℝ | LipschitzWith 1 g}) ≤ ε n)
    (hweak : Tendsto (fun n ↦ ((μ n).map (p n)).toProbabilityMeasure)
      atTop (𝓝 ν.toProbabilityMeasure)) : Tendsto (fun n ↦ obsEDist (μ n) ν) atTop (𝓝 0) := by
  have : ∀ n, StandardBorelSpace (X n) := fun _ ↦ inferInstance
  have : StandardBorelSpace Y := inferInstance
  have : ∀ n, IsProbabilityMeasure ((μ n).map (p n)) := fun n ↦
    ⟨by rw [Measure.map_apply (hp n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hobs_map : Tendsto (fun n ↦ obsEDist ((μ n).map (p n)) ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Measure.coe_toProbabilityMeasure] using
        tendsto_boxEDist_of_tendsto_probabilityMeasure hweak)
      (fun _ ↦ bot_le) fun n ↦ obsEDist_le_boxEDist _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hε.add hobs_map) (fun _ ↦ bot_le) fun n ↦
    (obsEDist_triangle (μ n) ((μ n).map (p n)) ν).trans <| add_le_add (by
      obtain ⟨φ, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval (μ n)
      exact (obsEDist_le hφ (((hp n).measurePreserving (μ n)).comp hφ)).trans
        ((kyFanHausdorffEDist_comp_param hφ (hp n)).symm ▸ hkf n)) le_rfl

end Representation

/-! ### 3. Lower Semicontinuity of Support Diameter Under Concentration -/

section DiameterLSC

/-- **Lower semicontinuity of support diameter under concentration**: if `(X_n, μ_n)` concentrates
to `(Y, ν)`, then `Metric.ediam ν.support ≤ liminf (fun n ↦ Metric.ediam (μ n).support) atTop`. -/
theorem ediam_support_le_liminf_of_tendsto_obsEDist
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompleteSpace (X n)]
    [∀ n, SecondCountableTopology (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    (hconc : Tendsto (fun n ↦ obsEDist (μ n) ν) atTop (𝓝 0)) :
    Metric.ediam ν.support ≤ liminf (fun n ↦ Metric.ediam (μ n).support) atTop := by
  obtain ⟨p, K, ε, _, hp, _, _, hε, _, hweak, hLip, hKc, _⟩ :=
    exists_almostLipschitz_of_tendsto_obsEDist hconc
  refine Metric.ediam_le fun y₀ hy₀ y₁ hy₁ ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hev_pt : ∀ {y : Y}, y ∈ ν.support → ∀ᶠ n in atTop,
      ∃ x ∈ K n ∩ (μ n).support, dist (p n x) y < (δ : ℝ) / 4 := fun {y} hy ↦ by
    have hpos : 0 < ν (Metric.ball y ((δ : ℝ) / 4)) :=
      (Measure.mem_support_iff_forall _).mp hy _ (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [eventually_lt_of_lt_liminf
        ((ENNReal.half_lt_self hpos.ne' (measure_ne_top ν _)).trans_le
          (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
            (Metric.isOpen_ball (x := y) (ε := (δ : ℝ) / 4)))),
      ((ENNReal.continuous_ofReal.tendsto 0).comp hε).eventually
        (by simpa only [ENNReal.ofReal_zero] using gt_mem_nhds (show (0 : ℝ≥0∞) <
          ν (Metric.ball y ((δ : ℝ) / 4)) / 2 from
            ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top))] with n h1 h2
    rw [Measure.coe_toProbabilityMeasure,
      Measure.map_apply (hp n) Metric.isOpen_ball.measurableSet] at h1
    have hsupp_ae : (μ n) (μ n).supportᶜ = 0 :=
      Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen fun _ hU _ hr ↦
        Measure.InnerRegularCompactLTTop.innerRegular ⟨hU.measurableSet, measure_ne_top _ _⟩ _ hr
    have hpos_inter : 0 < μ n (p n ⁻¹' Metric.ball y ((δ : ℝ) / 4) ∩ K n ∩ (μ n).support) := by
      by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
      have hle : μ n (p n ⁻¹' Metric.ball y ((δ : ℝ) / 4)) ≤
          μ n (p n ⁻¹' Metric.ball y ((δ : ℝ) / 4) ∩ K n ∩ (μ n).support) +
          μ n (K n)ᶜ + μ n (μ n).supportᶜ :=
        (measure_mono fun x hx ↦ (em (x ∈ K n)).elim
          (fun hxK ↦ (em (x ∈ (μ n).support)).elim
            (fun hxs ↦ Or.inl (Or.inl ⟨⟨hx, hxK⟩, hxs⟩)) Or.inr)
          (fun hxK ↦ Or.inl (Or.inr hxK))).trans
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      rw [h0, zero_add, hsupp_ae, add_zero] at hle
      exact (not_le.mpr h1) (hle.trans ((hKc n).trans h2.le))
    obtain ⟨x, ⟨hxb, hxK⟩, hxs⟩ := nonempty_of_measure_ne_zero hpos_inter.ne'
    exact ⟨x, ⟨hxK, hxs⟩, hxb⟩
  refine (le_liminf_of_le (by isBoundedDefault) (by
    filter_upwards [hev_pt hy₀, hev_pt hy₁,
      hε.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (δ : ℝ) / 2))] with n
      ⟨x₀, ⟨hx₀K, hx₀s⟩, hx₀b⟩ ⟨x₁, ⟨hx₁K, hx₁s⟩, hx₁b⟩ hεn
    have hd : dist y₀ y₁ ≤ dist x₀ x₁ + (δ : ℝ) := by
      have h1 := dist_triangle4 y₀ (p n x₀) (p n x₁) y₁
      rw [dist_comm y₀ (p n x₀)] at h1; linarith [hLip n x₀ hx₀K x₁ hx₁K]
    exact (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd :
      edist y₀ y₁ ≤ ENNReal.ofReal (dist x₀ x₁ + (δ : ℝ))).trans <| by
        rw [ENNReal.ofReal_add dist_nonneg (NNReal.coe_nonneg δ), ← edist_dist,
          ENNReal.ofReal_coe_nnreal]
        exact add_le_add (Metric.edist_le_ediam_of_mem hx₀s hx₁s) le_rfl)).trans_eq <|
    liminf_add_const atTop (fun n ↦ Metric.ediam (μ n).support) (δ : ℝ≥0∞)
      (by isBoundedDefault) (by isBoundedDefault)

/-- Full-support corollary: if `ν.support = univ`, `ediam univ ≤ liminf (ediam univ)`. -/
theorem ediam_univ_le_liminf_of_tendsto_obsEDist
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompleteSpace (X n)]
    [∀ n, SecondCountableTopology (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hsupp : ν.support = univ)
    (hconc : Tendsto (fun n ↦ obsEDist (μ n) ν) atTop (𝓝 0)) :
    Metric.ediam (univ : Set Y) ≤ liminf (fun n ↦ Metric.ediam (univ : Set (X n))) atTop :=
  (hsupp ▸ ediam_support_le_liminf_of_tendsto_obsEDist hconc).trans <|
    liminf_le_liminf (Eventually.of_forall fun _ ↦ Metric.ediam_mono (subset_univ _))

end DiameterLSC

/-! ### 4. Strassen Two-Parameter Coupling and Funano–Shioya Local Lift -/

section FunanoShioyaLift

/-- **Two-parameter Strassen coupling theorem** on Polish `X`: if `μ A ≤ ν (thickening r A) + η`
for every measurable `A ⊆ X`, then there exists a coupling `π` of `μ` and `ν` with
`π {z | r < dist z.1 z.2} ≤ η`. -/
theorem exists_isCoupling_dist_gt_le_of_thickening {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r η : ℝ} (hη0 : 0 ≤ η)
    (hstr : ∀ A : Set X, MeasurableSet A → μ A ≤ ν (Metric.thickening r A) + ENNReal.ofReal η) :
    ∃ π : Measure (X × X), TauCeti.IsCoupling π μ ν ∧
      π {z : X × X | r < dist z.1 z.2} ≤ ENNReal.ofReal η := by
  have : PolishSpace X := inferInstance
  have hU_open : IsOpen {z : X × X | r < dist z.1 z.2} :=
    isOpen_lt continuous_const continuous_dist
  have hc_lsc : LowerSemicontinuous ({z : X × X | r < dist z.1 z.2}.indicator
      (1 : X × X → ℝ≥0∞)) := hU_open.lowerSemicontinuous_indicator zero_le_one
  obtain ⟨π, hπopt⟩ := TauCeti.exists_isOptimalCoupling μ ν hc_lsc
  refine ⟨π, hπopt.toIsCoupling, ?_⟩; rw [← lintegral_indicator_one hU_open.measurableSet]
  exact hπopt.lintegral_eq.le.trans <|
    (TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) hc_lsc).2 fun _ ⟨φ, ψ, hfeas, hEq⟩ ↦ hEq ▸
    ENNReal.ofReal_le_ofReal (kantorovichDualValue_le_of_thickening hη0 hstr hfeas)

/-- **Funano–Shioya local transport lift**: given a concentration representation `(p_n, K_n, ε_n)`
of `(X_n, μ_n) → (Y, ν)` and null-boundary Borel sets `B₀, B₁ ⊆ Y` of positive mass and diameter
`≤ δ`, for `η ∈ (0, 1)` and `r > d_Y(B₀, B₁) + 2 δ`, eventually `B̃_i := p_n ⁻¹' B_i ∩ K_n` admit
probability measures `ξ_i ≤ (1 - η)⁻¹ • (μ n)[|B̃_i]` and a coupling `π₀₁` supported on
`{dist ≤ r}` witnessing `setInfEdist B₀ B₁ - ε_n ≤ W₂(ξ₀, ξ₁) ≤ r`. -/
theorem exists_local_lift_coupling_of_tendsto_obsEDist
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompleteSpace (X n)]
    [∀ n, SecondCountableTopology (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {p : ∀ n, X n → Y} (hp : ∀ n, Measurable (p n))
    {K : ∀ n, Set (X n)} (hK : ∀ n, MeasurableSet (K n))
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hkf : ∀ n, kyFanHausdorffEDist (μ n) {f : X n → ℝ | LipschitzWith 1 f}
      ((· ∘ p n) '' {g : Y → ℝ | LipschitzWith 1 g}) ≤ ENNReal.ofReal (ε n))
    (hweak : Tendsto (fun n ↦ ((μ n).map (p n)).toProbabilityMeasure)
      atTop (𝓝 ν.toProbabilityMeasure))
    (hLip : ∀ n, ∀ x ∈ K n, ∀ x' ∈ K n, dist (p n x) (p n x') ≤ dist x x' + ε n)
    (hKc : ∀ n, μ n (K n)ᶜ ≤ ENNReal.ofReal (ε n))
    {B₀ B₁ : Set Y} (hB₀ : MeasurableSet B₀) (hB₁ : MeasurableSet B₁) (hν₀ : 0 < ν B₀)
    (hν₁ : 0 < ν B₁) (hfr₀ : ν (frontier B₀) = 0) (hfr₁ : ν (frontier B₁) = 0)
    {δ η r : ℝ} (hδ0 : 0 ≤ δ) (hη0 : 0 < η) (hη1 : η < 1)
    (hdiam₀ : Metric.ediam B₀ ≤ ENNReal.ofReal δ) (hdiam₁ : Metric.ediam B₁ ≤ ENNReal.ofReal δ)
    (hr : (setInfEdist B₀ B₁).toReal + 2 * δ < r) :
    ∀ᶠ n in atTop, setInfEdist B₀ B₁ - ENNReal.ofReal (ε n) ≤
        setInfEdist (p n ⁻¹' B₀ ∩ K n) (p n ⁻¹' B₁ ∩ K n) ∧
      ∃ (ξ₀ ξ₁ : Measure (X n)) (π₀₁ : Measure (X n × X n)),
        IsProbabilityMeasure ξ₀ ∧ IsProbabilityMeasure ξ₁ ∧ TauCeti.IsCoupling π₀₁ ξ₀ ξ₁ ∧
        ξ₀ ≤ (1 - ENNReal.ofReal η)⁻¹ • (μ n)[|p n ⁻¹' B₀ ∩ K n] ∧
        ξ₁ ≤ (1 - ENNReal.ofReal η)⁻¹ • (μ n)[|p n ⁻¹' B₁ ∩ K n] ∧
        π₀₁ {z : X n × X n | r < dist z.1 z.2} = 0 ∧
        setInfEdist B₀ B₁ - ENNReal.ofReal (ε n) ≤ TauCeti.wassersteinEDist 2 ξ₀ ξ₁ ∧
        TauCeti.wassersteinEDist 2 ξ₀ ξ₁ ≤ ENNReal.ofReal r := by
  have hd_ne_top : setInfEdist B₀ B₁ ≠ ∞ := by
    obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero hν₀.ne'
    obtain ⟨y₁, hy₁⟩ := nonempty_of_measure_ne_zero hν₁.ne'
    exact ne_top_of_le_ne_top (edist_ne_top y₀ y₁) (setInfEdist_le_edist hy₀ hy₁)
  have hdist_B : ∀ y₀ ∈ B₀, ∀ y₁ ∈ B₁, dist y₀ y₁ ≤ (setInfEdist B₀ B₁).toReal + 2 * δ := by
    intro y₀ hy₀ y₁ hy₁; refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨w₀, hw₀, w₁, hw₁, hw⟩ : ∃ w₀ ∈ B₀, ∃ w₁ ∈ B₁,
        edist w₀ w₁ < ENNReal.ofReal ((setInfEdist B₀ B₁).toReal + τ) := by
      by_contra h; push Not at h; refine (not_le.mpr ?_) (le_setInfEdist_iff.mpr h)
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hτ.le, ENNReal.ofReal_toReal hd_ne_top]
      exact ENNReal.lt_add_right hd_ne_top (ENNReal.ofReal_pos.mpr hτ).ne'
    have hw_dist : dist w₀ w₁ ≤ (setInfEdist B₀ B₁).toReal + τ := by
      rw [edist_dist] at hw; exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hw).le
    have h0 : dist y₀ w₀ ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0).mp <| by
      rw [← edist_dist]; exact (Metric.edist_le_ediam_of_mem hy₀ hw₀).trans hdiam₀
    have h1 : dist w₁ y₁ ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0).mp <| by
      rw [← edist_dist]; exact (Metric.edist_le_ediam_of_mem hw₁ hy₁).trans hdiam₁
    linarith [dist_triangle4 y₀ w₀ w₁ y₁]
  have hmass_lim : ∀ {B : Set Y}, MeasurableSet B → 0 < ν B → ν (frontier B) = 0 →
      ∀ᶠ n in atTop, ν B / 2 < μ n (p n ⁻¹' B ∩ K n) := fun {B} hB hνB hfr ↦ by
    have hlt : ν B * (3 / 4) < ν B := by
      rw [mul_comm]
      exact (ENNReal.mul_lt_mul_left hνB.ne' (measure_ne_top ν B) (by
        rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num)).trans_eq (one_mul _)
    filter_upwards [(ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        hweak hfr).eventually (lt_mem_nhds hlt),
      ((ENNReal.continuous_ofReal.tendsto 0).comp hε).eventually (by
        simpa only [ENNReal.ofReal_zero] using gt_mem_nhds
          (show (0 : ℝ≥0∞) < ν B / 4 from ENNReal.div_pos hνB.ne' ENNReal.ofNat_ne_top))]
      with n h1 h2
    have hpre : μ n (p n ⁻¹' B) ≤ μ n (p n ⁻¹' B ∩ K n) + μ n (K n)ᶜ :=
      (measure_mono fun x hx ↦ (em (x ∈ K n)).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr).trans
        (measure_union_le _ _)
    change ν B * (3 / 4) < ((μ n).map (p n)) B at h1; rw [Measure.map_apply (hp n) hB] at h1
    have h3 : ν B / 2 + ν B / 4 = ν B * (3 / 4) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]; congr 1
      rw [← one_div, ← one_div, show (1 : ℝ≥0∞) / 2 = 2 / 4 from by
        rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num, ← ENNReal.add_div]; norm_num
    exact (ENNReal.add_lt_add_iff_right (ENNReal.div_ne_top (measure_ne_top ν B) (by norm_num))).mp
      <| h3.symm ▸ h1.trans_le (hpre.trans (add_le_add le_rfl ((hKc n).trans h2.le)))
  set gap := r - ((setInfEdist B₀ B₁).toReal + 2 * δ); have hgap : 0 < gap := sub_pos.mpr hr
  set mmin := min (ν B₀ / 2) (ν B₁ / 2)
  have hmmin_pos : 0 < mmin := lt_min (ENNReal.div_pos hν₀.ne' ENNReal.ofNat_ne_top)
    (ENNReal.div_pos hν₁.ne' ENNReal.ofNat_ne_top)
  filter_upwards [hmass_lim hB₀ hν₀ hfr₀, hmass_lim hB₁ hν₁ hfr₁,
    (hε.const_mul 3).eventually (by simpa only [mul_zero] using gt_mem_nhds hgap),
    ((ENNReal.continuous_ofReal.tendsto 0).comp hε).eventually (by
      simpa only [ENNReal.ofReal_zero] using
        gt_mem_nhds (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη0).ne' hmmin_pos.ne'))]
    with n hm₀ hm₁ hε1 hε2
  set C₀ : Set (X n) := p n ⁻¹' B₀ ∩ K n; set C₁ : Set (X n) := p n ⁻¹' B₁ ∩ K n
  have hC₀_meas : MeasurableSet C₀ := (hp n hB₀).inter (hK n)
  have hC₁_meas : MeasurableSet C₁ := (hp n hB₁).inter (hK n)
  have hm₀_pos : 0 < μ n C₀ := (ENNReal.div_pos hν₀.ne' ENNReal.ofNat_ne_top).trans hm₀
  have hm₁_pos : 0 < μ n C₁ := (ENNReal.div_pos hν₁.ne' ENNReal.ofNat_ne_top).trans hm₁
  have hsep : setInfEdist B₀ B₁ - ENNReal.ofReal (ε n) ≤ setInfEdist C₀ C₁ :=
    le_setInfEdist_iff.mpr fun x₀ hx₀ x₁ hx₁ ↦ tsub_le_iff_right.mpr <|
      (setInfEdist_le_edist (show p n x₀ ∈ B₀ from hx₀.1)
        (show p n x₁ ∈ B₁ from hx₁.1)).trans <| by
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg (hε0 n).le]
          exact ENNReal.ofReal_le_ofReal (hLip n x₀ hx₀.2 x₁ hx₁.2)
  refine ⟨hsep, ?_⟩
  let μ₀ : Measure (X n) := (μ n)[|C₀]; let μ₁ : Measure (X n) := (μ n)[|C₁]
  have : IsProbabilityMeasure μ₀ := ProbabilityTheory.cond_isProbabilityMeasure hm₀_pos.ne'
  have : IsProbabilityMeasure μ₁ := ProbabilityTheory.cond_isProbabilityMeasure hm₁_pos.ne'
  have hstr : ∀ A : Set (X n), MeasurableSet A →
      μ₀ A ≤ μ₁ (Metric.thickening r A) + ENNReal.ofReal η := fun A hA ↦ by
    by_cases hA_small : μ₀ A ≤ ENNReal.ofReal η; · exact hA_small.trans le_add_self
    have hA_big : ENNReal.ofReal η < μ₀ A := not_le.mp hA_small
    rw [ProbabilityTheory.cond_apply hC₀_meas] at hA_big
    have hA_mass : ENNReal.ofReal (ε n) < μ n (C₀ ∩ A) :=
      (hε2.trans_le (mul_le_mul_right ((min_le_left _ _).trans hm₀.le) _)).trans <| by
        have hlt := ENNReal.mul_lt_mul_left hm₀_pos.ne' (measure_ne_top (μ n) C₀) hA_big
        rwa [mul_comm (((μ n) C₀)⁻¹), mul_assoc,
          ENNReal.inv_mul_cancel hm₀_pos.ne' (measure_ne_top _ _), mul_one] at hlt
    let fA : X n → ℝ := fun x ↦ Metric.infDist x (C₀ ∩ A)
    set M := min (ENNReal.ofReal (gap / 3)) (min (μ n (C₀ ∩ A)) (ENNReal.ofReal η * μ n C₁))
    obtain ⟨_, ⟨g', hg', rfl⟩, hkf'⟩ := by
      simpa only [iInf_lt_iff, exists_prop] using
        (le_iSup₂ (f := fun u (_ : u ∈ {f : X n → ℝ | LipschitzWith 1 f}) ↦
          ⨅ v ∈ (· ∘ p n) '' {g : Y → ℝ | LipschitzWith 1 g}, kyFanEDist (μ n) u v)
          fA (Metric.lipschitz_infDist_pt (C₀ ∩ A))).trans_lt
            (((le_max_left _ _).trans (hkf n)).trans_lt (lt_min
              ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
              (lt_min hA_mass
                (hε2.trans_le (mul_le_mul_right ((min_le_right _ _).trans hm₁.le) _))) :
              ENNReal.ofReal (ε n) < M))
    have hbad_lt : μ n {x | ENNReal.ofReal (gap / 3) < edist (fA x) (g' (p n x))} <
        min (μ n (C₀ ∩ A)) (ENNReal.ofReal η * μ n C₁) :=
      (measure_mono fun x hx ↦ (hkf'.trans_le (min_le_left _ _)).trans hx).trans_lt
        ((measure_edist_gt_le_kyFanEDist (μ n) fA (g' ∘ p n)).trans_lt
          (hkf'.trans_le (min_le_right _ _)))
    obtain ⟨x₀, hx₀, hx₀_good⟩ : ∃ x₀ ∈ C₀ ∩ A, dist (fA x₀) (g' (p n x₀)) ≤ gap / 3 := by
      by_contra hno; push Not at hno
      exact (not_le.mpr (hbad_lt.trans_le (min_le_left _ _))) (measure_mono fun x hx ↦ by
        rw [mem_ofPred_eq, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) (hno x hx))).mpr (hno x hx))
    have hg'x₀ : g' (p n x₀) ≤ gap / 3 := by
      dsimp only [fA] at hx₀_good
      rw [Metric.infDist_zero_of_mem hx₀, Real.dist_eq, zero_sub, abs_neg] at hx₀_good
      exact (le_abs_self _).trans hx₀_good
    have hsub_thick : C₁ \ Metric.thickening r A ⊆
        {x | ENNReal.ofReal (gap / 3) < edist (fA x) (g' (p n x))} := fun x₁ ⟨hx₁, hnot⟩ ↦ by
      by_contra hle; simp only [mem_ofPred_eq, not_lt, edist_dist] at hle
      have h1 : fA x₁ - g' (p n x₁) ≤ gap / 3 := (le_abs_self _).trans <| by
        rw [← Real.dist_eq]; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      have hlip : g' (p n x₁) - g' (p n x₀) ≤ dist (p n x₀) (p n x₁) := by
        rw [dist_comm]; exact (le_abs_self _).trans
          (by simpa [Real.dist_eq] using hg'.dist_le_mul (p n x₁) (p n x₀))
      obtain ⟨w, hw, hwx₁⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp (show fA x₁ < r by
        have := hdist_B (p n x₀) hx₀.1.1 (p n x₁) hx₁.1; dsimp only [gap] at h1 hgap; linarith)
      exact hnot (Metric.mem_thickening_iff.mpr ⟨w, hw.2, hwx₁⟩)
    calc μ₀ A ≤ 1 := prob_le_one
      _ = μ₁ (Metric.thickening r A) + μ₁ (Metric.thickening r A)ᶜ := by
          rw [measure_add_measure_compl Metric.isOpen_thickening.measurableSet, measure_univ]
      _ ≤ μ₁ (Metric.thickening r A) + ENNReal.ofReal η := add_le_add le_rfl (by
          rw [ProbabilityTheory.cond_apply hC₁_meas]
          have := mul_le_mul_right ((measure_mono hsub_thick).trans_lt
            (hbad_lt.trans_le (min_le_right _ _))).le (μ n C₁)⁻¹
          rwa [mul_comm (ENNReal.ofReal η), ← mul_assoc,
            ENNReal.inv_mul_cancel hm₁_pos.ne' (measure_ne_top _ _), one_mul] at this)
  obtain ⟨π, hπ, hπ_bad⟩ := exists_isCoupling_dist_gt_le_of_thickening hη0.le hstr
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let R : Set (X n × X n) := {z | dist z.1 z.2 ≤ r}
  have hR_meas : MeasurableSet R := measurableSet_le continuous_dist.measurable measurable_const
  have hR_mass : 1 - ENNReal.ofReal η ≤ π R := tsub_le_iff_right.mpr <| by
    rw [← measure_univ (μ := π), ← measure_add_measure_compl hR_meas,
      show Rᶜ = {z : X n × X n | r < dist z.1 z.2} by ext z; simp [R, not_le]]
    exact add_le_add le_rfl hπ_bad
  have : IsProbabilityMeasure (π[|R]) := ProbabilityTheory.cond_isProbabilityMeasure
    (lt_of_lt_of_le (tsub_pos_of_lt <| by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hη1)
      hR_mass).ne'
  have hπ₀₁_le : π[|R] ≤ (1 - ENNReal.ofReal η)⁻¹ • π := Measure.le_iff.mpr fun s _ ↦ by
    rw [ProbabilityTheory.cond_apply hR_meas, smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr hR_mass) (measure_mono inter_subset_right)
  have hξ₀_le : (π[|R]).fst ≤ (1 - ENNReal.ofReal η)⁻¹ • μ₀ :=
    (Measure.map_mono hπ₀₁_le measurable_fst).trans_eq <| by
      rw [Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst, hπ.fst_eq]
  have hξ₁_le : (π[|R]).snd ≤ (1 - ENNReal.ofReal η)⁻¹ • μ₁ :=
    (Measure.map_mono hπ₀₁_le measurable_snd).trans_eq <| by
      rw [Measure.map_smul _ measurable_snd.aemeasurable, ← Measure.snd, hπ.snd_eq]
  have hπ₀₁_zero : (π[|R]) {z : X n × X n | r < dist z.1 z.2} = 0 := by
    rw [ProbabilityTheory.cond_apply hR_meas,
      show R ∩ {z : X n × X n | r < dist z.1 z.2} = ∅ by
        ext z; simp only [R, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h ↦ not_lt.mpr h, measure_empty, mul_zero]
  refine ⟨(π[|R]).fst, (π[|R]).snd, π[|R], inferInstance, inferInstance, ⟨rfl, rfl⟩,
    hξ₀_le, hξ₁_le, hπ₀₁_zero, ?_, ?_⟩
  · refine TauCeti.le_wassersteinEDist fun τ hτ ↦ ?_
    have hcompl : ∀ {ξ : Measure (X n)} {C : Set (X n)}, MeasurableSet C →
        ξ ≤ (1 - ENNReal.ofReal η)⁻¹ • (μ n)[|C] → ξ Cᶜ = 0 := fun {ξ C} hC hξ ↦
      nonpos_iff_eq_zero.mp <| (hξ Cᶜ).trans_eq <| by
        rw [smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply hC,
          inter_compl_self, measure_empty, mul_zero, mul_zero]
    have hae : ∀ᵐ z ∂τ, ‖setInfEdist B₀ B₁ - ENNReal.ofReal (ε n)‖ₑ ≤ ‖edist z.1 z.2‖ₑ := by
      rw [ae_iff]; refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null
        (show τ (Prod.fst ⁻¹' C₀ᶜ) = 0 by
          rw [← Measure.map_apply measurable_fst hC₀_meas.compl, ← Measure.fst, hτ.fst_eq]
          exact hcompl hC₀_meas hξ₀_le)
        (show τ (Prod.snd ⁻¹' C₁ᶜ) = 0 by
          rw [← Measure.map_apply measurable_snd hC₁_meas.compl, ← Measure.snd, hτ.snd_eq]
          exact hcompl hC₁_meas hξ₁_le))
      simp only [mem_ofPred_eq, eNorm_eq_self, not_le] at hz; by_contra hmem
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hmem
      exact (not_le.mpr hz) (hsep.trans (setInfEdist_le_edist hmem.1 hmem.2))
    have : IsProbabilityMeasure τ := hτ.isProbabilityMeasure
    exact (eLpNorm_mono_eNorm_ae aestronglyMeasurable_const hae).trans_eq' <| by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero τ), measure_univ,
        ENNReal.one_rpow, mul_one, eNorm_eq_self]
  · refine (TauCeti.wassersteinEDist_le (⟨rfl, rfl⟩ : TauCeti.IsCoupling (π[|R]) _ _) 2).trans ?_
    have hae : ∀ᵐ z ∂(π[|R]), ‖edist z.1 z.2‖ₑ ≤ ‖ENNReal.ofReal r‖ₑ := by
      rw [ae_iff]; refine measure_mono_null (fun z hz ↦ ?_) hπ₀₁_zero
      simp only [mem_ofPred_eq, eNorm_eq_self, not_le, edist_dist] at hz ⊢
      by_contra h; exact (not_le.mpr hz) (ENNReal.ofReal_le_ofReal (not_lt.mp h))
    exact (eLpNorm_mono_eNorm_ae continuous_edist.aestronglyMeasurable hae).trans <| by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, eNorm_eq_self]

end FunanoShioyaLift

end MeasureTheory
