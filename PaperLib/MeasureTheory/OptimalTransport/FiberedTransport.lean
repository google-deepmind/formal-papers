/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Fibered and Pushforward Optimal Transport

This module establishes general optimal transport identities on standard Borel and Polish spaces:

* `MeasureTheory.fiberedCost`: the diagonal-fibered extended cost on `(Z × X) × (Z × Y)` equal
  to `c (x, y)` when `z = z'` and `⊤` otherwise.
* `MeasureTheory.transportCost_triangle`: triangle inequality for `TauCeti.transportCost` on
  standard Borel spaces under a subadditive cost.
* `MeasureTheory.transportCost_map_eq_iInf_kernel`: pushforward optimal transport representation
  expressing `TauCeti.transportCost c μ (ν.map G)` as the infimum of
  `∫⁻ p, c (p.1, G p.2) ∂(μ ⊗ₘ Q)` over Markov kernels `Q : Kernel X U` satisfying `Q ∘ₘ μ = ν`.
* `MeasureTheory.exists_isOptimalCoupling_kernel`: measurable selection of `c`-optimal couplings
  for a pair of Markov kernels into Polish Borel spaces.
* `MeasureTheory.transportCost_fiberedCost_eq_lintegral`: diagonal-fibered optimal transport
  identity equating `TauCeti.transportCost (fiberedCost c) (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂)` with the
  fiberwise integral `∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ`.
* `MeasureTheory.transportCost_add_compProd_le`: upper bound on joint transport cost under a
  separable additive cost by the fiberwise optimal transport cost.
* `MeasureTheory.transportCost_bind_left_le`: convexity of optimal transport cost in the first
  marginal under Markov kernel mixing.

## Source correspondence

* C. Villani, *Optimal Transport: Old and New*, Springer, 2009, Theorem 4.8 and Corollary 5.22.
* I. Tolstikhin, O. Bousquet, S. Gelly, B. Schölkopf, *Wasserstein Auto-Encoders*, ICLR 2018,
  Theorem 1.

## References

* Mohammad Al-Jarrah, Michele Martino, Marcus Yim, Bamdad Hosseini, Amirhossein Taghvaei,
  *Conditional Sampling via Wasserstein Autoencoders and Triangular Transport*, arXiv:2604.02644
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section FiberedCost

variable {Z X Y : Type*}

/-- The diagonal-fibered cost on `(Z × X) × (Z × Y)` induced by `c : X × Y → ℝ≥0∞`, equal to
`c (x, y)` on matching fibers `z = z'` and `⊤` off the diagonal. -/
@[expose] noncomputable def fiberedCost [DecidableEq Z] (c : X × Y → ℝ≥0∞)
    (p : (Z × X) × (Z × Y)) : ℝ≥0∞ :=
  if p.1.1 = p.2.1 then c (p.1.2, p.2.2) else ⊤

/-- Definitional unfolding of `MeasureTheory.fiberedCost`. -/
lemma fiberedCost_def [DecidableEq Z] (c : X × Y → ℝ≥0∞) (p : (Z × X) × (Z × Y)) :
    fiberedCost c p = if p.1.1 = p.2.1 then c (p.1.2, p.2.2) else ⊤ :=
  rfl

/-- Evaluation of `MeasureTheory.fiberedCost` on matching `Z`-coordinates. -/
@[simp]
lemma fiberedCost_same [DecidableEq Z] (c : X × Y → ℝ≥0∞) (z : Z) (x : X) (y : Y) :
    fiberedCost c ((z, x), (z, y)) = c (x, y) := by
  simp [fiberedCost]

/-- Evaluation of `MeasureTheory.fiberedCost` on distinct `Z`-coordinates. -/
@[simp]
lemma fiberedCost_ne [DecidableEq Z] (c : X × Y → ℝ≥0∞) {z z' : Z} (h : z ≠ z') (x : X) (y : Y) :
    fiberedCost c ((z, x), (z', y)) = ⊤ := by
  simp [fiberedCost, h]

/-- Measurability of `MeasureTheory.fiberedCost` when `Z` has measurable diagonal and `c` is
measurable. -/
lemma measurable_fiberedCost [DecidableEq Z] [MeasurableSpace Z] [MeasurableEq Z]
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ≥0∞} (hc : Measurable c) :
    Measurable (fiberedCost (Z := Z) c) := by
  unfold fiberedCost
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)
  · exact hc.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))

end FiberedCost

section Triangle

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Triangle inequality for `TauCeti.transportCost`.** If `c : X × X → ℝ≥0∞` is measurable and
satisfies `c (x₁, x₃) ≤ c (x₁, x₂) + c (x₂, x₃)` everywhere, then `TauCeti.transportCost c`
satisfies the triangle inequality across probability measures on a standard Borel space. -/
theorem transportCost_triangle {c : X × X → ℝ≥0∞} (hc : Measurable c)
    (htri : ∀ x₁ x₂ x₃ : X, c (x₁, x₃) ≤ c (x₁, x₂) + c (x₂, x₃))
    (μ₁ μ₂ μ₃ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    TauCeti.transportCost c μ₁ μ₃ ≤
      TauCeti.transportCost c μ₁ μ₂ + TauCeti.transportCost c μ₂ μ₃ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have h12_lt : TauCeti.transportCost c μ₁ μ₂ <
      TauCeti.transportCost c μ₁ μ₂ + ENNReal.ofReal (ε / 2) :=
    ENNReal.lt_add_right (ne_top_of_le_ne_top hfin.ne le_self_add)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have h23_lt : TauCeti.transportCost c μ₂ μ₃ <
      TauCeti.transportCost c μ₂ μ₃ + ENNReal.ofReal (ε / 2) :=
    ENNReal.lt_add_right (ne_top_of_le_ne_top hfin.ne le_add_self)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨π₁₂, hπ₁₂, hc₁₂⟩ := TauCeti.transportCost_lt_iff.mp h12_lt
  obtain ⟨π₂₃, hπ₂₃, hc₂₃⟩ := TauCeti.transportCost_lt_iff.mp h23_lt
  have : IsProbabilityMeasure π₁₂ := hπ₁₂.isProbabilityMeasure
  have : IsProbabilityMeasure π₂₃ := hπ₂₃.isProbabilityMeasure
  have hglue : ∃ γ : Measure (X × X × X),
      γ.map (Prod.map id Prod.fst) = π₁₂ ∧ γ.snd = π₂₃ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁₂ π₂₃
      (hπ₁₂.snd_eq.trans hπ₂₃.fst_eq.symm)
  obtain ⟨ζ, hζ_fst, hζ_snd, hζ_cost⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue hglue hc hc htri
  have hζ : TauCeti.IsCoupling ζ μ₁ μ₃ :=
    ⟨hζ_fst.trans hπ₁₂.fst_eq, hζ_snd.trans hπ₂₃.snd_eq⟩
  calc
    TauCeti.transportCost c μ₁ μ₃ ≤ ∫⁻ z, c z ∂ζ :=
      TauCeti.transportCost_le_lintegral hζ c
    _ ≤ ∫⁻ z, c z ∂π₁₂ + ∫⁻ z, c z ∂π₂₃ := hζ_cost
    _ ≤ (TauCeti.transportCost c μ₁ μ₂ + ENNReal.ofReal (ε / 2)) +
          (TauCeti.transportCost c μ₂ μ₃ + ENNReal.ofReal (ε / 2)) :=
      add_le_add hc₁₂.le hc₂₃.le
    _ = TauCeti.transportCost c μ₁ μ₂ + TauCeti.transportCost c μ₂ μ₃ +
          (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by
      ac_rfl
    _ = TauCeti.transportCost c μ₁ μ₂ + TauCeti.transportCost c μ₂ μ₃ + (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add (half_pos (NNReal.coe_pos.mpr hε)).le
          (half_pos (NNReal.coe_pos.mpr hε)).le,
        add_halves, ENNReal.ofReal_coe_nnreal]

end Triangle

section PushforwardRepresentation

variable {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]

private lemma pushforward_coupling_of_kernel {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure U} {G : U → Y} (hG : Measurable G)
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) (Q : Kernel X U) [IsMarkovKernel Q]
    (hQ : Q ∘ₘ μ = ν) :
    TauCeti.transportCost c μ (ν.map G) ≤ ∫⁻ p : X × U, c (p.1, G p.2) ∂(μ ⊗ₘ Q) := by
  have hcoup : TauCeti.IsCoupling (μ ⊗ₘ Q) μ ν := by
    rw [← hQ]
    exact TauCeti.isCoupling_compProd μ Q
  have hmap : TauCeti.IsCoupling ((μ ⊗ₘ Q).map (Prod.map id G)) μ (ν.map G) :=
    hcoup.map_right hG
  calc
    TauCeti.transportCost c μ (ν.map G) ≤ ∫⁻ z, c z ∂((μ ⊗ₘ Q).map (Prod.map id G)) :=
      TauCeti.transportCost_le_lintegral hmap c
    _ = ∫⁻ p : X × U, c (p.1, G p.2) ∂(μ ⊗ₘ Q) :=
      lintegral_map hc (measurable_id.prodMap hG)

private lemma exists_kernel_of_pushforward_coupling
    [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure U} [IsProbabilityMeasure ν] {G : U → Y} (hG : Measurable G)
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) {π : Measure (X × Y)}
    (hπ : TauCeti.IsCoupling π μ (ν.map G)) :
    ∃ (Q : Kernel X U) (_ : IsMarkovKernel Q),
      Q ∘ₘ μ = ν ∧ ∫⁻ p : X × U, c (p.1, G p.2) ∂(μ ⊗ₘ Q) ≤ ∫⁻ z, c z ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let π' : Measure (Y × X) := π.map Prod.swap
  let η : Measure (U × Y) := TauCeti.graphPlan G ν
  let η' : Measure (Y × U) := η.map Prod.swap
  have hπ'_fst : π'.fst = ν.map G := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    exact hπ.snd_eq
  have hπ'_snd : π'.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    exact hπ.fst_eq
  have hη'_fst : η'.fst = ν.map G := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    exact TauCeti.snd_graphPlan hG.aemeasurable
  have hη'_snd : η'.snd = ν := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    exact TauCeti.fst_graphPlan hG.aemeasurable
  obtain ⟨Γ₃, hΓ₃_yx, hΓ₃_yu⟩ :=
    MeasureTheory.Measure.exists_glue_of_fst_eq (π := π') (ρ := η') (hπ'_fst.trans hη'_fst.symm)
  let Γ : Measure (X × U) := Γ₃.map Prod.snd
  have hΓ_fst : Γ.fst = μ := by
    have h1 : (Γ₃.map (Prod.map id Prod.fst)).snd = Γ.fst := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst),
        Measure.fst, Measure.map_map measurable_fst measurable_snd]
      rfl
    rw [← h1, hΓ₃_yx, hπ'_snd]
  have hΓ_snd : Γ.snd = ν := by
    have h1 : (Γ₃.map (Prod.map id Prod.snd)).snd = Γ.snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd),
        Measure.snd, Measure.map_map measurable_snd measurable_snd]
      rfl
    rw [← h1, hΓ₃_yu, hη'_snd]
  have hΓ_coup : TauCeti.IsCoupling Γ μ ν := ⟨hΓ_fst, hΓ_snd⟩
  have : IsProbabilityMeasure Γ := hΓ_coup.isProbabilityMeasure
  have hae_η : ∀ᵐ q ∂η', q.1 = G q.2 := by
    have h0 : ∀ᵐ z ∂η, z.2 = G z.1 := TauCeti.ae_snd_eq_graphPlan hG.aemeasurable
    exact ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun measurable_fst (hG.comp measurable_snd)) |>.mpr h0
  have hae_Γ₃ : ∀ᵐ w ∂Γ₃, w.1 = G w.2.2 := by
    have hmeas_proj : Measurable (Prod.map (id : Y → Y) (Prod.snd : X × U → U)) :=
      measurable_id.prodMap measurable_snd
    have hmeas_eq : MeasurableSet {q : Y × U | q.1 = G q.2} :=
      measurableSet_eq_fun measurable_fst (hG.comp measurable_snd)
    have h1 : ∀ᵐ q ∂(Γ₃.map (Prod.map (id : Y → Y) (Prod.snd : X × U → U))),
        q ∈ {q : Y × U | q.1 = G q.2} := by
      rw [hΓ₃_yu]
      exact hae_η
    exact (ae_map_iff hmeas_proj.aemeasurable hmeas_eq).mp h1
  have hcost_eq : ∫⁻ p : X × U, c (p.1, G p.2) ∂Γ = ∫⁻ z, c z ∂π := by
    have hmap_eq : ∫⁻ p : X × U, c (p.1, G p.2) ∂Γ =
        ∫⁻ w : Y × X × U, c (w.2.1, G w.2.2) ∂Γ₃ := by
      dsimp only [Γ]
      simpa only [Function.comp_apply] using
        lintegral_map (hc.comp (measurable_fst.prodMk (hG.comp measurable_snd))) measurable_snd
    rw [hmap_eq]
    have hcongr : (fun w : Y × X × U ↦ c (w.2.1, G w.2.2)) =ᵐ[Γ₃]
        fun w : Y × X × U ↦ c (w.2.1, w.1) :=
      hae_Γ₃.mono fun w hw ↦ by simp [hw]
    rw [lintegral_congr_ae hcongr]
    have h2 : ∫⁻ w : Y × X × U, c (w.2.1, w.1) ∂Γ₃ =
        ∫⁻ q : Y × X, c (q.2, q.1) ∂(Γ₃.map (Prod.map id Prod.fst)) := by
      rw [lintegral_map (f := fun q : Y × X ↦ c (q.2, q.1))
        (hc.comp (measurable_snd.prodMk measurable_fst))
        (measurable_id.prodMap measurable_fst)]
      rfl
    rw [h2, hΓ₃_yx]
    dsimp only [π']
    rw [lintegral_map (f := fun q : Y × X ↦ c (q.2, q.1))
      (hc.comp (measurable_snd.prodMk measurable_fst)) measurable_swap]
    rfl
  refine ⟨Γ.condKernel, inferInstance, hΓ_coup.condKernel_comp, ?_⟩
  rw [hΓ_coup.compProd_condKernel]
  exact hcost_eq.le

/-- **Pushforward coupling representation (Wasserstein Autoencoder identity).** For probability
measures `μ` on a measurable space `X` and `ν` on a nonempty standard Borel space `U`, a
measurable map `G : U → Y` into a standard Borel space `Y`, and a measurable cost
`c : X × Y → ℝ≥0∞`, the optimal transport cost between `μ` and `ν.map G` equals the infimum of
`∫⁻ p, c (p.1, G p.2) ∂(μ ⊗ₘ Q)` over all Markov kernels `Q : Kernel X U` satisfying
`Q ∘ₘ μ = ν`. -/
theorem transportCost_map_eq_iInf_kernel
    [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure U} [IsProbabilityMeasure ν] {G : U → Y} (hG : Measurable G)
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) :
    TauCeti.transportCost c μ (ν.map G) =
      ⨅ (Q : Kernel X U) (_ : IsMarkovKernel Q) (_ : Q ∘ₘ μ = ν),
        ∫⁻ p : X × U, c (p.1, G p.2) ∂(μ ⊗ₘ Q) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦ ?_
    exact pushforward_coupling_of_kernel hG hc Q hQ
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    obtain ⟨Q, hQ_markov, hQ_comp, hQ_cost⟩ :=
      exists_kernel_of_pushforward_coupling hG hc hπ
    exact (iInf_le_of_le Q (iInf_le_of_le hQ_markov (iInf_le_of_le hQ_comp le_rfl))).trans hQ_cost

end PushforwardRepresentation

section MeasurableOptimalKernel

variable {Z X Y : Type*} [MeasurableSpace Z]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Measurability of the fiberwise optimal transport cost
`z ↦ TauCeti.transportCost c (κ₁ z) (κ₂ z)` for Markov kernels `κ₁, κ₂` into Polish Borel
spaces and a lower semicontinuous cost `c`. -/
theorem measurable_transportCost_kernel {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂] :
    Measurable fun z : Z ↦ TauCeti.transportCost c (κ₁ z) (κ₂ z) := by
  have : BorelSpace (ProbabilityMeasure X) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have : BorelSpace (ProbabilityMeasure Y) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have hlsc : LowerSemicontinuous fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      TauCeti.transportCost c q.1.toMeasure q.2.toMeasure :=
    TauCeti.lowerSemicontinuous_transportCost hc
  have hmeas_pair : Measurable fun z : Z ↦
      (ProbabilityTheory.Kernel.probabilityMeasure κ₁ z,
        ProbabilityTheory.Kernel.probabilityMeasure κ₂ z) :=
    (ProbabilityTheory.Kernel.measurable_probabilityMeasure κ₁).prodMk
      (ProbabilityTheory.Kernel.measurable_probabilityMeasure κ₂)
  convert hlsc.measurable.comp hmeas_pair using 1
  funext z
  simp [ProbabilityTheory.Kernel.probabilityMeasure_toMeasure]

private def optimalPlanSet (c : X × Y → ℝ≥0∞) (κ₁ : Kernel Z X)
    (κ₂ : Kernel Z Y) (z : Z) : Set (ProbabilityMeasure (X × Y)) :=
  {π : ProbabilityMeasure (X × Y) | TauCeti.IsOptimalCoupling c π.toMeasure (κ₁ z) (κ₂ z)}

private lemma optimalPlanSet_nonempty {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂] (z : Z) :
    (optimalPlanSet c κ₁ κ₂ z).Nonempty := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_coupling_isOptimalCoupling
    (ProbabilityTheory.Kernel.probabilityMeasure κ₁ z)
    (ProbabilityTheory.Kernel.probabilityMeasure κ₂ z) hc
  exact ⟨π.val, by simpa [optimalPlanSet, ProbabilityTheory.Kernel.probabilityMeasure_toMeasure]
    using hπ⟩

private lemma optimalPlanSet_isCompact {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂] (z : Z) :
    IsCompact (optimalPlanSet c κ₁ κ₂ z) :=
  TauCeti.isCompact_setOfPred_isOptimalCoupling
    isTightMeasureSet_singleton isTightMeasureSet_singleton hc

private noncomputable def restrictedTransportCost (c : X × Y → ℝ≥0∞)
    (F : Set (ProbabilityMeasure (X × Y)))
    (q : ProbabilityMeasure X × ProbabilityMeasure Y) : ℝ≥0∞ :=
  ⨅ (π : ProbabilityMeasure (X × Y)) (_ : π ∈ F)
    (_ : TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure),
    ∫⁻ w, c w ∂π.toMeasure

private lemma exists_minOn_restricted {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {F : Set (ProbabilityMeasure (X × Y))} (hF : IsClosed F)
    (q : ProbabilityMeasure X × ProbabilityMeasure Y)
    (hne : {π ∈ F | TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure}.Nonempty) :
    ∃ π ∈ F, TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure ∧
      ∫⁻ w, c w ∂π.toMeasure = restrictedTransportCost c F q := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hcomp : IsCompact {π : ProbabilityMeasure (X × Y) |
      π ∈ F ∧ TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure} :=
    (TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace q.1 q.2).inter_left hF
  obtain ⟨π, ⟨hπF, hπc⟩, hπmin⟩ := TauCeti.exists_isMinOn_lintegral hne hcomp hc
  refine ⟨π, hπF, hπc, le_antisymm ?_ ?_⟩
  · refine le_iInf fun σ ↦ le_iInf fun hσF ↦ le_iInf fun hσc ↦ ?_
    exact isMinOn_iff.mp hπmin σ ⟨hσF, hσc⟩
  · exact iInf_le_of_le π (iInf_le_of_le hπF (iInf_le_of_le hπc le_rfl))

private lemma lowerSemicontinuous_restrictedTransportCost {c : X × Y → ℝ≥0∞}
    (hc : LowerSemicontinuous c) {F : Set (ProbabilityMeasure (X × Y))} (hF : IsClosed F) :
    LowerSemicontinuous (restrictedTransportCost c F) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ IsSeqClosed.isClosed ?_
  intro qs q hqs hq
  by_cases ha : a = ⊤
  · simp [ha]
  · have hq₁ : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have hq₂ : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    have hne_n : ∀ n, {π ∈ F |
        TauCeti.IsCoupling π.toMeasure (qs n).1.toMeasure (qs n).2.toMeasure}.Nonempty := by
      intro n
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : restrictedTransportCost c F (qs n) = ⊤ := by
        simp only [restrictedTransportCost]
        refine iInf_eq_top.mpr fun π ↦ iInf_eq_top.mpr fun hπF ↦ iInf_eq_top.mpr fun hπc ↦ ?_
        have hmem : π ∈ ({σ ∈ F |
            TauCeti.IsCoupling σ.toMeasure (qs n).1.toMeasure (qs n).2.toMeasure} :
            Set (ProbabilityMeasure (X × Y))) := ⟨hπF, hπc⟩
        rw [hempty] at hmem
        exact False.elim hmem
      have hle : restrictedTransportCost c F (qs n) ≤ a := hqs n
      rw [htop, top_le_iff] at hle
      exact ha hle
    choose πs hπsF hπsc hπseq using fun n ↦ exists_minOn_restricted hc hF (qs n) (hne_n n)
    have ht₁ : ∃ s ∈ (atTop : Filter ℕ),
        IsTightMeasureSet ((fun n ↦ (qs n).1.toMeasure) '' s) :=
      ⟨univ, univ_mem, by simpa only [Set.image_univ] using
        TauCeti.isTightMeasureSet_range_of_tendsto hq₁⟩
    have ht₂ : ∃ s ∈ (atTop : Filter ℕ),
        IsTightMeasureSet ((fun n ↦ (qs n).2.toMeasure) '' s) :=
      ⟨univ, univ_mem, by simpa only [Set.image_univ] using
        TauCeti.isTightMeasureSet_range_of_tendsto hq₂⟩
    obtain ⟨l'', π, hl'', _, hconv, hπc⟩ :=
      TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet ht₁ ht₂ hq₁ hq₂
        (Eventually.of_forall hπsc)
    have hπF : π ∈ F := hF.mem_of_tendsto hconv (Eventually.of_forall hπsF)
    have hcost_le : ∫⁻ w, c w ∂π.toMeasure ≤ a := by
      have hliminf := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hc hconv
      refine hliminf.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
      rw [hπseq n]
      exact hqs n
    calc
      restrictedTransportCost c F q ≤ ∫⁻ w, c w ∂π.toMeasure :=
        iInf_le_of_le π (iInf_le_of_le hπF (iInf_le_of_le hπc le_rfl))
      _ ≤ a := hcost_le

private lemma isClosed_nonemptyRestrictedCoupling {F : Set (ProbabilityMeasure (X × Y))}
    (hF : IsClosed F) :
    IsClosed {q : ProbabilityMeasure X × ProbabilityMeasure Y |
      {π ∈ F | TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure}.Nonempty} := by
  refine IsSeqClosed.isClosed fun qs q hqs hq ↦ ?_
  have hq₁ : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have hq₂ : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  choose πs hπsF hπsc using hqs
  have ht₁ : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun n ↦ (qs n).1.toMeasure) '' s) :=
    ⟨univ, univ_mem, by simpa only [Set.image_univ] using
      TauCeti.isTightMeasureSet_range_of_tendsto hq₁⟩
  have ht₂ : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun n ↦ (qs n).2.toMeasure) '' s) :=
    ⟨univ, univ_mem, by simpa only [Set.image_univ] using
      TauCeti.isTightMeasureSet_range_of_tendsto hq₂⟩
  obtain ⟨l'', π, hl'', _, hconv, hπc⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet ht₁ ht₂ hq₁ hq₂
      (Eventually.of_forall hπsc)
  exact ⟨π, hF.mem_of_tendsto hconv (Eventually.of_forall hπsF), hπc⟩

private lemma measurableSet_preimage_closed {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂]
    {F : Set (ProbabilityMeasure (X × Y))} (hF : IsClosed F) :
    MeasurableSet (SetValuedMap.preimage (optimalPlanSet c κ₁ κ₂) F) := by
  have : BorelSpace (ProbabilityMeasure X) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have : BorelSpace (ProbabilityMeasure Y) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let : SecondCountableTopology (ProbabilityMeasure X) :=
    MeasureTheory.ProbabilityMeasure.instSecondCountableTopologyOfOpensMeasurableSpace X
  let : SecondCountableTopology (ProbabilityMeasure Y) :=
    MeasureTheory.ProbabilityMeasure.instSecondCountableTopologyOfOpensMeasurableSpace Y
  let q : Z → ProbabilityMeasure X × ProbabilityMeasure Y := fun z ↦
    (ProbabilityTheory.Kernel.probabilityMeasure κ₁ z,
      ProbabilityTheory.Kernel.probabilityMeasure κ₂ z)
  have hq : Measurable q :=
    (ProbabilityTheory.Kernel.measurable_probabilityMeasure κ₁).prodMk
      (ProbabilityTheory.Kernel.measurable_probabilityMeasure κ₂)
  have hset : SetValuedMap.preimage (optimalPlanSet c κ₁ κ₂) F =
      {z : Z | {π ∈ F |
        TauCeti.IsCoupling π.toMeasure (q z).1.toMeasure (q z).2.toMeasure}.Nonempty} ∩
        {z : Z | restrictedTransportCost c F (q z) ≤ TauCeti.transportCost c (κ₁ z) (κ₂ z)} := by
    ext z
    simp only [SetValuedMap.mem_preimage_iff, optimalPlanSet, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨π, hπopt, hπF⟩
      have hπc : TauCeti.IsCoupling π.toMeasure (q z).1.toMeasure (q z).2.toMeasure := by
        simpa [q, ProbabilityTheory.Kernel.probabilityMeasure_toMeasure] using hπopt.toIsCoupling
      refine ⟨⟨π, hπF, hπc⟩, ?_⟩
      calc
        restrictedTransportCost c F (q z) ≤ ∫⁻ w, c w ∂π.toMeasure :=
          iInf_le_of_le π (iInf_le_of_le hπF (iInf_le_of_le hπc le_rfl))
        _ = TauCeti.transportCost c (κ₁ z) (κ₂ z) := hπopt.lintegral_eq
    · rintro ⟨hne, hle⟩
      obtain ⟨π, hπF, hπc, hπeq⟩ := exists_minOn_restricted hc hF (q z) hne
      have hπc' : TauCeti.IsCoupling π.toMeasure (κ₁ z) (κ₂ z) := by
        simpa [q, ProbabilityTheory.Kernel.probabilityMeasure_toMeasure] using hπc
      have hopt : TauCeti.IsOptimalCoupling c π.toMeasure (κ₁ z) (κ₂ z) :=
        ⟨hπc', le_antisymm (hπeq.trans_le hle) (TauCeti.transportCost_le_lintegral hπc' c)⟩
      exact ⟨π, hopt, hπF⟩
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact hq (isClosed_nonemptyRestrictedCoupling hF).measurableSet
  · exact measurableSet_le ((lowerSemicontinuous_restrictedTransportCost hc hF).measurable.comp hq)
      (measurable_transportCost_kernel hc κ₁ κ₂)

private lemma isEffrosMeasurable_optimalPlanSet {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂] :
    IsEffrosMeasurable (optimalPlanSet c κ₁ κ₂) := by
  intro U hU
  let : TopologicalSpace.SeparableSpace (ProbabilityMeasure (X × Y)) :=
    MeasureTheory.ProbabilityMeasure.instSeparableSpaceOfOpensMeasurableSpace (X × Y)
  let : SecondCountableTopology (ProbabilityMeasure (X × Y)) :=
    MeasureTheory.ProbabilityMeasure.instSecondCountableTopologyOfOpensMeasurableSpace (X × Y)
  let : MetricSpace (ProbabilityMeasure (X × Y)) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (X × Y))
  obtain ⟨D, hD_count, hD_dense⟩ :=
    (inferInstance : TopologicalSpace.SeparableSpace (ProbabilityMeasure (X × Y)))
  let B : Set (ProbabilityMeasure (X × Y) × ℚ) :=
    {p | p.1 ∈ D ∧ 0 < p.2 ∧ Metric.closedBall p.1 (p.2 : ℝ) ⊆ U}
  have hB_count : B.Countable :=
    (hD_count.prod countable_univ).mono fun p hp ↦ Set.mk_mem_prod hp.1 (Set.mem_univ _)
  have hU_eq : U = ⋃ p ∈ B, Metric.closedBall p.1 (p.2 : ℝ) := by
    ext π
    simp only [mem_iUnion, exists_prop, B, mem_ofPred_eq]
    constructor
    · intro hπU
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU π hπU
      obtain ⟨r, hr_pos, hr_lt⟩ := exists_rat_btwn (half_pos hε_pos)
      obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense π) (r : ℝ) hr_pos
      refine ⟨(d, r), ⟨hdD, Rat.cast_pos.mp hr_pos, ?_⟩, ?_⟩
      · intro σ hσ
        apply hball
        rw [Metric.mem_ball]
        calc
          dist σ π ≤ dist σ d + dist d π := dist_triangle σ d π
          _ ≤ (r : ℝ) + dist π d := by
            rw [dist_comm d π]
            exact add_le_add (Metric.mem_closedBall.mp hσ) le_rfl
          _ < (r : ℝ) + (r : ℝ) := add_lt_add_right hdist (r : ℝ)
          _ < ε / 2 + ε / 2 := add_lt_add hr_lt hr_lt
          _ = ε := add_halves ε
      · dsimp only
        rw [Metric.mem_closedBall]
        exact hdist.le
    · rintro ⟨⟨d, r⟩, ⟨_, _, hsub⟩, hπ⟩
      exact hsub hπ
  have hpre : SetValuedMap.preimage (optimalPlanSet c κ₁ κ₂) U =
      ⋃ p : B,
        SetValuedMap.preimage (optimalPlanSet c κ₁ κ₂) (Metric.closedBall p.val.1
            (p.val.2 : ℝ)) := by
    ext z
    simp only [SetValuedMap.mem_preimage_iff, mem_iUnion]
    constructor
    · rintro ⟨π, hπ, hπU⟩
      rw [hU_eq, mem_iUnion₂] at hπU
      obtain ⟨q, hB, hball⟩ := hπU
      exact ⟨⟨q, hB⟩, π, hπ, hball⟩
    · rintro ⟨⟨q, hB⟩, π, hπ, hball⟩
      refine ⟨π, hπ, ?_⟩
      rw [hU_eq, mem_iUnion₂]
      exact ⟨q, hB, hball⟩
  have : Countable B := hB_count.to_subtype
  rw [hpre]
  exact MeasurableSet.iUnion fun p : B ↦
    measurableSet_preimage_closed hc κ₁ κ₂ Metric.isClosed_closedBall

/-- **Measurable selection of optimal transport couplings.** Given Markov kernels `κ₁ : Kernel Z X`
and `κ₂ : Kernel Z Y` into Polish Borel spaces and a lower semicontinuous cost
`c : X × Y → ℝ≥0∞`, there exists a Markov kernel `γ : Kernel Z (X × Y)` such that `γ z` is a
`c`-optimal coupling of `κ₁ z` and `κ₂ z` for every `z ∈ Z`. -/
theorem exists_isOptimalCoupling_kernel {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂] :
    ∃ (γ : Kernel Z (X × Y)) (_ : IsMarkovKernel γ),
      ∀ z : Z, TauCeti.IsOptimalCoupling c (γ z) (κ₁ z) (κ₂ z) := by
  let : PolishSpace (ProbabilityMeasure (X × Y)) :=
    MeasureTheory.ProbabilityMeasure.instPolishSpace (X × Y)
  have : BorelSpace (ProbabilityMeasure (X × Y)) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have h_ne := optimalPlanSet_nonempty hc κ₁ κ₂
  have h_closed := fun z ↦ (optimalPlanSet_isCompact hc κ₁ κ₂ z).isClosed
  have h_meas := isEffrosMeasurable_optimalPlanSet hc κ₁ κ₂
  let sel : Z → ProbabilityMeasure (X × Y) := measurableSelection h_ne h_closed h_meas
  have hsel_meas : Measurable sel := measurable_measurableSelection h_ne h_closed h_meas
  let γ : Kernel Z (X × Y) := (TauCeti.Probability.samplingKernel (X × Y)).comap sel hsel_meas
  refine ⟨γ, inferInstance, fun z ↦ ?_⟩
  have hmem := measurableSelection_mem h_ne h_closed h_meas z
  simpa [γ, sel, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply, optimalPlanSet]
    using hmem

end MeasurableOptimalKernel

section FiberedIdentity

variable {Z X Y : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [DecidableEq Z] [MeasurableEq Z]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Diagonal-fibered optimal transport identity.** For a probability measure `μ` on a standard
Borel space `Z`, Markov kernels `κ₁ : Kernel Z X` and `κ₂ : Kernel Z Y` into Polish Borel spaces,
and a lower semicontinuous cost `c : X × Y → ℝ≥0∞`, the optimal transport cost between
`μ ⊗ₘ κ₁` and `μ ⊗ₘ κ₂` under `fiberedCost c` equals
`∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ`. -/
theorem transportCost_fiberedCost_eq_lintegral {μ : Measure Z} [IsProbabilityMeasure μ]
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    TauCeti.transportCost (fiberedCost (Z := Z) c) (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) =
      ∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨γ, hγ_markov, hγ_opt⟩ := exists_isOptimalCoupling_kernel hc κ₁ κ₂
    let diagEmbed : Z × (X × Y) → (Z × X) × (Z × Y) := fun w ↦ ((w.1, w.2.1), (w.1, w.2.2))
    have hdiag_meas : Measurable diagEmbed :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    let Γ : Measure ((Z × X) × (Z × Y)) := (μ ⊗ₘ γ).map diagEmbed
    have hΓ_fst : Γ.fst = μ ⊗ₘ κ₁ := by
      have h1 : Γ.fst = (μ ⊗ₘ γ).map (Prod.map id Prod.fst) := by
        rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]
        rfl
      rw [h1]
      ext s hs
      rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
        Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hs),
        Measure.compProd_apply hs]
      refine lintegral_congr fun z ↦ ?_
      have hfst_z : (γ z).fst = κ₁ z := (hγ_opt z).fst_eq
      rw [← hfst_z, Measure.fst, Measure.map_apply measurable_fst]
      · rfl
      · exact hs.preimage (measurable_prodMk_left)
    have hΓ_snd : Γ.snd = μ ⊗ₘ κ₂ := by
      have h1 : Γ.snd = (μ ⊗ₘ γ).map (Prod.map id Prod.snd) := by
        rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
        rfl
      rw [h1]
      ext s hs
      rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
        Measure.compProd_apply ((measurable_id.prodMap measurable_snd) hs),
        Measure.compProd_apply hs]
      refine lintegral_congr fun z ↦ ?_
      have hsnd_z : (γ z).snd = κ₂ z := (hγ_opt z).snd_eq
      rw [← hsnd_z, Measure.snd, Measure.map_apply measurable_snd]
      · rfl
      · exact hs.preimage (measurable_prodMk_left)
    have hΓ_coup : TauCeti.IsCoupling Γ (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) := ⟨hΓ_fst, hΓ_snd⟩
    calc
      TauCeti.transportCost (fiberedCost (Z := Z) c) (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂)
          ≤ ∫⁻ p, fiberedCost (Z := Z) c p ∂Γ :=
        TauCeti.transportCost_le_lintegral hΓ_coup _
      _ = ∫⁻ w : Z × (X × Y), c w.2 ∂(μ ⊗ₘ γ) := by
        rw [lintegral_map (measurable_fiberedCost hc.measurable) hdiag_meas]
        refine lintegral_congr fun w ↦ ?_
        simp [diagEmbed]
      _ = ∫⁻ z, ∫⁻ p, c p ∂(γ z) ∂μ :=
        Measure.lintegral_compProd (hc.measurable.comp measurable_snd)
      _ = ∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ :=
        lintegral_congr fun z ↦ (hγ_opt z).lintegral_eq
  · refine TauCeti.le_transportCost fun Γ hΓ ↦ ?_
    by_cases hfin : ∫⁻ p, fiberedCost (Z := Z) c p ∂Γ = ⊤
    · simp [hfin]
    · have : IsProbabilityMeasure Γ := hΓ.isProbabilityMeasure
      let proj : (Z × X) × (Z × Y) → Z × (X × (Z × Y)) :=
        fun p ↦ (p.1.1, (p.1.2, p.2))
      have hproj_meas : Measurable proj :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      let Γ' : Measure (Z × (X × (Z × Y))) := Γ.map proj
      have hΓ'_fst : Γ'.fst = μ := by
        change (Γ.map proj).fst = μ
        rw [Measure.fst, Measure.map_map measurable_fst hproj_meas]
        have hcomp : (Prod.fst ∘ proj) = Prod.fst ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
        change Γ.fst.fst = μ
        rw [hΓ.fst_eq, Measure.fst_compProd]
      have : IsProbabilityMeasure Γ' :=
        (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
      have : Nonempty (Z × (X × (Z × Y))) := Measure.nonempty_of_neZero Γ'
      have : Nonempty (X × (Z × Y)) := ⟨(Classical.arbitrary (Z × (X × (Z × Y)))).2⟩
      let κ₃ : Kernel Z (X × (Z × Y)) := Γ'.condKernel
      have : IsMarkovKernel κ₃ := by
        dsimp only [κ₃]
        infer_instance
      have hdis : μ ⊗ₘ κ₃ = Γ' := by
        rw [← hΓ'_fst]
        exact Measure.disintegrate Γ' Γ'.condKernel
      have hae_diag : ∀ᵐ p ∂Γ, p.1.1 = p.2.1 := by
        have hnull : Γ {p : (Z × X) × (Z × Y) | ¬ p.1.1 = p.2.1} = 0 := by
          by_contra hne
          have hmeas_ne : MeasurableSet {p : (Z × X) × (Z × Y) | ¬ p.1.1 = p.2.1} :=
            (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
              (measurable_fst.comp measurable_snd)).compl
          have htop : ∫⁻ p, fiberedCost (Z := Z) c p ∂Γ = ⊤ := by
            have hge : ⊤ * Γ {p : (Z × X) × (Z × Y) | ¬ p.1.1 = p.2.1} ≤
                ∫⁻ p, fiberedCost (Z := Z) c p ∂Γ := by
              rw [← setLIntegral_const]
              refine (setLIntegral_mono' hmeas_ne fun p hp ↦ ?_).trans
                (setLIntegral_le_lintegral _ _)
              have hne_p : p.1.1 ≠ p.2.1 := hp
              simp [fiberedCost, hne_p]
            rw [ENNReal.top_mul hne, top_le_iff] at hge
            exact hge
          exact hfin htop
        exact ae_iff.mpr hnull
      have hae_fst : ∀ᵐ z ∂μ, (κ₃ z).fst = κ₁ z := by
        have h1 : μ ⊗ₘ (κ₃.map Prod.fst) = μ ⊗ₘ κ₁ := by
          ext s hs
          rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
          have hlhs : ∫⁻ z, (κ₃.map Prod.fst) z (Prod.mk z ⁻¹' s) ∂μ =
              Γ' {w : Z × (X × (Z × Y)) | (w.1, w.2.1) ∈ s} := by
            rw [← hdis, Measure.compProd_apply]
            · refine lintegral_congr fun z ↦ ?_
              rw [Kernel.map_apply _ measurable_fst, Measure.map_apply measurable_fst]
              · rfl
              · exact hs.preimage measurable_prodMk_left
            · exact hs.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          rw [hlhs]
          have hs_pre : MeasurableSet ((fun w : Z × (X × (Z × Y)) ↦ (w.1, w.2.1)) ⁻¹' s) :=
            hs.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          change (Γ.map proj) ((fun w : Z × (X × (Z × Y)) ↦ (w.1, w.2.1)) ⁻¹' s) = _
          rw [Measure.map_apply hproj_meas hs_pre]
          have hproj_s : proj ⁻¹' ((fun w : Z × (X × (Z × Y)) ↦ (w.1, w.2.1)) ⁻¹' s) =
              Prod.fst ⁻¹' s := rfl
          rw [hproj_s, ← Measure.map_apply measurable_fst hs, ← Measure.fst, hΓ.fst_eq,
            Measure.compProd_apply hs]
        exact (ProbabilityTheory.Kernel.ae_eq_of_compProd_eq h1).mono fun z hz ↦ by
          simpa [Kernel.map_apply _ measurable_fst, Measure.fst] using hz
      have hae_snd : ∀ᵐ z ∂μ, ((κ₃ z).map (fun q ↦ q.2.2)) = κ₂ z := by
        have hmeas_q22 : Measurable (fun q : X × (Z × Y) ↦ q.2.2) :=
          measurable_snd.comp measurable_snd
        have h1 : μ ⊗ₘ (κ₃.map fun q : X × (Z × Y) ↦ q.2.2) = μ ⊗ₘ κ₂ := by
          ext s hs
          rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
          have hlhs : ∫⁻ z, (κ₃.map fun q : X × (Z × Y) ↦ q.2.2) z (Prod.mk z ⁻¹' s) ∂μ =
              Γ' {w : Z × (X × (Z × Y)) | (w.1, w.2.2.2) ∈ s} := by
            rw [← hdis, Measure.compProd_apply]
            · refine lintegral_congr fun z ↦ ?_
              rw [Kernel.map_apply _ hmeas_q22, Measure.map_apply hmeas_q22]
              · rfl
              · exact hs.preimage measurable_prodMk_left
            · exact hs.preimage
                (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
          rw [hlhs]
          have hae_eq_set : Γ' {w : Z × (X × (Z × Y)) | (w.1, w.2.2.2) ∈ s} =
              Γ' {w : Z × (X × (Z × Y)) | (w.2.2.1, w.2.2.2) ∈ s} := by
            refine measure_congr ?_
            have h1 : ∀ᵐ w ∂Γ', w.2.2.1 = w.1 := by
              have hmeas_set : MeasurableSet {w : Z × (X × (Z × Y)) | w.2.2.1 = w.1} :=
                measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd))
                  measurable_fst
              rw [ae_map_iff hproj_meas.aemeasurable hmeas_set]
              exact hae_diag.mono fun p hp ↦ hp.symm
            exact h1.mono fun w (hw : w.2.2.1 = w.1) ↦ by simp only [mem_ofPred_eq, hw]
          rw [hae_eq_set]
          have hs_pre : MeasurableSet ((fun w : Z × (X × (Z × Y)) ↦ (w.2.2.1, w.2.2.2)) ⁻¹' s) :=
            hs.preimage (measurable_snd.comp measurable_snd)
          change (Γ.map proj) ((fun w : Z × (X × (Z × Y)) ↦ (w.2.2.1, w.2.2.2)) ⁻¹' s) = _
          rw [Measure.map_apply hproj_meas hs_pre]
          have hproj_s : proj ⁻¹' ((fun w : Z × (X × (Z × Y)) ↦ (w.2.2.1, w.2.2.2)) ⁻¹' s) =
              Prod.snd ⁻¹' s := rfl
          rw [hproj_s, ← Measure.map_apply measurable_snd hs, ← Measure.snd, hΓ.snd_eq,
            Measure.compProd_apply hs]
        exact (ProbabilityTheory.Kernel.ae_eq_of_compProd_eq h1).mono fun z hz ↦ by
          simpa [Kernel.map_apply _ hmeas_q22] using hz
      have hmeas_c : Measurable (fun w : Z × (X × (Z × Y)) ↦ c (w.2.1, w.2.2.2)) :=
        hc.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      calc
        ∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ
            ≤ ∫⁻ z, ∫⁻ q : X × (Z × Y), c (q.1, q.2.2) ∂(κ₃ z) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_fst, hae_snd] with z hz₁ hz₂
          let γ_z : Measure (X × Y) := (κ₃ z).map (fun q ↦ (q.1, q.2.2))
          have hm : Measurable (fun q : X × (Z × Y) ↦ (q.1, q.2.2)) :=
            measurable_fst.prodMk (measurable_snd.comp measurable_snd)
          have hγ_z : TauCeti.IsCoupling γ_z (κ₁ z) (κ₂ z) := by
            refine ⟨?_, ?_⟩
            · rw [Measure.fst, Measure.map_map measurable_fst hm]
              exact hz₁
            · rw [Measure.snd, Measure.map_map measurable_snd hm]
              exact hz₂
          calc
            TauCeti.transportCost c (κ₁ z) (κ₂ z) ≤ ∫⁻ u, c u ∂γ_z :=
              TauCeti.transportCost_le_lintegral hγ_z c
            _ = ∫⁻ q : X × (Z × Y), c (q.1, q.2.2) ∂(κ₃ z) :=
              lintegral_map hc.measurable hm
        _ = ∫⁻ w : Z × (X × (Z × Y)), c (w.2.1, w.2.2.2) ∂Γ' := by
          rw [← hdis, Measure.lintegral_compProd hmeas_c]
        _ ≤ ∫⁻ p, fiberedCost (Z := Z) c p ∂Γ := by
          rw [lintegral_map hmeas_c hproj_meas]
          refine lintegral_mono_ae (hae_diag.mono fun p hp ↦ ?_)
          simp [proj, fiberedCost, hp]

end FiberedIdentity

section SeparableBound

variable {Z X Y : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Joint versus conditional optimal transport upper bound.** For a separable additive cost
`c_Z (z, z') + c (x, y)` on `(Z × X) × (Z × Y)` where `c_Z` vanishes on the diagonal, the joint
optimal transport cost between `μ ⊗ₘ κ₁` and `μ ⊗ₘ κ₂` is bounded above by the fiberwise
integrated optimal transport cost `∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ`. -/
theorem transportCost_add_compProd_le {μ : Measure Z} [IsProbabilityMeasure μ]
    (κ₁ : Kernel Z X) [IsMarkovKernel κ₁] (κ₂ : Kernel Z Y) [IsMarkovKernel κ₂]
    {c_Z : Z × Z → ℝ≥0∞} (hcZ_diag : ∀ z : Z, c_Z (z, z) = 0)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    TauCeti.transportCost (fun p : (Z × X) × (Z × Y) ↦ c_Z (p.1.1, p.2.1) + c (p.1.2, p.2.2))
        (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) ≤
      ∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ := by
  classical
  calc
    TauCeti.transportCost (fun p : (Z × X) × (Z × Y) ↦ c_Z (p.1.1, p.2.1) + c (p.1.2, p.2.2))
        (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂)
        ≤ TauCeti.transportCost (fiberedCost (Z := Z) c) (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) := by
      refine TauCeti.transportCost_mono fun p ↦ ?_
      by_cases h : p.1.1 = p.2.1
      · simp [fiberedCost, h, hcZ_diag p.2.1]
      · simp [fiberedCost, h]
    _ = ∫⁻ z, TauCeti.transportCost c (κ₁ z) (κ₂ z) ∂μ :=
      transportCost_fiberedCost_eq_lintegral κ₁ κ₂ hc

end SeparableBound

section KernelMixingConvexity

variable {Y X X' : Type*} [MeasurableSpace Y]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace X'] [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X']

/-- **Convexity of optimal transport cost under Markov kernel mixing.** For a probability measure
`ν` on `Y`, a Markov kernel `κ : Kernel Y X`, a probability measure `ρ` on `X'`, and a lower
semicontinuous cost `c : X × X' → ℝ≥0∞` on Polish Borel spaces,
`TauCeti.transportCost c (κ ∘ₘ ν) ρ ≤ ∫⁻ y, TauCeti.transportCost c (κ y) ρ ∂ν`. -/
theorem transportCost_bind_left_le {ν : Measure Y} [IsProbabilityMeasure ν]
    (κ : Kernel Y X) [IsMarkovKernel κ] (ρ : Measure X') [IsProbabilityMeasure ρ]
    {c : X × X' → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    TauCeti.transportCost c (κ ∘ₘ ν) ρ ≤ ∫⁻ y, TauCeti.transportCost c (κ y) ρ ∂ν := by
  obtain ⟨γ, hγ_markov, hγ_opt⟩ := exists_isOptimalCoupling_kernel hc κ (Kernel.const Y ρ)
  let Γ : Measure (X × X') := γ ∘ₘ ν
  have hΓ_fst : Γ.fst = κ ∘ₘ ν := by
    dsimp only [Γ]
    rw [Measure.fst, Measure.map_bind (Kernel.aemeasurable _) measurable_fst.aemeasurable]
    refine Measure.bind_congr_right (ae_of_all ν fun y ↦ ?_)
    exact (hγ_opt y).fst_eq
  have hΓ_snd : Γ.snd = ρ := by
    dsimp only [Γ]
    rw [Measure.snd, Measure.map_bind (Kernel.aemeasurable _) measurable_snd.aemeasurable]
    have hconst : (fun y : Y ↦ (γ y).map Prod.snd) = fun _ : Y ↦ ρ :=
      funext fun y ↦ (hγ_opt y).snd_eq
    rw [hconst, Measure.bind_const]
    simp
  have hΓ_coup : TauCeti.IsCoupling Γ (κ ∘ₘ ν) ρ := ⟨hΓ_fst, hΓ_snd⟩
  calc
    TauCeti.transportCost c (κ ∘ₘ ν) ρ ≤ ∫⁻ p, c p ∂Γ :=
      TauCeti.transportCost_le_lintegral hΓ_coup c
    _ = ∫⁻ y, ∫⁻ p, c p ∂(γ y) ∂ν :=
      Measure.lintegral_bind (Kernel.aemeasurable _) hc.measurable.aemeasurable
    _ = ∫⁻ y, TauCeti.transportCost c (κ y) ρ ∂ν :=
      lintegral_congr fun y ↦ (hγ_opt y).lintegral_eq

end KernelMixingConvexity

end MeasureTheory
