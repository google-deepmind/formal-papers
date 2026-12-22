module

public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson

/-!
# Indexed Coordinate-Block Metropolis-within-Gibbs and Two-Stage Preconditioned Scans

Coordinate-block prior-reversible proposal lifts on finite product spaces
`MeasureTheory.Measure.pi`, two-stage Christen–Fox Delayed-Acceptance Boltzmann–Gibbs kernels on
general measurable spaces, and sequential multi-block preconditioned Crank–Nicolson (pCN) scans on
indexed products of second-countable real Banach spaces ($|\beta| \le 1$), together with continuum
three-block non-vacuity and uncentered sharpness witnesses.

## Main declarations

* `ProbabilityTheory.coordBlockProposal`, `ProbabilityTheory.isReversible_coordBlockProposal`,
  `ProbabilityTheory.invariant_coordBlockProposal`,
  `ProbabilityTheory.invariant_of_invariant_coordBlockProposal`, `ProbabilityTheory.coordGibbsStep`,
  `ProbabilityTheory.isMarkovKernel_coordGibbsStep`,
  `ProbabilityTheory.isReversible_coordGibbsStep_gibbsPosterior`,
  `ProbabilityTheory.invariant_coordGibbsStep_gibbsPosterior`.
* `ProbabilityTheory.isFiniteKernel_acceptRejectKernel`, `ProbabilityTheory.gibbsDelayedAcceptProb`,
  `ProbabilityTheory.delayedAcceptanceProb_exp_neg_eq_gibbsDelayedAcceptProb`,
  `ProbabilityTheory.twoStageGibbsKernel`,
  `ProbabilityTheory.twoStageGibbsKernel_eq_delayedAcceptanceKernel`,
  `ProbabilityTheory.isMarkovKernel_twoStageGibbsKernel`,
  `ProbabilityTheory.twoStageGibbsKernel_self_potential`,
  `ProbabilityTheory.isReversible_twoStageGibbsKernel_withDensity`,
  `ProbabilityTheory.invariant_twoStageGibbsKernel_withDensity`,
  `ProbabilityTheory.isReversible_twoStageGibbsKernel_gibbsPosterior`,
  `ProbabilityTheory.invariant_twoStageGibbsKernel_gibbsPosterior`.
* `ProbabilityTheory.kernelScan`, `ProbabilityTheory.isMarkovKernel_kernelScan`,
  `ProbabilityTheory.invariant_kernelScan`, `ProbabilityTheory.coordPcnProposal`,
  `ProbabilityTheory.coordPcnProposalZero`, `ProbabilityTheory.isReversible_coordPcnProposal`,
  `ProbabilityTheory.coordTwoStagePcnStep`, `ProbabilityTheory.coordTwoStagePcnZeroStep`,
  `ProbabilityTheory.isReversible_coordTwoStagePcnStep_gibbsPosterior`,
  `ProbabilityTheory.invariant_coordTwoStagePcnStep_gibbsPosterior`,
  `ProbabilityTheory.coordTwoStagePcnScan`, `ProbabilityTheory.coordTwoStagePcnSweeps`,
  `ProbabilityTheory.isMarkovKernel_coordTwoStagePcnScan`,
  `ProbabilityTheory.invariant_coordTwoStagePcnScan_gibbsPosterior`,
  `ProbabilityTheory.isMarkovKernel_coordTwoStagePcnSweeps`,
  `ProbabilityTheory.invariant_coordTwoStagePcnSweeps_gibbsPosterior`.
* `ProbabilityTheory.coordTwoStagePcnScan_fin3_witness`,
  `ProbabilityTheory.not_invariant_coordBlockProposal_pcn_uncentered`,
  `ProbabilityTheory.not_isReversible_coordBlockProposal_pcn_uncentered`.

## References

* Alsadig Ali, Abdullah Al-Mamun, Felipe Pereira, Arunasalam Rahunanthan, *Multiscale Sampling
  for the Inverse Modeling of Partial Differential Equations*, arXiv:2302.11149 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Part 1: Indexed coordinate-block proposal lifts on product spaces -/

section CoordBlockProposal

variable {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]

/-- Coordinate-block lift of `P : Kernel (Θ b) (Θ b)` to `∀ i, Θ i`, proposing `y ~ P (θ b)` in
coordinate `b` and updating `θ` via `Function.update θ b y`. -/
noncomputable def coordBlockProposal (b : ι) (P : Kernel (Θ b) (Θ b)) :
    Kernel (∀ i, Θ i) (∀ i, Θ i) :=
  Kernel.map
    (Kernel.id ×ₖ Kernel.comap P (fun θ : ∀ i, Θ i ↦ θ b) (measurable_pi_apply b))
    (fun p ↦ Function.update p.1 b p.2)

/-- Definitional unfolding of `ProbabilityTheory.coordBlockProposal`. -/
theorem coordBlockProposal_def (b : ι) (P : Kernel (Θ b) (Θ b)) :
    coordBlockProposal b P =
      Kernel.map
        (Kernel.id ×ₖ Kernel.comap P (fun θ : ∀ i, Θ i ↦ θ b) (measurable_pi_apply b))
        (fun p ↦ Function.update p.1 b p.2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.coordBlockProposal` for an s-finite kernel `P`. -/
@[simp, grind =]
theorem coordBlockProposal_apply (b : ι) (P : Kernel (Θ b) (Θ b)) [IsSFiniteKernel P]
    (θ : ∀ i, Θ i) :
    coordBlockProposal b P θ = (P (θ b)).map (Function.update θ b) := by
  have hm : Measurable (fun p : (∀ i, Θ i) × Θ b ↦ Function.update p.1 b p.2) := measurable_update'
  rw [coordBlockProposal_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

/-- Setwise evaluation of `ProbabilityTheory.coordBlockProposal` on a measurable set. -/
theorem coordBlockProposal_apply' (b : ι) (P : Kernel (Θ b) (Θ b)) [IsSFiniteKernel P]
    (θ : ∀ i, Θ i) {s : Set (∀ i, Θ i)} (hs : MeasurableSet s) :
    coordBlockProposal b P θ s = P (θ b) (Function.update θ b ⁻¹' s) := by
  rw [coordBlockProposal_apply, Measure.map_apply (measurable_update θ) hs]

/-- Lebesgue integration against `ProbabilityTheory.coordBlockProposal` at state `θ`. -/
theorem lintegral_coordBlockProposal (b : ι) (P : Kernel (Θ b) (Θ b)) [IsSFiniteKernel P]
    (θ : ∀ i, Θ i) {f : (∀ i, Θ i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ', f θ' ∂(coordBlockProposal b P θ) = ∫⁻ y, f (Function.update θ b y) ∂(P (θ b)) := by
  rw [coordBlockProposal_apply, lintegral_map hf (measurable_update θ)]

/-- `ProbabilityTheory.coordBlockProposal` is always an s-finite kernel. -/
instance instIsSFiniteKernelCoordBlockProposal (b : ι) (P : Kernel (Θ b) (Θ b)) :
    IsSFiniteKernel (coordBlockProposal b P) :=
  inferInstanceAs (IsSFiniteKernel
    (Kernel.map (Kernel.id ×ₖ Kernel.comap P (fun θ : ∀ i, Θ i ↦ θ b) (measurable_pi_apply b))
      (fun p ↦ Function.update p.1 b p.2)))

/-- `ProbabilityTheory.coordBlockProposal` preserves finiteness of proposal kernels. -/
instance instIsFiniteKernelCoordBlockProposal (b : ι) (P : Kernel (Θ b) (Θ b))
    [IsFiniteKernel P] : IsFiniteKernel (coordBlockProposal b P) :=
  inferInstanceAs (IsFiniteKernel
    (Kernel.map (Kernel.id ×ₖ Kernel.comap P (fun θ : ∀ i, Θ i ↦ θ b) (measurable_pi_apply b))
      (fun p ↦ Function.update p.1 b p.2)))

/-- `ProbabilityTheory.coordBlockProposal` preserves the Markov property. -/
instance instIsMarkovKernelCoordBlockProposal (b : ι) (P : Kernel (Θ b) (Θ b))
    [IsMarkovKernel P] : IsMarkovKernel (coordBlockProposal b P) := by
  rw [coordBlockProposal_def]; exact Kernel.IsMarkovKernel.map _ measurable_update'

/-- Single-stage prior-reversible coordinate-block Gibbs Metropolis–Hastings step on `∀ i, Θ i`. -/
noncomputable def coordGibbsStep (b : ι) (P : Kernel (Θ b) (Θ b)) (Φ : (∀ i, Θ i) → ℝ) :
    Kernel (∀ i, Θ i) (∀ i, Θ i) :=
  acceptRejectKernel (coordBlockProposal b P) (gibbsAcceptProb Φ)

/-- Definitional unfolding of `ProbabilityTheory.coordGibbsStep`. -/
theorem coordGibbsStep_def (b : ι) (P : Kernel (Θ b) (Θ b)) (Φ : (∀ i, Θ i) → ℝ) :
    coordGibbsStep b P Φ = acceptRejectKernel (coordBlockProposal b P) (gibbsAcceptProb Φ) := rfl

/-- `ProbabilityTheory.coordGibbsStep` is Markov when `P` is Markov and `Φ` is measurable. -/
theorem isMarkovKernel_coordGibbsStep (b : ι) (P : Kernel (Θ b) (Θ b)) [IsMarkovKernel P]
    {Φ : (∀ i, Θ i) → ℝ} (hΦ : Measurable Φ) :
    IsMarkovKernel (coordGibbsStep b P Φ) :=
  isMarkovKernel_acceptRejectKernel (coordBlockProposal b P)
    (measurable_uncurry_gibbsAcceptProb hΦ) (gibbsAcceptProb_le_one Φ)

end CoordBlockProposal

section CoordBlockReversibility

private lemma isReversible_of_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ : Measure α} {ν : Measure β} (he : MeasurePreserving e μ ν)
    {κ : Kernel β β} (hκ : κ.IsReversible ν) :
    ((κ.comap e e.measurable).map e.symm).IsReversible μ := by
  let κ' : Kernel α α := (κ.comap e e.measurable).map e.symm
  have h_int : ∀ {S T : Set α}, MeasurableSet S → MeasurableSet T →
      ∫⁻ x in S, κ' x T ∂μ = ∫⁻ y in e.symm ⁻¹' S, κ y (e.symm ⁻¹' T) ∂ν := by
    intro S T hS hT
    have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
    have hT' : MeasurableSet (e.symm ⁻¹' T) := e.symm.measurable hT
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
    simp_rw [κ', Kernel.map_apply' _ e.symm.measurable _ hT, Kernel.comap_apply]
    rw [← he.map_eq, setLIntegral_map hS' (κ.measurable_coe hT') e.measurable, hpre]
  intro A B hA hB
  rw [h_int hA hB, h_int hB hA]
  exact hκ (e.symm.measurable hA) (e.symm.measurable hB)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]

/-- **Product-measure reversibility of coordinate-block proposal lifts**: if `μ` is a finite family
of σ-finite coordinate measures on `Θ` and `P` is a finite kernel reversible with respect to `μ b`,
then `coordBlockProposal b P` is reversible with respect to `Measure.pi μ`. -/
theorem isReversible_coordBlockProposal {μ : ∀ i, Measure (Θ i)} [∀ i, SigmaFinite (μ i)]
    {b : ι} {P : Kernel (Θ b) (Θ b)} [IsFiniteKernel P] (hP : P.IsReversible (μ b)) :
    (coordBlockProposal b P).IsReversible (Measure.pi μ) := by
  let _ : Unique {i : ι // i = b} := ⟨⟨⟨b, rfl⟩⟩, fun ⟨_, hi⟩ ↦ Subtype.ext hi⟩
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd Θ (· = b)
  let e₂ := (MeasurableEquiv.piUnique fun j : {i // i = b} ↦ Θ j).prodCongr
    (MeasurableEquiv.refl (∀ j : {i // ¬ i = b}, Θ j))
  let e : (∀ i, Θ i) ≃ᵐ Θ b × (∀ j : {i // ¬ i = b}, Θ j) := e₁.trans e₂
  have hfin : Subtype.fintype (fun x ↦ x = b) = Fintype.subtypeEq b := Subsingleton.elim _ _
  have he₁ : MeasurePreserving e₁ (Measure.pi μ)
      ((Measure.pi fun j : {i // i = b} ↦ μ j).prod (Measure.pi fun j : {i // ¬ i = b} ↦ μ j)) :=
    hfin ▸ measurePreserving_piEquivPiSubtypeProd μ (· = b)
  have he₂ := (measurePreserving_piUnique (fun j : {i // i = b} ↦ μ j)).prod
    (MeasurePreserving.id (Measure.pi fun j : {i // ¬ i = b} ↦ μ j))
  have he : MeasurePreserving e (Measure.pi μ)
      ((μ b).prod (Measure.pi fun j : {i // ¬ i = b} ↦ μ j)) := he₂.comp he₁
  have hrev_prod :
      (blockFirstProposal P :
        Kernel (Θ b × (∀ j : {i // ¬ i = b}, Θ j))
          (Θ b × (∀ j : {i // ¬ i = b}, Θ j))).IsReversible
        ((μ b).prod (Measure.pi fun j : {i // ¬ i = b} ↦ μ j)) :=
    isReversible_blockFirstProposal hP
  have h_eq : (((blockFirstProposal P).comap e e.measurable).map e.symm) =
      coordBlockProposal b P := by
    ext θ : 1
    have hmk : Measurable (fun x : Θ b ↦ (x, (e θ).2)) := by fun_prop
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply, blockFirstProposal_apply,
      Measure.prod_dirac, Measure.map_map e.symm.measurable hmk, coordBlockProposal_apply]
    have hupd : (⇑e.symm ∘ fun x : Θ b ↦ (x, (e θ).2)) = Function.update θ b := by
      funext y i
      by_cases hi : i = b
      · subst hi; rfl
      · simp only [Function.comp_apply, Function.update_of_ne hi, e, e₁,
          MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
          MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte]
        rfl
    rw [hupd]; rfl
  rw [← h_eq]
  exact isReversible_of_measurableEquiv e he hrev_prod

/-- Stationarity of `Measure.pi μ` under `ProbabilityTheory.coordBlockProposal`. -/
theorem invariant_coordBlockProposal {μ : ∀ i, Measure (Θ i)} [∀ i, SigmaFinite (μ i)]
    {b : ι} {P : Kernel (Θ b) (Θ b)} [IsMarkovKernel P] (hP : P.IsReversible (μ b)) :
    (coordBlockProposal b P).Invariant (Measure.pi μ) :=
  (isReversible_coordBlockProposal hP).invariant

/-- **Marginal necessity of coordinate-block invariance**: if `μ` is a product of probability
measures, `P` is s-finite, and `coordBlockProposal b P` leaves `Measure.pi μ` invariant, then `P`
leaves `μ b` invariant. -/
theorem invariant_of_invariant_coordBlockProposal {μ : ∀ i, Measure (Θ i)}
    [∀ i, IsProbabilityMeasure (μ i)] {b : ι} {P : Kernel (Θ b) (Θ b)} [IsSFiniteKernel P]
    (hinv : (coordBlockProposal b P).Invariant (Measure.pi μ)) :
    P.Invariant (μ b) := by
  have hproj_ker : (coordBlockProposal b P).map (fun θ : ∀ i, Θ i ↦ θ b) =
      Kernel.comap P (fun θ : ∀ i, Θ i ↦ θ b) (measurable_pi_apply b) := by
    ext θ : 1
    rw [Kernel.map_apply _ (measurable_pi_apply b), coordBlockProposal_apply,
      Measure.map_map (measurable_pi_apply b) (measurable_update θ), Kernel.comap_apply]
    have hid : ((fun θ' : ∀ i, Θ i ↦ θ' b) ∘ Function.update θ b) = id := by ext y; simp
    rw [hid, Measure.map_id]
  have hmap_bind : ((coordBlockProposal b P) ∘ₘ Measure.pi μ).map (fun θ : ∀ i, Θ i ↦ θ b) =
      P ∘ₘ (μ b) := by
    rw [Measure.map_comp _ _ (measurable_pi_apply b), hproj_ker]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _), ← (measurePreserving_eval μ b).map_eq,
      lintegral_map (P.measurable_coe hs) (measurable_pi_apply b)]
    rfl
  rw [Kernel.Invariant, ← hmap_bind, hinv.def, (measurePreserving_eval μ b).map_eq]

/-- Detailed balance of `ProbabilityTheory.coordGibbsStep` with respect to
`(Measure.pi μ).withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ)))`. -/
theorem isReversible_coordGibbsStep_withDensity {μ : ∀ i, Measure (Θ i)} [∀ i, SigmaFinite (μ i)]
    {b : ι} {P : Kernel (Θ b) (Θ b)} [IsFiniteKernel P] (hP : P.IsReversible (μ b))
    {Φ : (∀ i, Θ i) → ℝ} (hΦ : Measurable Φ) :
    (coordGibbsStep b P Φ).IsReversible
      ((Measure.pi μ).withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ)))) := by
  have hL : Measurable (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  rw [coordGibbsStep_def, funext₂ (gibbsAcceptProb_eq_targetRatioAcceptProb Φ)]
  exact isReversible_acceptRejectKernel_withDensity (isReversible_coordBlockProposal hP) hL
    fun _ ↦ ENNReal.ofReal_ne_top

/-- Stationarity of `(Measure.pi μ).withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ)))` under
`ProbabilityTheory.coordGibbsStep`. -/
theorem invariant_coordGibbsStep_withDensity {μ : ∀ i, Measure (Θ i)} [∀ i, SigmaFinite (μ i)]
    {b : ι} {P : Kernel (Θ b) (Θ b)} [IsMarkovKernel P] (hP : P.IsReversible (μ b))
    {Φ : (∀ i, Θ i) → ℝ} (hΦ : Measurable Φ) :
    (coordGibbsStep b P Φ).Invariant
      ((Measure.pi μ).withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ)))) := by
  have : IsMarkovKernel (coordGibbsStep b P Φ) := isMarkovKernel_coordGibbsStep b P hΦ
  exact (isReversible_coordGibbsStep_withDensity hP hΦ).invariant

/-- Detailed balance of `ProbabilityTheory.coordGibbsStep` for
`gibbsPosterior (Measure.pi μ) Φ`. -/
theorem isReversible_coordGibbsStep_gibbsPosterior {μ : ∀ i, Measure (Θ i)}
    [∀ i, SigmaFinite (μ i)] {b : ι} {P : Kernel (Θ b) (Θ b)} [IsFiniteKernel P]
    (hP : P.IsReversible (μ b)) {Φ : (∀ i, Θ i) → ℝ} (hΦ : Measurable Φ) :
    (coordGibbsStep b P Φ).IsReversible (gibbsPosterior (Measure.pi μ) Φ) :=
  isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_coordBlockProposal hP) hΦ

/-- Stationarity of `gibbsPosterior (Measure.pi μ) Φ` under `ProbabilityTheory.coordGibbsStep`. -/
theorem invariant_coordGibbsStep_gibbsPosterior {μ : ∀ i, Measure (Θ i)}
    [∀ i, SigmaFinite (μ i)] {b : ι} {P : Kernel (Θ b) (Θ b)} [IsMarkovKernel P]
    (hP : P.IsReversible (μ b)) {Φ : (∀ i, Θ i) → ℝ} (hΦ : Measurable Φ) :
    (coordGibbsStep b P Φ).Invariant (gibbsPosterior (Measure.pi μ) Φ) :=
  invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_coordBlockProposal hP) hΦ

end CoordBlockReversibility

/-! ### Part 2: Two-stage preconditioned / Delayed-Acceptance prior-reversible MCMC -/

section GibbsDelayedAcceptProb

variable {Ω : Type*}

/-- Stage-2 Boltzmann–Gibbs Delayed-Acceptance probability for coarse potential `Φ_c : Ω → ℝ` and
fine potential `Φ_f : Ω → ℝ`:
$\min\bigl(1, \exp((\Phi_{\mathrm{f}}(x) - \Phi_{\mathrm{c}}(x)) -
(\Phi_{\mathrm{f}}(y) - \Phi_{\mathrm{c}}(y)))\bigr)$ valued in $[0, \infty]$. -/
noncomputable def gibbsDelayedAcceptProb (Φ_c Φ_f : Ω → ℝ) (x y : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (Real.exp ((Φ_f x - Φ_c x) - (Φ_f y - Φ_c y))))

/-- Definitional unfolding of `ProbabilityTheory.gibbsDelayedAcceptProb`. -/
theorem gibbsDelayedAcceptProb_def (Φ_c Φ_f : Ω → ℝ) :
    gibbsDelayedAcceptProb Φ_c Φ_f =
      fun x y ↦ ENNReal.ofReal (min 1 (Real.exp ((Φ_f x - Φ_c x) - (Φ_f y - Φ_c y)))) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gibbsDelayedAcceptProb`. -/
@[simp, grind =]
theorem gibbsDelayedAcceptProb_apply (Φ_c Φ_f : Ω → ℝ) (x y : Ω) :
    gibbsDelayedAcceptProb Φ_c Φ_f x y =
      ENNReal.ofReal (min 1 (Real.exp ((Φ_f x - Φ_c x) - (Φ_f y - Φ_c y)))) := rfl

/-- `ProbabilityTheory.gibbsDelayedAcceptProb` equals `ProbabilityTheory.gibbsAcceptProb` on
`Φ_f - Φ_c`. -/
theorem gibbsDelayedAcceptProb_eq_gibbsAcceptProb_sub (Φ_c Φ_f : Ω → ℝ) (x y : Ω) :
    gibbsDelayedAcceptProb Φ_c Φ_f x y = gibbsAcceptProb (fun z ↦ Φ_f z - Φ_c z) x y := rfl

/-- `ProbabilityTheory.gibbsDelayedAcceptProb` is bounded above by `1`. -/
theorem gibbsDelayedAcceptProb_le_one (Φ_c Φ_f : Ω → ℝ) (x y : Ω) :
    gibbsDelayedAcceptProb Φ_c Φ_f x y ≤ 1 := by
  rw [gibbsDelayedAcceptProb_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (min_le_left 1 _)

/-- `ProbabilityTheory.gibbsDelayedAcceptProb` is finite everywhere. -/
theorem gibbsDelayedAcceptProb_ne_top (Φ_c Φ_f : Ω → ℝ) (x y : Ω) :
    gibbsDelayedAcceptProb Φ_c Φ_f x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (gibbsDelayedAcceptProb_le_one Φ_c Φ_f x y)

/-- Self-transitions have Stage-2 acceptance probability `1`. -/
theorem gibbsDelayedAcceptProb_self (Φ_c Φ_f : Ω → ℝ) (x : Ω) :
    gibbsDelayedAcceptProb Φ_c Φ_f x x = 1 := by simp [gibbsDelayedAcceptProb_apply]

/-- When `Φ_f = Φ_c`, `ProbabilityTheory.gibbsDelayedAcceptProb` is identically `1`. -/
theorem gibbsDelayedAcceptProb_self_potential (Φ : Ω → ℝ) (x y : Ω) :
    gibbsDelayedAcceptProb Φ Φ x y = 1 := by simp [gibbsDelayedAcceptProb_apply]

/-- Joint measurability of `ProbabilityTheory.gibbsDelayedAcceptProb` for measurable potentials. -/
theorem measurable_uncurry_gibbsDelayedAcceptProb [MeasurableSpace Ω] {Φ_c Φ_f : Ω → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    Measurable (Function.uncurry (gibbsDelayedAcceptProb Φ_c Φ_f)) :=
  measurable_uncurry_gibbsAcceptProb (hΦ_f.sub hΦ_c)

/-- **Exact Christen–Fox ratio identification**: for `πHat x = ENNReal.ofReal (Real.exp (-Φ_c x))`
and `πTilde x = ENNReal.ofReal (Real.exp (-Φ_f x))`, `ProbabilityTheory.delayedAcceptanceProb`
equals `ProbabilityTheory.gibbsDelayedAcceptProb` unconditionally for all `x, y : Ω`. -/
theorem delayedAcceptanceProb_exp_neg_eq_gibbsDelayedAcceptProb (Φ_c Φ_f : Ω → ℝ) (x y : Ω) :
    delayedAcceptanceProb (fun z ↦ ENNReal.ofReal (Real.exp (-Φ_c z)))
        (fun z ↦ ENNReal.ofReal (Real.exp (-Φ_f z))) x y =
      gibbsDelayedAcceptProb Φ_c Φ_f x y := by
  have hden_pos : 0 < Real.exp (-Φ_f x + -Φ_c y) := Real.exp_pos _
  have hmul_eq : ENNReal.ofReal (Real.exp (-Φ_f x)) * ENNReal.ofReal (Real.exp (-Φ_c y)) =
      ENNReal.ofReal (Real.exp (-Φ_f x + -Φ_c y)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hnum_eq : ENNReal.ofReal (Real.exp (-Φ_f y)) * ENNReal.ofReal (Real.exp (-Φ_c x)) =
      ENNReal.ofReal (Real.exp (-Φ_f y + -Φ_c x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hne : ENNReal.ofReal (Real.exp (-Φ_f x)) * ENNReal.ofReal (Real.exp (-Φ_c y)) ≠ 0 := by
    rw [hmul_eq]; exact ENNReal.ofReal_ne_zero_iff.mpr hden_pos
  rw [delayedAcceptanceProb_of_mul_ne_zero (πHat := fun z ↦ ENNReal.ofReal (Real.exp (-Φ_c z)))
      (πTilde := fun z ↦ ENNReal.ofReal (Real.exp (-Φ_f z))) hne,
    hnum_eq, hmul_eq, ← ENNReal.ofReal_div_of_pos hden_pos, ← Real.exp_sub, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_min, gibbsDelayedAcceptProb_apply]
  congr 3; ring

end GibbsDelayedAcceptProb

section TwoStageGibbsKernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `ProbabilityTheory.acceptRejectKernel` preserves finiteness when `α ≤ 1` everywhere. -/
theorem isFiniteKernel_acceptRejectKernel (P : Kernel Ω Ω) [IsFiniteKernel P]
    {α : Ω → Ω → ℝ≥0∞} (hle : ∀ x y, α x y ≤ 1) :
    IsFiniteKernel (acceptRejectKernel P α) := by
  by_cases hα : Measurable (Function.uncurry α)
  · refine ⟨⟨P.bound, Kernel.bound_lt_top P, fun x ↦ ?_⟩⟩
    rw [acceptRejectKernel_apply' P hα x MeasurableSet.univ, Measure.restrict_univ,
      indicator_univ, Pi.one_apply, one_mul, ← lintegral_add_left hα.of_uncurry_left]
    have hpt : (fun y ↦ α x y + (1 - α x y)) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun y ↦ add_tsub_cancel_of_le (hle x y)
    rw [hpt, lintegral_const, one_mul]
    exact Kernel.measure_le_bound P x univ
  · rw [acceptRejectKernel_of_not_measurable P hα]; infer_instance

/-- Two-stage preconditioned / Delayed-Acceptance prior-reversible Gibbs kernel screening proposals
from `P` sequentially against `Φ_c` and `Φ_f`. -/
noncomputable def twoStageGibbsKernel (P : Kernel Ω Ω) (Φ_c Φ_f : Ω → ℝ) : Kernel Ω Ω :=
  acceptRejectKernel (acceptRejectKernel P (gibbsAcceptProb Φ_c))
    (gibbsDelayedAcceptProb Φ_c Φ_f)

/-- Definitional unfolding of `ProbabilityTheory.twoStageGibbsKernel`. -/
theorem twoStageGibbsKernel_def (P : Kernel Ω Ω) (Φ_c Φ_f : Ω → ℝ) :
    twoStageGibbsKernel P Φ_c Φ_f =
      acceptRejectKernel (acceptRejectKernel P (gibbsAcceptProb Φ_c))
        (gibbsDelayedAcceptProb Φ_c Φ_f) := rfl

/-- Exact kernel-level identification of `ProbabilityTheory.twoStageGibbsKernel` with
`ProbabilityTheory.delayedAcceptanceKernel` for $\exp(-\Phi_{\mathrm{c}})$ and
$\exp(-\Phi_{\mathrm{f}})$. -/
theorem twoStageGibbsKernel_eq_delayedAcceptanceKernel (P : Kernel Ω Ω) (Φ_c Φ_f : Ω → ℝ) :
    twoStageGibbsKernel P Φ_c Φ_f =
      delayedAcceptanceKernel (acceptRejectKernel P (gibbsAcceptProb Φ_c))
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_c x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_f x))) := by
  have hEq : delayedAcceptanceProb (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_c x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_f x))) = gibbsDelayedAcceptProb Φ_c Φ_f :=
    funext₂ (delayedAcceptanceProb_exp_neg_eq_gibbsDelayedAcceptProb Φ_c Φ_f)
  rw [twoStageGibbsKernel_def, delayedAcceptanceKernel_def, hEq]

/-- `ProbabilityTheory.twoStageGibbsKernel` preserves finiteness of proposal kernels. -/
theorem isFiniteKernel_twoStageGibbsKernel (P : Kernel Ω Ω) [IsFiniteKernel P]
    (Φ_c Φ_f : Ω → ℝ) : IsFiniteKernel (twoStageGibbsKernel P Φ_c Φ_f) := by
  have : IsFiniteKernel (acceptRejectKernel P (gibbsAcceptProb Φ_c)) :=
    isFiniteKernel_acceptRejectKernel P (gibbsAcceptProb_le_one Φ_c)
  exact isFiniteKernel_acceptRejectKernel _ (gibbsDelayedAcceptProb_le_one Φ_c Φ_f)

/-- `ProbabilityTheory.twoStageGibbsKernel` is Markov for Markov `P` and measurable `Φ_c, Φ_f`. -/
theorem isMarkovKernel_twoStageGibbsKernel (P : Kernel Ω Ω) [IsMarkovKernel P]
    {Φ_c Φ_f : Ω → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    IsMarkovKernel (twoStageGibbsKernel P Φ_c Φ_f) := by
  have : IsMarkovKernel (acceptRejectKernel P (gibbsAcceptProb Φ_c)) :=
    isMarkovKernel_acceptRejectKernel P (measurable_uncurry_gibbsAcceptProb hΦ_c)
      (gibbsAcceptProb_le_one Φ_c)
  exact isMarkovKernel_acceptRejectKernel _ (measurable_uncurry_gibbsDelayedAcceptProb hΦ_c hΦ_f)
    (gibbsDelayedAcceptProb_le_one Φ_c Φ_f)

/-- When `Φ_f = Φ_c`, `twoStageGibbsKernel P Φ Φ` reduces to the single-stage Gibbs kernel. -/
@[simp]
theorem twoStageGibbsKernel_self_potential (P : Kernel Ω Ω) [IsFiniteKernel P] (Φ : Ω → ℝ) :
    twoStageGibbsKernel P Φ Φ = acceptRejectKernel P (gibbsAcceptProb Φ) := by
  have : IsFiniteKernel (acceptRejectKernel P (gibbsAcceptProb Φ)) :=
    isFiniteKernel_acceptRejectKernel P (gibbsAcceptProb_le_one Φ)
  have h1 : gibbsDelayedAcceptProb Φ Φ = 1 := funext₂ (gibbsDelayedAcceptProb_self_potential Φ)
  rw [twoStageGibbsKernel_def, h1, acceptRejectKernel_one]

/-- **Detailed balance of two-stage Gibbs MCMC (unnormalized tilt)**: for σ-finite `μ₀`, finite
`μ₀`-reversible `P`, and measurable `Φ_c, Φ_f`, `twoStageGibbsKernel P Φ_c Φ_f` is reversible with
respect to `μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_f x)))`. -/
theorem isReversible_twoStageGibbsKernel_withDensity {μ₀ : Measure Ω} [SigmaFinite μ₀]
    {P : Kernel Ω Ω} [IsFiniteKernel P] (hP_rev : P.IsReversible μ₀)
    {Φ_c Φ_f : Ω → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (twoStageGibbsKernel P Φ_c Φ_f).IsReversible
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_f x)))) := by
  let πHat : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-Φ_c x))
  let πTilde : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-Φ_f x))
  let K₁ : Kernel Ω Ω := acceptRejectKernel P (gibbsAcceptProb Φ_c)
  have : IsFiniteKernel K₁ := isFiniteKernel_acceptRejectKernel P (gibbsAcceptProb_le_one Φ_c)
  have hHat : Measurable πHat := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ_c.neg)
  have hTilde : Measurable πTilde :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ_f.neg)
  have hrev₁ : K₁.IsReversible (μ₀.withDensity πHat) := by
    dsimp [K₁]; rw [funext₂ (gibbsAcceptProb_eq_targetRatioAcceptProb Φ_c)]
    exact isReversible_acceptRejectKernel_withDensity hP_rev hHat fun _ ↦ ENNReal.ofReal_ne_top
  have hdom : ∀ᵐ x ∂μ₀, πHat x = 0 → πTilde x = 0 :=
    ae_of_all μ₀ fun x hx ↦ absurd hx (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (-Φ_c x)))
  rw [twoStageGibbsKernel_eq_delayedAcceptanceKernel]
  exact isReversible_delayedAcceptanceKernel μ₀ K₁ hHat hTilde
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top) hrev₁ hdom

/-- **Stationarity of two-stage Gibbs MCMC (unnormalized tilt)** under `μ₀`-reversible Markov
proposal `P`. -/
theorem invariant_twoStageGibbsKernel_withDensity {μ₀ : Measure Ω} [SigmaFinite μ₀]
    {P : Kernel Ω Ω} [IsMarkovKernel P] (hP_rev : P.IsReversible μ₀)
    {Φ_c Φ_f : Ω → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (twoStageGibbsKernel P Φ_c Φ_f).Invariant
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_f x)))) := by
  have : IsMarkovKernel (twoStageGibbsKernel P Φ_c Φ_f) :=
    isMarkovKernel_twoStageGibbsKernel P hΦ_c hΦ_f
  exact (isReversible_twoStageGibbsKernel_withDensity hP_rev hΦ_c hΦ_f).invariant

/-- **Detailed balance of two-stage Gibbs MCMC for `gibbsPosterior`**. -/
theorem isReversible_twoStageGibbsKernel_gibbsPosterior {μ₀ : Measure Ω} [SigmaFinite μ₀]
    {P : Kernel Ω Ω} [IsFiniteKernel P] (hP_rev : P.IsReversible μ₀)
    {Φ_c Φ_f : Ω → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (twoStageGibbsKernel P Φ_c Φ_f).IsReversible (gibbsPosterior μ₀ Φ_f) := by
  rw [gibbsPosterior_eq_smul_withDensity μ₀ hΦ_f]
  exact isReversible_smul_measure
    (isReversible_twoStageGibbsKernel_withDensity hP_rev hΦ_c hΦ_f) _

/-- **Stationarity of `gibbsPosterior` under two-stage Gibbs MCMC** for `μ₀`-reversible Markov
proposal `P`. -/
theorem invariant_twoStageGibbsKernel_gibbsPosterior {μ₀ : Measure Ω} [SigmaFinite μ₀]
    {P : Kernel Ω Ω} [IsMarkovKernel P] (hP_rev : P.IsReversible μ₀)
    {Φ_c Φ_f : Ω → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (twoStageGibbsKernel P Φ_c Φ_f).Invariant (gibbsPosterior μ₀ Φ_f) := by
  have : IsMarkovKernel (twoStageGibbsKernel P Φ_c Φ_f) :=
    isMarkovKernel_twoStageGibbsKernel P hΦ_c hΦ_f
  exact (isReversible_twoStageGibbsKernel_gibbsPosterior hP_rev hΦ_c hΦ_f).invariant

end TwoStageGibbsKernel

/-! ### Part 3: Sequential kernel scans and coordinate-block pCN two-stage samplers -/

section KernelScan

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sequential composition of a finite list of transition kernels on `Ω`: `[] ↦ Kernel.id`,
`κ :: κs ↦ kernelScan κs ∘ₖ κ` (applying `κ` first, followed by `kernelScan κs`). -/
noncomputable def kernelScan : List (Kernel Ω Ω) → Kernel Ω Ω
  | [] => Kernel.id
  | κ :: κs => kernelScan κs ∘ₖ κ

@[simp, grind =]
theorem kernelScan_nil : kernelScan ([] : List (Kernel Ω Ω)) = Kernel.id := rfl

@[simp, grind =]
theorem kernelScan_cons (κ : Kernel Ω Ω) (κs : List (Kernel Ω Ω)) :
    kernelScan (κ :: κs) = kernelScan κs ∘ₖ κ := rfl

/-- Scanning a singleton list `[κ]` recovers `κ`. -/
theorem kernelScan_singleton (κ : Kernel Ω Ω) : kernelScan [κ] = κ := by
  rw [kernelScan_cons, kernelScan_nil, Kernel.id_comp]

/-- Scanning `κs₁ ++ κs₂` applies `kernelScan κs₁` followed by `kernelScan κs₂`. -/
theorem kernelScan_append (κs₁ κs₂ : List (Kernel Ω Ω)) :
    kernelScan (κs₁ ++ κs₂) = kernelScan κs₂ ∘ₖ kernelScan κs₁ := by
  induction κs₁ with
  | nil => simp
  | cons κ tl ih => rw [List.cons_append, kernelScan_cons, kernelScan_cons, ih, Kernel.comp_assoc]

/-- Replicating `κ` across `n` steps in `kernelScan` equals the monoid power `κ ^ n`. -/
theorem kernelScan_replicate_eq_pow (κ : Kernel Ω Ω) (n : ℕ) :
    kernelScan (List.replicate n κ) = κ ^ n := by
  induction n with
  | zero => rw [List.replicate_zero, kernelScan_nil, _root_.pow_zero]; rfl
  | succ n ih => rw [List.replicate_succ, kernelScan_cons, ih, _root_.pow_succ]; rfl

/-- Replicating `κ` across `n` steps in `kernelScan` equals `n`-fold left-composition iteration
`((fun K ↦ κ ∘ₖ K)^[n]) Kernel.id`. -/
theorem kernelScan_replicate_eq_iterate (κ : Kernel Ω Ω) (n : ℕ) :
    kernelScan (List.replicate n κ) = ((fun K ↦ κ ∘ₖ K)^[n]) Kernel.id := by
  rw [kernelScan_replicate_eq_pow]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, _root_.pow_succ']; rfl

/-- If every kernel in `κs` is a Markov kernel, then `kernelScan κs` is a Markov kernel. -/
theorem isMarkovKernel_kernelScan {κs : List (Kernel Ω Ω)}
    (hκs : ∀ κ ∈ κs, IsMarkovKernel κ) : IsMarkovKernel (kernelScan κs) := by
  induction κs with
  | nil => rw [kernelScan_nil]; infer_instance
  | cons κ tl ih =>
    have : IsMarkovKernel κ := hκs κ List.mem_cons_self
    have : IsMarkovKernel (kernelScan tl) :=
      ih fun η hη ↦ hκs η (List.mem_cons_of_mem κ hη)
    rw [kernelScan_cons]; infer_instance

private lemma invariant_id_kernel (π : Measure Ω) : (Kernel.id : Kernel Ω Ω).Invariant π := by
  have hrev : (Kernel.id : Kernel Ω Ω).IsReversible π := by
    intro A B hA hB
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hA]
    rw [lintegral_indicator hB, lintegral_indicator hA, Measure.restrict_restrict hB,
      Measure.restrict_restrict hA, inter_comm]
  exact hrev.invariant

/-- If every kernel in `κs` leaves `π` invariant, then `kernelScan κs` leaves `π` invariant. -/
theorem invariant_kernelScan {κs : List (Kernel Ω Ω)} {π : Measure Ω}
    (hκs : ∀ κ ∈ κs, κ.Invariant π) : (kernelScan κs).Invariant π := by
  induction κs with
  | nil => rw [kernelScan_nil]; exact invariant_id_kernel π
  | cons κ tl ih =>
    rw [kernelScan_cons]
    exact (ih fun η hη ↦ hκs η (List.mem_cons_of_mem κ hη)).comp (hκs κ List.mem_cons_self)

/-- Iterating `kernelScan κs` for `n` sweeps preserves the Markov property. -/
theorem isMarkovKernel_iterate_kernelScan {κs : List (Kernel Ω Ω)}
    (hκs : ∀ κ ∈ κs, IsMarkovKernel κ) (n : ℕ) :
    IsMarkovKernel (((fun K ↦ kernelScan κs ∘ₖ K)^[n]) Kernel.id) := by
  have : IsMarkovKernel (kernelScan κs) := isMarkovKernel_kernelScan hκs
  induction n with
  | zero => rw [Function.iterate_zero_apply]; infer_instance
  | succ n ih => rw [Function.iterate_succ_apply']; infer_instance

/-- Iterating `kernelScan κs` for `n` sweeps preserves `π`-invariance. -/
theorem invariant_iterate_kernelScan {κs : List (Kernel Ω Ω)} {π : Measure Ω}
    (hκs : ∀ κ ∈ κs, κ.Invariant π) (n : ℕ) :
    (((fun K ↦ kernelScan κs ∘ₖ K)^[n]) Kernel.id).Invariant π := by
  have hscan : (kernelScan κs).Invariant π := invariant_kernelScan hκs
  induction n with
  | zero => exact invariant_id_kernel π
  | succ n ih => rw [Function.iterate_succ_apply']; exact hscan.comp ih

end KernelScan

section CoordPCNZeroDefs

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, Module ℝ (E i)] [∀ i, MeasurableSpace (E i)]

/-- Centered coordinate-block pCN proposal kernel on `∀ i, E i` at center `0`. -/
noncomputable def coordPcnProposalZero (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ) :
    Kernel (∀ i, E i) (∀ i, E i) :=
  coordBlockProposal b (pcnProposalKernel (μ b) β 0)

/-- Definitional unfolding of `ProbabilityTheory.coordPcnProposalZero`. -/
theorem coordPcnProposalZero_def (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ) :
    coordPcnProposalZero μ b β = coordBlockProposal b (pcnProposalKernel (μ b) β 0) := rfl

/-- Centered two-stage coordinate-block pCN transition step on `∀ i, E i`. -/
noncomputable def coordTwoStagePcnZeroStep (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) : Kernel (∀ i, E i) (∀ i, E i) :=
  twoStageGibbsKernel (coordPcnProposalZero μ b β) Φ_c Φ_f

/-- Definitional unfolding of `ProbabilityTheory.coordTwoStagePcnZeroStep`. -/
theorem coordTwoStagePcnZeroStep_def (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnZeroStep μ b β Φ_c Φ_f =
      twoStageGibbsKernel (coordPcnProposalZero μ b β) Φ_c Φ_f := rfl

end CoordPCNZeroDefs

section CoordPCNDefs

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]

/-- Coordinate-block pCN proposal kernel on `∀ i, E i` centered at `∫ x, x ∂(μ b)`. -/
noncomputable def coordPcnProposal (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ) :
    Kernel (∀ i, E i) (∀ i, E i) :=
  coordBlockProposal b (pcnProposalKernel (μ b) β (∫ x, x ∂(μ b)))

/-- Definitional unfolding of `ProbabilityTheory.coordPcnProposal`. -/
theorem coordPcnProposal_def (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ) :
    coordPcnProposal μ b β =
      coordBlockProposal b (pcnProposalKernel (μ b) β (∫ x, x ∂(μ b))) := rfl

/-- When `∫ x, x ∂(μ b) = 0`, `coordPcnProposal` coincides with `coordPcnProposalZero`. -/
theorem coordPcnProposal_eq_zero_of_integral_eq_zero (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ)
    (hmean : ∫ x, x ∂(μ b) = 0) : coordPcnProposal μ b β = coordPcnProposalZero μ b β := by
  rw [coordPcnProposal_def, hmean, coordPcnProposalZero_def]

/-- Two-stage coordinate-block pCN transition step on `∀ i, E i`. -/
noncomputable def coordTwoStagePcnStep (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) : Kernel (∀ i, E i) (∀ i, E i) :=
  twoStageGibbsKernel (coordPcnProposal μ b β) Φ_c Φ_f

/-- Definitional unfolding of `ProbabilityTheory.coordTwoStagePcnStep`. -/
theorem coordTwoStagePcnStep_def (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnStep μ b β Φ_c Φ_f =
      twoStageGibbsKernel (coordPcnProposal μ b β) Φ_c Φ_f := rfl

/-- Full block-schedule two-stage pCN scan across `sched : List ι`. -/
noncomputable def coordTwoStagePcnScan (μ : ∀ i, Measure (E i)) (sched : List ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) : Kernel (∀ i, E i) (∀ i, E i) :=
  kernelScan (sched.map fun b ↦ coordTwoStagePcnStep μ b β Φ_c Φ_f)

/-- Definitional unfolding of `ProbabilityTheory.coordTwoStagePcnScan`. -/
theorem coordTwoStagePcnScan_def (μ : ∀ i, Measure (E i)) (sched : List ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnScan μ sched β Φ_c Φ_f =
      kernelScan (sched.map fun b ↦ coordTwoStagePcnStep μ b β Φ_c Φ_f) := rfl

@[simp, grind =]
theorem coordTwoStagePcnScan_nil (μ : ∀ i, Measure (E i)) (β : ℝ) (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnScan μ [] β Φ_c Φ_f = Kernel.id := rfl

@[simp, grind =]
theorem coordTwoStagePcnScan_cons (μ : ∀ i, Measure (E i)) (b : ι) (sched : List ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnScan μ (b :: sched) β Φ_c Φ_f =
      coordTwoStagePcnScan μ sched β Φ_c Φ_f ∘ₖ coordTwoStagePcnStep μ b β Φ_c Φ_f := rfl

/-- Multi-sweep iterate executing `n` full sweeps of `ProbabilityTheory.coordTwoStagePcnScan`. -/
noncomputable def coordTwoStagePcnSweeps (μ : ∀ i, Measure (E i)) (sched : List ι) (n : ℕ)
    (β : ℝ) (Φ_c Φ_f : (∀ i, E i) → ℝ) : Kernel (∀ i, E i) (∀ i, E i) :=
  ((fun K ↦ coordTwoStagePcnScan μ sched β Φ_c Φ_f ∘ₖ K)^[n]) Kernel.id

/-- Definitional unfolding of `ProbabilityTheory.coordTwoStagePcnSweeps`. -/
theorem coordTwoStagePcnSweeps_def (μ : ∀ i, Measure (E i)) (sched : List ι) (n : ℕ)
    (β : ℝ) (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnSweeps μ sched n β Φ_c Φ_f =
      ((fun K ↦ coordTwoStagePcnScan μ sched β Φ_c Φ_f ∘ₖ K)^[n]) Kernel.id := rfl

@[simp, grind =]
theorem coordTwoStagePcnSweeps_zero (μ : ∀ i, Measure (E i)) (sched : List ι) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) : coordTwoStagePcnSweeps μ sched 0 β Φ_c Φ_f = Kernel.id := rfl

@[simp, grind =]
theorem coordTwoStagePcnSweeps_succ (μ : ∀ i, Measure (E i)) (sched : List ι) (n : ℕ) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnSweeps μ sched (n + 1) β Φ_c Φ_f =
      coordTwoStagePcnScan μ sched β Φ_c Φ_f ∘ₖ coordTwoStagePcnSweeps μ sched n β Φ_c Φ_f := by
  rw [coordTwoStagePcnSweeps_def, Function.iterate_succ_apply', ← coordTwoStagePcnSweeps_def]

/-- `ProbabilityTheory.coordTwoStagePcnSweeps` equals `kernelScan` over `List.replicate n`. -/
theorem coordTwoStagePcnSweeps_eq_kernelScan_replicate (μ : ∀ i, Measure (E i)) (sched : List ι)
    (n : ℕ) (β : ℝ) (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnSweeps μ sched n β Φ_c Φ_f =
      kernelScan (List.replicate n (coordTwoStagePcnScan μ sched β Φ_c Φ_f)) :=
  (kernelScan_replicate_eq_iterate _ n).symm

/-- `ProbabilityTheory.coordTwoStagePcnSweeps` equals the `n`-th monoid power of the scan kernel. -/
theorem coordTwoStagePcnSweeps_eq_pow (μ : ∀ i, Measure (E i)) (sched : List ι) (n : ℕ) (β : ℝ)
    (Φ_c Φ_f : (∀ i, E i) → ℝ) :
    coordTwoStagePcnSweeps μ sched n β Φ_c Φ_f = coordTwoStagePcnScan μ sched β Φ_c Φ_f ^ n := by
  rw [coordTwoStagePcnSweeps_eq_kernelScan_replicate, kernelScan_replicate_eq_pow]

end CoordPCNDefs

section CoordPCNMarkov

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]

/-- `ProbabilityTheory.coordPcnProposal` is always s-finite. -/
instance instIsSFiniteKernelCoordPcnProposal (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ) :
    IsSFiniteKernel (coordPcnProposal μ b β) :=
  inferInstanceAs (IsSFiniteKernel (coordBlockProposal b (pcnProposalKernel (μ b) β _)))

/-- `ProbabilityTheory.coordPcnProposalZero` is always s-finite. -/
instance instIsSFiniteKernelCoordPcnProposalZero (μ : ∀ i, Measure (E i)) (b : ι) (β : ℝ) :
    IsSFiniteKernel (coordPcnProposalZero μ b β) :=
  inferInstanceAs (IsSFiniteKernel (coordBlockProposal b (pcnProposalKernel (μ b) β 0)))

variable [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

@[simp, grind =]
theorem coordPcnProposal_apply (μ : ∀ i, Measure (E i)) (b : ι) [SFinite (μ b)] (β : ℝ)
    (θ : ∀ i, E i) :
    coordPcnProposal μ b β θ =
      ((μ b).map (pcnProposalMap β (∫ x, x ∂(μ b)) (θ b))).map (Function.update θ b) := by
  rw [coordPcnProposal_def, coordBlockProposal_apply, pcnProposalKernel_apply]

@[simp, grind =]
theorem coordPcnProposalZero_apply (μ : ∀ i, Measure (E i)) (b : ι) [SFinite (μ b)] (β : ℝ)
    (θ : ∀ i, E i) :
    coordPcnProposalZero μ b β θ =
      ((μ b).map (pcnProposalMap β 0 (θ b))).map (Function.update θ b) := by
  rw [coordPcnProposalZero_def, coordBlockProposal_apply, pcnProposalKernel_apply]

/-- When `μ b` is a probability measure, `coordPcnProposal` is a Markov kernel. -/
instance instIsMarkovKernelCoordPcnProposal (μ : ∀ i, Measure (E i)) (b : ι)
    [IsProbabilityMeasure (μ b)] (β : ℝ) : IsMarkovKernel (coordPcnProposal μ b β) :=
  inferInstanceAs (IsMarkovKernel (coordBlockProposal b (pcnProposalKernel (μ b) β _)))

/-- When `μ b` is a probability measure, `coordPcnProposalZero` is a Markov kernel. -/
instance instIsMarkovKernelCoordPcnProposalZero (μ : ∀ i, Measure (E i)) (b : ι)
    [IsProbabilityMeasure (μ b)] (β : ℝ) : IsMarkovKernel (coordPcnProposalZero μ b β) :=
  inferInstanceAs (IsMarkovKernel (coordBlockProposal b (pcnProposalKernel (μ b) β 0)))

/-- `coordTwoStagePcnStep` is Markov when `μ b` is a probability measure and `Φ_c, Φ_f` are
measurable. -/
theorem isMarkovKernel_coordTwoStagePcnStep (μ : ∀ i, Measure (E i)) (b : ι)
    [IsProbabilityMeasure (μ b)] (β : ℝ) {Φ_c Φ_f : (∀ i, E i) → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    IsMarkovKernel (coordTwoStagePcnStep μ b β Φ_c Φ_f) :=
  isMarkovKernel_twoStageGibbsKernel (coordPcnProposal μ b β) hΦ_c hΦ_f

/-- `coordTwoStagePcnZeroStep` is Markov when `μ b` is a probability measure and `Φ_c, Φ_f` are
measurable. -/
theorem isMarkovKernel_coordTwoStagePcnZeroStep (μ : ∀ i, Measure (E i)) (b : ι)
    [IsProbabilityMeasure (μ b)] (β : ℝ) {Φ_c Φ_f : (∀ i, E i) → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    IsMarkovKernel (coordTwoStagePcnZeroStep μ b β Φ_c Φ_f) :=
  isMarkovKernel_twoStageGibbsKernel (coordPcnProposalZero μ b β) hΦ_c hΦ_f

/-- `coordTwoStagePcnScan` is Markov when each `μ i` is a probability measure. -/
theorem isMarkovKernel_coordTwoStagePcnScan (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (sched : List ι) (β : ℝ) {Φ_c Φ_f : (∀ i, E i) → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    IsMarkovKernel (coordTwoStagePcnScan μ sched β Φ_c Φ_f) := by
  refine isMarkovKernel_kernelScan fun κ hκ ↦ ?_
  rcases List.mem_map.mp hκ with ⟨b, _, rfl⟩
  exact isMarkovKernel_coordTwoStagePcnStep μ b β hΦ_c hΦ_f

/-- `coordTwoStagePcnSweeps` is Markov when each `μ i` is a probability measure. -/
theorem isMarkovKernel_coordTwoStagePcnSweeps (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (sched : List ι) (n : ℕ) (β : ℝ)
    {Φ_c Φ_f : (∀ i, E i) → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    IsMarkovKernel (coordTwoStagePcnSweeps μ sched n β Φ_c Φ_f) := by
  rw [coordTwoStagePcnSweeps_def, coordTwoStagePcnScan_def]
  refine isMarkovKernel_iterate_kernelScan (fun κ hκ ↦ ?_) n
  rcases List.mem_map.mp hκ with ⟨b, _, rfl⟩
  exact isMarkovKernel_coordTwoStagePcnStep μ b β hΦ_c hΦ_f

end CoordPCNMarkov

section CoordPCNInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, IsGaussian (μ i)]

/-- **Product-Gaussian reversibility of `ProbabilityTheory.coordPcnProposal`** for `|β| ≤ 1`. -/
theorem isReversible_coordPcnProposal {b : ι} {β : ℝ} (hβ : |β| ≤ 1) :
    (coordPcnProposal μ b β).IsReversible (Measure.pi μ) :=
  isReversible_coordBlockProposal (isReversible_pcnProposalKernel (μ₀ := μ b) hβ)

/-- Stationarity of `Measure.pi μ` under `ProbabilityTheory.coordPcnProposal` when `|β| ≤ 1`. -/
theorem invariant_coordPcnProposal {b : ι} {β : ℝ} (hβ : |β| ≤ 1) :
    (coordPcnProposal μ b β).Invariant (Measure.pi μ) :=
  (isReversible_coordPcnProposal hβ).invariant

/-- Centered specialization: `coordPcnProposalZero` is `(Measure.pi μ)`-reversible when
`∫ x, x ∂(μ b) = 0` and `|β| ≤ 1`. -/
theorem isReversible_coordPcnProposalZero {b : ι} (hmean : ∫ x, x ∂(μ b) = 0) {β : ℝ}
    (hβ : |β| ≤ 1) : (coordPcnProposalZero μ b β).IsReversible (Measure.pi μ) :=
  isReversible_coordBlockProposal (isReversible_pcnProposalKernel_zero hmean hβ)

/-- Centered specialization: `coordPcnProposalZero` leaves `Measure.pi μ` invariant when
`∫ x, x ∂(μ b) = 0` and `|β| ≤ 1`. -/
theorem invariant_coordPcnProposalZero {b : ι} (hmean : ∫ x, x ∂(μ b) = 0) {β : ℝ}
    (hβ : |β| ≤ 1) : (coordPcnProposalZero μ b β).Invariant (Measure.pi μ) :=
  (isReversible_coordPcnProposalZero hmean hβ).invariant

/-- Detailed balance of `coordTwoStagePcnStep` for `gibbsPosterior (Measure.pi μ) Φ_f`. -/
theorem isReversible_coordTwoStagePcnStep_gibbsPosterior {b : ι} {β : ℝ} (hβ : |β| ≤ 1)
    {Φ_c Φ_f : (∀ i, E i) → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (coordTwoStagePcnStep μ b β Φ_c Φ_f).IsReversible (gibbsPosterior (Measure.pi μ) Φ_f) :=
  isReversible_twoStageGibbsKernel_gibbsPosterior (isReversible_coordPcnProposal hβ) hΦ_c hΦ_f

/-- Stationarity of `gibbsPosterior (Measure.pi μ) Φ_f` under `coordTwoStagePcnStep`. -/
theorem invariant_coordTwoStagePcnStep_gibbsPosterior {b : ι} {β : ℝ} (hβ : |β| ≤ 1)
    {Φ_c Φ_f : (∀ i, E i) → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (coordTwoStagePcnStep μ b β Φ_c Φ_f).Invariant (gibbsPosterior (Measure.pi μ) Φ_f) :=
  invariant_twoStageGibbsKernel_gibbsPosterior (isReversible_coordPcnProposal hβ) hΦ_c hΦ_f

/-- Centered specialization of `isReversible_coordTwoStagePcnStep_gibbsPosterior`. -/
theorem isReversible_coordTwoStagePcnZeroStep_gibbsPosterior {b : ι} (hmean : ∫ x, x ∂(μ b) = 0)
    {β : ℝ} (hβ : |β| ≤ 1) {Φ_c Φ_f : (∀ i, E i) → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (coordTwoStagePcnZeroStep μ b β Φ_c Φ_f).IsReversible (gibbsPosterior (Measure.pi μ) Φ_f) :=
  isReversible_twoStageGibbsKernel_gibbsPosterior
    (isReversible_coordPcnProposalZero hmean hβ) hΦ_c hΦ_f

/-- Centered specialization of `invariant_coordTwoStagePcnStep_gibbsPosterior`. -/
theorem invariant_coordTwoStagePcnZeroStep_gibbsPosterior {b : ι} (hmean : ∫ x, x ∂(μ b) = 0)
    {β : ℝ} (hβ : |β| ≤ 1) {Φ_c Φ_f : (∀ i, E i) → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (coordTwoStagePcnZeroStep μ b β Φ_c Φ_f).Invariant (gibbsPosterior (Measure.pi μ) Φ_f) :=
  invariant_twoStageGibbsKernel_gibbsPosterior
    (isReversible_coordPcnProposalZero hmean hβ) hΦ_c hΦ_f

/-- **Stationarity of the full-schedule multi-block two-stage pCN scan** for `|β| ≤ 1`. -/
theorem invariant_coordTwoStagePcnScan_gibbsPosterior (sched : List ι) {β : ℝ} (hβ : |β| ≤ 1)
    {Φ_c Φ_f : (∀ i, E i) → ℝ} (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (coordTwoStagePcnScan μ sched β Φ_c Φ_f).Invariant (gibbsPosterior (Measure.pi μ) Φ_f) := by
  refine invariant_kernelScan fun κ hκ ↦ ?_
  rcases List.mem_map.mp hκ with ⟨b, _, rfl⟩
  exact invariant_coordTwoStagePcnStep_gibbsPosterior hβ hΦ_c hΦ_f

/-- **Stationarity of `n`-sweep two-stage pCN iterates** for `|β| ≤ 1`. -/
theorem invariant_coordTwoStagePcnSweeps_gibbsPosterior (sched : List ι) (n : ℕ) {β : ℝ}
    (hβ : |β| ≤ 1) {Φ_c Φ_f : (∀ i, E i) → ℝ}
    (hΦ_c : Measurable Φ_c) (hΦ_f : Measurable Φ_f) :
    (coordTwoStagePcnSweeps μ sched n β Φ_c Φ_f).Invariant (gibbsPosterior (Measure.pi μ) Φ_f) := by
  rw [coordTwoStagePcnSweeps_def, coordTwoStagePcnScan_def]
  refine invariant_iterate_kernelScan (fun κ hκ ↦ ?_) n
  rcases List.mem_map.mp hκ with ⟨b, _, rfl⟩
  exact invariant_coordTwoStagePcnStep_gibbsPosterior hβ hΦ_c hΦ_f

end CoordPCNInvariance

/-! ### Part 4: Continuum non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive three-block continuum witness on `Fin 3 → ℝ` with independent standard Gaussian
priors `μ = fun _ ↦ gaussianReal 0 1`, step size `β = 1 / 2`, and distinct non-constant coarse and
fine quadratic potentials: the full scan across `[0, 1, 2]` (and every `n`-sweep iterate) is a
Markov kernel leaving `gibbsPosterior (Measure.pi μ) Φ_f` invariant. -/
theorem coordTwoStagePcnScan_fin3_witness :
    let μ : Fin 3 → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let Φ_c : (Fin 3 → ℝ) → ℝ := fun θ ↦ θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2
    let Φ_f : (Fin 3 → ℝ) → ℝ := fun θ ↦ θ 0 ^ 2 + 2 * θ 1 ^ 2 + 3 * θ 2 ^ 2
    Φ_c ≠ Φ_f ∧
      Φ_c (fun _ ↦ 1) ≠ Φ_c 0 ∧
      Φ_f (fun _ ↦ 1) ≠ Φ_f 0 ∧
      IsMarkovKernel (coordTwoStagePcnScan μ [0, 1, 2] (1 / 2) Φ_c Φ_f) ∧
      (coordTwoStagePcnScan μ [0, 1, 2] (1 / 2) Φ_c Φ_f).Invariant
        (gibbsPosterior (Measure.pi μ) Φ_f) ∧
      ∀ n : ℕ, IsMarkovKernel (coordTwoStagePcnSweeps μ [0, 1, 2] n (1 / 2) Φ_c Φ_f) ∧
        (coordTwoStagePcnSweeps μ [0, 1, 2] n (1 / 2) Φ_c Φ_f).Invariant
          (gibbsPosterior (Measure.pi μ) Φ_f) := by
  intro μ Φ_c Φ_f
  have hβ : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hΦ_c : Measurable Φ_c := by fun_prop
  have hΦ_f : Measurable Φ_f := by fun_prop
  refine ⟨?_, ?_, ?_,
    isMarkovKernel_coordTwoStagePcnScan μ [0, 1, 2] (1 / 2) hΦ_c hΦ_f,
    invariant_coordTwoStagePcnScan_gibbsPosterior [0, 1, 2] hβ hΦ_c hΦ_f,
    fun n ↦ ⟨isMarkovKernel_coordTwoStagePcnSweeps μ [0, 1, 2] n (1 / 2) hΦ_c hΦ_f,
      invariant_coordTwoStagePcnSweeps_gibbsPosterior [0, 1, 2] n hβ hΦ_c hΦ_f⟩⟩
  · intro hEq
    have h1 := congrFun hEq (fun _ ↦ 1)
    norm_num [Φ_c, Φ_f] at h1
  · norm_num [Φ_c]
  · norm_num [Φ_f]

/-- Negative sharpness witness on `Fin 2 → ℝ`: the uncentered first-coordinate pCN lift
`coordBlockProposal 0 (pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0)` does **not** leave
`Measure.pi (fun _ : Fin 2 ↦ gaussianReal 1 1)` invariant. -/
theorem not_invariant_coordBlockProposal_pcn_uncentered :
    ¬ (coordBlockProposal (Θ := fun _ : Fin 2 ↦ ℝ) 0
        (pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0)).Invariant
      (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 1 1)) :=
  fun hinv ↦ not_invariant_pcnProposalKernel_uncentered
    (invariant_of_invariant_coordBlockProposal
      (μ := fun _ : Fin 2 ↦ gaussianReal 1 1) (b := (0 : Fin 2)) hinv)

/-- Negative sharpness witness on `Fin 2 → ℝ`: the uncentered first-coordinate pCN lift
`coordBlockProposal 0 (pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0)` is **not** reversible with
respect to `Measure.pi (fun _ : Fin 2 ↦ gaussianReal 1 1)`. -/
theorem not_isReversible_coordBlockProposal_pcn_uncentered :
    ¬ (coordBlockProposal (Θ := fun _ : Fin 2 ↦ ℝ) 0
        (pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0)).IsReversible
      (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 1 1)) :=
  fun hrev ↦ not_invariant_coordBlockProposal_pcn_uncentered hrev.invariant

end Witnesses

end ProbabilityTheory
