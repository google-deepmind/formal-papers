module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two-Dimensional Independent-Coordinate `C²` Itô Formulas and Zero Cross-Variation

Two-dimensional stochastic calculus for pairs of continuous Brownian semimartingales driven by
distinct independent coordinates `B i`, `B j` (`i ≠ j`) of an independent filtered Brownian family
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` on a raw filtration `ℱ` (with no
`Fintype ι`, right-continuity, or null-completion hypotheses):

1. **Zero cross-variation in `P`-probability**:
   vanishing of cross-covariation sums along arbitrary vanishing-mesh partitions for two local Itô
   integrals (`tendstoInMeasure_covariationSum_localItoIntegral_zero`) and vanishing of weighted
   dyadic cross-variation sums for two continuous Brownian semimartingales
   (`tendstoInMeasure_dyadic_cross_variation_zero`).
2. **Bivariate chain-rule local Brownian integrability**:
   `locallyBrownianIntegrable_partial_fst_comp_mul`,
   `locallyBrownianIntegrable_partial_snd_comp_mul`,
   `locallyBrownianIntegrable_partial_fst_comp_mul_on`, and
   `locallyBrownianIntegrable_partial_snd_comp_mul_on`.
3. **Global `C²(ℝ × ℝ)` and open-domain `C²(V)` two-dimensional Itô formulas**:
   simultaneous `∀ᵐ ω ∂P, ∀ t ≤ T` two-dimensional Itô formulas
   (`ito_formula_contDiff_twoDim`, `ito_formula_contDiff_twoDim_predictable`,
   `ito_formula_contDiff_twoDim_all_time`, `ito_formula_contDiffOn_twoDim`, and
   `ito_formula_contDiffOn_twoDim_predictable`).

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`:
  `tendstoInMeasure_covariationSum_localItoIntegral_zero`,
  `tendstoInMeasure_dyadic_cross_variation_zero`, `ito_formula_contDiff_twoDim`,
  `ito_formula_contDiff_twoDim_predictable`, `ito_formula_contDiff_twoDim_all_time`,
  `ito_formula_contDiffOn_twoDim`, `ito_formula_contDiffOn_twoDim_predictable`.
* `ProbabilityTheory`: `locallyBrownianIntegrable_partial_fst_comp_mul`,
  `locallyBrownianIntegrable_partial_snd_comp_mul`,
  `locallyBrownianIntegrable_partial_fst_comp_mul_on`,
  `locallyBrownianIntegrable_partial_snd_comp_mul_on`.

## References

* Chiara Amorino, Jacek Malecki, Radomyra Shevchenko, *Drift parameter estimation for
  interacting particle systems with singular repulsion*, arXiv:2610.20090 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Zero cross-variation in probability for local Itô integrals -/

section ZeroCrossVariation

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma isFilteredIndepPreBrownian_pair {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j) :
    IsFilteredIndepPreBrownian ℱ (![B i, B j] : Fin 2 → ℝ≥0 → Ω → ℝ) P := by
  let idx : Fin 2 → ι := ![i, j]
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [idx, hij, hij.symm] at hab ⊢
  rw [show (![B i, B j] : Fin 2 → ℝ≥0 → Ω → ℝ) = fun k ↦ B (idx k) by
    ext k t ω; fin_cases k <;> rfl]
  refine ⟨hB.isProbabilityMeasure, fun k ↦ hB.2.1 (idx k), fun k ↦ hB.2.2.1 (idx k),
    fun s t hst ↦ ⟨(hB.2.2.2 hst).1.precomp hidx_inj,
      indep_of_indep_of_le_left (hB.2.2.2 hst).2 ?_⟩⟩
  have hcomp : (fun ω (k : Fin 2) ↦ B (idx k) t ω - B (idx k) s ω) =
      (fun (v : ι → ℝ) (k : Fin 2) ↦ v (idx k)) ∘ (fun ω r ↦ B r t ω - B r s ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun k ↦ measurable_pi_apply (idx k)).comap_le

private lemma tendsto_weighted_cross_of_hasPathwiseQuadVarAlong_add_sub
    {X Y : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hadd : HasPathwiseQuadVarAlong (fun s ↦ X s + Y s) V a b l τ)
    (hsub : HasPathwiseQuadVarAlong (fun s ↦ X s - Y s) V a b l τ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
      ((X (τ k i.succ) - X (τ k i.castSucc)) * (Y (τ k i.succ) - Y (τ k i.castSucc))))
      l (𝓝 0) := by
  have hdiff := (((hasPathwiseQuadVarAlong_iff.mp hadd).2.2.2.2 h hh).sub
    ((hasPathwiseQuadVarAlong_iff.mp hsub).2.2.2.2 h hh)).div_const 4
  rw [sub_self, zero_div] at hdiff
  refine hdiff.congr fun k ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_joint_localizing_stopping {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {σX σY : ℝ≥0 → Ω → ℝ}
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧ Monotone ν ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧
      (∀ R, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σX s ω else 0)) ∧
      (∀ R, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σY s ω else 0)) := by
  classical
  obtain ⟨τX, hτX_loc, hτX_mono, -, hτX_bi⟩ := hσX.exists_isLocalizingSequence_brownianIntegrable
  obtain ⟨τY, hτY_loc, hτY_mono, -, hτY_bi⟩ := hσY.exists_isLocalizingSequence_brownianIntegrable
  refine ⟨fun R ↦ τX R ⊓ τY R,
    fun R ↦ (hτX_loc.isStoppingTime R).min (hτY_loc.isStoppingTime R),
    fun _ _ hle ω ↦ inf_le_inf (hτX_mono hle ω) (hτY_mono hle ω), fun u ↦ ?_,
    fun R ↦ ?_, fun R ↦ ?_⟩
  · filter_upwards [hτX_loc.tendsto_top, hτY_loc.tendsto_top] with _ hXtop hYtop
    obtain ⟨R, hRX, hRY⟩ := ((hXtop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).and
      (hYtop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u)))).exists
    exact ⟨R, lt_inf_iff.mpr ⟨hRX, hRY⟩⟩
  · rw [show (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ (τX R ⊓ τY R) ω then σX s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τY R ω then
          (if (s : WithTop ℝ≥0) ≤ τX R ω then σX s ω else 0) else 0 by
      ext s ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind]
    exact (hτX_bi R).ite_le (hτY_loc.isStoppingTime R)
  · rw [show (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ (τX R ⊓ τY R) ω then σY s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τX R ω then
          (if (s : WithTop ℝ≥0) ≤ τY R ω then σY s ω else 0) else 0 by
      ext s ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind]
    exact (hτY_bi R).ite_le (hτX_loc.isStoppingTime R)

private lemma exists_strictMono_ae_quadVar_pair_and_cross
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σX σY : ℝ≥0 → Ω → ℝ} (hσX : BrownianIntegrable ℱ P σX) (hσY : BrownianIntegrable ℱ P σY)
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∃ (hgX : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgY : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σY s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgXY : ∀ S : ℝ≥0,
          IntegrableOn (fun s ↦ (σX s ω) ^ 2 + (σY s ω) ^ 2) (Ioc 0 S) nnvolume),
        HasPathwiseQuadVarAlong
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral σX r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgX) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) ∧
        HasPathwiseQuadVarAlong
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral σY r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgY) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) ∧
        HasPathwiseQuadVarAlong
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral σX r.toNNReal ω +
            (hB.coord_isFilteredPreBrownianReal j).itoIntegral σY r.toNNReal ω)
          (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hgXY) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) ∧
        HasPathwiseQuadVarAlong
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral σX r.toNNReal ω -
            (hB.coord_isFilteredPreBrownianReal j).itoIntegral σY r.toNNReal ω)
          (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hgXY) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) := by
  have := hB.isProbabilityMeasure
  let hBi := hB.coord_isFilteredPreBrownianReal i
  let hBj := hB.coord_isFilteredPreBrownianReal j
  let hB2 := isFilteredIndepPreBrownian_pair hB hij
  have hc2 : ∀ k : Fin 2, ∀ᵐ ω ∂P,
      Continuous (fun t ↦ (![B i, B j] : Fin 2 → _) k t ω) | 0 => hci | 1 => hcj
  let negσY : ℝ≥0 → Ω → ℝ := fun s ω ↦ (-1 : ℝ) * σY s ω
  let σ_plus : Fin 2 → ℝ≥0 → Ω → ℝ := ![σX, σY]
  let σ_minus : Fin 2 → ℝ≥0 → Ω → ℝ := ![σX, negσY]
  have hσ_plus : ∀ k : Fin 2, BrownianIntegrable ℱ P (σ_plus k) | 0 => hσX | 1 => hσY
  have hσ_minus : ∀ k : Fin 2, BrownianIntegrable ℱ P (σ_minus k)
    | 0 => hσX | 1 => hσY.const_mul (-1)
  have hmesh_min {M : ℕ → ℕ} {ρ : ∀ m, Fin (M m + 1) → ℝ≥0} (hρ : ∀ m, IsGridPartition T (ρ m))
      (hm : Tendsto (fun m ↦ (partitionMesh (ρ m) : ℝ)) atTop (𝓝 0)) (u : ℝ≥0) :
      Tendsto (fun m ↦ (partitionMesh (fun k ↦ min (ρ m k) u) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
      (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hρ m).monotone u)) hm
  have hsqX := hσX.locallyBrownianIntegrable.ae_integrableOn_sq
  have hsqY := hσY.locallyBrownianIntegrable.ae_integrableOn_sq
  have hsqXY : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ (σX s ω) ^ 2 + (σY s ω) ^ 2) (Ioc 0 S) nnvolume := by
    filter_upwards [hsqX, hsqY] with _ hX hY S; exact (hX S).add (hY S)
  have hQ_ae {σ₂ : Fin 2 → ℝ≥0 → Ω → ℝ} (heq : multiItoQuadVar σ₂ = multiItoQuadVar σ_plus)
      (u : ℝ≥0) : multiItoQuadVar σ₂ u =ᵐ[P]
      fun ω ↦ ∫ s in Ioc 0 u, ((σX s ω) ^ 2 + (σY s ω) ^ 2) ∂nnvolume := by
    rw [heq]; filter_upwards [hsqX, hsqY] with _ hX hY
    simp only [multiItoQuadVar_apply, Fin.sum_univ_two, σ_plus, Matrix.cons_val_zero,
      Matrix.cons_val_one, itoQuadVar_apply]
    exact (integral_add (hX u) (hY u)).symm
  have hQ_minus_eq : multiItoQuadVar σ_minus = multiItoQuadVar σ_plus := by
    ext u ω; simp only [multiItoQuadVar_apply, Fin.sum_univ_two, σ_plus, σ_minus,
      Matrix.cons_val_zero, Matrix.cons_val_one, negσY, itoQuadVar_const_mul]; ring
  obtain ⟨φ₁, hφ₁, hqvX⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
    (hBi.ae_continuous_itoIntegral hci hσX) (fun _ _ ↦ sq_nonneg _) hsqX hgrid hmesh fun u hu ↦ by
      simpa only [itoQuadVar_def] using hBi.tendstoInMeasure_covariationSum_itoIntegral hci hσX
        (fun m ↦ isGridPartition_min hu (hgrid m)) (hmesh_min hgrid hmesh u)
  obtain ⟨φ₂, hφ₂, hqvY⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
    (hBj.ae_continuous_itoIntegral hcj hσY) (fun _ _ ↦ sq_nonneg _) hsqY (fun m ↦ hgrid (φ₁ m))
    (hmesh.comp hφ₁.tendsto_atTop) fun u hu ↦ by
      simpa only [itoQuadVar_def] using hBj.tendstoInMeasure_covariationSum_itoIntegral hcj hσY
        (fun m ↦ isGridPartition_min hu (hgrid (φ₁ m)))
        (hmesh_min (fun m ↦ hgrid (φ₁ m)) (hmesh.comp hφ₁.tendsto_atTop) u)
  have hg₂ (m : ℕ) := hgrid (φ₁ (φ₂ m))
  have hm₂ := (hmesh.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop
  obtain ⟨φ₃, hφ₃, hqvP⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
    (hB2.ae_continuous_indepMultiIto hc2 hσ_plus)
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hsqXY hg₂ hm₂ fun u hu ↦
      (hB2.tendstoInMeasure_covariationSum_indepMultiIto hc2 hσ_plus
        (fun m ↦ isGridPartition_min hu (hg₂ m)) (hmesh_min hg₂ hm₂ u)).congr_right (hQ_ae rfl u)
  have hg₃ (m : ℕ) := hg₂ (φ₃ m)
  have hm₃ := hm₂.comp hφ₃.tendsto_atTop
  obtain ⟨φ₄, hφ₄, hqvM⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
    (hB2.ae_continuous_indepMultiIto hc2 hσ_minus)
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hsqXY hg₃ hm₃ fun u hu ↦
      (hB2.tendstoInMeasure_covariationSum_indepMultiIto hc2 hσ_minus
        (fun m ↦ isGridPartition_min hu (hg₃ m)) (hmesh_min hg₃ hm₃ u)).congr_right
        (hQ_ae hQ_minus_eq u)
  have hM_minus : indepMultiIto hB2 σ_minus ≡ᵐ[P]
      fun s ω ↦ hBi.itoIntegral σX s ω - hBj.itoIntegral σY s ω := by
    filter_upwards [hBj.itoIntegral_const_mul_indist hcj hσY (-1)] with ω hneg s
    rw [indepMultiIto_apply, Fin.sum_univ_two]
    change hBi.itoIntegral σX s ω + hBj.itoIntegral negσY s ω = _
    have hs : hBj.itoIntegral negσY s ω = (-1 : ℝ) * hBj.itoIntegral σY s ω := hneg s
    rw [hs]; ring
  refine ⟨fun m ↦ φ₁ (φ₂ (φ₃ (φ₄ m))), hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)), ?_⟩
  filter_upwards [hqvX, hqvY, hqvP, hqvM, hM_minus] with
    ω ⟨hgX, h1⟩ ⟨hgY, h2⟩ ⟨hgXY, h3⟩ ⟨_, h4⟩ hmin
  exact ⟨hgX, hgY, hgXY,
    hasPathwiseQuadVarAlong_comp_nat h1 (hφ₂.comp (hφ₃.comp hφ₄)),
    hasPathwiseQuadVarAlong_comp_nat h2 (hφ₃.comp hφ₄),
    hasPathwiseQuadVarAlong_congr_Icc (hasPathwiseQuadVarAlong_comp_nat h3 hφ₄)
      (fun r _ ↦ by rw [indepMultiIto_apply, Fin.sum_univ_two]; rfl),
    hasPathwiseQuadVarAlong_congr_Icc h4 (fun r _ ↦ hmin r.toNNReal)⟩

private lemma hasPathwiseQuadVarAlong_semimartingale_pair
    {X Y MX MY bX bY : ℝ≥0 → ℝ} {VX VY VXY : StieltjesFunction ℝ} {t : ℝ≥0}
    {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hX_eq : ∀ s ≤ t, X s = X 0 + MX s + ∫ u in Iic s, bX u ∂nnvolume)
    (hY_eq : ∀ s ≤ t, Y s = Y 0 + MY s + ∫ u in Iic s, bY u ∂nnvolume)
    (hqvX : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal) VX 0 (t : ℝ) atTop τ)
    (hqvY : HasPathwiseQuadVarAlong (fun r ↦ MY r.toNNReal) VY 0 (t : ℝ) atTop τ)
    (hqvP : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal + MY r.toNNReal) VXY 0 (t : ℝ) atTop τ)
    (hqvM : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal - MY r.toNNReal) VXY 0 (t : ℝ) atTop τ) :
    HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal) VX 0 (t : ℝ) atTop τ ∧
      HasPathwiseQuadVarAlong (fun r ↦ Y r.toNNReal) VY 0 (t : ℝ) atTop τ ∧
      ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 (t : ℝ)) →
        Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
          ((X (τ k i.succ).toNNReal - X (τ k i.castSucc).toNNReal) *
            (Y (τ k i.succ).toNNReal - Y (τ k i.castSucc).toNNReal))) atTop (𝓝 0) := by
  have hbX_ioc := (integrableOn_Iic_iff_Ioc t).mp hbX
  have hbY_ioc := (integrableOn_Iic_iff_Ioc t).mp hbY
  have hAX := continuousOn_and_bv_real_integral (X 0) hbX_ioc
  have hAY := continuousOn_and_bv_real_integral (Y 0) hbY_ioc
  have hA_add := continuousOn_and_bv_real_integral (X 0 + Y 0) (hbX_ioc.add hbY_ioc)
  have hA_sub := continuousOn_and_bv_real_integral (X 0 - Y 0) (hbX_ioc.sub hbY_ioc)
  have hXr (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      X r.toNNReal = MX r.toNNReal + (X 0 + ∫ u in Ioc 0 (min r.toNNReal t), bX u ∂nnvolume) := by
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [hX_eq r.toNNReal hr_le, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
  have hYr (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      Y r.toNNReal = MY r.toNNReal + (Y 0 + ∫ u in Ioc 0 (min r.toNNReal t), bY u ∂nnvolume) := by
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [hY_eq r.toNNReal hr_le, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
  have hqv_add : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal + Y r.toNNReal) VXY 0 (t : ℝ)
      atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      (hqvP.add_of_boundedVariationOn t.coe_nonneg hA_add.1 hA_add.2) fun r hr ↦ by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        dsimp only [Pi.add_apply]
        rw [hXr r hr, hYr r hr, min_eq_left hr_le,
          integral_add (hbX_ioc.mono_set (Ioc_subset_Ioc_right hr_le))
            (hbY_ioc.mono_set (Ioc_subset_Ioc_right hr_le))]
        ring
  have hqv_sub : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal - Y r.toNNReal) VXY 0 (t : ℝ)
      atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      (hqvM.add_of_boundedVariationOn t.coe_nonneg hA_sub.1 hA_sub.2) fun r hr ↦ by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [hXr r hr, hYr r hr, min_eq_left hr_le,
          integral_sub (hbX_ioc.mono_set (Ioc_subset_Ioc_right hr_le))
            (hbY_ioc.mono_set (Ioc_subset_Ioc_right hr_le))]
        ring
  exact ⟨hasPathwiseQuadVarAlong_congr_Icc
      (hqvX.add_of_boundedVariationOn t.coe_nonneg hAX.1 hAX.2) fun r hr ↦ (hXr r hr).symm,
    hasPathwiseQuadVarAlong_congr_Icc
      (hqvY.add_of_boundedVariationOn t.coe_nonneg hAY.1 hAY.2) fun r hr ↦ (hYr r hr).symm,
    fun h hh ↦ tendsto_weighted_cross_of_hasPathwiseQuadVarAlong_add_sub
      (X := fun r ↦ X r.toNNReal) (Y := fun r ↦ Y r.toNNReal) hqv_add hqv_sub hh⟩

private lemma tendstoInMeasure_zero_of_subseq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} (hf_meas : ∀ n, AEStronglyMeasurable (f n) P)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ f (φ (ψ k)) ω) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  by_contra hnot
  rw [ENNReal.tendsto_atTop_zero] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hδ⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (hδ 0).choose fun _ prev ↦ (hδ (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hδ (φ k + 1)).choose_spec.1
  have hφ_gt (k : ℕ) : δ < P {ω | ε ≤ ‖f (φ k) ω - (0 : Ω → ℝ) ω‖} := by
    cases k with | zero => exact (hδ 0).choose_spec.2 | succ k => exact (hδ (φ k + 1)).choose_spec.2
  obtain ⟨ψ, -, hae⟩ := hsub φ hφ_mono
  obtain ⟨K, hK⟩ := ENNReal.tendsto_atTop_zero.mp (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ hf_meas (φ (ψ k))) hae) ε hε) δ hδ_pos
  exact not_le_of_gt (hφ_gt (ψ K)) (hK K le_rfl)

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Vanishing cross-variation in `P`-probability for distinct local Itô integrals**:
for `i ≠ j` (with no `Fintype ι` assumption) and `σX, σY ∈ LocallyBrownianIntegrable ℱ P`,
`covariationSum (I_i^{loc}(σX)) (I_j^{loc}(σY)) (π n)` converges in `P`-measure to `0` along any
vanishing-mesh sequence of `IsGridPartition u` grids `π n`. -/
theorem tendstoInMeasure_covariationSum_localItoIntegral_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σX σY : ℝ≥0 → Ω → ℝ}
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum
        (fun s ↦ (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX s ω)
        (fun s ↦ (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY s ω) (π n))
      atTop 0 := by
  classical
  have := hB.isProbabilityMeasure
  let hBi := hB.coord_isFilteredPreBrownianReal i
  let hBj := hB.coord_isFilteredPreBrownianReal j
  obtain ⟨ν, hν_st, hν_mono, hν_ev, hσX_bi, hσY_bi⟩ := exists_joint_localizing_stopping hσX hσY
  refine tendstoInMeasure_of_increasing_events
    (G := fun R n ω ↦ covariationSum
      (fun s ↦ hBi.itoIntegral (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ ν R ω' then σX r ω' else 0) s ω)
      (fun s ↦ hBj.itoIntegral (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ ν R ω' then σY r ω' else 0) s ω)
      (π n))
    (fun R ↦ hB.tendstoInMeasure_covariationSum_itoIntegral_zero hij hci hcj
      (hσX_bi R) (hσY_bi R) hπ hmesh)
    (fun R ↦ ℱ.le u _ ((hν_st R).measurableSet_gt u)) (hν_ev u)
    (fun _ _ hle ω (hω : (u : WithTop ℝ≥0) < _) ↦ lt_of_lt_of_le hω (hν_mono hle ω)) fun R n ↦ ?_
  filter_upwards [hBi.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hci hσX
      (hν_st R) (hσX_bi R),
    hBj.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcj hσY (hν_st R) (hσY_bi R)]
    with ω hstopX hstopY (hu_lt : (u : WithTop ℝ≥0) < ν R ω)
  have hX_on (s : ℝ≥0) (hs : s ≤ u) : hBi.localItoIntegral σX s ω =
      hBi.itoIntegral (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ ν R ω' then σX r ω' else 0) s ω := by
    have h := hstopX s
    rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hu_lt.le)] at h
  have hY_on (s : ℝ≥0) (hs : s ≤ u) : hBj.localItoIntegral σY s ω =
      hBj.itoIntegral (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ ν R ω' then σY r ω' else 0) s ω := by
    have h := hstopY s
    rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hu_lt.le)] at h
  simp only [covariationSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hX_on _ ((hπ n).mem_Icc k.succ).2, hX_on _ ((hπ n).mem_Icc k.castSucc).2,
      hY_on _ ((hπ n).mem_Icc k.succ).2, hY_on _ ((hπ n).mem_Icc k.castSucc).2]

/-- **Vanishing weighted dyadic cross-variation in `P`-probability** for two continuous Brownian
semimartingales driven by distinct independent coordinates `i ≠ j` of
`hB : IsFilteredIndepPreBrownian ℱ B P` on a raw filtration `ℱ`. -/
theorem tendstoInMeasure_dyadic_cross_variation_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {G X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hG_ad : Adapted ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hX_ad : Adapted ℱ X) (hY_ad : Adapted ℱ Y)
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY) {T : ℝ≥0}
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX t ω +
        ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY t ω +
        ∫ s in Iic t, bY s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        G (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω *
          ((X ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
              X (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω) *
            (Y ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
              Y (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω)))
      atTop 0 := by
  classical
  have := hB.isProbabilityMeasure
  let hBi := hB.coord_isFilteredPreBrownianReal i
  let hBj := hB.coord_isFilteredPreBrownianReal j
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
    G (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω *
      ((X ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
          X (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω) *
        (Y ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
          Y (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω))
  have hm_eval {Z : ℝ≥0 → Ω → ℝ} (hZ : Adapted ℱ Z) (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((hZ t).mono (ℱ.le t) le_rfl).stronglyMeasurable
  have hS_sm (m : ℕ) : StronglyMeasurable (S m) :=
    Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
      (hm_eval hG_ad _).mul (((hm_eval hX_ad _).sub (hm_eval hX_ad _)).mul
        ((hm_eval hY_ad _).sub (hm_eval hY_ad _)))
  obtain ⟨ν, hν_st, hν_mono, hν_ev, hσX_bi, hσY_bi⟩ := exists_joint_localizing_stopping hσX hσY
  let E (R : ℕ) : Set Ω := {ω | (T : WithTop ℝ≥0) < ν R ω}
  have hE_meas (R : ℕ) : MeasurableSet (E R) := ℱ.le T _ ((hν_st R).measurableSet_gt T)
  have hmesh_dyad :
      Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid T m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T)
  refine tendstoInMeasure_of_increasing_events (G := fun R m ↦ (E R).indicator (S m))
    (fun R ↦ tendstoInMeasure_zero_of_subseq_ae
      (fun m ↦ ((hS_sm m).indicator (hE_meas R)).aestronglyMeasurable) fun φ hφ ↦ ?_)
    hE_meas (hν_ev T)
    (fun _ _ hle ω (hω : (T : WithTop ℝ≥0) < _) ↦ lt_of_lt_of_le hω (hν_mono hle ω))
    (fun R m ↦ .of_forall fun ω hω ↦ (indicator_of_mem hω (S m)).symm)
  obtain ⟨ψ, hψ, hqv⟩ := exists_strictMono_ae_quadVar_pair_and_cross hB hij hci hcj
    (hσX_bi R) (hσY_bi R) (fun m ↦ isGridPartition_uniformNNRealGrid T (φ m))
    (hmesh_dyad.comp hφ.tendsto_atTop)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hG_cont, hbX, hbY, hX, hY, hqv,
    hBi.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hci hσX (hν_st R) (hσX_bi R),
    hBj.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcj hσY (hν_st R) (hσY_bi R)]
    with ω hcG hbXω hbYω hXω hYω ⟨_, _, _, hqvX, hqvY, hqvP, hqvM⟩ hstopX hstopY
  by_cases hωE : ω ∈ E R
  · have hpair := hasPathwiseQuadVarAlong_semimartingale_pair
      (X := fun s ↦ X s ω) (Y := fun s ↦ Y s ω)
      (MX := fun s ↦ hBi.itoIntegral
        (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ ν R ω' then σX r ω' else 0) s ω)
      (MY := fun s ↦ hBj.itoIntegral
        (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ ν R ω' then σY r ω' else 0) s ω)
      hbXω hbYω
      (fun s hs ↦ by
        have hst := hstopX s
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hωE.le)] at hst
        exact (hXω s hs).trans (by rw [hst]))
      (fun s hs ↦ by
        have hst := hstopY s
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hωE.le)] at hst
        exact (hYω s hs).trans (by rw [hst])) hqvX hqvY hqvP hqvM
    refine (hpair.2.2 _ (hcG.comp continuous_real_toNNReal).continuousOn).congr fun k ↦ ?_
    rw [indicator_of_mem hωE]; dsimp only [S, Function.comp_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [Real.toNNReal_coe, uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
  · simp only [indicator_of_notMem hωE, tendsto_const_nhds]

end

end ProbabilityTheory.IsFilteredIndepPreBrownian

end ZeroCrossVariation

/-! ### Section 2: Chain-rule local Brownian integrability for bivariate `C²` functions -/

section BivariateLocalIntegrability

private lemma contDiffOn_partial_fst {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.1 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma contDiffOn_partial_snd {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_predictable_Iic_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma locallyBrownianIntegrable_bivariate_continuous_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) := by
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable (hpredX.measurable.prodMk hpredY.measurable)
  exact hσ.mul_continuous_predictable hg_pred (by
    filter_upwards [hX_cont, hY_cont] with ω hcX hcY
    exact (hg.comp (hcX.prodMk hcY)).congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s])

private lemma locallyBrownianIntegrable_bivariate_continuousOn_mul_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g V)
    {T : ℝ≥0} (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator g (predictableLeftSample X s ω, predictableLeftSample Y s ω) *
        σ s ω) s) := by
  classical
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ V.indicator g
      (predictableLeftSample X s ω, predictableLeftSample Y s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator g (predictableLeftSample X p.1 p.2, predictableLeftSample Y p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hV hg).comp
        (hpredX.measurable.prodMk hpredY.measurable)).stronglyMeasurable
    have hH_eq : Function.uncurry H = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ V.indicator g
          (predictableLeftSample X p.1 p.2, predictableLeftSample Y p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
  have hprod_eq : (fun s ω ↦ (Iic T).indicator (fun _ ↦
      V.indicator g (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [H, hs]
  rw [hprod_eq]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hY_cont, hXY_mem, hσ.ae_memLp] with ω hcX hcY hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hg.comp (hcX.prodMk hcY).continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using
      hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [H]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs),
      predictableLeftSample_eq_of_continuous hcX s,
      predictableLeftSample_eq_of_continuous hcY s, indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X Y σ : ℝ≥0 → Ω → ℝ}

/-- Chain-rule local Brownian integrability for the first partial derivative `∂₁ F` of a global
`C²(ℝ × ℝ)` function `F` on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_partial_fst_comp_mul {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun u ↦ F (u, predictableLeftSample Y s ω))
        (predictableLeftSample X s ω) * σ s ω) :=
  locallyBrownianIntegrable_bivariate_continuous_mul
    (contDiff_partial1 (n := 1) hF).continuous hX_ad hX_cont hY_ad hY_cont hσ

/-- Chain-rule local Brownian integrability for the second partial derivative `∂₂ F` of a global
`C²(ℝ × ℝ)` function `F` on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_partial_snd_comp_mul {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun v ↦ F (predictableLeftSample X s ω, v))
        (predictableLeftSample Y s ω) * σ s ω) :=
  locallyBrownianIntegrable_bivariate_continuous_mul
    (contDiff_partial2 (n := 1) hF).continuous hX_ad hX_cont hY_ad hY_cont hσ

/-- Chain-rule local Brownian integrability for the first partial derivative `∂₁ F` of an
open-domain `ContDiffOn ℝ 2 F V` function (`IsOpen V`) on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_partial_fst_comp_mul_on
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
        (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) s) :=
  locallyBrownianIntegrable_bivariate_continuousOn_mul_on hV
    (contDiffOn_partial_fst (n := 1) hV hF).continuousOn hX_ad hX_cont hY_ad hY_cont hXY_mem hσ

/-- Chain-rule local Brownian integrability for the second partial derivative `∂₂ F` of an
open-domain `ContDiffOn ℝ 2 F V` function (`IsOpen V`) on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_partial_snd_comp_mul_on
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
        (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) s) :=
  locallyBrownianIntegrable_bivariate_continuousOn_mul_on hV
    (contDiffOn_partial_snd (n := 1) hV hF).continuousOn hX_ad hX_cont hY_ad hY_cont hXY_mem hσ

end ProbabilityTheory

end BivariateLocalIntegrability

/-! ### Section 3: Global `C²(ℝ × ℝ)` two-dimensional Itô formulas -/

section GlobalTwoDimIto

private lemma integrableOn_ito_2d_drift {gx gy gxx gyy bX bY σX σY : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hgx : ContinuousOn gx (Icc 0 t)) (hgy : ContinuousOn gy (Icc 0 t))
    (hgxx : ContinuousOn gxx (Icc 0 t)) (hgyy : ContinuousOn gyy (Icc 0 t))
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hσX : IntegrableOn (fun s ↦ (σX s) ^ 2) (Ioc 0 t) nnvolume)
    (hσY : IntegrableOn (fun s ↦ (σY s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ gx s * bX s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gy s * bY s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gxx s * (σX s) ^ 2) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gyy s * (σY s) ^ 2) (Iic t) nnvolume := by
  have hmul {g h : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 t))
      (hh : IntegrableOn h (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (hh.norm.const_mul C).mono'
      (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hh.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  refine ⟨hmul hgx hbX, hmul hgy hbY, ?_, ?_⟩
  · simpa only [IntegrableOn, mul_assoc] using
      ((hmul hgxx ((integrableOn_Iic_iff_Ioc t).mpr hσX)) : Integrable _ _).const_mul (1 / 2 : ℝ)
  · simpa only [IntegrableOn, mul_assoc] using
      ((hmul hgyy ((integrableOn_Iic_iff_Ioc t).mpr hσY)) : Integrable _ _).const_mul (1 / 2 : ℝ)

private lemma ae_continuousOn_ito_2d_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {MX MY d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMX : ∀ᵐ ω ∂P, Continuous (fun t ↦ MX t ω)) (hMY : ∀ᵐ ω ∂P, Continuous (fun t ↦ MY t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ MX t ω + MY t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMX, hMY, hd] with ω hcX hcY hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact (hcX.continuousOn.add hcY.continuousOn).add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma localItoIntegral_predictableLeftSample_bivariate_congr
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X Y σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    hW.localItoIntegral
      (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ g (X u ω'', Y u ω'')) s ω' * σ s ω') ≡ᵐ[P]
    hW.localItoIntegral
      (fun s ω' ↦ g (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σ s ω') :=
  hW.localItoIntegral_congr_indist hc
    (hσ.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ g (X u ω, Y u ω))
        fun u ↦ (hg.measurable.comp ((hX_ad u).prodMk (hY_ad u))).stronglyMeasurable)
      (by
        filter_upwards [hX_cont, hY_cont] with _ hcX hcY
        exact (hg.comp (hcX.prodMk hcY)).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          exact (predictableLeftSample_eq_of_continuous
            (X := fun u ω' ↦ g (X u ω', Y u ω')) (hg.comp (hcX.prodMk hcY)) s).symm))
    (locallyBrownianIntegrable_bivariate_continuous_mul hg hX_ad hX_cont hY_ad hY_cont
      hσ).isStronglyPredictable
    fun _ ↦ by
      filter_upwards [hX_cont, hY_cont] with _ hcX hcY
      refine .of_forall fun s ↦ ?_
      rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ g (X u ω', Y u ω'))
        (hg.comp (hcX.prodMk hcY)) s, predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s]

private lemma pathwise_ito_2d_stopped_identity {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {t : ℝ≥0}
    {X Y MX MY σX σY σX_R σY_R bX bY : ℝ≥0 → ℝ} {IX IY : ℝ} (N : ℕ → ℕ)
    (hcX : Continuous X) (hcY : Continuous Y)
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hσXsq : IntegrableOn (fun s ↦ (σX s) ^ 2) (Ioc 0 t) nnvolume)
    (hσYsq : IntegrableOn (fun s ↦ (σY s) ^ 2) (Ioc 0 t) nnvolume)
    (hσX_eq : ∀ s ∈ Ioc 0 t, σX_R s = σX s) (hσY_eq : ∀ s ∈ Ioc 0 t, σY_R s = σY s)
    (hX_eq : ∀ s ≤ t, X s = X 0 + MX s + ∫ u in Iic s, bX u ∂nnvolume)
    (hY_eq : ∀ s ≤ t, Y s = Y 0 + MY s + ∫ u in Iic s, bY u ∂nnvolume)
    (hgX : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hgY : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σY_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hgXY : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σX_R s) ^ 2 + (σY_R s) ^ 2) (Ioc 0 S) nnvolume)
    (hqvX : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgX) 0 (t : ℝ) atTop
      (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hqvY : HasPathwiseQuadVarAlong (fun r ↦ MY r.toNNReal)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgY) 0 (t : ℝ) atTop
      (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hqvP : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal + MY r.toNNReal)
      (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hgXY) 0 (t : ℝ) atTop
      (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hqvM : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal - MY r.toNNReal)
      (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hgXY) 0 (t : ℝ) atTop
      (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hS : Tendsto (fun k ↦
      leftItoSum (fun r ↦ deriv (fun u ↦ F (u, Y r.toNNReal)) (X r.toNNReal))
        (fun r ↦ X r.toNNReal) (fun l ↦ (uniformNNRealGrid t (N k) l : ℝ)) +
      leftItoSum (fun r ↦ deriv (fun v ↦ F (X r.toNNReal, v)) (Y r.toNNReal))
        (fun r ↦ Y r.toNNReal) (fun l ↦ (uniformNNRealGrid t (N k) l : ℝ))) atTop
      (𝓝 ((IX + ∫ s in Iic t, deriv (fun u ↦ F (u, Y s)) (X s) * bX s ∂nnvolume) +
        (IY + ∫ s in Iic t, deriv (fun v ↦ F (X s, v)) (Y s) * bY s ∂nnvolume)))) :
    F (X t, Y t) - F (X 0, Y 0) = IX + IY +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s)) (X s) * bX s +
         deriv (fun v ↦ F (X s, v)) (Y s) * bY s +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s)) u) (X s) * (σX s) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s, v')) v) (Y s) * (σY s) ^ 2)
        ∂nnvolume := by
  let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1
  let Fy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ F (p.1, v)) p.2
  let Fxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ Fx (u, p.2)) p.1
  let Fyy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Fy (p.1, v)) p.2
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) Fx := contDiff_partial1 (n := 1) hF
  have hFy1 : ContDiff ℝ ((0 : ℕ) + 1) Fy := contDiff_partial2 (n := 1) hF
  have hFxx_cont := (contDiff_partial1 hFx1).continuous
  have hFyy_cont := (contDiff_partial2 hFy1).continuous
  obtain ⟨hqv_X, hqv_Y, hcross⟩ :=
    hasPathwiseQuadVarAlong_semimartingale_pair hbX hbY hX_eq hY_eq hqvX hqvY hqvP hqvM
  have hpath := tendsto_leftItoSum_bivariate_comp_of_cross_zero t.coe_nonneg hqv_X hqv_Y hcross hF
  rw [Real.toNNReal_coe, Real.toNNReal_zero,
    setIntegral_densityStieltjes_eq _ hgX t (h := fun r ↦ Fxx (X r.toNNReal, Y r.toNNReal))
      (hFxx_cont.comp ((hcX.prodMk hcY).comp continuous_real_toNNReal)).continuousOn,
    setIntegral_densityStieltjes_eq _ hgY t (h := fun r ↦ Fyy (X r.toNNReal, Y r.toNNReal))
      (hFyy_cont.comp ((hcX.prodMk hcY).comp continuous_real_toNNReal)).continuousOn] at hpath
  have heq := tendsto_nhds_unique hS hpath
  have hsqX : ∫ s in Ioc 0 t, Fxx (X s, Y s) * (σX_R s) ^ 2 ∂nnvolume =
      ∫ s in Iic t, Fxx (X s, Y s) * (σX s) ^ 2 ∂nnvolume := by
    rw [integral_Iic_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hσX_eq s hs]
  have hsqY : ∫ s in Ioc 0 t, Fyy (X s, Y s) * (σY_R s) ^ 2 ∂nnvolume =
      ∫ s in Iic t, Fyy (X s, Y s) * (σY s) ^ 2 ∂nnvolume := by
    rw [integral_Iic_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hσY_eq s hs]
  obtain ⟨hI1, hI2, hI3, hI4⟩ := integrableOn_ito_2d_drift
    (gx := fun s ↦ Fx (X s, Y s)) (gy := fun s ↦ Fy (X s, Y s))
    (gxx := fun s ↦ Fxx (X s, Y s)) (gyy := fun s ↦ Fyy (X s, Y s))
    (hFx1.continuous.comp (hcX.prodMk hcY)).continuousOn
    (hFy1.continuous.comp (hcX.prodMk hcY)).continuousOn
    (hFxx_cont.comp (hcX.prodMk hcY)).continuousOn
    (hFyy_cont.comp (hcX.prodMk hcY)).continuousOn hbX hbY hσXsq hσYsq
  simp_rw [Real.toNNReal_coe] at heq
  change _ = F (X t, Y t) - F (X 0, Y 0) -
    (1 / 2) * (∫ s in Ioc 0 t, Fxx (X s, Y s) * (σX_R s) ^ 2 ∂nnvolume) -
    (1 / 2) * (∫ s in Ioc 0 t, Fyy (X s, Y s) * (σY_R s) ^ 2 ∂nnvolume) at heq
  rw [hsqX, hsqY] at heq
  have ha1 := integral_add ((hI1.add hI2).add hI3) hI4
  have ha2 := integral_add (hI1.add hI2) hI3
  have ha3 := integral_add hI1 hI2
  dsimp only [Pi.add_apply] at ha1 ha2 ha3
  change F (X t, Y t) - F (X 0, Y 0) = IX + IY +
    ∫ s in Iic t, (Fx (X s, Y s) * bX s + Fy (X s, Y s) * bY s +
      (1 / 2) * Fxx (X s, Y s) * (σX s) ^ 2 + (1 / 2) * Fyy (X s, Y s) * (σY s) ^ 2) ∂nnvolume
  rw [ha1, ha2, ha3,
    show ∫ s in Iic t, (1 / 2) * Fxx (X s, Y s) * (σX s) ^ 2 ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, Fxx (X s, Y s) * (σX s) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _,
    show ∫ s in Iic t, (1 / 2) * Fyy (X s, Y s) * (σY s) ^ 2 ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, Fyy (X s, Y s) * (σY s) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _]
  linarith

private lemma ito_formula_contDiff_twoDim_fixed_time
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0) {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic t) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX s ω +
        ∫ u in Iic s, bX u ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ s ≤ t,
      Y s ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY s ω +
        ∫ u in Iic s, bY u ω ∂nnvolume) :
    (fun ω ↦ F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω)) =ᵐ[P] fun ω ↦
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv (fun u ↦ F (u, predictableLeftSample Y s ω'))
          (predictableLeftSample X s ω') * σX s ω') t ω +
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ deriv (fun v ↦ F (predictableLeftSample X s ω', v))
          (predictableLeftSample Y s ω') * σY s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
        ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let hBi := hB.coord_isFilteredPreBrownianReal i
  let hBj := hB.coord_isFilteredPreBrownianReal j
  let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1
  let Fy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ F (p.1, v)) p.2
  have hFx_cont := (contDiff_partial1 (n := 1) hF).continuous
  have hFy_cont := (contDiff_partial2 (n := 1) hF).continuous
  have hSX := hBi.tendstoInMeasure_dyadic_riemannIto_local hci (G := fun s ω ↦ Fx (X s ω, Y s ω))
    (fun s ↦ hFx_cont.measurable.comp ((hX_ad s).prodMk (hY_ad s)))
    (by filter_upwards [hX_cont, hY_cont] with _ hcX hcY; exact hFx_cont.comp (hcX.prodMk hcY))
    hX_ad hσX hbX hX
  have hSY := hBj.tendstoInMeasure_dyadic_riemannIto_local hcj (G := fun s ω ↦ Fy (X s ω, Y s ω))
    (fun s ↦ hFy_cont.measurable.comp ((hX_ad s).prodMk (hY_ad s)))
    (by filter_upwards [hX_cont, hY_cont] with _ hcX hcY; exact hFy_cont.comp (hcX.prodMk hcY))
    hY_ad hσY hbY hY
  have hS := tendstoInMeasure_add_real hSX hSY
  have hGX_eq := localItoIntegral_predictableLeftSample_bivariate_congr hBi hci hFx_cont
    hX_ad hX_cont hY_ad hY_cont hσX
  have hGY_eq := localItoIntegral_predictableLeftSample_bivariate_congr hBj hcj hFy_cont
    hX_ad hX_cont hY_ad hY_cont hσY
  obtain ⟨ν, hν_st, -, hν_ev, hσX_bi, hσY_bi⟩ := exists_joint_localizing_stopping hσX hσY
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
        hBi.localItoIntegral (fun s ω' ↦ Fx (predictableLeftSample X s ω',
          predictableLeftSample Y s ω') * σX s ω') t ω +
        hBj.localItoIntegral (fun s ω' ↦ Fy (predictableLeftSample X s ω',
          predictableLeftSample Y s ω') * σY s ω') t ω +
        ∫ s in Iic t,
          (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
           deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
           (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
           (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
          ∂nnvolume := by
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_quadVar_pair_and_cross hB hij hci hcj
      (hσX_bi R) (hσY_bi R) hπ hmesh
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hY_cont, hbX, hbY, hX, hY, hσX.ae_integrableOn_sq,
      hσY.ae_integrableOn_sq, hqv, hS_ae,
      hBi.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hci hσX (hν_st R) (hσX_bi R),
      hBj.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcj hσY (hν_st R) (hσY_bi R),
      hGX_eq.ae_eq_eval t, hGY_eq.ae_eq_eval t] with
      ω hcX hcY hbXω hbYω hXω hYω hσXsq hσYsq ⟨hgX, hgY, hgXY, hqvX, hqvY, hqvP, hqvM⟩ hSω
      hstopX hstopY hGXeq hGYeq htν
    refine pathwise_ito_2d_stopped_identity hF (fun k ↦ φ (ψ k))
      hcX hcY hbXω hbYω (hσXsq t) (hσYsq t)
      (fun s hs ↦ ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htν.le))
      (fun s hs ↦ ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htν.le))
      (fun s hs ↦ by
        have hst := hstopX s
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le)] at hst
        exact (hXω s hs).trans (by rw [hst]))
      (fun s hs ↦ by
        have hst := hstopY s
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le)] at hst
        exact (hYω s hs).trans (by rw [hst]))
      hgX hgY hgXY
      (hasPathwiseQuadVarAlong_comp_nat hqvX hψ) (hasPathwiseQuadVarAlong_comp_nat hqvY hψ)
      (hasPathwiseQuadVarAlong_comp_nat hqvP hψ) (hasPathwiseQuadVarAlong_comp_nat hqvM hψ) ?_
    rw [← hGXeq, ← hGYeq]; refine hSω.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [leftItoSum_def, leftItoSum_def,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;>
      simp only [Fx, Fy, Real.toNNReal_coe, uniformNNRealGrid_apply, Fin.val_castSucc,
        Fin.val_succ]
  filter_upwards [hν_ev t, ae_all_iff.mpr hon_R] with _ ⟨R, hR⟩ hon
  exact hon R hR

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Global 2D `C²(ℝ × ℝ)` Itô formula for independent Brownian coordinates `i ≠ j`**
on a raw filtration `ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_contDiff_twoDim
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX t ω +
        ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY t ω +
        ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv (fun u ↦ F (u, predictableLeftSample Y s ω'))
          (predictableLeftSample X s ω') * σX s ω') t ω +
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ deriv (fun v ↦ F (predictableLeftSample X s ω', v))
          (predictableLeftSample Y s ω') * σY s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
        ∂nnvolume := by
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) :=
    contDiff_partial1 (n := 1) hF
  have hFy1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) :=
    contDiff_partial2 (n := 1) hF
  have hGX_loc := locallyBrownianIntegrable_partial_fst_comp_mul hF hX_ad hX_cont hY_ad hY_cont hσX
  have hGY_loc := locallyBrownianIntegrable_partial_snd_comp_mul hF hX_ad hX_cont hY_ad hY_cont hσY
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
      deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
      (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
      (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
      (Iic T) nnvolume := by
    filter_upwards [hX_cont, hY_cont, hbX, hbY, hσX.ae_integrableOn_sq, hσY.ae_integrableOn_sq]
      with ω hcX hcY hbXω hbYω hσXsq hσYsq
    obtain ⟨h1, h2, h3, h4⟩ := integrableOn_ito_2d_drift
      (hFx1.continuous.comp (hcX.prodMk hcY)).continuousOn
      (hFy1.continuous.comp (hcX.prodMk hcY)).continuousOn
      ((contDiff_partial1 hFx1).continuous.comp (hcX.prodMk hcY)).continuousOn
      ((contDiff_partial2 hFy1).continuous.comp (hcX.prodMk hcY)).continuousOn
      hbXω hbYω (hσXsq T) (hσYsq T)
    exact ((h1.add h2).add h3).add h4
  have hfix (t : ℝ≥0) (ht : t ≤ T) :=
    ito_formula_contDiff_twoDim_fixed_time hB hij hci hcj hF t
      hX_ad hX_cont hY_ad hY_cont hσX hσY
      (hbX.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
      (hbY.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
      (hX.mono fun _ h s hs ↦ h s (hs.trans ht)) (hY.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (by
      filter_upwards [hX_cont, hY_cont] with _ hcX hcY
      exact ((hF.continuous.comp (hcX.prodMk hcY)).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_2d_rhs
      ((hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral hci hGX_loc)
      ((hB.coord_isFilteredPreBrownianReal j).ae_continuous_localItoIntegral hcj hGY_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_twoDim` where `X` and `Y` appear
directly inside the two local Itô integrals. -/
theorem ito_formula_contDiff_twoDim_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX t ω +
        ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY t ω +
        ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv (fun u ↦ F (u, Y s ω')) (X s ω') * σX s ω') t ω +
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ deriv (fun v ↦ F (X s ω', v)) (Y s ω') * σY s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
        ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  have hcongr {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
      (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
      {σ : ℝ≥0 → Ω → ℝ} (hσ : LocallyBrownianIntegrable ℱ P σ) :
      hW.localItoIntegral (fun s ω' ↦
        g (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σ s ω') ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ g (X s ω', Y s ω') * σ s ω') := by
    have hp : IsStronglyPredictable ℱ (fun s ω ↦ g (X s ω, Y s ω) * σ s ω) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hg.stronglyMeasurable.comp_measurable
        (hX_pred.measurable.prodMk hY_pred.measurable)).mul hσ.isStronglyPredictable
    exact hW.localItoIntegral_congr_indist hc
      (locallyBrownianIntegrable_bivariate_continuous_mul hg hX_ad hX_cont hY_ad hY_cont hσ) hp
      fun _ ↦ by
        filter_upwards [hX_cont, hY_cont] with _ hcX hcY
        refine .of_forall fun s ↦ ?_
        rw [predictableLeftSample_eq_of_continuous hcX s,
          predictableLeftSample_eq_of_continuous hcY s]
  filter_upwards [hB.ito_formula_contDiff_twoDim hij hci hcj hF hX_ad hX_cont hY_ad hY_cont
      hσX hσY hbX hbY hX hY,
    hcongr (hB.coord_isFilteredPreBrownianReal i) hci (contDiff_partial1 (n := 1) hF).continuous
      hσX,
    hcongr (hB.coord_isFilteredPreBrownianReal j) hcj (contDiff_partial2 (n := 1) hF).continuous
      hσY] with ω hito heqX heqY t ht
  rw [← heqX t, ← heqY t]; exact hito t ht

/-- Global all-time 2D `C²(ℝ × ℝ)` Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem ito_formula_contDiff_twoDim_all_time
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX t ω +
        ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y t ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY t ω +
        ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv (fun u ↦ F (u, predictableLeftSample Y s ω'))
          (predictableLeftSample X s ω') * σX s ω') t ω +
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ deriv (fun v ↦ F (predictableLeftSample X s ω', v))
          (predictableLeftSample Y s ω') * σY s ω') t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
        ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hB.ito_formula_contDiff_twoDim hij hci hcj hF
      hX_ad hX_cont hY_ad hY_cont hσX hσY (hbX (N : ℝ≥0)) (hbY (N : ℝ≥0))
      (hX.mono fun _ h t _ ↦ h t) (hY.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

end

end ProbabilityTheory.IsFilteredIndepPreBrownian

end GlobalTwoDimIto

/-! ### Section 4: Open-domain `C²(V)` two-dimensional Itô formulas -/

section OpenDomainTwoDimIto

private lemma partial_derivs_eq_of_eqOn_isOpen {W : Set (ℝ × ℝ)} {g F : ℝ × ℝ → ℝ}
    (hW : IsOpen W) (heq : ∀ p ∈ W, g p = F p) {x y : ℝ} (hxy : (x, y) ∈ W) :
    deriv (fun u ↦ g (u, y)) x = deriv (fun u ↦ F (u, y)) x ∧
      deriv (fun v ↦ g (x, v)) y = deriv (fun v ↦ F (x, v)) y ∧
      deriv (fun u ↦ deriv (fun u' ↦ g (u', y)) u) x =
        deriv (fun u ↦ deriv (fun u' ↦ F (u', y)) u) x ∧
      deriv (fun v ↦ deriv (fun v' ↦ g (x, v')) v) y =
        deriv (fun v ↦ deriv (fun v' ↦ F (x, v')) v) y := by
  have h1_ev : (fun u ↦ g (u, y)) =ᶠ[𝓝 x] (fun u ↦ F (u, y)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxy)] with u hu
    exact heq (u, y) hu
  have h2_ev : (fun v ↦ g (x, v)) =ᶠ[𝓝 y] (fun v ↦ F (x, v)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxy)] with v hv
    exact heq (x, v) hv
  exact ⟨h1_ev.deriv_eq, h2_ev.deriv_eq, h1_ev.deriv.deriv_eq, h2_ev.deriv.deriv_eq⟩

private lemma localItoIntegral_indicator_eq_of_eqOn_open
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X Y σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {V U : Set (ℝ × ℝ)} (hU_sub : U ⊆ V)
    {dF dg : ℝ × ℝ → ℝ} (hdg_cont : Continuous dg) {T t : ℝ≥0} (ht : t ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hHF : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator
      (fun _ ↦ V.indicator dF (predictableLeftSample X s ω', predictableLeftSample Y s ω') *
        σ s ω') s))
    (hd_eq : ∀ p ∈ U, dg p = dF p) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, (X s ω, Y s ω) ∈ U) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator dF (predictableLeftSample X s ω', predictableLeftSample Y s ω') *
          σ s ω') s) t ω =
      hW.localItoIntegral (fun s ω' ↦
        dg (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σ s ω') t ω := by
  have hHg :=
    locallyBrownianIntegrable_bivariate_continuous_mul hdg_cont hX_ad hX_cont hY_ad hY_cont hσ
  filter_upwards [hX_cont, hY_cont, (hW.localItoIntegral_sub_indist hc hHF hHg).ae_eq_eval t,
    hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg) t] with ω hcX hcY hsub hzero hmemU
  have h0 : hW.localItoIntegral ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator dF (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σ s ω') s) -
      fun s ω' ↦ dg (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σ s ω')
      t ω = 0 :=
    hzero fun s hs ↦ by
      have hsT : s ∈ Iic T := hs.2.trans ht
      have hpU := hmemU s hsT
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s, indicator_of_mem hsT,
        indicator_of_mem (hU_sub hpU), hd_eq _ hpU, sub_self]
  dsimp only [Pi.sub_apply] at hsub; linarith

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Open-domain 2D `C²(V)` Itô formula (`ContDiffOn ℝ 2 F V`, `IsOpen V`)** for independent
Brownian coordinates `i ≠ j` on a raw filtration `ℱ`: simultaneous `P`-almost-sure identity for
all `t ≤ T`. -/
theorem ito_formula_contDiffOn_twoDim
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V)
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX t ω +
        ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY t ω +
        ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
            (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω') s) t ω +
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
            (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
        ∂nnvolume := by
  let hBi := hB.coord_isFilteredPreBrownianReal i
  let hBj := hB.coord_isFilteredPreBrownianReal j
  have hHF_X := locallyBrownianIntegrable_partial_fst_comp_mul_on hV hF hX_ad hX_cont hY_ad hY_cont
    hXY_mem hσX
  have hHF_Y := locallyBrownianIntegrable_partial_snd_comp_mul_on hV hF hX_ad hX_cont hY_ad hY_cont
    hXY_mem hσY
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hV
    (isCompact_closure_openExhaustion V n) (closure_openExhaustion_subset hV n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hcont_F :
      ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω)) (Icc 0 T) := by
    filter_upwards [hX_cont, hY_cont, hXY_mem] with _ hcX hcY hmem
    exact (hF.continuousOn.comp (hcX.prodMk hcY).continuousOn
      fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub continuousOn_const
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
      deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
      (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
      (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
      (Iic T) nnvolume := by
    have hFx1 := contDiffOn_partial_fst (n := 1) hV hF
    have hFy1 := contDiffOn_partial_snd (n := 1) hV hF
    have hFxx0 := (contDiffOn_partial_fst hV hFx1).continuousOn
    have hFyy0 := (contDiffOn_partial_snd hV hFy1).continuousOn
    filter_upwards [hX_cont, hY_cont, hXY_mem, hbX, hbY,
      hσX.ae_integrableOn_sq, hσY.ae_integrableOn_sq]
      with ω hcX hcY hmem hbXω hbYω hσXsq hσYsq
    have hmap : MapsTo (fun s ↦ (X s ω, Y s ω)) (Icc 0 T) V := fun s hs ↦ hmem s hs.2
    obtain ⟨h1, h2, h3, h4⟩ := integrableOn_ito_2d_drift
      (hFx1.continuousOn.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFy1.continuousOn.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFxx0.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFyy0.comp (hcX.prodMk hcY).continuousOn hmap) hbXω hbYω (hσXsq T) (hσYsq T)
    exact ((h1.add h2).add h3).add h4
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω)) =ᵐ[P] fun ω ↦
        hBi.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
            (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω') s) t ω +
        hBj.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
            (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) t ω +
        ∫ s in Iic t,
          (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
           deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
           (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
           (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
          ∂nnvolume := by
    filter_upwards [hX_cont, hY_cont, hXY_mem, ae_all_iff.mpr fun n ↦
        hB.ito_formula_contDiff_twoDim hij hci hcj (hgn_c2 n) hX_ad hX_cont hY_ad hY_cont
          hσX hσY hbX hbY hX hY,
      ae_all_iff.mpr fun n ↦ localItoIntegral_indicator_eq_of_eqOn_open hBi hci (hWn_sub n)
        (contDiff_partial1 (n := 1) (hgn_c2 n)).continuous ht
        hX_ad hX_cont hY_ad hY_cont hσX hHF_X
        (fun p hp ↦ (partial_derivs_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hp).1),
      ae_all_iff.mpr fun n ↦ localItoIntegral_indicator_eq_of_eqOn_open hBj hcj (hWn_sub n)
        (contDiff_partial2 (n := 1) (hgn_c2 n)).continuous ht
        hX_ad hX_cont hY_ad hY_cont hσY hHF_Y
        (fun p hp ↦ (partial_derivs_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hp).2.1)]
      with ω hcX hcY hmem hgn_ito hlocX hlocY
    have hK_cpct : IsCompact ((fun s ↦ (X s ω, Y s ω)) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hcX.prodMk hcY).continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion V)
      (isOpen_openExhaustion V) fun p ⟨s, hs, hps⟩ ↦
        Set.mem_iUnion.mpr (hps ▸ mem_openExhaustion_eventually hV (hmem s hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : (X s ω, Y s ω) ∈ W_n n := by
      obtain ⟨k, hkS, hpk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion V (Finset.le_sup (f := id) hkS) hpk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hlocX n hmemW,
      ← hlocY n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    obtain ⟨hd1, hd2, hd11, hd22⟩ := partial_derivs_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n)
      (hmemW s (hs.trans ht))
    rw [hd1, hd2, hd11, hd22]
  exact ae_forall_Iic_of_rat_and_T hcont_F
    (ae_continuousOn_ito_2d_rhs (hBi.ae_continuous_localItoIntegral hci hHF_X)
      (hBj.ae_continuous_localItoIntegral hcj hHF_Y) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le)
    fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_twoDim` where `X` and `Y` appear
directly inside the two local Itô integrals. -/
theorem ito_formula_contDiffOn_twoDim_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V)
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral σX t ω +
        ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + (hB.coord_isFilteredPreBrownianReal j).localItoIntegral σY t ω +
        ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) (X s ω', Y s ω') *
            σX s ω') s) t ω +
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) (X s ω', Y s ω') *
            σY s ω') s) t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2)
        ∂nnvolume := by
  classical
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  have hcongr {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
      (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g V)
      {σ : ℝ≥0 → Ω → ℝ} (hσ : LocallyBrownianIntegrable ℱ P σ) :
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator g (predictableLeftSample X s ω', predictableLeftSample Y s ω') *
          σ s ω') s) ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ V.indicator g (X s ω', Y s ω') * σ s ω') s) := by
    have hp : IsStronglyPredictable ℱ (fun s ω ↦ (Iic T).indicator
        (fun _ ↦ V.indicator g (X s ω, Y s ω) * σ s ω) s) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ V.indicator g (X p.1 p.2, Y p.1 p.2) * σ p.1 p.2) :=
        (((measurable_indicator_of_isOpen_continuousOn hV hg).comp
          (hX_pred.measurable.prodMk hY_pred.measurable)).stronglyMeasurable).mul
          hσ.isStronglyPredictable
      have heq : Function.uncurry (fun s ω ↦ (Iic T).indicator
          (fun _ ↦ V.indicator g (X s ω, Y s ω) * σ s ω) s) =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator
            (fun p : ℝ≥0 × Ω ↦ V.indicator g (X p.1 p.2, Y p.1 p.2) * σ p.1 p.2) := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
      rw [heq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
    exact hW.localItoIntegral_congr_indist hc
      (locallyBrownianIntegrable_bivariate_continuousOn_mul_on hV hg hX_ad hX_cont hY_ad hY_cont
        hXY_mem hσ) hp fun _ ↦ by
        filter_upwards [hX_cont, hY_cont] with _ hcX hcY
        refine .of_forall fun s ↦ ?_
        rw [predictableLeftSample_eq_of_continuous hcX s,
          predictableLeftSample_eq_of_continuous hcY s]
  filter_upwards [hB.ito_formula_contDiffOn_twoDim hij hci hcj hV hF hX_ad hX_cont hY_ad hY_cont
      hXY_mem hσX hσY hbX hbY hX hY,
    hcongr (hB.coord_isFilteredPreBrownianReal i) hci
      (contDiffOn_partial_fst (n := 1) hV hF).continuousOn hσX,
    hcongr (hB.coord_isFilteredPreBrownianReal j) hcj
      (contDiffOn_partial_snd (n := 1) hV hF).continuousOn hσY] with ω hito heqX heqY t ht
  rw [← heqX t, ← heqY t]; exact hito t ht

end

end ProbabilityTheory.IsFilteredIndepPreBrownian

end OpenDomainTwoDimIto

end
end
