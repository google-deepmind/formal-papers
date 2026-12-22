module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.EuclideanTaylor

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Process.StochasticInterval

/-!
# Global and Open-Domain `C²` Euclidean Itô Formulas for Independent Brownian Coordinates

Global `C²(ℝᵈ)` and open-domain `C²(U)` Euclidean Itô formulas on `EuclideanSpace ℝ (Fin d)` for
continuous Brownian semimartingales driven by `ProbabilityTheory.IsFilteredIndepPreBrownian` over
raw filtrations `ℱ` (without right-continuity or null-completion assumptions):

1. **Global `C²(ℝᵈ)` Euclidean Itô formulas**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_euclidean` and
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_euclidean_predictable`.
2. **Open-domain `C²(U)` Euclidean Itô formulas**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_euclidean` and
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_euclidean_predictable`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_euclidean`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_euclidean_predictable`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_euclidean`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_euclidean_predictable`

## References

* Tim Johnston, Sotirios Sabanis, *A Tamed Euler Scheme for SDEs with Non-Locally Integrable
  Drift Coefficient*, arXiv:2408.08118 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset InnerProductSpace Laplacian TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Topology Gradient RealInnerProductSpace Matrix

/-! ### Global `C²(ℝᵈ)` Euclidean Itô formulas -/

section GlobalEuclideanIto

private lemma nnvolume_restrict_Iic_eq_Ioc_euc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc_euc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc_euc]

private lemma integrableOn_Iic_iff_Ioc_euc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc_euc]

private lemma exists_joint_localizing_stopping_fin {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {σ : Fin d → ℝ≥0 → Ω → ℝ} (hσ : ∀ i : Fin d, LocallyBrownianIntegrable ℱ P (σ i)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧ Monotone ν ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧
      ∀ R (i : Fin d), BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0) := by
  classical
  choose τ hτ_loc hτ_mono _ hτ_bi using
    fun i ↦ (hσ i).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun R ω ↦ Finset.univ.inf (fun i ↦ τ i R ω)
  have hlt_inf_iff {R : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < ν R ω ↔ a < ⊤ ∧ ∀ i : Fin d, a < τ i R ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h i ↦ h.trans_le (Finset.inf_le (Finset.mem_univ i)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ τ i R ω) hne
        have hinf : ν R ω = τ i₀ R ω :=
          le_antisymm (Finset.inf_le (Finset.mem_univ i₀))
            (Finset.le_inf fun i _ ↦ hi₀ i (Finset.mem_univ i))
        exact hinf.symm ▸ h i₀
      · have hempty : (Finset.univ : Finset (Fin d)) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        dsimp only [ν]; rw [hempty, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr ha
  have hν_st (R : ℕ) : IsStoppingTime ℱ (ν R) := fun t ↦ by
    have heq : {ω | ν R ω ≤ (t : WithTop ℝ≥0)} =
        ⋃ i : Fin d, {ω | τ i R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ by
          by_contra hno; push Not at hno
          exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h,
        fun ⟨i, hi⟩ ↦ (Finset.inf_le (Finset.mem_univ i)).trans hi⟩
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτ_loc i).isStoppingTime R t
  refine ⟨ν, hν_st, fun _ _ hnm ω ↦
      Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans (hτ_mono i hnm ω),
    fun u ↦ ?_, fun R i ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hτ_loc i).tendsto_top] with ω hω
    have hev : ∀ i : Fin d, ∀ᶠ R in atTop, (u : WithTop ℝ≥0) < τ i R ω := fun i ↦
      (tendsto_order.mp (hω i)).1 (u : WithTop ℝ≥0) (WithTop.coe_lt_top u)
    obtain ⟨R, hR⟩ := (Filter.eventually_all.mpr hev).exists
    exact ⟨R, hlt_inf_iff.mpr ⟨WithTop.coe_lt_top u, hR⟩⟩
  · have heq : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then
          (if (s : WithTop ℝ≥0) ≤ τ i R ω then σ i s ω else 0) else 0 := by
      ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ ν R ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j R ω) (Finset.mem_univ i)))]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [heq]; exact (hτ_bi i R).ite_le (hν_st R)

private lemma isFilteredIndepPreBrownian_pair_fin {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {i j : Fin d} (hij : i ≠ j) :
    IsFilteredIndepPreBrownian ℱ (![B i, B j] : Fin 2 → ℝ≥0 → Ω → ℝ) P := by
  let idx : Fin 2 → Fin d := ![i, j]
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [idx, hij, hij.symm] at hab ⊢
  rw [show (![B i, B j] : Fin 2 → ℝ≥0 → Ω → ℝ) = fun k ↦ B (idx k) by
    ext k t ω; fin_cases k <;> rfl]
  refine ⟨hB.isProbabilityMeasure, fun k ↦ hB.2.1 (idx k), fun k ↦ hB.2.2.1 (idx k),
    fun s t hst ↦ ⟨(hB.2.2.2 hst).1.precomp hidx_inj,
      indep_of_indep_of_le_left (hB.2.2.2 hst).2 ?_⟩⟩
  have hcomp : (fun ω (k : Fin 2) ↦ B (idx k) t ω - B (idx k) s ω) =
      (fun (v : Fin d → ℝ) (k : Fin 2) ↦ v (idx k)) ∘ (fun ω r ↦ B r t ω - B r s ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun k ↦ measurable_pi_apply (idx k)).comap_le

private lemma exists_strictMono_ae_quadVar_fin {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ : Fin d → ℝ≥0 → Ω → ℝ} (hσ : ∀ i, BrownianIntegrable ℱ P (σ i))
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∃ (hg : ∀ (i : Fin d) (S : ℝ≥0), IntegrableOn (fun s ↦ (σ i s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgPair : ∀ (i j : Fin d) (S : ℝ≥0),
          IntegrableOn (fun s ↦ (σ i s ω) ^ 2 + (σ j s ω) ^ 2) (Ioc 0 S) nnvolume),
        (∀ i : Fin d, HasPathwiseQuadVarAlong
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (σ i) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) (hg i)) 0 T atTop
          (fun m k ↦ (grid (φ m) k : ℝ))) ∧
        (∀ (i j : Fin d), i ≠ j →
          HasPathwiseQuadVarAlong
            (fun r ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (σ i) r.toNNReal ω +
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ j) r.toNNReal ω)
            (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (hgPair i j))
            0 T atTop (fun m k ↦ (grid (φ m) k : ℝ)) ∧
          HasPathwiseQuadVarAlong
            (fun r ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (σ i) r.toNNReal ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ j) r.toNNReal ω)
            (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (hgPair i j))
            0 T atTop (fun m k ↦ (grid (φ m) k : ℝ))) := by
  classical
  have := hB.isProbabilityMeasure
  let hBi (i : Fin d) := hB.coord_isFilteredPreBrownianReal i
  let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  let TimePt := Unit ⊕ Q_rat
  let timeVal : TimePt → ℝ≥0
    | Sum.inl () => T
    | Sum.inr q => ⟨q.val, q.property.1⟩
  have htimeVal_le (a : TimePt) : timeVal a ≤ T := by
    cases a with | inl _ => exact le_rfl | inr q => exact NNReal.coe_le_coe.mp q.property.2
  let Pair := {p : Fin d × Fin d // p.1 ≠ p.2}
  let Query := (Fin d × TimePt) ⊕ (Pair × Bool × TimePt)
  let pairSign (p : Pair) (b : Bool) : Fin 2 → ℝ≥0 → Ω → ℝ :=
    if b then ![σ p.val.1, σ p.val.2] else ![σ p.val.1, fun s ω ↦ (-1 : ℝ) * σ p.val.2 s ω]
  let pairHBM (p : Pair) := isFilteredIndepPreBrownian_pair_fin hB p.property
  have hpair_hc (p : Pair) : ∀ k : Fin 2, ∀ᵐ ω ∂P,
      Continuous (fun t ↦ (![B p.val.1, B p.val.2] : Fin 2 → _) k t ω)
    | 0 => hc p.val.1 | 1 => hc p.val.2
  have hpair_bi (p : Pair) (b : Bool) : ∀ k : Fin 2, BrownianIntegrable ℱ P (pairSign p b k) := by
    cases b
    · intro k; fin_cases k
      · exact hσ p.val.1
      · exact (hσ p.val.2).const_mul (-1)
    · intro k; fin_cases k
      · exact hσ p.val.1
      · exact hσ p.val.2
  let f : Query → ℕ → Ω → ℝ
    | Sum.inl (i, a), m, ω =>
        covariationSum (fun s ↦ (hBi i).itoIntegral (σ i) s ω)
          (fun s ↦ (hBi i).itoIntegral (σ i) s ω) (fun k ↦ min (grid m k) (timeVal a))
    | Sum.inr (p, b, a), m, ω =>
        covariationSum (fun s ↦ indepMultiIto (pairHBM p) (pairSign p b) s ω)
          (fun s ↦ indepMultiIto (pairHBM p) (pairSign p b) s ω)
          (fun k ↦ min (grid m k) (timeVal a))
  let lim : Query → Ω → ℝ
    | Sum.inl (i, a), ω => ∫ s in Ioc 0 (timeVal a), (σ i s ω) ^ 2 ∂nnvolume
    | Sum.inr (p, _, a), ω =>
        ∫ s in Ioc 0 (timeVal a), ((σ p.val.1 s ω) ^ 2 + (σ p.val.2 s ω) ^ 2) ∂nnvolume
  have hmesh_min (u : ℝ≥0) :
      Tendsto (fun m ↦ (partitionMesh (fun k ↦ min (grid m k) u) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
      (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hgrid m).monotone u)) hmesh
  have hsq (i : Fin d) := (hσ i).locallyBrownianIntegrable.ae_integrableOn_sq
  have hprob : ∀ q : Query, TendstoInMeasure P (f q) atTop (lim q) := by
    rintro (⟨i, a⟩ | ⟨p, b, a⟩)
    · simpa only [f, lim, itoQuadVar_def] using
        (hBi i).tendstoInMeasure_covariationSum_itoIntegral (hc i) (hσ i)
          (fun m ↦ isGridPartition_min (htimeVal_le a) (hgrid m)) (hmesh_min (timeVal a))
    · have hQ_eq : multiItoQuadVar (pairSign p b) (timeVal a) =ᵐ[P] lim (Sum.inr (p, b, a)) := by
        filter_upwards [hsq p.val.1, hsq p.val.2] with ω h1 h2
        rw [multiItoQuadVar_apply, Fin.sum_univ_two]
        dsimp only [lim]
        cases b
        · simp only [pairSign, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, itoQuadVar_apply, neg_mul, one_mul, neg_sq]
          exact (integral_add (h1 _) (h2 _)).symm
        · simp only [pairSign, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            itoQuadVar_apply]
          exact (integral_add (h1 _) (h2 _)).symm
      exact ((pairHBM p).tendstoInMeasure_covariationSum_indepMultiIto (hpair_hc p) (hpair_bi p b)
        (fun m ↦ isGridPartition_min (htimeVal_le a) (hgrid m))
        (hmesh_min (timeVal a))).congr_right hQ_eq
  obtain ⟨φ, hφ, hae⟩ := exists_strictMono_ae_forall_countable (f := f) (g := lim) hprob
  have hM_minus (i j : Fin d) (hij : i ≠ j) :
      indepMultiIto (pairHBM ⟨(i, j), hij⟩) (pairSign ⟨(i, j), hij⟩ false) ≡ᵐ[P]
        fun s ω ↦ (hBi i).itoIntegral (σ i) s ω - (hBi j).itoIntegral (σ j) s ω := by
    filter_upwards [(hBi j).itoIntegral_const_mul_indist (hc j) (hσ j) (-1)] with ω hneg s
    rw [indepMultiIto_apply, Fin.sum_univ_two]
    change (hBi i).itoIntegral (σ i) s ω +
      (hBi j).itoIntegral (fun u ω' ↦ (-1 : ℝ) * σ j u ω') s ω = _
    have hs : (hBi j).itoIntegral (fun u ω' ↦ (-1 : ℝ) * σ j u ω') s ω =
        (-1 : ℝ) * (hBi j).itoIntegral (σ j) s ω := hneg s
    rw [hs]; ring
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hBi i).ae_continuous_itoIntegral (hc i) (hσ i),
    ae_all_iff.mpr hsq,
    ae_all_iff.mpr fun p : Pair ↦ ae_all_iff.mpr fun b : Bool ↦
      (pairHBM p).ae_continuous_indepMultiIto (hpair_hc p) (hpair_bi p b),
    ae_all_iff.mpr fun p : Pair ↦ hM_minus p.val.1 p.val.2 p.property, hae]
    with ω hcM hsqω hcPair hmin hω
  refine ⟨fun i S ↦ hsqω i S, fun i j S ↦ (hsqω i S).add (hsqω j S), fun i ↦ ?_,
    fun i j hij ↦ ⟨?_, ?_⟩⟩
  · refine hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcM i)
      (continuous_densityStieltjes _ (hsqω i)) (by simp) (fun m ↦ hgrid (φ m))
      (hmesh.comp hφ.tendsto_atTop) ?_ ?_
    · simpa only [f, lim, timeVal, densityStieltjes_apply, Real.toNNReal_coe] using
        hω (Sum.inl (i, Sum.inl ()))
    · intro q hq
      have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
      simpa only [f, lim, timeVal, hq_nn, densityStieltjes_apply] using
        hω (Sum.inl (i, Sum.inr ⟨q, hq⟩))
  · let p : Pair := ⟨(i, j), hij⟩
    have hraw := hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcPair p true)
      (continuous_densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        fun S ↦ (hsqω i S).add (hsqω j S))
      (by simp) (fun m ↦ hgrid (φ m)) (hmesh.comp hφ.tendsto_atTop)
      (by
        have hpt := hω (Sum.inr (p, true, Sum.inl ()))
        dsimp only [f, lim, timeVal] at hpt
        rw [densityStieltjes_apply, Real.toNNReal_coe] at *
        exact hpt)
      (by
        intro q hq
        have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
        have hpt := hω (Sum.inr (p, true, Sum.inr ⟨q, hq⟩))
        dsimp only [f, lim, timeVal] at hpt
        rwa [densityStieltjes_apply, ← hq_nn])
    refine hasPathwiseQuadVarAlong_congr_Icc hraw fun r _ ↦ ?_
    rw [indepMultiIto_apply, Fin.sum_univ_two]; rfl
  · let p : Pair := ⟨(i, j), hij⟩
    have hraw := hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcPair p false)
      (continuous_densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        fun S ↦ (hsqω i S).add (hsqω j S))
      (by simp) (fun m ↦ hgrid (φ m)) (hmesh.comp hφ.tendsto_atTop)
      (by
        have hpt := hω (Sum.inr (p, false, Sum.inl ()))
        dsimp only [f, lim, timeVal] at hpt
        rw [densityStieltjes_apply, Real.toNNReal_coe] at *
        exact hpt)
      (by
        intro q hq
        have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
        have hpt := hω (Sum.inr (p, false, Sum.inr ⟨q, hq⟩))
        dsimp only [f, lim, timeVal] at hpt
        rwa [densityStieltjes_apply, ← hq_nn])
    exact hasPathwiseQuadVarAlong_congr_Icc hraw fun r _ ↦ hmin p r.toNNReal

private lemma tendsto_weighted_cross_of_hasPathwiseQuadVarAlong_add_sub_euc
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

private lemma integrableOn_ito_euclidean_drift {d : ℕ} {g₁ : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {g₂ : Fin d → ℝ≥0 → ℝ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → ℝ}
    {t : ℝ≥0} (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ∀ i, ContinuousOn (g₂ i) (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : ∀ i, IntegrableOn (fun s ↦ (σ i s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ ⟪g₁ s, b s⟫_ℝ) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * ∑ i : Fin d, g₂ i s * (σ i s) ^ 2) (Iic t) nnvolume := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  have hg₁_sm : AEStronglyMeasurable g₁ (nnvolume.restrict (Iic t)) :=
    (hg₁.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have h1 : IntegrableOn (fun s ↦ ⟪g₁ s, b s⟫_ℝ) (Iic t) nnvolume :=
    (hb.norm.const_mul C₁).mono' (hg₁_sm.inner hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC₁ s ⟨zero_le, hs⟩) (norm_nonneg _)))
  have hcoord (i : Fin d) : IntegrableOn (fun s ↦ g₂ i s * (σ i s) ^ 2) (Iic t) nnvolume := by
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₂ i)
    have hg₂_sm : AEStronglyMeasurable (g₂ i) (nnvolume.restrict (Iic t)) :=
      ((hg₂ i).mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
    have hσt := (integrableOn_Iic_iff_Ioc_euc t).mpr (hσ i)
    exact (hσt.norm.const_mul C₂).mono' (hg₂_sm.mul hσt.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (sq_nonneg (σ i s)),
          abs_of_nonneg (sq_nonneg (σ i s))]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨zero_le, hs⟩) (sq_nonneg _))
  refine ⟨h1, ?_⟩
  simpa only [IntegrableOn] using
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul (1 / 2 : ℝ)

private lemma ae_continuousOn_ito_euclidean_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d_proc : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d_proc s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d_proc s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc_euc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc_euc])

private lemma ito_formula_contDiff_euclidean_fixed_time {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) s ω +
        ∫ u in Iic s, b u ω i ∂nnvolume) :
    (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · refine .of_forall fun ω ↦ ?_
    have h0 : X t ω = X 0 ω := Subsingleton.elim _ _
    have hb0 : ∀ s : ℝ≥0, b s ω = 0 := fun s ↦ Subsingleton.elim _ _
    simp [h0, hb0, multiLocalItoIntegral_apply]
  · have := hB.isProbabilityMeasure
    let hBi (i : Fin d) := hB.coord_isFilteredPreBrownianReal i
    let gi (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∇ F x i
    have hgi_cont (i : Fin d) : Continuous (gi i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (ContDiff.continuous_gradient hF two_ne_zero)
    have hgrad_cont : Continuous (∇ F) := ContDiff.continuous_gradient hF two_ne_zero
    have hb_coord (i : Fin d) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω i) (Iic t) nnvolume :=
      hb.mono fun ω hbω ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
          |>.integrable_comp hbω
    have hX_coord_ad (i : Fin d) : Adapted ℱ (fun s ω ↦ X s ω i) := fun s ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hX_ad s)
    have hGi_ad (i : Fin d) : Adapted ℱ (fun s ω ↦ gi i (X s ω)) := fun s ↦
      (hgi_cont i).measurable.comp (hX_ad s)
    have hGi_cont (i : Fin d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ gi i (X s ω)) :=
      hX_cont.mono fun _ hcω ↦ (hgi_cont i).comp hcω
    have hS_i (i : Fin d) := (hBi i).tendstoInMeasure_dyadic_riemannIto_local (hc i)
      (hGi_ad i) (hGi_cont i) (hX_coord_ad i) (hσ i) (hb_coord i) (hX i)
    have hS : TendstoInMeasure P
        (fun m ω ↦ ∑ i : Fin d, ∑ k ∈ Finset.range (2 ^ m),
          gi i (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) *
            (X ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω i -
              X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω i))
        atTop
        (fun ω ↦ ∑ i : Fin d,
          ((hBi i).localItoIntegral (fun s ω' ↦
              predictableLeftSample (fun u ω'' ↦ gi i (X u ω'')) s ω' * σ i s ω') t ω +
            ∫ s in Iic t, gi i (X s ω) * b s ω i ∂nnvolume)) :=
      tendstoInMeasure_finset_sum_real Finset.univ fun i _ ↦ hS_i i
    have hG_loc (i : Fin d) :=
      locallyBrownianIntegrable_gradient_euclidean_mul hF hX_ad hX_cont (hσ i) i
    have hG_pred_eq (i : Fin d) : (hBi i).localItoIntegral
        (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ gi i (X u ω'')) s ω' * σ i s ω') ≡ᵐ[P]
        (hBi i).localItoIntegral
          (fun s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') :=
      (hBi i).localItoIntegral_congr_indist (hc i)
        ((hσ i).mul_continuous_predictable
          (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ gi i (X u ω))
            fun u ↦ ((hgi_cont i).measurable.comp (hX_ad u)).stronglyMeasurable)
          (hX_cont.mono fun _ hcω ↦ ((hgi_cont i).comp hcω).congr fun s ↦ by
            dsimp only [Function.comp_apply]
            exact (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ gi i (X u ω'))
              ((hgi_cont i).comp hcω) s).symm))
        (hG_loc i).isStronglyPredictable fun _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
          rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ gi i (X u ω'))
              ((hgi_cont i).comp hcω) s,
            predictableLeftSample_eq_of_continuous hcω s]
    obtain ⟨ν, hν_st, -, hν_ev, hσ_bi⟩ := exists_joint_localizing_stopping_fin hσ
    have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
    have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using
        NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
    have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
        F (X t ω) - F (X 0 ω) =
          multiLocalItoIntegral hB
            (fun i s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t ω +
          ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
            (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
      let σR (i : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0
      obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_quadVar_fin hB hc (hσ_bi R) hπ hmesh
      obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
      filter_upwards [hX_cont, hb, ae_all_iff.mpr hb_coord, ae_all_iff.mpr hX,
        ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq, hqv, hS_ae,
        ae_all_iff.mpr fun i ↦
          (hBi i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist (hc i) (hσ i)
            (hν_st R) (hσ_bi R i),
        ae_all_iff.mpr fun i ↦ (hG_pred_eq i).ae_eq_eval t]
        with ω hcX hbω hbω_coord hXω hσsq ⟨hg, hgPair, hqv_diag, hqv_pair⟩ hSω
          hstop hGeq htν
      let grid := fun k m ↦ (uniformNNRealGrid t (φ (ψ k)) m : ℝ)
      have hAbv_coord (i : Fin d) := continuousOn_and_bv_real_integral (X 0 ω i)
        ((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord i))
      have hX_on_Icc (i : Fin d) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
          X r.toNNReal ω i = (hBi i).itoIntegral (σR i) r.toNNReal ω +
            (X 0 ω i + ∫ u in Ioc 0 (min r.toNNReal t), b u ω i ∂nnvolume) := by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hst := hstop i r.toNNReal
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htν.le)] at hst
        change X r.toNNReal ω i =
          (hBi i).itoIntegral (σR i) r.toNNReal ω +
            (X 0 ω i + ∫ u in Ioc 0 (min r.toNNReal t), b u ω i ∂nnvolume)
        rw [hXω i r.toNNReal hr_le, hst, min_eq_left hr_le, integral_Iic_eq_Ioc_euc]; ring
      have hqv_X (i : Fin d) : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω i)
          (densityStieltjes (fun _ ↦ sq_nonneg _) (hg i)) 0 (t : ℝ) atTop grid :=
        hasPathwiseQuadVarAlong_congr_Icc
          ((hasPathwiseQuadVarAlong_comp_nat (hqv_diag i) hψ).add_of_boundedVariationOn
            t.coe_nonneg (hAbv_coord i).1 (hAbv_coord i).2)
          fun r hr ↦ (hX_on_Icc i r hr).symm
      have hcross_X (i j : Fin d) (hij : i ≠ j) (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 (t : ℝ))) :
          Tendsto (fun k ↦ ∑ m : Fin (2 ^ φ (ψ k)), h (grid k m.castSucc) *
            ((X (grid k m.succ).toNNReal ω i - X (grid k m.castSucc).toNNReal ω i) *
              (X (grid k m.succ).toNNReal ω j - X (grid k m.castSucc).toNNReal ω j)))
            atTop (𝓝 0) := by
        have hb_add := ((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord i)).add
          ((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord j))
        have hb_sub := ((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord i)).sub
          ((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord j))
        have hAbv_add := continuousOn_and_bv_real_integral (X 0 ω i + X 0 ω j) hb_add
        have hAbv_sub := continuousOn_and_bv_real_integral (X 0 ω i - X 0 ω j) hb_sub
        have hqv_add : HasPathwiseQuadVarAlong
            (fun r ↦ X r.toNNReal ω i + X r.toNNReal ω j)
            (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (hgPair i j))
            0 (t : ℝ) atTop grid :=
          hasPathwiseQuadVarAlong_congr_Icc
            ((hasPathwiseQuadVarAlong_comp_nat (hqv_pair i j hij).1 hψ).add_of_boundedVariationOn
              t.coe_nonneg hAbv_add.1 hAbv_add.2) fun r hr ↦ by
            have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
            dsimp only [Pi.add_apply]
            rw [hX_on_Icc i r hr, hX_on_Icc j r hr, min_eq_left hr_le,
              integral_add (((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord i)).mono_set
                  (Ioc_subset_Ioc_right hr_le))
                (((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord j)).mono_set
                  (Ioc_subset_Ioc_right hr_le))]
            ring
        have hqv_sub : HasPathwiseQuadVarAlong
            (fun r ↦ X r.toNNReal ω i - X r.toNNReal ω j)
            (densityStieltjes (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (hgPair i j))
            0 (t : ℝ) atTop grid :=
          hasPathwiseQuadVarAlong_congr_Icc
            ((hasPathwiseQuadVarAlong_comp_nat (hqv_pair i j hij).2 hψ).add_of_boundedVariationOn
              t.coe_nonneg hAbv_sub.1 hAbv_sub.2) fun r hr ↦ by
            have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
            dsimp only [Pi.add_apply, Pi.sub_apply]
            rw [hX_on_Icc i r hr, hX_on_Icc j r hr, min_eq_left hr_le,
              integral_sub (((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord i)).mono_set
                  (Ioc_subset_Ioc_right hr_le))
                (((integrableOn_Iic_iff_Ioc_euc t).mp (hbω_coord j)).mono_set
                  (Ioc_subset_Ioc_right hr_le))]
            ring
        exact tendsto_weighted_cross_of_hasPathwiseQuadVarAlong_add_sub_euc
          (X := fun r ↦ X r.toNNReal ω i) (Y := fun r ↦ X r.toNNReal ω j)
          hqv_add hqv_sub hh
      have hpath := tendsto_leftItoSum_euclidean_comp_of_cross_zero
        (X := fun r ↦ X r.toNNReal ω)
        (V := fun i ↦ densityStieltjes (fun _ ↦ sq_nonneg _) (hg i))
        t.coe_nonneg hqv_X hcross_X hF
      have hint_stieltjes (i : Fin d) :
          ∫ r in Ioc 0 (t : ℝ), hessianMatrix F (X r.toNNReal ω) i i
              ∂(densityStieltjes (fun _ ↦ sq_nonneg _) (hg i)).measure =
            ∫ s in Iic t, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2 ∂nnvolume := by
        have hs1 := setIntegral_densityStieltjes_eq (fun _ ↦ sq_nonneg _) (hg i) t
          (h := fun r ↦ hessianMatrix F (X r.toNNReal ω) i i)
          ((continuous_hessianMatrix_entry hF i i).comp
            (hcX.comp continuous_real_toNNReal)).continuousOn
        rw [hs1, integral_Iic_eq_Ioc_euc]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [Real.toNNReal_coe,
          ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htν.le)]
      simp_rw [Real.toNNReal_coe, Real.toNNReal_zero, hint_stieltjes] at hpath
      have hSω' : Tendsto (fun k ↦ ∑ i : Fin d,
          leftItoSum (fun s ↦ ∇ F (X s.toNNReal ω) i) (fun s ↦ X s.toNNReal ω i) (grid k)) atTop
          (𝓝 (multiLocalItoIntegral hB
              (fun i s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t ω +
            ∫ s in Iic t, ⟪∇ F (X s ω), b s ω⟫_ℝ ∂nnvolume)) := by
        have hinner_eq : (∑ i : Fin d,
            ((hBi i).localItoIntegral (fun s ω' ↦
                predictableLeftSample (fun u ω'' ↦ gi i (X u ω'')) s ω' * σ i s ω') t ω +
              ∫ s in Iic t, gi i (X s ω) * b s ω i ∂nnvolume)) =
            multiLocalItoIntegral hB
              (fun i s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t ω +
              ∫ s in Iic t, ⟪∇ F (X s ω), b s ω⟫_ℝ ∂nnvolume := by
          rw [Finset.sum_add_distrib, multiLocalItoIntegral_apply]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ hGeq i
          · rw [← integral_finsetSum Finset.univ fun i _ ↦ by
              have hgi_sm : AEStronglyMeasurable (fun s ↦ gi i (X s ω))
                  (nnvolume.restrict (Iic t)) :=
                ((hgi_cont i).comp hcX).continuousOn.aestronglyMeasurable measurableSet_Iic
              obtain ⟨Ci, hCi⟩ :=
                (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
                  ((hgi_cont i).comp hcX).continuousOn
              exact ((hbω_coord i).norm.const_mul Ci).mono'
                (hgi_sm.mul (hbω_coord i).aestronglyMeasurable)
                ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    (by simpa [Real.norm_eq_abs] using hCi s ⟨zero_le, hs⟩) (abs_nonneg _))]
            refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
            rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [gi, mul_comm]
        rw [← hinner_eq]
        refine hSω.congr fun k ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [gi, grid, Real.toNNReal_coe, uniformNNRealGrid_apply,
          Fin.val_castSucc, Fin.val_succ]
      have heq := tendsto_nhds_unique hSω' hpath
      obtain ⟨hI1, hI2⟩ := integrableOn_ito_euclidean_drift
        (g₁ := fun s ↦ ∇ F (X s ω)) (g₂ := fun i s ↦ hessianMatrix F (X s ω) i i)
        (hgrad_cont.comp hcX).continuousOn
        (fun i ↦ ((continuous_hessianMatrix_entry hF i i).comp hcX).continuousOn)
        hbω (fun i ↦ hσsq i t)
      have hsum_int : (∑ i : Fin d,
            ∫ s in Iic t, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2 ∂nnvolume) =
          ∫ s in Iic t, ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2 ∂nnvolume := by
        symm
        refine integral_finsetSum Finset.univ fun i _ ↦ ?_
        obtain ⟨Ci, hCi⟩ :=
          (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
            ((continuous_hessianMatrix_entry hF i i).comp hcX).continuousOn
        have hsm_i : AEStronglyMeasurable (fun s ↦ hessianMatrix F (X s ω) i i)
            (nnvolume.restrict (Iic t)) :=
          ((continuous_hessianMatrix_entry hF i i).comp hcX).continuousOn.aestronglyMeasurable
            measurableSet_Iic
        have hsqi := (integrableOn_Iic_iff_Ioc_euc t).mpr (hσsq i t)
        exact (hsqi.norm.const_mul Ci).mono' (hsm_i.mul hsqi.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (sq_nonneg (σ i s ω)),
              abs_of_nonneg (sq_nonneg (σ i s ω))]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hCi s ⟨zero_le, hs⟩) (sq_nonneg _))
      rw [hsum_int, ← integral_const_mul (1 / 2 : ℝ)] at heq
      rw [integral_add hI1 hI2]
      linarith
    filter_upwards [hν_ev t, ae_all_iff.mpr hon_R] with _ ⟨R, hR⟩ hon
    exact hon R hR

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section GlobalIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Global `C²(ℝᵈ)` Euclidean Itô formula for continuous Brownian semimartingales** on a raw
filtration `ℱ`: simultaneous `P`-almost-sure decomposition for all `t ≤ T`. -/
theorem ito_formula_contDiff_euclidean {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ s in Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
  have hG_loc (i : Fin d) :=
    locallyBrownianIntegrable_gradient_euclidean_mul hF hX_ad hX_cont (hσ i) i
  have hG_loc_Iic (i : Fin d) :=
    locallyBrownianIntegrable_gradient_euclidean_mul_Iic hF T hX_ad hX_cont (hσ i) i
  have hgrad_cont : Continuous (∇ F) := ContDiff.continuous_gradient hF two_ne_zero
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ +
      (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq]
      with ω hcX hbω hσsq
    have h := integrableOn_ito_euclidean_drift
      (g₁ := fun s ↦ ∇ F (X s ω)) (g₂ := fun i s ↦ hessianMatrix F (X s ω) i i)
      (hgrad_cont.comp hcX).continuousOn
      (fun i ↦ ((continuous_hessianMatrix_entry hF i i).comp hcX).continuousOn)
      hbω (fun i ↦ hσsq i T)
    exact h.1.add h.2
  have hloc_cut (t : ℝ≥0) (ht : t ≤ T) :
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) t =ᵐ[P]
      multiLocalItoIntegral hB
        (fun i s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t := by
    have hev (i : Fin d) : ∀ᵐ ω ∂P,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ (Iic T).indicator
            (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) t ω =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t ω := by
      filter_upwards [((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist (hcB i)
          (hG_loc_Iic i) (hG_loc i)).ae_eq_eval t,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_zero_on_event_ae (hcB i)
          ((hG_loc_Iic i).sub (hG_loc i)) t] with ω hsub hzero
      have h0 : (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          ((fun s ω' ↦ (Iic T).indicator
              (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) -
            fun s ω' ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') t ω = 0 :=
        hzero fun s hs ↦ by
          simp [Pi.sub_apply, indicator_of_mem (show s ∈ Iic T from hs.2.trans ht)]
      dsimp only [Pi.sub_apply] at hsub; linarith
    filter_upwards [ae_all_iff.mpr hev] with ω hω
    simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun i _ ↦ hω i
  have hfix (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
    filter_upwards [ito_formula_contDiff_euclidean_fixed_time hB hcB hF t hX_ad hX_cont hσ
        (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
        (fun i ↦ (hX i).mono fun ω h s hs ↦ h s (hs.trans ht)),
      hloc_cut t ht] with ω hω hcut
    rw [hcut]; exact hω
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hF.continuous.comp h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_euclidean_rhs
      (hB.ae_continuous_multiLocalItoIntegral hcB hG_loc_Iic) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_euclidean` where `X s ω'` appears
directly inside `multiLocalItoIntegral` without `predictableLeftSample`. -/
theorem ito_formula_contDiff_euclidean_predictable {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ s in Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (X s ω') i * σ i s ω') s) t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hgrad_cont : Continuous (∇ F) := ContDiff.continuous_gradient hF two_ne_zero
  have hcongr (i : Fin d) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator
          (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (X s ω') i * σ i s ω') s) := by
    have hp : IsStronglyPredictable ℱ
        (fun s ω ↦ (Iic T).indicator (fun _ ↦ ∇ F (X s ω) i * σ i s ω) s) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hgi : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hgrad_cont
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ ∇ F (X p.1 p.2) i * σ i p.1 p.2) :=
        (hgi.stronglyMeasurable.comp_measurable hX_pred.measurable).mul
          (hσ i).isStronglyPredictable
      have heq : Function.uncurry
          (fun s ω ↦ (Iic T).indicator (fun _ ↦ ∇ F (X s ω) i * σ i s ω) s) =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator
            (fun p : ℝ≥0 × Ω ↦ ∇ F (X p.1 p.2) i * σ i p.1 p.2) := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
      rw [heq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      (locallyBrownianIntegrable_gradient_euclidean_mul_Iic hF T hX_ad hX_cont (hσ i) i) hp
      fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ T
        · rw [indicator_of_mem (show s ∈ Iic T from hs),
            indicator_of_mem (show s ∈ Iic T from hs),
            predictableLeftSample_eq_of_continuous hcω s]
        · simp [hs]
  filter_upwards [hB.ito_formula_contDiff_euclidean hcB hF T hX_ad hX_cont hσ hb hX,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  have hsum : multiLocalItoIntegral hB
      (fun i s ω' ↦ (Iic T).indicator
        (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) t ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (X s ω') i * σ i s ω') s) t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← hsum]; exact hito t ht

end GlobalIto

end ProbabilityTheory.IsFilteredIndepPreBrownian

end GlobalEuclideanIto

/-! ### Open-domain `C²(U)` Euclidean Itô formulas -/

section OpenDomainEuclideanIto

private lemma gradient_and_hessian_eq_of_eqOn_isOpen {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    {g F : EuclideanSpace ℝ (Fin d) → ℝ} (heq : ∀ y ∈ W, g y = F y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ W) :
    ∇ g x = ∇ F x ∧ hessianMatrix g x = hessianMatrix F x := by
  have hev : g =ᶠ[𝓝 x] F := Filter.eventually_of_mem (hW.mem_nhds hx) heq
  have hdf : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ F := hev.fderiv
  refine ⟨?_, ?_⟩
  · ext i; simp only [gradient, hdf.self_of_nhds]
  · ext i j; simp only [hessianMatrix_apply, hdf.fderiv_eq]

private lemma localItoIntegral_euclidean_indicator_eq_of_eqOn_open {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ≥0 → Ω → ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hV_sub : V ⊆ U)
    {dF dg : EuclideanSpace ℝ (Fin d) → ℝ} (hdg_cont : Continuous dg) {T t : ℝ≥0} (ht : t ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hHF : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator
      (fun _ ↦ U.indicator dF (predictableLeftSample X s ω') * σ s ω') s))
    (hd_eq : ∀ x ∈ V, dg x = dF x) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, X s ω ∈ V) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ U.indicator dF (predictableLeftSample X s ω') * σ s ω') s) t ω =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ dg (predictableLeftSample X s ω') * σ s ω') s) t ω := by
  have hpredX := isStronglyPredictable_predictableLeftSample fun s ↦ (hX_ad s).stronglyMeasurable
  have hHg_full : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ dg (predictableLeftSample X s ω') * σ s ω') := by
    have hg_pred : IsStronglyPredictable ℱ (fun s ω' ↦ dg (predictableLeftSample X s ω')) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hdg_cont.stronglyMeasurable.comp_measurable hpredX.measurable
    exact hσ.mul_continuous_predictable hg_pred (hX_cont.mono fun _ hcω ↦
      (hdg_cont.comp hcω).congr fun s ↦ by
        dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcω s])
  have hHg := locallyBrownianIntegrable_indicator_Iic hHg_full T
  filter_upwards [hX_cont, (hW.localItoIntegral_sub_indist hc hHF hHg).ae_eq_eval t,
    hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg) t] with ω hcX hsub hzero hmemV
  have h0 : hW.localItoIntegral ((fun s ω' ↦ (Iic T).indicator
      (fun _ ↦ U.indicator dF (predictableLeftSample X s ω') * σ s ω') s) -
      fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ dg (predictableLeftSample X s ω') * σ s ω') s) t ω = 0 :=
    hzero fun s hs ↦ by
      have hsT : s ∈ Iic T := hs.2.trans ht
      have hxV := hmemV s hsT
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
        indicator_of_mem hsT, indicator_of_mem (hV_sub hxV), hd_eq _ hxV, sub_self]
  dsimp only [Pi.sub_apply] at hsub; linarith

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section OpenDomainIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Open-domain `C²(U)` Euclidean Itô formula (`IsOpen U`, `ContDiffOn ℝ 2 F U`)** on a raw
filtration `ℱ`: simultaneous `P`-almost-sure decomposition for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_euclidean {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ s in Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω') * σ i s ω') s)
        t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
  have hHF (i : Fin d) :=
    locallyBrownianIntegrable_gradient_euclidean_mul_on hU hF hX_ad hX_cont hX_mem (hσ i) i
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hcont_F : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (X t ω) - F (X 0 ω)) (Icc 0 T) := by
    filter_upwards [hX_cont, hX_mem] with _ hcX hmem
    exact (hF.continuousOn.comp hcX.continuousOn
      fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub continuousOn_const
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ +
      (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) (Iic T) nnvolume := by
    have hgrad_contOn : ContinuousOn (∇ F) U := continuousOn_gradient_of_isOpen hU hF
    have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
      (hF.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)).congr
        fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm
    have hF2_contOn : ContinuousOn (fderiv ℝ (fderiv ℝ F)) U :=
      ((hF1.fderivWithin hU.uniqueDiffOn (m := 0) le_rfl).congr
        fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm).continuousOn
    have hhess_contOn (i : Fin d) : ContinuousOn (fun x ↦ hessianMatrix F x i i) U := by
      have h_eval : Continuous (fun H : EuclideanSpace ℝ (Fin d) →L[ℝ]
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
          H (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) :=
        (continuous_id.clm_apply continuous_const).clm_apply continuous_const
      exact (h_eval.comp_continuousOn hF2_contOn).congr fun x _ ↦ by simp [hessianMatrix_apply]
    filter_upwards [hX_cont, hX_mem, hb, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq]
      with ω hcX hmem hbω hσsq
    have hmap : MapsTo (fun s ↦ X s ω) (Icc 0 T) U := fun s hs ↦ hmem s hs.2
    have h := integrableOn_ito_euclidean_drift
      (g₁ := fun s ↦ ∇ F (X s ω)) (g₂ := fun i s ↦ hessianMatrix F (X s ω) i i)
      (hgrad_contOn.comp hcX.continuousOn hmap)
      (fun i ↦ (hhess_contOn i).comp hcX.continuousOn hmap) hbω (fun i ↦ hσsq i T)
    exact h.1.add h.2
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω') * σ i s ω') s)
        t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem,
      ae_all_iff.mpr fun n ↦
        hB.ito_formula_contDiff_euclidean hcB (hgn_c2 n) T hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
        localItoIntegral_euclidean_indicator_eq_of_eqOn_open
          (hB.coord_isFilteredPreBrownianReal i) (hcB i) (hWn_sub n)
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            (ContDiff.continuous_gradient (hgn_c2 n) two_ne_zero))
          ht hX_ad hX_cont (hσ i) (hHF i)
          (fun x hx ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
            (gradient_and_hessian_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hx).1)]
      with ω hcX hmem hgn_ito hlocω
    have hK_cpct : IsCompact ((fun s ↦ X s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hcX.continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion U)
      (isOpen_openExhaustion U) fun x ⟨s, hs, hxs⟩ ↦
        Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hU (hmem s hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : X s ω ∈ W_n n := by
      obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U (Finset.le_sup (f := id) hkS) hxk))
    have h1 := hgn_ito n t ht
    have hloc_sum :
        multiLocalItoIntegral hB
          (fun i s ω' ↦ (Iic T).indicator
            (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω') * σ i s ω') s)
          t ω =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ (Iic T).indicator
            (fun _ ↦ ∇ (g_n n) (predictableLeftSample X s ω') i * σ i s ω') s)
          t ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun i _ ↦ hlocω n i hmemW
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hloc_sum] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    obtain ⟨hg_grad, hg_hess⟩ :=
      gradient_and_hessian_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) (hmemW s (hs.trans ht))
    rw [hg_grad, hg_hess]
  exact ae_forall_Iic_of_rat_and_T hcont_F
    (ae_continuousOn_ito_euclidean_rhs
      (hB.ae_continuous_multiLocalItoIntegral hcB hHF) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le)
    fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_euclidean` where `X s ω'`
appears directly inside `multiLocalItoIntegral` without `predictableLeftSample`. -/
theorem ito_formula_contDiffOn_euclidean_predictable {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ s in Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (X s ω') * σ i s ω') s) t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume := by
  classical
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hgrad_contOn : ContinuousOn (∇ F) U := continuousOn_gradient_of_isOpen hU hF
  have hcongr (i : Fin d) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω') * σ i s ω') s) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (X s ω') * σ i s ω') s) := by
    have hgi_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) U :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hgrad_contOn
    have hp : IsStronglyPredictable ℱ
        (fun s ω ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (X s ω) * σ i s ω) s) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ U.indicator (fun x ↦ ∇ F x i) (X p.1 p.2) * σ i p.1 p.2) :=
        (((measurable_indicator_of_isOpen_continuousOn hU hgi_cont).comp
          hX_pred.measurable).stronglyMeasurable).mul (hσ i).isStronglyPredictable
      have heq : Function.uncurry (fun s ω ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (X s ω) * σ i s ω) s) =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator
            (fun p : ℝ≥0 × Ω ↦ U.indicator (fun x ↦ ∇ F x i) (X p.1 p.2) * σ i p.1 p.2) := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
      rw [heq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      (locallyBrownianIntegrable_gradient_euclidean_mul_on hU hF hX_ad hX_cont hX_mem (hσ i) i)
      hp fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ T
        · rw [indicator_of_mem (show s ∈ Iic T from hs),
            indicator_of_mem (show s ∈ Iic T from hs),
            predictableLeftSample_eq_of_continuous hcω s]
        · simp [hs]
  filter_upwards [hB.ito_formula_contDiffOn_euclidean hcB hU hF T hX_ad hX_cont hX_mem hσ hb hX,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  have hsum : multiLocalItoIntegral hB
      (fun i s ω' ↦ (Iic T).indicator
        (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω') * σ i s ω') s)
      t ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (X s ω') * σ i s ω') s) t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← hsum]; exact hito t ht

end OpenDomainIto

end ProbabilityTheory.IsFilteredIndepPreBrownian

end OpenDomainEuclideanIto

/-! ### Negative `[Nontrivial]` domain-sharpness witness for `ContDiffOn ℝ 2 F U` -/

section DomainSharpnessWitness

namespace ProbabilityTheory

/-- **Negative sharpness witness for `ito_formula_contDiffOn_euclidean`**: on
`piGluedWienerMeasure (Fin 1)` (`[Nontrivial]`), the shifted Brownian path
`X t ω = WithLp.toLp 2 (fun _ ↦ 1 + piGluedWienerProcess (Fin 1) 0 t ω)` is adapted and
everywhere continuous, `F x = (x 0)⁻¹` is `C²` on `U = {x | 0 < x 0}`, yet the path exits `U`
with positive probability by time `1` (`¬ ∀ᵐ ω ∂P, ∀ t ≤ 1, X t ω ∈ U`). -/
theorem exists_not_forall_mem_open_euclidean_of_contDiffOn :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 1 → ℝ≥0 → Ω → ℝ) (_ : IsFilteredIndepPreBrownian ℱ B P)
      (U : Set (EuclideanSpace ℝ (Fin 1))) (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      Nontrivial Ω ∧ IsOpen U ∧ ContDiffOn ℝ 2 F U ∧ Adapted ℱ X ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      ¬ (∀ᵐ ω ∂P, ∀ t ≤ (1 : ℝ≥0), X t ω ∈ U) := by
  let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
  let P := piGluedWienerMeasure (Fin 1)
  let B := piGluedWienerProcess (Fin 1)
  let hmeas : ∀ u, StronglyMeasurable (fun ω (i : Fin 1) ↦ B i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 1) ↦ B i u ω) hmeas
  let hB : IsFilteredIndepPreBrownian ℱ B P :=
    (isPreBrownianVector_piGluedWienerProcess (Fin 1)).isFilteredIndepPreBrownian_natural hmeas
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0)⁻¹
  let X (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 (fun _ ↦ 1 + B 0 t ω)
  have hU_open : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hF_c2 : ContDiffOn ℝ 2 F U :=
    ContDiffOn.inv (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
      |>.contDiff).contDiffOn) fun _ hx ↦ ne_of_gt hx
  have hX_ad : Adapted ℱ X := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.add (hB.2.2.1 0 t))
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp <|
      continuous_pi fun _ ↦ continuous_const.add (continuous_gluedWienerProcess (ω 0))
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, U, F, X, inferInstance,
    hU_open, hF_c2, hX_ad, hX_cont, fun hae ↦ ?_⟩
  have hB0 : IsPreBrownianReal (B 0) P := hB.2.1 0
  have hpos : 0 < P {ω | B 0 1 ω < -1} := by
    have hlaw := hB0.hasLaw_eval (1 : ℝ≥0)
    have hB_meas : Measurable (B 0 1) :=
      (measurable_gluedWienerProcess 1).comp (measurable_pi_apply (0 : Fin 1))
    have heq_m : P {ω | B 0 1 ω < -1} = gaussianReal 0 1 (Iio (-1)) := by
      rw [← hlaw.map_eq, Measure.map_apply hB_meas measurableSet_Iio]; rfl
    rw [heq_m, pos_iff_ne_zero]
    intro hz
    have hvol := (gaussianReal_absolutelyContinuous' 0 (v := (1 : ℝ≥0)) one_ne_zero) hz
    simp at hvol
  have hnull : P {ω | B 0 1 ω < -1} = 0 := measure_mono_null (fun ω hω ↦ by
    intro hmem
    have h1 := hmem 1 le_rfl
    change 0 < (X 1 ω).ofLp 0 at h1
    change 0 < 1 + B 0 1 ω at h1
    linarith [h1, show B 0 1 ω < -1 from hω]) (ae_iff.mp hae)
  exact hpos.ne' hnull

end ProbabilityTheory

end DomainSharpnessWitness

end
end
