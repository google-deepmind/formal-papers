module

public import PaperLib.InformationTheory.Divergence.ChainRelativeDivergence

/-!
# Reduction of Chain Relative Divergence to Discrete Shannon Entropy

Reduction of intrinsic covering-step relative divergence against canonical indexing gradings on
$\mathbb{Z}$-indexed and finite chains to discrete Shannon entropy, together with cumulative
distribution functions `chainCDF` of probability measures on $\mathbb{Z}$-indexed chains, their
endpoint limits, range extrema, and summability equivalence with finite Shannon entropy. All
results use standard Lean axioms.

## Main declarations

- **$\mathbb{Z}$-chain CDFs and limits**: `InformationTheory.chainCDF`,
  `InformationTheory.monotone_chainCDF`, `InformationTheory.intChainIncrement_chainCDF`,
  `InformationTheory.isGradingFunction_chainCDF_iff`, `InformationTheory.tendsto_chainCDF_atBot`,
  `InformationTheory.tendsto_chainCDF_atTop`, `InformationTheory.isGLB_range_chainCDF`,
  `InformationTheory.isLUB_range_chainCDF`.
- **Reduction to discrete Shannon entropy**: `InformationTheory.chainRelDiv_intIndexingGrading`,
  `InformationTheory.shannonEntropy_ne_top_iff_summable_singleton`,
  `InformationTheory.shannonEntropy_ne_top_iff_summable`,
  `InformationTheory.summableChainRelDiv_chainCDF_intIndexingGrading_iff`,
  `InformationTheory.summableChainRelDiv_chainCDF_intIndexingGrading`,
  `InformationTheory.chainRelDiv_chainCDF_intIndexingGrading`,
  `InformationTheory.chainRelDiv_chainCDF_eq_toReal_shannonEntropy`.
- **Finite-chain extrema and Shannon reduction**: `InformationTheory.isGLB_range_finChainCDF`,
  `InformationTheory.isLUB_range_finChainCDF`,
  `InformationTheory.chainRelDiv_finChainCDF_finIndexingGrading`.

## References

* Alexander Dukhovny, *Conditional Probability formula as a consequence of the Insufficient
  Reason Principle*, arXiv:2507.08040 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section ReductionToShannonEntropy

/-- Relative divergence of $F : W \to \mathbb{R}$ from `intIndexingGrading w` along
$w : \mathbb{Z} \simeq_o W$ equals $-\sum_{k \in \mathbb{Z}} \Delta_k F \log(\Delta_k F)$. -/
theorem chainRelDiv_intIndexingGrading {W : Type*} [Preorder W] (w : ℤ ≃o W) (F : W → ℝ) :
    chainRelDiv F (intIndexingGrading w) =
      - ∑' k : ℤ, intChainIncrement w F k * Real.log (intChainIncrement w F k) := by
  rw [chainRelDiv_eq_intChainRelDiv w, intChainRelDiv_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [intChainIncrement_intIndexingGrading, div_one, mul_comm]

/-- Cumulative distribution function $F_\mu(x) = \mu_{\mathbb{R}}((-\infty, x])$ of a measure
$\mu$ on a measurable preorder $W$. -/
noncomputable def chainCDF {W : Type*} [Preorder W] [MeasurableSpace W] (μ : Measure W)
    (x : W) : ℝ :=
  μ.real (Set.Iic x)

/-- Definitional unfolding of `chainCDF`. -/
theorem chainCDF_def {W : Type*} [Preorder W] [MeasurableSpace W] (μ : Measure W) :
    chainCDF μ = fun x ↦ μ.real (Set.Iic x) := by
  rfl

@[simp, grind =]
theorem chainCDF_apply {W : Type*} [Preorder W] [MeasurableSpace W] (μ : Measure W) (x : W) :
    chainCDF μ x = μ.real (Set.Iic x) := by
  rfl

/-- For any finite measure $\mu$ on a measurable preorder $W$, `chainCDF μ` is monotone. -/
theorem monotone_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W] (μ : Measure W)
    [IsFiniteMeasure μ] : Monotone (chainCDF μ) := by
  intro _ _ hxy
  exact measureReal_mono (Set.Iic_subset_Iic.2 hxy)

private lemma measurableSet_of_intOrderIso {W : Type*} [LE W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (s : Set W) : MeasurableSet s := by
  have : Countable W := Countable.of_equiv ℤ w.toEquiv
  exact s.to_countable.measurableSet

private lemma iic_eq_iic_sub_one_union {W : Type*} [Preorder W] (w : ℤ ≃o W) (k : ℤ) :
    Set.Iic (w k) = Set.Iic (w (k - 1)) ∪ {w k} := by
  ext x
  simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
  rw [← w.symm.le_iff_le, ← w.symm.le_iff_le, w.symm_apply_apply, w.symm_apply_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le h with heq | hlt
    · exact Or.inr (by simpa [heq] using (w.apply_symm_apply x).symm)
    · exact Or.inl (by omega)
  · rcases h with hle | rfl
    · omega
    · rw [w.symm_apply_apply]

/-- Along $w : \mathbb{Z} \simeq_o W$ on a measurable singleton preorder, the $k$-th chain
increment of `chainCDF μ` for a finite measure $\mu$ equals the singleton mass $\mu_{\mathbb{R}}
(\{w_k\})$. -/
theorem intChainIncrement_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsFiniteMeasure μ] (k : ℤ) :
    intChainIncrement w (chainCDF μ) k = μ.real {w k} := by
  have hdisj : Disjoint (Set.Iic (w (k - 1))) ({w k} : Set W) := by
    rw [Set.disjoint_singleton_right, Set.mem_Iic, w.le_iff_le]
    omega
  rw [intChainIncrement_apply, chainCDF_apply, chainCDF_apply, iic_eq_iic_sub_one_union w k,
    measureReal_union hdisj (measurableSet_singleton (w k))]
  ring

private lemma strictMono_int_of_sub_one_lt {f : ℤ → ℝ} (hstep : ∀ k : ℤ, f (k - 1) < f k) :
    StrictMono f := by
  intro a b hab
  have haux : ∀ n : ℕ, f a < f (a + (n + 1 : ℕ)) := by
    intro n
    induction n with
    | zero => simpa using hstep (a + 1)
    | succ n ih =>
      have h1 := hstep (a + (n : ℤ) + 2)
      rw [show a + (n : ℤ) + 2 - 1 = a + ((n : ℕ) + 1 : ℕ) by push_cast; ring,
        show a + (n : ℤ) + 2 = a + ((n + 1 : ℕ) + 1 : ℕ) by push_cast; ring] at h1
      exact ih.trans h1
  have hb : b = a + ((b - a - 1).toNat + 1 : ℕ) := by omega
  rw [hb]
  exact haux (b - a - 1).toNat

/-- Along $w : \mathbb{Z} \simeq_o W$, `chainCDF μ` of a finite measure $\mu$ is a grading function
if and only if every singleton in $W$ has nonzero $\mu$-measure. -/
theorem isGradingFunction_chainCDF_iff {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsFiniteMeasure μ] :
    IsGradingFunction (chainCDF μ) ↔ ∀ x : W, μ {x} ≠ 0 := by
  rw [isGradingFunction_iff_strictMono_comp w]
  refine ⟨fun hs x ↦ ?_, fun hpos ↦ strictMono_int_of_sub_one_lt fun k ↦ ?_⟩
  · have hlt : chainCDF μ (w (w.symm x - 1)) < chainCDF μ (w (w.symm x)) :=
      hs (sub_one_lt (w.symm x))
    have hinc := sub_pos.2 hlt
    rw [← intChainIncrement_apply, intChainIncrement_chainCDF w μ, w.apply_symm_apply,
      Measure.real] at hinc
    intro h0
    simp [h0] at hinc
  · have hinc : 0 < μ.real {w k} :=
      ENNReal.toReal_pos (hpos (w k)) (measure_ne_top μ {w k})
    rw [← intChainIncrement_chainCDF w μ k, intChainIncrement_apply] at hinc
    exact sub_pos.1 hinc

/-- For a probability measure $\mu$ on a measurable singleton preorder $W$ with
$w : \mathbb{Z} \simeq_o W$, `chainCDF μ (w k)` tends to $0$ as $k \to -\infty$. -/
theorem tendsto_chainCDF_atBot {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℤ ↦ chainCDF μ (w k)) atBot (nhds 0) := by
  have hanti : Antitone (fun n : ℕ ↦ Set.Iic (w (-(n : ℤ)))) := fun m n hmn ↦
    Set.Iic_subset_Iic.2 (w.monotone (by omega))
  have hinter : (⋂ n : ℕ, Set.Iic (w (-(n : ℤ)))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨(-w.symm x + 1).toNat, ?_⟩
    rw [← w.symm.le_iff_le, w.symm_apply_apply]
    omega
  have hmeas_tendsto := tendsto_measure_iInter_atTop (μ := μ)
    (fun n : ℕ ↦ (measurableSet_of_intOrderIso w (Set.Iic (w (-(n : ℤ))))).nullMeasurableSet)
    hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter, measure_empty] at hmeas_tendsto
  have hnat : Tendsto (fun n : ℕ ↦ chainCDF μ (w (-(n : ℤ)))) atTop (nhds 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_tendsto
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun k ↦ ha.trans_le measureReal_nonneg,
    fun b hb ↦ ?_⟩
  obtain ⟨N, hN⟩ := (hnat.eventually (gt_mem_nhds hb)).exists
  filter_upwards [eventually_le_atBot (-(N : ℤ))] with k hk
  exact (monotone_chainCDF μ (w.monotone hk)).trans_lt hN

/-- For a probability measure $\mu$ on a measurable preorder $W$ with
$w : \mathbb{Z} \simeq_o W$, `chainCDF μ (w k)` tends to $1$ as $k \to +\infty$. -/
theorem tendsto_chainCDF_atTop {W : Type*} [Preorder W] [MeasurableSpace W]
    (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℤ ↦ chainCDF μ (w k)) atTop (nhds 1) := by
  have hmono : Monotone (fun n : ℕ ↦ Set.Iic (w (n : ℤ))) := fun m n hmn ↦
    Set.Iic_subset_Iic.2 (w.monotone (Int.ofNat_le.2 hmn))
  have hunion : (⋃ n : ℕ, Set.Iic (w (n : ℤ))) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    refine ⟨(w.symm x).toNat, ?_⟩
    rw [← w.symm.le_iff_le, w.symm_apply_apply]
    omega
  have hmeas_tendsto := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion, measure_univ] at hmeas_tendsto
  have hnat : Tendsto (fun n : ℕ ↦ chainCDF μ (w (n : ℤ))) atTop (nhds 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmeas_tendsto
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun k ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hnat.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (N : ℤ)] with k hk
    exact hN.trans_le (monotone_chainCDF μ (w.monotone hk))
  · have hle : chainCDF μ (w k) ≤ 1 := by
      have h := measureReal_mono (μ := μ) (Set.subset_univ (Set.Iic (w k)))
      rwa [probReal_univ] at h
    exact hle.trans_lt hb

/-- For a probability measure $\mu$ on a measurable singleton preorder $W$ with
$w : \mathbb{Z} \simeq_o W$, the greatest lower bound of `Set.range (chainCDF μ)` is $0$. -/
theorem isGLB_range_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    IsGLB (Set.range (chainCDF μ)) 0 := by
  refine ⟨?_, fun c hc ↦ ge_of_tendsto' (tendsto_chainCDF_atBot w μ) fun k ↦ hc ⟨w k, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact measureReal_nonneg

/-- For a probability measure $\mu$ on a measurable preorder $W$ with
$w : \mathbb{Z} \simeq_o W$, the least upper bound of `Set.range (chainCDF μ)` is $1$. -/
theorem isLUB_range_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W]
    (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    IsLUB (Set.range (chainCDF μ)) 1 := by
  refine ⟨?_, fun c hc ↦ le_of_tendsto' (tendsto_chainCDF_atTop w μ) fun k ↦ hc ⟨w k, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  have h := measureReal_mono (μ := μ) (Set.subset_univ (Set.Iic x))
  rwa [probReal_univ] at h

private lemma negMulLog_measureReal_singleton_nonneg {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (x : W) : 0 ≤ Real.negMulLog (μ.real {x}) := by
  refine Real.negMulLog_nonneg measureReal_nonneg ?_
  have h := measureReal_mono (μ := μ) (Set.subset_univ ({x} : Set W))
  rwa [probReal_univ] at h

/-- A probability measure $\mu$ on a measurable space $W$ has finite discrete Shannon entropy
(`shannonEntropy μ ≠ ⊤`) if and only if $\sum_{x \in W} \mu_{\mathbb{R}}(\{x\})
\log \mu_{\mathbb{R}}(\{x\})$ is summable in $\mathbb{R}$. -/
theorem shannonEntropy_ne_top_iff_summable_singleton {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] :
    shannonEntropy μ ≠ ⊤ ↔
      Summable fun x : W ↦ μ.real {x} * Real.log (μ.real {x}) := by
  let g : W → ℝ≥0 := fun x ↦ Real.toNNReal (Real.negMulLog (μ.real {x}))
  have htsum : shannonEntropy μ = ∑' x : W, (g x : ℝ≥0∞) := by
    rw [shannonEntropy_def]
    rfl
  have hg_real : (fun x : W ↦ (g x : ℝ)) = fun x : W ↦ Real.negMulLog (μ.real {x}) := by
    ext x
    exact Real.coe_toNNReal _ (negMulLog_measureReal_singleton_nonneg μ x)
  rw [htsum, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe, hg_real]
  have hneg : (fun x : W ↦ Real.negMulLog (μ.real {x})) =
      fun x : W ↦ -(μ.real {x} * Real.log (μ.real {x})) := by
    ext x
    rw [Real.negMulLog]
    ring
  rw [hneg, summable_neg_iff]

/-- Along $w : \mathbb{Z} \simeq_o W$, a probability measure $\mu$ has finite discrete Shannon
entropy (`shannonEntropy μ ≠ ⊤`) if and only if $\sum_{k \in \mathbb{Z}} \mu_{\mathbb{R}}(\{w_k\})
\log \mu_{\mathbb{R}}(\{w_k\})$ is summable in $\mathbb{R}$. -/
theorem shannonEntropy_ne_top_iff_summable {W : Type*} [LE W] [MeasurableSpace W] (w : ℤ ≃o W)
    (μ : Measure W) [IsProbabilityMeasure μ] :
    shannonEntropy μ ≠ ⊤ ↔
      Summable fun k : ℤ ↦ μ.real {w k} * Real.log (μ.real {w k}) :=
  (shannonEntropy_ne_top_iff_summable_singleton μ).trans w.toEquiv.summable_iff.symm

/-- Along $w : \mathbb{Z} \simeq_o W$ on a measurable singleton preorder, `SummableChainRelDiv`
for `chainCDF μ` from `intIndexingGrading w` is equivalent to `shannonEntropy μ ≠ ⊤`. -/
theorem summableChainRelDiv_chainCDF_intIndexingGrading_iff {W : Type*} [Preorder W]
    [MeasurableSpace W] [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W)
    [IsProbabilityMeasure μ] :
    SummableChainRelDiv (chainCDF μ) (intIndexingGrading w) ↔ shannonEntropy μ ≠ ⊤ := by
  rw [summableChainRelDiv_iff_int w, shannonEntropy_ne_top_iff_summable w]
  refine summable_congr fun k ↦ ?_
  rw [intChainIncrement_chainCDF w μ, intChainIncrement_intIndexingGrading, div_one, mul_comm]

/-- When `shannonEntropy μ ≠ ⊤`, the relative divergence series of `chainCDF μ` from
`intIndexingGrading w` is summable. -/
theorem summableChainRelDiv_chainCDF_intIndexingGrading {W : Type*} [Preorder W]
    [MeasurableSpace W] [MeasurableSingletonClass W] (w : ℤ ≃o W) {μ : Measure W}
    [IsProbabilityMeasure μ] (hH : shannonEntropy μ ≠ ⊤) :
    SummableChainRelDiv (chainCDF μ) (intIndexingGrading w) :=
  (summableChainRelDiv_chainCDF_intIndexingGrading_iff w μ).2 hH

/-- **Reduction of relative divergence to the Shannon entropy series**: for a probability measure
$\mu$ on a measurable singleton preorder $W$ with $w : \mathbb{Z} \simeq_o W$,
$\mathcal{D}(F_\mu \Vert I)\vert_W = -\sum_{k \in \mathbb{Z}} \mu_{\mathbb{R}}(\{w_k\})
\log \mu_{\mathbb{R}}(\{w_k\})$. -/
theorem chainRelDiv_chainCDF_intIndexingGrading {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    chainRelDiv (chainCDF μ) (intIndexingGrading w) =
      - ∑' k : ℤ, μ.real {w k} * Real.log (μ.real {w k}) := by
  rw [chainRelDiv_intIndexingGrading w]
  simp_rw [intChainIncrement_chainCDF w μ]

/-- **Reduction of relative divergence to real-valued discrete Shannon entropy**: when
`shannonEntropy μ ≠ ⊤`, $\mathcal{D}(F_\mu \Vert I)\vert_W = (H(\mu))_{\mathbb{R}}$. -/
theorem chainRelDiv_chainCDF_eq_toReal_shannonEntropy {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) {μ : Measure W} [IsProbabilityMeasure μ]
    (hH : shannonEntropy μ ≠ ⊤) :
    chainRelDiv (chainCDF μ) (intIndexingGrading w) = (shannonEntropy μ).toReal := by
  let g : ℤ → ℝ≥0 := fun k ↦ Real.toNNReal (Real.negMulLog (μ.real {w k}))
  have htsum : shannonEntropy μ = ∑' k : ℤ, (g k : ℝ≥0∞) := by
    rw [shannonEntropy_def, ← w.toEquiv.tsum_eq]
    rfl
  have hsum_enn : (∑' k : ℤ, (g k : ℝ≥0∞)) ≠ ⊤ := htsum ▸ hH
  have hsum_nn : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 hsum_enn
  rw [chainRelDiv_chainCDF_intIndexingGrading w μ, htsum, ← ENNReal.coe_tsum hsum_nn,
    ENNReal.coe_toReal, NNReal.coe_tsum]
  have hg_real : ∀ k : ℤ, (g k : ℝ) = -(μ.real {w k} * Real.log (μ.real {w k})) := fun k ↦ by
    rw [Real.coe_toNNReal _ (negMulLog_measureReal_singleton_nonneg μ (w k)), Real.negMulLog]
    ring
  rw [← tsum_neg]
  exact tsum_congr fun k ↦ (hg_real k).symm

/-- The greatest lower bound of `Set.range (finChainCDF w p)` is $0$. -/
theorem isGLB_range_finChainCDF {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (p : PMF (Fin n)) : IsGLB (Set.range (finChainCDF w p)) 0 := by
  refine IsLeast.isGLB ⟨⟨w 0, finChainCDF_zero w p⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← finChainCDF_zero w p]
  exact monotone_finChainCDF w p (by simpa using w.monotone (Fin.zero_le (w.symm x)))

/-- The least upper bound of `Set.range (finChainCDF w p)` is $1$. -/
theorem isLUB_range_finChainCDF {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (p : PMF (Fin n)) : IsLUB (Set.range (finChainCDF w p)) 1 := by
  refine IsGreatest.isLUB ⟨⟨w (Fin.last n), finChainCDF_last w p⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← finChainCDF_last w p]
  exact monotone_finChainCDF w p (by simpa using w.monotone (Fin.le_last (w.symm x)))

/-- Finite-chain reduction of relative divergence from `finIndexingGrading w` to real-valued
Shannon entropy `pmfShannonEntropyReal p`. -/
theorem chainRelDiv_finChainCDF_finIndexingGrading {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    chainRelDiv (finChainCDF w p) (finIndexingGrading w) = pmfShannonEntropyReal p := by
  rw [chainRelDiv_eq_sum_fin w, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : finIndexingGrading w (w i.succ) - finIndexingGrading w (w i.castSucc) = 1 := by
    simp [Fin.val_succ, Fin.val_castSucc]
  rw [finChainCDF_succ_sub_castSucc, hden, div_one, Real.negMulLog]
  ring

end ReductionToShannonEntropy

end InformationTheory
