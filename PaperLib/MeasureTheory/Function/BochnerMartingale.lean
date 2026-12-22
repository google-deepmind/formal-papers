module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Bochner Upward Martingale Convergence and Kadec–Pełczyński–Rosenthal Biting

Foundational martingale-convergence and biting-subsequence infrastructure for Bochner-integrable
vector-valued functions on a finite measure space `(Ω, m0, μ)`:

1. **Contractive conditional expectation on Bochner `L^p` and Lévy upward convergence**
   (`1 ≤ p < ∞`, Banach target `E`):
   * `MeasureTheory.condExpLp`: continuous linear conditional expectation projection
     `Lp E p μ →L[ℝ] Lp E p μ` onto `lpMeas E ℝ m p μ`, with norm at most `1`, idempotence,
     range `lpMeas E ℝ m p μ`, and tower composition law `condExpLp_comp_of_le`.
   * `MeasureTheory.tendsto_condExpLp_of_mem_lpMeas_iSup`, `MeasureTheory.tendsto_condExpLp_iSup`,
     and `MeasureTheory.tendsto_eLpNorm_condExp_bochner`: Bochner `L^p` upward convergence along a
     monotone filtration `ℱ : ℕ → MeasurableSpace Ω` via Dynkin's π-λ theorem and contractivity.
   * `MeasureTheory.exists_not_tendsto_eLpNorm_condExp_top`: probability-space counterexample on `ℕ`
     showing that `p < ∞` is essential for `L^p` upward convergence.

2. **Kadec–Pełczyński–Rosenthal disjoint subsequence splitting (biting lemma)**
   (`NormedAddCommGroup` target `E`):
   * `MeasureTheory.exists_subseq_pairwise_disjoint_uniformIntegrable` and
     `MeasureTheory.exists_subseq_pairwise_disjoint_uniformIntegrable_of_integral_norm_le`: every
     `L^1`-bounded sequence of `μ`-a.e. strongly measurable maps `g : ℕ → Ω → E` admits a strictly
     increasing subsequence `φ : ℕ → ℕ` and pairwise disjoint measurable sets `A : ℕ → Set Ω` with
     `μ (A k) → 0` such that `fun k ↦ (A k)ᶜ.indicator (g (φ k))` is uniformly integrable.
   * `MeasureTheory.Lp.exists_subseq_pairwise_disjoint_lpMeas_uniformIntegrable`: sub-σ-algebra
     refinement on `lpMeas E ℝ m 1 μ`.

## Main declarations

* `MeasureTheory.condExpLp`, `MeasureTheory.condExpLp_def`, `MeasureTheory.condExpLp_coeFn`,
  `MeasureTheory.condExpLp_toLp`, `MeasureTheory.norm_condExpLp_le`,
  `MeasureTheory.norm_condExpLp_apply_le`, `MeasureTheory.condExpLp_mem_lpMeas`,
  `MeasureTheory.condExpLp_eq_self_of_mem_lpMeas`, `MeasureTheory.condExpLp_idem`,
  `MeasureTheory.isIdempotentElem_condExpLp`, `MeasureTheory.range_condExpLp`,
  `MeasureTheory.condExpLp_comp_of_le`.
* `MeasureTheory.tendsto_condExpLp_of_mem_lpMeas_iSup`, `MeasureTheory.tendsto_condExpLp_iSup`,
  `MeasureTheory.tendsto_eLpNorm_condExp_bochner`,
  `MeasureTheory.exists_not_tendsto_eLpNorm_condExp_top`.
* `MeasureTheory.exists_subseq_pairwise_disjoint_uniformIntegrable`,
  `MeasureTheory.exists_subseq_pairwise_disjoint_uniformIntegrable_of_integral_norm_le`,
  `MeasureTheory.Lp.exists_subseq_pairwise_disjoint_lpMeas_uniformIntegrable`.

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set
open scoped ENNReal NNReal Topology symmDiff

namespace MeasureTheory

/-! ### Contractive Conditional Expectation on Bochner `L^p` and Upward Convergence -/

section CondExpLp

variable {Ω E : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear conditional expectation projection on Bochner `Lp E p μ` (`1 ≤ p < ∞`) with
respect to a sub-σ-algebra `m ≤ m0` on a finite measure space, sending `g : Lp E p μ` to the `Lp`
class of `μ[g | m]`. -/
def condExpLp (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] :
    Lp E p μ →L[ℝ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun g := ((Lp.memLp g).condExp (m := m) Fact.out).toLp (μ[g | m])
      map_add' f g := by
        have hf_int : Integrable f μ := (Lp.memLp f).integrable Fact.out
        have hg_int : Integrable g μ := (Lp.memLp g).integrable Fact.out
        have h_add_ce : μ[⇑(f + g) | m] =ᵐ[μ] μ[f | m] + μ[g | m] := by
          refine (condExp_congr_ae (Lp.coeFn_add f g)).trans ?_
          refine (condExp_ae_eq_condExpL1 (μ := μ) hm (⇑f + ⇑g)).trans ?_
          rw [condExpL1_add (hm := hm) hf_int hg_int]
          exact (Lp.coeFn_add _ _).trans ((condExp_ae_eq_condExpL1 (μ := μ) hm f).symm.add
            (condExp_ae_eq_condExpL1 (μ := μ) hm g).symm)
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).condExp (m := m) Fact.out),
          MemLp.coeFn_toLp ((Lp.memLp f).condExp (m := m) Fact.out),
          MemLp.coeFn_toLp ((Lp.memLp g).condExp (m := m) Fact.out),
          Lp.coeFn_add (((Lp.memLp f).condExp (m := m) Fact.out).toLp _)
            (((Lp.memLp g).condExp (m := m) Fact.out).toLp _), h_add_ce] with ω hfg hf hg hadd hce
        simp only [hfg, hadd, Pi.add_apply, hf, hg, hce]
      map_smul' c f := by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).condExp (m := m) Fact.out),
          MemLp.coeFn_toLp ((Lp.memLp f).condExp (m := m) Fact.out),
          Lp.coeFn_smul c (((Lp.memLp f).condExp (m := m) Fact.out).toLp _),
          condExp_congr_ae (m := m) (Lp.coeFn_smul c f),
          condExp_smul (m := m) (μ := μ) c f] with ω hcf hf hsmul hcongr hc
        simp only [hcf, hsmul, Pi.smul_apply, hf, hcongr, hc, RingHom.id_apply] }
    1 fun g ↦ by
      have hp1 : 1 ≤ p := Fact.out
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
      have hp_real : 1 ≤ p.toReal := by
        rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_ne_top]
      have hg_rpow : Integrable (fun ω ↦ ‖g ω‖ ^ p.toReal) μ :=
        (integrable_norm_rpow_iff (Lp.memLp g).aestronglyMeasurable hp0 hp_ne_top).2 (Lp.memLp g)
      have hce_rpow : Integrable (fun ω ↦ ‖μ[g | m] ω‖ ^ p.toReal) μ :=
        (integrable_norm_rpow_iff integrable_condExp.aestronglyMeasurable hp0 hp_ne_top).2
          ((Lp.memLp g).condExp hp1)
      have h_lint : ∀ {u : Ω → E}, Integrable (fun ω ↦ ‖u ω‖ ^ p.toReal) μ →
          (∫⁻ ω, ‖u ω‖ₑ ^ p.toReal ∂μ) = ENNReal.ofReal (∫ ω, ‖u ω‖ ^ p.toReal ∂μ) := by
        intro u hu
        have hn : (∫ ω, ‖‖u ω‖ ^ p.toReal‖ ∂μ) = ∫ ω, ‖u ω‖ ^ p.toReal ∂μ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (by positivity))
        rw [← hn, ofReal_integral_norm_eq_lintegral_eNorm hu]
        congr 1 with ω
        rw [Real.eNorm_of_nonneg (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
      have heLp_le : eLpNorm (μ[g | m]) p μ ≤ eLpNorm g p μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top
            integrable_condExp.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top (Lp.memLp g).aestronglyMeasurable,
          h_lint hce_rpow, h_lint hg_rpow]
        exact ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (integral_norm_condExp_rpow_le hp_real hg_rpow)) (by positivity)
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) heLp_le

/-- Explicit formula for `condExpLp hm hp_ne_top` evaluated on `g : Lp E p μ`. -/
theorem condExpLp_def (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] (g : Lp E p μ) :
    condExpLp hm hp_ne_top g = ((Lp.memLp g).condExp (m := m) Fact.out).toLp (μ[g | m]) := by
  rw [condExpLp, LinearMap.mkContinuous_apply]; rfl

/-- `condExpLp hm hp_ne_top g` agrees `μ`-almost everywhere with `μ[g | m]`. -/
theorem condExpLp_coeFn (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] (g : Lp E p μ) :
    ⇑(condExpLp hm hp_ne_top g) =ᵐ[μ] μ[g | m] := by
  rw [condExpLp_def]; exact MemLp.coeFn_toLp ((Lp.memLp g).condExp Fact.out)

@[simp, grind =]
theorem condExpLp_toLp (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ]
    {f : Ω → E} (hf : MemLp f p μ) :
    condExpLp hm hp_ne_top (hf.toLp f) = (hf.condExp Fact.out).toLp (μ[f | m]) :=
  Lp.ext <| (condExpLp_coeFn hm hp_ne_top _).trans <|
    (condExp_congr_ae hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm

/-- The operator norm of `condExpLp hm hp_ne_top` on `Lp E p μ` is at most `1`. -/
theorem norm_condExpLp_le (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] :
    ‖condExpLp (E := E) (μ := μ) hm hp_ne_top‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `condExpLp hm hp_ne_top` is a contraction on `Lp E p μ`: `‖condExpLp hm hp_ne_top g‖ ≤ ‖g‖`. -/
theorem norm_condExpLp_apply_le (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ]
    (g : Lp E p μ) : ‖condExpLp hm hp_ne_top g‖ ≤ ‖g‖ := by
  calc
    ‖condExpLp hm hp_ne_top g‖
      ≤ ‖condExpLp (E := E) (μ := μ) hm hp_ne_top‖ * ‖g‖ := (condExpLp hm hp_ne_top).le_opNorm g
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_condExpLp_le hm hp_ne_top) (norm_nonneg g)
    _ = ‖g‖ := one_mul ‖g‖

/-- Every image `condExpLp hm hp_ne_top g` belongs to the sub-σ-algebra subspace
`lpMeas E ℝ m p μ`. -/
@[simp]
theorem condExpLp_mem_lpMeas (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ]
    (g : Lp E p μ) : condExpLp hm hp_ne_top g ∈ lpMeas E ℝ m p μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨μ[g | m], stronglyMeasurable_condExp, condExpLp_coeFn hm hp_ne_top g⟩

/-- `condExpLp hm hp_ne_top` fixes every element `g ∈ lpMeas E ℝ m p μ`. -/
theorem condExpLp_eq_self_of_mem_lpMeas (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ]
    {g : Lp E p μ} (hg : g ∈ lpMeas E ℝ m p μ) : condExpLp hm hp_ne_top g = g :=
  Lp.ext <| (condExpLp_coeFn hm hp_ne_top g).trans <|
    condExp_of_aestronglyMeasurable' hm (mem_lpMeas_iff_aestronglyMeasurable.mp hg)
      ((Lp.memLp g).integrable Fact.out)

@[simp, grind =]
theorem condExpLp_idem (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] (g : Lp E p μ) :
    condExpLp hm hp_ne_top (condExpLp hm hp_ne_top g) = condExpLp hm hp_ne_top g :=
  condExpLp_eq_self_of_mem_lpMeas hm hp_ne_top (condExpLp_mem_lpMeas hm hp_ne_top g)

/-- `condExpLp hm hp_ne_top` is an idempotent continuous linear endomorphism of `Lp E p μ`. -/
theorem isIdempotentElem_condExpLp (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] :
    IsIdempotentElem (condExpLp (E := E) (μ := μ) hm hp_ne_top) :=
  ContinuousLinearMap.ext (condExpLp_idem hm hp_ne_top)

/-- The range of `condExpLp hm hp_ne_top` is `lpMeas E ℝ m p μ`. -/
@[simp]
theorem range_condExpLp (hm : m ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] :
    LinearMap.range (condExpLp (E := E) (μ := μ) hm hp_ne_top).toLinearMap = lpMeas E ℝ m p μ :=
  le_antisymm (by rintro _ ⟨g, rfl⟩; exact condExpLp_mem_lpMeas hm hp_ne_top g)
    (fun g hg ↦ ⟨g, condExpLp_eq_self_of_mem_lpMeas hm hp_ne_top hg⟩)

end CondExpLp

section TowerAndLevy

private theorem indicatorConstLp_congr_set {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {s₁ s₂ : Set Ω} {hs₁ : MeasurableSet s₁}
    {hs₂ : MeasurableSet s₂} {hμ₁ : μ s₁ ≠ ∞} {hμ₂ : μ s₂ ≠ ∞} (h : s₁ = s₂) (c : E) :
    indicatorConstLp p hs₁ hμ₁ c = indicatorConstLp p hs₂ hμ₂ c := by
  subst h; rfl

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Tower law for `condExpLp`: conditioning on `m₂` and then on a coarser sub-σ-algebra `m₁ ≤ m₂`
equals conditioning directly on `m₁`. -/
theorem condExpLp_comp_of_le {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0)
    (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] :
    (condExpLp (hm₁₂.trans hm₂) hp_ne_top).comp (condExpLp hm₂ hp_ne_top) =
      condExpLp (E := E) (μ := μ) (hm₁₂.trans hm₂) hp_ne_top := by
  ext g : 1
  exact Lp.ext <| (condExpLp_coeFn (hm₁₂.trans hm₂) hp_ne_top _).trans <|
    (condExp_congr_ae (condExpLp_coeFn hm₂ hp_ne_top g)).trans <|
      (condExp_condExp_of_le hm₁₂ hm₂).trans (condExpLp_coeFn (hm₁₂.trans hm₂) hp_ne_top g).symm

/-- Closedness of the subspace of `Lp E p μ` on which a uniformly contractive sequence of
`condExpLp` projections converges to the identity. -/
private theorem isClosed_setOf_tendsto_condExpLp {ℱ : ℕ → MeasurableSpace Ω}
    (hle : ∀ n, ℱ n ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ] :
    IsClosed {h : Lp E p μ | Tendsto (fun n ↦ condExpLp (hle n) hp_ne_top h) atTop (𝓝 h)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u h hu hlim
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 3) hε3
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hu k)) (ε / 3) hε3
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : condExpLp (hle n) hp_ne_top h - h =
      condExpLp (hle n) hp_ne_top (h - u k) +
        (condExpLp (hle n) hp_ne_top (u k) - u k) + (u k - h) := by rw [map_sub]; abel
  have hk_norm : ‖u k - h‖ < ε / 3 := by simpa [dist_eq_norm] using hk k le_rfl
  have hk_norm' : ‖h - u k‖ < ε / 3 := by rwa [norm_sub_rev]
  have hN_norm : ‖condExpLp (hle n) hp_ne_top (u k) - u k‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  calc
    ‖condExpLp (hle n) hp_ne_top h - h‖
      ≤ ‖condExpLp (hle n) hp_ne_top (h - u k) + (condExpLp (hle n) hp_ne_top (u k) - u k)‖ +
          ‖u k - h‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖condExpLp (hle n) hp_ne_top (h - u k)‖ +
          ‖condExpLp (hle n) hp_ne_top (u k) - u k‖ + ‖u k - h‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖h - u k‖ + ‖condExpLp (hle n) hp_ne_top (u k) - u k‖ + ‖u k - h‖ := by
        gcongr; exact norm_condExpLp_apply_le (hle n) hp_ne_top (h - u k)
    _ < ε := by linarith

/-- **Bochner Lévy upward convergence in `L^p` on `⨆ n, ℱ n`-measurable classes.** If
`ℱ : ℕ → MeasurableSpace Ω` is a monotone sequence of sub-σ-algebras of `m0`, `1 ≤ p < ∞`, and `μ`
is a finite measure, then `condExpLp (hle n) hp_ne_top g` converges to `g` in `Lp E p μ` for every
`g ∈ lpMeas E ℝ (⨆ n, ℱ n) p μ`. -/
theorem tendsto_condExpLp_of_mem_lpMeas_iSup {ℱ : ℕ → MeasurableSpace Ω}
    (hmono : Monotone ℱ) (hle : ∀ n, ℱ n ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ]
    {g : Lp E p μ} (hg : g ∈ lpMeas E ℝ (⨆ n, ℱ n) p μ) :
    Tendsto (fun n ↦ condExpLp (hle n) hp_ne_top g) atTop (𝓝 g) := by
  let P : Lp E p μ → Prop := fun h ↦
    Tendsto (fun n ↦ condExpLp (hle n) hp_ne_top h) atTop (𝓝 h)
  have hP_zero : P 0 := by simp only [P, map_zero, tendsto_const_nhds]
  have hP_add : ∀ {u v : Lp E p μ}, P u → P v → P (u + v) := fun hu hv ↦ by
    simpa only [P, map_add] using hu.add hv
  have hP_sub : ∀ {u v : Lp E p μ}, P u → P v → P (u - v) := fun hu hv ↦ by
    simpa only [P, map_sub] using hu.sub hv
  have hP_closed : IsClosed {h : Lp E p μ | P h} :=
    isClosed_setOf_tendsto_condExpLp hle hp_ne_top
  have hle_sup : (⨆ n, ℱ n) ≤ m0 := iSup_le hle
  have hP_basic : ∀ (c : E) (n₀ : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ n₀] s),
      P (indicatorConstLp p (hle n₀ s hs) (measure_ne_top μ s) c) := fun c n₀ _ hs ↦
    tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦
      condExpLp_eq_self_of_mem_lpMeas (hle n) hp_ne_top
        (mem_lpMeas_indicatorConstLp (hle n) (hmono hn _ hs) (measure_ne_top μ _))
  have hpi : IsPiSystem {s : Set Ω | ∃ n, MeasurableSet[ℱ n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun n ↦ (ℱ n).isPiSystem_measurableSet)
      fun _ _ h s hs ↦ hmono h s hs
  have hP_ind : ∀ (c : E) (s : Set Ω) (hs : MeasurableSet[⨆ n, ℱ n] s),
      P (indicatorConstLp p (hle_sup s hs) (measure_ne_top μ s) c) := by
    intro c s hs
    induction s, hs using
        MeasurableSpace.induction_on_inter (MeasurableSpace.measurableSpace_iSup_eq ℱ) hpi with
    | empty => simpa only [indicatorConstLp_empty] using hP_zero
    | basic _ ht => rcases ht with ⟨n₀, hn₀⟩; exact hP_basic c n₀ hn₀
    | compl t ht ih =>
      have ht0 : MeasurableSet t := hle_sup t ht
      have hunion := indicatorConstLp_disjoint_union (μ := μ) (p := p) ht0 ht0.compl
        (measure_ne_top μ t) (measure_ne_top μ tᶜ) disjoint_compl_right c
      rw [indicatorConstLp_congr_set (hs₂ := MeasurableSet.univ)
        (hμ₂ := measure_ne_top μ univ) (union_compl_self t) c] at hunion
      rw [eq_sub_of_add_eq' hunion.symm]
      exact hP_sub (hP_basic c 0 MeasurableSet.univ) ih
    | iUnion f hdisj hfmeas ih =>
      let t : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, f i
      have ht_meas : ∀ N, MeasurableSet (t N) := fun N ↦
        MeasurableSet.biUnion (Finset.range N).countable_toSet fun i _ ↦ hle_sup (f i) (hfmeas i)
      have hP_t : ∀ N, P (indicatorConstLp p (ht_meas N) (measure_ne_top μ (t N)) c) := by
        intro N
        induction N with
        | zero =>
          have ht0_eq : t 0 = ∅ := by simp [t]
          rw [indicatorConstLp_congr_set (hs₂ := MeasurableSet.empty)
            (hμ₂ := by simp) ht0_eq c, indicatorConstLp_empty]
          exact hP_zero
        | succ N ihN =>
          have hdisj_N : Disjoint (t N) (f N) := by
            simp only [t, disjoint_iUnion₂_left, Finset.mem_range]
            exact fun _ hi ↦ hdisj (ne_of_lt hi)
          have ht_succ : t (N + 1) = t N ∪ f N := by
            ext ω; simp only [t, mem_iUnion, Finset.mem_range, mem_union]
            exact ⟨fun ⟨i, hi, hω⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hi).elim
              (fun hlt ↦ Or.inl ⟨i, hlt, hω⟩) (fun heq ↦ Or.inr (heq ▸ hω)),
              fun h ↦ h.elim (fun ⟨i, hi, hω⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hω⟩)
                (fun hω ↦ ⟨N, Nat.lt_succ_self N, hω⟩)⟩
          rw [indicatorConstLp_congr_set (hs₂ := (ht_meas N).union (hle_sup (f N) (hfmeas N)))
            (hμ₂ := by finiteness) ht_succ c, indicatorConstLp_disjoint_union (μ := μ) (p := p)
            (ht_meas N) (hle_sup (f N) (hfmeas N)) (measure_ne_top μ _) (measure_ne_top μ _)
            hdisj_N c]
          exact hP_add ihN (ih N)
      have ht_mono : Monotone t := fun _ _ hN ↦ biUnion_subset_biUnion_left (Finset.range_mono hN)
      have ht_iUnion : ⋃ N, t N = ⋃ i, f i := by
        ext ω; simp only [t, mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨_, i, _, hω⟩ ↦ ⟨i, hω⟩, fun ⟨i, hω⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hω⟩⟩
      have hμ_tendsto : Tendsto (fun N ↦ μ (t N)) atTop (𝓝 (μ (⋃ i, f i))) :=
        ht_iUnion ▸ tendsto_measure_iUnion_atTop ht_mono
      have hsymm_tendsto : Tendsto (fun N ↦ μ (t N ∆ (⋃ i, f i))) atTop (𝓝 0) := by
        have hsub : ∀ N, t N ⊆ ⋃ i, f i := fun N ↦ ht_iUnion ▸ subset_iUnion t N
        have heq_diff : ∀ N, μ (t N ∆ (⋃ i, f i)) = μ (⋃ i, f i) - μ (t N) := fun N ↦ by
          rw [symmDiff_of_le (hsub N), measure_sdiff (hsub N) (ht_meas N).nullMeasurableSet
            (measure_ne_top μ (t N))]
        simp_rw [heq_diff, ← tsub_self (μ (⋃ i, f i))]
        exact ENNReal.Tendsto.sub tendsto_const_nhds hμ_tendsto (.inl (measure_ne_top μ _))
      exact hP_closed.mem_of_tendsto (tendsto_indicatorConstLp_set (ht := ht_meas)
        (hμt := fun N ↦ measure_ne_top μ (t N)) (hs := hle_sup _ (MeasurableSet.iUnion hfmeas))
        (hμs := measure_ne_top μ _) (c := c) hp_ne_top hsymm_tendsto) (Eventually.of_forall hP_t)
  refine Lp.induction_stronglyMeasurable hle_sup hp_ne_top P ?_ ?_
    (hP_closed.preimage continuous_subtypeVal) g (mem_lpMeas_iff_aestronglyMeasurable.mp hg)
  · intro c s hs _; rw [Lp.simpleFunc.coe_indicatorConst]; exact hP_ind c s hs
  · intro _ _ _ _ _ _ _ hPf₁ hPf₂; exact hP_add hPf₁ hPf₂

/-- **Bochner Lévy upward convergence in `L^p`.** For any nondecreasing sequence of sub-σ-algebras
`ℱ : ℕ → MeasurableSpace Ω` of `m0`, `1 ≤ p < ∞`, finite measure `μ`, and `g : Lp E p μ`,
`condExpLp (hle n) hp_ne_top g` converges in `Lp E p μ` to `condExpLp (iSup_le hle) hp_ne_top g`. -/
theorem tendsto_condExpLp_iSup {ℱ : ℕ → MeasurableSpace Ω}
    (hmono : Monotone ℱ) (hle : ∀ n, ℱ n ≤ m0) (hp_ne_top : p ≠ ∞) [IsFiniteMeasure μ]
    (g : Lp E p μ) :
    Tendsto (fun n ↦ condExpLp (hle n) hp_ne_top g) atTop
      (𝓝 (condExpLp (iSup_le hle) hp_ne_top g)) := by
  have hle_sup : (⨆ n, ℱ n) ≤ m0 := iSup_le hle
  refine (tendsto_condExpLp_of_mem_lpMeas_iSup hmono hle hp_ne_top
    (condExpLp_mem_lpMeas hle_sup hp_ne_top g)).congr fun n ↦ ?_
  exact DFunLike.congr_fun (condExpLp_comp_of_le (E := E) (μ := μ) (le_iSup ℱ n) hle_sup hp_ne_top)
    g

/-- Function-level **Bochner Lévy upward theorem in `L^p`** (`1 ≤ p < ∞`): for any `g : Ω → E` in
`MemLp g p μ` on a finite measure space and any monotone sequence `ℱ : ℕ → MeasurableSpace Ω` with
`∀ n, ℱ n ≤ m0`, `eLpNorm (μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]) p μ → 0` as `n → ∞`. -/
theorem tendsto_eLpNorm_condExp_bochner {ℱ : ℕ → MeasurableSpace Ω}
    (hmono : Monotone ℱ) (hle : ∀ n, ℱ n ≤ m0) [IsFiniteMeasure μ]
    {g : Ω → E} (hg : MemLp g p μ) (hp_ne_top : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]) p μ) atTop (𝓝 0) := by
  have ht := tendsto_condExpLp_iSup hmono hle hp_ne_top (hg.toLp g)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at ht
  refine ht.congr fun n ↦ eLpNorm_congr_ae ?_
  exact ((condExpLp_coeFn (hle n) hp_ne_top (hg.toLp g)).trans
    (condExp_congr_ae hg.coeFn_toLp)).sub
    ((condExpLp_coeFn (iSup_le hle) hp_ne_top (hg.toLp g)).trans (condExp_congr_ae hg.coeFn_toLp))

end TowerAndLevy

section SharpnessTop

/-- Concrete probability-space counterexample on `ℕ` showing that `p < ∞` is essential in
`tendsto_eLpNorm_condExp_bochner`: for the geometric probability measure
`μ = ∑' k, (1/2)^(k+1) • dirac k`, the monotone tail-atom filtration
`ℱ n = MeasurableSpace.comap (fun k ↦ min k n) ⊤` generating `⨆ k, ℱ k = ⊤`, and the `{0, 1}`-valued
`L^∞` parity indicator `g`, one has `(1 / 2 : ℝ≥0∞) ≤ eLpNorm (μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]) ∞ μ`
for every `n : ℕ`, so `L^∞` convergence fails. -/
theorem exists_not_tendsto_eLpNorm_condExp_top :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (ℱ : ℕ → MeasurableSpace ℕ) (g : ℕ → ℝ),
      Monotone ℱ ∧
      (∀ n, ℱ n ≤ (inferInstance : MeasurableSpace ℕ)) ∧
      (⨆ k, ℱ k) = (inferInstance : MeasurableSpace ℕ) ∧
      MemLp g ∞ μ ∧
      (∀ n, (1 / 2 : ℝ≥0∞) ≤ eLpNorm (μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]) ∞ μ) ∧
      ¬ Tendsto (fun n ↦ eLpNorm (μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]) ∞ μ) atTop (𝓝 0) := by
  let w : ℕ → ℝ≥0∞ := fun k ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)
  let μ : Measure ℕ := Measure.sum fun k ↦ w k • Measure.dirac k
  have hw_sum : ∑' k : ℕ, w k = 1 := by
    simp only [w, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [ENNReal.sub_half ENNReal.one_ne_top, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, hw_sum]⟩
  let ℱ : ℕ → MeasurableSpace ℕ := fun n ↦
    MeasurableSpace.comap (fun k : ℕ ↦ min k n) (inferInstance : MeasurableSpace ℕ)
  have hmono : Monotone ℱ := monotone_nat_of_le_succ fun n ↦ by
    have hcomp : (fun k : ℕ ↦ min k n) = (fun j : ℕ ↦ min j n) ∘ (fun k : ℕ ↦ min k (n + 1)) := by
      ext k; simp only [Function.comp_apply]; omega
    dsimp only [ℱ]; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  have hle : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace ℕ) := fun _ ↦ le_top
  have hsup : (⨆ k, ℱ k) = (inferInstance : MeasurableSpace ℕ) := by
    refine le_antisymm le_top fun s _ ↦ ?_
    rw [show s = ⋃ k ∈ s, ({k} : Set ℕ) by ext; simp]
    refine MeasurableSet.biUnion (Set.countable_univ.mono (subset_univ s)) fun k _ ↦
      le_iSup ℱ (k + 1) {k} ⟨{k}, measurableSet_singleton k, ?_⟩
    ext m; simp only [mem_preimage, mem_singleton_iff]; omega
  let g : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 else 0
  have hg_memLp : MemLp g ∞ μ :=
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun k ↦ by dsimp only [g]; split_ifs <;> norm_num)
  have hcond_sup : μ[g | ⨆ k, ℱ k] = g := by
    rw [hsup]
    exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
      (hg_memLp.integrable le_top)
  have hlower : ∀ n, (1 / 2 : ℝ≥0∞) ≤ eLpNorm (μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]) ∞ μ := by
    intro n; rw [hcond_sup]; set f := μ[g | ℱ n]
    have hf_tail : ∀ k ≥ n, f k = f n := by
      have hf_meas : Measurable[ℱ n] f := stronglyMeasurable_condExp.measurable
      rcases hf_meas (measurableSet_singleton (f n)) with ⟨A, _, hA⟩
      have hnA : n ∈ A := by
        have hn_mem : n ∈ (fun k : ℕ ↦ min k n) ⁻¹' A := by rw [hA]; rfl
        simpa using hn_mem
      intro k hk
      have hk_mem : k ∈ (fun m : ℕ ↦ min m n) ⁻¹' A := by simp [Nat.min_eq_right hk, hnA]
      rwa [hA] at hk_mem
    have hsum_abs : (1 : ℝ) ≤ ‖(f - g) (2 * n)‖ + ‖(f - g) (2 * n + 1)‖ := by
      simp only [Pi.sub_apply, hf_tail (2 * n) (by omega), hf_tail (2 * n + 1) (by omega), g,
        Nat.mul_mod_right, ↓reduceIte, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero,
        Real.norm_eq_abs]
      have htri := abs_sub_le (1 : ℝ) (f n) 0
      rw [abs_sub_comm (1 : ℝ) (f n)] at htri
      linarith [show |(1 : ℝ) - 0| = 1 by norm_num]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, (1 / 2 : ℝ) ≤ ‖(f - g) k₀‖ :=
      if h1 : (1 / 2 : ℝ) ≤ ‖(f - g) (2 * n)‖ then ⟨2 * n, h1⟩ else ⟨2 * n + 1, by linarith⟩
    by_contra! hlt
    have hae : ∀ᵐ k ∂μ, ‖(f - g) k‖ₑ ≤ eLpNorm (f - g) ∞ μ := by
      rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
      exact eNorm_ae_le_eLpNormEssSup (f - g) μ
    have hk₀_enorm : (1 / 2 : ℝ≥0∞) ≤ ‖(f - g) k₀‖ₑ := by
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num
      rw [← hhalf]
      exact (ENNReal.ofReal_le_ofReal hk₀).trans_eq (ofReal_norm _)
    have hμ_zero : μ {k₀} = 0 := measure_mono_null
      (singleton_subset_iff.2 (show ¬ ‖(f - g) k₀‖ₑ ≤ eLpNorm (f - g) ∞ μ from
        not_le.2 (hlt.trans_le hk₀_enorm))) (ae_iff.1 hae)
    have hle_k₀ : w k₀ ≤ μ {k₀} := by
      rw [Measure.sum_apply _ (measurableSet_singleton k₀)]
      exact (by simp : w k₀ = (w k₀ • Measure.dirac k₀) {k₀}).trans_le
        (le_tsum (fun k : ℕ ↦ (w k • Measure.dirac k) {k₀}) k₀)
    have hw_ne_zero : w k₀ ≠ 0 := pow_ne_zero (k₀ + 1) (by simp)
    exact hw_ne_zero (le_antisymm (hμ_zero ▸ hle_k₀) zero_le)
  refine ⟨μ, hprob, ℱ, g, hmono, hle, hsup, hg_memLp, hlower, fun htend ↦ ?_⟩
  have hlim_le : (1 / 2 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' htend hlower
  norm_num at hlim_le

end SharpnessTop

/-! ### Kadec–Pełczyński–Rosenthal Disjoint Subsequence Splitting (Biting Lemma) -/

section KadecPelczynskiRosenthal

/-- Diagonal subsequence extraction on `[0, C]^ℕ`: every double sequence `α : ℕ → ℕ → ℝ` bounded in
`[0, C]` admits a strictly increasing subsequence `ψ : ℕ → ℕ` along which `α (ψ m) M` converges to
some `L M ∈ [0, C]` for every `M : ℕ`. -/
private theorem exists_subseq_tendsto_forall_nat {C : ℝ} {α : ℕ → ℕ → ℝ}
    (hα : ∀ n M, α n M ∈ Icc (0 : ℝ) C) :
    ∃ (ψ : ℕ → ℕ) (L : ℕ → ℝ),
      StrictMono ψ ∧ (∀ M, L M ∈ Icc (0 : ℝ) C) ∧
      ∀ M, Tendsto (fun m ↦ α (ψ m) M) atTop (𝓝 (L M)) := by
  let x : ℕ → ℕ → Icc (0 : ℝ) C := fun n M ↦ ⟨α n M, hα n M⟩
  obtain ⟨L_sub, ψ, hψ_mono, hψ_tend⟩ := SeqCompactSpace.tendsto_subseq x
  exact ⟨ψ, fun M ↦ (L_sub M).val, hψ_mono, fun M ↦ (L_sub M).property, fun M ↦
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.1 hψ_tend) M)⟩

/-- Real-valued absolute-continuity gauge of a nonnegative integrable function on a finite measure
space. -/
private theorem exists_setIntegral_le_of_measureReal_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Set Ω, MeasurableSet s → μ.real s ≤ δ → ∫ ω in s, f ω ∂μ ≤ η := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (memLp_one_iff_integrable.2 hf_int).eLpNorm_indicator_le le_rfl
    ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hη)
  let δ : ℝ := (min δ₀ 1).toReal
  have hmin_ne_top : min δ₀ 1 ≠ ∞ := ne_of_lt <| (min_le_right δ₀ 1).trans_lt ENNReal.one_lt_top
  refine ⟨δ, ENNReal.toReal_pos (by simp [hδ₀_pos.ne']) hmin_ne_top, fun s hs hμs ↦ ?_⟩
  have hμs_le : μ s ≤ δ₀ := by
    calc
      μ s = ENNReal.ofReal (μ.real s) := (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hμs
      _ = min δ₀ 1 := ENNReal.ofReal_toReal hmin_ne_top
      _ ≤ δ₀ := min_le_left δ₀ 1
  have h_ind_meas : AEStronglyMeasurable (s.indicator f) μ :=
    hf_int.aestronglyMeasurable.indicator hs
  have hint_eq : ∫ ω in s, f ω ∂μ = (eLpNorm (s.indicator f) 1 μ).toReal := by
    rw [← integral_indicator hs, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nonneg _) ω) h_ind_meas,
      eLpNorm_one_eq_lintegral_eNorm h_ind_meas]
    congr 2 with ω
    exact (Real.eNorm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hf_nonneg _) ω)).symm
  exact hint_eq.trans_le <| (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hδ₀ s hs.nullMeasurableSet hμs_le)).trans_eq (ENNReal.toReal_ofReal hη.le)

/-- Markov's inequality in real-measure form on a finite measure space for a nonnegative integrable
function bounded in `L^1` by `C`. -/
private theorem measureReal_ge_le_div {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) {C : ℝ} (hC : ∫ ω, f ω ∂μ ≤ C) {M : ℕ} (hM : 1 ≤ M) :
    μ.real {ω | (M : ℝ) ≤ f ω} ≤ C / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_le_iff.1 hM
  rw [le_div_iff₀ hM_pos]
  calc
    μ.real {ω | (M : ℝ) ≤ f ω} * (M : ℝ) = ∫ _ in {ω | (M : ℝ) ≤ f ω}, (M : ℝ) ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in {ω | (M : ℝ) ≤ f ω}, f ω ∂μ := setIntegral_mono_on integrableOn_const
      hf_int.integrableOn (measurableSet_le measurable_const hf_meas) fun _ hω ↦ hω
    _ ≤ ∫ ω, f ω ∂μ := setIntegral_le_integral hf_int (ae_of_all _ hf_nonneg)
    _ ≤ C := hC

/-- Coherent recursive selection of thresholds `M`, subsequence indices `m_idx`, and
absolute-continuity gauges `δ, barδ` for the Kadec–Pełczyński–Rosenthal argument. -/
private theorem exists_kpr_step_seq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {h : ℕ → Ω → ℝ} (hh_nonneg : ∀ n ω, 0 ≤ h n ω)
    (hh_int : ∀ n, Integrable (h n) μ) {α : ℕ → ℕ → ℝ} {ψ : ℕ → ℕ} {L : ℕ → ℝ}
    (hL_anti : Antitone L) (hL_tend : ∀ M, Tendsto (fun m ↦ α (ψ m) M) atTop (𝓝 (L M))) :
    ∃ (M m_idx : ℕ → ℕ) (δ barδ : ℕ → ℝ),
      StrictMono M ∧ StrictMono m_idx ∧ (∀ k, 1 ≤ M k) ∧
      (∀ k, L (M k) ≤ (⨅ N : ℕ, L N) + (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ {j k : ℕ}, j ≤ k → |α (ψ (m_idx k)) (M j) - L (M j)| ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ k, 0 < δ k) ∧ (∀ {i k : ℕ}, i ≤ k → barδ k ≤ δ i) ∧
      (∀ k, C / (M (k + 1) : ℝ) ≤ barδ k * (1 / 2 : ℝ) ^ (k + 2)) ∧
      ∀ (k : ℕ) (s : Set Ω), MeasurableSet s → μ.real s ≤ δ k →
        ∫ ω in s, h (ψ (m_idx k)) ω ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  let L_inf : ℝ := ⨅ N : ℕ, L N
  have hstep : ∀ (k : ℕ) (prev : ℕ × ℕ × ℝ × ℝ), 0 < prev.2.2.2 →
      ∃ t : ℕ × ℕ × ℝ × ℝ,
        prev.1 < t.1 ∧ prev.2.1 < t.2.1 ∧
        C / (t.1 : ℝ) ≤ prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1) ∧
        L t.1 ≤ L_inf + (1 / 2 : ℝ) ^ (k + 1) ∧
        (∀ N ∈ Finset.range (t.1 + 1), |α (ψ t.2.1) N - L N| ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
        0 < t.2.2.1 ∧ t.2.2.2 = min prev.2.2.2 t.2.2.1 ∧
        ∀ s : Set Ω, MeasurableSet s → μ.real s ≤ t.2.2.1 →
          ∫ ω in s, h (ψ t.2.1) ω ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k prev hbar_pos
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hrhs_pos : 0 < prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1) := mul_pos hbar_pos hpow
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / (prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1)))
    obtain ⟨N₂, hN₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right L_inf hpow)
    let M_next : ℕ := max (prev.1 + 1) (max N₁ N₂)
    have hM_gt : prev.1 < M_next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hM_div : C / (M_next : ℝ) ≤ prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1) := by
      have hM_pos_real : (0 : ℝ) < (M_next : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hM_gt
      rw [div_le_iff₀ hM_pos_real]
      have hN₁_le : (N₁ : ℝ) ≤ (M_next : ℝ) := by
        exact_mod_cast (le_max_left N₁ N₂).trans (le_max_right _ _)
      calc
        C ≤ (N₁ : ℝ) * (prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1)) := ((div_lt_iff₀ hrhs_pos).1 hN₁).le
        _ ≤ (M_next : ℝ) * (prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hN₁_le hrhs_pos.le
        _ = prev.2.2.2 * (1 / 2 : ℝ) ^ (k + 1) * (M_next : ℝ) := mul_comm _ _
    have hev : ∀ᶠ m in atTop,
        ∀ N ∈ Finset.range (M_next + 1), |α (ψ m) N - L N| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [eventually_all_finset]
      intro N _
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 (hL_tend N) _ hpow
      exact eventually_atTop.2 ⟨K₀, fun m hm ↦ (hK₀ m hm).le⟩
    obtain ⟨N_m, hN_m⟩ := eventually_atTop.1 hev
    let m_next : ℕ := max (prev.2.1 + 1) N_m
    obtain ⟨δ_next, hδ_pos, hδ_spec⟩ := exists_setIntegral_le_of_measureReal_le
      (hh_nonneg (ψ m_next)) (hh_int (ψ m_next)) hpow
    exact ⟨(M_next, m_next, δ_next, min prev.2.2.2 δ_next), hM_gt,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), hM_div,
      (hL_anti ((le_max_right N₁ N₂).trans (le_max_right _ _))).trans hN₂.le,
      hN_m m_next (le_max_right _ _), hδ_pos, rfl, hδ_spec⟩
  let stepFn : ℕ → ℕ × ℕ × ℝ × ℝ → ℕ × ℕ × ℝ × ℝ := fun k prev ↦
    if hpos : 0 < prev.2.2.2 then Classical.choose (hstep k prev hpos) else (0, 0, 1, 1)
  have h0_ex := hstep 0 (0, 0, 1, 1) zero_lt_one
  let seq : ℕ → ℕ × ℕ × ℝ × ℝ := Nat.rec (Classical.choose h0_ex) fun k prev ↦ stepFn (k + 1) prev
  have ht₀ := Classical.choose_spec h0_ex
  have hbar_pos : ∀ k, 0 < (seq k).2.2.2 := fun k ↦ by
    induction k with
    | zero => exact ht₀.2.2.2.2.2.2.1 ▸ lt_min zero_lt_one ht₀.2.2.2.2.2.1
    | succ k ih =>
      change 0 < (stepFn (k + 1) (seq k)).2.2.2
      simp only [stepFn, dite_eq_left ih]
      have hsp := Classical.choose_spec (hstep (k + 1) (seq k) ih)
      exact hsp.2.2.2.2.2.2.1 ▸ lt_min ih hsp.2.2.2.2.2.1
  let M : ℕ → ℕ := fun k ↦ (seq k).1
  let m_idx : ℕ → ℕ := fun k ↦ (seq k).2.1
  let δ : ℕ → ℝ := fun k ↦ (seq k).2.2.1
  let barδ : ℕ → ℝ := fun k ↦ (seq k).2.2.2
  have hsucc_spec : ∀ k,
      M k < M (k + 1) ∧ m_idx k < m_idx (k + 1) ∧
      C / (M (k + 1) : ℝ) ≤ barδ k * (1 / 2 : ℝ) ^ (k + 2) ∧
      L (M (k + 1)) ≤ L_inf + (1 / 2 : ℝ) ^ (k + 2) ∧
      (∀ N ∈ Finset.range (M (k + 1) + 1),
        |α (ψ (m_idx (k + 1))) N - L N| ≤ (1 / 2 : ℝ) ^ (k + 2)) ∧
      0 < δ (k + 1) ∧ barδ (k + 1) = min (barδ k) (δ (k + 1)) ∧
      ∀ s : Set Ω, MeasurableSet s → μ.real s ≤ δ (k + 1) →
        ∫ ω in s, h (ψ (m_idx (k + 1))) ω ∂μ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hseq_succ : seq (k + 1) = Classical.choose (hstep (k + 1) (seq k) (hbar_pos k)) :=
      dite_eq_left (hbar_pos k)
    simpa only [M, m_idx, δ, barδ, hseq_succ] using
      Classical.choose_spec (hstep (k + 1) (seq k) (hbar_pos k))
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ (hsucc_spec k).1
  have hm_mono : StrictMono m_idx := strictMono_nat_of_lt_succ fun k ↦ (hsucc_spec k).2.1
  refine ⟨M, m_idx, δ, barδ, hM_mono, hm_mono, ?_, ?_, ?_, ?_, ?_,
    fun k ↦ (hsucc_spec k).2.2.1, ?_⟩
  · rintro (_ | k)
    · exact Nat.succ_le_of_lt ht₀.1
    · exact le_trans (Nat.succ_le_of_lt ht₀.1) (hM_mono.monotone (Nat.zero_le (k + 1)))
  · rintro (_ | k); exacts [ht₀.2.2.2.1, (hsucc_spec k).2.2.2.1]
  · intro j k hjk
    have hMj_mem : M j ∈ Finset.range (M k + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (hM_mono.monotone hjk))
    rcases k with _ | k
    · exact ht₀.2.2.2.2.1 (M j) hMj_mem
    · exact (hsucc_spec k).2.2.2.2.1 (M j) hMj_mem
  · rintro (_ | k); exacts [ht₀.2.2.2.2.2.1, (hsucc_spec k).2.2.2.2.2.1]
  · intro i k hik
    induction k, hik using Nat.le_induction with
    | base =>
      rcases i with _ | i
      · change (Classical.choose h0_ex).2.2.2 ≤ (Classical.choose h0_ex).2.2.1
        rw [ht₀.2.2.2.2.2.2.1]; exact min_le_right _ _
      · rw [(hsucc_spec i).2.2.2.2.2.2.1]; exact min_le_right _ _
    | succ k _ ih =>
      rw [(hsucc_spec k).2.2.2.2.2.2.1]; exact (min_le_left _ _).trans ih
  · rintro (_ | k); exacts [ht₀.2.2.2.2.2.2.2, (hsucc_spec k).2.2.2.2.2.2.2]

/-- Tail-integral bound on `(A k)ᶜ.indicator (h (φ k))` for `k > j₀` in the
Kadec–Pełczyński–Rosenthal construction. -/
private theorem kpr_tail_eLpNorm_le {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {h₀ : Ω → ℝ}
    {A B D : Set Ω} {M_j₀ M_k : ℕ} {K : ℝ≥0} {L_j₀ L_k L_inf : ℝ} {j₀ k : ℕ}
    (hf_meas : AEStronglyMeasurable f μ) (hh_meas : Measurable h₀)
    (hh_nonneg : ∀ ω, 0 ≤ h₀ ω) (hh_int : Integrable h₀ μ)
    (hh_ae : h₀ =ᵐ[μ] fun ω ↦ ‖f ω‖) (hA_meas : MeasurableSet A)
    (hB_def : B = {ω | (M_k : ℝ) ≤ h₀ ω}) (hA_def : A = B \ D)
    (hD_meas : MeasurableSet D) (hj₀_lt : j₀ < k) (hMj₀_ge : 1 ≤ M_j₀)
    (hM_lt : M_j₀ < M_k) (hK_ge : (M_j₀ : ℝ≥0) ≤ K)
    (hBD_int : ∫ ω in B ∩ D, h₀ ω ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1))
    (hα_j₀ : (∫ ω in {ω | (M_j₀ : ℝ) ≤ h₀ ω}, h₀ ω ∂μ) - L_j₀ ≤ (1 / 2 : ℝ) ^ (k + 1))
    (hα_k : -(1 / 2 : ℝ) ^ (k + 1) ≤ (∫ ω in B, h₀ ω ∂μ) - L_k)
    (hL_j₀ : L_j₀ ≤ L_inf + (1 / 2 : ℝ) ^ (j₀ + 1)) (hL_k : L_inf ≤ L_k) :
    eLpNorm ({ω | K ≤ ‖Aᶜ.indicator f ω‖₊}.indicator (Aᶜ.indicator f)) 1 μ ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j₀) := by
  let F : Ω → E := Aᶜ.indicator f
  let u : Ω → ℝ := Aᶜ.indicator h₀
  have hF_meas : AEStronglyMeasurable F μ := hf_meas.indicator hA_meas.compl
  have hu_meas : Measurable u := hh_meas.indicator hA_meas.compl
  have hu_nonneg : ∀ ω, 0 ≤ u ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hh_nonneg _) ω
  have hu_int : Integrable u μ := hh_int.indicator hA_meas.compl
  have hu_ae : (fun ω ↦ ‖F ω‖) =ᵐ[μ] u := by
    filter_upwards [hh_ae] with ω hω
    simp only [F, u, norm_indicator_eq_indicator_norm]
    by_cases hAω : ω ∈ Aᶜ <;> simp [hAω, hω]
  set T_u : Set Ω := {ω | (M_j₀ : ℝ) ≤ u ω}
  have hTu_meas : MeasurableSet T_u := measurableSet_le measurable_const hu_meas
  have hF_ind_meas : AEStronglyMeasurable ({ω | K ≤ ‖F ω‖₊}.indicator F) μ :=
    hF_meas.indicator₀ (nullMeasurableSet_le aemeasurable_const hF_meas.nnNorm.aemeasurable)
  have hmono_K : eLpNorm ({ω | K ≤ ‖F ω‖₊}.indicator F) 1 μ ≤ eLpNorm (T_u.indicator u) 1 μ := by
    rw [← eLpNorm_norm _ hF_ind_meas]
    refine eLpNorm_mono_ae hF_ind_meas.norm ?_
    filter_upwards [hu_ae] with ω hω
    simp only [norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
    by_cases hx : K ≤ ‖F ω‖₊
    · have hx' : ω ∈ T_u := by
        have hK_real : (M_j₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
        have hx_real : (K : ℝ) ≤ ‖F ω‖ := by exact_mod_cast hx
        change (M_j₀ : ℝ) ≤ u ω; linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (hu_nonneg ω), hω]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω
  have heLp_u : eLpNorm (T_u.indicator u) 1 μ = ENNReal.ofReal (∫ ω in T_u, u ω ∂μ) := by
    have hTu_ind_int : Integrable (T_u.indicator u) μ := hu_int.indicator hTu_meas
    rw [eLpNorm_one_eq_lintegral_eNorm hTu_ind_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hTu_ind_int]
    congr 1; rw [← integral_indicator hTu_meas]
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hu_nonneg _) ω))
  let S₀ : Set Ω := {ω | (M_j₀ : ℝ) ≤ h₀ ω}
  let S₁ : Set Ω := S₀ \ B
  let S₂ : Set Ω := B ∩ D
  have hB_meas : MeasurableSet B := hB_def ▸ measurableSet_le measurable_const hh_meas
  have hMj₀_pos : (0 : ℝ) < (M_j₀ : ℝ) := by exact_mod_cast Nat.succ_le_iff.1 hMj₀_ge
  have hTu_sub : T_u ⊆ S₁ ∪ S₂ := by
    intro ω (hω_le : (M_j₀ : ℝ) ≤ u ω)
    have hω_compl : ω ∈ Aᶜ := by
      by_contra hnot; linarith [show u ω = 0 from Set.indicator_of_notMem hnot h₀]
    have hω_S₀ : ω ∈ S₀ := by
      change (M_j₀ : ℝ) ≤ h₀ ω; linarith [show u ω = h₀ ω from Set.indicator_of_mem hω_compl h₀]
    by_cases hωB : ω ∈ B
    · exact Or.inr ⟨hωB, by by_contra hnotD; exact hω_compl (hA_def ▸ ⟨hωB, hnotD⟩)⟩
    · exact Or.inl ⟨hω_S₀, hωB⟩
  have hint_S₁ : ∫ ω in S₁, h₀ ω ∂μ ≤ (1 / 2 : ℝ) ^ j₀ := by
    have hBk_sub_S₀ : B ⊆ S₀ := by
      rw [hB_def]; exact fun _ (hω : (M_k : ℝ) ≤ h₀ _) ↦ le_trans (by exact_mod_cast hM_lt.le) hω
    have hdiff_eq : ∫ ω in S₁, h₀ ω ∂μ = (∫ ω in S₀, h₀ ω ∂μ) - ∫ ω in B, h₀ ω ∂μ :=
      setIntegral_sdiff hB_meas hh_int.integrableOn hBk_sub_S₀
    have hpow_k : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j₀ + 1) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : j₀ + 2 ≤ k + 1)).trans_eq
        (by ring)
    have hpow_j₀ : (1 / 2 : ℝ) ^ (j₀ + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j₀ := by ring
    rw [hdiff_eq]
    linarith
  have hint_S₂ : ∫ ω in S₂, h₀ ω ∂μ ≤ (1 / 2 : ℝ) ^ j₀ :=
    hBD_int.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hS_disj : Disjoint S₁ S₂ := by
    rw [disjoint_iff_inf_le]; rintro ω ⟨⟨_, hnotB⟩, hB, _⟩; exact hnotB hB
  have hint_Tu : ∫ ω in T_u, u ω ∂μ ≤ 2 * (1 / 2 : ℝ) ^ j₀ := by
    calc
      ∫ ω in T_u, u ω ∂μ ≤ ∫ ω in T_u, h₀ ω ∂μ := setIntegral_mono_on hu_int.integrableOn
        hh_int.integrableOn hTu_meas fun ω _ ↦ Set.indicator_le_self' (fun _ _ ↦ hh_nonneg _) ω
      _ ≤ ∫ ω in S₁ ∪ S₂, h₀ ω ∂μ :=
        setIntegral_mono_set hh_int.integrableOn (ae_of_all _ hh_nonneg) hTu_sub.eventuallySubset
      _ = (∫ ω in S₁, h₀ ω ∂μ) + ∫ ω in S₂, h₀ ω ∂μ :=
        setIntegral_union hS_disj (hB_meas.inter hD_meas) hh_int.integrableOn hh_int.integrableOn
      _ ≤ 2 * (1 / 2 : ℝ) ^ j₀ := by linarith
  exact hmono_K.trans (heLp_u.trans_le (ENNReal.ofReal_le_ofReal hint_Tu))

/-- **Kadec–Pełczyński–Rosenthal disjoint subsequence splitting (biting lemma).** Let `(Ω, m0, μ)`
be a finite measure space, `E` a normed additive commutative group, and `g : ℕ → Ω → E` a sequence
of `μ`-a.e. strongly measurable functions with uniformly bounded `L^1` seminorm
`eLpNorm (g n) 1 μ ≤ C`. Then there exist a strictly increasing index sequence `φ : ℕ → ℕ` and
pairwise disjoint measurable sets `A : ℕ → Set Ω` with `μ (A k) → 0` such that the truncated
sequence `fun k ↦ (A k)ᶜ.indicator (g (φ k))` is uniformly integrable in `L^1(μ; E)`. -/
theorem exists_subseq_pairwise_disjoint_uniformIntegrable
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {g : ℕ → Ω → E}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ)
    (hbdd : ∃ C : ℝ≥0, ∀ n, eLpNorm (g n) 1 μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℕ → Set Ω),
      StrictMono φ ∧ (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧
      Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) ∧
      UniformIntegrable (fun k ↦ (A k)ᶜ.indicator (g (φ k))) 1 μ := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := (C₀ : ℝ) + 1
  let h : ℕ → Ω → ℝ := fun n ω ↦ ‖(hg_meas n).mk (g n) ω‖
  have hh_meas : ∀ n, Measurable (h n) := fun n ↦ (hg_meas n).stronglyMeasurable_mk.norm.measurable
  have hh_nonneg : ∀ n ω, 0 ≤ h n ω := fun _ _ ↦ norm_nonneg _
  have hh_ae : ∀ n, h n =ᵐ[μ] fun ω ↦ ‖g n ω‖ := fun n ↦ (hg_meas n).ae_eq_mk.symm.fun_comp norm
  have hg_memLp : ∀ n, MemLp (g n) 1 μ := fun n ↦
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr ((hC₀ n).trans_lt ENNReal.coe_lt_top)
  have hh_int : ∀ n, Integrable (h n) μ := fun n ↦
    ((memLp_one_iff_integrable.mp (hg_memLp n)).norm).congr (hh_ae n).symm
  have hh_int_le : ∀ n, ∫ ω, h n ω ∂μ ≤ C := fun n ↦ by
    have heq : eLpNorm (h n) 1 μ = eLpNorm (g n) 1 μ :=
      (eLpNorm_congr_ae (hh_ae n)).trans (eLpNorm_norm (g n) (hg_meas n))
    have hint_eq : ∫ ω, h n ω ∂μ = (eLpNorm (g n) 1 μ).toReal := by
      rw [← heq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hh_nonneg n)) (hh_int n).1,
        eLpNorm_one_eq_lintegral_eNorm (hh_int n).1]
      congr 2 with ω; exact (Real.eNorm_of_nonneg (hh_nonneg n ω)).symm
    exact hint_eq.trans_le
      ((ENNReal.toReal_le_coe_of_le_coe (hC₀ n)).trans (by dsimp [C]; linarith))
  let α : ℕ → ℕ → ℝ := fun n M ↦ ∫ ω in {x | (M : ℝ) ≤ h n x}, h n ω ∂μ
  have hα_mem : ∀ n M, α n M ∈ Icc (0 : ℝ) C := fun n M ↦
    ⟨setIntegral_nonneg (measurableSet_le measurable_const (hh_meas n)) fun ω _ ↦ hh_nonneg n ω,
      (setIntegral_le_integral (hh_int n) (ae_of_all _ (hh_nonneg n))).trans (hh_int_le n)⟩
  have hα_anti : ∀ n, Antitone (α n) := fun n _ _ hM ↦
    setIntegral_mono_set (hh_int n).integrableOn (ae_of_all _ (hh_nonneg n)) <|
      Eventually.of_forall fun _ (hω : _ ≤ h n _) ↦ le_trans (by exact_mod_cast hM) hω
  obtain ⟨ψ, L, hψ_mono, hL_mem, hL_tend⟩ := exists_subseq_tendsto_forall_nat hα_mem
  have hL_anti : Antitone L := fun _ _ hM ↦
    le_of_tendsto_of_tendsto (hL_tend _) (hL_tend _) (Eventually.of_forall fun m ↦ hα_anti (ψ m) hM)
  have hL_inf_le : ∀ M, (⨅ N : ℕ, L N) ≤ L M :=
    ciInf_le ⟨0, by rintro _ ⟨M, rfl⟩; exact (hL_mem M).1⟩
  obtain ⟨M, m_idx, δ, barδ, hM_mono, hm_mono, hM_ge_one, hM_L, hα_approx, hδ_pos, hbarδ_le,
    hM_div, hδ_gauge⟩ := exists_kpr_step_seq (C := C) hh_nonneg hh_int hL_anti hL_tend
  let φ : ℕ → ℕ := fun k ↦ ψ (m_idx k)
  let B : ℕ → Set Ω := fun k ↦ {ω | (M k : ℝ) ≤ h (φ k) ω}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_le measurable_const (hh_meas (φ k))
  let D : ℕ → Set Ω := fun k ↦ ⋃ i : ℕ, B (k + 1 + i)
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ MeasurableSet.iUnion fun i ↦ hB_meas _
  let A : ℕ → Set Ω := fun k ↦ B k \ D k
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hB_meas k).diff (hD_meas k)
  have hA_disj : Pairwise (Disjoint on A) := (pairwise_disjoint_on A).2 fun k₁ k₂ hk ↦
    disjoint_iff_inf_le.mpr fun ω ⟨hω₁, hω₂⟩ ↦
      hω₁.2 (mem_iUnion.2 ⟨k₂ - k₁ - 1, (show k₂ = k₁ + 1 + (k₂ - k₁ - 1) by omega) ▸ hω₂.1⟩)
  have hA_tendsto : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      ((measure_iUnion hA_disj hA_meas).symm ▸ measure_ne_top μ _)
  have hBD_int_le : ∀ k, ∫ ω in B k ∩ D k, h (φ k) ω ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hδk_pos : 0 < δ k := hδ_pos k
    have hB_succ_le : ∀ i : ℕ,
        μ (B (k + 1 + i)) ≤ ENNReal.ofReal ((δ k * (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 : ℝ) ^ i) := by
      intro i
      have hmarkov := measureReal_ge_le_div (hh_meas (φ ((k + i) + 1)))
        (hh_nonneg _) (hh_int _) (hh_int_le _) (hM_ge_one ((k + i) + 1))
      have hidx : k + 1 + i = (k + i) + 1 := by omega
      have hpow_eq : (1 / 2 : ℝ) ^ (k + i + 2) = (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ i := by
        rw [← pow_add]; congr 1; omega
      have hreal_le : μ.real (B (k + 1 + i)) ≤
          (δ k * (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 : ℝ) ^ i := by
        rw [hidx]
        exact (hmarkov.trans (hM_div (k + i))).trans <|
          (mul_le_mul_of_nonneg_right (hbarδ_le (Nat.le_add_right k i)) (by positivity)).trans_eq
            (by rw [hpow_eq, mul_assoc])
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hreal_le)
    have hμD_le : μ (D k) ≤ ENNReal.ofReal (δ k) := by
      calc
        μ (D k) ≤ ∑' i : ℕ, μ (B (k + 1 + i)) := measure_iUnion_le _
        _ ≤ ∑' i : ℕ, ENNReal.ofReal ((δ k * (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 : ℝ) ^ i) :=
          tsum_le_tsum hB_succ_le
        _ = ENNReal.ofReal (δ k * (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
          congr 1; ring
        _ ≤ ENNReal.ofReal (δ k) := ENNReal.ofReal_le_ofReal <|
          mul_le_of_le_one_right hδk_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    exact hδ_gauge k (B k ∩ D k) ((hB_meas k).inter (hD_meas k)) <|
      (measureReal_mono inter_subset_right).trans
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμD_le).trans_eq
          (ENNReal.toReal_ofReal hδk_pos.le))
  let F : ℕ → Ω → E := fun k ↦ (A k)ᶜ.indicator (g (φ k))
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k ↦
    (hg_meas (φ k)).indicator (hA_meas k).compl
  have hF_memLp : ∀ k, MemLp (F k) 1 μ := fun k ↦
    (hg_memLp (φ k)).indicator (hA_meas k).compl.nullMeasurableSet
  refine ⟨φ, A, hψ_mono.comp hm_mono, hA_meas, hA_disj, hA_tendsto, ?_⟩
  rw [uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  refine ⟨hF_meas, fun ε hε ↦ ?_⟩
  let ε_r : ℝ := (min ε 1).toReal
  have hmin_ne_top : min ε 1 ≠ ∞ := ne_of_lt <| (min_le_right ε 1).trans_lt ENNReal.one_lt_top
  have hε_r_pos : 0 < ε_r := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hmin_ne_top
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (half_pos hε_r_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K_fin, hK_fin⟩ :=
    (uniformIntegrable_finite le_rfl ENNReal.one_ne_top (fun i : Fin (j₀ +
      1) ↦ hF_memLp i.val)).spec
      one_ne_zero ENNReal.one_ne_top hε
  let K : ℝ≥0 := max K_fin (M j₀ : ℝ≥0)
  refine ⟨K, fun k ↦ ?_⟩
  by_cases hk_le : k ≤ j₀
  · refine (eLpNorm_mono (g := {x | K_fin ≤ ‖F k x‖₊}.indicator (F k))
      ((hF_meas k).indicator₀ (nullMeasurableSet_le aemeasurable_const
        (hF_meas k).nnNorm.aemeasurable)) fun ω ↦
      norm_indicator_le_of_subset (fun _ hx ↦ (le_max_left K_fin (M j₀ : ℝ≥0)).trans hx) (F k) ω)
      |>.trans (hK_fin ⟨k, Nat.lt_succ_of_le hk_le⟩)
  · have hj₀_lt : j₀ < k := Nat.lt_of_not_ge hk_le
    have htail := kpr_tail_eLpNorm_le (hg_meas (φ k)) (hh_meas (φ k)) (hh_nonneg (φ k))
      (hh_int (φ k)) (hh_ae (φ k)) (hA_meas k) rfl rfl (hD_meas k) hj₀_lt (hM_ge_one j₀)
      (hM_mono hj₀_lt) (le_max_right K_fin (M j₀ : ℝ≥0)) (hBD_int_le k)
      (abs_sub_le_iff.1 (hα_approx hj₀_lt.le)).1
      (by linarith [(abs_sub_le_iff.1 (hα_approx (le_refl k))).2]) (hM_L j₀) (hL_inf_le (M k))
    have hj₀_le : 2 * (1 / 2 : ℝ) ^ j₀ ≤ ε_r := by linarith
    exact htail.trans <| (ENNReal.ofReal_le_ofReal hj₀_le).trans <|
      (ENNReal.ofReal_toReal hmin_ne_top).trans_le (min_le_left ε 1)

/-- Bochner-integral bound variant of **Kadec–Pełczyński–Rosenthal disjoint subsequence splitting**:
given integrable functions `g : ℕ → Ω → E` on a finite measure space with uniformly bounded
`L^1` norms `∫ ω, ‖g n ω‖ ∂μ ≤ C`, there exist a strictly increasing index sequence `φ : ℕ → ℕ`
and pairwise disjoint measurable sets `A : ℕ → Set Ω` with `μ (A k) → 0` such that
`fun k ↦ (A k)ᶜ.indicator (g (φ k))` is uniformly integrable in `L^1(μ; E)`. -/
theorem exists_subseq_pairwise_disjoint_uniformIntegrable_of_integral_norm_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {g : ℕ → Ω → E}
    (hg_int : ∀ n, Integrable (g n) μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖g n ω‖ ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℕ → Set Ω),
      StrictMono φ ∧ (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧
      Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) ∧
      UniformIntegrable (fun k ↦ (A k)ᶜ.indicator (g (φ k))) 1 μ := by
  obtain ⟨C, hC⟩ := hbdd
  refine exists_subseq_pairwise_disjoint_uniformIntegrable
    (fun n ↦ (hg_int n).aestronglyMeasurable) ⟨C.toNNReal, fun n ↦ ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hg_int n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hg_int n)]
  exact (ENNReal.ofReal_le_ofReal (hC n)).trans (ENNReal.ofReal_le_coe.2 (Real.le_coe_toNNReal C))

/-- Sub-σ-algebra `Lp` corollary of **Kadec–Pełczyński–Rosenthal disjoint subsequence splitting**:
given a norm-bounded sequence `g : ℕ → Lp E 1 μ` in `lpMeas E ℝ m 1 μ` on a finite measure space,
there exist a strictly increasing subsequence `φ : ℕ → ℕ`, pairwise disjoint `m`-measurable sets
`A : ℕ → Set Ω` with `μ (A k) → 0`, and a norm-bounded sequence `g' : ℕ → Lp E 1 μ` in
`lpMeas E ℝ m 1 μ` with `g' k =ᵐ[μ] (A k)ᶜ.indicator (g (φ k))` that is uniformly integrable in
`L^1(μ; E)`. -/
theorem Lp.exists_subseq_pairwise_disjoint_lpMeas_uniformIntegrable
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : m ≤ m0)
    {g : ℕ → Lp E 1 μ} (hg : ∀ n, g n ∈ lpMeas E ℝ m 1 μ)
    (hbdd : Bornology.IsBounded (range g)) :
    ∃ (φ : ℕ → ℕ) (A : ℕ → Set Ω) (g' : ℕ → Lp E 1 μ),
      StrictMono φ ∧ (∀ k, MeasurableSet[m] (A k)) ∧ Pairwise (Disjoint on A) ∧
      Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) ∧ (∀ k, g' k ∈ lpMeas E ℝ m 1 μ) ∧
      (∀ k, ⇑(g' k) =ᵐ[μ] (A k)ᶜ.indicator (g (φ k))) ∧ Bornology.IsBounded (range g') ∧
      UniformIntegrable (fun k ↦ (g' k : Ω → E)) 1 μ := by
  let fTrim : ℕ → Lp E 1 (μ.trim hm) := fun n ↦ lpMeasToLpTrim E ℝ 1 μ hm ⟨g n, hg n⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hnorm_le : ∀ n, ‖g n‖ ≤ max R 0 := fun n ↦ (hR (g n) ⟨n, rfl⟩).trans (le_max_left R 0)
  have heLp_trim_bdd : ∃ C : ℝ≥0, ∀ n, eLpNorm (fTrim n) 1 (μ.trim hm) ≤ C := by
    refine ⟨(max R 0).toNNReal, fun n ↦ ?_⟩
    have hnorm_trim : ‖fTrim n‖ = ‖g n‖ := lpMeasSubgroupToLpTrim_norm_map hm ⟨g n, hg n⟩
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (fTrim n)), ← Lp.norm_def, hnorm_trim]
    exact (ENNReal.ofReal_le_ofReal (hnorm_le n)).trans
      (ENNReal.ofReal_le_coe.2 (Real.le_coe_toNNReal _))
  obtain ⟨φ, A, hφ_mono, hA_meas_m, hA_disj, hA_tend_trim, hUI_trim⟩ :=
    @exists_subseq_pairwise_disjoint_uniformIntegrable Ω E m (μ.trim hm) _ _
      (fun n ↦ (fTrim n : Ω → E)) (fun n ↦ Lp.aestronglyMeasurable (fTrim n)) heLp_trim_bdd
  have hA_tend : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) :=
    hA_tend_trim.congr fun k ↦ trim_measurableSet_eq hm (hA_meas_m k)
  let hmem_trunc : ∀ k, MemLp ((A k)ᶜ.indicator (g (φ k))) 1 μ := fun k ↦
    (Lp.memLp (g (φ k))).indicator (hm _ (hA_meas_m k).compl).nullMeasurableSet
  let g' : ℕ → Lp E 1 μ := fun k ↦ (hmem_trunc k).toLp ((A k)ᶜ.indicator (g (φ k)))
  have hg'_ae : ∀ k, ⇑(g' k) =ᵐ[μ] (A k)ᶜ.indicator (g (φ k)) := fun k ↦
    MemLp.coeFn_toLp (hmem_trunc k)
  have hg'_lpMeas : ∀ k, g' k ∈ lpMeas E ℝ m 1 μ := fun k ↦ by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    obtain ⟨f_mk, hf_sm, hf_ae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (hg (φ k))
    refine ⟨(A k)ᶜ.indicator f_mk, hf_sm.indicator (hA_meas_m k).compl, (hg'_ae k).trans ?_⟩
    filter_upwards [hf_ae] with ω hω
    by_cases hx : ω ∈ (A k)ᶜ <;> simp [hx, hω]
  have hg'_bdd : Bornology.IsBounded (range g') := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    have heLp_le : eLpNorm (g' k) 1 μ ≤ eLpNorm (g (φ k)) 1 μ :=
      (eLpNorm_congr_ae (hg'_ae k)).trans_le
        (eLpNorm_indicator_le _ (hm _ (hA_meas_m k).compl).nullMeasurableSet)
    exact (show ‖g' k‖ ≤ ‖g (φ k)‖ by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (g (φ k))) heLp_le).trans (hnorm_le (φ k))
  let u : ℕ → Ω → E := fun k ↦ (A k)ᶜ.indicator (fTrim (φ k))
  have hu_sm : ∀ k, StronglyMeasurable[m] (u k) := fun k ↦
    (Lp.stronglyMeasurable (fTrim (φ k))).indicator (hA_meas_m k).compl
  have hu_UI : UniformIntegrable u 1 μ := by
    rw [uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
    refine ⟨fun k ↦ ((hu_sm k).mono hm).aestronglyMeasurable, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := hUI_trim.spec one_ne_zero ENNReal.one_ne_top hε
    refine ⟨K, fun k ↦ ?_⟩
    rw [← eLpNorm_trim hm ((hu_sm k).indicator
      (@measurableSet_le _ _ _ _ _ m _ _ _ _ _ measurable_const (hu_sm k).nnNorm.measurable))]
    exact hK k
  have hu_ae_g' : ∀ k, u k =ᵐ[μ] g' k := fun k ↦ by
    have hf_ae : (fTrim (φ k) : Ω → E) =ᵐ[μ] g (φ k) :=
      lpMeasToLpTrim_ae_eq hm ⟨g (φ k), hg (φ k)⟩
    refine Filter.EventuallyEq.trans ?_ (hg'_ae k).symm
    filter_upwards [hf_ae] with ω hω
    by_cases hx : ω ∈ (A k)ᶜ <;> simp [u, hx, hω]
  exact ⟨φ, A, g', hφ_mono, hA_meas_m, hA_disj, hA_tend, hg'_lpMeas, hg'_ae, hg'_bdd,
    hu_UI.ae_eq hu_ae_g'⟩

end KadecPelczynskiRosenthal

end MeasureTheory
