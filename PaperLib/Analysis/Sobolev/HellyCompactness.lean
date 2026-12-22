module

public import PaperLib.Analysis.BoundedVariation.Helly.Selection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Helly--Aubin--Lions `L²` Compactness and Smooth Countable Dense Families

This module develops reusable compactness infrastructure for parabolic PDEs whose time derivatives
lie only in `L¹((a, b); X*)` or whose scalar pairings have uniformly bounded Jordan variation:

1. **Finite-rank orthogonal-projection approximation of compact operators**:
   for a compact linear operator `ι : V →L[ℝ] H` into a real inner product space `H` and any
   increasing sequence of subspaces `S K ≤ H` admitting orthogonal projections whose union is dense
   in `H`, `‖(I - P_{S K}) ∘ ι‖ → 0` in operator norm
   (`TauCeti.tendsto_norm_sub_starProjection_comp_compact`, specialized to prefix spans
   `TauCeti.spanPrefix D K` of a countable total sequence `D : ℕ → H` in
   `TauCeti.tendsto_norm_sub_orthogonalProjection_comp_compact`).
2. **Bounded variation of Bochner primitives, diagonal Helly selection, and `L²` compactness**:
   `TauCeti.eVariationOn_Icc_le_of_eq_add_intervalIntegral` bounds the total variation of a path
   `f t = c + ∫ s in a..t, g s` by `∫ t in a..b, ‖g t‖`;
   `TauCeti.exists_subseq_forall_tendsto_Icc_of_eVariationOn_le` extracts a common subsequence for
   countably many bounded-variation scalar pairings by Cantor diagonalization; and
   `TauCeti.exists_subseq_tendsto_L2_of_compact_of_bv_pairing` combines projection approximation,
   finite-dimensional pointwise convergence, and dominated convergence to obtain strong
   `L²((a, b); H)` sequential compactness.
3. **Countable smooth bounded dense test families in `L²(Ω)`**:
   on any bounded set `Ω ⊆ EuclideanSpace ℝ (Fin N)`, `TauCeti.exists_countable_smooth_dense_L2`
   constructs a countable family of `C^∞` functions (monomials) with uniformly bounded values and
   gradients on `Ω` whose linear span is dense in `L²(Ω)`.
4. **Active witness and compactness-sharpness counterexample**:
   on `ℓ²(ℕ; ℝ)`, `TauCeti.exists_nontrivial_helly_compact_witness` exhibits a nontrivial active
   witness using the finite-rank projection `(spanPrefix D 1).starProjection`
   (`TauCeti.isCompactOperator_starProjection_spanPrefix`), while
   `TauCeti.not_exists_subseq_tendsto_L2_hellyHilbertCounterexample` uses
   `BoundedVariationOn.hellyHilbertCounterexample` with `ι = id` to show compactness of `ι` is
   sharp.

## Main declarations

- `TauCeti.spanPrefix`, `TauCeti.spanPrefix_def`, `TauCeti.spanPrefix_zero`,
  `TauCeti.mem_spanPrefix_of_lt`, `TauCeti.monotone_spanPrefix`, `TauCeti.iSup_spanPrefix`,
  `TauCeti.isCompactOperator_starProjection_spanPrefix`
- `TauCeti.tendsto_norm_sub_starProjection_comp_compact`,
  `TauCeti.tendsto_norm_sub_orthogonalProjection_comp_compact`
- `TauCeti.eVariationOn_Icc_le_of_eq_add_intervalIntegral`,
  `TauCeti.exists_subseq_forall_tendsto_Icc_of_eVariationOn_le`
- `TauCeti.exists_subseq_tendsto_L2_of_compact_of_bv_pairing`
- `TauCeti.exists_countable_smooth_dense_L2`
- `TauCeti.exists_nontrivial_helly_compact_witness`,
  `TauCeti.not_exists_subseq_tendsto_L2_hellyHilbertCounterexample`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### Prefix Subspaces and Finite-Rank Approximation of Compact Operators -/

section PrefixAndCompactApprox

/-- The finite-dimensional subspace spanned by the first `K` vectors `D 0, ..., D (K - 1)`. -/
def spanPrefix {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℕ → E) (K : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (D '' (Finset.range K : Set ℕ))

/-- Unfolding identity for `TauCeti.spanPrefix`. -/
theorem spanPrefix_def {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℕ → E) (K : ℕ) :
    spanPrefix D K = Submodule.span ℝ (D '' (Finset.range K : Set ℕ)) := by
  rfl

@[simp, grind =]
theorem spanPrefix_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℕ → E) :
    spanPrefix D 0 = ⊥ := by
  simp [spanPrefix_def]

/-- For every `k < K`, the vector `D k` lies in `spanPrefix D K`. -/
theorem mem_spanPrefix_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {D : ℕ → E}
    {k K : ℕ} (hk : k < K) : D k ∈ spanPrefix D K :=
  Submodule.subset_span ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- The prefix spans `spanPrefix D K` form a monotone nondecreasing chain of submodules. -/
theorem monotone_spanPrefix {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℕ → E) :
    Monotone (spanPrefix D) := fun _ _ hK ↦ by
  rw [spanPrefix_def, spanPrefix_def]
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hK)))

/-- The supremum of the prefix spans `spanPrefix D K` equals `Submodule.span ℝ (Set.range D)`. -/
theorem iSup_spanPrefix {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℕ → E) :
    (⨆ K : ℕ, spanPrefix D K) = Submodule.span ℝ (Set.range D) := by
  refine le_antisymm (iSup_le fun K ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [spanPrefix_def]; exact Submodule.span_mono (Set.image_subset_range D _)
  · rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1) (mem_spanPrefix_of_lt (Nat.lt_succ_self k))

/-- Every prefix span `spanPrefix D K` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalSpanPrefix {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : ℕ → E) (K : ℕ) : FiniteDimensional ℝ (spanPrefix D K) := by
  rw [spanPrefix_def]
  exact FiniteDimensional.span_of_finite ℝ ((Finset.range K).finite_toSet.image D)

/-- Every prefix span `spanPrefix D K` in a real inner product space admits an orthogonal
projection. -/
instance instHasOrthogonalProjectionSpanPrefix {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (D : ℕ → H) (K : ℕ) :
    (spanPrefix D K).HasOrthogonalProjection := by
  have : CompleteSpace (spanPrefix D K) := FiniteDimensional.completeSpace ℝ (spanPrefix D K)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := spanPrefix D K)

/-- The orthogonal projection `(spanPrefix D K).starProjection` onto a finite-dimensional prefix
subspace is a compact linear operator. -/
theorem isCompactOperator_starProjection_spanPrefix {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (D : ℕ → H) (K : ℕ) :
    IsCompactOperator ((spanPrefix D K).starProjection : H → H) := by
  have honto : IsCompactOperator ((spanPrefix D K).orthogonalProjectionOnto : H → _) := by
    simpa only [Function.id_comp] using
      isCompactOperator_id.comp_clm (spanPrefix D K).orthogonalProjectionOnto
  simpa only [Submodule.starProjection, ContinuousLinearMap.coe_comp] using
    honto.clm_comp (spanPrefix D K).subtypeL

/-- **Uniform operator-norm approximation of a compact operator by orthogonal projections**:
if `ι : V →L[ℝ] H` is a compact linear operator into a real inner product space `H` and
`S : ℕ → Submodule ℝ H` is a monotone chain of subspaces with orthogonal projections whose union is
dense in `H`, then `‖(id - (S K).starProjection) ∘ ι‖ → 0` as `K → ∞`. -/
theorem tendsto_norm_sub_starProjection_comp_compact
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} (hι : IsCompactOperator ι)
    {S : ℕ → Submodule ℝ H} [∀ K, (S K).HasOrthogonalProjection]
    (hS_mono : Monotone S) (hS_dense : (⨆ K, S K).topologicalClosure = ⊤) :
    Tendsto (fun K : ℕ ↦ ‖(ContinuousLinearMap.id ℝ H - (S K).starProjection).comp ι‖)
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, -, hF_fin, hF_cover⟩ :=
    (hι.isCompact_closure_image_closedBall 1).elim_finite_subcover_image
    (c := fun y : H ↦ Metric.ball y (ε / 3)) (fun _ _ ↦ isOpen_ball)
    (fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (by positivity)))
  have happrox : ∀ y : H, ∃ (K : ℕ) (z : H), z ∈ S K ∧ dist y z < ε / 3 := fun y ↦ by
    have hy_cl : y ∈ closure ((⨆ K, S K : Submodule ℝ H) : Set H) := by
      have : y ∈ (⨆ K, S K).topologicalClosure := by rw [hS_dense]; trivial
      exact this
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hy_cl (ε / 3) (by positivity)
    obtain ⟨K, hKz⟩ := (Submodule.mem_iSup_of_directed S hS_mono.directed_le).mp hz_mem
    exact ⟨K, z, hKz, hz_dist⟩
  choose K_of z_of hz_mem hz_dist using happrox
  refine ⟨hF_fin.toFinset.sup K_of, fun K hK ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖(ContinuousLinearMap.id ℝ H - (S K).starProjection).comp ι‖ ≤ 2 / 3 * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : V := ‖v‖⁻¹ • v
      have hw_mem : w ∈ closedBall (0 : V) 1 := by
        simp [w, mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp (hF_cover (subset_closure ⟨w, hw_mem, rfl⟩))
      have hzK : z_of y ∈ S K :=
        hS_mono ((Finset.le_sup (f := K_of) (hF_fin.mem_toFinset.mpr hyF)).trans hK) (hz_mem y)
      have hproj : ‖ι w - (S K).starProjection (ι w)‖ ≤ 2 / 3 * ε := calc
        ‖ι w - (S K).starProjection (ι w)‖ = Metric.infDist (ι w) (S K : Set H) := by
          rw [← dist_eq_norm, (S K).dist_starProjection_eq_infDist]
        _ ≤ dist (ι w) (z_of y) := Metric.infDist_le_dist_of_mem hzK
        _ ≤ dist (ι w) y + dist y (z_of y) := dist_triangle _ _ _
        _ ≤ ε / 3 + ε / 3 := add_le_add (Metric.mem_ball.mp hy_ball).le (hz_dist y).le
        _ = 2 / 3 * ε := by ring
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      calc
        ‖((ContinuousLinearMap.id ℝ H - (S K).starProjection).comp ι) v‖
            = ‖‖v‖ • ((ContinuousLinearMap.id ℝ H - (S K).starProjection).comp ι) w‖ := by
              conv_lhs => rw [hv_eq, map_smul]
        _ = ‖v‖ * ‖ι w - (S K).starProjection (ι w)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hv_pos.le]; simp
        _ ≤ 2 / 3 * ε * ‖v‖ := by linarith [mul_le_mul_of_nonneg_left hproj hv_pos.le]
  linarith

/-- **Finite-rank orthogonal-projection approximation of a compact operator along a total
sequence**: if `ι : V →L[ℝ] H` is compact and `D : ℕ → H` has dense linear span in `H`, then the
orthogonal projections `(spanPrefix D K).starProjection` onto `span {D 0, ..., D (K - 1)}` satisfy
`‖(id - (spanPrefix D K).starProjection) ∘ ι‖ → 0` as `K → ∞`. -/
theorem tendsto_norm_sub_orthogonalProjection_comp_compact
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} (hι : IsCompactOperator ι)
    {D : ℕ → H} (hD : (Submodule.span ℝ (Set.range D)).topologicalClosure = ⊤) :
    Tendsto (fun K : ℕ ↦ ‖(ContinuousLinearMap.id ℝ H - (spanPrefix D K).starProjection).comp ι‖)
      atTop (𝓝 0) :=
  tendsto_norm_sub_starProjection_comp_compact hι (monotone_spanPrefix D)
    (by rw [iSup_spanPrefix]; exact hD)

end PrefixAndCompactApprox

/-! ### Total Variation of Bochner Primitives and Diagonal Helly Selection -/

section VariationAndDiagonalHelly

/-- **Jordan variation bound for an interval-integral primitive**: if `a ≤ b`, `g : ℝ → E` is
interval-integrable on `[a, b]`, and `f t = c + ∫ s in a..t, g s` for all `t ∈ Set.Icc a b`, then
`eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖g t‖)`. -/
theorem eVariationOn_Icc_le_of_eq_add_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → E} {c : E} (hg : IntervalIntegrable g volume a b)
    (hf : ∀ t ∈ Icc a b, f t = c + ∫ s in a..t, g s) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖g t‖) := by
  have hg_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg
  have hcongr : EqOn f ((fun y : E ↦ c + y) ∘ fun t ↦ ∫ s in Ioc a t, g s) (Icc a b) :=
    fun t ht ↦ by simp only [Function.comp_apply, hf t ht, intervalIntegral.integral_of_le ht.1]
  have hshift := eVariationOn.comp_eq_of_edist_eq (g := fun y : E ↦ c + y)
    (f := fun t ↦ ∫ s in Ioc a t, g s) (s := Icc a b) (fun _ _ _ _ ↦ edist_add_left c _ _)
  rw [eVariationOn.congr hcongr, hshift, intervalIntegral.integral_of_le hab]
  exact (eVariationOn.mono _ Icc_subset_Iic_self).trans hg_ioc.eVariationOn_integral_Ioc_le

/-- **Diagonal Helly selection for countably many bounded-variation scalar pairings**: given a
countable family of sequences `f : ℕ → ℕ → ℝ → ℝ` that are uniformly bounded and of uniformly
bounded Jordan variation on `Set.Icc a b` for each index `k : ℕ`, there exists a single strictly
increasing subsequence `φ : ℕ → ℕ` along which `f k (φ m) t` converges pointwise on `Set.Icc a b`
for every `k : ℕ`. -/
theorem exists_subseq_forall_tendsto_Icc_of_eVariationOn_le
    {a b : ℝ} {f : ℕ → ℕ → ℝ → ℝ}
    (hB : ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ t ∈ Icc a b, |f k n t| ≤ B)
    (hV : ∀ k : ℕ, ∃ C : ℝ, ∀ n, eVariationOn (f k n) (Icc a b) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ∃ g : ℝ → ℝ, ∀ t ∈ Icc a b, Tendsto (fun m ↦ f k (φ m) t) atTop (𝓝 (g t)) := by
  classical
  rcases lt_or_ge b a with hba | hab
  · refine ⟨id, strictMono_id, fun _ ↦ ⟨0, fun t ht ↦ ?_⟩⟩
    rw [Icc_eq_empty_of_lt hba] at ht; exact ht.elim
  · have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ),
        ∃ (χ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono χ ∧
          ∀ t ∈ Icc a b, Tendsto (fun m ↦ f k (ψ (χ m)) t) atTop (𝓝 (g t)) := fun k ψ ↦ by
      obtain ⟨B, hBk⟩ := hB k; obtain ⟨C, hCk⟩ := hV k
      have hM : ∀ m, ‖f k (ψ m) a‖ ≤ B :=
        fun m ↦ by rw [Real.norm_eq_abs]; exact hBk (ψ m) a (left_mem_Icc.mpr hab)
      obtain ⟨χ, g, hχ, -, hconv, -, -⟩ :=
        BoundedVariationOn.exists_subseq_tendsto_Icc (f := fun m ↦ f k (ψ m))
          (V := Real.toNNReal C) hM (fun m ↦ hCk (ψ m))
      exact ⟨χ, g, hχ, hconv⟩
    let next : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun k ψ ↦ (hstep k ψ).choose
    have hnext_mono : ∀ k ψ, StrictMono (next k ψ) :=
      fun k ψ ↦ (hstep k ψ).choose_spec.choose_spec.1
    let g_of : ℕ → (ℕ → ℕ) → ℝ → ℝ := fun k ψ ↦ (hstep k ψ).choose_spec.choose
    have hg_conv : ∀ k ψ, ∀ t ∈ Icc a b,
        Tendsto (fun m ↦ f k (ψ (next k ψ m)) t) atTop (𝓝 (g_of k ψ t)) :=
      fun k ψ ↦ (hstep k ψ).choose_spec.choose_spec.2
    let seq : ℕ → ℕ → ℕ := Nat.rec id fun k ψ ↦ ψ ∘ next k ψ
    have hseq_mono : ∀ k, StrictMono (seq k) := fun k ↦ by
      induction k with
      | zero => exact strictMono_id
      | succ k ih => exact ih.comp (hnext_mono k (seq k))
    have hseq_factor : ∀ k j, k ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq j = seq k ∘ τ := by
      intro k j hkj
      induction hkj with
      | refl => exact ⟨id, strictMono_id, rfl⟩
      | @step j _ ih =>
        obtain ⟨τ, hτ, hEq⟩ := ih
        refine ⟨τ ∘ next j (seq j), hτ.comp (hnext_mono j (seq j)), ?_⟩
        change seq j ∘ next j (seq j) = seq k ∘ (τ ∘ next j (seq j))
        rw [hEq, Function.comp_assoc]
    let φ : ℕ → ℕ := fun m ↦ seq (m + 1) m
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
      change seq (m + 1) m < seq (m + 1) (next (m + 1) (seq (m + 1)) (m + 1))
      exact (hseq_mono (m + 1))
        ((Nat.lt_succ_self m).trans_le ((hnext_mono (m + 1) (seq (m + 1))).id_le (m + 1)))
    refine ⟨φ, hφ_mono, fun k ↦ ⟨g_of k (seq k), fun t ht ↦ ?_⟩⟩
    have htail : ∀ m, k ≤ m → ∃ r : ℕ, m ≤ r ∧ φ m = seq (k + 1) r := fun m hm ↦ by
      obtain ⟨τ, hτ, hEq⟩ := hseq_factor (k + 1) (m + 1) (Nat.succ_le_succ hm)
      refine ⟨τ m, hτ.id_le m, ?_⟩
      change seq (m + 1) m = seq (k + 1) (τ m)
      rw [hEq, Function.comp_apply]
    let idx : ℕ → ℕ := fun m ↦ if hm : k ≤ m then (htail m hm).choose else m
    have hidx_top : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun m ↦ by
        dsimp only [idx]; split_ifs with hm
        · exact (htail m hm).choose_spec.1
        · exact le_rfl) tendsto_id
    refine ((hg_conv k (seq k) t ht).comp hidx_top).congr' ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    simp only [Function.comp_apply, idx, dite_eq_left hm]
    exact congrArg (fun n ↦ f k n t) (htail m hm).choose_spec.2.symm

end VariationAndDiagonalHelly

/-! ### Helly--Aubin--Lions `L²((a, b); H)` Strong Compactness -/

section HellyAubinLions

private theorem lp_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), h2]
  have hnonneg : 0 ≤ ∫ t, ‖f t‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnonneg]
  norm_num [Real.rpow_two]

private theorem tendsto_starProjection_of_forall_inner_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : ℕ → H} {y : ℕ → H} (K : ℕ)
    (hinner : ∀ k : ℕ, ∃ L : ℝ, Tendsto (fun m ↦ ⟪y m, D k⟫_ℝ) atTop (𝓝 L)) :
    ∃ z : H, Tendsto (fun m ↦ (spanPrefix D K).starProjection (y m)) atTop (𝓝 z) := by
  have hspan : ∀ w ∈ spanPrefix D K,
      ∃ L : ℝ, Tendsto (fun m ↦ ⟪y m, w⟫_ℝ) atTop (𝓝 L) := by
    intro w hw; rw [spanPrefix_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨k, -, rfl⟩; exact hinner k
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hL₁⟩ := ih₁; obtain ⟨L₂, hL₂⟩ := ih₂
      exact ⟨L₁ + L₂, by simpa only [inner_add_right] using hL₁.add hL₂⟩
    | smul c _ _ ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨c * L, by simpa only [inner_smul_right] using hL.const_mul c⟩
  let S := spanPrefix D K
  let b := stdOrthonormalBasis ℝ S
  choose L hL using fun i ↦ hspan (b i : H) (b i).property
  refine ⟨∑ i, L i • (b i : H), ?_⟩
  have hsum : ∀ m, S.starProjection (y m) = ∑ i, ⟪y m, (b i : H)⟫_ℝ • (b i : H) := fun m ↦ by
    have hcoe := congrArg (fun v : S ↦ (v : H)) (b.sum_repr' (S.orthogonalProjectionOnto (y m)))
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      Submodule.coe_orthogonalProjectionOnto_apply] at hcoe
    rw [← hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have horth := S.starProjection_inner_eq_zero (y m) (b i : H) (b i).property
    have heq : ⟪S.starProjection (y m), (b i : H)⟫_ℝ = ⟪y m, (b i : H)⟫_ℝ := by
      linarith [inner_sub_left (𝕜 := ℝ) (y m) (S.starProjection (y m)) (b i : H)]
    change ⟪(b i : H), S.starProjection (y m)⟫_ℝ = ⟪y m, (b i : H)⟫_ℝ
    rw [real_inner_comm, heq]
  change Tendsto (fun m ↦ S.starProjection (y m)) atTop _
  simp_rw [hsum]
  exact tendsto_finsetSum _ fun i _ ↦ (hL i).smul_const (b i : H)

private theorem cauchySeq_starProjection_compLp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b M_H : ℝ} {D : ℕ → H} {v : ℕ → ℝ → H}
    (hv : ∀ m, MemLp (v m) 2 (volume.restrict (Ioo a b)))
    (hH_bound : ∀ m, ∀ t ∈ Icc a b, ‖v m t‖ ≤ M_H)
    (hpair_conv : ∀ k : ℕ, ∃ g : ℝ → ℝ, ∀ t ∈ Icc a b,
      Tendsto (fun m ↦ ⟪v m t, D k⟫_ℝ) atTop (𝓝 (g t)))
    (K : ℕ) :
    CauchySeq (fun m ↦ (spanPrefix D K).starProjection.compLp ((hv m).toLp (v m))) := by
  classical
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let P : H →L[ℝ] H := (spanPrefix D K).starProjection
  have hpt : ∀ t ∈ Icc a b, ∃ z : H, Tendsto (fun m ↦ P (v m t)) atTop (𝓝 z) := fun t ht ↦
    tendsto_starProjection_of_forall_inner_tendsto K fun k ↦ by
      obtain ⟨g, hg⟩ := hpair_conv k; exact ⟨g t, hg t ht⟩
  let vlim : ℝ → H := fun t ↦ if ht : t ∈ Icc a b then (hpt t ht).choose else 0
  have hvlim_tendsto : ∀ t ∈ Icc a b, Tendsto (fun m ↦ P (v m t)) atTop (𝓝 (vlim t)) :=
    fun t ht ↦ by simp only [vlim, dite_eq_left ht]; exact (hpt t ht).choose_spec
  have hP_le : ∀ m, ∀ t ∈ Icc a b, ‖P (v m t)‖ ≤ max M_H 0 := fun m t ht ↦
    (P.le_opNorm _).trans <| (mul_le_mul (spanPrefix D K).starProjection_norm_le
      ((hH_bound m t ht).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hvlim_le : ∀ t ∈ Icc a b, ‖vlim t‖ ≤ max M_H 0 := fun t ht ↦
    le_of_tendsto (hvlim_tendsto t ht).norm (Eventually.of_forall fun m ↦ hP_le m t ht)
  have hv_meas : ∀ m, AEStronglyMeasurable (fun t ↦ P (v m t)) μ :=
    fun m ↦ P.continuous.comp_aestronglyMeasurable (hv m).aestronglyMeasurable
  have hvlim_ae : ∀ᵐ t ∂μ, Tendsto (fun m ↦ P (v m t)) atTop (𝓝 (vlim t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hvlim_tendsto t (Ioo_subset_Icc_self ht)
  have hvlim_meas : AEStronglyMeasurable vlim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hv_meas hvlim_ae
  have hvlim_memLp : MemLp vlim 2 μ := MemLp.of_bound hvlim_meas (max M_H 0) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hvlim_le t (Ioo_subset_Icc_self ht))
  have hint_zero : Tendsto (fun m ↦ ∫ t, ‖P (v m t) - vlim t‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun m t ↦ ‖P (v m t) - vlim t‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (bound := fun _ ↦ (2 * max M_H 0) ^ 2)
      (fun m ↦ ((hv_meas m).sub hvlim_meas).norm.pow 2) (integrable_const _)
      (fun m ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht' := Ioo_subset_Icc_self ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        gcongr
        calc
          ‖P (v m t) - vlim t‖ ≤ ‖P (v m t)‖ + ‖vlim t‖ := norm_sub_le _ _
          _ ≤ 2 * max M_H 0 := by linarith [hP_le m t ht', hvlim_le t ht'])
      (by
        filter_upwards [hvlim_ae] with t ht
        simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using (ht.sub (tendsto_const_nhds (x := vlim t))).norm.pow 2)
  have hP_tendsto : Tendsto (fun m ↦ P.compLp ((hv m).toLp (v m)))
      atTop (𝓝 (hvlim_memLp.toLp vlim)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ m, ‖P.compLp ((hv m).toLp (v m)) - hvlim_memLp.toLp vlim‖ ^ 2 =
        ∫ t, ‖P (v m t) - vlim t‖ ^ 2 ∂μ := fun m ↦ by
      have hmem : MemLp (fun t ↦ P (v m t) - vlim t) 2 μ :=
        ((hv m).continuousLinearMap_comp P).sub hvlim_memLp
      have heq : P.compLp ((hv m).toLp (v m)) - hvlim_memLp.toLp vlim =
          hmem.toLp (fun t ↦ P (v m t) - vlim t) := by
        refine Lp.ext ?_
        filter_upwards [P.coeFn_compLp ((hv m).toLp (v m)), (hv m).coeFn_toLp,
          hvlim_memLp.coeFn_toLp, Lp.coeFn_sub (P.compLp ((hv m).toLp (v m)))
            (hvlim_memLp.toLp vlim), hmem.coeFn_toLp] with t h1 h2 h3 h4 h5
        simp only [Pi.sub_apply] at h4 ⊢; rw [h4, h1, h2, h3, h5]
      rw [heq, lp_norm_sq_eq_integral hmem]
    have hsqrt : Tendsto (fun m ↦ Real.sqrt (‖P.compLp ((hv m).toLp (v m)) -
        hvlim_memLp.toLp vlim‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) := by
      simp_rw [hsq]; exact Real.continuous_sqrt.continuousAt.tendsto.comp hint_zero
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact hP_tendsto.cauchySeq

/-- **Helly--Aubin--Lions `L²((a, b); H)` strong compactness theorem**: let `ι : V →L[ℝ] H` be a
compact linear operator from a real normed space `V` to a real Hilbert space `H`, and let
`D : ℕ → H` have dense linear span in `H`. If a sequence `u : ℕ → ℝ → V` lies in
`L²((a, b); V)` with uniformly bounded `L²` norm, satisfies a uniform pointwise bound
`‖ι (u n t)‖ ≤ M_H` on `Set.Icc a b`, and has uniformly bounded Jordan variation on `Set.Icc a b`
for every scalar pairing `t ↦ ⟪ι (u n t), D k⟫_ℝ`, then there exist a strictly increasing
subsequence `φ : ℕ → ℕ` and a limit `w : Lp H 2 (volume.restrict (Set.Ioo a b))` such that
`ι ∘ u (φ m) → w` strongly in `L²((a, b); H)`. -/
theorem exists_subseq_tendsto_L2_of_compact_of_bv_pairing
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ}
    {ι : V →L[ℝ] H} (hι : IsCompactOperator ι)
    {D : ℕ → H} (hD : (Submodule.span ℝ (Set.range D)).topologicalClosure = ⊤)
    {u : ℕ → ℝ → V}
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict (Ioo a b)))
    {M_V M_H : ℝ}
    (hV_bound : ∀ n, ∫ t in Ioo a b, ‖u n t‖ ^ 2 ≤ M_V)
    (hH_bound : ∀ n, ∀ t ∈ Icc a b, ‖ι (u n t)‖ ≤ M_H)
    (hBV : ∀ k : ℕ, ∃ C : ℝ, ∀ n,
      eVariationOn (fun t ↦ ⟪ι (u n t), D k⟫_ℝ) (Icc a b) ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (w : Lp H 2 (volume.restrict (Ioo a b))),
      StrictMono φ ∧
      Tendsto (fun m ↦ ((hu (φ m)).continuousLinearMap_comp ι).toLp (fun t ↦ ι (u (φ m) t)))
        atTop (𝓝 w) := by
  classical
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  by_cases hab : a < b
  · have hB_pair : ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ t ∈ Icc a b, |⟪ι (u n t), D k⟫_ℝ| ≤ B := fun k ↦
      ⟨max M_H 0 * ‖D k‖, fun n t ht ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hH_bound n t ht).trans (le_max_left _ _)) (norm_nonneg _))⟩
    obtain ⟨φ, hφ_mono, hpair_conv⟩ :=
      exists_subseq_forall_tendsto_Icc_of_eVariationOn_le hB_pair hBV
    let hv : ∀ m, MemLp (fun t ↦ ι (u (φ m) t)) 2 μ :=
      fun m ↦ (hu (φ m)).continuousLinearMap_comp ι
    let x : ℕ → Lp H 2 μ := fun m ↦ (hv m).toLp (fun t ↦ ι (u (φ m) t))
    have hV_norm : ∀ n, ‖(hu n).toLp (u n)‖ ≤ Real.sqrt (max M_V 0) := fun n ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt ((lp_norm_sq_eq_integral (hu n)).le.trans
        ((hV_bound n).trans (le_max_left _ _)))
    have hx_cauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let R : ℝ := Real.sqrt (max M_V 0) + 1
      have hR_pos : 0 < R := by positivity
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
        (tendsto_norm_sub_orthogonalProjection_comp_compact hι hD)) (ε / (3 * R)) (by positivity)
      have hQK : ‖(ContinuousLinearMap.id ℝ H - (spanPrefix D K).starProjection).comp ι‖ <
          ε / (3 * R) := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hK K le_rfl
      let P : H →L[ℝ] H := (spanPrefix D K).starProjection
      let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P
      have htail_bound : ∀ m, ‖x m - P.compLp (x m)‖ < ε / 3 := fun m ↦ by
        have hEq : x m - P.compLp (x m) = (Q.comp ι).compLp ((hu (φ m)).toLp (u (φ m))) := by
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_sub (x m) (P.compLp (x m)), P.coeFn_compLp (x m),
            (hv m).coeFn_toLp, (Q.comp ι).coeFn_compLp ((hu (φ m)).toLp (u (φ m))),
            (hu (φ m)).coeFn_toLp] with t h1 h2 h3 h4 h5
          simp only [Pi.sub_apply, Q, ContinuousLinearMap.comp_apply,
            sub_apply, ContinuousLinearMap.id_apply] at h1 h4 ⊢
          rw [h1, h2, h3, h4, h5]
        rw [hEq]
        calc
          ‖(Q.comp ι).compLp ((hu (φ m)).toLp (u (φ m)))‖
              ≤ ‖Q.comp ι‖ * ‖(hu (φ m)).toLp (u (φ m))‖ := (Q.comp ι).norm_compLp_le _
          _ ≤ ‖Q.comp ι‖ * R :=
            mul_le_mul_of_nonneg_left ((hV_norm (φ m)).trans (by linarith)) (norm_nonneg _)
          _ < (ε / (3 * R)) * R := mul_lt_mul_of_pos_right hQK hR_pos
          _ = ε / 3 := by field_simp [hR_pos.ne']
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp
        (cauchySeq_starProjection_compLp hv (fun m ↦ hH_bound (φ m)) hpair_conv K))
        (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hmid : ‖P.compLp (x m) - P.compLp (x n)‖ < ε / 3 := by
        rw [← dist_eq_norm]; exact hN m hm n hn
      have htri : ‖x m - x n‖ ≤
          ‖x m - P.compLp (x m)‖ + ‖P.compLp (x m) - P.compLp (x n)‖ +
            ‖x n - P.compLp (x n)‖ := by
        calc
          ‖x m - x n‖ = ‖(x m - P.compLp (x m)) + (P.compLp (x m) - P.compLp (x n)) -
              (x n - P.compLp (x n))‖ := by abel_nf
          _ ≤ ‖(x m - P.compLp (x m)) + (P.compLp (x m) - P.compLp (x n))‖ +
              ‖x n - P.compLp (x n)‖ := norm_sub_le _ _
          _ ≤ ‖x m - P.compLp (x m)‖ + ‖P.compLp (x m) - P.compLp (x n)‖ +
              ‖x n - P.compLp (x n)‖ := by gcongr; exact norm_add_le _ _
      linarith [htri, htail_bound m, htail_bound n, hmid]
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    exact ⟨φ, w, hφ_mono, hw⟩
  · have hμ_zero : μ = 0 := by simp [μ, Ioo_eq_empty hab]
    refine ⟨id, 0, strictMono_id, ?_⟩
    have hzero : ∀ m, ((hu m).continuousLinearMap_comp ι).toLp (fun t ↦ ι (u m t)) = 0 :=
      fun m ↦ Lp.ext (by simp [hμ_zero, Filter.EventuallyEq])
    simp_rw [hzero]; exact tendsto_const_nhds

end HellyAubinLions

/-! ### Countable Smooth Bounded Dense Test Family in `L²(Ω)` -/

section SmoothDenseL2

private def monomial {N : ℕ} (α : Fin N → ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, (x i) ^ (α i)

private theorem contDiff_monomial {N : ℕ} (α : Fin N → ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (monomial α) := by
  unfold monomial
  exact contDiff_prod fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow (α i)

private theorem continuous_gradient_of_contDiff_infty {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    Continuous (gradient f) := by
  have hf1 : ContDiff ℝ (1 : WithTop ℕ∞) f := hf.of_le (by simp)
  have hfderiv : Continuous (fderiv ℝ f) := hf1.continuous_fderiv (by simp)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp hfderiv

private theorem monomial_subalgebra_dense {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace K] {e : ℕ → Fin N → ℕ} (he_surj : Function.Surjective e) :
    let ψK : ℕ → C(K, ℝ) := fun k ↦
      ⟨fun x ↦ monomial (e k) x.val, (contDiff_monomial
          (e k)).continuous.comp continuous_subtypeVal⟩
    (Submodule.span ℝ (Set.range ψK)).topologicalClosure = ⊤ := by
  intro ψK
  let S : Submodule ℝ C(K, ℝ) := Submodule.span ℝ (Set.range ψK)
  have hone : (1 : C(K, ℝ)) ∈ S := by
    obtain ⟨k₀, hk₀⟩ := he_surj 0
    have hEq : ψK k₀ = 1 := by ext x; simp [ψK, monomial, hk₀]
    rw [← hEq]; exact Submodule.subset_span ⟨k₀, rfl⟩
  have hmul : ∀ p q : C(K, ℝ), p ∈ S → q ∈ S → p * q ∈ S := by
    intro p q hp hq
    induction hp using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨k₁, rfl⟩
      induction hq using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨k₂, rfl⟩
        obtain ⟨k₃, hk₃⟩ := he_surj (e k₁ + e k₂)
        have hEq : ψK k₁ * ψK k₂ = ψK k₃ := by
          ext x; simp [ψK, monomial, hk₃, pow_add, Finset.prod_mul_distrib]
        rw [hEq]; exact Submodule.subset_span ⟨k₃, rfl⟩
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact S.add_mem ih₁ ih₂
      | smul c _ _ ih => rw [mul_smul_comm]; exact S.smul_mem c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact S.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [smul_mul_assoc]; exact S.smul_mem c ih
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := (S : Set C(K, ℝ))
      mul_mem' := fun hp hq ↦ hmul _ _ hp hq
      one_mem' := hone
      add_mem' := fun hp hq ↦ S.add_mem hp hq
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r hone }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i : Fin N, x.val i ≠ y.val i := by
      by_contra h; push Not at h; exact Subtype.coe_ne_coe.mpr hxy (PiLp.ext h)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨k, hk⟩ := he_surj (Pi.single i 1)
    refine ⟨⇑(ψK k), ⟨ψK k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩, ?_⟩
    have heval : ∀ z : K, ψK k z = z.val i := fun z ↦ by simp [ψK, monomial, hk, Pi.single_apply]
    rw [heval x, heval y]; exact hi
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
  have : f ∈ A.topologicalClosure := by rw [hA]; trivial
  exact this

/-- **Countable smooth bounded dense test family in `L²(Ω)`**: for any bounded set
`Ω ⊆ EuclideanSpace ℝ (Fin N)`, there exists a countable sequence of `C^∞` functions
`ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ` (realized by multivariate monomials) such that each `ψ k`
and its gradient `gradient (ψ k)` are uniformly bounded on `Ω`, each `ψ k` belongs to
`L²(Ω)`, and the linear span of `ψ` is dense in `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem exists_countable_smooth_dense_L2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ (ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (hψ_Lp : ∀ k, MemLp (ψ k) 2 (volume.restrict Ω)),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ k)) ∧
      (∀ k, ∃ C : ℝ, ∀ x ∈ Ω, |ψ k x| ≤ C ∧ ‖gradient (ψ k) x‖ ≤ C) ∧
      (Submodule.span ℝ (Set.range fun k ↦ (hψ_Lp k).toLp (ψ k))).topologicalClosure = ⊤ := by
  classical
  have hcl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hcl_compact
  have hΩ_fin : volume Ω < ∞ :=
    (measure_mono subset_closure).trans_lt hcl_compact.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_fin]⟩
  have : (volume.restrict Ω).Regular := Measure.Regular.restrict_of_measure_ne_top hΩ_fin.ne
  have hae_cl : ∀ᵐ x ∂(volume.restrict Ω), x ∈ closure Ω :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (Fin N → ℕ)
  let ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k ↦ monomial (e k)
  have hψ_smooth : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ k) :=
    fun k ↦ contDiff_monomial (e k)
  have hψ_bdd_cl : ∀ k, ∃ C : ℝ, ∀ x ∈ closure Ω, |ψ k x| ≤ C ∧ ‖gradient (ψ k) x‖ ≤ C :=
    fun k ↦ by
      obtain ⟨C, hC⟩ := hcl_compact.exists_bound_of_continuousOn
        ((hψ_smooth k).continuous.abs.max
          (continuous_gradient_of_contDiff_infty (hψ_smooth k)).norm).continuousOn
      refine ⟨C, fun x hx ↦ ?_⟩
      have hmax := hC x hx
      rw [Real.norm_of_nonneg (le_max_of_le_left (abs_nonneg _))] at hmax
      exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩
  have hψ_Lp : ∀ k, MemLp (ψ k) 2 (volume.restrict Ω) := fun k ↦ by
    obtain ⟨C, hC⟩ := hψ_bdd_cl k
    refine MemLp.of_bound (hψ_smooth k).continuous.aestronglyMeasurable C ?_
    filter_upwards [hae_cl] with x hx
    rw [Real.norm_eq_abs]; exact (hC x hx).1
  refine ⟨ψ, hψ_Lp, hψ_smooth, fun k ↦ by
    obtain ⟨C, hC⟩ := hψ_bdd_cl k; exact ⟨C, fun x hx ↦ hC x (subset_closure hx)⟩, ?_⟩
  let ψK : ℕ → C(closure Ω, ℝ) := fun k ↦
    ⟨fun x ↦ ψ k x.val, (hψ_smooth k).continuous.comp continuous_subtypeVal⟩
  let M : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
    Submodule.span ℝ (Set.range fun k ↦ (hψ_Lp k).toLp (ψ k))
  have hlift : ∀ q ∈ Submodule.span ℝ (Set.range ψK), ∃ p ∈ M,
      ∀ᵐ x ∂(volume.restrict Ω), ∀ hx : x ∈ closure Ω, p x = q ⟨x, hx⟩ := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨k, rfl⟩
      refine ⟨(hψ_Lp k).toLp (ψ k), Submodule.subset_span ⟨k, rfl⟩, ?_⟩
      filter_upwards [(hψ_Lp k).coeFn_toLp] with x hx _; exact hx
    | zero =>
      refine ⟨0, M.zero_mem, ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx _
      rw [hx, Pi.zero_apply]; rfl
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨p₁, hp₁, hae₁⟩ := ih₁; obtain ⟨p₂, hp₂, hae₂⟩ := ih₂
      refine ⟨p₁ + p₂, M.add_mem hp₁ hp₂, ?_⟩
      filter_upwards [Lp.coeFn_add p₁ p₂, hae₁, hae₂] with x hadd h1 h2 hx
      rw [hadd, Pi.add_apply, h1 hx, h2 hx]; rfl
    | smul c _ _ ih =>
      obtain ⟨p, hp, hae⟩ := ih
      refine ⟨c • p, M.smul_mem c hp, ?_⟩
      filter_upwards [Lp.coeFn_smul c p, hae] with x hsmul h1 hx
      rw [hsmul, Pi.smul_apply, h1 hx]; rfl
  refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
  change f ∈ closure (M : Set (Lp ℝ 2 (volume.restrict Ω)))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, -, hfg, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 2)).ne'
  let gK : C(closure Ω, ℝ) := ⟨fun x ↦ g x.val, hg_cont.comp continuous_subtypeVal⟩
  let R : ℝ := ((volume Ω).toReal ^ (1 / 2 : ℝ)) + 1
  have hR_pos : 0 < R := by positivity
  have hgK_cl : gK ∈ closure (Submodule.span ℝ (Set.range ψK) : Set C(closure Ω, ℝ)) := by
    have : gK ∈ (Submodule.span ℝ (Set.range ψK)).topologicalClosure := by
      rw [monomial_subalgebra_dense he_surj]; trivial
    exact this
  obtain ⟨q, hqS, hqg⟩ := Metric.mem_closure_iff.mp hgK_cl (ε / (2 * R)) (by positivity)
  obtain ⟨p, hpM, hp_ae⟩ := hlift q hqS
  refine ⟨p, hpM, ?_⟩
  have hdist_fg : ‖f - hg_mem.toLp g‖ ≤ ε / 2 := by
    have hsub_ae : (⇑(f - hg_mem.toLp g) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω]
        (⇑f - g) := by
      filter_upwards [Lp.coeFn_sub f (hg_mem.toLp g), hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]; rfl
    rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hdist_gp : ‖hg_mem.toLp g - p‖ < ε / 2 := by
    have hbound : ∀ᵐ x ∂(volume.restrict Ω), ‖(hg_mem.toLp g - p) x‖ ≤ ε / (2 * R) := by
      filter_upwards [hae_cl, Lp.coeFn_sub (hg_mem.toLp g) p, hg_mem.coeFn_toLp, hp_ae] with
          x hx hsub hg_x hp_x
      rw [hsub, Pi.sub_apply, hg_x, hp_x hx, ← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans hqg.le
    have hfin_rhs : (volume.restrict Ω Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal (ε / (2 * R)) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp [hΩ_fin.ne]))
        ENNReal.ofReal_ne_top
    have hgp_le : ‖hg_mem.toLp g - p‖ ≤
        (volume.restrict Ω Set.univ).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * (ε / (2 * R)) := by
      rw [Lp.norm_def]
      refine (ENNReal.toReal_mono hfin_rhs
        (eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hbound)).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_rpow]
    have hvol : (volume.restrict Ω Set.univ).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ < R := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [Measure.restrict_apply_univ, h2, ← one_div, R]; linarith
    calc
      ‖hg_mem.toLp g - p‖
          ≤ (volume.restrict Ω Set.univ).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * (ε / (2 * R)) := hgp_le
      _ < R * (ε / (2 * R)) := mul_lt_mul_of_pos_right hvol (by positivity)
      _ = ε / 2 := by field_simp [hR_pos.ne']
  rw [dist_eq_norm]
  calc
    ‖f - p‖ = ‖(f - hg_mem.toLp g) + (hg_mem.toLp g - p)‖ := by abel_nf
    _ ≤ ‖f - hg_mem.toLp g‖ + ‖hg_mem.toLp g - p‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdist_fg hdist_gp
    _ = ε := add_halves ε

end SmoothDenseL2

/-! ### Active Witness and Compactness-Sharpness Counterexample in `ℓ²(ℕ; ℝ)` -/

section Witnesses

private theorem dense_span_lp_single :
    (Submodule.span ℝ
      (Set.range fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ))).topologicalClosure =
      ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦ ?_)
  have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (f k) =
      (f k) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) := by
    ext j; simp [lp.single_apply, Pi.single_apply]
  rw [hsmul]
  exact Submodule.smul_mem _ (f k) (Submodule.subset_span ⟨k, rfl⟩)

private theorem hellyHilbertCounterexample_memLp (n : ℕ) :
    MemLp (BoundedVariationOn.hellyHilbertCounterexample n) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (BoundedVariationOn.hellyHilbertCounterexample n) := by
    have hEq : BoundedVariationOn.hellyHilbertCounterexample n =
        fun t : ℝ ↦ t • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) :=
      funext fun t ↦ BoundedVariationOn.hellyHilbertCounterexample_def n t
    rw [hEq]; exact continuous_id.smul continuous_const
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact BoundedVariationOn.norm_hellyHilbertCounterexample_le_one n (Ioo_subset_Icc_self ht)

private theorem hellyHilbertCounterexample_integral_sq_le_one (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, ‖BoundedVariationOn.hellyHilbertCounterexample n t‖ ^ 2 ≤ 1 := by
  have hle : ∫ t in Ioo (0 : ℝ) 1, ‖BoundedVariationOn.hellyHilbertCounterexample n t‖ ^ 2 ≤
      ∫ _t in Ioo (0 : ℝ) 1, (1 : ℝ) := by
    refine setIntegral_mono_on (hellyHilbertCounterexample_memLp n).norm.integrable_sq
      (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun t ht ↦ ?_
    have h1 := BoundedVariationOn.norm_hellyHilbertCounterexample_le_one n (Ioo_subset_Icc_self ht)
    nlinarith [norm_nonneg (BoundedVariationOn.hellyHilbertCounterexample n t)]
  simpa [Real.volume_Ioo] using hle

/-- **Active infinite-dimensional witness for Helly--Aubin--Lions `L²` compactness**: on
`ℓ²(ℕ; ℝ)` with the finite-rank compact orthogonal projection `(spanPrefix D 1).starProjection`,
the dense standard basis `D k = lp.single 2 k 1`, and the non-constant unit-ray sequence
`BoundedVariationOn.hellyHilbertCounterexample`, all hypotheses of
`TauCeti.exists_subseq_tendsto_L2_of_compact_of_bv_pairing` hold on `(0, 1)`. -/
theorem exists_nontrivial_helly_compact_witness :
    ∃ (ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (D : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (u : ℕ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ n, MemLp (u n) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      IsCompactOperator ι ∧
      (Submodule.span ℝ (Set.range D)).topologicalClosure = ⊤ ∧
      (∀ n, u n 0 ≠ u n 1) ∧
      (∀ n, ∫ t in Ioo (0 : ℝ) 1, ‖u n t‖ ^ 2 ≤ 1) ∧
      (∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ‖ι (u n t)‖ ≤ 1) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ n,
        eVariationOn (fun t ↦ ⟪ι (u n t), D k⟫_ℝ) (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal C) := by
  let D : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  let P : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (spanPrefix D 1).starProjection
  let u := BoundedVariationOn.hellyHilbertCounterexample
  have hP_norm : ∀ x, ‖P x‖ ≤ ‖x‖ := fun x ↦
    (P.le_opNorm x).trans <|
      (mul_le_mul_of_nonneg_right (spanPrefix D 1).starProjection_norm_le (norm_nonneg x)).trans_eq
        (one_mul _)
  refine ⟨P, D, u, hellyHilbertCounterexample_memLp,
    isCompactOperator_starProjection_spanPrefix D 1, dense_span_lp_single, ?_,
    hellyHilbertCounterexample_integral_sq_le_one, ?_, ?_⟩
  · intro n h
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x n) h
    simp [u] at h0
  · intro n t ht
    exact (hP_norm _).trans (BoundedVariationOn.norm_hellyHilbertCounterexample_le_one n ht)
  · intro k
    refine ⟨1, fun n ↦ ?_⟩
    have hlip : LipschitzWith 1 (fun t : ℝ ↦ ⟪P (u n t), D k⟫_ℝ) :=
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← inner_sub_left, ← map_sub]
        have hDk : ‖D k‖ = 1 := by simp [D, lp.norm_single (by positivity : (0 : ℝ≥0∞) < 2)]
        calc
          |⟪P (u n s - u n t), D k⟫_ℝ|
              ≤ ‖P (u n s - u n t)‖ * ‖D k‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u n s - u n t‖ * 1 := by
              rw [hDk]; exact mul_le_mul_of_nonneg_right (hP_norm _) zero_le_one
          _ = dist s t := by
              rw [mul_one, ← dist_eq_norm,
                (BoundedVariationOn.isometry_hellyHilbertCounterexample n).dist_eq]
    calc
      eVariationOn (fun t ↦ ⟪P (u n t), D k⟫_ℝ) (Icc (0 : ℝ) 1)
          ≤ (1 : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
        hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal 1 := by simp [eVariationOn_id_Icc]

/-- **Sharpness of compactness of `ι` in Helly--Aubin--Lions `L²` compactness**: on `ℓ²(ℕ; ℝ)`
with the non-compact identity `ι = id`, the sequence
`BoundedVariationOn.hellyHilbertCounterexample` satisfies the uniform `L²`, uniform `L^∞`, and
uniform scalar bounded-variation pairing hypotheses against the dense basis `k ↦ lp.single 2 k 1`
on `[0, 1]`, yet admits no strongly convergent subsequence in `L²((0, 1); ℓ²)`. -/
theorem not_exists_subseq_tendsto_L2_hellyHilbertCounterexample :
    (∀ n, ∫ t in Ioo (0 : ℝ) 1, ‖BoundedVariationOn.hellyHilbertCounterexample n t‖ ^ 2 ≤ 1) ∧
    (∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ‖BoundedVariationOn.hellyHilbertCounterexample n t‖ ≤ 1) ∧
    (∀ k n : ℕ, eVariationOn
      (fun t ↦ ⟪BoundedVariationOn.hellyHilbertCounterexample n t,
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)⟫_ℝ)
      (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal 1) ∧
    ¬ ∃ (φ : ℕ → ℕ) (w : Lp (lp (fun _ : ℕ ↦ ℝ) 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
        (hLp : ∀ n, MemLp (BoundedVariationOn.hellyHilbertCounterexample n) 2
          (volume.restrict (Ioo (0 : ℝ) 1))),
      StrictMono φ ∧
      Tendsto (fun m ↦ (hLp (φ m)).toLp
        (BoundedVariationOn.hellyHilbertCounterexample (φ m))) atTop (𝓝 w) := by
  let u := BoundedVariationOn.hellyHilbertCounterexample
  let D : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  refine ⟨hellyHilbertCounterexample_integral_sq_le_one,
    fun n _ ht ↦ BoundedVariationOn.norm_hellyHilbertCounterexample_le_one n ht, ?_, ?_⟩
  · intro k n
    have hlip : LipschitzWith 1 (fun t : ℝ ↦ ⟪u n t, D k⟫_ℝ) :=
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← inner_sub_left]
        have hDk : ‖D k‖ = 1 := by simp [D, lp.norm_single (by positivity : (0 : ℝ≥0∞) < 2)]
        exact (abs_real_inner_le_norm _ _).trans_eq <| by
          rw [hDk, mul_one, ← dist_eq_norm,
            (BoundedVariationOn.isometry_hellyHilbertCounterexample n).dist_eq]
    calc
      eVariationOn (fun t ↦ ⟪u n t, D k⟫_ℝ) (Icc (0 : ℝ) 1)
          ≤ (1 : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
        hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal 1 := by simp [eVariationOn_id_Icc]
  · rintro ⟨φ, w, hLp, hφ, hw⟩
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hw.cauchySeq) (1 / 2) (by norm_num)
    let x₁ := (hLp (φ N)).toLp (u (φ N))
    let x₂ := (hLp (φ (N + 1))).toLp (u (φ (N + 1)))
    have hdist_lt : ‖x₁ - x₂‖ < 1 / 2 := by
      simpa only [dist_eq_norm] using hN N le_rfl (N + 1) (Nat.le_succ N)
    have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
    have hsub_mem : MemLp (fun t ↦ u (φ N) t - u (φ (N + 1)) t) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) := (hLp (φ N)).sub (hLp (φ (N + 1)))
    have hsub_eq : x₁ - x₂ = hsub_mem.toLp (fun t ↦ u (φ N) t - u (φ (N + 1)) t) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub x₁ x₂, (hLp (φ N)).coeFn_toLp,
        (hLp (φ (N + 1))).coeFn_toLp, hsub_mem.coeFn_toLp] with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    have hnorm_sq : ‖x₁ - x₂‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, 2 * t ^ 2 := by
      rw [hsub_eq, lp_norm_sq_eq_integral hsub_mem]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have horth : ⟪u (φ N) t, u (φ (N + 1)) t⟫_ℝ = 0 := by
        simp only [u, BoundedVariationOn.hellyHilbertCounterexample_def, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, lp.inner_single_right, lp.single_apply,
          Pi.single_apply, ite_eq_right hne.symm, inner_zero_left, mul_zero]
      rw [norm_sub_sq_real, horth, BoundedVariationOn.norm_hellyHilbertCounterexample,
        BoundedVariationOn.norm_hellyHilbertCounterexample, sq_abs]
      ring
    have hint_ge : (1 / 4 : ℝ) ≤ ∫ t in Ioo (0 : ℝ) 1, 2 * t ^ 2 := by
      have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
      have hint2 : IntegrableOn (fun t : ℝ ↦ 2 * t ^ 2) (Ioo (0 : ℝ) 1) volume :=
        ((continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      calc
        (1 / 4 : ℝ) = ∫ _t in Ioo (1 / 2 : ℝ) 1, (1 / 2 : ℝ) := by simp; norm_num
        _ ≤ ∫ t in Ioo (1 / 2 : ℝ) 1, 2 * t ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
            (hint2.mono_set hsub) measurableSet_Ioo fun t ht ↦ by nlinarith [ht.1]
        _ ≤ ∫ t in Ioo (0 : ℝ) 1, 2 * t ^ 2 :=
          setIntegral_mono_set hint2 (Eventually.of_forall fun t ↦ by positivity)
            (Eventually.of_forall hsub)
    have hsq_lt : ‖x₁ - x₂‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (x₁ - x₂)]
    linarith [hnorm_sq, hint_ge, hsq_lt]

end Witnesses

end TauCeti

