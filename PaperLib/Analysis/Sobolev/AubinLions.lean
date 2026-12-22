module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Aubin--Lions--Simon Parabolic Compactness in Gelfand Evolution Spaces

For a real Banach space `V`, a complete real inner product space `H`, and a continuous linear map
`ι : V →L[ℝ] H`, `TauCeti.EvolutionSpace ι a b` consists of trajectories `u ∈ L²((a, b); V)` whose
pivot image `ι.gelfandDual ∘ ι ∘ u` admits a weak time derivative `u' ∈ L²((a, b); V*)`, equipped
with the Euclidean graph norm.

This module develops quantitative piecewise-constant Steklov--Bochner time averaging and proves the
Aubin--Lions--Simon parabolic compactness theorem without requiring injectivity or dense range of
`ι`:

1. **Bochner pivot embedding and Steklov--Bochner averaging operators**:
   `EvolutionSpace.pivotLpL ι a b` maps `u` to `t ↦ ι(u(t))` in `L²((a, b); H)` with operator norm
   at most `‖ι‖`, and `EvolutionSpace.steklovApproxL ι a b N` averages `u` over the `N` uniform
   open subintervals `EvolutionSpace.steklovCell a b N k` of `(a, b)`.
2. **Quantitative operator-norm convergence and Aubin--Lions--Simon compactness**:
   factoring `ι` through `closure (range ι)` makes the restricted Gelfand transpose injective,
   producing an unconditional Ehrling bound along `ι.gelfandDual ∘ ι`. Combining this bound with
   Bochner fundamental-theorem-of-calculus oscillation control shows that each `steklovApproxL` is
   compact (`EvolutionSpace.isCompactOperator_steklovApproxL`) and converges in operator norm to
   `pivotLpL ι a b` on `a < b` (`EvolutionSpace.tendsto_steklovApproxL_pivotLpL`), whence
   `pivotLpL ι a b` is compact for all `a, b : ℝ` (`EvolutionSpace.isCompactOperator_pivotLpL`).
3. **Parabolic `H¹_0(Ω) ↪ L²(Ω) ↪ H⁻¹(Ω)` compactness and witnesses**:
   specializing `V = W^{1,2}_0(Ω, μ)` and `H = L²(Ω, μ)` on any bounded open set `Ω ⊆ E` yields
   parabolic Sobolev energy compactness (`EvolutionSpace.isCompactOperator_pivotLpL_w1p0`),
   accompanied by an active ramp trajectory witness on `(0, 1)`
   (`EvolutionSpace.exists_nontrivial_parabolic_w1p0_Ioo`) and an infinite-dimensional stationary
   counterexample on `L²(ℝ)` showing necessity of compactness of `ι`
   (`EvolutionSpace.not_isCompactOperator_pivotLpL_id_L2`).

## Main declarations

- `TauCeti.EvolutionSpace.pivotLpL`, `TauCeti.EvolutionSpace.pivotLpL_def`,
  `TauCeti.EvolutionSpace.pivotLpL_apply`, `TauCeti.EvolutionSpace.coeFn_pivotLpL`,
  `TauCeti.EvolutionSpace.norm_pivotLpL_le`
- `TauCeti.EvolutionSpace.steklovCell`, `TauCeti.EvolutionSpace.steklovCell_def`,
  `TauCeti.EvolutionSpace.measurableSet_steklovCell`,
  `TauCeti.EvolutionSpace.volume_restrict_steklovCell_lt_top`
- `TauCeti.EvolutionSpace.steklovApproxL`, `TauCeti.EvolutionSpace.steklovApproxL_def`,
  `TauCeti.EvolutionSpace.coeFn_steklovApproxL`
- `TauCeti.EvolutionSpace.isCompactOperator_steklovApproxL`,
  `TauCeti.EvolutionSpace.tendsto_steklovApproxL_pivotLpL`,
  `TauCeti.EvolutionSpace.isCompactOperator_pivotLpL`,
  `TauCeti.EvolutionSpace.isCompactOperator_pivotLpL_w1p0`
- `TauCeti.EvolutionSpace.exists_nontrivial_parabolic_w1p0_Ioo`,
  `TauCeti.EvolutionSpace.not_isCompactOperator_pivotLpL_id_L2`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

namespace EvolutionSpace

section PivotAndSteklov

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The induced Bochner pivot map `EvolutionSpace ι a b →L[ℝ] L²((a, b); H)` sending an energy
trajectory `u` to `t ↦ ι (u t)`. -/
def pivotLpL (ι : V →L[ℝ] H) (a b : ℝ) :
    EvolutionSpace ι a b →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
  (ι.compLpL 2 (volume.restrict (Ioo a b))).comp valueL

/-- Unfolding identity for `EvolutionSpace.pivotLpL`. -/
theorem pivotLpL_def (ι : V →L[ℝ] H) (a b : ℝ) :
    pivotLpL ι a b = (ι.compLpL 2 (volume.restrict (Ioo a b))).comp valueL := by
  rfl

/-- Evaluation formula `pivotLpL ι a b u = ι.compLp (value u)` for `EvolutionSpace.pivotLpL`. -/
@[simp, grind =]
theorem pivotLpL_apply (ι : V →L[ℝ] H) (a b : ℝ) (u : EvolutionSpace ι a b) :
    pivotLpL ι a b u = ι.compLp (value u) := by
  rw [pivotLpL_def, ContinuousLinearMap.comp_apply, valueL_apply]
  rfl

/-- `EvolutionSpace.pivotLpL` acts pointwise almost everywhere on `(a, b)` via `ι`. -/
theorem coeFn_pivotLpL (ι : V →L[ℝ] H) (a b : ℝ) (u : EvolutionSpace ι a b) :
    pivotLpL ι a b u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ι (value u t) := by
  rw [pivotLpL_apply]
  exact ι.coeFn_compLp (value u)

/-- Operator-norm bound `‖pivotLpL ι a b‖ ≤ ‖ι‖`. -/
theorem norm_pivotLpL_le (ι : V →L[ℝ] H) (a b : ℝ) :
    ‖pivotLpL ι a b‖ ≤ ‖ι‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ι) fun u ↦ ?_
  calc ‖pivotLpL ι a b u‖ = ‖ι.compLp (value u)‖ := by rw [pivotLpL_apply]
    _ ≤ ‖ι‖ * ‖value u‖ := ι.norm_compLp_le (value u)
    _ ≤ ‖ι‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_value_le u) (norm_nonneg ι)

/-- The `k`-th open subinterval `(a + k h_N, a + (k + 1) h_N)` of the uniform `N`-partition of
`(a, b)`, where `h_N = (b - a) / N`. -/
def steklovCell (a b : ℝ) (N k : ℕ) : Set ℝ :=
  Ioo (a + (k : ℝ) * ((b - a) / N)) (a + ((k : ℝ) + 1) * ((b - a) / N))

/-- Unfolding identity for `EvolutionSpace.steklovCell`. -/
theorem steklovCell_def (a b : ℝ) (N k : ℕ) :
    steklovCell a b N k =
      Ioo (a + (k : ℝ) * ((b - a) / N)) (a + ((k : ℝ) + 1) * ((b - a) / N)) := by
  rfl

/-- Every Steklov partition subinterval `steklovCell a b N k` is measurable. -/
theorem measurableSet_steklovCell (a b : ℝ) (N k : ℕ) :
    MeasurableSet (steklovCell a b N k) :=
  measurableSet_Ioo

private lemma steklovCell_subset_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : k < N) : steklovCell a b N k ⊆ Ioo a b := by
  intro t ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) hNpos
  have hk0 : 0 ≤ (k : ℝ) * ((b - a) / N) := mul_nonneg (Nat.cast_nonneg k) hstep.le
  have hk1 : ((k : ℝ) + 1) * ((b - a) / N) ≤ b - a := by
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    calc ((k : ℝ) + 1) * ((b - a) / N)
        ≤ (N : ℝ) * ((b - a) / N) := mul_le_mul_of_nonneg_right hkN hstep.le
      _ = b - a := mul_div_cancel₀ _ hNpos.ne'
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma steklovCell_disjoint (a b : ℝ) (N : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (steklovCell a b N j) (steklovCell a b N k) := by
  rw [Set.disjoint_left]
  intro t htj htk
  rcases le_or_gt b a with hba | hab
  · have hN0 : (b - a) / N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) (Nat.cast_nonneg N)
    linarith [htj.1, htj.2]
  · rcases eq_or_ne N 0 with rfl | hN0
    · simp [steklovCell] at htj
    · have hstep : 0 < (b - a) / N :=
        div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hle : a + ((j : ℝ) + 1) * ((b - a) / N) ≤ a + (k : ℝ) * ((b - a) / N) := by gcongr
        linarith [htj.2, htk.1]
      · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hle : a + ((k : ℝ) + 1) * ((b - a) / N) ≤ a + (j : ℝ) * ((b - a) / N) := by gcongr
        linarith [htk.2, htj.1]

private lemma volume_real_steklovCell {a b : ℝ} (hab : a < b) (N k : ℕ) :
    volume.real (steklovCell a b N k) = (b - a) / N := by
  have hstep : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg N)
  rw [steklovCell, Real.volume_real_Ioo_of_le (by linarith)]
  ring

private lemma iUnion_steklovCell_ae_eq_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (⋃ k ∈ Finset.range N, steklovCell a b N k) =ᵐ[volume] Ioo a b := by
  have hsub : (⋃ k ∈ Finset.range N, steklovCell a b N k) ⊆ Ioo a b :=
    iUnion₂_subset fun k hk ↦ steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk)
  let pts : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ a + (k : ℝ) * ((b - a) / N)
  have hdiff : Ioo a b \ (⋃ k ∈ Finset.range N, steklovCell a b N k) ⊆ (pts : Set ℝ) := by
    intro t ⟨htIoo, htU⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hstep : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) hNpos
    set k : ℕ := ⌊(t - a) / ((b - a) / N)⌋₊
    have hquot_pos : 0 < (t - a) / ((b - a) / N) := div_pos (sub_pos.mpr htIoo.1) hstep
    have hk_le : (k : ℝ) ≤ (t - a) / ((b - a) / N) := Nat.floor_le hquot_pos.le
    have hk_lt_N : k < N := by
      rw [Nat.floor_lt hquot_pos.le]
      calc (t - a) / ((b - a) / N) < (b - a) / ((b - a) / N) := by gcongr; linarith [htIoo.2]
        _ = N := by field_simp [(sub_pos.mpr hab).ne']
    have hleft : a + (k : ℝ) * ((b - a) / N) ≤ t := by
      have := (le_div_iff₀ hstep).mp hk_le
      linarith
    have hright : t < a + ((k : ℝ) + 1) * ((b - a) / N) := by
      have hlt : (t - a) / ((b - a) / N) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hstep).mp hlt
      linarith
    rcases hleft.eq_or_lt with heq | hlt
    · rw [← heq]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    · exact False.elim (htU (mem_biUnion (Finset.mem_range.mpr hk_lt_N) ⟨hlt, hright⟩))
  have hnull1 : volume ((⋃ k ∈ Finset.range N, steklovCell a b N k) \ Ioo a b) = 0 := by
    have hempty : (⋃ k ∈ Finset.range N, steklovCell a b N k) \ Ioo a b = ∅ :=
      sdiff_eq_empty.mpr (by simpa using hsub)
    rw [hempty, measure_empty]
  have hnull2 : volume (Ioo a b \ (⋃ k ∈ Finset.range N, steklovCell a b N k)) = 0 :=
    measure_mono_null hdiff (pts.finite_toSet.measure_zero volume)
  exact ae_eq_set.mpr ⟨hnull1, hnull2⟩

/-- Every Steklov partition subinterval has finite restricted Lebesgue measure on `(a, b)`. -/
theorem volume_restrict_steklovCell_lt_top (a b : ℝ) (N k : ℕ) :
    (volume.restrict (Ioo a b)) (steklovCell a b N k) < ∞ := by
  calc (volume.restrict (Ioo a b)) (steklovCell a b N k)
      ≤ volume (steklovCell a b N k) := Measure.restrict_apply_le _ _
    _ < ∞ := measure_Ioo_lt_top

private def indicatorConstLpCLM {μ : Measure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : H →L[ℝ] Lp H 2 μ :=
  LinearMap.mkContinuous
    { toFun := indicatorConstLp 2 hs hμs
      map_add' := fun x y ↦ (indicatorConstLp_add (p := 2) (hs := hs) (hμs := hμs) (c := x)
        (c' := y)).symm
      map_smul' := fun r c ↦ by simpa using TauCeti.indicatorConstLp_smul hs hμs r c }
    (μ.real s ^ (1 / (2 : ℝ≥0∞).toReal))
    fun c ↦ (norm_indicatorConstLp_le (p := 2) (hs := hs) (hμs := hμs) (c := c)).trans_eq
      (mul_comm _ _)

private lemma indicatorConstLpCLM_apply {μ : Measure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : H) :
    indicatorConstLpCLM hs hμs c = indicatorConstLp 2 hs hμs c :=
  rfl

/-- The piecewise-constant Steklov--Bochner time-averaging operator
`P_N : EvolutionSpace ι a b →L[ℝ] L²((a, b); H)` over the `N` uniform subintervals of `(a, b)`,
sending `u` to `∑_{k < N} 1_{I_{N,k}} • ι(h_N⁻¹ ∫_{I_{N,k}} u(s) ds)`. -/
def steklovApproxL [CompleteSpace V] (ι : V →L[ℝ] H) (a b : ℝ) (N : ℕ) :
    EvolutionSpace ι a b →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
  ∑ k ∈ Finset.range N,
    (indicatorConstLpCLM (measurableSet_steklovCell a b N k)
      (volume_restrict_steklovCell_lt_top a b N k).ne).comp
      (ι.comp ((((b - a) / N)⁻¹) •
        (Set.setIntegralLp (𝕜 := ℝ) (steklovCell a b N k)
          (volume_restrict_steklovCell_lt_top a b N k)).comp
          (valueL (ι := ι) (a := a) (b := b))))

/-- Unfolding formula for `EvolutionSpace.steklovApproxL` evaluated at a trajectory `u`. -/
theorem steklovApproxL_def [CompleteSpace V] {a b : ℝ} (hab : a < b) (ι : V →L[ℝ] H)
    {N : ℕ} (hN : 0 < N) (u : EvolutionSpace ι a b) :
    steklovApproxL ι a b N u =
      ∑ k ∈ Finset.range N,
        indicatorConstLp 2 (measurableSet_steklovCell a b N k)
          (volume_restrict_steklovCell_lt_top a b N k).ne
          (ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s)) := by
  simp only [steklovApproxL, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply, valueL_apply,
    Set.setIntegralLp_apply, indicatorConstLpCLM_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : steklovCell a b N k ⊆ Ioo a b :=
    steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk)
  rw [Measure.restrict_restrict_of_subset hsub]

/-- Pointwise almost-everywhere evaluation of `EvolutionSpace.steklovApproxL`. -/
theorem coeFn_steklovApproxL [CompleteSpace V] {a b : ℝ} (hab : a < b) (ι : V →L[ℝ] H)
    {N : ℕ} (hN : 0 < N) (u : EvolutionSpace ι a b) :
    steklovApproxL ι a b N u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ∑ k ∈ Finset.range N,
        (steklovCell a b N k).indicator
          (fun _ ↦ ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s)) t := by
  rw [steklovApproxL_def hab ι hN u]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun k ↦
      indicatorConstLp 2 (measurableSet_steklovCell a b N k)
        (volume_restrict_steklovCell_lt_top a b N k).ne
        (ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s)),
    ae_all_iff.mpr fun k ↦
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_steklovCell a b N k)
        (hμs := (volume_restrict_steklovCell_lt_top a b N k).ne)
        (c := ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s))] with t hsum hind
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ ↦ hind k

/-- If `ι : V →L[ℝ] H` is a compact operator, then each Steklov--Bochner piecewise-constant
averaging operator `steklovApproxL ι a b N` is a compact continuous linear operator. -/
theorem isCompactOperator_steklovApproxL [CompleteSpace V]
    {ι : V →L[ℝ] H} (hι : IsCompactOperator ι) (a b : ℝ) (N : ℕ) :
    IsCompactOperator (steklovApproxL ι a b N) := by
  change steklovApproxL ι a b N ∈
    compactOperator (RingHom.id ℝ) (EvolutionSpace ι a b)
      (Lp H 2 (volume.restrict (Ioo a b)))
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  change IsCompactOperator
    (((indicatorConstLpCLM (measurableSet_steklovCell a b N k)
      (volume_restrict_steklovCell_lt_top a b N k).ne).comp
      (ι.comp ((((b - a) / N)⁻¹) •
        (Set.setIntegralLp (𝕜 := ℝ) (steklovCell a b N k)
          (volume_restrict_steklovCell_lt_top a b N k)).comp
          (valueL (ι := ι) (a := a) (b := b))))))
  exact (hι.comp_clm
    ((((b - a) / N)⁻¹) •
      (Set.setIntegralLp (𝕜 := ℝ) (steklovCell a b N k)
        (volume_restrict_steklovCell_lt_top a b N k)).comp
        (valueL (ι := ι) (a := a) (b := b)))).clm_comp
    (indicatorConstLpCLM (measurableSet_steklovCell a b N k)
      (volume_restrict_steklovCell_lt_top a b N k).ne)

end PivotAndSteklov

section AubinLions

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- Ehrling's inequality along `ι.gelfandDual ∘ ι` without injectivity or dense-range hypotheses
on `ι`: restricting the codomain to `H₀ = closure (range ι)` makes the restricted Gelfand transpose
`H₀ →L[ℝ] StrongDual ℝ V` injective while preserving compactness. -/
private lemma exists_norm_le_add_norm_gelfandDual {ι : V →L[ℝ] H} (hι : IsCompactOperator ι)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, ‖ι v‖ ≤ η * ‖v‖ + C * ‖ι.gelfandDual (ι v)‖ := by
  let H₀ : Submodule ℝ H := (LinearMap.range (ι : V →ₗ[ℝ] H)).topologicalClosure
  have hmem (v : V) : ι v ∈ H₀ :=
    Submodule.le_topologicalClosure (LinearMap.range (ι : V →ₗ[ℝ] H)) ⟨v, rfl⟩
  let ι₀ : V →L[ℝ] H₀ := ι.codRestrict H₀ hmem
  have hι₀ : IsCompactOperator ι₀ :=
    hι.codRestrict hmem (LinearMap.range (ι : V →ₗ[ℝ] H)).isClosed_topologicalClosure
  let j₀ : H₀ →L[ℝ] StrongDual ℝ V := ι.gelfandDual.comp H₀.subtypeL
  have hj₀ : Function.Injective j₀ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hsub : H₀ ≤ (Submodule.span ℝ {(y : H)})ᗮ := by
      refine Submodule.topologicalClosure_minimal (s := LinearMap.range (ι : V →ₗ[ℝ] H))
        (t := (Submodule.span ℝ {(y : H)})ᗮ) ?_ (Submodule.isClosed_orthogonal _)
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hvy : j₀ y v = 0 := by rw [hy]; rfl
      simpa [j₀] using hvy
    have hyy : ⟪(y : H), (y : H)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub y.property)
    ext
    exact inner_self_eq_zero.mp hyy
  obtain ⟨C, hC, hbound⟩ := hι₀.exists_norm_le_mul_norm_add_mul_norm (i := ι₀.toLinearMap) hj₀ hη
  refine ⟨C, hC, fun v ↦ ?_⟩
  simpa [ι₀, j₀] using hbound v

omit [CompleteSpace V] [CompleteSpace H] in
private lemma norm_setIntegral_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {I : Set ℝ} (hI : volume I ≠ ∞) (hf : MemLp f 2 (volume.restrict I)) :
    ‖∫ s in I, f s‖ ^ 2 ≤ volume.real I * ∫ s in I, ‖f s‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hI
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict I) (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ ‖f s‖) (memLp_const 1) hf.norm
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hcs
  calc ‖∫ s in I, f s‖ ^ 2 ≤ (∫ s in I, ‖f s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _) 2
    _ ≤ volume.real I * ∫ s in I, ‖f s‖ ^ 2 := hcs

private lemma ae_norm_gelfandDual_sub_average_sq_le {a b : ℝ} (hab : a < b) {ι : V →L[ℝ] H}
    (u : EvolutionSpace ι a b) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    ∀ᵐ t ∂volume.restrict (steklovCell a b N k),
      ‖ι.gelfandDual (ι (value u t -
          ((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s))‖ ^ 2 ≤
        ((b - a) / N) * ∫ r in steklovCell a b N k, ‖timeDeriv u r‖ ^ 2 := by
  set Ik := steklovCell a b N k
  set h := (b - a) / N
  set A := h⁻¹ • ∫ s in Ik, value u s
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  have hsub : Ik ⊆ Ioo a b := steklovCell_subset_Ioo hab hN hk
  have hsubIcc : Ik ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
  have hIk_fin : volume Ik ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ik) := isFiniteMeasure_restrict.2 hIk_fin
  have hvol : volume.real Ik = h := volume_real_steklovCell hab N k
  let w : ℝ → StrongDual ℝ V := fun t ↦
    ι.gelfandDual (toContinuousMap hab u (projIcc a b hab.le t))
  have hw_cont : ContinuousOn w (Icc a b) :=
    (ι.gelfandDual.continuous.comp
      ((toContinuousMap hab u).continuous.comp continuous_projIcc)).continuousOn
  have hw_ae : (fun t ↦ ι.gelfandDual (ι (value u t))) =ᵐ[volume.restrict (Ioo a b)] w :=
    (value_ae_eq_toContinuousMap hab u).mono fun t ht ↦ congrArg ι.gelfandDual ht
  have hu'_mem : MemLp (timeDeriv u) 2 (volume.restrict (Ioo a b)) := Lp.memLp _
  have hu'_int : IntegrableOn (timeDeriv u) (Ioo a b) := hu'_mem.integrable one_le_two
  have hu'_Ik_mem : MemLp (timeDeriv u) 2 (volume.restrict Ik) := by
    simpa [Measure.restrict_restrict_of_subset hsub] using hu'_mem.restrict Ik
  have hftc_bound (s t : ℝ) (hs : s ∈ Ik) (ht : t ∈ Ik) :
      ‖w t - w s‖ ≤ ∫ r in Ik, ‖timeDeriv u r‖ := by
    have hftc := (hasWeakLineDerivOn u).integral_eq_sub
      hu'_int hw_cont hw_ae (hsubIcc hs) (hsubIcc ht)
    rw [← hftc]
    have hIoc : uIoc s t ⊆ Ik :=
      uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset hs ht)
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_set (hu'_Ik_mem.integrable one_le_two).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hIoc))
  have hu_Ik_int : IntegrableOn (value u) Ik :=
    (Lp.memLp (value u)).integrableOn_of_subset one_le_two hsub hIk_fin
  have hA_eq : (ι.gelfandDual.comp ι) A = h⁻¹ • ∫ s in Ik, w s := by
    dsimp only [A]
    rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _ hu_Ik_int]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hw_ae)
  have hw_Ik_int : IntegrableOn w Ik :=
    (hw_cont.integrableOn_compact isCompact_Icc).mono_set hsubIcc
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw_ae,
    ae_restrict_mem measurableSet_Ioo] with t ht_ae ht_mem
  have hw_const_int : IntegrableOn (fun _ : ℝ ↦ w t) Ik := integrable_const (w t)
  have heq_diff : ι.gelfandDual (ι (value u t - A)) = h⁻¹ • ∫ s in Ik, (w t - w s) := by
    rw [map_sub, map_sub, ht_ae, ← ContinuousLinearMap.comp_apply, hA_eq]
    have hconst : ∫ _ in Ik, w t = h • w t := by rw [setIntegral_const, hvol]
    rw [MeasureTheory.integral_sub hw_const_int hw_Ik_int, hconst, smul_sub,
      inv_smul_smul₀ hh.ne']
  rw [heq_diff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  have havg_le : h⁻¹ * ‖∫ s in Ik, (w t - w s)‖ ≤ ∫ r in Ik, ‖timeDeriv u r‖ := by
    set M := ∫ r in Ik, ‖timeDeriv u r‖
    have hint_diff : IntegrableOn (fun s ↦ ‖w t - w s‖) Ik := (hw_const_int.sub hw_Ik_int).norm
    have hM_int : IntegrableOn (fun _ : ℝ ↦ M) Ik := integrable_const M
    have hmono : ∫ s in Ik, ‖w t - w s‖ ≤ ∫ _ in Ik, M :=
      setIntegral_mono_on hint_diff hM_int measurableSet_Ioo
        fun s hs ↦ hftc_bound s t hs ht_mem
    calc h⁻¹ * ‖∫ s in Ik, (w t - w s)‖
        ≤ h⁻¹ * ∫ s in Ik, ‖w t - w s‖ := by
          gcongr; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ h⁻¹ * ∫ _ in Ik, M := by gcongr
      _ = M := by rw [setIntegral_const, hvol, smul_eq_mul, inv_mul_cancel_left₀ hh.ne']
  calc (h⁻¹ * ‖∫ s in Ik, (w t - w s)‖) ^ 2
      ≤ (∫ r in Ik, ‖timeDeriv u r‖) ^ 2 := pow_le_pow_left₀ (by positivity) havg_le 2
    _ = ‖∫ r in Ik, ‖timeDeriv u r‖‖ ^ 2 := by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    _ ≤ volume.real Ik * ∫ r in Ik, ‖‖timeDeriv u r‖‖ ^ 2 :=
        norm_setIntegral_sq_le hIk_fin hu'_Ik_mem.norm
    _ = h * ∫ r in Ik, ‖timeDeriv u r‖ ^ 2 := by simp [hvol]

private lemma setIntegral_sub_steklov_sq_le {a b : ℝ} (hab : a < b) {ι : V →L[ℝ] H}
    {η C : ℝ}
    (hehr : ∀ v : V, ‖ι v‖ ≤ η * ‖v‖ + C * ‖ι.gelfandDual (ι v)‖)
    (u : EvolutionSpace ι a b) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    ∫ t in steklovCell a b N k,
        ‖ι (value u t) -
          ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s)‖ ^ 2 ≤
      8 * η ^ 2 * (∫ t in steklovCell a b N k, ‖value u t‖ ^ 2) +
        2 * C ^ 2 * ((b - a) / N) ^ 2 * ∫ r in steklovCell a b N k, ‖timeDeriv u r‖ ^ 2 := by
  set Ik := steklovCell a b N k
  set h := (b - a) / N
  set A := h⁻¹ • ∫ s in Ik, value u s
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  have hsub : Ik ⊆ Ioo a b := steklovCell_subset_Ioo hab hN hk
  have hIk_fin : volume Ik ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ik) := isFiniteMeasure_restrict.2 hIk_fin
  have hvol : volume.real Ik = h := volume_real_steklovCell hab N k
  have hu_Ik : MemLp (value u) 2 (volume.restrict Ik) := by
    simpa [Measure.restrict_restrict_of_subset hsub] using (Lp.memLp (value u)).restrict Ik
  have hA_norm_sq : h * ‖A‖ ^ 2 ≤ ∫ s in Ik, ‖value u s‖ ^ 2 := by
    have hcs := norm_setIntegral_sq_le hIk_fin hu_Ik
    rw [hvol] at hcs
    dsimp only [A]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, mul_pow]
    calc h * (h⁻¹ ^ 2 * ‖∫ s in Ik, value u s‖ ^ 2)
        ≤ h * (h⁻¹ ^ 2 * (h * ∫ s in Ik, ‖value u s‖ ^ 2)) := by gcongr
      _ = ∫ s in Ik, ‖value u s‖ ^ 2 := by field_simp [hh.ne']
  set D := ∫ r in Ik, ‖timeDeriv u r‖ ^ 2
  have hpt : ∀ᵐ t ∂volume.restrict Ik,
      ‖ι (value u t) - ι A‖ ^ 2 ≤
        4 * η ^ 2 * ‖value u t‖ ^ 2 + (4 * η ^ 2 * ‖A‖ ^ 2 + 2 * C ^ 2 * h * D) := by
    filter_upwards [ae_norm_gelfandDual_sub_average_sq_le hab u hN hk] with t hosc
    have h1 : ‖ι (value u t) - ι A‖ ≤
        η * ‖value u t - A‖ + C * ‖ι.gelfandDual (ι (value u t - A))‖ := by
      rw [← map_sub]
      exact hehr (value u t - A)
    have h2 : (η * ‖value u t - A‖ + C * ‖ι.gelfandDual (ι (value u t - A))‖) ^ 2 ≤
        2 * η ^ 2 * ‖value u t - A‖ ^ 2 + 2 * C ^ 2 * ‖ι.gelfandDual (ι (value u t - A))‖ ^ 2 := by
      nlinarith [sq_nonneg (η * ‖value u t - A‖ - C * ‖ι.gelfandDual (ι (value u t - A))‖)]
    have h3 : ‖value u t - A‖ ^ 2 ≤ 2 * ‖value u t‖ ^ 2 + 2 * ‖A‖ ^ 2 := by
      have htri : ‖value u t - A‖ ≤ ‖value u t‖ + ‖A‖ := norm_sub_le _ _
      have hsq1 : ‖value u t - A‖ ^ 2 ≤ (‖value u t‖ + ‖A‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖value u t‖ - ‖A‖)]
    have hsq0 : ‖ι (value u t) - ι A‖ ^ 2 ≤
        (η * ‖value u t - A‖ + C * ‖ι.gelfandDual (ι (value u t - A))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg η, sq_nonneg C]
  have hmem_ιu : MemLp (fun t ↦ ι (value u t)) 2 (volume.restrict Ik) := by
    refine (Lp.memLp (ι.compLp (hu_Ik.toLp (value u)))).ae_eq ?_
    filter_upwards [ι.coeFn_compLp (hu_Ik.toLp (value u)), hu_Ik.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2]
  have hint_lhs : Integrable (fun t ↦ ‖ι (value u t) - ι A‖ ^ 2) (volume.restrict Ik) :=
    (hmem_ιu.sub (memLp_const (ι A))).integrable_norm_pow two_ne_zero
  have hint_u2 : Integrable (fun t ↦ ‖value u t‖ ^ 2) (volume.restrict Ik) :=
    hu_Ik.integrable_norm_pow two_ne_zero
  have hint_rhs : Integrable
      (fun t ↦ 4 * η ^ 2 * ‖value u t‖ ^ 2 + (4 * η ^ 2 * ‖A‖ ^ 2 + 2 * C ^ 2 * h * D))
      (volume.restrict Ik) :=
    (hint_u2.const_mul (4 * η ^ 2)).add (integrable_const _)
  calc ∫ t in Ik, ‖ι (value u t) - ι A‖ ^ 2
      ≤ ∫ t in Ik, (4 * η ^ 2 * ‖value u t‖ ^ 2 + (4 * η ^ 2 * ‖A‖ ^ 2 + 2 * C ^ 2 * h * D)) :=
        integral_mono_ae hint_lhs hint_rhs hpt
    _ = 4 * η ^ 2 * (∫ t in Ik, ‖value u t‖ ^ 2) +
          h * (4 * η ^ 2 * ‖A‖ ^ 2 + 2 * C ^ 2 * h * D) := by
        rw [MeasureTheory.integral_add (hint_u2.const_mul _) (integrable_const _),
          MeasureTheory.integral_const_mul, setIntegral_const, hvol, smul_eq_mul]
    _ = 4 * η ^ 2 * (∫ t in Ik, ‖value u t‖ ^ 2) +
          4 * η ^ 2 * (h * ‖A‖ ^ 2) + 2 * C ^ 2 * h ^ 2 * D := by ring
    _ ≤ 4 * η ^ 2 * (∫ t in Ik, ‖value u t‖ ^ 2) +
          4 * η ^ 2 * (∫ t in Ik, ‖value u t‖ ^ 2) + 2 * C ^ 2 * h ^ 2 * D := by
        gcongr
    _ = 8 * η ^ 2 * (∫ t in Ik, ‖value u t‖ ^ 2) + 2 * C ^ 2 * h ^ 2 * D := by ring

/-- Quantitative Ehrling--Steklov `L²((a, b); H)` approximation bound for every trajectory
`u ∈ EvolutionSpace ι a b`. -/
private lemma norm_pivotLpL_sub_steklovApproxL_sq_le {a b : ℝ} (hab : a < b) {ι : V →L[ℝ] H}
    {η C : ℝ}
    (hehr : ∀ v : V, ‖ι v‖ ≤ η * ‖v‖ + C * ‖ι.gelfandDual (ι v)‖)
    {N : ℕ} (hN : 0 < N) (u : EvolutionSpace ι a b) :
    ‖(pivotLpL ι a b - steklovApproxL ι a b N) u‖ ^ 2 ≤
      (8 * η ^ 2 + 2 * C ^ 2 * ((b - a) / N) ^ 2) * ‖u‖ ^ 2 := by
  let diffLp : Lp H 2 (volume.restrict (Ioo a b)) :=
    pivotLpL ι a b u - steklovApproxL ι a b N u
  change ‖diffLp‖ ^ 2 ≤ _
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) (steklovCell a b N) :=
    fun _ _ _ _ hjk ↦ steklovCell_disjoint a b N hjk
  have hmeas (k : ℕ) : k ∈ Finset.range N → MeasurableSet (steklovCell a b N k) :=
    fun _ ↦ measurableSet_steklovCell a b N k
  have hU_ae : (⋃ k ∈ Finset.range N, steklovCell a b N k) =ᵐ[volume] Ioo a b :=
    iUnion_steklovCell_ae_eq_Ioo hab hN
  have hdiff_int : IntegrableOn (fun t ↦ ‖diffLp t‖ ^ 2) (Ioo a b) :=
    (Lp.memLp diffLp).integrable_norm_pow two_ne_zero
  have hdiff_U_int : IntegrableOn (fun t ↦ ‖diffLp t‖ ^ 2)
      (⋃ k ∈ Finset.range N, steklovCell a b N k) :=
    hdiff_int.mono_set (iUnion₂_subset fun k hk ↦
      steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk))
  have hnorm_sq : ‖diffLp‖ ^ 2 =
      ∑ k ∈ Finset.range N, ∫ t in steklovCell a b N k, ‖diffLp t‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← setIntegral_congr_set hU_ae,
      integral_biUnion_finset (Finset.range N) hmeas hdisj
        fun k hk ↦ hdiff_U_int.mono_set (subset_biUnion_of_mem hk)]
  have hcell_eq (k : ℕ) (hk : k ∈ Finset.range N) :
      ∫ t in steklovCell a b N k, ‖diffLp t‖ ^ 2 =
        ∫ t in steklovCell a b N k,
          ‖ι (value u t) -
            ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s)‖ ^ 2 := by
    have hsub : steklovCell a b N k ⊆ Ioo a b :=
      steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_sub (pivotLpL ι a b u) (steklovApproxL ι a b N u)),
      ae_restrict_of_ae_restrict_of_subset hsub (coeFn_pivotLpL ι a b u),
      ae_restrict_of_ae_restrict_of_subset hsub (coeFn_steklovApproxL hab ι hN u),
      ae_restrict_mem (measurableSet_steklovCell a b N k)] with t hsub_ae hpiv hstek ht_k
    have hsum_single : (∑ j ∈ Finset.range N,
        (steklovCell a b N j).indicator
          (fun _ ↦ ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N j, value u s)) t) =
        ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s) := by
      rw [Finset.sum_eq_single k]
      · exact indicator_of_mem ht_k _
      · intro j _ hjk
        exact indicator_of_notMem
          (Set.disjoint_left.mp (steklovCell_disjoint a b N hjk.symm) ht_k) _
      · intro hk_not; exact False.elim (hk_not hk)
    have hval_t : diffLp t =
        ι (value u t) - ι (((b - a) / N)⁻¹ • ∫ s in steklovCell a b N k, value u s) := by
      dsimp only [diffLp]
      rw [hsub_ae, Pi.sub_apply, hpiv, hstek, hsum_single]
    rw [hval_t]
  have hu_int : IntegrableOn (fun t ↦ ‖value u t‖ ^ 2) (Ioo a b) :=
    (Lp.memLp (value u)).integrable_norm_pow two_ne_zero
  have hu'_int : IntegrableOn (fun r ↦ ‖timeDeriv u r‖ ^ 2) (Ioo a b) :=
    (Lp.memLp (timeDeriv u)).integrable_norm_pow two_ne_zero
  have hsum_u : (∑ k ∈ Finset.range N, ∫ t in steklovCell a b N k, ‖value u t‖ ^ 2) =
      ‖value u‖ ^ 2 := by
    rw [← integral_biUnion_finset (Finset.range N) hmeas hdisj
        (fun k hk ↦ hu_int.mono_set (steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk))),
      setIntegral_congr_set hU_ae, Lp.integral_norm_sq_eq_norm_sq]
  have hsum_u' : (∑ k ∈ Finset.range N, ∫ r in steklovCell a b N k, ‖timeDeriv u r‖ ^ 2) =
      ‖timeDeriv u‖ ^ 2 := by
    rw [← integral_biUnion_finset (Finset.range N) hmeas hdisj
        (fun k hk ↦ hu'_int.mono_set (steklovCell_subset_Ioo hab hN (Finset.mem_range.mp hk))),
      setIntegral_congr_set hU_ae, Lp.integral_norm_sq_eq_norm_sq]
  calc ‖diffLp‖ ^ 2
      = ∑ k ∈ Finset.range N, ∫ t in steklovCell a b N k, ‖diffLp t‖ ^ 2 := hnorm_sq
    _ ≤ ∑ k ∈ Finset.range N,
          (8 * η ^ 2 * (∫ t in steklovCell a b N k, ‖value u t‖ ^ 2) +
            2 * C ^ 2 * ((b - a) / N) ^ 2 *
              ∫ r in steklovCell a b N k, ‖timeDeriv u r‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [hcell_eq k hk]
        exact setIntegral_sub_steklov_sq_le hab hehr u hN (Finset.mem_range.mp hk)
    _ = 8 * η ^ 2 * ‖value u‖ ^ 2 +
          2 * C ^ 2 * ((b - a) / N) ^ 2 * ‖timeDeriv u‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_u, hsum_u']
    _ ≤ 8 * η ^ 2 * ‖u‖ ^ 2 + 2 * C ^ 2 * ((b - a) / N) ^ 2 * ‖u‖ ^ 2 := by
        have hv : ‖value u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_value_le u) 2
        have hd : ‖timeDeriv u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_timeDeriv_le u) 2
        gcongr
    _ = (8 * η ^ 2 + 2 * C ^ 2 * ((b - a) / N) ^ 2) * ‖u‖ ^ 2 := by ring

/-- **Quantitative Steklov--Bochner operator-norm approximation.** When `a < b` and
`ι : V →L[ℝ] H` is a compact operator, the piecewise-constant time averages
`steklovApproxL ι a b (n + 1)` converge to `pivotLpL ι a b` in the operator norm of
`EvolutionSpace ι a b →L[ℝ] L²((a, b); H)`. -/
theorem tendsto_steklovApproxL_pivotLpL {a b : ℝ} (hab : a < b)
    {ι : V →L[ℝ] H} (hι : IsCompactOperator ι) :
    Tendsto (fun n : ℕ ↦ steklovApproxL ι a b (n + 1))
      atTop (𝓝 (pivotLpL ι a b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨C, hC, hehr⟩ := exists_norm_le_add_norm_gelfandDual hι hη
  have hlim : Tendsto (fun n : ℕ ↦ 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Nat.cast_add, Nat.cast_one] using (hdiv.pow 2).const_mul (2 * C ^ 2)
  obtain ⟨N₀, hN₀⟩ :=
    (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2))).exists_forall_of_atTop
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hterm : 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2 < ε ^ 2 / 2 := hN₀ n hn
  have hcoef_lt : 8 * (ε / 4) ^ 2 + 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2 < ε ^ 2 := by
    nlinarith
  have hop_le : ‖pivotLpL ι a b - steklovApproxL ι a b (n + 1)‖ ≤
      Real.sqrt (8 * (ε / 4) ^ 2 + 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hsq := norm_pivotLpL_sub_steklovApproxL_sq_le hab hehr (Nat.succ_pos n) u
    calc ‖(pivotLpL ι a b - steklovApproxL ι a b (n + 1)) u‖
        = Real.sqrt (‖(pivotLpL ι a b - steklovApproxL ι a b (n + 1)) u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((8 * (ε / 4) ^ 2 + 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2) * ‖u‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (8 * (ε / 4) ^ 2 + 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2) * ‖u‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]
  calc ‖pivotLpL ι a b - steklovApproxL ι a b (n + 1)‖
      ≤ Real.sqrt (8 * (ε / 4) ^ 2 + 2 * C ^ 2 * ((b - a) / (n + 1 : ℕ)) ^ 2) := hop_le
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hcoef_lt
    _ = ε := Real.sqrt_sq hε.le

/-- **Aubin--Lions--Simon parabolic compactness in Gelfand evolution spaces.** For any Banach
space `V`, complete real inner product space `H`, compact continuous linear map `ι : V →L[ℝ] H`
(without injectivity or dense-range assumptions), and any endpoints `a, b : ℝ`, the Bochner pivot
map `pivotLpL ι a b : EvolutionSpace ι a b →L[ℝ] L²((a, b); H)` is a compact operator. -/
theorem isCompactOperator_pivotLpL {ι : V →L[ℝ] H} (hι : IsCompactOperator ι) (a b : ℝ) :
    IsCompactOperator (pivotLpL ι a b) := by
  rcases le_or_gt b a with hba | hab
  · have hzero : pivotLpL ι a b = 0 := by
      refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
      have h0 : volume.restrict (Ioo a b) = 0 := by
        rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty]
      simp [h0, EventuallyEq]
    rw [hzero]
    exact isCompactOperator_zero
  · exact isCompactOperator_of_tendsto (tendsto_steklovApproxL_pivotLpL hab hι)
      (Eventually.of_forall fun n ↦ isCompactOperator_steklovApproxL hι a b (n + 1))

end AubinLions

section ParabolicSobolevAndWitnesses

section GeneralWitnessHelpers

private lemma exists_rampEvolution_of_ne_zero {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (hι : ι ≠ 0) :
    ∃ u : EvolutionSpace ι 0 1,
      0 < ‖timeDeriv u‖ ∧ 0 < ‖pivotLpL ι 0 1 u‖ := by
  have hex_v : ∃ v : V, ι v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hι (ContinuousLinearMap.ext hall)
  obtain ⟨v, hιv⟩ := hex_v
  have hfin : volume (Ioo (0 : ℝ) 1) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 hfin
  have hu_mem : MemLp (fun t : ℝ ↦ t • v) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound ((continuous_id.smul continuous_const).aestronglyMeasurable) ‖v‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2.le
  let uLp := hu_mem.toLp (fun t : ℝ ↦ t • v)
  let d₀ : StrongDual ℝ V := ι.gelfandDual (ι v)
  let dLp := Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) d₀
  have hd₀_pos : 0 < ‖d₀‖ := by
    rw [norm_pos_iff]
    intro hd0
    have h0 : d₀ v = 0 := by rw [hd0]; rfl
    have hinner : ⟪ι v, ι v⟫_ℝ = 0 := by simpa [d₀] using h0
    exact hιv (inner_self_eq_zero.mp hinner)
  have hweak : HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (uLp t))) dLp 1 := by
    have hprim := hasWeakLineDerivOn_intervalIntegral_left
      (a := 0) (b := 1) (u' := fun _ : ℝ ↦ d₀) (integrableOn_const hfin)
    refine (hprim.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hu_mem.coeFn_toLp] with t ht
      rw [intervalIntegral.integral_const, sub_zero]
      change t • d₀ = ι.gelfandDual (ι (uLp t))
      rw [ht, map_smul, map_smul]
    · exact (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) d₀).symm
  obtain ⟨u, hu_val, hu_deriv⟩ : ∃ u : EvolutionSpace ι 0 1,
      value u = uLp ∧ timeDeriv u = dLp :=
    ⟨mk uLp dLp hweak, value_mk _ _ _, timeDeriv_mk _ _ _⟩
  refine ⟨u, ?_, ?_⟩
  · rw [hu_deriv]
    have hvol : (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le zero_le_one, sub_zero]
    rw [Lp.norm_const' (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1)) (c := d₀)
      (by norm_num) (by norm_num), hvol, Real.one_rpow, mul_one]
    exact hd₀_pos
  · rw [norm_pos_iff]
    intro hp0
    have hae : pivotLpL ι 0 1 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ t • ι v := by
      filter_upwards [coeFn_pivotLpL ι 0 1 u, hu_mem.coeFn_toLp] with t ht1 ht2
      rw [ht1, hu_val, ht2, map_smul]
    have h0ae : (fun t : ℝ ↦ t • ι v) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [hae.symm, hp0 ▸ Lp.coeFn_zero _ 2 (volume.restrict (Ioo (0 : ℝ) 1))]
        with t ht1 ht2
      exact ht1.trans ht2
    have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
      ae_restrict_neBot.mpr (by simp)
    obtain ⟨t, htIoo, ht0⟩ := ((ae_restrict_mem measurableSet_Ioo).and h0ae).exists
    exact hιv ((smul_eq_zero.mp ht0).resolve_left htIoo.1.ne')

private lemma not_isCompactOperator_pivotLpL_of_sep {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
    (e : ℕ → V) (he_norm : ∀ n, ‖e n‖ ≤ 1)
    (he_sep : ∀ m n, m < n → 1 ≤ ‖ι (e m) - ι (e n)‖) :
    ¬ IsCompactOperator (pivotLpL ι 0 1) := by
  intro hcomp
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hex (n : ℕ) : ∃ u : EvolutionSpace ι 0 1,
      value u = Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n) ∧ timeDeriv u = 0 := by
    have hweak : HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n) t)))
        (0 : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo (0 : ℝ) 1))) 1 := by
      have hconst := hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (v := (1 : ℝ)) (ι.gelfandDual (ι (e n)))
      refine (hconst.congr_ae ?_).congr_ae_deriv ?_
      · filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n)] with t ht
        rw [ht]; rfl
      · exact (Lp.coeFn_zero (StrongDual ℝ V) 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm
    exact ⟨mk (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n)) 0 hweak,
      value_mk _ _ _, timeDeriv_mk _ _ _⟩
  choose u hu_val hu_deriv using hex
  have hu_bdd (n : ℕ) : ‖u n‖ ≤ 1 := by
    have hsq := norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq (u n)
    rw [hu_val n, hu_deriv n, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    have hlp : ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n)‖ ≤ 1 := by
      calc ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n)‖
          ≤ ‖e n‖ * (volume.restrict (Ioo (0 : ℝ) 1)).real univ ^ (1 / (2 : ℝ≥0∞).toReal) :=
            Lp.norm_const_le 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n)
        _ = ‖e n‖ := by
            rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le zero_le_one,
              sub_zero, Real.one_rpow, mul_one]
        _ ≤ 1 := he_norm n
    nlinarith [norm_nonneg (u n), norm_nonneg (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e n))]
  have hcomp' : IsCompactOperator (pivotLpL ι 0 1).toLinearMap := hcomp
  obtain ⟨m, n, hmn, hdist⟩ := hcomp'.exists_dist_lt_of_norm_le hu_bdd one_pos
  have hpivot (k : ℕ) : pivotLpL ι 0 1 (u k) =
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (ι (e k)) := by
    apply Lp.ext
    filter_upwards [coeFn_pivotLpL ι 0 1 (u k),
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (e k),
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (ι (e k))] with t ht h1 h2
    rw [ht, hu_val k, h1, h2]; rfl
  change dist (pivotLpL ι 0 1 (u m)) (pivotLpL ι 0 1 (u n)) < 1 at hdist
  rw [hpivot m, hpivot n, dist_eq_norm] at hdist
  have hdiff : Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (ι (e m)) -
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (ι (e n)) =
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (ι (e m) - ι (e n)) :=
    (map_sub (Lp.constₗ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ℝ) (ι (e m)) (ι (e n))).symm
  have hnorm_diff :
      ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (ι (e m) - ι (e n))‖ = ‖ι (e m) - ι (e n)‖ := by
    rw [Lp.norm_const' (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1)) (c := ι (e m) - ι (e n))
      (by norm_num) (by norm_num), measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero, Real.one_rpow, mul_one]
  rw [hdiff, hnorm_diff] at hdist
  linarith [he_sep m n hmn]

/-- **Necessity of compactness of `ι` in Aubin--Lions--Simon.** When `V = H = L²(ℝ)` and `ι = id`
(which is continuous, linear, injective, and surjective, but not compact), the Bochner pivot map
`pivotLpL (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))) 0 1` is not a compact operator:
time-independent unit indicator trajectories on `(n, n + 1)` have zero weak time derivative, unit
energy norm, and pairwise separated images in `L²((0, 1); L²(ℝ))`. -/
theorem not_isCompactOperator_pivotLpL_id_L2 :
    ¬ IsCompactOperator
        (pivotLpL (V := Lp ℝ 2 (volume : Measure ℝ)) (H := Lp ℝ 2 (volume : Measure ℝ))
          (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))) 0 1) := by
  let cell (n : ℕ) : Set ℝ := Ioo (n : ℝ) ((n : ℝ) + 1)
  have hfin (n : ℕ) : volume (cell n) ≠ ∞ := measure_Ioo_lt_top.ne
  let e (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioo (hfin n) (1 : ℝ)
  refine not_isCompactOperator_pivotLpL_of_sep
    (V := Lp ℝ 2 (volume : Measure ℝ)) (H := Lp ℝ 2 (volume : Measure ℝ))
    e (fun n ↦ ?_) (fun m n hmn ↦ ?_)
  · calc ‖e n‖ ≤ ‖(1 : ℝ)‖ * volume.real (cell n) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          norm_indicatorConstLp_le
      _ = 1 := by
          rw [Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left,
            Real.one_rpow, norm_one, mul_one]
  · simp only [ContinuousLinearMap.id_apply]
    have hsq : 1 ≤ ‖e m - e n‖ ^ 2 := by
      have hint : Integrable (fun x ↦ ‖(e m - e n) x‖ ^ 2) volume :=
        (Lp.memLp (e m - e n)).integrable_norm_pow two_ne_zero
      have hsub : ∫ x in cell m, ‖(e m - e n) x‖ ^ 2 ≤ ∫ x, ‖(e m - e n) x‖ ^ 2 :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine le_trans ?_ hsub
      have hae : ∀ᵐ x ∂volume.restrict (cell m), ‖(e m - e n) x‖ ^ 2 = 1 := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (e m) (e n)),
          ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
            (hμs := hfin m) (c := (1 : ℝ))),
          ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
            (hμs := hfin n) (c := (1 : ℝ))),
          ae_restrict_mem measurableSet_Ioo] with x hdiff hm hn hxm
        have hxn : x ∉ cell n := by
          intro hxn
          have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
          linarith [hxm.2, hxn.1]
        rw [hdiff, Pi.sub_apply, hm, hn, indicator_of_mem hxm, indicator_of_notMem hxn,
          sub_zero, norm_one, one_pow]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left]
    nlinarith [norm_nonneg (e m - e n)]

end GeneralWitnessHelpers

section ParabolicSobolev

attribute [local instance] W1p0.instNormedAddCommGroup

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- **Parabolic `H¹_0(Ω) ↪ L²(Ω) ↪ H⁻¹(Ω)` energy compactness.** On any bounded open set
`Ω ⊆ E` in a finite-dimensional real inner product space `E` with additive Haar measure `μ`, the
parabolic Bochner pivot embedding
`pivotLpL W1p0.valueL a b : EvolutionSpace W1p0.valueL a b →L[ℝ] L²((a, b); L²(Ω, μ))` is a
compact operator for all `a, b : ℝ`. -/
theorem isCompactOperator_pivotLpL_w1p0 (hOmega : IsBounded (Omega : Set E)) (a b : ℝ) :
    IsCompactOperator
      (pivotLpL (V := W1p0 mu Omega 2) (H := Lp ℝ 2 (mu.restrict Omega))
        (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) a b) :=
  isCompactOperator_pivotLpL (V := W1p0 mu Omega 2) (H := Lp ℝ 2 (mu.restrict Omega))
    (W1p0.isCompactOperator_valueL (mu := mu) (Omega := Omega) (p := 2)
      ENNReal.ofNat_ne_top hOmega) a b

private lemma exists_nontrivial_parabolic_w1p0 (hOmega : (Omega : Set E).Nonempty) :
    ∃ u : EvolutionSpace (V := W1p0 mu Omega 2) (H := Lp ℝ 2 (mu.restrict Omega))
        (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) 0 1,
      0 < ‖timeDeriv (V := W1p0 mu Omega 2) (H := Lp ℝ 2 (mu.restrict Omega)) u‖ ∧
        0 < ‖pivotLpL (V := W1p0 mu Omega 2) (H := Lp ℝ 2 (mu.restrict Omega))
          (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) 0 1 u‖ :=
  exists_rampEvolution_of_ne_zero (V := W1p0 mu Omega 2) (H := Lp ℝ 2 (mu.restrict Omega))
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) (W1p0.valueL_ne_zero hOmega)

private def openUnitInterval : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Non-vacuity witness for parabolic Sobolev compactness on `Ω = (0, 1) ⊆ ℝ` and time interval
`(0, 1)`: the pivot embedding `pivotLpL W1p0.valueL 0 1` is compact and `EvolutionSpace` admits a
genuinely time-dependent trajectory `u` with both `‖timeDeriv u‖ > 0` and `‖pivotLpL ... u‖ > 0`. -/
theorem exists_nontrivial_parabolic_w1p0_Ioo :
    ∃ Ω : Opens ℝ, (Ω : Set ℝ) = Ioo 0 1 ∧
      IsCompactOperator
        (pivotLpL (V := W1p0 (volume : Measure ℝ) Ω 2)
          (H := Lp ℝ 2 ((volume : Measure ℝ).restrict Ω))
          (W1p0.valueL (mu := (volume : Measure ℝ)) (Omega := Ω) (p := 2)) 0 1) ∧
      ∃ u : EvolutionSpace (V := W1p0 (volume : Measure ℝ) Ω 2)
          (H := Lp ℝ 2 ((volume : Measure ℝ).restrict Ω))
          (W1p0.valueL (mu := (volume : Measure ℝ)) (Omega := Ω) (p := 2)) 0 1,
        0 < ‖timeDeriv (V := W1p0 (volume : Measure ℝ) Ω 2)
          (H := Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) u‖ ∧
          0 < ‖pivotLpL (V := W1p0 (volume : Measure ℝ) Ω 2)
            (H := Lp ℝ 2 ((volume : Measure ℝ).restrict Ω))
            (W1p0.valueL (mu := (volume : Measure ℝ)) (Omega := Ω) (p := 2)) 0 1 u‖ :=
  ⟨openUnitInterval, rfl,
    isCompactOperator_pivotLpL_w1p0 (mu := (volume : Measure ℝ))
      (Omega := openUnitInterval) (Metric.isBounded_Ioo 0 1) 0 1,
    exists_nontrivial_parabolic_w1p0 (mu := (volume : Measure ℝ))
      (Omega := openUnitInterval) ⟨1 / 2, by norm_num, by norm_num⟩⟩

end ParabolicSobolev

end ParabolicSobolevAndWitnesses

end EvolutionSpace

end TauCeti

end
