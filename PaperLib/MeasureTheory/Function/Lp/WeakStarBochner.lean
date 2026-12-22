module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Separable Submodule Embedding and Weak-$*$ Bochner $L^q$ Spaces

Develops two foundational tools for Bochner $L^p(\mu; E)$ spaces and weak-$*$ Bochner
$L^q_{w*}(\mu; E^*)$ spaces over arbitrary measure spaces `(α, μ)`:

1. **Separable-codomain embedding (`MeasureTheory.Lp.exists_separable_closed_submodule_mem`)**:
   every separable submodule `Y` of `Lp E p μ` (`1 ≤ p`) is contained in the canonical isometric
   image of `Lp S p μ` for a closed separable submodule `S` of `E`.
2. **Weak-$*$ Bochner spaces (`MeasureTheory.WeakStarBochnerLp`)**: weak-$*$ measurability
   `MeasureTheory.IsWeakStarMeasurable`, membership `MeasureTheory.MemWeakStarBochnerLp`,
   and the quotient normed vector space `MeasureTheory.WeakStarBochnerLp 𝕜 E q μ` modulo
   `μ`-almost-everywhere equality, together with the $q$-th power integral identity
   `MeasureTheory.WeakStarBochnerLp.integral_norm_rpow_eq_norm_rpow`.

## Main declarations

* `MeasureTheory.Lp.isometry_subtypeL_compLpL`,
  `MeasureTheory.Lp.norm_subtypeL_compLpL`,
  `MeasureTheory.Lp.exists_separable_closed_submodule_mem`.
* `MeasureTheory.IsWeakStarMeasurable`,
  `MeasureTheory.IsWeakStarMeasurable.aestronglyMeasurable_norm`,
  `MeasureTheory.IsWeakStarMeasurable.aestronglyMeasurable_eval`,
  `MeasureTheory.ae_eq_of_forall_eval_ae_eq`,
  `MeasureTheory.opNorm_eq_iSup_denseSeq`.
* `MeasureTheory.MemWeakStarBochnerLp`,
  `MeasureTheory.WeakStarBochnerLp`,
  `MeasureTheory.WeakStarBochnerLp.mk`,
  `MeasureTheory.WeakStarBochnerLp.norm_rpow_eq_integral_norm_rpow`,
  `MeasureTheory.WeakStarBochnerLp.integral_norm_rpow_eq_norm_rpow`.

## References

* N. Dinculeanu, *Vector Measures*, Pergamon Press, 1967.
* O. Blasco, *Boundary values of vector-valued functions in $L^p(\mu)$*, Studia Math. 86
  (1987), 19–33.
* Mohammad Daher, *Caracterisation of Frechet differentiability norm for dual complex Banach
  spaces*, arXiv:2403.16213 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

section SeparableSubmodule

variable {α 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Composition with the canonical inclusion `S.subtypeL : S →L[𝕜] E` is an isometry
`Lp S p μ → Lp E p μ` for `1 ≤ p`. -/
theorem isometry_subtypeL_compLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : Submodule 𝕜 E) :
    Isometry (S.subtypeL.compLpL p μ : Lp S p μ → Lp E p μ) := by
  refine AddMonoidHomClass.isometry_of_norm (S.subtypeL.compLpL p μ) fun z ↦ ?_
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (S.subtypeL.compLpL p μ z))
      (Lp.aestronglyMeasurable z) ?_]
  filter_upwards [S.subtypeL.coeFn_compLpL z] with ω hω
  rw [hω, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rfl

/-- Composition with `S.subtypeL : S →L[𝕜] E` preserves the `Lp` norm for `1 ≤ p`. -/
theorem norm_subtypeL_compLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : Submodule 𝕜 E) (z : Lp S p μ) :
    ‖S.subtypeL.compLpL p μ z‖ = ‖z‖ :=
  (isometry_subtypeL_compLpL S).norm_map_of_map_zero (map_zero _) z

/-- Every separable submodule `Y` of `Lp E p μ` (`1 ≤ p`) is contained in the canonical isometric
image of `Lp S p μ` for a closed separable `𝕜`-submodule `S` of `E`. -/
theorem exists_separable_closed_submodule_mem [SeparableSpace 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Y : Submodule 𝕜 (Lp E p μ)) [SeparableSpace Y] :
    ∃ S : Submodule 𝕜 E, IsClosed (S : Set E) ∧ SeparableSpace S ∧
      ∀ y ∈ Y, ∃ z : Lp S p μ, S.subtypeL.compLpL p μ z = y := by
  let u : ℕ → Y := denseSeq Y
  have hsep_n : ∀ n : ℕ, ∃ C : Set E, C.Countable ∧
      range ((Lp.aestronglyMeasurable (u n : Lp E p μ)).mk _) ⊆ closure C := fun n ↦
    (Lp.aestronglyMeasurable (u n : Lp E p μ)).stronglyMeasurable_mk.isSeparable_range
  choose C hC_count hC_sub using hsep_n
  let D : Set E := ⋃ n, C n
  have hD_count : D.Countable := countable_iUnion hC_count
  let S : Submodule 𝕜 E := (Submodule.span 𝕜 D).topologicalClosure
  have hS_closed : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
  have hS_sep_set : IsSeparable (S : Set E) := hD_count.isSeparable.span.closure
  have hS_sep : SeparableSpace S := hS_sep_set.separableSpace
  let M : Set (Lp E p μ) := {f : Lp E p μ | ∀ᵐ ω ∂μ, f ω ∈ S}
  have hM_closed : IsClosed M := by
    refine IsSeqClosed.isClosed fun f g hf hlim ↦ ?_
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have h_eLp : Tendsto (fun n ↦ eLpNorm (⇑(f n) - ⇑g) p μ) atTop (𝓝 0) := by
      have hed : Tendsto (fun n ↦ edist (f n) g) atTop (𝓝 0) :=
        tendsto_iff_edist_tendsto_0.mp hlim
      refine hed.congr fun n ↦ ?_
      rw [Lp.edist_def]
    obtain ⟨ns, -, hns⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm hp0 h_eLp).exists_seq_tendsto_ae
    filter_upwards [hns, ae_all_iff.mpr fun i ↦ hf (ns i)] with ω hω_lim hω_mem
    exact hS_closed.mem_of_tendsto hω_lim (Eventually.of_forall hω_mem)
  have hu_mem : ∀ n : ℕ, (u n : Lp E p μ) ∈ M := by
    intro n
    have hae := (Lp.aestronglyMeasurable (u n : Lp E p μ)).ae_eq_mk
    filter_upwards [hae] with ω hω
    rw [hω]
    have hsub : closure (C n) ⊆ (S : Set E) := by
      rw [Submodule.topologicalClosure_coe]
      exact closure_mono ((subset_iUnion C n).trans Submodule.subset_span)
    exact hsub (hC_sub n ⟨ω, rfl⟩)
  have hY_sub : (Y : Set (Lp E p μ)) ⊆ M := by
    have hcl : (Y : Set (Lp E p μ)) ⊆ closure (range fun n ↦ (u n : Lp E p μ)) := by
      intro y hy
      have hy_mem : (⟨y, hy⟩ : Y) ∈ closure (range u) := (denseRange_denseSeq Y).closure_range ▸
        mem_univ _
      rw [Metric.mem_closure_range_iff] at hy_mem ⊢
      intro ε hε
      exact hy_mem ε hε
    exact hcl.trans (hM_closed.closure_subset_iff.mpr (range_subset_iff.mpr hu_mem))
  refine ⟨S, hS_closed, hS_sep, fun y hy ↦ ?_⟩
  have hyM : ∀ᵐ ω ∂μ, y ω ∈ S := hY_sub hy
  classical
  let g : α → S := fun ω ↦ if h : y ω ∈ S then ⟨y ω, h⟩ else 0
  have hval_ae : (fun ω ↦ (g ω : E)) =ᵐ[μ] y := by
    filter_upwards [hyM] with ω hω
    simp [g, hω]
  have hg_meas : AEStronglyMeasurable g μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
      ((Lp.aestronglyMeasurable y).congr hval_ae.symm)
  have hg_mem : MemLp g p μ := by
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out),
      eLpNorm_congr_norm_ae hg_meas (Lp.aestronglyMeasurable y)
      (hval_ae.mono fun ω hω ↦ by rw [← hω]; rfl)]
    exact Lp.eLpNorm_lt_top y
  refine ⟨hg_mem.toLp g, Lp.ext ?_⟩
  filter_upwards [S.subtypeL.coeFn_compLpL (hg_mem.toLp g), hg_mem.coeFn_toLp, hval_ae]
    with ω h1 h2 h3
  rw [h1, Submodule.coe_subtypeL, Submodule.coe_subtype, h2, h3]

end SeparableSubmodule

end MeasureTheory.Lp

namespace MeasureTheory

/-! ### Weak-$*$ Measurability and Pointwise Norm Measurability -/

section WeakStarMeasurable

variable {α 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace α] {μ : Measure α}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A dual-valued map `f : α → StrongDual 𝕜 E` is weak-$*$ measurable with respect to `μ` if
its pairing `ω ↦ f ω x` is `μ`-a.e. strongly measurable for every `x : E`. -/
def IsWeakStarMeasurable (μ : Measure α) (f : α → StrongDual 𝕜 E) : Prop :=
  ∀ x : E, AEStronglyMeasurable (fun ω ↦ f ω x) μ

variable {f g : α → StrongDual 𝕜 E}

/-- Characterization of `IsWeakStarMeasurable` by `AEStronglyMeasurable` scalar pairings. -/
@[grind =]
theorem isWeakStarMeasurable_iff :
    IsWeakStarMeasurable μ f ↔ ∀ x : E, AEStronglyMeasurable (fun ω ↦ f ω x) μ := Iff.rfl

/-- The zero dual-valued map is weak-$*$ measurable. -/
@[simp]
theorem isWeakStarMeasurable_zero (μ : Measure α) :
    IsWeakStarMeasurable μ (0 : α → StrongDual 𝕜 E) := fun _ ↦ aestronglyMeasurable_zero

/-- Weak-$*$ measurability is invariant under `μ`-a.e. equality. -/
theorem IsWeakStarMeasurable.congr (hf : IsWeakStarMeasurable μ f) (hfg : f =ᵐ[μ] g) :
    IsWeakStarMeasurable μ g := fun x ↦ (hf x).congr (hfg.mono fun _ h ↦ congrArg (· x) h)

/-- Weak-$*$ measurability is invariant under pointwise `μ`-a.e. equality of scalar pairings. -/
theorem IsWeakStarMeasurable.congr_eval (hf : IsWeakStarMeasurable μ f)
    (hfg : ∀ x : E, (fun ω ↦ f ω x) =ᵐ[μ] (fun ω ↦ g ω x)) :
    IsWeakStarMeasurable μ g := fun x ↦ (hf x).congr (hfg x)

/-- Sum of two weak-$*$ measurable maps is weak-$*$ measurable. -/
theorem IsWeakStarMeasurable.add (hf : IsWeakStarMeasurable μ f)
    (hg : IsWeakStarMeasurable μ g) : IsWeakStarMeasurable μ (f + g) := fun x ↦
  (hf x).add (hg x)

/-- Negation of a weak-$*$ measurable map is weak-$*$ measurable. -/
theorem IsWeakStarMeasurable.neg (hf : IsWeakStarMeasurable μ f) :
    IsWeakStarMeasurable μ (-f) := fun x ↦ (hf x).neg

/-- Difference of two weak-$*$ measurable maps is weak-$*$ measurable. -/
theorem IsWeakStarMeasurable.sub (hf : IsWeakStarMeasurable μ f)
    (hg : IsWeakStarMeasurable μ g) : IsWeakStarMeasurable μ (f - g) := fun x ↦
  (hf x).sub (hg x)

/-- Constant scalar multiple of a weak-$*$ measurable map is weak-$*$ measurable. -/
theorem IsWeakStarMeasurable.const_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [SMulCommClass 𝕜 𝕜' 𝕜] (hf : IsWeakStarMeasurable μ f) (c : 𝕜') :
    IsWeakStarMeasurable μ (c • f) := fun x ↦
  ((hf x).const_smul c).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Pairing a weak-$*$ measurable map `f : α → StrongDual 𝕜 E` with an `AEStronglyMeasurable`
function `v : α → E` yields an `AEStronglyMeasurable` scalar function. -/
theorem IsWeakStarMeasurable.aestronglyMeasurable_eval (hf : IsWeakStarMeasurable μ f)
    {v : α → E} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω ↦ f ω (v ω)) μ := by
  let s : ℕ → SimpleFunc α E := fun n ↦ hv.stronglyMeasurable_mk.approx n
  have hs : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ s n ω) atTop (𝓝 (v ω)) := by
    filter_upwards [hv.ae_eq_mk] with ω hω
    exact hω ▸ hv.stronglyMeasurable_mk.tendsto_approx ω
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω ↦ f ω (s n ω)) (fun n ↦ ?_)
    (hs.mono fun ω hω ↦ ((f ω).continuous.tendsto (v ω)).comp hω)
  have hsum : (fun ω ↦ f ω (s n ω)) =
      fun ω ↦ ∑ x ∈ (s n).range, (s n ⁻¹' {x}).indicator (fun ω ↦ f ω x) ω := by
    funext ω
    rw [Finset.sum_eq_single (s n ω)
      (fun x _ hxt ↦ by rw [indicator_of_notMem]; simpa using Ne.symm hxt)
      (fun hmem ↦ (hmem ((s n).mem_range_self ω)).elim)]
    simp
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
    (hf x).indicator ((s n).measurableSet_fiber x)

/-- On a separable space `E`, two `StrongDual 𝕜 E`-valued maps agreeing `μ`-a.e. on every vector
`x : E` are `μ`-a.e. equal. -/
theorem ae_eq_of_forall_eval_ae_eq [SeparableSpace E]
    (hfg : ∀ x : E, (fun ω ↦ f ω x) =ᵐ[μ] (fun ω ↦ g ω x)) : f =ᵐ[μ] g := by
  filter_upwards [ae_all_iff.mpr fun n ↦ hfg (denseSeq E n)] with ω hω
  exact DFunLike.ext' <| (f ω).continuous.ext_on (denseRange_denseSeq E) (g ω).continuous
    (Set.eqOn_range.mpr (funext hω))

/-- Operator norm of `φ : StrongDual 𝕜 E` expressed as a countable supremum over a dense
sequence in `E`. -/
theorem opNorm_eq_iSup_denseSeq [SeparableSpace E] (φ : StrongDual 𝕜 E) :
    ‖φ‖ = ⨆ n : ℕ, ‖φ (denseSeq E n)‖ / ‖denseSeq E n‖ := by
  let d : ℕ → E := denseSeq E
  let r : ℕ → ℝ := fun n ↦ ‖φ (d n)‖ / ‖d n‖
  have hle : ∀ n, r n ≤ ‖φ‖ := fun n ↦
    div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (φ.le_opNorm (d n))
  have hbdd : BddAbove (range r) := ⟨‖φ‖, forall_mem_range.mpr hle⟩
  refine le_antisymm ?_ (ciSup_le hle)
  have hS_nn : 0 ≤ ⨆ n, r n := le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_ciSup hbdd 0)
  refine φ.opNorm_le_bound hS_nn fun x ↦ ?_
  by_contra! hlt
  have hx0 : 0 < ‖x‖ := by
    by_contra hx
    have hnx : ‖x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg x)
    have hφx : ‖φ x‖ = 0 := le_antisymm ((φ.le_opNorm x).trans (by simp [hnx])) (norm_nonneg _)
    simp [hnx, hφx] at hlt
  let U : Set E := {y : E | (⨆ n, r n) * ‖y‖ < ‖φ y‖ ∧ 0 < ‖y‖}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_norm.comp φ.continuous)).inter
      (isOpen_lt continuous_const continuous_norm)
  have hU_ne : U.Nonempty := ⟨x, hlt, hx0⟩
  obtain ⟨n, hy_lt, hy_pos⟩ := (denseRange_denseSeq E).exists_mem_open hU_open hU_ne
  have hdn : (⨆ k, r k) < r n := by
    dsimp only [r]
    rw [lt_div_iff₀ hy_pos]
    exact hy_lt
  exact (le_ciSup hbdd n).not_gt hdn

/-- On a separable space `E`, weak-$*$ measurability implies `AEStronglyMeasurable` of the
pointwise operator norm `ω ↦ ‖f ω‖`. -/
theorem IsWeakStarMeasurable.aestronglyMeasurable_norm [SeparableSpace E]
    (hf : IsWeakStarMeasurable μ f) : AEStronglyMeasurable (fun ω ↦ ‖f ω‖) μ := by
  let d : ℕ → E := denseSeq E
  let g : ℕ → α → ℝ := fun n ω ↦ ‖f ω (d n)‖ / ‖d n‖
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n ↦ by
    have hg_eq : g n = fun ω ↦ ‖f ω (d n)‖ * ‖d n‖⁻¹ := by
      funext ω; simp [g, div_eq_mul_inv]
    rw [hg_eq]
    exact (hf (d n)).norm.mul_const ‖d n‖⁻¹
  let g' : ℕ → α → ℝ := fun n ↦ (hg_meas n).mk (g n)
  have hg'_meas : Measurable fun ω ↦ ⨆ n, g' n ω :=
    Measurable.iSup fun n ↦ (hg_meas n).stronglyMeasurable_mk.measurable
  have hae : (fun ω ↦ ‖f ω‖) =ᵐ[μ] fun ω ↦ ⨆ n, g' n ω := by
    filter_upwards [ae_all_iff.mpr fun n ↦ (hg_meas n).ae_eq_mk] with ω hω
    rw [opNorm_eq_iSup_denseSeq (f ω)]
    exact iSup_congr fun n ↦ hω n
  exact hg'_meas.aestronglyMeasurable.congr hae.symm

end WeakStarMeasurable

/-! ### Weak-$*$ Bochner $L^q$ Spaces -/

section WeakStarBochnerLpDefs

variable {α 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace α]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Membership predicate for the weak-$*$ Bochner space $L^q_{w*}(\mu; E^*)$ (`VB^q(\mu, E^*)`):
`f : α → StrongDual 𝕜 E` is weak-$*$ measurable and `ω ↦ ‖f ω‖` belongs to $L^q(\mu)$. -/
def MemWeakStarBochnerLp (q : ℝ≥0∞) (μ : Measure α) (f : α → StrongDual 𝕜 E) : Prop :=
  IsWeakStarMeasurable μ f ∧ MemLp (fun ω ↦ ‖f ω‖) q μ

variable {q : ℝ≥0∞} {μ : Measure α} {f g : α → StrongDual 𝕜 E}

/-- Characterization of `MemWeakStarBochnerLp` by weak-$*$ measurability and `MemLp` norm. -/
@[grind =]
theorem memWeakStarBochnerLp_iff :
    MemWeakStarBochnerLp q μ f ↔
      IsWeakStarMeasurable μ f ∧ MemLp (fun ω ↦ ‖f ω‖) q μ := Iff.rfl

/-- Extract weak-$*$ measurability from `MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.isWeakStarMeasurable (hf : MemWeakStarBochnerLp q μ f) :
    IsWeakStarMeasurable μ f := hf.1

/-- Extract `MemLp` of the pointwise operator norm from `MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.memLp_norm (hf : MemWeakStarBochnerLp q μ f) :
    MemLp (fun ω ↦ ‖f ω‖) q μ := hf.2

/-- Extract `AEStronglyMeasurable` of the pointwise operator norm from `MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.aestronglyMeasurable_norm (hf : MemWeakStarBochnerLp q μ f) :
    AEStronglyMeasurable (fun ω ↦ ‖f ω‖) μ := hf.2.aestronglyMeasurable

/-- Extract finiteness of the $L^q$-seminorm of `ω ↦ ‖f ω‖` from `MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.eLpNorm_norm_lt_top (hf : MemWeakStarBochnerLp q μ f) :
    eLpNorm (fun ω ↦ ‖f ω‖) q μ < ∞ := hf.2.eLpNorm_lt_top

/-- `MemWeakStarBochnerLp` is invariant under `μ`-a.e. equality. -/
theorem MemWeakStarBochnerLp.congr (hf : MemWeakStarBochnerLp q μ f) (hfg : f =ᵐ[μ] g) :
    MemWeakStarBochnerLp q μ g :=
  ⟨hf.1.congr hfg, hf.2.ae_eq (hfg.mono fun _ h ↦ by rw [h])⟩

/-- The zero dual-valued map belongs to `MemWeakStarBochnerLp`. -/
@[simp]
theorem memWeakStarBochnerLp_zero (q : ℝ≥0∞) (μ : Measure α) :
    MemWeakStarBochnerLp q μ (0 : α → StrongDual 𝕜 E) :=
  ⟨isWeakStarMeasurable_zero μ, by simp⟩

/-- Constant dual-valued maps belong to `MemWeakStarBochnerLp` on any finite measure space. -/
theorem memWeakStarBochnerLp_const [IsFiniteMeasure μ] (q : ℝ≥0∞) (φ : StrongDual 𝕜 E) :
    MemWeakStarBochnerLp q μ (fun _ : α ↦ φ) :=
  ⟨fun _ ↦ aestronglyMeasurable_const, memLp_const ‖φ‖⟩

/-- Negation preserves `MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.neg (hf : MemWeakStarBochnerLp q μ f) :
    MemWeakStarBochnerLp q μ (-f) := ⟨hf.1.neg, by simpa using hf.2⟩

/-- Constant scalar multiplication preserves `MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.const_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [SMulCommClass 𝕜 𝕜' 𝕜] (hf : MemWeakStarBochnerLp q μ f) (c : 𝕜') :
    MemWeakStarBochnerLp q μ (c • f) :=
  ⟨hf.1.const_smul c, by simpa only [Pi.smul_apply, norm_smul] using hf.2.const_mul ‖c‖⟩

/-- Addition preserves `MemWeakStarBochnerLp` when `E` is separable. -/
theorem MemWeakStarBochnerLp.add [SeparableSpace E] (hf : MemWeakStarBochnerLp q μ f)
    (hg : MemWeakStarBochnerLp q μ g) : MemWeakStarBochnerLp q μ (f + g) := by
  have hwsm : IsWeakStarMeasurable μ (f + g) := hf.1.add hg.1
  refine ⟨hwsm, (hf.2.add hg.2).mono' hwsm.aestronglyMeasurable_norm ?_⟩
  filter_upwards with ω
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using norm_add_le (f ω) (g ω)

/-- Subtraction preserves `MemWeakStarBochnerLp` when `E` is separable. -/
theorem MemWeakStarBochnerLp.sub [SeparableSpace E] (hf : MemWeakStarBochnerLp q μ f)
    (hg : MemWeakStarBochnerLp q μ g) : MemWeakStarBochnerLp q μ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Every Bochner `MemLp` function taking values in `StrongDual 𝕜 E` belongs to
`MemWeakStarBochnerLp`. -/
theorem MemWeakStarBochnerLp.of_memLp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {f' : α → StrongDual 𝕜 E'} (hf : MemLp f' q μ) : MemWeakStarBochnerLp q μ f' :=
  ⟨fun x ↦ (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous.comp_aestronglyMeasurable
    hf.aestronglyMeasurable, hf.norm⟩

end WeakStarBochnerLpDefs

/-- Equivalence setoid of `μ`-almost-everywhere equality on weak-$*$ Bochner $L^q$ functions. -/
def weakStarBochnerSetoid (𝕜 E : Type*) {α : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace α] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (q : ℝ≥0∞) (μ : Measure α) :
    Setoid {f : α → StrongDual 𝕜 E // MemWeakStarBochnerLp q μ f} where
  r f g := f.val =ᵐ[μ] g.val
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The weak-$*$ Bochner space $L^q_{w*}(\mu; E^*)$ (`VB^q(\mu, E^*)`): equivalence classes
(modulo `μ`-almost-everywhere equality) of weak-$*$ measurable functions `f : α → StrongDual 𝕜 E`
whose pointwise norm `ω ↦ ‖f ω‖` belongs to $L^q(\mu)$. -/
structure WeakStarBochnerLp (𝕜 E : Type*) {α : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace α] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (q : ℝ≥0∞) (μ : Measure α) : Type _ where
  ofQuot ::
  /-- Underlying `μ`-a.e. equivalence class. -/
  toQuot : Quotient (weakStarBochnerSetoid 𝕜 E q μ)

namespace WeakStarBochnerLp

variable {α 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace α]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {q : ℝ≥0∞} {μ : Measure α}

/-- Canonical coercion of a weak-$*$ Bochner $L^q$ class to its chosen representative function
`α → StrongDual 𝕜 E`. -/
noncomputable instance instCoeFun :
    CoeFun (WeakStarBochnerLp 𝕜 E q μ) (fun _ ↦ α → StrongDual 𝕜 E) where
  coe f := (Quotient.out f.toQuot).val

/-- Construct an element of `WeakStarBochnerLp 𝕜 E q μ` from a representative function
`f : α → StrongDual 𝕜 E` and a proof `hf : MemWeakStarBochnerLp q μ f`. -/
def mk (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    WeakStarBochnerLp 𝕜 E q μ :=
  ⟨Quotient.mk (weakStarBochnerSetoid 𝕜 E q μ) ⟨f, hf⟩⟩

/-- The chosen representative of `WeakStarBochnerLp.mk f hf` equals `f` `μ`-a.e. -/
theorem coeFn_mk (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    ⇑(mk f hf) =ᵐ[μ] f := Quotient.exact (Quotient.out_eq (mk f hf).toQuot)

/-- The representative of `f : WeakStarBochnerLp 𝕜 E q μ` satisfies `MemWeakStarBochnerLp`. -/
theorem memWeakStarBochnerLp (f : WeakStarBochnerLp 𝕜 E q μ) :
    MemWeakStarBochnerLp q μ f := (Quotient.out f.toQuot).property

/-- The representative of `f : WeakStarBochnerLp 𝕜 E q μ` is weak-$*$ measurable. -/
theorem isWeakStarMeasurable (f : WeakStarBochnerLp 𝕜 E q μ) :
    IsWeakStarMeasurable μ f := f.memWeakStarBochnerLp.1

/-- The pointwise operator norm of `f : WeakStarBochnerLp 𝕜 E q μ` lies in `MemLp q μ`. -/
theorem memLp_norm (f : WeakStarBochnerLp 𝕜 E q μ) :
    MemLp (fun ω ↦ ‖f ω‖) q μ := f.memWeakStarBochnerLp.2

/-- The pointwise operator norm of `f : WeakStarBochnerLp 𝕜 E q μ` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_norm (f : WeakStarBochnerLp 𝕜 E q μ) :
    AEStronglyMeasurable (fun ω ↦ ‖f ω‖) μ := f.memWeakStarBochnerLp.aestronglyMeasurable_norm

/-- The $L^q$-seminorm of `ω ↦ ‖f ω‖` is strictly finite. -/
theorem eLpNorm_norm_lt_top (f : WeakStarBochnerLp 𝕜 E q μ) :
    eLpNorm (fun ω ↦ ‖f ω‖) q μ < ∞ := f.memWeakStarBochnerLp.eLpNorm_norm_lt_top

/-- The $L^q$-seminorm of `ω ↦ ‖f ω‖` is not `∞`. -/
theorem eLpNorm_norm_ne_top (f : WeakStarBochnerLp 𝕜 E q μ) :
    eLpNorm (fun ω ↦ ‖f ω‖) q μ ≠ ∞ := f.eLpNorm_norm_lt_top.ne

/-- Two elements of `WeakStarBochnerLp` with `μ`-a.e. equal representatives are equal. -/
@[ext]
theorem ext {f g : WeakStarBochnerLp 𝕜 E q μ} (h : ⇑f =ᵐ[μ] ⇑g) : f = g := by
  rcases f with ⟨fq⟩; rcases g with ⟨gq⟩; congr 1
  rw [← Quotient.out_eq fq, ← Quotient.out_eq gq]; exact Quotient.sound h

/-- Re-wrapping the coerced representative of `f` recovers `f`. -/
@[simp]
theorem mk_coeFn (f : WeakStarBochnerLp 𝕜 E q μ) :
    mk f f.memWeakStarBochnerLp = f := ext (coeFn_mk f f.memWeakStarBochnerLp)

/-- Equality of `WeakStarBochnerLp.mk` values corresponds to `μ`-a.e. equality. -/
@[simp]
theorem mk_eq_mk_iff {f g : α → StrongDual 𝕜 E} {hf : MemWeakStarBochnerLp q μ f}
    {hg : MemWeakStarBochnerLp q μ g} : mk f hf = mk g hg ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ (coeFn_mk f hf).symm.trans ((show ⇑(mk f hf) = ⇑(mk g hg) by rw [h]) ▸ coeFn_mk g hg),
   fun h ↦ ext ((coeFn_mk f hf).trans (h.trans (coeFn_mk g hg).symm))⟩

/-- On a separable space `E`, two elements of `WeakStarBochnerLp 𝕜 E q μ` agree whenever their
scalar pairings agree `μ`-a.e. for every `x : E`. -/
theorem ext_weakStar [SeparableSpace E] {f g : WeakStarBochnerLp 𝕜 E q μ}
    (h : ∀ x : E, (fun ω ↦ f ω x) =ᵐ[μ] (fun ω ↦ g ω x)) : f = g :=
  ext (ae_eq_of_forall_eval_ae_eq h)

/-- Zero element of `WeakStarBochnerLp 𝕜 E q μ`, represented by the zero function. -/
noncomputable instance instZero : Zero (WeakStarBochnerLp 𝕜 E q μ) where
  zero := mk 0 (memWeakStarBochnerLp_zero q μ)

/-- `WeakStarBochnerLp.mk` of the zero function is `0`. -/
@[simp]
theorem mk_zero : mk (0 : α → StrongDual 𝕜 E) (memWeakStarBochnerLp_zero q μ) = 0 := rfl

/-- The representative of `0 : WeakStarBochnerLp 𝕜 E q μ` vanishes `μ`-a.e. -/
theorem coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0 :=
  coeFn_mk 0 (memWeakStarBochnerLp_zero q μ)

/-- Pointwise negation on `WeakStarBochnerLp 𝕜 E q μ`. -/
noncomputable instance instNeg : Neg (WeakStarBochnerLp 𝕜 E q μ) where
  neg f := mk (-f) f.memWeakStarBochnerLp.neg

/-- Negation commutes with `WeakStarBochnerLp.mk`. -/
@[simp]
theorem mk_neg (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    -mk f hf = mk (-f) hf.neg :=
  ext ((coeFn_mk _ _).trans ((coeFn_mk f hf).neg.trans (coeFn_mk (-f) hf.neg).symm))

/-- Pointwise `μ`-a.e. representative of `-f`. -/
theorem coeFn_neg (f : WeakStarBochnerLp 𝕜 E q μ) : ⇑(-f) =ᵐ[μ] -⇑f :=
  coeFn_mk (-⇑f) f.memWeakStarBochnerLp.neg

/-- Pointwise addition on `WeakStarBochnerLp 𝕜 E q μ` for separable `E`. -/
noncomputable instance instAdd [SeparableSpace E] : Add (WeakStarBochnerLp 𝕜 E q μ) where
  add f g := mk (⇑f + ⇑g) (f.memWeakStarBochnerLp.add g.memWeakStarBochnerLp)

/-- Addition commutes with `WeakStarBochnerLp.mk`. -/
@[simp]
theorem mk_add [SeparableSpace E] (f g : α → StrongDual 𝕜 E)
    (hf : MemWeakStarBochnerLp q μ f) (hg : MemWeakStarBochnerLp q μ g) :
    mk f hf + mk g hg = mk (f + g) (hf.add hg) :=
  ext ((coeFn_mk _ _).trans (((coeFn_mk f hf).add (coeFn_mk g hg)).trans
    (coeFn_mk (f + g) (hf.add hg)).symm))

/-- Pointwise `μ`-a.e. representative of `f + g`. -/
theorem coeFn_add [SeparableSpace E] (f g : WeakStarBochnerLp 𝕜 E q μ) :
    ⇑(f + g) =ᵐ[μ] ⇑f + ⇑g :=
  coeFn_mk (⇑f + ⇑g) (f.memWeakStarBochnerLp.add g.memWeakStarBochnerLp)

/-- Pointwise scalar multiplication on `WeakStarBochnerLp 𝕜 E q μ`. -/
noncomputable instance instSMul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [SMulCommClass 𝕜 𝕜' 𝕜] : SMul 𝕜' (WeakStarBochnerLp 𝕜 E q μ) where
  smul c f := mk (c • ⇑f) (f.memWeakStarBochnerLp.const_smul c)

/-- Scalar multiplication commutes with `WeakStarBochnerLp.mk`. -/
@[simp]
theorem mk_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] [SMulCommClass 𝕜 𝕜' 𝕜]
    (c : 𝕜') (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    c • mk f hf = mk (c • f) (hf.const_smul c) :=
  ext ((coeFn_mk _ _).trans (((coeFn_mk f hf).const_smul c).trans
    (coeFn_mk (c • f) (hf.const_smul c)).symm))

/-- Pointwise `μ`-a.e. representative of `c • f`. -/
theorem coeFn_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] [SMulCommClass 𝕜 𝕜' 𝕜]
    (c : 𝕜') (f : WeakStarBochnerLp 𝕜 E q μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  coeFn_mk (c • ⇑f) (f.memWeakStarBochnerLp.const_smul c)

/-- Additive commutative group structure on `WeakStarBochnerLp 𝕜 E q μ` for separable `E`. -/
noncomputable instance instAddCommGroup [SeparableSpace E] :
    AddCommGroup (WeakStarBochnerLp 𝕜 E q μ) where
  add_assoc f g h := ext <| by
    filter_upwards [coeFn_add (f + g) h, coeFn_add f g, coeFn_add f (g + h), coeFn_add g h]
      with ω h1 h2 h3 h4
    simp only [Pi.add_apply] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4, add_assoc]
  zero_add f := ext <| by
    filter_upwards [coeFn_add 0 f, (coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0)]
      with ω h1 h0; simp [h1, h0]
  add_zero f := ext <| by
    filter_upwards [coeFn_add f 0, (coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0)]
      with ω h1 h0; simp [h1, h0]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := ext <| by
    filter_upwards [coeFn_add (-f) f, coeFn_neg f,
      (coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0)] with ω h1 h2 h0; simp [h1, h2, h0]
  add_comm f g := ext <| by
    filter_upwards [coeFn_add f g, coeFn_add g f] with ω h1 h2
    simp only [Pi.add_apply] at h1 h2 ⊢; rw [h1, h2, add_comm]

/-- Pointwise `μ`-a.e. representative of `f - g`. -/
theorem coeFn_sub [SeparableSpace E] (f g : WeakStarBochnerLp 𝕜 E q μ) :
    ⇑(f - g) =ᵐ[μ] ⇑f - ⇑g := by
  rw [sub_eq_add_neg]; filter_upwards [coeFn_add f (-g), coeFn_neg g] with ω h1 h2
  simp [h1, h2, sub_eq_add_neg]

/-- Real-valued $L^q$ norm `‖f‖ = (eLpNorm (fun ω ↦ ‖f ω‖) q μ).toReal` on
`WeakStarBochnerLp 𝕜 E q μ`. -/
noncomputable instance instNorm : Norm (WeakStarBochnerLp 𝕜 E q μ) where
  norm f := ENNReal.toReal (eLpNorm (fun ω ↦ ‖f ω‖) q μ)

/-- Nonnegative real-valued $L^q$ norm on `WeakStarBochnerLp 𝕜 E q μ`. -/
noncomputable instance instNNNorm : NNNorm (WeakStarBochnerLp 𝕜 E q μ) where
  nnNorm f := ⟨‖f‖, ENNReal.toReal_nonneg⟩

/-- Metric distance `dist f g = ‖-f + g‖` on `WeakStarBochnerLp 𝕜 E q μ` for separable `E`. -/
noncomputable instance instDist [SeparableSpace E] : Dist (WeakStarBochnerLp 𝕜 E q μ) where
  dist f g := ‖-f + g‖

/-- Extended metric distance `edist f g = eLpNorm (fun ω ↦ ‖(-f + g) ω‖) q μ` on
`WeakStarBochnerLp 𝕜 E q μ` for separable `E`. -/
noncomputable instance instEDist [SeparableSpace E] : EDist (WeakStarBochnerLp 𝕜 E q μ) where
  edist f g := eLpNorm (fun ω ↦ ‖(-f + g) ω‖) q μ

/-- Definitional formula for the norm on `WeakStarBochnerLp`. -/
theorem norm_def (f : WeakStarBochnerLp 𝕜 E q μ) :
    ‖f‖ = (eLpNorm (fun ω ↦ ‖f ω‖) q μ).toReal := rfl

/-- Definitional formula for the `NNReal` norm on `WeakStarBochnerLp`. -/
theorem nnnorm_def (f : WeakStarBochnerLp 𝕜 E q μ) :
    ‖f‖₊ = (eLpNorm (fun ω ↦ ‖f ω‖) q μ).toNNReal := rfl

/-- Coercion from `‖f‖₊` to `‖f‖` on `WeakStarBochnerLp`. -/
@[simp, norm_cast]
theorem coe_nnNorm (f : WeakStarBochnerLp 𝕜 E q μ) : (‖f‖₊ : ℝ) = ‖f‖ := rfl

/-- Definitional formula for the extended norm on `WeakStarBochnerLp`. -/
theorem enorm_def (f : WeakStarBochnerLp 𝕜 E q μ) :
    ‖f‖ₑ = eLpNorm (fun ω ↦ ‖f ω‖) q μ := ENNReal.coe_toNNReal f.eLpNorm_norm_ne_top

/-- Norm of `WeakStarBochnerLp.mk f hf`. -/
@[simp]
theorem norm_mk (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    ‖mk f hf‖ = (eLpNorm (fun ω ↦ ‖f ω‖) q μ).toReal := by
  rw [norm_def, eLpNorm_congr_ae ((coeFn_mk f hf).mono fun ω h ↦ by rw [h])]

/-- `NNReal` norm of `WeakStarBochnerLp.mk f hf`. -/
@[simp]
theorem nnnorm_mk (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    ‖mk f hf‖₊ = (eLpNorm (fun ω ↦ ‖f ω‖) q μ).toNNReal := NNReal.eq <| norm_mk f hf

/-- Extended norm of `WeakStarBochnerLp.mk f hf`. -/
@[simp]
theorem enorm_mk (f : α → StrongDual 𝕜 E) (hf : MemWeakStarBochnerLp q μ f) :
    ‖mk f hf‖ₑ = eLpNorm (fun ω ↦ ‖f ω‖) q μ := by
  rw [enorm_def, eLpNorm_congr_ae ((coeFn_mk f hf).mono fun ω h ↦ by rw [h])]

/-- The `NNReal` norm of `0 : WeakStarBochnerLp 𝕜 E q μ` is `0`. -/
@[simp]
theorem nnnorm_zero : ‖(0 : WeakStarBochnerLp 𝕜 E q μ)‖₊ = 0 := by
  rw [nnnorm_def, eLpNorm_congr_ae ((coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0).mono
    fun ω h ↦ show ‖(0 : WeakStarBochnerLp 𝕜 E q μ) ω‖ = ‖(0 : StrongDual 𝕜 E)‖ from by
      rw [h]; rfl)]; simp

/-- The norm of `0 : WeakStarBochnerLp 𝕜 E q μ` is `0`. -/
@[simp]
theorem norm_zero : ‖(0 : WeakStarBochnerLp 𝕜 E q μ)‖ = 0 := congrArg NNReal.toReal nnnorm_zero

/-- Negation preserves the `NNReal` norm on `WeakStarBochnerLp`. -/
@[simp]
theorem nnnorm_neg (f : WeakStarBochnerLp 𝕜 E q μ) : ‖-f‖₊ = ‖f‖₊ := by
  rw [nnnorm_def, nnnorm_def, eLpNorm_congr_ae ((coeFn_neg f).mono fun ω h ↦
    show ‖(-f) ω‖ = ‖f ω‖ from by rw [h, Pi.neg_apply, norm_neg])]

/-- Negation preserves the norm on `WeakStarBochnerLp`. -/
@[simp]
theorem norm_neg (f : WeakStarBochnerLp 𝕜 E q μ) : ‖-f‖ = ‖f‖ :=
  congrArg NNReal.toReal (nnnorm_neg f)

/-- An element of `WeakStarBochnerLp` is `0` if and only if its representative vanishes `μ`-a.e. -/
theorem eq_zero_iff_ae_eq_zero {f : WeakStarBochnerLp 𝕜 E q μ} : f = 0 ↔ ⇑f =ᵐ[μ] 0 :=
  ⟨fun h ↦ h ▸ coeFn_zero, fun h ↦ ext (h.trans coeFn_zero.symm)⟩

/-- For `0 < q`, `‖f‖₊ = 0` characterizes `f = 0` in `WeakStarBochnerLp`. -/
theorem nnnorm_eq_zero_iff {f : WeakStarBochnerLp 𝕜 E q μ} (hq : 0 < q) :
    ‖f‖₊ = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf]⟩
  simp_rw [nnnorm_def, ENNReal.toNNReal_eq_zero_iff, f.eLpNorm_norm_ne_top, or_false] at hf
  rw [eLpNorm_eq_zero_iff hq.ne'] at hf
  refine eq_zero_iff_ae_eq_zero.mpr (hf.mono fun ω hω ↦ ContinuousLinearMap.ext fun x ↦ ?_)
  have h0 : ‖f ω‖ = 0 := hω
  exact norm_eq_zero.mp (le_antisymm ((f ω).le_opNorm x |>.trans (by rw [h0, zero_mul]))
    (norm_nonneg _))

/-- For `0 < q`, `‖f‖ = 0` characterizes `f = 0` in `WeakStarBochnerLp`. -/
theorem norm_eq_zero_iff {f : WeakStarBochnerLp 𝕜 E q μ} (hq : 0 < q) :
    ‖f‖ = 0 ↔ f = 0 := NNReal.coe_eq_zero.trans (nnnorm_eq_zero_iff hq)

/-- Monotonicity of the `WeakStarBochnerLp` norm under pointwise `μ`-a.e. norm domination. -/
theorem norm_le_norm_of_ae_le {f g : WeakStarBochnerLp 𝕜 E q μ}
    (h : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ‖g ω‖) : ‖f‖ ≤ ‖g‖ := by
  rw [norm_def, norm_def]
  exact ENNReal.toReal_mono g.eLpNorm_norm_ne_top (eLpNorm_mono_ae f.aestronglyMeasurable_norm
    (h.mono fun ω hω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hω))

/-- Congruence of the `WeakStarBochnerLp` norm under pointwise `μ`-a.e. norm equality. -/
theorem norm_congr_ae {f g : WeakStarBochnerLp 𝕜 E q μ} (h : ∀ᵐ ω ∂μ, ‖f ω‖ = ‖g ω‖) :
    ‖f‖ = ‖g‖ :=
  le_antisymm (norm_le_norm_of_ae_le (h.mono fun _ hω ↦ hω.le))
    (norm_le_norm_of_ae_le (h.mono fun _ hω ↦ hω.symm.le))

/-- Compatibility between `edist` and `dist` on `WeakStarBochnerLp`. -/
protected theorem edist_dist [SeparableSpace E] (f g : WeakStarBochnerLp 𝕜 E q μ) :
    edist f g = ENNReal.ofReal (dist f g) := by
  change eLpNorm (fun ω ↦ ‖(-f + g) ω‖) q μ =
    ENNReal.ofReal (ENNReal.toReal (eLpNorm (fun ω ↦ ‖(-f + g) ω‖) q μ))
  rw [ENNReal.ofReal_toReal (-f + g).eLpNorm_norm_ne_top]

/-- Normed additive commutative group structure on `WeakStarBochnerLp 𝕜 E q μ` for separable `E`
and `1 ≤ q`. -/
noncomputable instance instNormedAddCommGroup [SeparableSpace E] [hq : Fact (1 ≤ q)] :
    NormedAddCommGroup (WeakStarBochnerLp 𝕜 E q μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : WeakStarBochnerLp 𝕜 E q μ → ℝ)
        map_zero' := norm_zero
        neg' := norm_neg
        add_le' := fun f g ↦ by
          have hle : eLpNorm (fun ω ↦ ‖(f + g) ω‖) q μ ≤
              eLpNorm (fun ω ↦ ‖f ω‖) q μ + eLpNorm (fun ω ↦ ‖g ω‖) q μ := by
            have h1 : eLpNorm (fun ω ↦ ‖(f + g) ω‖) q μ = eLpNorm (fun ω ↦ ‖f ω + g ω‖) q μ :=
              eLpNorm_congr_ae ((coeFn_add f g).mono fun ω hω ↦ by simp [hω])
            have h2 : eLpNorm (fun ω ↦ ‖f ω + g ω‖) q μ ≤ eLpNorm (fun ω ↦ ‖f ω‖ + ‖g ω‖) q μ :=
              eLpNorm_mono_ae ((f + g).aestronglyMeasurable_norm.congr
                ((coeFn_add f g).mono fun ω hω ↦ by simp [hω])) (ae_of_all _ fun ω ↦ by
                  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
                    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
                    norm_add_le (f ω) (g ω))
            exact h1.trans_le (h2.trans (eLpNorm_add_le hq.out))
          rw [norm_def, norm_def, norm_def,
            ← ENNReal.toReal_add f.eLpNorm_norm_ne_top g.eLpNorm_norm_ne_top]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨f.eLpNorm_norm_ne_top, g.eLpNorm_norm_ne_top⟩) hle
        eq_zero_of_map_eq_zero' := fun _ h ↦
          (norm_eq_zero_iff (zero_lt_one.trans_le hq.out)).mp h } with
    edist := edist
    edist_dist := WeakStarBochnerLp.edist_dist }

/-- Module structure on `WeakStarBochnerLp 𝕜 E q μ` over any normed field `𝕜'` acting continuously
and commutatively on `𝕜`. -/
noncomputable instance instModule {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [SMulCommClass 𝕜 𝕜' 𝕜] [SeparableSpace E] :
    Module 𝕜' (WeakStarBochnerLp 𝕜 E q μ) where
  one_smul f := ext <| by filter_upwards [coeFn_smul (1 : 𝕜') f] with ω hω; simp [hω]
  mul_smul c₁ c₂ f := ext <| by
    filter_upwards [coeFn_smul (c₁ * c₂) f, coeFn_smul c₁ (c₂ • f), coeFn_smul c₂ f]
      with ω h1 h2 h3; simp [h1, h2, h3, mul_smul]
  smul_zero c := ext <| by
    filter_upwards [coeFn_smul c (0 : WeakStarBochnerLp 𝕜 E q μ),
      (coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0)] with ω h1 h0; simp [h1, h0]
  smul_add c f g := ext <| by
    filter_upwards [coeFn_smul c (f + g), coeFn_add f g, coeFn_add (c • f) (c • g),
      coeFn_smul c f, coeFn_smul c g] with ω h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5, smul_add]
  add_smul c₁ c₂ f := ext <| by
    filter_upwards [coeFn_smul (c₁ + c₂) f, coeFn_add (c₁ • f) (c₂ • f),
      coeFn_smul c₁ f, coeFn_smul c₂ f] with ω h1 h2 h3 h4; simp [h1, h2, h3, h4, add_smul]
  zero_smul f := ext <| by
    filter_upwards [coeFn_smul (0 : 𝕜') f,
      (coeFn_zero : ⇑(0 : WeakStarBochnerLp 𝕜 E q μ) =ᵐ[μ] 0)] with ω h1 h0; simp [h1, h0]

/-- Commuting scalar actions on `WeakStarBochnerLp 𝕜 E q μ` inherited from `StrongDual 𝕜 E`. -/
instance instSMulCommClass {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ 𝕜] [NormedSpace 𝕜₂ 𝕜] [SMulCommClass 𝕜 𝕜₁ 𝕜] [SMulCommClass 𝕜 𝕜₂ 𝕜]
    [SMulCommClass 𝕜₁ 𝕜₂ (StrongDual 𝕜 E)] :
    SMulCommClass 𝕜₁ 𝕜₂ (WeakStarBochnerLp 𝕜 E q μ) where
  smul_comm c₁ c₂ f := ext <| by
    filter_upwards [coeFn_smul c₁ (c₂ • f), coeFn_smul c₂ f, coeFn_smul c₂ (c₁ • f),
      coeFn_smul c₁ f] with ω h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply]; exact smul_comm c₁ c₂ (f ω)

/-- Scalar tower compatibility on `WeakStarBochnerLp 𝕜 E q μ` inherited from `StrongDual 𝕜 E`. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ 𝕜] [NormedSpace 𝕜₂ 𝕜] [SMulCommClass 𝕜 𝕜₁ 𝕜] [SMulCommClass 𝕜 𝕜₂ 𝕜]
    [SMul 𝕜₁ 𝕜₂] [IsScalarTower 𝕜₁ 𝕜₂ (StrongDual 𝕜 E)] :
    IsScalarTower 𝕜₁ 𝕜₂ (WeakStarBochnerLp 𝕜 E q μ) where
  smul_assoc c₁ c₂ f := ext <| by
    filter_upwards [coeFn_smul (c₁ • c₂) f, coeFn_smul c₁ (c₂ • f), coeFn_smul c₂ f]
      with ω h1 h2 h3; simp only [h1, h2, h3, Pi.smul_apply]; exact smul_assoc c₁ c₂ (f ω)

/-- Bounded scalar multiplication `‖c • f‖ ≤ ‖c‖ * ‖f‖` on `WeakStarBochnerLp 𝕜 E q μ` for
separable `E` and `1 ≤ q`. -/
noncomputable instance instIsBoundedSMul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [SMulCommClass 𝕜 𝕜' 𝕜] [SeparableSpace E] [Fact (1 ≤ q)] :
    IsBoundedSMul 𝕜' (WeakStarBochnerLp 𝕜 E q μ) :=
  IsBoundedSMul.of_norm_smul_le fun c f ↦ by
    rw [norm_def, norm_def, show eLpNorm (fun ω ↦ ‖(c • f) ω‖) q μ =
        eLpNorm (‖c‖ • fun ω ↦ ‖f ω‖) q μ from
      eLpNorm_congr_ae ((coeFn_smul c f).mono fun ω hω ↦ by simp [hω, norm_smul])]
    have hle : eLpNorm (‖c‖ • fun ω ↦ ‖f ω‖) q μ ≤ ‖c‖ₑ * eLpNorm (fun ω ↦ ‖f ω‖) q μ := by
      simpa only [eNorm_norm] using eLpNorm_const_smul_le (c := ‖c‖) (f := fun ω ↦ ‖f ω‖) (p := q)
    calc (eLpNorm (‖c‖ • fun ω ↦ ‖f ω‖) q μ).toReal
        ≤ (‖c‖ₑ * eLpNorm (fun ω ↦ ‖f ω‖) q μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top f.eLpNorm_norm_ne_top) hle
      _ = ‖c‖ * (eLpNorm (fun ω ↦ ‖f ω‖) q μ).toReal := by
          rw [ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal, _root_.coe_nnNorm]

/-- Normed `𝕜'`-vector space structure on `WeakStarBochnerLp 𝕜 E q μ` for separable `E` and
`1 ≤ q`. -/
noncomputable instance instNormedSpace {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [SMulCommClass 𝕜 𝕜' 𝕜] [SeparableSpace E] [Fact (1 ≤ q)] :
    NormedSpace 𝕜' (WeakStarBochnerLp 𝕜 E q μ) where
  norm_smul_le c f := norm_smul_le c f

/-- For `0 < q < ∞`, the function `ω ↦ ‖f ω‖ ^ q.toReal` is `μ`-integrable for every
`f : WeakStarBochnerLp 𝕜 E q μ`. -/
theorem integrable_norm_rpow (hq0 : q ≠ 0) (hq : q ≠ ∞) (f : WeakStarBochnerLp 𝕜 E q μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ q.toReal) μ :=
  (f.memLp_norm.integrable_norm_rpow hq0 hq).congr (ae_of_all _ fun ω ↦ by simp)

/-- For `0 < q < ∞`, `∫ ω, ‖f ω‖ ^ q.toReal ∂μ = ‖f‖ ^ q.toReal`. -/
theorem integral_norm_rpow_eq_norm_rpow (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (f : WeakStarBochnerLp 𝕜 E q μ) :
    ∫ ω, ‖f ω‖ ^ q.toReal ∂μ = ‖f‖ ^ q.toReal := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have h_nn : 0 ≤ ∫ ω, ‖f ω‖ ^ q.toReal ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnorm : ‖f‖ = (∫ ω, ‖f ω‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
    rw [norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hq0 hq f.aestronglyMeasurable_norm]; simp
  rw [hnorm, one_div, ← Real.rpow_mul h_nn, inv_mul_cancel₀ hr.ne', Real.rpow_one]

/-- For `0 < q < ∞`, `‖f‖ ^ q.toReal = ∫ ω, ‖f ω‖ ^ q.toReal ∂μ`. -/
theorem norm_rpow_eq_integral_norm_rpow (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (f : WeakStarBochnerLp 𝕜 E q μ) :
    ‖f‖ ^ q.toReal = ∫ ω, ‖f ω‖ ^ q.toReal ∂μ :=
  (integral_norm_rpow_eq_norm_rpow hq0 hq f).symm

/-- For `q = 2`, `∫ ω, ‖f ω‖ ^ 2 ∂μ = ‖f‖ ^ 2`. -/
theorem integral_norm_sq_eq_norm_sq (f : WeakStarBochnerLp 𝕜 E 2 μ) :
    ∫ ω, ‖f ω‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f

/-- For `q = 2`, `‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ`. -/
theorem norm_sq_eq_integral_norm_sq (f : WeakStarBochnerLp 𝕜 E 2 μ) :
    ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
  (integral_norm_sq_eq_norm_sq f).symm

end WeakStarBochnerLp

/-! ### `[Nontrivial]` Separable-Submodule Witness -/

/-- `[Nontrivial]` witness for `MeasureTheory.Lp.exists_separable_closed_submodule_mem` for
arbitrary `1 ≤ p`: a `1`-dimensional separable submodule `Y` of `Lp (lp (fun _ : ℕ ↦ ℂ) 2) p μ`
on the probability space `(Icc 0 1, volume)` embeds isometrically via `Lp S p μ` for a closed
separable submodule `S`. -/
theorem Lp.exists_separable_closed_submodule_mem_witness {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let E := lp (fun _ : ℕ ↦ ℂ) 2
    let y₀ : Lp E p μ :=
      indicatorConstLp p MeasurableSet.univ (by simp [μ])
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
    let Y : Submodule ℂ (Lp E p μ) := Submodule.span ℂ {y₀}
    IsProbabilityMeasure μ ∧ y₀ ≠ 0 ∧ SeparableSpace Y ∧
      ∃ S : Submodule ℂ E, IsClosed (S : Set E) ∧ SeparableSpace S ∧
        ∃ z : Lp S p μ, S.subtypeL.compLpL p μ z = y₀ ∧ ‖z‖ = 1 := by
  intro μ E y₀ Y
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hy₀_norm : ‖y₀‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
      eLpNorm_indicator_eq_eLpNorm_restrict MeasurableSet.univ.nullMeasurableSet,
      Measure.restrict_univ, eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ),
      hprob.measure_univ, ENNReal.one_rpow, mul_one, toReal_eNorm,
      lp.norm_single (by norm_num), norm_one]
  have hY_sep : SeparableSpace Y :=
    ((Set.countable_singleton y₀).isSeparable.span (R := ℂ)).separableSpace
  obtain ⟨S, hS_closed, hS_sep, hS_mem⟩ :=
    Lp.exists_separable_closed_submodule_mem (𝕜 := ℂ) Y
  obtain ⟨z, hz⟩ := hS_mem y₀ (Submodule.subset_span (Set.mem_singleton y₀))
  have hz_norm : ‖z‖ = 1 := by rw [← Lp.norm_subtypeL_compLpL S z, hz, hy₀_norm]
  exact ⟨hprob, fun h ↦ by simp [h] at hy₀_norm, hY_sep, S, hS_closed, hS_sep, z, hz, hz_norm⟩

end MeasureTheory

end
