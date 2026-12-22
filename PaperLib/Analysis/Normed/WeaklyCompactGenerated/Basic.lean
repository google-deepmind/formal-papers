module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Weakly Compactly Generated Normed Spaces

A seminormed space `X` over a nontrivially normed field `𝕜` is *weakly compactly generated* (WCG)
if it admits a weakly compact subset `W ⊆ X` whose `𝕜`-linear span is norm-dense in `X`
(`PaperLib.NormedSpace.IsWeaklyCompactlyGenerated`). Weakly compactly generated Banach spaces unify
separable spaces and reflexive spaces into a class stable under continuous linear operators with
dense range, quotients, and finite products, while remaining broad enough to include non-separable,
non-reflexive spaces such as `c₀(Γ)` on uncountable discrete index sets `Γ`.

## Main declarations

* `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated`: predicate stating existence of a weakly
  compact subset whose linear span has topological closure `⊤`, with characterization lemmas
  `PaperLib.NormedSpace.isWeaklyCompactlyGenerated_iff` and
  `PaperLib.NormedSpace.isWeaklyCompactlyGenerated_iff_dense_span`.
* `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.of_denseRange`,
  `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.of_surjective`,
  `PaperLib.ContinuousLinearEquiv.isWeaklyCompactlyGenerated_iff`,
  `PaperLib.LinearIsometryEquiv.isWeaklyCompactlyGenerated_iff`,
  `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.quotient`, and
  `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.prod`: permanence under continuous linear maps
  with dense range, continuous linear equivalences, quotients, and binary products.
* `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.of_separableSpace` and
  `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.of_finiteDimensional`: separable seminormed
  spaces (and finite-dimensional normed spaces over `ℝ` or `ℂ`) are WCG.
* `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.of_surjective_inclusionInDoubleDual` and
  `PaperLib.ContinuousLinearMap.IsWeaklyCompact.isWeaklyCompactlyGenerated_of_denseRange`:
  reflexive spaces and targets of weakly compact operators with dense range are WCG.
* `PaperLib.IsCompactOperator.isSeparable_range`,
  `PaperLib.IsCompactOperator.separableSpace_range`, and
  `PaperLib.IsCompactOperator.separableSpace_topologicalClosure_range`: the range (and closed
  range) of any compact operator between seminormed spaces is separable.
* `PaperLib.ZeroAtInftyContinuousMap.isWeaklyCompactlyGenerated`,
  `PaperLib.ZeroAtInftyContinuousMap.not_separableSpace_of_uncountable`, and
  `PaperLib.ZeroAtInftyContinuousMap.separableSpace_iff_countable`: `C₀(Γ, 𝕜)` on any discrete
  index set `Γ` is WCG, and is separable precisely when `Γ` is countable.
* `PaperLib.lp.isCompact_of_isCompact_toWeakSpace_one`,
  `PaperLib.lp.isCompact_toWeakSpace_iff_one`, `PaperLib.lp.not_separableSpace_of_uncountable`,
  `PaperLib.lp.separableSpace_iff_countable`,
  `PaperLib.lp.not_isWeaklyCompactlyGenerated_one_of_uncountable`,
  `PaperLib.lp.isWeaklyCompactlyGenerated_one_iff_countable`, and
  `PaperLib.lp.isWeaklyCompactlyGenerated_of_one_lt`: in `ℓ¹(Γ, 𝕜)` weak compactness coincides with
  norm compactness via Šmulian's theorem and Schur's property, so `ℓ¹(Γ, 𝕜)` fails to be WCG for
  uncountable `Γ`, whereas `ℓᵖ(Γ, 𝕜)` is WCG for all `1 < p < ∞` and separable iff `Γ` is
  countable for `1 ≤ p < ∞`.
* `PaperLib.ZeroAtInftyContinuousMap.isWeaklyCompactlyGenerated_not_separableSpace`,
  `PaperLib.NormedSpace.exists_isWeaklyCompactlyGenerated_not_separableSpace`, and
  `PaperLib.lp.not_isWeaklyCompactlyGenerated_one_Iio_omega_one`: concrete non-vacuity and
  separation witnesses on `Set.Iio (Ordinal.omega 1 : Ordinal.{0})`.

## References

* Max Arnott, Niels Jakob Laustsen, *Kernels of Bounded Operators on the Classical Transfinite
  Banach Sequence Spaces*, arXiv:2503.12940 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped ENNReal ZeroAtInfty

namespace PaperLib

/-! ### Definition and permanence properties -/

namespace NormedSpace

section Defs

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A seminormed space `X` over `𝕜` is *weakly compactly generated* (WCG) if there exists a subset
`W ⊆ X` that is compact in `WeakSpace 𝕜 X` and whose `𝕜`-linear span is norm-dense in `X`. -/
def IsWeaklyCompactlyGenerated : Prop :=
  ∃ W : Set X, IsCompact (toWeakSpace 𝕜 X '' W) ∧ (Submodule.span 𝕜 W).topologicalClosure = ⊤

end Defs

section Permanence

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

@[grind =]
theorem isWeaklyCompactlyGenerated_iff :
    IsWeaklyCompactlyGenerated 𝕜 X ↔
      ∃ W : Set X, IsCompact (toWeakSpace 𝕜 X '' W) ∧
        (Submodule.span 𝕜 W).topologicalClosure = ⊤ := Iff.rfl

/-- Characterization of weakly compactly generated spaces via `Dense` linear span. -/
theorem isWeaklyCompactlyGenerated_iff_dense_span :
    IsWeaklyCompactlyGenerated 𝕜 X ↔
      ∃ W : Set X, IsCompact (toWeakSpace 𝕜 X '' W) ∧ Dense (Submodule.span 𝕜 W : Set X) := by
  simp_rw [isWeaklyCompactlyGenerated_iff, Submodule.dense_iff_topologicalClosure_eq_top]

/-- Every subsingleton seminormed space is weakly compactly generated (witnessed by `∅`). -/
theorem IsWeaklyCompactlyGenerated.of_subsingleton [Subsingleton X] :
    IsWeaklyCompactlyGenerated 𝕜 X :=
  ⟨∅, by simp, Subsingleton.elim _ _⟩

private theorem image_toWeakSpace_clm_image (T : X →L[𝕜] Z) (W : Set X) :
    toWeakSpace 𝕜 Z '' (T '' W) = WeakSpace.map T '' (toWeakSpace 𝕜 X '' W) := by
  rw [← Set.image_comp, ← Set.image_comp]
  rfl

/-- If `T : X →L[𝕜] Z` is a continuous linear map with dense range and `X` is weakly compactly
generated, then `Z` is weakly compactly generated. -/
theorem IsWeaklyCompactlyGenerated.of_denseRange
    (hX : IsWeaklyCompactlyGenerated 𝕜 X) {T : X →L[𝕜] Z} (hT : DenseRange T) :
    IsWeaklyCompactlyGenerated 𝕜 Z := by
  obtain ⟨W, hW_comp, hW_dense⟩ := isWeaklyCompactlyGenerated_iff_dense_span.mp hX
  refine isWeaklyCompactlyGenerated_iff_dense_span.mpr ⟨T '' W, ?_, ?_⟩
  · rw [image_toWeakSpace_clm_image]
    exact hW_comp.image (WeakSpace.map T).continuous
  · exact (hT.dense_image T.continuous hW_dense).mono
      (Submodule.image_span_subset_span T.toLinearMap W)

/-- If `T : X →L[𝕜] Z` is a surjective continuous linear map and `X` is weakly compactly
generated, then `Z` is weakly compactly generated. -/
theorem IsWeaklyCompactlyGenerated.of_surjective
    (hX : IsWeaklyCompactlyGenerated 𝕜 X) {T : X →L[𝕜] Z} (hT : Surjective T) :
    IsWeaklyCompactlyGenerated 𝕜 Z :=
  hX.of_denseRange hT.denseRange

/-- Any quotient `X ⧸ M` of a weakly compactly generated seminormed space `X` by a submodule `M`
is weakly compactly generated. -/
theorem IsWeaklyCompactlyGenerated.quotient
    (hX : IsWeaklyCompactlyGenerated 𝕜 X) (M : Submodule 𝕜 X) :
    IsWeaklyCompactlyGenerated 𝕜 (X ⧸ M) :=
  hX.of_surjective (T := M.mkQL) M.mkQ_surjective

/-- The product `X × Y` of two weakly compactly generated seminormed spaces is weakly compactly
generated. -/
theorem IsWeaklyCompactlyGenerated.prod
    (hX : IsWeaklyCompactlyGenerated 𝕜 X) (hY : IsWeaklyCompactlyGenerated 𝕜 Y) :
    IsWeaklyCompactlyGenerated 𝕜 (X × Y) := by
  obtain ⟨WX, hWX_comp, hWX_dense⟩ := isWeaklyCompactlyGenerated_iff_dense_span.mp hX
  obtain ⟨WY, hWY_comp, hWY_dense⟩ := isWeaklyCompactlyGenerated_iff_dense_span.mp hY
  let ιX : X →L[𝕜] X × Y := _root_.ContinuousLinearMap.inl 𝕜 X Y
  let ιY : Y →L[𝕜] X × Y := _root_.ContinuousLinearMap.inr 𝕜 X Y
  refine isWeaklyCompactlyGenerated_iff_dense_span.mpr ⟨ιX '' WX ∪ ιY '' WY, ?_, ?_⟩
  · rw [Set.image_union, image_toWeakSpace_clm_image, image_toWeakSpace_clm_image]
    exact (hWX_comp.image (WeakSpace.map ιX).continuous).union
      (hWY_comp.image (WeakSpace.map ιY).continuous)
  · intro p
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨UX, hUX, UY, hUY, hprod⟩ := mem_nhds_prod_iff.mp hU
    obtain ⟨x, hxU, hxS⟩ := mem_closure_iff_nhds.mp (hWX_dense p.1) UX hUX
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp (hWY_dense p.2) UY hUY
    refine ⟨(x, y), hprod (mk_mem_prod hxU hyU), ?_⟩
    have hx_mem : ιX x ∈ Submodule.span 𝕜 (ιX '' WX ∪ ιY '' WY) :=
      Submodule.span_mono Set.subset_union_left
        (Submodule.image_span_subset_span ιX.toLinearMap WX ⟨x, hxS, rfl⟩)
    have hy_mem : ιY y ∈ Submodule.span 𝕜 (ιX '' WX ∪ ιY '' WY) :=
      Submodule.span_mono Set.subset_union_right
        (Submodule.image_span_subset_span ιY.toLinearMap WY ⟨y, hyS, rfl⟩)
    simpa [ιX, ιY] using add_mem hx_mem hy_mem

end Permanence

end NormedSpace

namespace ContinuousLinearEquiv

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Being weakly compactly generated is invariant under continuous linear equivalence. -/
theorem isWeaklyCompactlyGenerated_iff (e : X ≃L[𝕜] Y) :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 X ↔ NormedSpace.IsWeaklyCompactlyGenerated 𝕜 Y :=
  ⟨fun h ↦ h.of_surjective (T := e.toContinuousLinearMap) e.surjective,
    fun h ↦ h.of_surjective (T := e.symm.toContinuousLinearMap) e.symm.surjective⟩

end ContinuousLinearEquiv

namespace LinearIsometryEquiv

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Being weakly compactly generated is invariant under linear isometric equivalence. -/
theorem isWeaklyCompactlyGenerated_iff (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 X ↔ NormedSpace.IsWeaklyCompactlyGenerated 𝕜 Y :=
  ContinuousLinearEquiv.isWeaklyCompactlyGenerated_iff e.toContinuousLinearEquiv

end LinearIsometryEquiv

/-! ### Separable spaces, reflexive spaces, and weakly compact operators -/

namespace NormedSpace

section SeparableAndReflexive

/-- In any seminormed space over a nontrivially normed field, any closed ball around `0` of
positive radius spans the whole space. -/
private theorem span_closedBall_zero_eq_top {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {r : ℝ} (hr : 0 < r) :
    Submodule.span 𝕜 (closedBall (0 : X) r) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (‖x‖ / r)
  have hc_pos : 0 < ‖c‖ := (div_nonneg (norm_nonneg x) hr.le).trans_lt hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hmem : c⁻¹ • x ∈ closedBall (0 : X) r := by
    rw [mem_closedBall_zero_iff]
    calc ‖c⁻¹ • x‖ ≤ ‖c⁻¹‖ * ‖x‖ := norm_smul_le _ _
      _ = ‖x‖ / ‖c‖ := by rw [norm_inv, div_eq_inv_mul]
      _ ≤ ‖x‖ / (‖x‖ / r) := by
        by_cases hx : ‖x‖ = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
          exact div_le_div_of_nonneg_left hx_pos.le (div_pos hx_pos hr) hc.le
      _ ≤ r := by
        by_cases hx : ‖x‖ = 0
        · simp [hx, hr.le]
        · rw [div_div_cancel₀ hx]
  simpa [hc_ne] using Submodule.smul_mem (Submodule.span 𝕜 (closedBall (0 : X) r)) c
    (Submodule.subset_span hmem)

/-- Every separable seminormed space over a nontrivially normed field (in particular over `ℝ` or
`ℂ`) is weakly compactly generated: rescaling a countable dense sequence so that it converges to
`0` in norm produces a norm-compact, hence weakly compact, subset with dense linear span. -/
theorem IsWeaklyCompactlyGenerated.of_separableSpace {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X] :
    IsWeaklyCompactlyGenerated 𝕜 X := by
  obtain ⟨x, hx_dense⟩ := TopologicalSpace.exists_dense_seq X
  choose b hb using fun n : ℕ ↦ NormedField.exists_lt_norm 𝕜 ((n + 1 : ℝ) * (1 + ‖x n‖))
  let y : ℕ → X := fun n ↦ (b n)⁻¹ • x n
  have hb_pos (n : ℕ) : 0 < ‖b n‖ := by
    have hpos : 0 < (n + 1 : ℝ) * (1 + ‖x n‖) := by positivity
    exact hpos.trans (hb n)
  have hb_ne (n : ℕ) : b n ≠ 0 := norm_pos_iff.mp (hb_pos n)
  have hy_norm (n : ℕ) : ‖y n‖ ≤ (n + 1 : ℝ)⁻¹ := by
    have h1 : 0 < 1 + ‖x n‖ := by positivity
    calc ‖y n‖ ≤ ‖(b n)⁻¹‖ * ‖x n‖ := norm_smul_le _ _
      _ = ‖b n‖⁻¹ * ‖x n‖ := by rw [norm_inv]
      _ ≤ ((n + 1 : ℝ) * (1 + ‖x n‖))⁻¹ * (1 + ‖x n‖) := by
        gcongr
        · exact (hb n).le
        · linarith
      _ = (n + 1 : ℝ)⁻¹ := by
        have h1_ne : 1 + ‖x n‖ ≠ 0 := h1.ne'
        field_simp
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hinv.eventually (gt_mem_nhds hε)] with n hn
    exact (hy_norm n).trans_lt hn
  have hcomp_norm : IsCompact (insert (0 : X) (Set.range y)) := hy_lim.isCompact_insert_range
  refine isWeaklyCompactlyGenerated_iff_dense_span.mpr
    ⟨insert (0 : X) (Set.range y), hcomp_norm.image (toWeakSpaceCLM 𝕜 X).continuous, ?_⟩
  refine hx_dense.mono ?_
  rintro _ ⟨n, rfl⟩
  have hy_mem : y n ∈ Submodule.span 𝕜 (insert (0 : X) (Set.range y)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  simpa [y, smul_smul, hb_ne n] using
    Submodule.smul_mem (Submodule.span 𝕜 (insert (0 : X) (Set.range y))) (b n) hy_mem

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` is weakly compactly generated. -/
theorem IsWeaklyCompactlyGenerated.of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    IsWeaklyCompactlyGenerated 𝕜 X := by
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  exact IsWeaklyCompactlyGenerated.of_separableSpace

/-- Every reflexive real or complex seminormed space (`Surjective (inclusionInDoubleDual 𝕜 X)`)
is weakly compactly generated, witnessed by its closed unit ball `closedBall 0 1`. -/
theorem IsWeaklyCompactlyGenerated.of_surjective_inclusionInDoubleDual {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    IsWeaklyCompactlyGenerated 𝕜 X := by
  refine ⟨closedBall (0 : X) 1, TauCeti.isCompact_toWeakSpace_closedBall hX 0 1, ?_⟩
  rw [span_closedBall_zero_eq_top zero_lt_one]
  exact eq_top_iff.mpr (Submodule.le_topologicalClosure ⊤)

end SeparableAndReflexive

end NormedSpace

namespace ContinuousLinearMap

/-- If `T : E →L[𝕜] F` is a weakly compact operator with dense range into a normed space `F` over
`ℝ` or `ℂ`, then `F` is weakly compactly generated. -/
theorem IsWeaklyCompact.isWeaklyCompactlyGenerated_of_denseRange {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : T.IsWeaklyCompact) (hdense : DenseRange T) :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 F := by
  let K : Set (WeakSpace 𝕜 F) := closure (toWeakSpace 𝕜 F '' (T '' closedBall (0 : E) 1))
  let W : Set F := (toWeakSpace 𝕜 F).symm '' K
  refine NormedSpace.isWeaklyCompactlyGenerated_iff_dense_span.mpr ⟨W, ?_, ?_⟩
  · have hW : toWeakSpace 𝕜 F '' W = K := by
      ext z
      simp [W]
    exact hW ▸ _root_.ContinuousLinearMap.isWeaklyCompact_def.mp hT
  · have hsub : T '' closedBall (0 : E) 1 ⊆ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨toWeakSpace 𝕜 F (T x), subset_closure ⟨T x, ⟨x, hx, rfl⟩, rfl⟩,
        (toWeakSpace 𝕜 F).symm_apply_apply _⟩
    have hspan : Set.range T ⊆ (Submodule.span 𝕜 W : Set F) := by
      have htop := congrArg (Submodule.map T.toLinearMap)
        (NormedSpace.span_closedBall_zero_eq_top (𝕜 := 𝕜) (X := E) zero_lt_one)
      rw [LinearMap.map_span, Submodule.map_top] at htop
      intro y hy
      have hy' : y ∈ Submodule.span 𝕜 (T '' closedBall (0 : E) 1) := by
        have hmem : y ∈ LinearMap.range T.toLinearMap := LinearMap.mem_range.mpr hy
        rw [← htop] at hmem
        exact hmem
      exact Submodule.span_mono hsub hy'
    exact hdense.mono hspan

end ContinuousLinearMap

/-! ### Separability of the range of a compact operator -/

namespace IsCompactOperator

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Any compact linear operator `T : E →L[𝕜] F` between seminormed spaces has separable range as a
subset of `F`: each image `T '' closedBall 0 (n + 1)` is totally bounded hence separable. -/
theorem isSeparable_range {T : E →L[𝕜] F} (hT : _root_.IsCompactOperator T) :
    IsSeparable (Set.range T) := by
  have hcov : Set.range T = ⋃ n : ℕ, T '' closedBall (0 : E) ((n : ℝ) + 1) := by
    ext y
    simp only [mem_range, mem_iUnion, mem_image, mem_closedBall_zero_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, x, hn.trans (by linarith), hx⟩
  rw [hcov]
  exact .iUnion fun n ↦ (hT.totallyBounded_image_closedBall ((n : ℝ) + 1)).isSeparable

/-- Any compact continuous linear operator `T : E →L[𝕜] F` between seminormed spaces has separable
range submodule `T.range`. -/
theorem separableSpace_range {T : E →L[𝕜] F} (hT : _root_.IsCompactOperator T) :
    SeparableSpace T.range := by
  have hcoe : (T.range : Set F) = Set.range T := rfl
  exact (hcoe ▸ isSeparable_range hT).separableSpace

/-- The topological closure `T.range.topologicalClosure` of the range of a compact continuous
linear operator `T : E →L[𝕜] F` is separable. -/
theorem separableSpace_topologicalClosure_range {T : E →L[𝕜] F} (hT : _root_.IsCompactOperator T) :
    SeparableSpace T.range.topologicalClosure := by
  have hsub : (T.range.topologicalClosure : Set F) ⊆ closure (Set.range T) := by
    rw [Submodule.topologicalClosure_coe]
    rfl
  exact ((isSeparable_range hT).closure.mono hsub).separableSpace

end IsCompactOperator

/-! ### `C₀(Γ, 𝕜)` on discrete index sets -/

namespace ZeroAtInftyContinuousMap

open _root_.ZeroAtInftyContinuousMap

/-- For any discrete index space `Γ` and real or complex scalar field `𝕜`, the Banach space
`C₀(Γ, 𝕜)` is weakly compactly generated, witnessed by `0` together with the unit coordinate
vectors `single γ 1`. -/
theorem isWeaklyCompactlyGenerated {𝕜 Γ : Type*} [RCLike 𝕜]
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 C₀(Γ, 𝕜) := by
  classical
  refine ⟨insert 0 (Set.range fun γ : Γ ↦ single γ (1 : 𝕜)), ?_, ?_⟩
  · rw [Set.image_insert_eq, ← Set.range_comp]
    exact tendsto_toWeakSpace_single_one_cofinite.isCompact_insert_range_of_cofinite
  · rw [Submodule.span_insert_zero, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact dense_span_single_one

/-- If `C₀(Γ, 𝕜)` is separable over a nontrivially normed field `𝕜` and `Γ` is discrete, then `Γ`
is countable. -/
theorem countable_of_separableSpace {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [SeparableSpace C₀(Γ, 𝕜)] :
    Countable Γ := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense C₀(Γ, 𝕜)
  have hnear (γ : Γ) : ∃ d : D, dist (single γ (1 : 𝕜)) d.val < (2⁻¹ : ℝ) := by
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hD_dense (single γ (1 : 𝕜))) (2⁻¹ : ℝ)
      (by positivity)
    exact ⟨⟨d, hdD⟩, hd⟩
  choose f hf using hnear
  have hfinj : Injective f := by
    intro γ₁ γ₂ hfg
    by_contra hne
    have hdist_le : dist (single γ₁ (1 : 𝕜)) (single γ₂ (1 : 𝕜)) < 1 := by
      calc dist (single γ₁ (1 : 𝕜)) (single γ₂ (1 : 𝕜))
          ≤ dist (single γ₁ (1 : 𝕜)) (f γ₁).val + dist (f γ₁).val (single γ₂ (1 : 𝕜)) :=
            dist_triangle _ _ _
        _ = dist (single γ₁ (1 : 𝕜)) (f γ₁).val + dist (single γ₂ (1 : 𝕜)) (f γ₂).val := by
            rw [hfg, dist_comm (f γ₂).val]
        _ < (2⁻¹ : ℝ) + (2⁻¹ : ℝ) := add_lt_add (hf γ₁) (hf γ₂)
        _ = 1 := by norm_num
    have hdist_ge : (1 : ℝ) ≤ dist (single γ₁ (1 : 𝕜)) (single γ₂ (1 : 𝕜)) := by
      rw [dist_eq_norm]
      have heval : ‖(single γ₁ (1 : 𝕜) - single γ₂ (1 : 𝕜)) γ₁‖ = 1 := by
        simp [single_eq_same, single_eq_of_ne hne]
      exact heval ▸ norm_coe_le_norm (single γ₁ (1 : 𝕜) - single γ₂ (1 : 𝕜)) γ₁
    exact hdist_le.not_ge hdist_ge
  have : Countable D := hD_cnt.to_subtype
  exact hfinj.countable

/-- For an uncountable discrete index space `Γ` and nontrivially normed field `𝕜`, `C₀(Γ, 𝕜)` is
not separable. -/
theorem not_separableSpace_of_uncountable {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Uncountable Γ] :
    ¬ SeparableSpace C₀(Γ, 𝕜) := fun hsep ↦
  not_countable (α := Γ) (@countable_of_separableSpace 𝕜 Γ _ _ _ hsep)

/-- Over `ℝ` or `ℂ`, `C₀(Γ, 𝕜)` on a discrete index space `Γ` is separable if and only if `Γ` is
countable. -/
theorem separableSpace_iff_countable {𝕜 Γ : Type*} [RCLike 𝕜]
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    SeparableSpace C₀(Γ, 𝕜) ↔ Countable Γ := by
  classical
  refine ⟨fun h ↦ @countable_of_separableSpace 𝕜 Γ _ _ _ h, fun _ ↦ ?_⟩
  rw [← isSeparable_univ_iff]
  refine ((countable_range fun γ : Γ ↦ single γ (1 : 𝕜)).isSeparable.span (R := 𝕜)).closure.mono ?_
  rw [dense_span_single_one.closure_eq]

end ZeroAtInftyContinuousMap

/-! ### `ℓᵖ(Γ, 𝕜)` and failure of WCG on `ℓ¹(Γ, 𝕜)` for uncountable `Γ` -/

namespace lp

/-- For `1 < p < ∞` and any index type `Γ` (even uncountable), `ℓᵖ(Γ, 𝕜)` over `ℝ` or `ℂ` is
weakly compactly generated because it is reflexive. -/
theorem isWeaklyCompactlyGenerated_of_one_lt {𝕜 Γ : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) p) :=
  NormedSpace.IsWeaklyCompactlyGenerated.of_surjective_inclusionInDoubleDual
    (_root_.lp.surjective_inclusionInDoubleDual hp₁ hp)

/-- In `ℓ¹(Γ, 𝕜)` over `ℝ` or `ℂ`, every weakly compact subset is norm-compact, combining
Šmulian's theorem (`TauCeti.isSeqCompact_toWeakSpace_of_isCompact`) with Schur's property
(`lp.tendsto_of_tendsto_toWeakSpace_one`). -/
theorem isCompact_of_isCompact_toWeakSpace_one {𝕜 Γ : Type*} [RCLike 𝕜]
    {W : Set (_root_.lp (fun _ : Γ ↦ 𝕜) 1)}
    (hW : IsCompact (toWeakSpace 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1) '' W)) :
    IsCompact W := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hW
  obtain ⟨_, ⟨a, haW, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (fun n ↦ mem_image_of_mem (toWeakSpace 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1)) (hu n))
  exact ⟨a, haW, φ, hφ, _root_.lp.tendsto_of_tendsto_toWeakSpace_one hlim⟩

/-- In `ℓ¹(Γ, 𝕜)` over `ℝ` or `ℂ`, weak compactness and norm compactness of subsets coincide. -/
theorem isCompact_toWeakSpace_iff_one {𝕜 Γ : Type*} [RCLike 𝕜]
    {W : Set (_root_.lp (fun _ : Γ ↦ 𝕜) 1)} :
    IsCompact (toWeakSpace 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1) '' W) ↔ IsCompact W :=
  ⟨isCompact_of_isCompact_toWeakSpace_one,
    fun hW ↦ hW.image (toWeakSpaceCLM 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1)).continuous⟩

/-- For an uncountable index type `Γ`, `1 ≤ p`, and nontrivially normed field `𝕜`, `ℓᵖ(Γ, 𝕜)` is
not separable. -/
theorem not_separableSpace_of_uncountable {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [Uncountable Γ] :
    ¬ SeparableSpace (_root_.lp (fun _ : Γ ↦ 𝕜) p) := fun hsep ↦
  have := hsep
  not_countable (α := Γ) (_root_.lp.countable_of_separableSpace (fun _ : Γ ↦ 𝕜) p)

/-- Over a separable nontrivially normed field `𝕜`, for `1 ≤ p < ∞`, `ℓᵖ(Γ, 𝕜)` is separable
if and only if `Γ` is countable. -/
theorem separableSpace_iff_countable {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    [SeparableSpace 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    SeparableSpace (_root_.lp (fun _ : Γ ↦ 𝕜) p) ↔ Countable Γ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ _root_.lp.separableSpace hp⟩
  by_contra hnc
  have : Uncountable Γ := not_countable_iff.mp hnc
  exact not_separableSpace_of_uncountable h

/-- For an uncountable index type `Γ` and real or complex scalar field `𝕜`, `ℓ¹(Γ, 𝕜)` is not
weakly compactly generated: every weakly compact subset is norm-compact by Šmulian's theorem and
Schur's property, hence norm-separable, so its closed linear span cannot be all of non-separable
`ℓ¹(Γ, 𝕜)`. -/
theorem not_isWeaklyCompactlyGenerated_one_of_uncountable {𝕜 Γ : Type*} [RCLike 𝕜]
    [Uncountable Γ] :
    ¬ NormedSpace.IsWeaklyCompactlyGenerated 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1) := by
  intro hWCG
  obtain ⟨W, hW_weak, hW_dense⟩ := NormedSpace.isWeaklyCompactlyGenerated_iff_dense_span.mp hWCG
  have hW_sep : IsSeparable W :=
    (isCompact_of_isCompact_toWeakSpace_one hW_weak).totallyBounded.isSeparable
  have huniv : IsSeparable (Set.univ : Set (_root_.lp (fun _ : Γ ↦ 𝕜) 1)) := by
    rw [← hW_dense.closure_eq]
    exact (hW_sep.span (R := 𝕜)).closure
  exact not_separableSpace_of_uncountable (isSeparable_univ_iff.mp huniv)

/-- Over `ℝ` or `ℂ`, `ℓ¹(Γ, 𝕜)` is weakly compactly generated if and only if `Γ` is countable. -/
theorem isWeaklyCompactlyGenerated_one_iff_countable {𝕜 Γ : Type*} [RCLike 𝕜] :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1) ↔ Countable Γ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hnc
    have : Uncountable Γ := not_countable_iff.mp hnc
    exact not_isWeaklyCompactlyGenerated_one_of_uncountable h
  · have : SeparableSpace (_root_.lp (fun _ : Γ ↦ 𝕜) 1) :=
    _root_.lp.separableSpace ENNReal.one_ne_top
    exact NormedSpace.IsWeaklyCompactlyGenerated.of_separableSpace

/-- Over `ℝ` or `ℂ`, `ℓ¹(Γ, 𝕜)` is weakly compactly generated if and only if it is separable. -/
theorem isWeaklyCompactlyGenerated_one_iff_separableSpace {𝕜 Γ : Type*} [RCLike 𝕜] :
    NormedSpace.IsWeaklyCompactlyGenerated 𝕜 (_root_.lp (fun _ : Γ ↦ 𝕜) 1) ↔
      SeparableSpace (_root_.lp (fun _ : Γ ↦ 𝕜) 1) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ NormedSpace.IsWeaklyCompactlyGenerated.of_separableSpace⟩
  have : Countable Γ := isWeaklyCompactlyGenerated_one_iff_countable.mp h
  exact _root_.lp.separableSpace ENNReal.one_ne_top

end lp

/-! ### Concrete non-vacuity and separation witnesses on `Set.Iio ω₁` -/

namespace ZeroAtInftyContinuousMap

open _root_.ZeroAtInftyContinuousMap

/-- For any uncountable discrete index space `Γ` and real or complex scalar field `𝕜`, the Banach
space `C₀(Γ, 𝕜)` is nontrivial, weakly compactly generated, not separable, and not reflexive. -/
theorem isWeaklyCompactlyGenerated_not_separableSpace
    {𝕜 Γ : Type*} [RCLike 𝕜] [TopologicalSpace Γ] [DiscreteTopology Γ] [Uncountable Γ] :
    Nontrivial C₀(Γ, 𝕜) ∧
      NormedSpace.IsWeaklyCompactlyGenerated 𝕜 C₀(Γ, 𝕜) ∧
      ¬ SeparableSpace C₀(Γ, 𝕜) ∧
      ¬ Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 C₀(Γ, 𝕜)) := by
  classical
  have hne : Nonempty Γ := inferInstance
  obtain ⟨γ₀⟩ := hne
  exact ⟨⟨single γ₀ (1 : 𝕜), 0, by simp⟩, isWeaklyCompactlyGenerated,
    not_separableSpace_of_uncountable, not_surjective_inclusionInDoubleDual⟩

end ZeroAtInftyContinuousMap

namespace NormedSpace

/-- Unconditional existence of a nontrivial Banach space over `ℝ` or `ℂ` (concretely,
`C₀(Set.Iio ω₁, 𝕜)` with the discrete topology on `Set.Iio ω₁`) that is weakly compactly generated
yet neither separable nor reflexive. -/
theorem exists_isWeaklyCompactlyGenerated_not_separableSpace.{u}
    (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type (max 1 u)) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X),
      CompleteSpace X ∧ Nontrivial X ∧ IsWeaklyCompactlyGenerated 𝕜 X ∧
        ¬ SeparableSpace X ∧ ¬ Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  have : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    Cardinal.aleph0_lt_mk_iff.mp (by simp)
  let Γ : Type 1 := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  obtain ⟨hnt, hwcg, hns, hnr⟩ :=
    ZeroAtInftyContinuousMap.isWeaklyCompactlyGenerated_not_separableSpace (𝕜 := 𝕜) (Γ := Γ)
  exact ⟨C₀(Γ, 𝕜), inferInstance, inferInstance, inferInstance, hnt, hwcg, hns, hnr⟩

end NormedSpace

namespace lp

/-- On the uncountable index type `Set.Iio (Ordinal.omega 1 : Ordinal.{0})`, the Banach space
`ℓ¹(Set.Iio ω₁, 𝕜)` over `ℝ` or `ℂ` is not weakly compactly generated, whereas `ℓ²(Set.Iio ω₁, 𝕜)`
is weakly compactly generated (and non-separable). -/
theorem not_isWeaklyCompactlyGenerated_one_Iio_omega_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.IsWeaklyCompactlyGenerated 𝕜
        (_root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ 𝕜) 1) ∧
      NormedSpace.IsWeaklyCompactlyGenerated 𝕜
        (_root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ 𝕜) 2) ∧
      ¬ SeparableSpace (_root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ 𝕜) 2) := by
  have : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    Cardinal.aleph0_lt_mk_iff.mp (by simp)
  exact ⟨not_isWeaklyCompactlyGenerated_one_of_uncountable,
    isWeaklyCompactlyGenerated_of_one_lt ENNReal.one_lt_two ENNReal.ofNat_ne_top,
    not_separableSpace_of_uncountable⟩

end lp

end PaperLib
