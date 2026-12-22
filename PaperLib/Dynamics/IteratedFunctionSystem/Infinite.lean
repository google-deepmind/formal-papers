module

public import PaperLib.Dynamics.IteratedFunctionSystem.GeneralizedAttractor
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Extended Lipschitz Constants, Infinite Iterated Function Systems, and Infinite-Order Attractors

This module develops the $\mathbb{R}_{\ge 0}^\infty$-valued optimal Lipschitz constant and its
Hausdorff image bound, bounded infinite iterated function systems (IIFS) on the closed-bounded
hyperspace `Metric.ClosedBoundeds` (Gwóźdź-Łukawska–Jachymski, Dumitru), compact-closure infinite
Matkowski function systems of order $m$ (Dumitru–Ioana–Sfetcu–Strobin), infinite-order generalized
iterated function systems ($\mathrm{GIFS}_\infty$) on the bounded sequence space `ℕ →ᵇ X`
(Secelean, Maślanka), and concrete countable and infinite-order witnesses on $\mathbb{R}$:
1. **Extended optimal Lipschitz constant (`Metric.eLipschitzConst`)**: supremum of extended
   difference quotients in $\mathbb{R}_{\ge 0}^\infty$, characterizations of `LipschitzWith`,
   `Metric.IsLipschitz`, and `ContractingWith`, agreement with `Metric.lipschitzSeminorm` on
   globally Lipschitz maps, submultiplicativity under composition, and the extended Hausdorff image
   inequality `Metric.hausdorffEDist_image_le_eLipschitzConst_mul`.
2. **Bounded infinite iterated function systems (`Dynamics.IsBoundedIFS`)**: continuity and bounded
   union preservation, finite-family and single-point orbit criteria, the closed-bounded fractal
   operator `Dynamics.closedBoundedHutchinsonOp` on `Metric.ClosedBoundeds`, Hausdorff Lipschitz and
   extended Lipschitz bounds, Dumitru's attractor `Dynamics.iifsAttractor` with Picard convergence
   and a priori geometric error bound, and agreement with `Dynamics.IsHyperbolicIFSWith.attractor`
   when the index type is finite.
3. **Infinite Matkowski function systems and infinite-order $\mathrm{GIFS}_\infty$**:
   `Dynamics.IsMatkowskiFunctionSystem`, `Dynamics.matkowskiHutchinsonOp`, and the proper compact
   attractor `Dynamics.matkowskiSystemAttractor` with `presicSeq` convergence; bounded sequence
   products `Dynamics.infProdBoundedSeq`, `Dynamics.IsInfOrderGIFSWith`, `Dynamics.infOrderDiagOp`,
   and the infinite-order compact attractor `Dynamics.infOrderAttractor`, together with countable
   and infinite-order witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.eLipschitzConst`, `Metric.eLipschitzConst_eq_iSup_ne`,
  `Metric.edist_le_eLipschitzConst_mul`, `Metric.eLipschitzConst_le_coe_iff`,
  `Metric.eLipschitzConst_comp_le`, `Metric.eLipschitzConst_lt_top_iff_isLipschitz`,
  `Metric.IsLipschitz.eLipschitzConst_eq_ofReal_lipschitzSeminorm`,
  `Metric.eLipschitzConst_lt_one_iff_exists_contractingWith`,
  `Metric.hausdorffEDist_image_le_eLipschitzConst_mul`: extended optimal Lipschitz constant and
  extended Hausdorff image bound.
- `Dynamics.IsBoundedIFS`, `Dynamics.isBoundedIFS_of_finite`,
  `Dynamics.isBoundedIFS_iff_isBounded_range_eval`, `Dynamics.closedBoundedHutchinsonOp`,
  `Dynamics.lipschitzWith_closedBoundedHutchinsonOp`,
  `Dynamics.eLipschitzConst_closedBoundedHutchinsonOp_le`,
  `Dynamics.contractingWith_closedBoundedHutchinsonOp`,
  `Dynamics.existsUnique_fixedPoint_closedBoundedHutchinsonOp`, `Dynamics.iifsAttractor`,
  `Dynamics.IsHyperbolicIFS.iifsAttractor`, `Dynamics.tendsto_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.dist_iterate_closedBoundedHutchinsonOp_le`,
  `Dynamics.iifsAttractor_eq_toClosedBoundeds_attractor`: bounded IIFS theory on
  `Metric.ClosedBoundeds`.
- `Dynamics.IsMatkowskiFunctionSystem`, `Dynamics.matkowskiHutchinsonOp`,
  `Dynamics.isMultiStepPhiContraction_matkowskiHutchinsonOp`, `Dynamics.matkowskiSystemAttractor`,
  `Dynamics.tendsto_presicSeq_matkowskiHutchinsonOp`: compact-closure infinite Matkowski function
  systems of order $m$.
- `Dynamics.infProdBoundedSeq`, `Dynamics.constBoundedCompacts`, `Dynamics.IsInfOrderGIFSWith`,
  `Dynamics.IsInfOrderGIFS`, `Dynamics.infOrderDiagOp`, `Dynamics.infOrderAttractor`,
  `Dynamics.coe_infOrderAttractor_eq_iUnion_closure`, `Dynamics.tendsto_iterate_infOrderDiagOp`:
  infinite-order $\mathrm{GIFS}_\infty$ on `ℕ →ᵇ X` and concrete witnesses on $\mathbb{R}$.

## Source correspondence

- module overview.
- `Metric.eLipschitzConst`, `Metric.eLipschitzConst_eq_iSup_ne`.
- `Metric.eLipschitzConst_const`,
  `LipschitzWith.eLipschitzConst_le`, `Metric.eLipschitzConst_id_le_one`,
  `Metric.eLipschitzConst_id`, `Metric.edist_le_eLipschitzConst_mul`,
  `Metric.eLipschitzConst_le_coe_iff`, `Metric.eLipschitzConst_comp_le`,
  `Metric.eLipschitzConst_lt_top_iff_isLipschitz`,
  `Metric.eLipschitzConst_eq_top_iff_not_isLipschitz`,
  `Metric.IsLipschitz.eLipschitzConst_eq_ofReal_lipschitzSeminorm`,
  `Metric.eLipschitzConst_lt_one_iff_exists_contractingWith`.
- `Metric.hausdorffEDist_image_le_eLipschitzConst_mul`.
- `Dynamics.IsBoundedIFS`,
  `Dynamics.closedBoundedHutchinsonOp`, `Dynamics.mono_closedBoundedHutchinsonOp`.
- `Dynamics.isBoundedIFS_of_finite`,
  `Dynamics.isBoundedIFS_iff_isBounded_range_eval`.
- `Dynamics.eLipschitzConst_closedBoundedHutchinsonOp_le`,
  `Dynamics.lipschitzWith_closedBoundedHutchinsonOp`,
  `Dynamics.contractingWith_closedBoundedHutchinsonOp`,
  `Dynamics.dist_closedBoundedHutchinsonOp_le`.
-
  `Dynamics.existsUnique_fixedPoint_closedBoundedHutchinsonOp`, `Dynamics.iifsAttractor`,
  `Dynamics.IsHyperbolicIFS.iifsAttractor`, `Dynamics.iifsAttractor_eq`,
  `Dynamics.closedBoundedHutchinsonOp_iifsAttractor`,
  `Dynamics.closure_iUnion_image_iifsAttractor`, `Dynamics.eq_iifsAttractor_of_fixed`,
  `Dynamics.tendsto_iterate_closedBoundedHutchinsonOp`,
  `Dynamics.dist_iterate_closedBoundedHutchinsonOp_le`,
  `Dynamics.iifsAttractor_eq_toClosedBoundeds_attractor`.
- `Dynamics.IsMatkowskiFunctionSystem`,
  `Dynamics.IsUniformMultiPhiContraction.isMatkowskiFunctionSystem_of_finite`,
  `Dynamics.matkowskiHutchinsonOp`.
-
  `Dynamics.isMultiStepPhiContraction_matkowskiHutchinsonOp`,
  `Dynamics.existsUnique_fixedPoint_matkowskiHutchinsonOp`, `Dynamics.matkowskiSystemAttractor`,
  `Dynamics.matkowskiHutchinsonOp_const_matkowskiSystemAttractor`,
  `Dynamics.closure_multiStepHutchinsonOp_matkowskiSystemAttractor`,
  `Dynamics.eq_matkowskiSystemAttractor_of_fixed`,
  `Dynamics.tendsto_iterate_presicDiag_matkowskiHutchinsonOp`,
  `Dynamics.tendsto_presicSeq_matkowskiHutchinsonOp`,
  `Dynamics.dist_presicSeq_matkowskiSystemAttractor_le`.
- `Dynamics.infProdBoundedSeq`, `Dynamics.constBoundedCompacts`,
  `Dynamics.IsInfOrderGIFSWith`, `Dynamics.IsInfOrderGIFS`, `Dynamics.infOrderDiagOp`.
- `Dynamics.isBounded_iUnion_coe_boundedCompacts`,
  `Dynamics.mkOfMemCompacts`, `Dynamics.infProdBoundedSeq_nonempty`,
  `Dynamics.isBounded_infProdBoundedSeq`, `Dynamics.hausdorffEDist_infProdBoundedSeq_le`,
  `Dynamics.hausdorffDist_infProdBoundedSeq_le`, `Dynamics.edist_constBoundedCompacts`,
  `Dynamics.dist_constBoundedCompacts`, `Dynamics.isInfOrderGIFSWith_of_properSpace`.
- `Dynamics.lipschitzWith_infOrderDiagOp`,
  `Dynamics.contractingWith_infOrderDiagOp`, `Dynamics.existsUnique_fixedPoint_infOrderDiagOp`,
  `Dynamics.infOrderAttractor`, `Dynamics.IsInfOrderGIFS.infOrderAttractor`,
  `Dynamics.infOrderAttractor_eq`, `Dynamics.infOrderDiagOp_infOrderAttractor`,
  `Dynamics.coe_infOrderAttractor_eq_iUnion_closure`, `Dynamics.eq_infOrderAttractor_of_fixed`,
  `Dynamics.tendsto_iterate_infOrderDiagOp`, `Dynamics.dist_iterate_infOrderAttractor_le`.
- `Dynamics.harmonicHalfIIFS`,
  `Dynamics.isHyperbolicIFSWith_harmonicHalfIIFS`, `Dynamics.isBoundedIFS_harmonicHalfIIFS`,
  `Dynamics.zero_mem_closedBoundedHutchinsonOp_harmonicHalfIIFS`,
  `Dynamics.not_isClosed_iUnion_harmonicHalfIIFS_zero`, `Dynamics.unboundedShiftIFS`,
  `Dynamics.isHyperbolicIFSWith_unboundedShiftIFS`, `Dynamics.not_isBoundedIFS_unboundedShiftIFS`,
  `Dynamics.nonlinearCountableMatkowskiSystem`,
  `Dynamics.isMatkowskiFunctionSystem_nonlinearCountableMatkowskiSystem`,
  `Dynamics.cantorInfOrderGIFS`, `Dynamics.isInfOrderGIFSWith_cantorInfOrderGIFS`,
  `Dynamics.isInfOrderGIFS_cantorInfOrderGIFS`.

## References

* Elismar R. Oliveira, *The Hutchinson-Barnsley theory for generalized iterated function systems
  by means of infinite iterated function systems*, arXiv:2204.00373 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Part 1: Extended Optimal Lipschitz Constant and Hausdorff Bounds -/

namespace Metric

section PseudoEMetric

open Set ENNReal
open scoped NNReal

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The extended optimal Lipschitz constant $\mathrm{Lip}_{\mathrm{e}}(f) \in
\mathbb{R}_{\ge 0}^\infty$ of a map $f : X \to Y$ between pseudo-extended-metric spaces, defined as
the supremum of $d_{\mathrm{e}}(f(x), f(y)) / d_{\mathrm{e}}(x, y)$ over all pairs with
$d_{\mathrm{e}}(x, y) \ne 0$. -/
noncomputable def eLipschitzConst (f : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (_ : edist x y ≠ 0), edist (f x) (f y) / edist x y

lemma eLipschitzConst_def (f : X → Y) :
    eLipschitzConst f = ⨆ (x : X) (y : X) (_ : edist x y ≠ 0), edist (f x) (f y) / edist x y := rfl

lemma le_eLipschitzConst_of_edist_ne_zero (f : X → Y) {x y : X} (hxy : edist x y ≠ 0) :
    edist (f x) (f y) / edist x y ≤ eLipschitzConst f :=
  le_iSup_of_le x <| le_iSup_of_le y <| le_iSup_of_le hxy le_rfl

/-- Every constant map has extended optimal Lipschitz constant `0`. -/
@[simp] theorem eLipschitzConst_const (c : Y) : eLipschitzConst (fun _ : X ↦ c) = 0 := by
  simp [eLipschitzConst_def]

/-- Every `K`-Lipschitz map between pseudo-extended-metric spaces has extended optimal Lipschitz
constant at most `K`. -/
theorem _root_.LipschitzWith.eLipschitzConst_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    eLipschitzConst f ≤ K :=
  iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun _ ↦ ENNReal.div_le_of_le_mul (hf x y)

/-- The identity map on any pseudo-extended-metric space has extended Lipschitz constant at most
`1`. -/
theorem eLipschitzConst_id_le_one : eLipschitzConst (id : X → X) ≤ 1 := by
  simpa using LipschitzWith.id.eLipschitzConst_le

private lemma hausdorffEDist_image_le_of_nonempty {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty) :
    hausdorffEDist (f '' s) (f '' t) ≤ K * hausdorffEDist s t := by
  rcases eq_or_ne K 0 with rfl | hK
  · refine hausdorffEDist_le_of_infEDist ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      obtain ⟨y, hy⟩ := ht
      exact (infEDist_le_edist_of_mem (mem_image_of_mem f hy)).trans <|
        (hf x y).trans (by simp only [ENNReal.coe_zero, zero_mul, le_rfl])
    · rintro _ ⟨y, -, rfl⟩
      obtain ⟨x, hx⟩ := hs
      exact (infEDist_le_edist_of_mem (mem_image_of_mem f hx)).trans <|
        (hf y x).trans (by simp only [ENNReal.coe_zero, zero_mul, le_rfl])
  · exact hf.hausdorffEDist_image_le hK s t

end PseudoEMetric

section EMetric

/-- On an extended metric space `X`, `Metric.eLipschitzConst` equals the supremum of
`edist (f x) (f y) / edist x y` over all distinct pairs `x ≠ y`. -/
theorem eLipschitzConst_eq_iSup_ne {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) :
    eLipschitzConst f = ⨆ (x : X) (y : X) (_ : x ≠ y), edist (f x) (f y) / edist x y := by
  simp only [eLipschitzConst_def, ne_eq, edist_eq_zero]

end EMetric

section MetricDomain

open Set ENNReal
open scoped NNReal

/-- On a nontrivial metric space, the identity map has extended optimal Lipschitz constant `1`. -/
@[simp] theorem eLipschitzConst_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    eLipschitzConst (id : X → X) = 1 := by
  refine le_antisymm eLipschitzConst_id_le_one ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h0 : edist x y ≠ 0 := mt edist_eq_zero.mp hxy
  exact (ENNReal.div_self h0 (edist_ne_top x y)).symm.trans_le
    (le_eLipschitzConst_of_edist_ne_zero id h0)

/-- Fundamental extended Lipschitz inequality on a metric domain: for every map `f : X → Y` into a
pseudo-extended-metric space and all `x, y : X`,
`edist (f x) (f y) ≤ eLipschitzConst f * edist x y`. -/
theorem edist_le_eLipschitzConst_mul {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (x y : X) : edist (f x) (f y) ≤ eLipschitzConst f * edist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have h0 : edist x y ≠ 0 := mt edist_eq_zero.mp hxy
    calc edist (f x) (f y)
        = (edist (f x) (f y) / edist x y) * edist x y :=
          (ENNReal.div_mul_cancel h0 (edist_ne_top x y)).symm
      _ ≤ eLipschitzConst f * edist x y := by
          gcongr; exact le_eLipschitzConst_of_edist_ne_zero f h0

/-- On a metric domain `X`, `eLipschitzConst f ≤ K` holds if and only if `f` is `K`-Lipschitz. -/
@[simp, grind =] theorem eLipschitzConst_le_coe_iff {X Y : Type*} [MetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {K : ℝ≥0} : eLipschitzConst f ≤ K ↔ LipschitzWith K f :=
  ⟨fun h x y ↦ (edist_le_eLipschitzConst_mul f x y).trans (by gcongr),
    LipschitzWith.eLipschitzConst_le⟩

/-- Submultiplicativity of `Metric.eLipschitzConst` under composition when the intermediate space
`Y` is a metric space. -/
theorem eLipschitzConst_comp_le {X Y Z : Type*} [PseudoEMetricSpace X] [MetricSpace Y]
    [PseudoEMetricSpace Z] (g : Y → Z) (f : X → Y) :
    eLipschitzConst (g ∘ f) ≤ eLipschitzConst g * eLipschitzConst f := by
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun h0 ↦ ?_
  rcases eq_or_ne (edist x y) ⊤ with htop | htop
  · simp [htop]
  · rcases eq_or_ne (f x) (f y) with hfx | hfx
    · simp [Function.comp_apply, hfx]
    · refine ENNReal.div_le_of_le_mul ?_
      calc edist (g (f x)) (g (f y))
          ≤ eLipschitzConst g * edist (f x) (f y) := edist_le_eLipschitzConst_mul g (f x) (f y)
        _ = eLipschitzConst g * ((edist (f x) (f y) / edist x y) * edist x y) := by
          rw [ENNReal.div_mul_cancel h0 htop]
        _ ≤ eLipschitzConst g * (eLipschitzConst f * edist x y) := by
          gcongr; exact le_eLipschitzConst_of_edist_ne_zero f h0
        _ = (eLipschitzConst g * eLipschitzConst f) * edist x y := (mul_assoc _ _ _).symm

/-- For a map `f : X → Y` from a metric space to a pseudometric space, `eLipschitzConst f < ⊤` holds
if and only if `f` is globally Lipschitz (`Metric.IsLipschitz f`). -/
theorem eLipschitzConst_lt_top_iff_isLipschitz {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : eLipschitzConst f < ⊤ ↔ IsLipschitz f := by
  rw [isLipschitz_iff]
  refine ⟨fun h ↦ ⟨(eLipschitzConst f).toNNReal, eLipschitzConst_le_coe_iff.mp ?_⟩,
    fun ⟨K, hK⟩ ↦ (eLipschitzConst_le_coe_iff.mpr hK).trans_lt coe_lt_top⟩
  rw [ENNReal.coe_toNNReal h.ne]

/-- For a map `f : X → Y` from a metric space to a pseudometric space, `eLipschitzConst f = ⊤` holds
if and only if `f` is not globally Lipschitz. -/
theorem eLipschitzConst_eq_top_iff_not_isLipschitz {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} : eLipschitzConst f = ⊤ ↔ ¬ IsLipschitz f := by
  rw [← eLipschitzConst_lt_top_iff_isLipschitz, not_lt, top_le_iff]

/-- When `f : X → Y` is globally Lipschitz from a metric space to a pseudometric space,
`Metric.eLipschitzConst f` coincides with `ENNReal.ofReal (Metric.lipschitzSeminorm f)`. -/
theorem IsLipschitz.eLipschitzConst_eq_ofReal_lipschitzSeminorm {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsLipschitz f) :
    eLipschitzConst f = ENNReal.ofReal (lipschitzSeminorm f) := by
  rw [ENNReal.ofReal_eq_coe_nnreal (lipschitzSeminorm_nonneg f)]
  refine le_antisymm (eLipschitzConst_le_coe_iff.mpr hf.lipschitzWith_lipschitzSeminorm) ?_
  have hne : eLipschitzConst f ≠ ⊤ := (eLipschitzConst_lt_top_iff_isLipschitz.mpr hf).ne
  have hM : eLipschitzConst f = ((eLipschitzConst f).toNNReal : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hne).symm
  rw [hM, ENNReal.coe_le_coe]
  exact lipschitzSeminorm_le_coe (eLipschitzConst_le_coe_iff.mp hM.le)

/-- For a self-map `f : X → X` on a metric space, `eLipschitzConst f < 1` holds if and only if `f`
is a Banach contraction (`ContractingWith K f`) for some factor `K : ℝ≥0`. -/
theorem eLipschitzConst_lt_one_iff_exists_contractingWith {X : Type*} [MetricSpace X] {f : X → X} :
    eLipschitzConst f < 1 ↔ ∃ K : ℝ≥0, ContractingWith K f := by
  refine ⟨fun h ↦ ?_, fun ⟨K, hK1, hLip⟩ ↦
    (eLipschitzConst_le_coe_iff.mpr hLip).trans_lt (ENNReal.coe_lt_one_iff.mpr hK1)⟩
  have hK : ((eLipschitzConst f).toNNReal : ℝ≥0∞) = eLipschitzConst f :=
    ENNReal.coe_toNNReal (h.trans_le le_top).ne
  exact ⟨(eLipschitzConst f).toNNReal, ENNReal.coe_lt_one_iff.mp (hK.trans_lt h),
    eLipschitzConst_le_coe_iff.mp hK.ge⟩

/-- Extended Hausdorff image bound: for a globally Lipschitz map `f : X → Y` from a metric space to
a pseudometric space and nonempty subsets `H, K ⊆ X`,
`hausdorffEDist (f '' H) (f '' K) ≤ eLipschitzConst f * hausdorffEDist H K`. -/
theorem hausdorffEDist_image_le_eLipschitzConst_mul {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsLipschitz f) {H K : Set X}
    (hH : H.Nonempty) (hK : K.Nonempty) :
    hausdorffEDist (f '' H) (f '' K) ≤ eLipschitzConst f * hausdorffEDist H K := by
  rw [hf.eLipschitzConst_eq_ofReal_lipschitzSeminorm,
    ENNReal.ofReal_eq_coe_nnreal (lipschitzSeminorm_nonneg f)]
  exact hausdorffEDist_image_le_of_nonempty hf.lipschitzWith_lipschitzSeminorm hH hK

end MetricDomain

end Metric

/-! ### Part 2: Infinite Iterated Function Systems on `Metric.ClosedBoundeds` -/

namespace Dynamics

section BoundedIFS

open Set Metric
open scoped NNReal

variable {Θ X : Type*} [PseudoMetricSpace X]

/-- An indexed family of self-maps `ψ : Θ → X → X` on a pseudometric space is a *bounded iterated
function system* (or *bounded map family*) if every branch `ψ θ` is continuous and the indexed union
`⋃ θ, ψ θ '' A` is bounded whenever `A ⊆ X` is bounded. -/
def IsBoundedIFS (ψ : Θ → X → X) : Prop :=
  (∀ θ : Θ, Continuous (ψ θ)) ∧
    ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (⋃ θ : Θ, ψ θ '' A)

lemma isBoundedIFS_def (ψ : Θ → X → X) :
    IsBoundedIFS ψ = ((∀ θ : Θ, Continuous (ψ θ)) ∧
      ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (⋃ θ : Θ, ψ θ '' A)) := rfl

@[simp, grind =] lemma isBoundedIFS_iff {ψ : Θ → X → X} :
    IsBoundedIFS ψ ↔ (∀ θ : Θ, Continuous (ψ θ)) ∧
      ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (⋃ θ : Θ, ψ θ '' A) := Iff.rfl

lemma IsBoundedIFS.continuous {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) (θ : Θ) :
    Continuous (ψ θ) := hψ.1 θ

lemma IsBoundedIFS.isBounded_iUnion_image {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ) {A : Set X}
    (hA : Bornology.IsBounded A) : Bornology.IsBounded (⋃ θ : Θ, ψ θ '' A) := hψ.2 A hA

/-- Every finite family of Lipschitz self-maps satisfies `Dynamics.IsBoundedIFS`. -/
theorem isBoundedIFS_of_finite [Finite Θ] {K : Θ → ℝ≥0} {ψ : Θ → X → X}
    (hψ : ∀ θ : Θ, LipschitzWith (K θ) (ψ θ)) : IsBoundedIFS ψ :=
  ⟨fun θ ↦ (hψ θ).continuous,
    fun _ hA ↦ Bornology.isBounded_iUnion.mpr fun θ ↦ (hψ θ).isBounded_image hA⟩

/-- Single-point orbit criterion for boundedness: when `(ψ θ)` admits a uniform Lipschitz constant
`K : ℝ≥0` across `Θ` and `x₀ : X` is any basepoint, `IsBoundedIFS ψ` holds if and only if the
single-point orbit `Set.range (fun θ ↦ ψ θ x₀)` is bounded in `X`. -/
theorem isBoundedIFS_iff_isBounded_range_eval {ψ : Θ → X → X}
    (hLip : ∃ K : ℝ≥0, ∀ θ : Θ, LipschitzWith K (ψ θ)) (x₀ : X) :
    IsBoundedIFS ψ ↔ Bornology.IsBounded (Set.range fun θ ↦ ψ θ x₀) := by
  refine ⟨fun hψ ↦ (hψ.isBounded_iUnion_image (A := {x₀}) Bornology.isBounded_singleton).subset ?_,
    fun hrange ↦ ?_⟩
  · rintro _ ⟨θ, rfl⟩; exact mem_iUnion.mpr ⟨θ, x₀, mem_singleton x₀, rfl⟩
  · obtain ⟨K, hK⟩ := hLip
    refine ⟨fun θ ↦ (hK θ).continuous, fun A hA ↦ ?_⟩
    obtain ⟨R₁, hR₁⟩ := hrange.subset_closedBall x₀
    obtain ⟨R₂, hR₂⟩ := hA.subset_closedBall x₀
    refine (isBounded_closedBall (x := x₀) (r := (K : ℝ) * R₂ + R₁)).subset ?_
    rintro _ ⟨_, ⟨θ, rfl⟩, a, ha, rfl⟩
    rw [mem_closedBall]
    calc dist (ψ θ a) x₀
        ≤ dist (ψ θ a) (ψ θ x₀) + dist (ψ θ x₀) x₀ := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist a x₀ + R₁ :=
        add_le_add ((hK θ).dist_le_mul a x₀) (mem_closedBall.mp (hR₁ (mem_range_self θ)))
      _ ≤ (K : ℝ) * R₂ + R₁ :=
        add_le_add_left (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hR₂ ha)) K.coe_nonneg) R₁

end BoundedIFS

section ClosedBoundedHutchinsonOp

open Set Metric ENNReal
open scoped NNReal

variable {Θ X : Type*} [MetricSpace X] [Nonempty Θ]

/-- The closed-bounded Hutchinson (fractal) operator $F_\psi : CB(X) \to CB(X)$ associated with a
bounded IFS `ψ : Θ → X → X` indexed by a nonempty type `Θ`, mapping `A : Metric.ClosedBoundeds X` to
`closure (⋃ θ, ψ θ '' A)`. -/
def closedBoundedHutchinsonOp (ψ : Θ → X → X) (hψ : IsBoundedIFS ψ)
    (A : ClosedBoundeds X) : ClosedBoundeds X where
  carrier := closure (⋃ θ : Θ, ψ θ '' (A : Set X))
  isClosedBounded' :=
    let ⟨θ₀⟩ := ‹Nonempty Θ›
    isClosedBounded_iff.mpr
      ⟨((A.nonempty.image (ψ θ₀)).mono
          (subset_iUnion (fun θ ↦ ψ θ '' (A : Set X)) θ₀)).closure,
        isClosed_closure, (hψ.isBounded_iUnion_image A.isBounded).closure⟩

lemma closedBoundedHutchinsonOp_def (ψ : Θ → X → X) (hψ : IsBoundedIFS ψ) (A : ClosedBoundeds X) :
    closedBoundedHutchinsonOp ψ hψ A =
      ⟨closure (⋃ θ : Θ, ψ θ '' (A : Set X)),
        let ⟨θ₀⟩ := ‹Nonempty Θ›
        isClosedBounded_iff.mpr
          ⟨((A.nonempty.image (ψ θ₀)).mono
              (subset_iUnion (fun θ ↦ ψ θ '' (A : Set X)) θ₀)).closure,
            isClosed_closure, (hψ.isBounded_iUnion_image A.isBounded).closure⟩⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_closedBoundedHutchinsonOp (ψ : Θ → X → X)
    (hψ : IsBoundedIFS ψ) (A : ClosedBoundeds X) :
    (closedBoundedHutchinsonOp ψ hψ A : Set X) = closure (⋃ θ : Θ, ψ θ '' (A : Set X)) := rfl

@[grind =] lemma mem_closedBoundedHutchinsonOp_iff {ψ : Θ → X → X} {hψ : IsBoundedIFS ψ}
    {A : ClosedBoundeds X} {x : X} :
    x ∈ closedBoundedHutchinsonOp ψ hψ A ↔ x ∈ closure (⋃ θ : Θ, ψ θ '' (A : Set X)) := Iff.rfl

lemma image_subset_closedBoundedHutchinsonOp (ψ : Θ → X → X) (hψ : IsBoundedIFS ψ)
    (A : ClosedBoundeds X) (θ : Θ) :
    ψ θ '' (A : Set X) ⊆ (closedBoundedHutchinsonOp ψ hψ A : Set X) :=
  (subset_iUnion (fun η ↦ ψ η '' (A : Set X)) θ).trans subset_closure

/-- Monotonicity of `Dynamics.closedBoundedHutchinsonOp` on `Metric.ClosedBoundeds X`. -/
theorem mono_closedBoundedHutchinsonOp (ψ : Θ → X → X) (hψ : IsBoundedIFS ψ) :
    Monotone (closedBoundedHutchinsonOp ψ hψ) :=
  fun _ _ hAB ↦ closure_mono (iUnion_mono fun _ ↦ image_mono hAB)

lemma closedBoundedHutchinsonOp_mono {ψ : Θ → X → X} {hψ : IsBoundedIFS ψ}
    {A B : ClosedBoundeds X} (hAB : A ≤ B) :
    closedBoundedHutchinsonOp ψ hψ A ≤ closedBoundedHutchinsonOp ψ hψ B :=
  mono_closedBoundedHutchinsonOp ψ hψ hAB

lemma closedBoundedHutchinsonOp_le_of_mapsTo {ψ : Θ → X → X} {hψ : IsBoundedIFS ψ}
    {B : ClosedBoundeds X} (hB : ∀ θ : Θ, MapsTo (ψ θ) (B : Set X) (B : Set X)) :
    closedBoundedHutchinsonOp ψ hψ B ≤ B :=
  closure_minimal (iUnion_subset fun θ ↦ (hB θ).image_subset) B.isClosed

/-- If every branch `ψ θ` is `K`-Lipschitz, then `Dynamics.closedBoundedHutchinsonOp ψ hψ` is
`K`-Lipschitz on `Metric.ClosedBoundeds X` with respect to the Hausdorff metric. -/
theorem lipschitzWith_closedBoundedHutchinsonOp {K : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hK : ∀ θ : Θ, LipschitzWith K (ψ θ)) :
    LipschitzWith K (closedBoundedHutchinsonOp ψ hψ) := fun A B ↦ by
  rw [ClosedBoundeds.edist_eq, coe_closedBoundedHutchinsonOp, coe_closedBoundedHutchinsonOp,
    hausdorffEDist_closure]
  exact hausdorffEDist_iUnion_le.trans
    (iSup_le fun θ ↦ hausdorffEDist_image_le_of_nonempty (hK θ) A.nonempty B.nonempty)

/-- Extended Lipschitz bound on `Metric.ClosedBoundeds X`: when every branch `ψ θ` is globally
Lipschitz, `eLipschitzConst (closedBoundedHutchinsonOp ψ hψ) ≤ ⨆ θ, eLipschitzConst (ψ θ)`. -/
theorem eLipschitzConst_closedBoundedHutchinsonOp_le {ψ : Θ → X → X} (hψ : IsBoundedIFS ψ)
    (hLip : ∀ θ : Θ, IsLipschitz (ψ θ)) :
    eLipschitzConst (closedBoundedHutchinsonOp ψ hψ) ≤ ⨆ θ : Θ, eLipschitzConst (ψ θ) := by
  refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun _ ↦ ENNReal.div_le_of_le_mul ?_
  rw [ClosedBoundeds.edist_eq, coe_closedBoundedHutchinsonOp, coe_closedBoundedHutchinsonOp,
    hausdorffEDist_closure]
  refine hausdorffEDist_iUnion_le.trans (iSup_le fun θ ↦ ?_)
  refine (hausdorffEDist_image_le_eLipschitzConst_mul (hLip θ) A.nonempty B.nonempty).trans ?_
  rw [← ClosedBoundeds.edist_eq]; gcongr; exact le_iSup (fun η ↦ eLipschitzConst (ψ η)) θ

/-- If `ψ` is bounded and hyperbolic with contraction factor `r < 1`, then
`Dynamics.closedBoundedHutchinsonOp ψ hψ` is a Banach contraction with factor `r` on
`Metric.ClosedBoundeds X`. -/
theorem contractingWith_closedBoundedHutchinsonOp {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    ContractingWith r (closedBoundedHutchinsonOp ψ hψ) :=
  ⟨hr.lt_one, lipschitzWith_closedBoundedHutchinsonOp hψ hr.lipschitzWith⟩

/-- Hausdorff distance contraction inequality for `Dynamics.closedBoundedHutchinsonOp` under
`Dynamics.IsHyperbolicIFSWith`. -/
theorem dist_closedBoundedHutchinsonOp_le {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) (A B : ClosedBoundeds X) :
    dist (closedBoundedHutchinsonOp ψ hψ A) (closedBoundedHutchinsonOp ψ hψ B) ≤ r * dist A B :=
  (lipschitzWith_closedBoundedHutchinsonOp hψ hr.lipschitzWith).dist_le_mul A B

end ClosedBoundedHutchinsonOp

section IIFSAttractor

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

private lemma completeSpace_closedBoundeds {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (ClosedBoundeds X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete
    ((ClosedBoundeds.isometry_toCloseds (X := X)).lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.mp hS 1 zero_lt_one
  have hed : hausdorffEDist (u N : Set X) (S : Set X) < 1 := hN N le_rfl
  have hne : (S : Set X).Nonempty := nonempty_of_hausdorffEDist_ne_top (u N).nonempty hed.ne_top
  obtain ⟨x₀, _⟩ := (u N).nonempty
  obtain ⟨R, hR⟩ := (u N).isBounded.subset_closedBall x₀
  have hbdd : Bornology.IsBounded (S : Set X) := by
    refine (isBounded_closedBall (x := x₀) (r := 1 + R)).subset fun z hz ↦ ?_
    have hed' : hausdorffEDist (S : Set X) (u N : Set X) < 1 := by rwa [hausdorffEDist_comm]
    obtain ⟨y, hy, hzy⟩ := exists_edist_lt_of_hausdorffEDist_lt hz hed'
    have hzy_real : dist z y ≤ 1 := by
      rw [dist_edist]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top hzy.le
    exact mem_closedBall.mpr ((dist_triangle z y x₀).trans (add_le_add hzy_real (hR hy)))
  let A : ClosedBoundeds X := ⟨S, isClosedBounded_iff.mpr ⟨hne, S.isClosed, hbdd⟩⟩
  have hA : A.toCloseds = S := Closeds.ext rfl
  rw [← hA] at hS
  exact ⟨A, EMetric.tendsto_atTop.mpr fun ε hε ↦ EMetric.tendsto_atTop.mp hS ε hε⟩

variable {Θ X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty Θ]

/-- Existence and uniqueness of the closed-bounded attractor (Gwóźdź-Łukawska–Jachymski, Dumitru):
for every bounded hyperbolic IFS `ψ : Θ → X → X` on a nonempty complete metric space `X`,
`Dynamics.closedBoundedHutchinsonOp ψ hψ` admits a unique fixed point in `Metric.ClosedBoundeds X`.
-/
theorem existsUnique_fixedPoint_closedBoundedHutchinsonOp {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    ∃! A : ClosedBoundeds X, closedBoundedHutchinsonOp ψ hψ A = A := by
  have : CompleteSpace (ClosedBoundeds X) := completeSpace_closedBoundeds
  have hc := contractingWith_closedBoundedHutchinsonOp hψ hr
  exact ⟨ContractingWith.fixedPoint _ hc, hc.fixedPoint_isFixedPt,
    fun _ hA ↦ hc.fixedPoint_unique hA⟩

/-- The unique closed-bounded attractor $A_\psi \in CB(X)$ of a bounded hyperbolic infinite iterated
function system `ψ : Θ → X → X` with contraction factor `r < 1` on a nonempty complete metric space.
-/
noncomputable def iifsAttractor {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) : ClosedBoundeds X :=
  (existsUnique_fixedPoint_closedBoundedHutchinsonOp hψ hr).choose

lemma iifsAttractor_def {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    iifsAttractor hψ hr = (existsUnique_fixedPoint_closedBoundedHutchinsonOp hψ hr).choose := rfl

/-- Factor-independent closed-bounded attractor of a bounded hyperbolic IFS `ψ : Θ → X → X`. -/
noncomputable def IsHyperbolicIFS.iifsAttractor {ψ : Θ → X → X}
    (hw : IsHyperbolicIFS ψ) (hψ : IsBoundedIFS ψ) : ClosedBoundeds X :=
  Dynamics.iifsAttractor hψ hw.choose_spec

lemma IsHyperbolicIFS.iifsAttractor_def {ψ : Θ → X → X}
    (hw : IsHyperbolicIFS ψ) (hψ : IsBoundedIFS ψ) :
    hw.iifsAttractor hψ = Dynamics.iifsAttractor hψ hw.choose_spec := rfl

/-- `Dynamics.iifsAttractor hψ hr` is a fixed point of `Dynamics.closedBoundedHutchinsonOp ψ hψ`. -/
@[simp, grind =] theorem closedBoundedHutchinsonOp_iifsAttractor {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    closedBoundedHutchinsonOp ψ hψ (iifsAttractor hψ hr) = iifsAttractor hψ hr :=
  (existsUnique_fixedPoint_closedBoundedHutchinsonOp hψ hr).choose_spec.1

/-- Set-level self-similarity of `Dynamics.iifsAttractor`: `closure (⋃ θ, ψ θ '' A_ψ) = A_ψ`. -/
theorem closure_iUnion_image_iifsAttractor {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    closure (⋃ θ : Θ, ψ θ '' (iifsAttractor hψ hr : Set X)) = (iifsAttractor hψ hr : Set X) :=
  congrArg SetLike.coe (closedBoundedHutchinsonOp_iifsAttractor hψ hr)

/-- Uniqueness characterization of `Dynamics.iifsAttractor`: any fixed point of
`Dynamics.closedBoundedHutchinsonOp ψ hψ` equals `Dynamics.iifsAttractor hψ hr`. -/
theorem eq_iifsAttractor_of_fixed {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) {A : ClosedBoundeds X}
    (hA : closedBoundedHutchinsonOp ψ hψ A = A) : A = iifsAttractor hψ hr :=
  (existsUnique_fixedPoint_closedBoundedHutchinsonOp hψ hr).choose_spec.2 A hA

/-- Agreement of `Dynamics.iifsAttractor` with `Dynamics.IsHyperbolicIFS.iifsAttractor`. -/
theorem iifsAttractor_eq {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    iifsAttractor hψ hr = hr.isHyperbolicIFS.iifsAttractor hψ :=
  eq_iifsAttractor_of_fixed hψ hr.isHyperbolicIFS.choose_spec
    (closedBoundedHutchinsonOp_iifsAttractor hψ hr)

@[simp, grind =] lemma IsHyperbolicIFS.closedBoundedHutchinsonOp_iifsAttractor {ψ : Θ → X → X}
    (hw : IsHyperbolicIFS ψ) (hψ : IsBoundedIFS ψ) :
    closedBoundedHutchinsonOp ψ hψ (hw.iifsAttractor hψ) = hw.iifsAttractor hψ :=
  Dynamics.closedBoundedHutchinsonOp_iifsAttractor hψ hw.choose_spec

/-- Global Picard iterate convergence in `Metric.ClosedBoundeds X`: for every initial
`A₀ : ClosedBoundeds X`, the iterates `(closedBoundedHutchinsonOp ψ hψ)^[k] A₀` converge in
Hausdorff distance to `Dynamics.iifsAttractor hψ hr`. -/
theorem tendsto_iterate_closedBoundedHutchinsonOp {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) (A₀ : ClosedBoundeds X) :
    Tendsto (fun k ↦ (closedBoundedHutchinsonOp ψ hψ)^[k] A₀) atTop (𝓝 (iifsAttractor hψ hr)) := by
  have : CompleteSpace (ClosedBoundeds X) := completeSpace_closedBoundeds
  have hc := contractingWith_closedBoundedHutchinsonOp hψ hr
  rw [hc.fixedPoint_unique (closedBoundedHutchinsonOp_iifsAttractor hψ hr)]
  exact hc.tendsto_iterate_fixedPoint A₀

/-- Quantitative a priori Hausdorff error bound for iterates of `Dynamics.closedBoundedHutchinsonOp`
converging to `Dynamics.iifsAttractor`. -/
theorem dist_iterate_closedBoundedHutchinsonOp_le {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) (A₀ : ClosedBoundeds X) (k : ℕ) :
    dist ((closedBoundedHutchinsonOp ψ hψ)^[k] A₀) (iifsAttractor hψ hr) ≤
      (r : ℝ) ^ k / (1 - (r : ℝ)) * dist A₀ (closedBoundedHutchinsonOp ψ hψ A₀) := by
  have : CompleteSpace (ClosedBoundeds X) := completeSpace_closedBoundeds
  have hc := contractingWith_closedBoundedHutchinsonOp hψ hr
  rw [hc.fixedPoint_unique (closedBoundedHutchinsonOp_iifsAttractor hψ hr)]
  exact (hc.apriori_dist_iterate_fixedPoint_le A₀ k).trans_eq (by ring)

/-- Finite-IFS compatibility bridge: when `[Finite Θ]`, the closed-bounded IIFS attractor
`Dynamics.iifsAttractor hψ hr` coincides with the classical compact Hutchinson–Barnsley attractor
`hr.attractor.toClosedBoundeds`. -/
theorem iifsAttractor_eq_toClosedBoundeds_attractor [Finite Θ] {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) :
    iifsAttractor hψ hr = hr.attractor.toClosedBoundeds := by
  symm; refine eq_iifsAttractor_of_fixed hψ hr (ClosedBoundeds.coe_injective ?_)
  rw [coe_closedBoundedHutchinsonOp, NonemptyCompacts.coe_toClosedBoundeds, hr.attractor_eq,
    iUnion_image_attractor hr.isHyperbolicIFS]
  exact hr.isHyperbolicIFS.attractor.isCompact.isClosed.closure_eq

end IIFSAttractor

/-! ### Part 3: Infinite Matkowski Function Systems and Infinite-Order $\mathrm{GIFS}_\infty$ -/

section MatkowskiFunctionSystem

open Set Filter TopologicalSpace Metric
open scoped Topology

section Defs

variable {ℱ X : Type*} [PseudoMetricSpace X] {m : ℕ}

/-- An indexed family `f : ℱ → (Fin m → X) → X` is an *infinite Matkowski function system of order
`m` with comparison function `φ`* (Dumitru–Ioana–Sfetcu–Strobin) if `f` is a uniform `φ`-contraction
family and `closure (Set.multiStepHutchinsonOp f (fun i ↦ K i))` is compact for every `m`-tuple
`K : Fin m → NonemptyCompacts X`. -/
def IsMatkowskiFunctionSystem (φ : ℝ → ℝ) (f : ℱ → (Fin m → X) → X) : Prop :=
  IsUniformMultiPhiContraction φ f ∧
    ∀ K : Fin m → NonemptyCompacts X,
      IsCompact (closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X))))

lemma isMatkowskiFunctionSystem_def (φ : ℝ → ℝ) (f : ℱ → (Fin m → X) → X) :
    IsMatkowskiFunctionSystem φ f = (IsUniformMultiPhiContraction φ f ∧
      ∀ K : Fin m → NonemptyCompacts X,
        IsCompact (closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X))))) := rfl

@[simp, grind =] lemma isMatkowskiFunctionSystem_iff {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X} :
    IsMatkowskiFunctionSystem φ f ↔ IsUniformMultiPhiContraction φ f ∧
      ∀ K : Fin m → NonemptyCompacts X,
        IsCompact (closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X)))) := Iff.rfl

lemma IsMatkowskiFunctionSystem.isUniformMultiPhiContraction {φ : ℝ → ℝ}
    {f : ℱ → (Fin m → X) → X} (hf : IsMatkowskiFunctionSystem φ f) :
    IsUniformMultiPhiContraction φ f := hf.1

lemma IsMatkowskiFunctionSystem.isComparisonFunction {φ : ℝ → ℝ}
    {f : ℱ → (Fin m → X) → X} (hf : IsMatkowskiFunctionSystem φ f) :
    IsComparisonFunction φ := hf.1.isComparisonFunction

lemma IsMatkowskiFunctionSystem.continuous {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) (F : ℱ) : Continuous (f F) := hf.1.continuous F

lemma IsMatkowskiFunctionSystem.isCompact_closure {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) (K : Fin m → NonemptyCompacts X) :
    IsCompact (closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X)))) := hf.2 K

/-- Over a finite index type `ℱ` on a Hausdorff pseudometric space `X`, every uniform
`φ`-contraction family satisfies `Dynamics.IsMatkowskiFunctionSystem`. -/
theorem IsUniformMultiPhiContraction.isMatkowskiFunctionSystem_of_finite [T2Space X] [Finite ℱ]
    {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X} (hf : IsUniformMultiPhiContraction φ f) :
    IsMatkowskiFunctionSystem φ f := by
  refine ⟨hf, fun K ↦ ?_⟩
  have hcomp : IsCompact (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X))) :=
    isCompact_iUnion fun F ↦
      (isCompact_univ_pi fun i ↦ (K i).isCompact).image (hf.continuous F)
  rwa [hcomp.isClosed.closure_eq]

/-- The compact-closure multi-step Hutchinson operator
$\mathcal{M}_f : (\mathrm{Fin}\,m \to \mathcal{K}(X)) \to \mathcal{K}(X)$ associated with an
infinite Matkowski function system over a nonempty index type `ℱ`. -/
def matkowskiHutchinsonOp [Nonempty ℱ] {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) (K : Fin m → NonemptyCompacts X) :
    NonemptyCompacts X where
  carrier := closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X)))
  isCompact' := hf.isCompact_closure K
  nonempty' :=
    let ⟨F₀⟩ := ‹Nonempty ℱ›
    (((Set.univ_pi_nonempty_iff.mpr fun i ↦ (K i).nonempty).image (f F₀)).mono
      (Set.image_pi_subset_multiStepHutchinsonOp f (fun i ↦ (K i : Set X)) F₀)).closure

lemma matkowskiHutchinsonOp_def [Nonempty ℱ] {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) (K : Fin m → NonemptyCompacts X) :
    matkowskiHutchinsonOp hf K =
      ⟨⟨closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X))), hf.isCompact_closure K⟩,
        let ⟨F₀⟩ := ‹Nonempty ℱ›
        (((Set.univ_pi_nonempty_iff.mpr fun i ↦ (K i).nonempty).image (f F₀)).mono
          (Set.image_pi_subset_multiStepHutchinsonOp f (fun i ↦ (K i : Set X)) F₀)).closure⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_matkowskiHutchinsonOp [Nonempty ℱ] {φ : ℝ → ℝ}
    {f : ℱ → (Fin m → X) → X} (hf : IsMatkowskiFunctionSystem φ f)
    (K : Fin m → NonemptyCompacts X) :
    (matkowskiHutchinsonOp hf K : Set X) =
      closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X))) := rfl

@[grind =] lemma mem_matkowskiHutchinsonOp_iff [Nonempty ℱ] {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    {hf : IsMatkowskiFunctionSystem φ f} {K : Fin m → NonemptyCompacts X} {x : X} :
    x ∈ matkowskiHutchinsonOp hf K ↔
      x ∈ closure (Set.multiStepHutchinsonOp f (fun i ↦ (K i : Set X))) := Iff.rfl

lemma matkowskiHutchinsonOp_mono [Nonempty ℱ] {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) {K L : Fin m → NonemptyCompacts X}
    (hKL : ∀ i : Fin m, K i ≤ L i) : matkowskiHutchinsonOp hf K ≤ matkowskiHutchinsonOp hf L :=
  closure_mono (Set.multiStepHutchinsonOp_mono f hKL)

end Defs

section Attractor

variable {ℱ X : Type*} [MetricSpace X] [Nonempty ℱ] {m : ℕ}

/-- For an infinite Matkowski function system `hf : IsMatkowskiFunctionSystem φ f` on a metric space
`X`, `Dynamics.matkowskiHutchinsonOp hf` is a multi-step `φ`-contraction on
`TopologicalSpace.NonemptyCompacts X`. -/
theorem isMultiStepPhiContraction_matkowskiHutchinsonOp {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) :
    IsMultiStepPhiContraction φ (matkowskiHutchinsonOp hf) := by
  refine isMultiStepPhiContraction_iff.mpr ⟨hf.isComparisonFunction, fun K L ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_matkowskiHutchinsonOp,
    coe_matkowskiHutchinsonOp, Metric.hausdorffDist_closure,
    Set.multiStepHutchinsonOp_apply, Set.multiStepHutchinsonOp_apply]
  refine Metric.hausdorffDist_iUnion_le_of_le
    (fun F ↦ (Set.univ_pi_nonempty_iff.mpr fun i ↦ (K i).nonempty).image (f F))
    (fun F ↦ (Set.univ_pi_nonempty_iff.mpr fun i ↦ (L i).nonempty).image (f F))
    (fun F ↦ ((isCompact_univ_pi fun i ↦ (K i).isCompact).image (hf.continuous F)).isBounded)
    (fun F ↦ ((isCompact_univ_pi fun i ↦ (L i).isCompact).image (hf.continuous F)).isBounded)
    (hf.isComparisonFunction.apply_nonneg dist_nonneg) fun F ↦ ?_
  exact (hf.isUniformMultiPhiContraction.isMultiStepPhiContraction F).hausdorffDist_image_pi_le
    (fun i ↦ (K i).isCompact) (fun i ↦ (L i).isCompact) (fun i ↦ (K i).nonempty)
    (fun i ↦ (L i).nonempty) dist_nonneg
    fun i ↦ by rw [← TopologicalSpace.NonemptyCompacts.dist_eq]; exact dist_le_pi_dist K L i

variable [CompleteSpace X] [Nonempty X]

/-- Existence and uniqueness of the proper compact attractor (Dumitru–Ioana–Sfetcu–Strobin): on a
nonempty complete metric space `X`, `Dynamics.matkowskiHutchinsonOp hf` admits a unique Prešić fixed
point in `TopologicalSpace.NonemptyCompacts X`. -/
theorem existsUnique_fixedPoint_matkowskiHutchinsonOp {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) :
    ∃! A : NonemptyCompacts X, matkowskiHutchinsonOp hf (fun _ ↦ A) = A := by
  simpa only [isPresicFixedPoint_iff] using
    (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).existsUnique_isPresicFixedPoint

/-- The unique nonempty compact attractor $A_f \in \mathcal{K}(X)$ of an infinite Matkowski function
system `hf : IsMatkowskiFunctionSystem φ f` on a nonempty complete metric space `X`. -/
noncomputable def matkowskiSystemAttractor {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) : NonemptyCompacts X :=
  (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).fixedPoint

lemma matkowskiSystemAttractor_def {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) :
    matkowskiSystemAttractor hf =
      (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).fixedPoint := rfl

/-- Prešić self-similarity equation for `Dynamics.matkowskiSystemAttractor`. -/
@[simp, grind =] theorem matkowskiHutchinsonOp_const_matkowskiSystemAttractor {φ : ℝ → ℝ}
    {f : ℱ → (Fin m → X) → X} (hf : IsMatkowskiFunctionSystem φ f) :
    matkowskiHutchinsonOp hf (fun _ ↦ matkowskiSystemAttractor hf) = matkowskiSystemAttractor hf :=
  isPresicFixedPoint_iff.mp
    (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).isPresicFixedPoint_fixedPoint

/-- Set-level self-similarity of `Dynamics.matkowskiSystemAttractor`. -/
theorem closure_multiStepHutchinsonOp_matkowskiSystemAttractor {φ : ℝ → ℝ}
    {f : ℱ → (Fin m → X) → X} (hf : IsMatkowskiFunctionSystem φ f) :
    closure (Set.multiStepHutchinsonOp f (fun _ ↦ (matkowskiSystemAttractor hf : Set X))) =
      (matkowskiSystemAttractor hf : Set X) :=
  congrArg SetLike.coe (matkowskiHutchinsonOp_const_matkowskiSystemAttractor hf)

/-- Uniqueness characterization of `Dynamics.matkowskiSystemAttractor`. -/
theorem eq_matkowskiSystemAttractor_of_fixed {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) {A : NonemptyCompacts X}
    (hA : matkowskiHutchinsonOp hf (fun _ ↦ A) = A) : A = matkowskiSystemAttractor hf :=
  (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).eq_fixedPoint_of_isPresicFixedPoint
    (isPresicFixedPoint_iff.mpr hA)

/-- Diagonal iterate convergence in `NonemptyCompacts X` to `Dynamics.matkowskiSystemAttractor`. -/
theorem tendsto_iterate_presicDiag_matkowskiHutchinsonOp {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) (K₀ : NonemptyCompacts X) :
    Tendsto (fun k ↦ (presicDiag (matkowskiHutchinsonOp hf))^[k] K₀)
      atTop (𝓝 (matkowskiSystemAttractor hf)) :=
  (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).tendsto_iterate_presicDiag K₀

/-- Multi-step `presicSeq` convergence to `Dynamics.matkowskiSystemAttractor` for `m ≥ 1` and any
initial tuple `K : Fin m → NonemptyCompacts X`. -/
theorem tendsto_presicSeq_matkowskiHutchinsonOp [NeZero m] {φ : ℝ → ℝ} {f : ℱ → (Fin m → X) → X}
    (hf : IsMatkowskiFunctionSystem φ f) (K : Fin m → NonemptyCompacts X) :
    Tendsto (presicSeq (matkowskiHutchinsonOp hf) K) atTop (𝓝 (matkowskiSystemAttractor hf)) :=
  (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).tendsto_presicSeq K

/-- Block error bound along `presicSeq` for an infinite Matkowski function system (`m ≥ 1`). -/
theorem dist_presicSeq_matkowskiSystemAttractor_le [NeZero m] {φ : ℝ → ℝ}
    {f : ℱ → (Fin m → X) → X} (hf : IsMatkowskiFunctionSystem φ f)
    (K : Fin m → NonemptyCompacts X) (n : ℕ) :
    dist (presicSeq (matkowskiHutchinsonOp hf) K n) (matkowskiSystemAttractor hf) ≤
      (φ^[n / m]) (multiStepInitDist K (matkowskiSystemAttractor hf)) :=
  (isMultiStepPhiContraction_matkowskiHutchinsonOp hf).dist_presicSeq_fixedPoint_le K n

end Attractor

end MatkowskiFunctionSystem

section InfOrderGIFS

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology BoundedContinuousFunction

section BoundedSeqProduct

variable {X : Type*} [MetricSpace X]

/-- The bounded sequence product $\Pi_\infty(K) = \{x \in \ell_\infty(X) \mid \forall k, x_k \in
K_k\}$ associated with a bounded sequence of nonempty compact subsets
`K : ℕ →ᵇ NonemptyCompacts X`. -/
def infProdBoundedSeq (K : ℕ →ᵇ NonemptyCompacts X) : Set (ℕ →ᵇ X) :=
  {x : ℕ →ᵇ X | ∀ k : ℕ, x k ∈ K k}

lemma infProdBoundedSeq_def (K : ℕ →ᵇ NonemptyCompacts X) :
    infProdBoundedSeq K = {x : ℕ →ᵇ X | ∀ k : ℕ, x k ∈ K k} := rfl

@[simp, grind =] lemma mem_infProdBoundedSeq_iff {K : ℕ →ᵇ NonemptyCompacts X} {x : ℕ →ᵇ X} :
    x ∈ infProdBoundedSeq K ↔ ∀ k : ℕ, x k ∈ K k := Iff.rfl

/-- For any bounded sequence of nonempty compact sets `K : ℕ →ᵇ NonemptyCompacts X`, the union
`⋃ k : ℕ, (K k : Set X)` is bounded in `X`. -/
theorem isBounded_iUnion_coe_boundedCompacts (K : ℕ →ᵇ NonemptyCompacts X) :
    Bornology.IsBounded (⋃ k : ℕ, (K k : Set X)) := by
  obtain ⟨C, hC⟩ := K.bounded
  obtain ⟨x₀, hx₀⟩ := (K 0).nonempty
  refine (isBounded_closedBall (x := x₀) (r := C + diam (K 0 : Set X))).subset ?_
  rintro z ⟨_, ⟨k, rfl⟩, hzk⟩
  obtain ⟨y, hy, hzy⟩ := (K 0).isCompact.exists_infDist_eq_dist (K 0).nonempty z
  have hfin : hausdorffEDist (K k : Set X) (K 0 : Set X) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (K k).nonempty (K 0).nonempty
      (K k).isCompact.isBounded (K 0).isCompact.isBounded
  have hzy_le : dist z y ≤ C :=
    (hzy.symm.le.trans (infDist_le_hausdorffDist_of_mem hzk hfin)).trans (hC k 0)
  exact mem_closedBall.mpr ((dist_triangle z y x₀).trans
    (add_le_add hzy_le (dist_le_diam_of_mem (K 0).isCompact.isBounded hy hx₀)))

/-- Every sequence `g : ℕ → X` satisfying `∀ k, g k ∈ K k` for `K : ℕ →ᵇ NonemptyCompacts X` is
bounded and hence defines a member of `ℕ →ᵇ X`. -/
noncomputable def mkOfMemCompacts (K : ℕ →ᵇ NonemptyCompacts X) (g : ℕ → X)
    (hg : ∀ k : ℕ, g k ∈ K k) : ℕ →ᵇ X :=
  let h := isBounded_range_iff.mp ((isBounded_iUnion_coe_boundedCompacts K).subset
    (by rintro _ ⟨k, rfl⟩; exact mem_iUnion.mpr ⟨k, hg k⟩))
  BoundedContinuousFunction.mkOfDiscrete g h.choose h.choose_spec

@[simp, grind =] lemma mkOfMemCompacts_apply (K : ℕ →ᵇ NonemptyCompacts X) (g : ℕ → X)
    (hg : ∀ k : ℕ, g k ∈ K k) (k : ℕ) : mkOfMemCompacts K g hg k = g k := rfl

lemma mkOfMemCompacts_mem_infProdBoundedSeq (K : ℕ →ᵇ NonemptyCompacts X) (g : ℕ → X)
    (hg : ∀ k : ℕ, g k ∈ K k) : mkOfMemCompacts K g hg ∈ infProdBoundedSeq K := hg

/-- For every `K : ℕ →ᵇ NonemptyCompacts X`, `Dynamics.infProdBoundedSeq K` is nonempty. -/
theorem infProdBoundedSeq_nonempty (K : ℕ →ᵇ NonemptyCompacts X) :
    (infProdBoundedSeq K).Nonempty := by
  choose g hg using fun k : ℕ ↦ (K k).nonempty
  exact ⟨mkOfMemCompacts K g hg, mkOfMemCompacts_mem_infProdBoundedSeq K g hg⟩

/-- For every `K : ℕ →ᵇ NonemptyCompacts X`, `Dynamics.infProdBoundedSeq K` is a bounded subset of
`ℕ →ᵇ X`. -/
theorem isBounded_infProdBoundedSeq (K : ℕ →ᵇ NonemptyCompacts X) :
    Bornology.IsBounded (infProdBoundedSeq K) := by
  obtain ⟨C, hC⟩ := isBounded_iff.mp (isBounded_iUnion_coe_boundedCompacts K)
  refine isBounded_iff.mpr ⟨max C 0, fun x hx y hy ↦
    (BoundedContinuousFunction.dist_le (le_max_right C 0)).mpr fun k ↦
      (hC (mem_iUnion.mpr ⟨k, hx k⟩) (mem_iUnion.mpr ⟨k, hy k⟩)).trans (le_max_left C 0)⟩

/-- Extended Hausdorff nonexpansiveness of `Dynamics.infProdBoundedSeq`:
`hausdorffEDist (infProdBoundedSeq K) (infProdBoundedSeq L) ≤ edist K L`. -/
theorem hausdorffEDist_infProdBoundedSeq_le (K L : ℕ →ᵇ NonemptyCompacts X) :
    hausdorffEDist (infProdBoundedSeq K) (infProdBoundedSeq L) ≤ edist K L := by
  have step : ∀ (M N : ℕ →ᵇ NonemptyCompacts X) (x : ℕ →ᵇ X), x ∈ infProdBoundedSeq M →
      ∃ y ∈ infProdBoundedSeq N, edist x y ≤ edist M N := by
    intro M N x hx
    have hex : ∀ k : ℕ, ∃ z ∈ N k, dist (x k) z ≤ dist M N := fun k ↦ by
      obtain ⟨z, hz, hxz⟩ := (N k).isCompact.exists_infDist_eq_dist (N k).nonempty (x k)
      have hfin : hausdorffEDist (M k : Set X) (N k : Set X) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded (M k).nonempty (N k).nonempty
          (M k).isCompact.isBounded (N k).isCompact.isBounded
      exact ⟨z, hz, (hxz.symm.le.trans (infDist_le_hausdorffDist_of_mem (hx k) hfin)).trans
        (BoundedContinuousFunction.dist_coe_le_dist (f := M) (g := N) k)⟩
    choose g hg_mem hg_dist using hex
    refine ⟨mkOfMemCompacts N g hg_mem, mkOfMemCompacts_mem_infProdBoundedSeq N g hg_mem, ?_⟩
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal ((BoundedContinuousFunction.dist_le dist_nonneg).mpr hg_dist)
  refine hausdorffEDist_le_of_mem_edist (step K L) fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := step L K y hy
  exact ⟨x, hx, edist_comm L K ▸ hxy⟩

/-- Real Hausdorff nonexpansiveness of `Dynamics.infProdBoundedSeq`:
`hausdorffDist (infProdBoundedSeq K) (infProdBoundedSeq L) ≤ dist K L`. -/
theorem hausdorffDist_infProdBoundedSeq_le (K L : ℕ →ᵇ NonemptyCompacts X) :
    hausdorffDist (infProdBoundedSeq K) (infProdBoundedSeq L) ≤ dist K L := by
  rw [hausdorffDist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top K L) (hausdorffEDist_infProdBoundedSeq_le K L)

/-- The constant bounded sequence `k ↦ A` in `ℕ →ᵇ NonemptyCompacts X`. -/
noncomputable def constBoundedCompacts (A : NonemptyCompacts X) : ℕ →ᵇ NonemptyCompacts X :=
  BoundedContinuousFunction.const ℕ A

lemma constBoundedCompacts_def (A : NonemptyCompacts X) :
    constBoundedCompacts A = BoundedContinuousFunction.const ℕ A := rfl

@[simp, grind =] lemma constBoundedCompacts_apply (A : NonemptyCompacts X) (k : ℕ) :
    constBoundedCompacts A k = A := rfl

@[simp] lemma infProdBoundedSeq_constBoundedCompacts (A : NonemptyCompacts X) :
    infProdBoundedSeq (constBoundedCompacts A) = {x : ℕ →ᵇ X | ∀ k : ℕ, x k ∈ A} := rfl

/-- `Dynamics.constBoundedCompacts` preserves `dist`. -/
@[simp] theorem dist_constBoundedCompacts (A B : NonemptyCompacts X) :
    dist (constBoundedCompacts A) (constBoundedCompacts B) = dist A B :=
  le_antisymm ((BoundedContinuousFunction.dist_le dist_nonneg).mpr fun _ ↦ le_rfl)
    (BoundedContinuousFunction.dist_coe_le_dist
      (f := constBoundedCompacts A) (g := constBoundedCompacts B) 0)

/-- `Dynamics.constBoundedCompacts` preserves `edist`. -/
@[simp] theorem edist_constBoundedCompacts (A B : NonemptyCompacts X) :
    edist (constBoundedCompacts A) (constBoundedCompacts B) = edist A B := by
  rw [edist_dist, edist_dist, dist_constBoundedCompacts]

end BoundedSeqProduct

section InfOrderAttractor

variable {ι X : Type*} [MetricSpace X]

/-- An indexed family `f : ι → (ℕ →ᵇ X) → X` is an *infinite-order generalized iterated function
system ($\mathrm{GIFS}_\infty$) with contraction factor `r`* (Secelean, Maślanka) if `r < 1`, each
`f j` is `r`-Lipschitz on `ℕ →ᵇ X`, and `closure (f j '' infProdBoundedSeq K)` is compact for every
`K : ℕ →ᵇ NonemptyCompacts X` and `j : ι`. -/
def IsInfOrderGIFSWith (r : ℝ≥0) (f : ι → (ℕ →ᵇ X) → X) : Prop :=
  r < 1 ∧ (∀ j : ι, LipschitzWith r (f j)) ∧
    ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι), IsCompact (closure (f j '' infProdBoundedSeq K))

lemma isInfOrderGIFSWith_def (r : ℝ≥0) (f : ι → (ℕ →ᵇ X) → X) :
    IsInfOrderGIFSWith r f = (r < 1 ∧ (∀ j : ι, LipschitzWith r (f j)) ∧
      ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
        IsCompact (closure (f j '' infProdBoundedSeq K))) := rfl

@[simp, grind =] lemma isInfOrderGIFSWith_iff {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X} :
    IsInfOrderGIFSWith r f ↔ r < 1 ∧ (∀ j : ι, LipschitzWith r (f j)) ∧
      ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
        IsCompact (closure (f j '' infProdBoundedSeq K)) := Iff.rfl

lemma IsInfOrderGIFSWith.lt_one {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) : r < 1 := hf.1

lemma IsInfOrderGIFSWith.lipschitzWith {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) (j : ι) : LipschitzWith r (f j) := hf.2.1 j

lemma IsInfOrderGIFSWith.continuous {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) (j : ι) : Continuous (f j) := (hf.lipschitzWith j).continuous

lemma IsInfOrderGIFSWith.isCompact_closure {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) (K : ℕ →ᵇ NonemptyCompacts X) (j : ι) :
    IsCompact (closure (f j '' infProdBoundedSeq K)) := hf.2.2 K j

/-- An indexed family `f : ι → (ℕ →ᵇ X) → X` is an *infinite-order generalized iterated function
system* ($\mathrm{GIFS}_\infty$) if it satisfies `Dynamics.IsInfOrderGIFSWith r f` for some
contraction factor `r < 1`. -/
def IsInfOrderGIFS (f : ι → (ℕ →ᵇ X) → X) : Prop := ∃ r : ℝ≥0, IsInfOrderGIFSWith r f

lemma isInfOrderGIFS_def (f : ι → (ℕ →ᵇ X) → X) :
    IsInfOrderGIFS f = ∃ r : ℝ≥0, IsInfOrderGIFSWith r f := rfl

@[simp, grind =] lemma isInfOrderGIFS_iff {f : ι → (ℕ →ᵇ X) → X} :
    IsInfOrderGIFS f ↔ ∃ r : ℝ≥0, IsInfOrderGIFSWith r f := Iff.rfl

lemma IsInfOrderGIFSWith.isInfOrderGIFS {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) : IsInfOrderGIFS f := ⟨r, hf⟩

lemma IsInfOrderGIFS.isCompact_closure {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFS f) (K : ℕ →ᵇ NonemptyCompacts X) (j : ι) :
    IsCompact (closure (f j '' infProdBoundedSeq K)) := hf.choose_spec.isCompact_closure K j

/-- On any proper metric space `X` (e.g. $\mathbb{R}^d$), every family `f : ι → (ℕ →ᵇ X) → X` of
`r`-Lipschitz maps with `r < 1` automatically satisfies `Dynamics.IsInfOrderGIFSWith r f`. -/
theorem isInfOrderGIFSWith_of_properSpace [ProperSpace X] {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hr : r < 1) (hf : ∀ j : ι, LipschitzWith r (f j)) : IsInfOrderGIFSWith r f :=
  ⟨hr, hf, fun K j ↦ ((hf j).isBounded_image (isBounded_infProdBoundedSeq K)).isCompact_closure⟩

variable [Finite ι] [Nonempty ι]

/-- The infinite-order diagonal operator $\mathcal{D}_f : \mathcal{K}(X) \to \mathcal{K}(X)$ mapping
`A : NonemptyCompacts X` to `⋃ j : ι, closure (f j '' infProdBoundedSeq (constBoundedCompacts A))`.
-/
noncomputable def infOrderDiagOp (f : ι → (ℕ →ᵇ X) → X)
    (hcomp : ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
      IsCompact (closure (f j '' infProdBoundedSeq K)))
    (A : NonemptyCompacts X) : NonemptyCompacts X where
  carrier := ⋃ j : ι, closure (f j '' infProdBoundedSeq (constBoundedCompacts A))
  isCompact' := isCompact_iUnion fun j ↦ hcomp (constBoundedCompacts A) j
  nonempty' :=
    let ⟨j₀⟩ := ‹Nonempty ι›
    (((infProdBoundedSeq_nonempty (constBoundedCompacts A)).image (f j₀)).closure).mono
      (subset_iUnion (fun j ↦ closure (f j '' infProdBoundedSeq (constBoundedCompacts A))) j₀)

lemma infOrderDiagOp_def (f : ι → (ℕ →ᵇ X) → X)
    (hcomp : ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
      IsCompact (closure (f j '' infProdBoundedSeq K)))
    (A : NonemptyCompacts X) :
    infOrderDiagOp f hcomp A =
      ⟨⟨⋃ j : ι, closure (f j '' infProdBoundedSeq (constBoundedCompacts A)),
          isCompact_iUnion fun j ↦ hcomp (constBoundedCompacts A) j⟩,
        let ⟨j₀⟩ := ‹Nonempty ι›
        (((infProdBoundedSeq_nonempty (constBoundedCompacts A)).image (f j₀)).closure).mono
          (subset_iUnion
            (fun j ↦ closure (f j '' infProdBoundedSeq (constBoundedCompacts A))) j₀)⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_infOrderDiagOp (f : ι → (ℕ →ᵇ X) → X)
    (hcomp : ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
      IsCompact (closure (f j '' infProdBoundedSeq K)))
    (A : NonemptyCompacts X) :
    (infOrderDiagOp f hcomp A : Set X) =
      ⋃ j : ι, closure (f j '' infProdBoundedSeq (constBoundedCompacts A)) := rfl

@[grind =] lemma mem_infOrderDiagOp_iff {f : ι → (ℕ →ᵇ X) → X}
    {hcomp : ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
      IsCompact (closure (f j '' infProdBoundedSeq K))}
    {A : NonemptyCompacts X} {x : X} :
    x ∈ infOrderDiagOp f hcomp A ↔
      ∃ j : ι, x ∈ closure (f j '' infProdBoundedSeq (constBoundedCompacts A)) := by
  simp [← SetLike.mem_coe]

lemma infOrderDiagOp_mono (f : ι → (ℕ →ᵇ X) → X)
    (hcomp : ∀ (K : ℕ →ᵇ NonemptyCompacts X) (j : ι),
      IsCompact (closure (f j '' infProdBoundedSeq K)))
    {A B : NonemptyCompacts X} (hAB : A ≤ B) :
    infOrderDiagOp f hcomp A ≤ infOrderDiagOp f hcomp B :=
  iUnion_mono fun _ ↦ closure_mono (image_mono fun _ hx k ↦ hAB (hx k))

/-- If `hf : IsInfOrderGIFSWith r f`, then `Dynamics.infOrderDiagOp` is `r`-Lipschitz on
`TopologicalSpace.NonemptyCompacts X`. -/
theorem lipschitzWith_infOrderDiagOp {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) :
    LipschitzWith r (infOrderDiagOp f hf.isCompact_closure) := fun A B ↦ by
  rw [NonemptyCompacts.edist_eq, coe_infOrderDiagOp, coe_infOrderDiagOp]
  refine hausdorffEDist_iUnion_le.trans (iSup_le fun j ↦ ?_)
  rw [hausdorffEDist_closure]
  calc hausdorffEDist (f j '' infProdBoundedSeq (constBoundedCompacts A))
          (f j '' infProdBoundedSeq (constBoundedCompacts B))
      ≤ r * hausdorffEDist (infProdBoundedSeq (constBoundedCompacts A))
          (infProdBoundedSeq (constBoundedCompacts B)) :=
        hausdorffEDist_image_le_of_nonempty (hf.lipschitzWith j)
          (infProdBoundedSeq_nonempty _) (infProdBoundedSeq_nonempty _)
    _ ≤ r * edist (constBoundedCompacts A) (constBoundedCompacts B) := by
        gcongr; exact hausdorffEDist_infProdBoundedSeq_le _ _
    _ = r * edist A B := by rw [edist_constBoundedCompacts]

/-- If `hf : IsInfOrderGIFSWith r f`, then `Dynamics.infOrderDiagOp` is a Banach contraction with
factor `r < 1` on `TopologicalSpace.NonemptyCompacts X`. -/
theorem contractingWith_infOrderDiagOp {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) :
    ContractingWith r (infOrderDiagOp f hf.isCompact_closure) :=
  ⟨hf.lt_one, lipschitzWith_infOrderDiagOp hf⟩

variable [CompleteSpace X] [Nonempty X]

/-- Existence and uniqueness of the infinite-order compact attractor (Secelean, Maślanka): for any
`hf : IsInfOrderGIFSWith r f` on a nonempty complete metric space `X`, `Dynamics.infOrderDiagOp` has
a unique fixed point in `TopologicalSpace.NonemptyCompacts X`. -/
theorem existsUnique_fixedPoint_infOrderDiagOp {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) :
    ∃! A : NonemptyCompacts X, infOrderDiagOp f hf.isCompact_closure A = A :=
  let hc := contractingWith_infOrderDiagOp hf
  ⟨ContractingWith.fixedPoint _ hc, hc.fixedPoint_isFixedPt, fun _ hA ↦ hc.fixedPoint_unique hA⟩

/-- The unique nonempty compact attractor $A_\infty \in \mathcal{K}(X)$ of an infinite-order
$\mathrm{GIFS}_\infty$ `hf : IsInfOrderGIFSWith r f`. -/
noncomputable def infOrderAttractor {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) : NonemptyCompacts X :=
  ContractingWith.fixedPoint (infOrderDiagOp f hf.isCompact_closure)
    (contractingWith_infOrderDiagOp hf)

lemma infOrderAttractor_def {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X} (hf : IsInfOrderGIFSWith r f) :
    infOrderAttractor hf = ContractingWith.fixedPoint (infOrderDiagOp f hf.isCompact_closure)
      (contractingWith_infOrderDiagOp hf) := rfl

/-- Factor-independent infinite-order attractor of `hg : IsInfOrderGIFS f`. -/
noncomputable def IsInfOrderGIFS.infOrderAttractor {f : ι → (ℕ →ᵇ X) → X}
    (hg : IsInfOrderGIFS f) : NonemptyCompacts X :=
  Dynamics.infOrderAttractor hg.choose_spec

/-- `Dynamics.infOrderAttractor hf` is fixed by `Dynamics.infOrderDiagOp`. -/
@[simp, grind =] theorem infOrderDiagOp_infOrderAttractor {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) :
    infOrderDiagOp f hf.isCompact_closure (infOrderAttractor hf) = infOrderAttractor hf :=
  ContractingWith.fixedPoint_isFixedPt (contractingWith_infOrderDiagOp hf)

/-- Explicit infinite-order self-similarity equation for `Dynamics.infOrderAttractor`. -/
theorem coe_infOrderAttractor_eq_iUnion_closure {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) :
    (infOrderAttractor hf : Set X) =
      ⋃ j : ι, closure (f j '' {x : ℕ →ᵇ X | ∀ k : ℕ, x k ∈ infOrderAttractor hf}) :=
  (congrArg SetLike.coe (infOrderDiagOp_infOrderAttractor hf)).symm

/-- Uniqueness characterization of `Dynamics.infOrderAttractor`. -/
theorem eq_infOrderAttractor_of_fixed {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) {A : NonemptyCompacts X}
    (hA : infOrderDiagOp f hf.isCompact_closure A = A) : A = infOrderAttractor hf :=
  ContractingWith.fixedPoint_unique (contractingWith_infOrderDiagOp hf) hA

/-- Agreement between `Dynamics.infOrderAttractor` and `Dynamics.IsInfOrderGIFS.infOrderAttractor`.
-/
theorem infOrderAttractor_eq {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X} (hf : IsInfOrderGIFSWith r f) :
    infOrderAttractor hf = hf.isInfOrderGIFS.infOrderAttractor :=
  eq_infOrderAttractor_of_fixed hf.isInfOrderGIFS.choose_spec (infOrderDiagOp_infOrderAttractor hf)

/-- Picard iterate convergence of `Dynamics.infOrderDiagOp` to `Dynamics.infOrderAttractor`. -/
theorem tendsto_iterate_infOrderDiagOp {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) (A₀ : NonemptyCompacts X) :
    Tendsto (fun n ↦ (infOrderDiagOp f hf.isCompact_closure)^[n] A₀)
      atTop (𝓝 (infOrderAttractor hf)) :=
  ContractingWith.tendsto_iterate_fixedPoint (contractingWith_infOrderDiagOp hf) A₀

/-- Geometric Hausdorff convergence bound for Picard iterates of `Dynamics.infOrderDiagOp`. -/
theorem dist_iterate_infOrderAttractor_le {r : ℝ≥0} {f : ι → (ℕ →ᵇ X) → X}
    (hf : IsInfOrderGIFSWith r f) (A₀ : NonemptyCompacts X) (n : ℕ) :
    dist ((infOrderDiagOp f hf.isCompact_closure)^[n] A₀) (infOrderAttractor hf) ≤
      (r : ℝ) ^ n * dist A₀ (infOrderAttractor hf) := by
  have hfix :
      (infOrderDiagOp f hf.isCompact_closure)^[n] (infOrderAttractor hf) = infOrderAttractor hf :=
    Function.IsFixedPt.iterate (infOrderDiagOp_infOrderAttractor hf) n
  simpa only [hfix, NNReal.coe_pow] using
    ((lipschitzWith_infOrderDiagOp hf).iterate n).dist_le_mul A₀ (infOrderAttractor hf)

end InfOrderAttractor

end InfOrderGIFS

/-! ### Concrete Countable and Infinite-Order Witnesses on $\mathbb{R}$ -/

section ConcreteWitnesses

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology BoundedContinuousFunction

/-- Countable harmonic infinite iterated function system on $\mathbb{R}$ defined by
$\psi_n(x) = \frac{1}{2}x + \frac{1}{n + 1}$ for $n \in \mathbb{N}$. -/
noncomputable def harmonicHalfIIFS (n : ℕ) (x : ℝ) : ℝ := x / 2 + 1 / ((n : ℝ) + 1)

lemma harmonicHalfIIFS_def :
    harmonicHalfIIFS = fun (n : ℕ) (x : ℝ) ↦ x / 2 + 1 / ((n : ℝ) + 1) := rfl

@[simp, grind =] lemma harmonicHalfIIFS_apply (n : ℕ) (x : ℝ) :
    harmonicHalfIIFS n x = x / 2 + 1 / ((n : ℝ) + 1) := rfl

/-- Positive witness: `Dynamics.harmonicHalfIIFS` on $\mathbb{R}$ is hyperbolic with contraction
factor `1 / 2`. -/
theorem isHyperbolicIFSWith_harmonicHalfIIFS : IsHyperbolicIFSWith (1 / 2) harmonicHalfIIFS := by
  refine isHyperbolicIFSWith_of_dist_le (r := 1 / 2) (by norm_num) (by norm_num) fun n x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, harmonicHalfIIFS_apply, harmonicHalfIIFS_apply]
  have hsub : x / 2 + 1 / ((n : ℝ) + 1) - (y / 2 + 1 / ((n : ℝ) + 1)) = (1 / 2) * (x - y) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- Positive witness: `Dynamics.harmonicHalfIIFS` on $\mathbb{R}$ is a bounded map family. -/
theorem isBoundedIFS_harmonicHalfIIFS : IsBoundedIFS harmonicHalfIIFS := by
  rw [isBoundedIFS_iff_isBounded_range_eval
    ⟨1 / 2, isHyperbolicIFSWith_harmonicHalfIIFS.lipschitzWith⟩ 0]
  refine (isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro _ ⟨n, rfl⟩; simp only [harmonicHalfIIFS_apply, zero_div, zero_add, mem_Icc]
  exact ⟨by positivity,
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩

/-- `0` belongs to `closedBoundedHutchinsonOp harmonicHalfIIFS _ (ClosedBoundeds.singleton 0)`. -/
theorem zero_mem_closedBoundedHutchinsonOp_harmonicHalfIIFS :
    (0 : ℝ) ∈ closedBoundedHutchinsonOp harmonicHalfIIFS isBoundedIFS_harmonicHalfIIFS
      (ClosedBoundeds.singleton 0) := by
  rw [mem_closedBoundedHutchinsonOp_iff]
  refine mem_closure_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n ↦ mem_iUnion.mpr ⟨n, 0, by simp, by simp [harmonicHalfIIFS_apply]⟩)

/-- Separation witness: the raw countable union `⋃ n : ℕ, harmonicHalfIIFS n '' {0}` is not closed
in $\mathbb{R}$, showing that closure in `Dynamics.closedBoundedHutchinsonOp` is essential. -/
theorem not_isClosed_iUnion_harmonicHalfIIFS_zero :
    ¬ IsClosed (⋃ n : ℕ, harmonicHalfIIFS n '' ({0} : Set ℝ)) := by
  intro hclosed
  have hcl := zero_mem_closedBoundedHutchinsonOp_harmonicHalfIIFS
  rw [mem_closedBoundedHutchinsonOp_iff, ClosedBoundeds.coe_singleton, hclosed.closure_eq] at hcl
  obtain ⟨_, ⟨n, rfl⟩, x, hx, hxn⟩ := hcl
  rw [mem_singleton_iff.mp hx, harmonicHalfIIFS_apply, zero_div, zero_add] at hxn
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Non-bounded countable contraction family on $\mathbb{R}$ defined by
$\tilde{\psi}_n(x) = \frac{1}{2}x + n$ for $n \in \mathbb{N}$. -/
noncomputable def unboundedShiftIFS (n : ℕ) (x : ℝ) : ℝ := x / 2 + (n : ℝ)

lemma unboundedShiftIFS_def : unboundedShiftIFS = fun (n : ℕ) (x : ℝ) ↦ x / 2 + (n : ℝ) := rfl

@[simp, grind =] lemma unboundedShiftIFS_apply (n : ℕ) (x : ℝ) :
    unboundedShiftIFS n x = x / 2 + (n : ℝ) := rfl

/-- `Dynamics.unboundedShiftIFS` on $\mathbb{R}$ is hyperbolic with contraction factor `1 / 2`. -/
theorem isHyperbolicIFSWith_unboundedShiftIFS : IsHyperbolicIFSWith (1 / 2) unboundedShiftIFS := by
  refine isHyperbolicIFSWith_of_dist_le (r := 1 / 2) (by norm_num) (by norm_num) fun n x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, unboundedShiftIFS_apply, unboundedShiftIFS_apply]
  have hsub : x / 2 + (n : ℝ) - (y / 2 + (n : ℝ)) = (1 / 2) * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- Negative witness: `Dynamics.unboundedShiftIFS` fails `Dynamics.IsBoundedIFS` on $\mathbb{R}$. -/
theorem not_isBoundedIFS_unboundedShiftIFS : ¬ IsBoundedIFS unboundedShiftIFS := by
  rw [isBoundedIFS_iff_isBounded_range_eval
    ⟨1 / 2, isHyperbolicIFSWith_unboundedShiftIFS.lipschitzWith⟩ 0]
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hmem : unboundedShiftIFS n 0 ∈ closedBall (0 : ℝ) R := hR (mem_range_self n)
  rw [unboundedShiftIFS_apply, zero_div, zero_add, mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (Nat.cast_nonneg n)] at hmem
  linarith

/-- Countable nonlinear binary (`m = 2`) Matkowski function system on $\mathbb{R}$ defined by
$h_n(u_0, u_1) = \max\bigl(\frac{|u_0|}{|u_0|+1}, \frac{|u_1|}{|u_1|+1}\bigr) + \frac{1}{n + 1}$.
-/
noncomputable def nonlinearCountableMatkowskiSystem (n : ℕ) (u : Fin 2 → ℝ) : ℝ :=
  absDivMultiStepMap u + 1 / ((n : ℝ) + 1)

lemma nonlinearCountableMatkowskiSystem_def : nonlinearCountableMatkowskiSystem =
    fun (n : ℕ) (u : Fin 2 → ℝ) ↦ absDivMultiStepMap u + 1 / ((n : ℝ) + 1) := rfl

@[simp, grind =] lemma nonlinearCountableMatkowskiSystem_apply (n : ℕ) (u : Fin 2 → ℝ) :
    nonlinearCountableMatkowskiSystem n u = absDivMultiStepMap u + 1 / ((n : ℝ) + 1) := rfl

/-- Positive witness: `Dynamics.nonlinearCountableMatkowskiSystem` is an infinite Matkowski function
system of order `2` on $\mathbb{R}$ with nonlinear comparison function `ratComparison`. -/
theorem isMatkowskiFunctionSystem_nonlinearCountableMatkowskiSystem :
    IsMatkowskiFunctionSystem ratComparison nonlinearCountableMatkowskiSystem := by
  refine ⟨isUniformMultiPhiContraction_iff.mpr ⟨isComparisonFunction_ratComparison, fun n x y ↦ ?_⟩,
    fun K ↦ ?_⟩
  · have hdist : dist (nonlinearCountableMatkowskiSystem n x)
        (nonlinearCountableMatkowskiSystem n y) =
          dist (absDivMultiStepMap x) (absDivMultiStepMap y) := by
      simp [nonlinearCountableMatkowskiSystem_apply, Real.dist_eq]
    rw [hdist]; exact isMultiStepPhiContraction_absDivMultiStepMap.dist_le x y
  · refine ((isBounded_Icc (0 : ℝ) 2).subset ?_).isCompact_closure
    rintro z hz; obtain ⟨n, u, -, rfl⟩ := Set.mem_multiStepHutchinsonOp_iff.mp hz
    simp only [nonlinearCountableMatkowskiSystem_apply, absDivMultiStepMap_apply, absDivMap_apply,
      mem_Icc]
    have h0 : 0 ≤ max (|u 0| / (|u 0| + 1)) (|u 1| / (|u 1| + 1)) :=
      le_max_of_le_left (by positivity)
    have h1 : max (|u 0| / (|u 0| + 1)) (|u 1| / (|u 1| + 1)) ≤ 1 := max_le
      (div_le_one_of_le₀ (by linarith [abs_nonneg (u 0)]) (by positivity))
      (div_le_one_of_le₀ (by linarith [abs_nonneg (u 1)]) (by positivity))
    have hn0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact ⟨by linarith, by linarith⟩

/-- Two-branch infinite-order $\mathrm{GIFS}_\infty$ witness on $\ell_\infty(\mathbb{R})$ defined by
$f_j(x) = \frac{1}{3} x_0 + \frac{1}{3} x_1 + \frac{j}{3}$ for $j \in \mathrm{Fin}\,2$. -/
noncomputable def cantorInfOrderGIFS (j : Fin 2) (x : ℕ →ᵇ ℝ) : ℝ :=
  x 0 / 3 + x 1 / 3 + (j : ℝ) / 3

lemma cantorInfOrderGIFS_def :
    cantorInfOrderGIFS = fun (j : Fin 2) (x : ℕ →ᵇ ℝ) ↦ x 0 / 3 + x 1 / 3 + (j : ℝ) / 3 := rfl

@[simp, grind =] lemma cantorInfOrderGIFS_apply (j : Fin 2) (x : ℕ →ᵇ ℝ) :
    cantorInfOrderGIFS j x = x 0 / 3 + x 1 / 3 + (j : ℝ) / 3 := rfl

/-- Positive witness: `Dynamics.cantorInfOrderGIFS` on $\ell_\infty(\mathbb{R})$ satisfies
`Dynamics.IsInfOrderGIFSWith (2 / 3)`. -/
theorem isInfOrderGIFSWith_cantorInfOrderGIFS : IsInfOrderGIFSWith (2 / 3) cantorInfOrderGIFS := by
  refine isInfOrderGIFSWith_of_properSpace (by norm_num) fun j ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : cantorInfOrderGIFS j x - cantorInfOrderGIFS j y =
      (x 0 - y 0) / 3 + (x 1 - y 1) / 3 := by simp only [cantorInfOrderGIFS_apply]; ring
  rw [Real.dist_eq, hsub]
  have hd0 : |x 0 - y 0| ≤ dist x y := by
    simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := x) (g := y) 0
  have hd1 : |x 1 - y 1| ≤ dist x y := by
    simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := x) (g := y) 1
  calc |(x 0 - y 0) / 3 + (x 1 - y 1) / 3|
      ≤ |(x 0 - y 0) / 3| + |(x 1 - y 1) / 3| := abs_add_le _ _
    _ = |x 0 - y 0| / 3 + |x 1 - y 1| / 3 := by simp [abs_div]
    _ ≤ dist x y / 3 + dist x y / 3 := by gcongr
    _ = ((2 / 3 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- Positive witness: `Dynamics.cantorInfOrderGIFS` satisfies `Dynamics.IsInfOrderGIFS` on
$\mathbb{R}$. -/
theorem isInfOrderGIFS_cantorInfOrderGIFS : IsInfOrderGIFS cantorInfOrderGIFS :=
  isInfOrderGIFSWith_cantorInfOrderGIFS.isInfOrderGIFS

end ConcreteWitnesses

end Dynamics
