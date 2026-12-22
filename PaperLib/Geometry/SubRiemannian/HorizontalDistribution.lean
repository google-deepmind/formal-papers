module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Foliation.Horizontal
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Horizontal Curves, Carnot–Carathéodory Distance, Sub-Riemannian Energy, and Foliations

Horizontal curves, Carnot–Carathéodory extended distances, sub-Riemannian kinetic energy, and
Frobenius leaf obstructions on manifolds equipped with a tangent distribution (`namespace Manifold`,
`namespace TauCeti.Foliation`): smooth endpoint flattening and concatenation preserving
horizontality and `pathELength`, extended pseudometric laws, Riemannian comparison and separation,
the `WithCarnotCaratheodory` metric carrier and `TauCeti.IsLengthSpace`, Cauchy–Schwarz energy
duality, foliation/submersion obstructions, and the rank-one plane distribution.

## Main declarations

- `Manifold.IsHorizontalCurveOn`, `Manifold.IsHorizontalCurve`,
  `Manifold.exists_contMDiff_isHorizontalCurve_pathELength_eq_of_le`,
  `Manifold.exists_contMDiff_isHorizontalCurve_pathELength_eq_add`.
- `Manifold.carnotCaratheodoryEDist`, `Manifold.carnotCaratheodoryEDist_triangle`,
  `Manifold.carnotCaratheodoryEDist_top`, `Manifold.carnotCaratheodoryEDist_eq_zero_iff`,
  `Manifold.WithCarnotCaratheodory`, `Manifold.eVariationOn_le_pathELength_of_isHorizontalCurveOn`,
  `Manifold.WithCarnotCaratheodory.isLengthSpace_of_ne_top`.
- `Manifold.pathEEnergy`, `Manifold.subRiemannianEEnergy`,
  `Manifold.pathELength_sq_le_mul_pathEEnergy`,
  `Manifold.carnotCaratheodoryEDist_sq_le_subRiemannianEEnergy`.
- `TauCeti.Foliation.mem_leaf_of_carnotCaratheodoryEDist_lt_top`,
  `Manifold.sub_mem_of_carnotCaratheodoryEDist_lt_top`, `Manifold.planeHorizontalDist`,
  `Manifold.carnotCaratheodoryEDist_planeHorizontalDist`.

## References

* Abraham Bobadilla Osses, Mauricio Godoy Molina, *Left-invariant distributions and metric
  Hamiltonians on ${\rm SL}(n,{\mathbb R})$ induced by its Killing form*, arXiv:2410.15478
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

section ModelManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

section HorizontalCurves
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {D D' : ∀ x : M, Submodule ℝ (TangentSpace I x)} {γ : ℝ → M} {s u : Set ℝ}

/-- A curve `γ : ℝ → M` is horizontal on `s ⊆ ℝ` for `D` if `mfderivWithin γ s t 1 ∈ D (γ t)` for
every `t ∈ s`. -/
def IsHorizontalCurveOn (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, mfderivWithin 𝓘(ℝ, ℝ) I γ s t 1 ∈ D (γ t)

/-- Definitional unfolding of `Manifold.IsHorizontalCurveOn`. -/
lemma isHorizontalCurveOn_def (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (γ : ℝ → M) (s : Set ℝ) :
    IsHorizontalCurveOn I D γ s = ∀ t ∈ s, mfderivWithin 𝓘(ℝ, ℝ) I γ s t 1 ∈ D (γ t) := by rfl

/-- Pointwise unfolding equivalence for `Manifold.IsHorizontalCurveOn`. -/
lemma isHorizontalCurveOn_iff :
    IsHorizontalCurveOn I D γ s ↔ ∀ t ∈ s, mfderivWithin 𝓘(ℝ, ℝ) I γ s t 1 ∈ D (γ t) := by rfl

/-- Characterization of `Manifold.IsHorizontalCurveOn` in terms of `curveVelocityWithin`. -/
lemma isHorizontalCurveOn_iff_curveVelocityWithin : IsHorizontalCurveOn I D γ s ↔
    ∀ t ∈ s, TauCeti.Manifold.curveVelocityWithin I γ s t ∈ D (γ t) :=
  forall₂_congr fun _ _ ↦ by rw [TauCeti.Manifold.curveVelocityWithin_apply]; rfl

/-- Global horizontality of `γ : ℝ → M` for `D` (`TauCeti.IsHorizontalMap 𝓘(ℝ, ℝ) D γ`). -/
def IsHorizontalCurve (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (γ : ℝ → M) : Prop :=
  TauCeti.IsHorizontalMap 𝓘(ℝ, ℝ) D γ

/-- Definitional unfolding of `Manifold.IsHorizontalCurve`. -/
lemma isHorizontalCurve_def (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (γ : ℝ → M) :
    IsHorizontalCurve I D γ = TauCeti.IsHorizontalMap 𝓘(ℝ, ℝ) D γ := by rfl

/-- Pointwise derivative characterization of `Manifold.IsHorizontalCurve`. -/
lemma isHorizontalCurve_iff :
    IsHorizontalCurve I D γ ↔ ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) := by
  rw [IsHorizontalCurve, TauCeti.isHorizontalMap_iff]
  refine ⟨fun h t ↦ h t 1, fun h t v ↦ ?_⟩
  let L : ℝ →L[ℝ] TangentSpace I (γ t) := mfderiv 𝓘(ℝ, ℝ) I γ t
  let c : ℝ := v
  have hL : L c = c • L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul c (1 : ℝ)
  change L c ∈ D (γ t); exact hL ▸ (D (γ t)).smul_mem c (h t)

/-- Characterization of `Manifold.IsHorizontalCurve` in terms of `curveVelocity`. -/
lemma isHorizontalCurve_iff_curveVelocity :
    IsHorizontalCurve I D γ ↔ ∀ t, TauCeti.Manifold.curveVelocity I γ t ∈ D (γ t) :=
  isHorizontalCurve_iff.trans <| forall_congr' fun _ ↦ by
    rw [TauCeti.Manifold.curveVelocity_apply]; rfl

/-- On a normed space `E` with `𝓘(ℝ, E)`, horizontality on `s` means
`derivWithin γ s t ∈ D (γ t)` for all `t ∈ s`. -/
lemma isHorizontalCurveOn_model_iff_derivWithin {D : E → Submodule ℝ E} {γ : ℝ → E}
    {s : Set ℝ} :
    IsHorizontalCurveOn 𝓘(ℝ, E) D γ s ↔ ∀ t ∈ s, derivWithin γ s t ∈ D (γ t) :=
  isHorizontalCurveOn_iff_curveVelocityWithin.trans <| forall₂_congr fun _ _ ↦ by
    rw [TauCeti.Manifold.curveVelocityWithin_eq_derivWithin]; rfl

/-- On a `UniqueDiffOn` subset `s ⊆ ℝ`, a differentiable curve `γ : ℝ → E` is horizontal on `s`
iff `deriv γ t ∈ D (γ t)` for all `t ∈ s`. -/
lemma isHorizontalCurveOn_model_iff_deriv {D : E → Submodule ℝ E} {γ : ℝ → E}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t) :
    IsHorizontalCurveOn 𝓘(ℝ, E) D γ s ↔ ∀ t ∈ s, deriv γ t ∈ D (γ t) :=
  isHorizontalCurveOn_model_iff_derivWithin.trans <| forall₂_congr fun t ht ↦ by
    rw [(hγ t ht).hasDerivAt.hasDerivWithinAt.derivWithin (hs t ht)]

/-- On a normed space `E` with `𝓘(ℝ, E)`, `IsHorizontalCurve 𝓘(ℝ, E) D γ` means
`deriv γ t ∈ D (γ t)` for all `t`. -/
lemma isHorizontalCurve_model_iff {D : E → Submodule ℝ E} {γ : ℝ → E} :
    IsHorizontalCurve 𝓘(ℝ, E) D γ ↔ ∀ t, deriv γ t ∈ D (γ t) :=
  isHorizontalCurve_iff_curveVelocity.trans <| forall_congr' fun _ ↦ by
    rw [TauCeti.Manifold.curveVelocity_eq_deriv]; rfl

/-- Horizontality on `Set.univ` coincides with global horizontality. -/
@[simp] lemma isHorizontalCurveOn_univ_iff :
    IsHorizontalCurveOn I D γ univ ↔ IsHorizontalCurve I D γ := by
  simp [isHorizontalCurveOn_iff_curveVelocityWithin, isHorizontalCurve_iff_curveVelocity]

/-- Every constant curve is horizontal on any subset `s ⊆ ℝ`. -/
@[simp] lemma isHorizontalCurveOn_const (x : M) (s : Set ℝ) :
    IsHorizontalCurveOn I D (fun _ ↦ x) s := isHorizontalCurveOn_iff_curveVelocityWithin.mpr
  fun _ _ ↦ by rw [TauCeti.Manifold.curveVelocityWithin_const]; exact (D x).zero_mem

/-- Every constant curve is globally horizontal. -/
@[simp] lemma isHorizontalCurve_const (x : M) : IsHorizontalCurve I D (fun _ ↦ x) :=
  isHorizontalCurveOn_univ_iff.mp (isHorizontalCurveOn_const x univ)

/-- Every curve is horizontal on any subset `s ⊆ ℝ` for the full tangent distribution `⊤`. -/
@[simp] lemma isHorizontalCurveOn_top (γ : ℝ → M) (s : Set ℝ) :
    IsHorizontalCurveOn I (fun _ ↦ ⊤) γ s := fun _ _ ↦ trivial

/-- Every curve is globally horizontal for the full tangent distribution `⊤`. -/
@[simp] lemma isHorizontalCurve_top (γ : ℝ → M) : IsHorizontalCurve I (fun _ ↦ ⊤) γ :=
  isHorizontalCurveOn_univ_iff.mp (isHorizontalCurveOn_top γ univ)

/-- Monotonicity of `Manifold.IsHorizontalCurveOn` under enlarging the tangent distribution. -/
lemma IsHorizontalCurveOn.mono (hγ : IsHorizontalCurveOn I D γ s) (hDD' : ∀ x, D x ≤ D' x) :
    IsHorizontalCurveOn I D' γ s := fun t ht ↦ hDD' (γ t) (hγ t ht)

/-- Monotonicity of `Manifold.IsHorizontalCurve` under enlarging the tangent distribution. -/
lemma IsHorizontalCurve.mono (hγ : IsHorizontalCurve I D γ) (hDD' : ∀ x, D x ≤ D' x) :
    IsHorizontalCurve I D' γ := TauCeti.IsHorizontalMap.mono hγ hDD'

/-- A globally horizontal curve is horizontal on every open subset `s ⊆ ℝ`. -/
lemma IsHorizontalCurve.isHorizontalCurveOn_of_isOpen (hγ : IsHorizontalCurve I D γ)
    (hs : IsOpen s) : IsHorizontalCurveOn I D γ s :=
  isHorizontalCurveOn_iff_curveVelocityWithin.mpr fun t ht ↦ by
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)]
    exact isHorizontalCurve_iff_curveVelocity.mp hγ t

/-- A globally differentiable, globally horizontal curve is horizontal on every subset `s ⊆ ℝ`. -/
lemma IsHorizontalCurve.isHorizontalCurveOn (hγ : IsHorizontalCurve I D γ)
    (hd : MDifferentiable 𝓘(ℝ, ℝ) I γ) (s : Set ℝ) : IsHorizontalCurveOn I D γ s :=
  isHorizontalCurveOn_iff_curveVelocityWithin.mpr fun t _ ↦ by
    by_cases hu : UniqueDiffWithinAt ℝ s t
    · rw [TauCeti.Manifold.curveVelocityWithin_subset (subset_univ s) hu
        (hd t).mdifferentiableWithinAt, TauCeti.Manifold.curveVelocityWithin_univ]
      exact isHorizontalCurve_iff_curveVelocity.mp hγ t
    · rw [TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu]
      exact (D (γ t)).zero_mem

/-- Reparametrizing a differentiable horizontal curve on `s` by a differentiable map `φ : u → s`
preserves horizontality. -/
lemma IsHorizontalCurveOn.comp {φ : ℝ → ℝ} (hγ : IsHorizontalCurveOn I D γ s)
    (hd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s) (hφ : DifferentiableOn ℝ φ u)
    (hmaps : MapsTo φ u s) : IsHorizontalCurveOn I D (γ ∘ φ) u :=
  isHorizontalCurveOn_iff_curveVelocityWithin.mpr fun t ht ↦ by
    by_cases hu : UniqueDiffWithinAt ℝ u t
    · rw [TauCeti.Manifold.curveVelocityWithin_comp ((hφ t ht).hasDerivWithinAt) hmaps
        (hd (φ t) (hmaps ht)) hu]
      exact (D (γ (φ t))).smul_mem _
        (isHorizontalCurveOn_iff_curveVelocityWithin.mp hγ (φ t) (hmaps ht))
    · rw [TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu]
      exact (D (γ (φ t))).zero_mem

/-- Composing a differentiable horizontal curve on `s` with a globally differentiable map
`φ : ℝ → s` yields a globally horizontal curve. -/
lemma IsHorizontalCurveOn.comp_isHorizontalCurve {φ : ℝ → ℝ}
    (hγ : IsHorizontalCurveOn I D γ s) (hd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s)
    (hφ : Differentiable ℝ φ) (hmaps : ∀ t, φ t ∈ s) : IsHorizontalCurve I D (γ ∘ φ) :=
  isHorizontalCurveOn_univ_iff.mp (hγ.comp hd hφ.differentiableOn fun t _ ↦ hmaps t)

private lemma curveVelocityWithin_mem_of_eventuallyEq {γ δ : ℝ → M} {t : ℝ}
    (hev : γ =ᶠ[𝓝[s] t] δ) (ht : γ t = δ t)
    (hδ : TauCeti.Manifold.curveVelocityWithin I δ s t ∈ D (δ t)) :
    TauCeti.Manifold.curveVelocityWithin I γ s t ∈ D (γ t) := by
  have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I) hev ht
  rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
    TauCeti.Manifold.curveVelocityLiftWithin_apply] at hlift
  have hmem : ∀ p : TangentBundle I M,
      p = Bundle.TotalSpace.mk' E (δ t) (TauCeti.Manifold.curveVelocityWithin I δ s t) →
      p.snd ∈ D p.proj := by rintro _ rfl; exact hδ
  exact hmem _ hlift

/-- Congruence of `Manifold.IsHorizontalCurveOn` for curves agreeing on `s`. -/
lemma IsHorizontalCurveOn.congr {γ' : ℝ → M} (hγ : IsHorizontalCurveOn I D γ s)
    (heq : EqOn γ' γ s) : IsHorizontalCurveOn I D γ' s :=
  isHorizontalCurveOn_iff_curveVelocityWithin.mpr fun t ht ↦
    curveVelocityWithin_mem_of_eventuallyEq
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall heq)) (heq ht)
      (isHorizontalCurveOn_iff_curveVelocityWithin.mp hγ t ht)

private lemma curveVelocity_mem_of_eventuallyEq {γ δ : ℝ → M} {t : ℝ} (hev : γ =ᶠ[𝓝 t] δ)
    (hδ : TauCeti.Manifold.curveVelocity I δ t ∈ D (δ t)) :
    TauCeti.Manifold.curveVelocity I γ t ∈ D (γ t) := by
  rw [← TauCeti.Manifold.curveVelocityWithin_univ] at hδ ⊢
  exact curveVelocityWithin_mem_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
    hev.eq_of_nhds hδ

private lemma isHorizontalCurve_piecewise_scale {α β : ℝ → M} {x : M}
    (hα : MDifferentiable 𝓘(ℝ, ℝ) I α) (hβ : MDifferentiable 𝓘(ℝ, ℝ) I β)
    (hαhor : IsHorizontalCurve I D α) (hβhor : IsHorizontalCurve I D β)
    (hα₁ : α =ᶠ[𝓝 1] (fun _ ↦ x)) (hβ₀ : β =ᶠ[𝓝 0] (fun _ ↦ x)) :
    IsHorizontalCurve I D
      (piecewise (Iic (1 / 2 : ℝ)) (fun t ↦ α (2 * t)) (fun t ↦ β (2 * t - 1))) :=
  isHorizontalCurve_iff_curveVelocity.mpr fun t ↦ by
    rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
    · refine curveVelocity_mem_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt)
        fun u (hu : u < 1 / 2) ↦ (Iic _).piecewise_eq_of_mem _ _ hu.le) ?_
      rw [show (fun u ↦ α (2 * u)) = α ∘ (fun u : ℝ ↦ 2 * u) from rfl,
        TauCeti.Manifold.curveVelocity_comp (by simpa using (hasDerivAt_id t).const_mul 2)
          (hα (2 * t))]
      exact (D (α (2 * t))).smul_mem _ (isHorizontalCurve_iff_curveVelocity.mp hαhor (2 * t))
    · refine curveVelocity_mem_of_eventuallyEq (δ := fun _ ↦ x) ?_
        (by rw [TauCeti.Manifold.curveVelocity_const]; exact (D x).zero_mem)
      filter_upwards [hα₁.comp_tendsto
        ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u).tendsto' _ _ (by norm_num)),
        hβ₀.comp_tendsto
        ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u - 1).tendsto' _ _ (by norm_num))]
        with u huα huβ
      by_cases hu : u ≤ (1 / 2 : ℝ)
      · rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_mem _ _ hu]
      · rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem _ _ hu]
    · refine curveVelocity_mem_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt)
        fun u (hu : 1 / 2 < u) ↦ (Iic _).piecewise_eq_of_notMem _ _ (not_le_of_gt hu)) ?_
      have hd : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
      rw [show (fun u ↦ β (2 * u - 1)) = β ∘ (fun u : ℝ ↦ 2 * u - 1) from rfl,
        TauCeti.Manifold.curveVelocity_comp hd (hβ (2 * t - 1))]
      exact (D (β (2 * t - 1))).smul_mem _ (isHorizontalCurve_iff_curveVelocity.mp hβhor _)
end HorizontalCurves
section SmoothingAndGluing
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- Smooth endpoint flattening on `[0, 1]`: every horizontal `Cⁿ` curve `γ` (`n ≠ 0`) admits a
globally `Cⁿ`, globally horizontal curve `η` constant near `{0, 1}` with equal `pathELength`. -/
theorem exists_contMDiff_isHorizontalCurve_pathELength_eq {n : ℕ∞} {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Icc 0 1))
    (hhor : IsHorizontalCurveOn I D γ (Icc 0 1)) (hn : n ≠ 0) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n η ∧ IsHorizontalCurve I D η ∧ η 0 = γ 0 ∧ η 1 = γ 1 ∧
      pathELength I η 0 1 = pathELength I γ 0 1 ∧ η =ᶠ[𝓝 0] (fun _ ↦ γ 0) ∧
      η =ᶠ[𝓝 1] (fun _ ↦ γ 1) ∧ MapsTo η (Icc 0 1) (γ '' Icc 0 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
  have hf_s {m : ℕ∞} : ContDiff ℝ m f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf_r (t : ℝ) : f t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf_0 : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hf_1 : f 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc 0 1) := hγ.mdifferentiableOn (mod_cast hn)
  refine ⟨γ ∘ f, contMDiffOn_univ.mp (hγ.comp hf_s.contMDiff.contMDiffOn fun t _ ↦ hf_r t),
    hhor.comp_isHorizontalCurve hdiff (hf_s (m := 1).differentiable one_ne_zero) hf_r,
    by simp [hf_0], by simp [hf_1], ?_,
    eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)) fun t (ht : t < 1 / 3) ↦ by
      simp [Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith), f],
    eventually_of_mem (Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)) fun t (ht : 2 / 3 < t) ↦ by
      simp [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith), f],
    fun t _ ↦ ⟨f t, hf_r t, rfl⟩⟩
  simpa [hf_0, hf_1] using pathELength_comp_of_monotoneOn (f := f) zero_le_one
    ((Real.smoothTransition.monotone.comp fun s t hst ↦ by linarith).monotoneOn _)
    (hf_s (m := 1).differentiable one_ne_zero).differentiableOn (by simpa [hf_0, hf_1] using hdiff)

/-- Smooth endpoint flattening on `[a, b]` (`a ≤ b`, `n ≠ 0`) onto `[0, 1]`, preserving endpoints,
horizontality, `pathELength`, and image containment. -/
theorem exists_contMDiff_isHorizontalCurve_pathELength_eq_of_le {n : ℕ∞} {γ : ℝ → M}
    {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Icc a b))
    (hhor : IsHorizontalCurveOn I D γ (Icc a b)) (hn : n ≠ 0) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n η ∧ IsHorizontalCurve I D η ∧ η 0 = γ a ∧ η 1 = γ b ∧
      pathELength I η 0 1 = pathELength I γ a b ∧ η =ᶠ[𝓝 0] (fun _ ↦ γ a) ∧
      η =ᶠ[𝓝 1] (fun _ ↦ γ b) ∧ MapsTo η (Icc 0 1) (γ '' Icc a b) := by
  let f : ℝ → ℝ := AffineMap.lineMap a b
  have hf : ContDiff ℝ n f := (ContinuousAffineMap.lineMap (R := ℝ) a b).contDiff
  have hmaps : MapsTo f (Icc 0 1) (Icc a b) := by
    rw [mapsTo_iff_image_subset, ← segment_eq_image_lineMap, segment_eq_Icc hab]
  have hdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b) := hγ.mdifferentiableOn (mod_cast hn)
  have hf_d : DifferentiableOn ℝ f (Icc 0 1) := (hf.differentiable (mod_cast hn)).differentiableOn
  obtain ⟨η, hη, hηhor, hη₀, hη₁, hlen, hη₀', hη₁', hηmaps⟩ :=
    exists_contMDiff_isHorizontalCurve_pathELength_eq
      (hγ.comp hf.contMDiff.contMDiffOn hmaps) (hhor.comp hdiff hf_d hmaps) hn
  have hf₀ : f 0 = a := AffineMap.lineMap_apply_zero a b
  have hf₁ : f 1 = b := AffineMap.lineMap_apply_one a b
  refine ⟨η, hη, hηhor, by simpa [hf₀] using hη₀, by simpa [hf₁] using hη₁, ?_,
    by simpa [hf₀] using hη₀', by simpa [hf₁] using hη₁',
    hηmaps.mono_right ((mapsTo_image γ _).comp hmaps).image_subset⟩
  rw [hlen, ← hf₀, ← hf₁]
  exact pathELength_comp_of_monotoneOn zero_le_one ((AffineMap.lineMap_mono hab).monotoneOn _)
    hf_d (by simpa [hf₀, hf₁] using hdiff)

/-- Smooth horizontal concatenation of two horizontal `Cⁿ` curves (`n ≠ 0`, `γ₁ 1 = γ₂ 0`),
producing a globally `Cⁿ`, globally horizontal curve of length `pathELength γ₁ + pathELength γ₂`. -/
theorem exists_contMDiff_isHorizontalCurve_pathELength_eq_add {n : ℕ∞} {γ₁ γ₂ : ℝ → M}
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ₁ (Icc 0 1)) (hhor₁ : IsHorizontalCurveOn I D γ₁ (Icc 0 1))
    (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ₂ (Icc 0 1)) (hhor₂ : IsHorizontalCurveOn I D γ₂ (Icc 0 1))
    (h₁₂ : γ₁ 1 = γ₂ 0) (hn : n ≠ 0) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n η ∧ IsHorizontalCurve I D η ∧ η 0 = γ₁ 0 ∧ η 1 = γ₂ 1 ∧
      pathELength I η 0 1 = pathELength I γ₁ 0 1 + pathELength I γ₂ 0 1 ∧
      η =ᶠ[𝓝 0] (fun _ ↦ γ₁ 0) ∧ η =ᶠ[𝓝 1] (fun _ ↦ γ₂ 1) ∧
      MapsTo η (Icc 0 1) (γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1) := by
  obtain ⟨α, hα, hαhor, hα₀, -, hαlen, hαc₀, hαc₁, hαm⟩ :=
    exists_contMDiff_isHorizontalCurve_pathELength_eq hγ₁ hhor₁ hn
  obtain ⟨β, hβ, hβhor, -, hβ₁, hβlen, hβc₀, hβc₁, hβm⟩ :=
    exists_contMDiff_isHorizontalCurve_pathELength_eq hγ₂ hhor₂ hn
  have hαd : MDifferentiable 𝓘(ℝ, ℝ) I α := hα.mdifferentiable (mod_cast hn)
  have hβd : MDifferentiable 𝓘(ℝ, ℝ) I β := hβ.mdifferentiable (mod_cast hn)
  let f : ℝ → M := fun t ↦ α (2 * t); let g : ℝ → M := fun t ↦ β (2 * t - 1)
  have ht₁ : Continuous fun t : ℝ ↦ 2 * t := by fun_prop
  have ht₂ : Continuous fun t : ℝ ↦ 2 * t - 1 := by fun_prop
  have hc : f =ᶠ[𝓝 (1 / 2 : ℝ)] g := (hαc₁.comp_tendsto (ht₁.tendsto' _ _ (by norm_num))).trans
    ((h₁₂ ▸ hβc₀).comp_tendsto (ht₂.tendsto' _ _ (by norm_num))).symm
  have hlen : pathELength I (piecewise (Iic (1 / 2 : ℝ)) f g) 0 1 =
      pathELength I α 0 1 + pathELength I β 0 1 := by
    rw [← pathELength_add (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      pathELength_congr (γ' := f) fun t ht ↦ (Iic _).piecewise_eq_of_mem f g ht.2,
      pathELength_congr_Ioo (γ' := g) fun t ht ↦
        (Iic _).piecewise_eq_of_notMem f g (not_le_of_gt ht.1)]
    have hl := pathELength_comp_of_monotoneOn (γ := α) (f := fun t : ℝ ↦ 2 * t)
      (a := 0) (b := 1 / 2) (by norm_num) (fun _ _ _ _ h ↦ by linarith) (by fun_prop)
      hαd.mdifferentiableOn
    have hr := pathELength_comp_of_monotoneOn (γ := β) (f := fun t : ℝ ↦ 2 * t - 1)
      (a := 1 / 2) (b := 1) (by norm_num) (fun _ _ _ _ h ↦ by linarith) (by fun_prop)
      hβd.mdifferentiableOn
    norm_num at hl hr; exact congrArg₂ (· + ·) hl hr
  refine ⟨piecewise (Iic (1 / 2 : ℝ)) f g,
    (hα.comp (contMDiff_iff_contDiff.mpr (by fun_prop))).piecewise_Iic
      (hβ.comp (contMDiff_iff_contDiff.mpr (by fun_prop))) hc,
    isHorizontalCurve_piecewise_scale hαd hβd hαhor hβhor hαc₁ (h₁₂ ▸ hβc₀),
    by simp [f, hα₀], ?_, hlen.trans (by rw [hαlen, hβlen]), ?_, ?_, fun t ht ↦ ?_⟩
  · rw [(Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem f g (by norm_num)]; norm_num [g, hβ₁]
  · filter_upwards [hαc₀.comp_tendsto (ht₁.tendsto' _ _ (by norm_num)),
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t htα (ht : t < 1 / 2)
    rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_mem f g ht.le]
  · filter_upwards [hβc₁.comp_tendsto (ht₂.tendsto' _ _ (by norm_num)),
      Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with t htβ (ht : 1 / 2 < t)
    rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem f g (not_le_of_gt ht)]
  · by_cases ht_h : t ≤ (1 / 2 : ℝ)
    · left; rw [(Iic (1 / 2 : ℝ)).piecewise_eq_of_mem f g ht_h]
      exact hαm ⟨by linarith [ht.1], by linarith⟩
    · right; rw [(Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem f g ht_h]
      exact hβm ⟨by linarith, by linarith [ht.2]⟩
end SmoothingAndGluing
section CarnotCaratheodoryEDist
variable {I : ModelWithCorners ℝ E H}

section DefAndBounds
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [∀ x : M, ENorm (TangentSpace I x)]
  {D D' : ∀ x : M, Submodule ℝ (TangentSpace I x)} {x y z : M}
variable (I) in
/-- Carnot–Carathéodory extended distance `d_CC^D(x, y) ∈ ℝ≥0∞`: infimum of `pathELength I γ 0 1`
over `C¹` curves `γ` on `[0, 1]` horizontal for `D` joining `x` to `y`. -/
def carnotCaratheodoryEDist (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : γ 0 = x) (_ : γ 1 = y) (_ : CMDiff[Icc 0 1] 1 γ)
    (_ : IsHorizontalCurveOn I D γ (Icc 0 1)), pathELength I γ 0 1

variable (I) in
/-- Definitional unfolding of `Manifold.carnotCaratheodoryEDist`. -/
lemma carnotCaratheodoryEDist_def (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x y : M) :
    carnotCaratheodoryEDist I D x y =
      ⨅ (γ : ℝ → M) (_ : γ 0 = x) (_ : γ 1 = y) (_ : CMDiff[Icc 0 1] 1 γ)
        (_ : IsHorizontalCurveOn I D γ (Icc 0 1)), pathELength I γ 0 1 := by rfl

/-- Lower-bound criterion for `Manifold.carnotCaratheodoryEDist` from a uniform lower bound on
horizontal `C¹` path lengths. -/
lemma le_carnotCaratheodoryEDist_of_forall_le_pathELength {c : ℝ≥0∞}
    (h : ∀ γ : ℝ → M, γ 0 = x → γ 1 = y → CMDiff[Icc 0 1] 1 γ →
      IsHorizontalCurveOn I D γ (Icc 0 1) → c ≤ pathELength I γ 0 1) :
    c ≤ carnotCaratheodoryEDist I D x y := by
  rw [carnotCaratheodoryEDist_def]
  exact le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf (h γ h0 h1 hγ)

/-- Extracts a horizontal `C¹` curve on `[0, 1]` of length `< r` from
`carnotCaratheodoryEDist I D x y < r`. -/
lemma exists_lt_of_carnotCaratheodoryEDist_lt {r : ℝ≥0∞}
    (hr : carnotCaratheodoryEDist I D x y < r) : ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      CMDiff[Icc 0 1] 1 γ ∧ IsHorizontalCurveOn I D γ (Icc 0 1) ∧ pathELength I γ 0 1 < r := by
  simpa only [carnotCaratheodoryEDist_def, iInf_lt_iff, exists_prop] using hr

/-- Monotonicity of `Manifold.carnotCaratheodoryEDist` with respect to the tangent distribution. -/
theorem carnotCaratheodoryEDist_mono (hDD' : ∀ z, D z ≤ D' z) (x y : M) :
    carnotCaratheodoryEDist I D' x y ≤ carnotCaratheodoryEDist I D x y :=
  le_carnotCaratheodoryEDist_of_forall_le_pathELength fun γ h0 h1 hγ hhor ↦ by
    rw [carnotCaratheodoryEDist_def]
    exact iInf_le_of_le γ <| iInf_le_of_le h0 <| iInf_le_of_le h1 <| iInf_le_of_le hγ <|
      iInf_le _ (hhor.mono hDD')

/-- Two points at finite Carnot–Carathéodory extended distance are joined by a continuous path. -/
theorem joined_of_carnotCaratheodoryEDist_lt_top (h : carnotCaratheodoryEDist I D x y < ⊤) :
    Joined x y := by
  obtain ⟨γ, h0, h1, hγ, -, -⟩ := exists_lt_of_carnotCaratheodoryEDist_lt h
  exact (JoinedIn.ofLine (F := univ) hγ.continuousOn h0 h1 (subset_univ _)).joined
end DefAndBounds
section MetricAxioms
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {x y z : M}

/-- Upper bound on `Manifold.carnotCaratheodoryEDist` from any horizontal `C¹` curve on `[a, b]`. -/
theorem carnotCaratheodoryEDist_le_pathELength {γ : ℝ → M} {a b : ℝ}
    (hγ : CMDiff[Icc a b] 1 γ) (hhor : IsHorizontalCurveOn I D γ (Icc a b))
    (ha : γ a = x) (hb : γ b = y) (hab : a ≤ b) :
    carnotCaratheodoryEDist I D x y ≤ pathELength I γ a b := by
  obtain ⟨η, hη, hηhor, hη₀, hη₁, hlen, -⟩ :=
    exists_contMDiff_isHorizontalCurve_pathELength_eq_of_le (n := 1) hab hγ hhor one_ne_zero
  rw [← hlen, carnotCaratheodoryEDist_def]
  exact iInf_le_of_le η <| iInf_le_of_le (hη₀.trans ha) <| iInf_le_of_le (hη₁.trans hb) <|
    iInf_le_of_le hη.contMDiffOn <|
      iInf_le _ (hηhor.isHorizontalCurveOn (hη.mdifferentiable one_ne_zero) (Icc 0 1))

/-- Global smooth horizontal witness extraction from `carnotCaratheodoryEDist I D x y < r`. -/
theorem exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt {r : ℝ≥0∞}
    (hr : carnotCaratheodoryEDist I D x y < r) :
    ∃ η : ℝ → M, η 0 = x ∧ η 1 = y ∧ CMDiff 1 η ∧ IsHorizontalCurve I D η ∧
      pathELength I η 0 1 < r ∧ η =ᶠ[𝓝 0] (fun _ ↦ x) ∧ η =ᶠ[𝓝 1] (fun _ ↦ y) := by
  obtain ⟨γ, h0, h1, hγ, hhor, hlen⟩ := exists_lt_of_carnotCaratheodoryEDist_lt hr
  obtain ⟨η, hη, hηhor, hη₀, hη₁, hηlen, hconst₀, hconst₁, -⟩ :=
    exists_contMDiff_isHorizontalCurve_pathELength_eq (n := 1) hγ hhor one_ne_zero
  exact ⟨η, hη₀.trans h0, hη₁.trans h1, hη, hηhor, hηlen.trans_lt hlen, h0 ▸ hconst₀, h1 ▸ hconst₁⟩

/-- The Carnot–Carathéodory extended distance from any point to itself vanishes. -/
@[simp] theorem carnotCaratheodoryEDist_self (x : M) : carnotCaratheodoryEDist I D x x = 0 :=
  le_antisymm ((carnotCaratheodoryEDist_le_pathELength (γ := fun _ ↦ x) (a := 0) (b := 0)
    contMDiffOn_const (isHorizontalCurveOn_const x (Icc 0 0)) rfl rfl le_rfl).trans_eq
    pathELength_self) bot_le

/-- Symmetry of the Carnot–Carathéodory extended distance. -/
theorem carnotCaratheodoryEDist_comm (x y : M) :
    carnotCaratheodoryEDist I D x y = carnotCaratheodoryEDist I D y x := by
  suffices H : ∀ p q, carnotCaratheodoryEDist I D q p ≤ carnotCaratheodoryEDist I D p q from
    le_antisymm (H y x) (H x y)
  intro p q; refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨γ, h0, h1, hγ, hhor, hlen⟩ := exists_lt_of_carnotCaratheodoryEDist_lt hr
  let φ : ℝ → ℝ := fun t ↦ 1 - t
  have hφ : ContDiff ℝ 1 φ := by fun_prop
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc 0 1) := hγ.mdifferentiableOn one_ne_zero
  have hφd : DifferentiableOn ℝ φ (Icc 0 1) := (hφ.differentiable one_ne_zero).differentiableOn
  refine (carnotCaratheodoryEDist_le_pathELength (hγ.comp hφ.contMDiff.contMDiffOn hmaps)
    (hhor.comp hdiff hφd hmaps) (by simp [φ, h1]) (by simp [φ, h0]) zero_le_one).trans_lt ?_
  have hlen_eq : pathELength I (γ ∘ φ) 0 1 = pathELength I γ 0 1 := by
    simpa [φ] using pathELength_comp_of_antitoneOn zero_le_one
      (fun s _ t _ hst ↦ by dsimp [φ]; linarith) hφd (by simpa [φ] using hdiff)
  exact hlen_eq.trans_lt hlen

/-- Triangle inequality for the Carnot–Carathéodory extended distance. -/
theorem carnotCaratheodoryEDist_triangle (x y z : M) :
    carnotCaratheodoryEDist I D x z ≤
      carnotCaratheodoryEDist I D x y + carnotCaratheodoryEDist I D y z := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨u, hu, v, hv, huv⟩ := ENNReal.exists_add_lt_of_add_lt hr
  obtain ⟨γ₁, h₁0, h₁1, hγ₁, hhor₁, hlen₁⟩ := exists_lt_of_carnotCaratheodoryEDist_lt hu
  obtain ⟨γ₂, h₂0, h₂1, hγ₂, hhor₂, hlen₂⟩ := exists_lt_of_carnotCaratheodoryEDist_lt hv
  obtain ⟨η, hη, hηhor, hη0, hη1, hηlen, -⟩ :=
    exists_contMDiff_isHorizontalCurve_pathELength_eq_add (n := 1) hγ₁ hhor₁ hγ₂ hhor₂
      (h₁1.trans h₂0.symm) one_ne_zero
  exact (carnotCaratheodoryEDist_le_pathELength hη.contMDiffOn
    (hηhor.isHorizontalCurveOn (hη.mdifferentiable one_ne_zero) (Icc 0 1))
    (hη0.trans h₁0) (hη1.trans h₂1) zero_le_one).trans_lt
    (hηlen.trans_lt ((ENNReal.add_lt_add hlen₁ hlen₂).trans huv))

/-- For the full tangent distribution `fun _ ↦ ⊤`, `carnotCaratheodoryEDist = riemannianEDist`. -/
@[simp] theorem carnotCaratheodoryEDist_top (x y : M) :
    carnotCaratheodoryEDist I (fun _ ↦ ⊤) x y = riemannianEDist I x y := by
  refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_)
    (le_carnotCaratheodoryEDist_of_forall_le_pathELength fun γ h0 h1 hγ _ ↦
      riemannianEDist_le_pathELength hγ h0 h1 zero_le_one)
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  exact (carnotCaratheodoryEDist_le_pathELength hγ (isHorizontalCurveOn_top γ (Icc 0 1))
    h0 h1 zero_le_one).trans_lt hlen

/-- Every Carnot–Carathéodory extended distance dominates `Manifold.riemannianEDist`. -/
theorem riemannianEDist_le_carnotCaratheodoryEDist (x y : M) :
    riemannianEDist I x y ≤ carnotCaratheodoryEDist I D x y :=
  carnotCaratheodoryEDist_top (I := I) x y ▸ carnotCaratheodoryEDist_mono (fun _ ↦ le_top) x y
end MetricAxioms
/-- On a Riemannian manifold, `edist` is bounded above by `carnotCaratheodoryEDist`. -/
theorem edist_le_carnotCaratheodoryEDist {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H N]
    [Bundle.RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N]
    (D : ∀ x : N, Submodule ℝ (TangentSpace I x)) (x y : N) :
    edist x y ≤ carnotCaratheodoryEDist I D x y :=
  IsRiemannianManifold.out (I := I) x y ▸ riemannianEDist_le_carnotCaratheodoryEDist x y

/-- On a separated Riemannian manifold, `carnotCaratheodoryEDist I D x y = 0 ↔ x = y`. -/
@[simp] theorem carnotCaratheodoryEDist_eq_zero_iff {N : Type*} [EMetricSpace N] [ChartedSpace H N]
    [Bundle.RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N]
    (D : ∀ x : N, Submodule ℝ (TangentSpace I x)) {x y : N} :
    carnotCaratheodoryEDist I D x y = 0 ↔ x = y :=
  ⟨fun h ↦ edist_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
    (edist_le_carnotCaratheodoryEDist D x y).trans_eq h,
    fun h ↦ h ▸ carnotCaratheodoryEDist_self x⟩

end CarnotCaratheodoryEDist
section WithCarnotCaratheodory
/-- Type tag equipping `M` with the Carnot–Carathéodory (extended) metric for `(I, D)`. -/
@[ext] structure WithCarnotCaratheodory (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) where
  /-- Wraps a point of `M` into `WithCarnotCaratheodory I M D`. -/
  toCC ::
  /-- Extracts the underlying point of `M` from `WithCarnotCaratheodory I M D`. -/
  ofCC : M

namespace WithCarnotCaratheodory

section BasicEquiv
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
/-- Left-inverse simplification for `WithCarnotCaratheodory.ofCC` and `toCC`. -/
@[simp] lemma ofCC_toCC (x : M) : (toCC x : WithCarnotCaratheodory I M D).ofCC = x := rfl

/-- Right-inverse simplification for `WithCarnotCaratheodory.toCC` and `ofCC`. -/
@[simp] lemma toCC_ofCC (x : WithCarnotCaratheodory I M D) : toCC x.ofCC = x := rfl

variable (I M D) in
/-- Canonical equivalence between `WithCarnotCaratheodory I M D` and `M`. -/
def equiv : WithCarnotCaratheodory I M D ≃ M := ⟨ofCC, toCC, toCC_ofCC, ofCC_toCC⟩

/-- Forward evaluation of `WithCarnotCaratheodory.equiv`. -/
@[simp] lemma equiv_apply (x : WithCarnotCaratheodory I M D) : equiv I M D x = x.ofCC := by rfl

/-- Inverse evaluation of `WithCarnotCaratheodory.equiv`. -/
@[simp] lemma equiv_symm_apply (x : M) : (equiv I M D).symm x = toCC x := by rfl

/-- `WithCarnotCaratheodory I M D` inherits `Inhabited` from `M`. -/
instance instInhabited [Inhabited M] : Inhabited (WithCarnotCaratheodory I M D) := ⟨toCC default⟩

/-- `WithCarnotCaratheodory I M D` inherits `Nonempty` from `M`. -/
instance instNonempty [Nonempty M] : Nonempty (WithCarnotCaratheodory I M D) :=
  Nonempty.map toCC ‹Nonempty M›

/-- `WithCarnotCaratheodory I M D` inherits `Nontrivial` from `M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (WithCarnotCaratheodory I M D) :=
  (equiv I M D).nontrivial
end BasicEquiv
section PseudoEMetric
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- Canonical `PseudoEMetricSpace` structure on `WithCarnotCaratheodory I M D`. -/
instance instPseudoEMetricSpace : PseudoEMetricSpace (WithCarnotCaratheodory I M D) :=
  PseudoEMetricSpace.ofEDist (fun x y ↦ carnotCaratheodoryEDist I D x.ofCC y.ofCC)
    (fun x ↦ carnotCaratheodoryEDist_self x.ofCC)
    (fun x y ↦ carnotCaratheodoryEDist_comm x.ofCC y.ofCC)
    (fun x y z ↦ carnotCaratheodoryEDist_triangle x.ofCC y.ofCC z.ofCC)

/-- Extended distance on `WithCarnotCaratheodory I M D` equals `carnotCaratheodoryEDist`. -/
@[simp, grind =] lemma edist_eq (x y : WithCarnotCaratheodory I M D) :
    edist x y = carnotCaratheodoryEDist I D x.ofCC y.ofCC := by rfl

/-- Extended distance between `toCC x` and `toCC y` in `WithCarnotCaratheodory I M D`. -/
@[grind =] lemma edist_toCC (x y : M) :
    edist (toCC x : WithCarnotCaratheodory I M D) (toCC y) =
      carnotCaratheodoryEDist I D x y := by rfl

/-- If `γ : ℝ → M` is `C¹` and horizontal on `[0, 1]` with `pathELength I γ 0 1 ≠ ⊤`, then the
lifted curve `toCC ∘ γ` is continuous on `[0, 1]` for the Carnot–Carathéodory topology. -/
theorem continuousOn_toCC_comp_of_pathELength_ne_top {γ : ℝ → M}
    (hγ : CMDiff[Icc 0 1] 1 γ) (hhor : IsHorizontalCurveOn I D γ (Icc 0 1))
    (hfin : pathELength I γ 0 1 ≠ ⊤) :
    ContinuousOn (fun t ↦ (toCC (γ t) : WithCarnotCaratheodory I M D)) (Icc 0 1) := by
  intro t ht; rw [EMetric.continuousWithinAt_iff]; intro ε hε
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  have hμfin : ∫⁻ x, ‖mfderiv 𝓘(ℝ, ℝ) I γ x 1‖ₑ ∂μ ≠ ⊤ := by
    rwa [← pathELength_eq_lintegral_mfderiv_Icc]
  have hvol : Tendsto (μ ∘ fun s : ℝ ↦ Icc (min s t) (max s t)) (𝓝[Icc 0 1] t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      fun s ↦ (Measure.restrict_apply_le _ _).trans_eq (by rw [Real.volume_Icc, max_sub_min_eq_abs])
    have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal |t - s|) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_setLIntegral_zero hμfin hvol).eventually (gt_mem_nhds hε))
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun s hs hdist ↦ ?_⟩
  have hsub : Icc (min s t) (max s t) ⊆ Icc 0 1 :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hpath_lt : pathELength I γ (min s t) (max s t) < ε := by
    have hlt : ∫⁻ x in Icc (min s t) (max s t), ‖mfderiv 𝓘(ℝ, ℝ) I γ x 1‖ₑ ∂μ < ε :=
      hball ⟨Metric.mem_ball.mpr
        ((ENNReal.ofReal_lt_ofReal_iff hδ).mp (edist_dist s t ▸ hdist)), hs⟩
    dsimp only [μ] at hlt
    rwa [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      ← pathELength_eq_lintegral_mfderiv_Icc] at hlt
  have hγ_s : CMDiff[Icc (min s t) (max s t)] 1 γ := hγ.mono hsub
  have hhor_s : IsHorizontalCurveOn I D γ (Icc (min s t) (max s t)) :=
    hhor.comp (hγ.mdifferentiableOn one_ne_zero) differentiableOn_id hsub
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst] at hγ_s hhor_s hpath_lt
    exact (carnotCaratheodoryEDist_le_pathELength hγ_s hhor_s rfl rfl hst).trans_lt hpath_lt
  · rw [min_eq_right hts, max_eq_left hts] at hγ_s hhor_s hpath_lt
    rw [edist_toCC, carnotCaratheodoryEDist_comm]
    exact (carnotCaratheodoryEDist_le_pathELength hγ_s hhor_s rfl rfl hts).trans_lt hpath_lt
end PseudoEMetric
section EMetric
variable {I : ModelWithCorners ℝ E H} {N : Type*} [EMetricSpace N] [ChartedSpace H N]
  [Bundle.RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N]
  {D : ∀ x : N, Submodule ℝ (TangentSpace I x)}

/-- On a separated Riemannian manifold `N`, `WithCarnotCaratheodory I N D` is an `EMetricSpace`. -/
instance instEMetricSpace : EMetricSpace (WithCarnotCaratheodory I N D) :=
  { instPseudoEMetricSpace with
    eq_of_edist_eq_zero := fun h ↦ WithCarnotCaratheodory.ext
      ((carnotCaratheodoryEDist_eq_zero_iff D).mp h) }

/-- The forgetful map `ofCC : WithCarnotCaratheodory I N D → N` is `1`-Lipschitz. -/
theorem lipschitzWith_one_ofCC :
    LipschitzWith 1 (ofCC : WithCarnotCaratheodory I N D → N) := fun x y ↦ by
  simpa only [ENNReal.coe_one, one_mul, edist_eq] using
    edist_le_carnotCaratheodoryEDist D x.ofCC y.ofCC

/-- The Carnot–Carathéodory topology on `WithCarnotCaratheodory I N D` refines that of `N`. -/
theorem continuous_ofCC : Continuous (ofCC : WithCarnotCaratheodory I N D → N) :=
  lipschitzWith_one_ofCC.continuous

/-- Genuine `MetricSpace` on `WithCarnotCaratheodory I N D` when `carnotCaratheodoryEDist ≠ ⊤`. -/
@[expose, reducible] def metricSpaceOfNeTop
    (hfin : ∀ x y : N, carnotCaratheodoryEDist I D x y ≠ ⊤) :
    MetricSpace (WithCarnotCaratheodory I N D) :=
  EMetricSpace.toMetricSpace fun x y ↦ hfin x.ofCC y.ofCC
end EMetric

end WithCarnotCaratheodory
section VariationAndLengthSpace
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- Intrinsic total-variation bound: for every horizontal `C¹` curve `γ` on `[a, b]`, its
`WithCarnotCaratheodory` variation on `[a, b]` is at most `pathELength I γ a b`. -/
theorem eVariationOn_le_pathELength_of_isHorizontalCurveOn {γ : ℝ → M} {a b : ℝ}
    (hγ : CMDiff[Icc a b] 1 γ) (hhor : IsHorizontalCurveOn I D γ (Icc a b)) :
    eVariationOn (fun t ↦ (WithCarnotCaratheodory.toCC (γ t) : WithCarnotCaratheodory I M D))
      (Icc a b) ≤ pathELength I γ a b := by
  refine iSup_le ?_
  rintro ⟨m, u, hu_mono, hu_mem⟩
  have hdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b) := hγ.mdifferentiableOn one_ne_zero
  have hstep : ∀ i : ℕ,
      edist (WithCarnotCaratheodory.toCC (γ (u (i + 1))) : WithCarnotCaratheodory I M D)
        (WithCarnotCaratheodory.toCC (γ (u i))) ≤ pathELength I γ (u i) (u (i + 1)) := fun i ↦ by
    have hsub : Icc (u i) (u (i + 1)) ⊆ Icc a b := Icc_subset_Icc (hu_mem i).1 (hu_mem (i + 1)).2
    rw [edist_comm, WithCarnotCaratheodory.edist_toCC]
    exact carnotCaratheodoryEDist_le_pathELength (hγ.mono hsub)
      (hhor.comp hdiff differentiableOn_id hsub) rfl rfl (hu_mono (Nat.le_succ i))
  have hsum_eq : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, pathELength I γ (u i) (u (i + 1)) = pathELength I γ (u 0) (u k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih,
        pathELength_add (hu_mono (Nat.zero_le k)) (hu_mono (Nat.le_succ k))]
  exact (Finset.sum_le_sum fun i _ ↦ hstep i).trans
    ((hsum_eq m).trans_le (pathELength_mono (hu_mem 0).1 (hu_mem m).2))
namespace WithCarnotCaratheodory

/-- `WithCarnotCaratheodory I M D` is an extended `TauCeti.IsLengthSpace`. -/
instance instIsLengthSpace :
    TauCeti.IsLengthSpace (WithCarnotCaratheodory I M D) := by
  refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc ↦ ?_
  obtain ⟨r, hxy_r, hr_c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  obtain ⟨γ, h0, h1, hγ, hhor, hlen⟩ := exists_lt_of_carnotCaratheodoryEDist_lt hxy_r
  refine ⟨fun t ↦ WithCarnotCaratheodory.toCC (γ t),
    ⟨WithCarnotCaratheodory.continuousOn_toCC_comp_of_pathELength_ne_top hγ hhor
      (hlen.trans_le le_top).ne_top, by simp [h0], by simp [h1]⟩, ?_⟩
  exact (eVariationOn_le_pathELength_of_isHorizontalCurveOn hγ hhor).trans_lt (hlen.trans hr_c)

end WithCarnotCaratheodory
/-- `PseudoMetricSpace` on `WithCarnotCaratheodory I M D` when `carnotCaratheodoryEDist ≠ ⊤`. -/
@[expose, reducible] def WithCarnotCaratheodory.pseudoMetricSpaceOfNeTop
    (hfin : ∀ x y : M, carnotCaratheodoryEDist I D x y ≠ ⊤) :
    PseudoMetricSpace (WithCarnotCaratheodory I M D) :=
  PseudoEMetricSpace.toPseudoMetricSpace fun x y ↦ hfin x.ofCC y.ofCC

/-- Length-space structure on `WithCarnotCaratheodory I M D` when `carnotCaratheodoryEDist ≠ ⊤`. -/
theorem WithCarnotCaratheodory.isLengthSpace_of_ne_top
    (hfin : ∀ x y : M, carnotCaratheodoryEDist I D x y ≠ ⊤) :
    let _ : PseudoMetricSpace (WithCarnotCaratheodory I M D) :=
      WithCarnotCaratheodory.pseudoMetricSpaceOfNeTop hfin
    TauCeti.IsLengthSpace (WithCarnotCaratheodory I M D) := by
  let _ : PseudoMetricSpace (WithCarnotCaratheodory I M D) :=
    WithCarnotCaratheodory.pseudoMetricSpaceOfNeTop hfin
  exact ⟨fun x y ↦ WithCarnotCaratheodory.instIsLengthSpace.edist_eq_iInf x y⟩
end VariationAndLengthSpace

end WithCarnotCaratheodory
section SubRiemannianEnergy
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [∀ x : M, ENorm (TangentSpace I x)]
variable (I) in
/-- The extended kinetic energy `∫⁻ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ ^ 2` of a curve
`γ : ℝ → M` on `[a, b]`. -/
def pathEEnergy (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ := ∫⁻ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ ^ 2

variable (I) in
/-- Definitional unfolding of `Manifold.pathEEnergy`. -/
lemma pathEEnergy_def (γ : ℝ → M) (a b : ℝ) :
    pathEEnergy I γ a b = ∫⁻ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ ^ 2 := by rfl

/-- `Manifold.pathEEnergy` computed over the open interval `Ioo a b`. -/
lemma pathEEnergy_eq_lintegral_mfderiv_Ioo {γ : ℝ → M} {a b : ℝ} :
    pathEEnergy I γ a b = ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ ^ 2 := by
  rw [pathEEnergy_def, restrict_Ioo_eq_restrict_Icc]

/-- Path energy over a degenerate interval `[a, a]` vanishes. -/
@[simp] lemma pathEEnergy_self (γ : ℝ → M) (a : ℝ) : pathEEnergy I γ a a = 0 := by
  simp [pathEEnergy]

/-- Interval additivity of `Manifold.pathEEnergy` for `a ≤ b ≤ c`. -/
lemma pathEEnergy_add {γ : ℝ → M} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathEEnergy I γ a b + pathEEnergy I γ b c = pathEEnergy I γ a c := by
  symm
  rw [pathEEnergy, (Icc_union_Ioc_eq_Icc hab hbc).symm, lintegral_union measurableSet_Ioc]; swap
  · exact disjoint_iff_forall_ne.mpr fun s hs t ht ↦ (hs.2.trans_lt ht.1).ne
  simp [restrict_Ioc_eq_restrict_Icc, pathEEnergy]

variable (I) in
/-- The sub-Riemannian extended energy `E_SR^D(x, y) ∈ ℝ≥0∞` between `x` and `y`: the infimum of
`pathEEnergy I γ 0 1` over all horizontal `C¹` curves `γ` on `[0, 1]` joining `x` to `y`. -/
def subRiemannianEEnergy (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : γ 0 = x) (_ : γ 1 = y) (_ : CMDiff[Icc 0 1] 1 γ)
    (_ : IsHorizontalCurveOn I D γ (Icc 0 1)), pathEEnergy I γ 0 1

variable (I) in
/-- Definitional unfolding of `Manifold.subRiemannianEEnergy`. -/
lemma subRiemannianEEnergy_def (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x y : M) :
    subRiemannianEEnergy I D x y =
      ⨅ (γ : ℝ → M) (_ : γ 0 = x) (_ : γ 1 = y) (_ : CMDiff[Icc 0 1] 1 γ)
        (_ : IsHorizontalCurveOn I D γ (Icc 0 1)), pathEEnergy I γ 0 1 := by rfl

/-- Upper bound on `Manifold.subRiemannianEEnergy` from any horizontal `C¹` curve on `[0, 1]`. -/
lemma subRiemannianEEnergy_le_pathEEnergy {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {γ : ℝ → M} {x y : M} (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hγ : CMDiff[Icc 0 1] 1 γ) (hhor : IsHorizontalCurveOn I D γ (Icc 0 1)) :
    subRiemannianEEnergy I D x y ≤ pathEEnergy I γ 0 1 := by
  rw [subRiemannianEEnergy_def]
  exact iInf_le_of_le γ <| iInf_le_of_le h0 <| iInf_le_of_le h1 <| iInf_le_of_le hγ <|
    iInf_le _ hhor

/-- The sub-Riemannian extended energy from any point to itself vanishes. -/
@[simp] lemma subRiemannianEEnergy_self [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    subRiemannianEEnergy I D x x = 0 := by
  refine le_antisymm ?_ bot_le
  refine (subRiemannianEEnergy_le_pathEEnergy (γ := fun _ ↦ x) rfl rfl contMDiffOn_const
    (isHorizontalCurveOn_const x (Icc 0 1))).trans_eq ?_
  have hz : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ x) t 1‖ₑ ^ 2 = 0 := fun t ↦ by
    rw [mfderiv_const, zero_apply, ← zero_smul ℝ (0 : TangentSpace I x), eNorm_smul]; simp
  rw [pathEEnergy_def]; simp_rw [hz]; simp

/-- **Cauchy–Schwarz length–energy inequality.** For every curve `γ : ℝ → M` and `a ≤ b`,
`(pathELength I γ a b) ^ 2 ≤ ENNReal.ofReal (b - a) * pathEEnergy I γ a b`. -/
theorem pathELength_sq_le_mul_pathEEnergy (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b) :
    pathELength I γ a b ^ 2 ≤ ENNReal.ofReal (b - a) * pathEEnergy I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathEEnergy_def]
  set f : ℝ → ℝ≥0∞ := fun t ↦ ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ
  set L : ℝ≥0∞ := ∫⁻ t in Icc a b, f t; set E_val : ℝ≥0∞ := ∫⁻ t in Icc a b, f t ^ 2
  set T : ℝ≥0∞ := ENNReal.ofReal (b - a)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [L]
  have hT_pos : 0 < T := ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hT_ne_top : T ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ c : ℝ≥0, 2 * (c : ℝ≥0∞) * L ≤ (c : ℝ≥0∞) ^ 2 * T + E_val := fun c ↦ by
    calc 2 * (c : ℝ≥0∞) * L
        = ∫⁻ t in Icc a b, (2 * (c : ℝ≥0∞) * f t) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)]
      _ ≤ ∫⁻ t in Icc a b, ((c : ℝ≥0∞) ^ 2 + f t ^ 2) := lintegral_mono fun t ↦ by
          rcases eq_or_ne (f t) ⊤ with htop | hfin
          · rcases eq_or_ne c 0 with rfl | hc <;> simp [htop]
          · lift f t to ℝ≥0 using hfin with u; norm_cast
            exact_mod_cast (by nlinarith [sq_nonneg ((c : ℝ) - u)] :
              2 * (c : ℝ) * u ≤ (c : ℝ) ^ 2 + (u : ℝ) ^ 2)
      _ = (∫⁻ _ in Icc a b, (c : ℝ≥0∞) ^ 2) + E_val := lintegral_add_left measurable_const _
      _ = (c : ℝ≥0∞) ^ 2 * T + E_val := by rw [setLIntegral_const, Real.volume_Icc]
  rcases eq_or_ne E_val ⊤ with hEtop | hEfin
  · rw [hEtop, ENNReal.mul_top hT_pos.ne']; exact le_top
  have hLfin : L ≠ ⊤ := fun hLtop ↦ by
    have h1 := key 1; rw [hLtop] at h1; simp [hT_ne_top, hEfin] at h1
  lift L to ℝ≥0 using hLfin with l; lift E_val to ℝ≥0 using hEfin with e
  lift T to ℝ≥0 using hT_ne_top with τ
  have hτ : (0 : ℝ) < τ := by exact_mod_cast hT_pos
  have hc' : 2 * ((l : ℝ) / τ) * l ≤ ((l : ℝ) / τ) ^ 2 * τ + e := by exact_mod_cast key (l / τ)
  have hid : 2 * ((l : ℝ) / τ) * l - ((l : ℝ) / τ) ^ 2 * τ = (l : ℝ) ^ 2 / τ := by field_simp; ring
  have h1 : (l : ℝ) ^ 2 / τ ≤ e := by linarith
  norm_cast; exact_mod_cast (mul_comm (e : ℝ) τ ▸ (div_le_iff₀ hτ).mp h1)

/-- Constant-speed equality in Cauchy–Schwarz when `‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ = c` on `Ioo a b`. -/
theorem pathELength_sq_eq_mul_pathEEnergy_of_const_speed {γ : ℝ → M} {a b : ℝ} {c : ℝ≥0}
    (hc : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ = c) :
    pathELength I γ a b ^ 2 = ENNReal.ofReal (b - a) * pathEEnergy I γ a b := by
  have hL : pathELength I γ a b = (c : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, setLIntegral_congr_fun measurableSet_Ioo hc,
      setLIntegral_const, Real.volume_Ioo]
  rw [hL, pathEEnergy_eq_lintegral_mfderiv_Ioo,
    setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by rw [hc t ht]),
    setLIntegral_const, Real.volume_Ioo]; ring

/-- Sub-Riemannian inequality `carnotCaratheodoryEDist ^ 2 ≤ subRiemannianEEnergy`. -/
theorem carnotCaratheodoryEDist_sq_le_subRiemannianEEnergy
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x y : M) :
    carnotCaratheodoryEDist I D x y ^ 2 ≤ subRiemannianEEnergy I D x y := by
  rw [subRiemannianEEnergy_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hhor ↦ ?_
  have hle : carnotCaratheodoryEDist I D x y ≤ pathELength I γ 0 1 := by
    rw [carnotCaratheodoryEDist_def]
    exact iInf_le_of_le γ <| iInf_le_of_le h0 <| iInf_le_of_le h1 <| iInf_le_of_le hγ <|
      iInf_le _ hhor
  exact (pow_le_pow_left hle 2).trans
    ((pathELength_sq_le_mul_pathEEnergy γ zero_le_one).trans_eq (by simp))
end SubRiemannianEnergy
section Submersion
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- Along a globally differentiable globally horizontal curve `γ`, a differentiable map `p : M → V`
sending `D` into a closed subspace `W ⊆ V` satisfies `p (γ b) - p (γ a) ∈ W`. -/
theorem sub_mem_of_isHorizontalCurve {γ : ℝ → M} (hhor : IsHorizontalCurve I D γ)
    (hd : MDifferentiable 𝓘(ℝ, ℝ) I γ) {p : M → V} (hp : MDifferentiable I 𝓘(ℝ, V) p)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V))
    (hDp : ∀ z, (D z).map (mvfderiv I p z).toLinearMap ≤ W) (a b : ℝ) :
    p (γ b) - p (γ a) ∈ W := by
  let _ : IsClosed (W : Set V) := hW
  have hlc : IsLocallyConstant (W.mkQL ∘ p ∘ γ) := (IsLocallyConstant.iff_eventually_eq _).mpr
    fun t ↦ (TauCeti.IsHorizontalMap.eventually_sub_mem hhor hd.mdifferentiableOn isOpen_univ
      hp.mdifferentiableOn isOpen_univ hW (fun z _ ↦ hDp z) (mem_univ t) (mem_univ (γ t))).mono
      fun _ hs ↦ (Submodule.Quotient.eq W).2 hs
  exact (Submodule.Quotient.eq W).1 (hlc.apply_eq_of_preconnectedSpace b a)

/-- If `p : M → V` is everywhere differentiable and sends `D` into a closed subspace `W ⊆ V`, then
`carnotCaratheodoryEDist I D x y < ⊤` forces `p y - p x ∈ W`. -/
theorem sub_mem_of_carnotCaratheodoryEDist_lt_top
    [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    {p : M → V} (hp : MDifferentiable I 𝓘(ℝ, V) p) {W : Submodule ℝ V} (hW : IsClosed (W : Set V))
    (hDp : ∀ z, (D z).map (mvfderiv I p z).toLinearMap ≤ W)
    {x y : M} (hlt : carnotCaratheodoryEDist I D x y < ⊤) : p y - p x ∈ W := by
  obtain ⟨η, h0, h1, hη, hhor, -⟩ := exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hlt
  exact h0 ▸ h1 ▸ sub_mem_of_isHorizontalCurve hhor (hη.mdifferentiable one_ne_zero) hp hW hDp 0 1
end Submersion
end ModelManifold
section PlaneWitness
/-- Constant rank-one horizontal line distribution `ℝ e₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def planeHorizontalDist (x : EuclideanSpace ℝ (Fin 2)) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  Submodule.span ℝ {(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 0 1)}

/-- Definitional unfolding of `Manifold.planeHorizontalDist`. -/
lemma planeHorizontalDist_def :
    planeHorizontalDist = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Submodule.span ℝ {(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 0 1)} := by rfl

/-- Pointwise evaluation of `Manifold.planeHorizontalDist`. -/
@[simp, grind =] lemma planeHorizontalDist_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeHorizontalDist x =
      Submodule.span ℝ {(NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 0 1)} := by rfl

/-- Coordinate characterization of membership in `Manifold.planeHorizontalDist`. -/
lemma mem_planeHorizontalDist_iff {x : EuclideanSpace ℝ (Fin 2)}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x} :
    v ∈ planeHorizontalDist x ↔ (NormedSpace.fromTangentSpace x v) 1 = 0 := by
  rw [planeHorizontalDist_apply, Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨c, rfl⟩; simp, fun hv ↦ ⟨(NormedSpace.fromTangentSpace x v) 0, ?_⟩⟩
  apply (NormedSpace.fromTangentSpace x).injective
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [hv]

private lemma mem_planeHorizontalDist_of_vec {x v : EuclideanSpace ℝ (Fin 2)} :
    (NormedSpace.fromTangentSpace x).symm v ∈ planeHorizontalDist x ↔ v 1 = 0 := by
  rw [mem_planeHorizontalDist_iff, ContinuousLinearEquiv.apply_symm_apply]

/-- Exact Carnot–Carathéodory distance on `EuclideanSpace ℝ (Fin 2)` for `planeHorizontalDist`:
`‖x 0 - y 0‖ₑ` when `x 1 = y 1` and `⊤` otherwise. -/
theorem carnotCaratheodoryEDist_planeHorizontalDist (x y : EuclideanSpace ℝ (Fin 2)) :
    carnotCaratheodoryEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeHorizontalDist x y =
      if x 1 = y 1 then ‖x 0 - y 0‖ₑ else ⊤ := by
  split_ifs with h1
  · have hedist : edist x y = ‖x 0 - y 0‖ₑ := by
      have hsq := EuclideanSpace.norm_sq_eq (x - y); rw [Fin.sum_univ_two] at hsq
      simp only [PiLp.sub_apply, h1, sub_self, norm_zero, sq_eq_zero_iff.mpr rfl, add_zero,
        Real.norm_eq_abs] at hsq
      rw [eDist_eq_eNorm_sub, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      exact congrArg ENNReal.ofNNReal (NNReal.eq <|
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rwa [Real.norm_eq_abs]))
    refine le_antisymm ?_ (hedist ▸ edist_le_carnotCaratheodoryEDist planeHorizontalDist x y)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := ⇑(ContinuousAffineMap.lineMap (R := ℝ) x y)
    have hγ : CMDiff[Icc 0 1] 1 γ :=
      contMDiffOn_iff_contDiffOn.mpr (ContinuousAffineMap.lineMap (R := ℝ) x y).contDiff.contDiffOn
    have hhor : IsHorizontalCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        planeHorizontalDist γ (Icc 0 1) := isHorizontalCurveOn_iff_curveVelocityWithin.mpr
      fun t ht ↦ by
        have hd : HasDerivAt γ (y - x) t := by
          change HasDerivAt (fun s : ℝ ↦ AffineMap.lineMap x y s) (y - x) t
          simpa [AffineMap.lineMap_apply_module'] using
            ((hasDerivAt_id t).smul_const (y - x)).add_const x
        rw [show TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Icc 0 1) t =
          (NormedSpace.fromTangentSpace (γ t)).symm (derivWithin γ (Icc 0 1) t) by
            rw [TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
              NormedSpace.fromTangentSpace_symm_apply],
          mem_planeHorizontalDist_of_vec,
          hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
          PiLp.sub_apply, h1, sub_self]
    have hγ0 : γ 0 = x := by simp [γ, ContinuousAffineMap.coe_lineMap_eq]
    have hγ1 : γ 1 = y := by simp [γ, ContinuousAffineMap.coe_lineMap_eq]
    exact (carnotCaratheodoryEDist_le_pathELength hγ hhor hγ0 hγ1 zero_le_one).trans_eq
      ((TauCeti.Manifold.pathELength_lineMap x y).trans (eDist_eq_eNorm_sub x y ▸ hedist))
  · refine eq_top_iff.mpr (not_lt.mp fun hlt ↦ h1 ?_)
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    have hp : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable.mdifferentiable
    have hDp : ∀ z : EuclideanSpace ℝ (Fin 2),
        (planeHorizontalDist z).map (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p z).toLinearMap ≤
          (⊥ : Submodule ℝ ℝ) := fun z ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦ by
      rw [Submodule.mem_comap, Submodule.mem_bot, ContinuousLinearMap.coe_coe,
        TauCeti.mvfderiv_eq_fderiv_apply, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv]
      exact mem_planeHorizontalDist_iff.mp hv
    have hmem := sub_mem_of_carnotCaratheodoryEDist_lt_top hp isClosed_singleton hDp hlt
    rw [Submodule.mem_bot, sub_eq_zero] at hmem; exact hmem.symm

private lemma isHorizontalCurve_plane_line (i : Fin 2) :
    IsHorizontalCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeHorizontalDist
      (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) ↔
        (EuclideanSpace.single i (1 : ℝ)) 1 = 0 := by
  have hpt (t : ℝ) : TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ)) t ∈
        planeHorizontalDist (t • EuclideanSpace.single i (1 : ℝ)) ↔
      (EuclideanSpace.single i (1 : ℝ)) 1 = 0 := by
    have hd : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) t := by
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [show TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ t =
      (NormedSpace.fromTangentSpace _).symm (deriv _ t) by
        rw [TauCeti.Manifold.curveVelocity_eq_deriv, NormedSpace.fromTangentSpace_symm_apply],
      mem_planeHorizontalDist_of_vec, hd.deriv]
  exact isHorizontalCurve_iff_curveVelocity.trans
    ⟨fun h ↦ (hpt 0).mp (h 0), fun h t ↦ (hpt t).mpr h⟩

-- Non-vacuity witness: the curve `t ↦ (t, 0)` in `EuclideanSpace ℝ (Fin 2)` is globally
-- horizontal for `planeHorizontalDist`, whereas the vertical curve `t ↦ (0, t)` is not horizontal.
example :
    IsHorizontalCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeHorizontalDist
        (fun t : ℝ ↦ t • EuclideanSpace.single 0 1) ∧
      ¬ IsHorizontalCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeHorizontalDist
        (fun t : ℝ ↦ t • EuclideanSpace.single 1 1) := by
  rw [isHorizontalCurve_plane_line 0, isHorizontalCurve_plane_line 1]; simp
end PlaneWitness

end Manifold

namespace TauCeti.Foliation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  {n : ℕ∞ω} {k : ℕ} [IsManifold I (n + 1) M] (F : Foliation I n M k)

/-- Leaf confinement: `carnotCaratheodoryEDist I F.distribution x y < ⊤ → y ∈ F.leaf x`. -/
theorem mem_leaf_of_carnotCaratheodoryEDist_lt_top {x y : M}
    (h : Manifold.carnotCaratheodoryEDist I F.distribution x y < ⊤) : y ∈ F.leaf x := by
  obtain ⟨η, h0, h1, hη, hhor, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt h
  exact (h0 ▸ F.range_subset_leaf_of_isHorizontalMap hhor hη 0) ⟨1, h1⟩

/-- Leaf obstruction: `y ∉ F.leaf x → carnotCaratheodoryEDist I F.distribution x y = ⊤`. -/
theorem carnotCaratheodoryEDist_eq_top_of_notMem_leaf {x y : M} (h : y ∉ F.leaf x) :
    Manifold.carnotCaratheodoryEDist I F.distribution x y = ⊤ :=
  eq_top_iff.mpr (not_lt.mp fun hlt ↦ h (F.mem_leaf_of_carnotCaratheodoryEDist_lt_top hlt))

end TauCeti.Foliation
