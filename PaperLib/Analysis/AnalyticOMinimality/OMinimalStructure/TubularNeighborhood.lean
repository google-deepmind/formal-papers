module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PositiveMinorant
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.EuclideanDifferential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Definable Tubular Neighborhoods and Shrunk Tubes

Develops `D`-definable `C^q` closest-point tubular neighborhoods `(U, r)` of Euclidean subsets
`M ⊆ EuclideanSpace ℝ (Fin n)` over `Real.OMinimalStructure`
(`Real.OMinimalStructure.IsDefinableTubularNhds`) together with shrunk tubular neighborhoods
`U_δ = {x ∈ U | r x ∈ M ∧ ‖x - r x‖ < δ (r x)}` (`Real.OMinimalStructure.definableShrunkTube`).

1. **Definable tubular neighborhoods**: openness, containment, Euclidean definability of `U`, `r`,
   and the base `M`, `C^q` smoothness, closest-point distance realization
   (`norm_sub_eq_infDist`), uniqueness (`eq_of_norm_sub_le`), and regularity monotonicity.
2. **Differential and orthogonality properties**: along `M`, when `1 ≤ q`, the intrinsic
   differential `Manifold.submanifoldFDeriv M r x` is the tangent-subspace inclusion and
   `fderiv ℝ r x v = v` for every `v ∈ Manifold.euclideanTangentSubspace M x`
   (`fderiv_apply_of_mem_tangent`). When `M` is a `C^s` embedded submanifold (`1 ≤ s`), the
   normal vector `x - r x` is orthogonal to `Manifold.euclideanTangentSubspace M (r x)` for every
   `x ∈ U` (`inner_sub_tangent_eq_zero`).
3. **Shrunk tubular neighborhoods**: characterization by distance or `Metric.infDist`, preservation
   of `IsDefinableTubularNhds` under shrinking by any `δ ∈ 𝒟⁺(M)` (`shrunkTube`), and existence of
   `δ ∈ 𝒟⁺(M)` with `δ < 1` and `closure (definableShrunkTube M U r δ) ⊆ U` when `M` is closed
   (`exists_shrunkTube_closure_subset`).
4. **Concrete witnesses**: a noncompact coordinate line in `ℝ²` admitting a global `C^∞`
   semialgebraic tubular neighborhood, failure of `{0, 2} ⊆ ℝ` to admit a global tubular
   neighborhood, and failure of `ℤ ⊆ ℝ` to admit any definable tubular neighborhood.

## Main declarations

- `Real.OMinimalStructure.IsDefinableTubularNhds`,
  `Real.OMinimalStructure.isDefinableTubularNhds_def`,
  `Real.OMinimalStructure.isDefinableTubularNhds_iff`: definable `C^q` tubular neighborhood
  predicate and characterization.
- `Real.OMinimalStructure.IsDefinableTubularNhds.*`: structural, closest-point, differential, and
  orthogonality API (`isOpen`, `subset`, `isDefinableEuclidean`, `isDefinableEuclideanMap`,
  `contDiffOn`, `continuousOn`, `mapsTo`, `eq_self_of_mem`, `norm_sub_lt_of_ne`,
  `isDefinableEuclidean_base`, `norm_sub_le`, `eq_of_norm_sub_le`, `norm_sub_eq_infDist`,
  `mono_regularity`, `differentiableAt`, `submanifoldFDeriv_eq`, `submanifoldFDeriv_apply`,
  `fderiv_apply_of_mem_tangent`, `inner_sub_tangent_eq_zero`).
- `Real.OMinimalStructure.definableShrunkTube`, `Real.OMinimalStructure.definableShrunkTube_def`,
  `Real.OMinimalStructure.mem_definableShrunkTube_iff`,
  `Real.OMinimalStructure.definableShrunkTube_subset`,
  `Real.OMinimalStructure.definableShrunkTube_eq_of_mapsTo`,
  `Real.OMinimalStructure.IsDefinableTubularNhds.definableShrunkTube_eq_norm`,
  `Real.OMinimalStructure.IsDefinableTubularNhds.definableShrunkTube_eq_infDist`,
  `Real.OMinimalStructure.IsDefinableTubularNhds.shrunkTube`,
  `Real.OMinimalStructure.exists_shrunkTube_closure_subset`: shrunk tubes and closure-containment
  existence.
- `Real.OMinimalStructure.isDefinableTubularNhds_coordLine`,
  `Real.OMinimalStructure.isDefinableTubularNhds_semialgebraic_coordLine`,
  `Real.OMinimalStructure.not_isDefinableTubularNhds_twoPoints`,
  `Real.OMinimalStructure.not_isDefinableTubularNhds_intCast`: positive and negative witnesses.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace

namespace Real

namespace OMinimalStructure

/-! ### Definable Tubular Neighborhoods -/

/-- `(U, r)` is a `D`-definable `C^q` tubular neighborhood of `M ⊆ EuclideanSpace ℝ (Fin n)` if
`U` is an open `D`-definable neighborhood of `M` and `r : U → M` is a `D`-definable `C^q`
retraction realizing the unique closest point in `M` to each `x ∈ U`. -/
def IsDefinableTubularNhds (D : OMinimalStructure) {n : ℕ} (q : ℕ∞ω)
    (M U : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen U ∧ M ⊆ U ∧ D.IsDefinableEuclidean U ∧ D.IsDefinableEuclideanMap U r ∧
    ContDiffOn ℝ q r U ∧ Set.MapsTo r U M ∧ (∀ x ∈ M, r x = x) ∧
    ∀ x ∈ U, ∀ y ∈ M, y ≠ r x → ‖x - r x‖ < ‖x - y‖

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableTubularNhds`. -/
theorem isDefinableTubularNhds_def (D : OMinimalStructure) {n : ℕ} (q : ℕ∞ω)
    (M U : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    D.IsDefinableTubularNhds q M U r =
      (IsOpen U ∧ M ⊆ U ∧ D.IsDefinableEuclidean U ∧ D.IsDefinableEuclideanMap U r ∧
        ContDiffOn ℝ q r U ∧ Set.MapsTo r U M ∧ (∀ x ∈ M, r x = x) ∧
        ∀ x ∈ U, ∀ y ∈ M, y ≠ r x → ‖x - r x‖ < ‖x - y‖) := by
  rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableTubularNhds`. -/
@[simp, grind =]
theorem isDefinableTubularNhds_iff {D : OMinimalStructure} {n : ℕ} {q : ℕ∞ω}
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    D.IsDefinableTubularNhds q M U r ↔
      IsOpen U ∧ M ⊆ U ∧ D.IsDefinableEuclidean U ∧ D.IsDefinableEuclideanMap U r ∧
        ContDiffOn ℝ q r U ∧ Set.MapsTo r U M ∧ (∀ x ∈ M, r x = x) ∧
        ∀ x ∈ U, ∀ y ∈ M, y ≠ r x → ‖x - r x‖ < ‖x - y‖ :=
  Iff.rfl

namespace IsDefinableTubularNhds

variable {D : OMinimalStructure} {n : ℕ} {q q' : ℕ∞ω}
  {M U : Set (EuclideanSpace ℝ (Fin n))}
  {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Openness of the tubular neighborhood `U`. -/
theorem isOpen (h : D.IsDefinableTubularNhds q M U r) : IsOpen U := h.1

/-- Inclusion `M ⊆ U` of the base in its tubular neighborhood. -/
theorem subset (h : D.IsDefinableTubularNhds q M U r) : M ⊆ U := h.2.1

/-- Euclidean definability of `U`. -/
theorem isDefinableEuclidean (h : D.IsDefinableTubularNhds q M U r) :
    D.IsDefinableEuclidean U :=
  h.2.2.1

/-- Euclidean definability of the tubular retraction `r` on `U`. -/
theorem isDefinableEuclideanMap (h : D.IsDefinableTubularNhds q M U r) :
    D.IsDefinableEuclideanMap U r :=
  h.2.2.2.1

/-- `C^q` smoothness of `r` on `U`. -/
theorem contDiffOn (h : D.IsDefinableTubularNhds q M U r) : ContDiffOn ℝ q r U :=
  h.2.2.2.2.1

/-- Continuity of `r` on `U`. -/
theorem continuousOn (h : D.IsDefinableTubularNhds q M U r) : ContinuousOn r U :=
  h.contDiffOn.continuousOn

/-- `r` maps `U` into `M`. -/
theorem mapsTo (h : D.IsDefinableTubularNhds q M U r) : Set.MapsTo r U M :=
  h.2.2.2.2.2.1

/-- `r` restricts to the identity on `M`. -/
theorem eq_self_of_mem (h : D.IsDefinableTubularNhds q M U r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M) : r x = x :=
  h.2.2.2.2.2.2.1 x hx

/-- Strict closest-point inequality `‖x - r x‖ < ‖x - y‖` for `y ∈ M` with `y ≠ r x`. -/
theorem norm_sub_lt_of_ne (h : D.IsDefinableTubularNhds q M U r)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ M) (hne : y ≠ r x) :
    ‖x - r x‖ < ‖x - y‖ :=
  h.2.2.2.2.2.2.2 x hx y hy hne

/-- Euclidean definability of the base `M` of a definable tubular neighborhood. -/
theorem isDefinableEuclidean_base (h : D.IsDefinableTubularNhds q M U r) :
    D.IsDefinableEuclidean M := by
  have hEq : r '' U = M := Set.ext fun y ↦
    ⟨fun ⟨_, hxU, hrx⟩ ↦ hrx ▸ h.mapsTo hxU,
      fun hyM ↦ ⟨y, h.subset hyM, h.eq_self_of_mem hyM⟩⟩
  exact (IsDefinableEuclidean.image h.isDefinableEuclideanMap h.isDefinableEuclidean
    Subset.rfl).of_eq hEq

/-- Closest-point inequality `‖x - r x‖ ≤ ‖x - y‖` for all `x ∈ U` and `y ∈ M`. -/
theorem norm_sub_le (h : D.IsDefinableTubularNhds q M U r)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ M) :
    ‖x - r x‖ ≤ ‖x - y‖ := by
  by_cases hne : y = r x
  · rw [hne]
  · exact (h.norm_sub_lt_of_ne hx hy hne).le

/-- Uniqueness of the closest point: if `x ∈ U`, `y ∈ M`, and `‖x - y‖ ≤ ‖x - r x‖`, then
`y = r x`. -/
theorem eq_of_norm_sub_le (h : D.IsDefinableTubularNhds q M U r)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ M) (hle : ‖x - y‖ ≤ ‖x - r x‖) :
    y = r x := by
  by_contra hne
  linarith [h.norm_sub_lt_of_ne hx hy hne]

/-- For every `x ∈ U`, `r x` realizes the Euclidean distance from `x` to `M`:
`‖x - r x‖ = Metric.infDist x M`. -/
theorem norm_sub_eq_infDist (h : D.IsDefinableTubularNhds q M U r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ‖x - r x‖ = Metric.infDist x M := by
  have hrx : r x ∈ M := h.mapsTo hx
  refine le_antisymm ?_
    (by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hrx)
  refine (Metric.le_infDist ⟨r x, hrx⟩).mpr fun y hy ↦ ?_
  rw [dist_eq_norm]
  exact h.norm_sub_le hx hy

/-- Monotonicity of `IsDefinableTubularNhds` in the regularity order `q' ≤ q`. -/
theorem mono_regularity (h : D.IsDefinableTubularNhds q M U r) (hq : q' ≤ q) :
    D.IsDefinableTubularNhds q' M U r :=
  isDefinableTubularNhds_iff.mpr
    ⟨h.isOpen, h.subset, h.isDefinableEuclidean, h.isDefinableEuclideanMap,
      h.contDiffOn.of_le hq, h.mapsTo, fun _ hx ↦ h.eq_self_of_mem hx,
      fun _ hx _ hy hne ↦ h.norm_sub_lt_of_ne hx hy hne⟩

/-! ### Differential and Orthogonality Properties -/

/-- When `1 ≤ q`, the tubular retraction `r` is Fréchet differentiable at every `x ∈ U`. -/
theorem differentiableAt (h : D.IsDefinableTubularNhds q M U r) (hq : 1 ≤ q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) : DifferentiableAt ℝ r x :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
    (ENat.one_le_iff_ne_zero_withTop.mp hq)

/-- At every `x ∈ M`, the intrinsic differential `Manifold.submanifoldFDeriv M r x` equals the
tangent-subspace inclusion. -/
theorem submanifoldFDeriv_eq (h : D.IsDefinableTubularNhds q M U r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M) :
    Manifold.submanifoldFDeriv M r x = (Manifold.euclideanTangentSubspace M x).subtypeL := by
  rw [Manifold.submanifoldFDeriv_congr (fun _ hy ↦ h.eq_self_of_mem hy) hx,
    Manifold.submanifoldFDeriv_id]

/-- At every `x ∈ M`, `Manifold.submanifoldFDeriv M r x` acts as the identity on tangent vectors
in `Manifold.euclideanTangentSubspace M x`. -/
theorem submanifoldFDeriv_apply (h : D.IsDefinableTubularNhds q M U r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M)
    (u : Manifold.euclideanTangentSubspace M x) :
    Manifold.submanifoldFDeriv M r x u = u := by
  rw [h.submanifoldFDeriv_eq hx, Submodule.subtypeL_apply]

/-- When `1 ≤ q`, the ambient Fréchet derivative `fderiv ℝ r x` fixes every tangent vector
`v ∈ Manifold.euclideanTangentSubspace M x` at `x ∈ M`. -/
theorem fderiv_apply_of_mem_tangent (h : D.IsDefinableTubularNhds q M U r) (hq : 1 ≤ q)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M)
    (hv : v ∈ Manifold.euclideanTangentSubspace M x) :
    fderiv ℝ r x v = v := by
  have hr_diff : DifferentiableAt ℝ r x := h.differentiableAt hq (h.subset hx)
  have hsub := congrArg (fun L ↦ L ⟨v, hv⟩)
    ((Manifold.submanifoldFDeriv_eq_of_differentiableAt M hr_diff).symm.trans
      (h.submanifoldFDeriv_eq hx))
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hsub

/-- Orthogonality of normal fibers: if `M` is a `C^s` embedded submanifold (`1 ≤ s`), then for
every `x ∈ U` and every tangent vector `v ∈ Manifold.euclideanTangentSubspace M (r x)`, the
displacement `x - r x` is orthogonal to `v`. -/
theorem inner_sub_tangent_eq_zero {d : ℕ} {s : ℕ∞ω}
    (h : D.IsDefinableTubularNhds q M U r) (hs : 1 ≤ s)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) s d M)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hv : v ∈ Manifold.euclideanTangentSubspace M (r x)) :
    ⟪x - r x, v⟫_ℝ = 0 := by
  have hrxM : r x ∈ M := h.mapsTo hx
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM
  obtain ⟨e, hrx_src, hslice, he, hesymm⟩ := hcharts (r x) hrxM
  let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d
  let u₀ : Fin d → ℝ := (e (r x)).1
  have hrx2 : (e (r x)).2 = 0 := ((hslice.mem_iff hrx_src).mp hrxM).2
  have hex : (u₀, (0 : Fin k → ℝ)) = e (r x) := Prod.ext rfl hrx2.symm
  have hrange := Manifold.range_fderiv_sliceParam_eq_euclideanTangentSubspace
    hs hrx_src hrxM hslice he hesymm
  rw [← hrange] at hv
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv
  let g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u, 0)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ g (u₀ + t • w)
  have hγ0 : γ 0 = r x := by
    change e.symm (u₀ + (0 : ℝ) • w, (0 : Fin k → ℝ)) = r x
    rw [zero_smul, add_zero, hex, e.left_inv hrx_src]
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M := by
    have htgt : (u₀, (0 : Fin k → ℝ)) ∈ e.target := hex ▸ e.map_source hrx_src
    have hcont : ContinuousAt (fun t : ℝ ↦ (u₀ + t • w, (0 : Fin k → ℝ))) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const).continuousAt
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (u₀ + t • w, (0 : Fin k → ℝ)) ∈ e.target := by
      refine hcont.preimage_mem_nhds ?_
      simpa only [zero_smul, add_zero] using e.open_target.mem_nhds htgt
    filter_upwards [hnear] with t ht
    have hsrc : γ t ∈ e.source := e.map_target ht
    have hright : e (γ t) = (u₀ + t • w, (0 : Fin k → ℝ)) := e.right_inv ht
    exact (hslice.mem_iff hsrc).mpr ⟨trivial, by rw [hright]; rfl⟩
  have hmin : IsLocalMin (fun t : ℝ ↦ ⟪x - γ t, x - γ t⟫_ℝ) 0 := by
    filter_upwards [hγ_mem] with t ht
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hγ0]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_sub_le hx ht) 2
  have hs0 : s ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hs
  have hesd : DifferentiableAt ℝ e.symm (u₀, (0 : Fin k → ℝ)) := by
    rw [hex]
    exact ((contMDiffOn_iff_contDiffOn.mp hesymm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hrx_src))).differentiableAt hs0
  have hg_diff : DifferentiableAt ℝ g u₀ :=
    hesd.comp u₀ (differentiableAt_id.prodMk (differentiableAt_const _))
  have hg_has : HasFDerivAt g (fderiv ℝ g u₀) (u₀ + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hg_diff.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ u₀ + t • w) w 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u₀ <;> simp
  have hγ_has : HasDerivAt γ v 0 := by
    convert hg_has.comp_hasDerivAt 0 hline <;> first | rfl | exact hw.symm
  have hdiff_has : HasDerivAt (fun t : ℝ ↦ x - γ t) (-v) 0 := by
    convert (hasDerivAt_const (0 : ℝ) x).sub hγ_has using 1
    simp
  have hsq_has : HasDerivAt (fun t : ℝ ↦ ⟪x - γ t, x - γ t⟫_ℝ)
      (⟪x - r x, -v⟫_ℝ + ⟪-v, x - r x⟫_ℝ) 0 := by
    simpa only [hγ0] using hdiff_has.inner ℝ hdiff_has
  have hderiv0 := hmin.hasDerivAt_eq_zero hsq_has
  rw [inner_neg_right, inner_neg_left, real_inner_comm (x - r x) v] at hderiv0
  linarith

end IsDefinableTubularNhds

/-! ### Shrunk Tubular Neighborhoods -/

/-- Shrunk tubular neighborhood `U_δ := {x ∈ U | r x ∈ M ∧ ‖x - r x‖ < δ (r x)}` associated to a
tubular retraction `(U, r)` of `M` and a positive function `δ` on `M`. When `Set.MapsTo r U M`
holds, this equals `{x ∈ U | ‖x - r x‖ < δ (r x)}`. -/
def definableShrunkTube {n : ℕ} (M U : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ U | r x ∈ M ∧ ‖x - r x‖ < δ (r x)}

/-- Definitional equation for `Real.OMinimalStructure.definableShrunkTube`. -/
theorem definableShrunkTube_def {n : ℕ} (M U : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : EuclideanSpace ℝ (Fin n) → ℝ) :
    definableShrunkTube M U r δ = {x ∈ U | r x ∈ M ∧ ‖x - r x‖ < δ (r x)} := by
  rfl

/-- Membership characterization for `Real.OMinimalStructure.definableShrunkTube`. -/
@[simp, grind =]
theorem mem_definableShrunkTube_iff {n : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ definableShrunkTube M U r δ ↔ x ∈ U ∧ r x ∈ M ∧ ‖x - r x‖ < δ (r x) :=
  Iff.rfl

/-- Inclusion `definableShrunkTube M U r δ ⊆ U`. -/
theorem definableShrunkTube_subset {n : ℕ} {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : EuclideanSpace ℝ (Fin n) → ℝ} :
    definableShrunkTube M U r δ ⊆ U :=
  fun _ hx ↦ (mem_definableShrunkTube_iff.mp hx).1

/-- When `Set.MapsTo r U M`, `definableShrunkTube M U r δ` simplifies to
`{x ∈ U | ‖x - r x‖ < δ (r x)}`. -/
@[simp]
theorem definableShrunkTube_eq_of_mapsTo {n : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr : Set.MapsTo r U M) (δ : EuclideanSpace ℝ (Fin n) → ℝ) :
    definableShrunkTube M U r δ = {x ∈ U | ‖x - r x‖ < δ (r x)} :=
  Set.ext fun _ ↦
    ⟨fun h ↦ let ⟨hxU, _, hlt⟩ := mem_definableShrunkTube_iff.mp h; ⟨hxU, hlt⟩,
      fun ⟨hxU, hlt⟩ ↦ mem_definableShrunkTube_iff.mpr ⟨hxU, hr hxU, hlt⟩⟩

/-- For a definable tubular neighborhood `(U, r)` of `M`, `definableShrunkTube M U r δ` coincides
with `{x ∈ U | ‖x - r x‖ < δ (r x)}`. -/
theorem IsDefinableTubularNhds.definableShrunkTube_eq_norm {D : OMinimalStructure} {n : ℕ}
    {q : ℕ∞ω} {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : D.IsDefinableTubularNhds q M U r) (δ : EuclideanSpace ℝ (Fin n) → ℝ) :
    definableShrunkTube M U r δ = {x ∈ U | ‖x - r x‖ < δ (r x)} :=
  definableShrunkTube_eq_of_mapsTo h.mapsTo δ

/-- For a definable tubular neighborhood `(U, r)` of `M`, `definableShrunkTube M U r δ` coincides
with `{x ∈ U | Metric.infDist x M < δ (r x)}`. -/
theorem IsDefinableTubularNhds.definableShrunkTube_eq_infDist {D : OMinimalStructure} {n : ℕ}
    {q : ℕ∞ω} {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : D.IsDefinableTubularNhds q M U r) (δ : EuclideanSpace ℝ (Fin n) → ℝ) :
    definableShrunkTube M U r δ = {x ∈ U | Metric.infDist x M < δ (r x)} :=
  Set.ext fun _ ↦
    ⟨fun hx ↦ let ⟨hxU, _, hlt⟩ := mem_definableShrunkTube_iff.mp hx
        ⟨hxU, h.norm_sub_eq_infDist hxU ▸ hlt⟩,
      fun ⟨hxU, hlt⟩ ↦ mem_definableShrunkTube_iff.mpr
        ⟨hxU, h.mapsTo hxU, (h.norm_sub_eq_infDist hxU).symm ▸ hlt⟩⟩

/-- Shrinking a `D`-definable `C^q` tubular neighborhood `(U, r)` of `M` by any `δ ∈ 𝒟⁺(M)` yields
a `D`-definable `C^q` tubular neighborhood `(definableShrunkTube M U r δ, r)` of `M`. -/
theorem IsDefinableTubularNhds.shrunkTube {D : OMinimalStructure} {n : ℕ} {q : ℕ∞ω}
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : D.IsDefinableTubularNhds q M U r) (hδ : D.IsPosDefinableContOn M δ) :
    D.IsDefinableTubularNhds q M (definableShrunkTube M U r δ) r := by
  have hEq := hU.definableShrunkTube_eq_norm δ
  have hopen : IsOpen (definableShrunkTube M U r δ) := by
    have hcont : ContinuousOn (fun x ↦ δ (r x) - ‖x - r x‖) U :=
      (hδ.continuousOn.comp hU.continuousOn hU.mapsTo).sub
        (continuous_norm.comp_continuousOn (continuousOn_id.sub hU.continuousOn))
    have hpre : definableShrunkTube M U r δ =
        U ∩ (fun x ↦ δ (r x) - ‖x - r x‖) ⁻¹' Set.Ioi (0 : ℝ) := by
      rw [hEq]; ext x; simp [sub_pos]
    exact hpre ▸ hcont.isOpen_inter_preimage hU.isOpen isOpen_Ioi
  have hMsub : M ⊆ definableShrunkTube M U r δ := fun x hxM ↦
    mem_definableShrunkTube_iff.mpr
      ⟨hU.subset hxM, (hU.eq_self_of_mem hxM).symm ▸ hxM, by
        rw [hU.eq_self_of_mem hxM, sub_self, norm_zero]; exact hδ.pos hxM⟩
  have hdef : D.IsDefinableEuclidean (definableShrunkTube M U r δ) := by
    rw [hEq]
    exact IsDefinableEuclidean.lt_fun
      ((IsDefinableEuclideanMap.id hU.isDefinableEuclidean).sub hU.isDefinableEuclideanMap).norm
      (hδ.isDefinableEuclideanFun.comp hU.isDefinableEuclideanMap hU.mapsTo)
  exact isDefinableTubularNhds_iff.mpr ⟨hopen, hMsub, hdef,
    hU.isDefinableEuclideanMap.mono hdef definableShrunkTube_subset,
    hU.contDiffOn.mono definableShrunkTube_subset,
    hU.mapsTo.mono_left definableShrunkTube_subset,
    fun _ hx ↦ hU.eq_self_of_mem hx,
    fun _ hx _ hy hne ↦ hU.norm_sub_lt_of_ne (definableShrunkTube_subset hx) hy hne⟩

/-- If `M ⊆ ℝ^n` is closed and `(U, r)` is a `D`-definable tubular neighborhood of `M`, there
exists `δ ∈ 𝒟⁺(M)` with `δ < 1` on `M` such that `closure (definableShrunkTube M U r δ) ⊆ U`. -/
theorem exists_shrunkTube_closure_subset {D : OMinimalStructure} {n : ℕ} {q : ℕ∞ω}
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hM_closed : IsClosed M) (hU : D.IsDefinableTubularNhds q M U r) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ, D.IsPosDefinableContOn M δ ∧ (∀ y ∈ M, δ y < 1) ∧
      closure (definableShrunkTube M U r δ) ⊆ U := by
  have hM_def : D.IsDefinableEuclidean M := hU.isDefinableEuclidean_base
  by_cases hUc : Uᶜ.Nonempty
  · have hUc_closed : IsClosed Uᶜ := hU.isOpen.isClosed_compl
    have hinf_pos : ∀ y ∈ M, 0 < Metric.infDist y Uᶜ := fun y hyM ↦
      (hUc_closed.notMem_iff_infDist_pos hUc).mp fun hyUc ↦ hyUc (hU.subset hyM)
    have hinf : D.IsPosDefinableContOn M (fun y ↦ Metric.infDist y Uᶜ) :=
      isPosDefinableContOn_iff.mpr
        ⟨IsDefinableEuclideanFun.infDist hM_def hU.isDefinableEuclidean.compl hUc,
          (Metric.continuous_infDist_pt Uᶜ).continuousOn, hinf_pos⟩
    let δ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ min (1 / 2) ((1 / 2) * Metric.infDist y Uᶜ)
    have hδ : D.IsPosDefinableContOn M δ :=
      (IsPosDefinableContOn.const hM_def (by norm_num : (0 : ℝ) < 1 / 2)).min
        (IsPosDefinableContOn.const_mul (by norm_num : (0 : ℝ) < 1 / 2) hinf)
    refine ⟨δ, hδ, fun y _ ↦ (min_le_left _ _).trans_lt (by norm_num), fun x hx ↦ ?_⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
    let u' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ u (k + N)
    have hu'_lim : Tendsto u' atTop (nhds x) := (tendsto_add_atTop_iff_nat N).mpr hu_lim
    have hu'_mem : ∀ k, u' k ∈ definableShrunkTube M U r δ := fun k ↦ hu_mem (k + N)
    have hr_in : ∀ k, r (u' k) ∈ M ∩ Metric.closedBall x 2 := fun k ↦ by
      have hk := mem_definableShrunkTube_iff.mp (hu'_mem k)
      refine ⟨hk.2.1, ?_⟩
      rw [Metric.mem_closedBall]
      have hd1 : dist (r (u' k)) (u' k) < 1 / 2 := by
        rw [dist_comm, dist_eq_norm]
        exact hk.2.2.trans_le (min_le_left _ _)
      linarith [dist_triangle (r (u' k)) (u' k) x, hN (k + N) (Nat.le_add_left N k)]
    obtain ⟨y₀, hy₀K, φ, hφ_mono, hφ_lim⟩ :=
      ((isCompact_closedBall x 2).inter_left hM_closed).tendsto_subseq hr_in
    have hw_lim : Tendsto (u' ∘ φ) atTop (nhds x) := hu'_lim.comp hφ_mono.tendsto_atTop
    have hle_seq : ∀ k, dist (u' (φ k)) (r (u' (φ k))) ≤
        (1 / 2) * Metric.infDist (r (u' (φ k))) Uᶜ := fun k ↦ by
      rw [dist_eq_norm]
      exact (mem_definableShrunkTube_iff.mp (hu'_mem (φ k))).2.2.le.trans (min_le_right _ _)
    have hxy₀ : dist x y₀ ≤ (1 / 2) * Metric.infDist y₀ Uᶜ :=
      le_of_tendsto_of_tendsto (hw_lim.dist hφ_lim)
        (tendsto_const_nhds.mul
          ((Metric.continuous_infDist_pt Uᶜ).continuousAt.tendsto.comp hφ_lim))
        (Eventually.of_forall hle_seq)
    have hy₀_pos : 0 < Metric.infDist y₀ Uᶜ := hinf_pos y₀ hy₀K.1
    by_contra hxnU
    have hge : Metric.infDist y₀ Uᶜ ≤ dist y₀ x :=
      Metric.infDist_le_dist_of_mem (show x ∈ Uᶜ from hxnU)
    rw [dist_comm] at hge
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
    exact ⟨fun _ ↦ 1 / 2,
      IsPosDefinableContOn.const hM_def (by norm_num : (0 : ℝ) < 1 / 2),
      fun _ _ ↦ by norm_num, hUc ▸ subset_univ _⟩

/-! ### Positive and Negative Witnesses -/

/-- Positive witness: in every o-minimal structure `D` and at every regularity `q : ℕ∞ω`, the
coordinate axis `M = {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` admits a global tubular
neighborhood `(Set.univ, p ↦ EuclideanSpace.single 0 (p 0))`. -/
theorem isDefinableTubularNhds_coordLine (D : OMinimalStructure) (q : ℕ∞ω) :
    D.IsDefinableTubularNhds q
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun p ↦ EuclideanSpace.single (0 : Fin 2) (p 0)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hL_eq : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 2) (p 0)) = L := by
    ext p i
    fin_cases i <;> simp [L]
  have huniv := IsDefinableEuclidean.univ D 2
  have hr_def : D.IsDefinableEuclideanMap (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun p ↦ EuclideanSpace.single (0 : Fin 2) (p 0)) := by
    refine IsDefinableEuclideanMap.of_coord huniv fun i ↦ ?_
    fin_cases i
    · exact (IsDefinableEuclideanFun.coord huniv 0).congr fun p _ ↦ by simp
    · exact (IsDefinableEuclideanFun.const huniv 0).congr fun p _ ↦ by simp
  have hr_cont : ContDiffOn ℝ q
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single (0 : Fin 2) (p 0))
      Set.univ := by
    rw [hL_eq]
    exact L.contDiff.contDiffOn
  refine isDefinableTubularNhds_iff.mpr
    ⟨isOpen_univ, subset_univ _, huniv, hr_def, hr_cont,
      fun p _ ↦ by change (EuclideanSpace.single (0 : Fin 2) (p 0)) 1 = 0; simp,
      fun p hp ↦ by ext i; fin_cases i <;> simp [show p 1 = 0 from hp],
      fun x _ y hy hne ↦ ?_⟩
  have hy1 : y 1 = 0 := hy
  have hne0 : y 0 ≠ x 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · simpa using h0
    · simpa using hy1
  have hsq : ‖x - EuclideanSpace.single (0 : Fin 2) (x 0)‖ ^ 2 < ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte,
      sub_self, one_ne_zero, sub_zero, hy1]
    have hpos : 0 < (x 0 - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne0.symm)
    linarith
  nlinarith [norm_nonneg (x - EuclideanSpace.single (0 : Fin 2) (x 0)), norm_nonneg (x - y)]

/-- Positive non-vacuity witness: the unbounded coordinate line
`{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` is noncompact and admits a global `C^∞` tubular
neighborhood in `Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableTubularNhds_semialgebraic_coordLine :
    semialgebraicOMinimalStructure.IsDefinableTubularNhds ∞
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun p ↦ EuclideanSpace.single (0 : Fin 2) (p 0)) ∧
      ¬ IsCompact {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
  refine ⟨isDefinableTubularNhds_coordLine semialgebraicOMinimalStructure ∞, fun hcomp ↦ ?_⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (max R 0 + 1)
  have hpM : p ∈ {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by simp [p]
  have hle : ‖p‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hpM
  have hnorm : ‖p‖ = max R 0 + 1 := by
    have hp0 : 0 ≤ max R 0 + 1 := by positivity
    simp [p, Real.norm_of_nonneg hp0]
  linarith [le_max_left R 0]

/-- Negative witness: `{0, e₀(2)} ⊆ EuclideanSpace ℝ (Fin 1)` fails
`IsDefinableTubularNhds` on `Set.univ` for every o-minimal structure, regularity order, and
candidate retraction, because the midpoint `e₀(1)` has two distinct nearest points. -/
theorem not_isDefinableTubularNhds_twoPoints (D : OMinimalStructure) (q : ℕ∞ω)
    (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    ¬ D.IsDefinableTubularNhds q
      ({0, EuclideanSpace.single (0 : Fin 1) (2 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1)))
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) r := by
  intro h
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let e2 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (2 : ℝ)
  have hne20 : e2 ≠ (0 : EuclideanSpace ℝ (Fin 1)) := by
    intro h0
    have hval := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) h0
    simp [e2] at hval
  have hd0 : ‖e1 - 0‖ = 1 := by
    simp [e1, sub_zero]
  have hd2 : ‖e1 - e2‖ = 1 := by
    have hdiff : e1 - e2 = EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) := by
      ext i; fin_cases i; simp [e1, e2]; norm_num
    rw [hdiff]
    simp
  rcases h.mapsTo (Set.mem_univ e1) with hr0 | hr2
  · have hlt := h.norm_sub_lt_of_ne (Set.mem_univ e1)
      (Set.mem_insert_of_mem 0 (Set.mem_singleton e2)) (hr0 ▸ hne20)
    rw [hr0] at hlt
    linarith
  · rw [Set.mem_singleton_iff] at hr2
    have hlt := h.norm_sub_lt_of_ne (Set.mem_univ e1)
      (Set.mem_insert 0 {e2}) (hr2 ▸ hne20.symm)
    rw [hr2] at hlt
    linarith

/-- Negative witness: the integer lattice `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ ℤ}` does not
admit a `D`-definable tubular neighborhood `(U, r)` in any o-minimal structure `D`. -/
theorem not_isDefinableTubularNhds_intCast (D : OMinimalStructure) (q : ℕ∞ω)
    (U : Set (EuclideanSpace ℝ (Fin 1)))
    (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    ¬ D.IsDefinableTubularNhds q
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)} U r :=
  fun h ↦ not_isDefinableEuclidean_intCast D h.isDefinableEuclidean_base

end OMinimalStructure

end Real
