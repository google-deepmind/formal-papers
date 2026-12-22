module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Topology.Frontier

/-!
# Real Gagliardo--Slobodeckij Spaces on Domains and Boundaries

This module defines real Gagliardo--Slobodeckij difference quotients and seminorms on arbitrary
normed measurable spaces, together with three-dimensional domain and boundary Slobodeckij
membership predicates (`MemSlobodeckij`, `MemBoundarySlobodeckij`) and the boundary Hilbert
Slobodeckij norm `boundarySlobodeckijNorm`. It establishes $p = 2$ Minkowski subadditivity,
non-vacuity on nonempty bounded Lipschitz domains, and the unbounded-boundary obstruction on the
upper half-space $\mathbb{R}^3_+$.

## Main declarations

* `MeasureTheory.gagliardoDiffQuotient`, `MeasureTheory.gagliardoSeminorm`,
  `MeasureTheory.gagliardoSeminorm_two_add_le`: Gagliardo--Slobodeckij difference quotient,
  seminorm, and $p = 2$ Minkowski triangle inequality.
* `MeasureTheory.MemSlobodeckij`, `MeasureTheory.MemBoundarySlobodeckij`: real domain and
  boundary Slobodeckij space membership predicates on $\mathbb{R}^3$.
* `MeasureTheory.memBoundarySlobodeckij_const_two`,
  `MeasureTheory.exists_not_ae_zero_memBoundarySlobodeckij_of_isBoundedLipschitzDomain`,
  `MeasureTheory.not_memBoundarySlobodeckij_const_one_upperHalfSpace`: constant membership,
  positive non-vacuity witness on bounded Lipschitz domains, and negative half-space witness.
* `MeasureTheory.boundarySlobodeckijNorm`, `MeasureTheory.boundarySlobodeckijNorm_nonneg`,
  `MeasureTheory.boundarySlobodeckijNorm_two_zero`,
  `MeasureTheory.boundarySlobodeckijNorm_two_neg`,
  `MeasureTheory.boundarySlobodeckijNorm_two_add_le`: boundary Hilbert Slobodeckij norm and
  its $p = 2$ norm properties.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal

namespace MeasureTheory

/-- Pointwise Gagliardo--Slobodeckij difference quotient
$(u(x) - u(y)) / \|x - y\|^{(d + s p) / p}$ on $E \times E$. -/
def gagliardoDiffQuotient {E : Type*} [NormedAddCommGroup E] (d : ℕ) (s p : ℝ) (u : E → ℝ)
    (z : E × E) : ℝ :=
  (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * p) / p)

/-- Function-level unfolding of `gagliardoDiffQuotient`. -/
theorem gagliardoDiffQuotient_def {E : Type*} [NormedAddCommGroup E] (d : ℕ) (s p : ℝ)
    (u : E → ℝ) :
    gagliardoDiffQuotient d s p u =
      fun z : E × E ↦ (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * p) / p) := by rfl

/-- Pointwise evaluation of `gagliardoDiffQuotient`. -/
@[simp, grind =] theorem gagliardoDiffQuotient_apply {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) (s p : ℝ) (u : E → ℝ) (z : E × E) :
    gagliardoDiffQuotient d s p u z =
      (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * p) / p) := by rfl

/-- Extended-nonnegative Gagliardo--Slobodeckij seminorm $[u]_{W^{s,p}(S, \mu)} \in [0, \infty]$
defined via `eLpNorm'` of `gagliardoDiffQuotient d s p u` on
$(\mu \llcorner S) \otimes (\mu \llcorner S)$. -/
def gagliardoSeminorm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (s p : ℝ) (S : Set E) (μ : Measure E) (u : E → ℝ) : ℝ≥0∞ :=
  eLpNorm' (gagliardoDiffQuotient d s p u) p ((μ.restrict S).prod (μ.restrict S))

/-- Function-level unfolding of `gagliardoSeminorm`. -/
theorem gagliardoSeminorm_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (s p : ℝ) (S : Set E) (μ : Measure E) :
    gagliardoSeminorm d s p S μ =
      fun u ↦ eLpNorm' (gagliardoDiffQuotient d s p u) p ((μ.restrict S).prod (μ.restrict S)) := by
  rfl

/-- Pointwise evaluation of `gagliardoSeminorm`. -/
@[grind =] theorem gagliardoSeminorm_apply {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (d : ℕ) (s p : ℝ) (S : Set E) (μ : Measure E) (u : E → ℝ) :
    gagliardoSeminorm d s p S μ u =
      eLpNorm' (gagliardoDiffQuotient d s p u) p ((μ.restrict S).prod (μ.restrict S)) := by rfl

/-- For $p > 0$, the Gagliardo seminorm of $0$ vanishes. -/
@[simp] theorem gagliardoSeminorm_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (s : ℝ) {p : ℝ} (hp : 0 < p) (S : Set E) (μ : Measure E) :
    gagliardoSeminorm d s p S μ 0 = 0 := by
  have hz : gagliardoDiffQuotient d s p (0 : E → ℝ) = 0 := by ext z; simp
  rw [gagliardoSeminorm_apply, hz, eLpNorm'_zero hp]

/-- For $p > 0$, the Gagliardo seminorm of any constant function vanishes. -/
@[simp] theorem gagliardoSeminorm_const {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (s : ℝ) {p : ℝ} (hp : 0 < p) (S : Set E) (μ : Measure E) (c : ℝ) :
    gagliardoSeminorm d s p S μ (fun _ ↦ c) = 0 := by
  have hz : gagliardoDiffQuotient d s p (fun _ : E ↦ c) = 0 := by ext z; simp
  rw [gagliardoSeminorm_apply, hz, eLpNorm'_zero hp]

/-- Invariance of `gagliardoSeminorm` under negation. -/
@[simp] theorem gagliardoSeminorm_neg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (s p : ℝ) (S : Set E) (μ : Measure E) (u : E → ℝ) :
    gagliardoSeminorm d s p S μ (-u) = gagliardoSeminorm d s p S μ u := by
  have hneg : gagliardoDiffQuotient d s p (-u) = -gagliardoDiffQuotient d s p u := by
    ext z; simp [gagliardoDiffQuotient_apply]; ring
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply, hneg, eLpNorm'_neg]

/-- Minkowski triangle inequality for `gagliardoSeminorm` at $p = 2$ when the inputs are
$\mu \llcorner S$-almost-everywhere measurable. -/
theorem gagliardoSeminorm_two_add_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (d : ℕ) (s : ℝ) (S : Set E) (μ : Measure E)
    {u v : E → ℝ} (hu : AEMeasurable u (μ.restrict S))
    (hv : AEMeasurable v (μ.restrict S)) :
    gagliardoSeminorm d s 2 S μ (u + v) ≤
      gagliardoSeminorm d s 2 S μ u + gagliardoSeminorm d s 2 S μ v := by
  let ν := (μ.restrict S).prod (μ.restrict S)
  have hae_dq : ∀ {w : E → ℝ}, AEMeasurable w (μ.restrict S) →
      AEStronglyMeasurable (gagliardoDiffQuotient d s 2 w) ν := by
    intro w hw
    have hsub : AEMeasurable (fun z : E × E ↦ w z.1 - w z.2) ν :=
      (hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hden : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (((d : ℝ) + s * 2) / 2) :=
      (measurable_fst.sub measurable_snd).norm.pow_const _
    rw [gagliardoDiffQuotient_def]; exact (hsub.div hden.aemeasurable).aestronglyMeasurable
  have hadd : gagliardoDiffQuotient d s 2 (u + v) =
      gagliardoDiffQuotient d s 2 u + gagliardoDiffQuotient d s 2 v := by
    ext z; simp [gagliardoDiffQuotient_apply]; ring
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply, gagliardoSeminorm_apply, hadd]
  exact eLpNorm'_add_le (hae_dq hu) (hae_dq hv) one_le_two

/-- Real Gagliardo--Slobodeckij space membership $u \in W^{s,p}(S, \mu)$ on $\mathbb{R}^3$. -/
def MemSlobodeckij (d : ℕ) (s p : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (μ.restrict S) ∧ gagliardoSeminorm d s p S μ u < ⊤

/-- Characterization of `MemSlobodeckij`. -/
@[simp, grind =] theorem memSlobodeckij_iff {d : ℕ} {s p : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → ℝ} :
    MemSlobodeckij d s p S μ u ↔
      MemLp u (ENNReal.ofReal p) (μ.restrict S) ∧ gagliardoSeminorm d s p S μ u < ⊤ := by rfl

/-- Real boundary Gagliardo--Slobodeckij membership $u \in W^{s,p}(\partial\Omega)$ on
$\Omega \subseteq \mathbb{R}^3$ with respect to `frontierSurfaceMeasure Ω`. -/
def MemBoundarySlobodeckij (s p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  MemSlobodeckij 2 s p univ (frontierSurfaceMeasure Ω) u

/-- Characterization of `MemBoundarySlobodeckij`. -/
@[simp, grind =] theorem memBoundarySlobodeckij_iff {s p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} :
    MemBoundarySlobodeckij s p Ω u ↔
      MemSlobodeckij 2 s p univ (frontierSurfaceMeasure Ω) u := by rfl

/-- On any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$, every constant real function
belongs to `MemBoundarySlobodeckij s 2 Ω`. -/
theorem memBoundarySlobodeckij_const_two {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedLipschitzDomain Ω) (s c : ℝ) :
    MemBoundarySlobodeckij s 2 Ω (fun _ ↦ c) := by
  have : IsFiniteMeasure (frontierSurfaceMeasure Ω) :=
    ⟨by rw [frontierSurfaceMeasure_univ]
        exact hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff, Measure.restrict_univ,
    gagliardoSeminorm_const 2 s zero_lt_two]
  exact ⟨memLp_const c, ENNReal.zero_lt_top⟩

/-- Positive non-vacuity witness: on every nonempty bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$, the constant function $1$ belongs to `MemBoundarySlobodeckij s 2 Ω`
and does not vanish $\sigma_{\partial\Omega}$-almost everywhere. -/
theorem exists_not_ae_zero_memBoundarySlobodeckij_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty)
    (s : ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ¬ (u =ᵐ[frontierSurfaceMeasure Ω] 0) ∧ MemBoundarySlobodeckij s 2 Ω u := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, r₀, M, hL⟩
  rcases hne with ⟨x_in, hx_in⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let x_out : EuclideanSpace ℝ (Fin 3) := (max R 0 + 1) • EuclideanSpace.single 0 1
  have hx_out : x_out ∉ Ω := fun hm ↦ by
    have hb := hR hm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one] at hb
    linarith [le_max_left R 0]
  obtain ⟨x_fr, _, hx_fr⟩ := (convex_segment x_in x_out).isPreconnected.inter_frontier_nonempty
    ⟨x_in, left_mem_segment ℝ x_in x_out, hx_in⟩ ⟨x_out, right_mem_segment ℝ x_in x_out, hx_out⟩
  have hpos : 0 < frontierSurfaceMeasure Ω univ := by
    rw [frontierSurfaceMeasure_univ]
    exact pos_hausdorffMeasure_frontier_of_hasLipschitzBoundary hL hx_fr
  refine ⟨fun _ ↦ 1, fun hae ↦ ?_, memBoundarySlobodeckij_const_two hΩ s 1⟩
  have h0 : frontierSurfaceMeasure Ω {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) ≠ 0} = 0 :=
    ae_iff.mp hae
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ofPred_true] at h0
  exact hpos.ne' h0

/-- Negative witness: for $p > 0$, the constant function $1$ does not belong to
`MemBoundarySlobodeckij s p (euclideanUpperHalfSpace 3)` because
$\mathcal{H}^2(\partial\mathbb{R}^3_+) = \infty$. -/
theorem not_memBoundarySlobodeckij_const_one_upperHalfSpace (s : ℝ) {p : ℝ} (_hp : 0 < p) :
    ¬ MemBoundarySlobodeckij s p (euclideanUpperHalfSpace 3) (fun _ ↦ 1) := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff]
  rintro ⟨hlp, -⟩
  rw [Measure.restrict_univ] at hlp
  rcases (memLp_const_iff ENNReal.ofReal_ne_top).mp hlp with h10 | hfin
  · exact one_ne_zero h10
  · rw [frontierSurfaceMeasure_univ] at hfin
    have himg : (fun y' : EuclideanSpace ℝ (Fin 2) ↦ @euclideanSplitJoin 3 y' 0) '' univ =
        frontier (euclideanUpperHalfSpace 3) := by
      rw [frontier_euclideanUpperHalfSpace (by omega : 0 < 3)]; ext x
      exact ⟨fun ⟨y', _, h⟩ ↦ h ▸ verticalCoord_euclideanSplitJoin (by omega : 0 < 3) y' 0,
        fun hx0 ↦ ⟨tangentialCoord x, mem_univ _,
          hx0 ▸ euclideanSplitJoin_tangentialCoord_verticalCoord x⟩⟩
    have hmeas_eq : μH[(2 : ℕ)] (frontier (euclideanUpperHalfSpace 3)) =
        μH[(2 : ℕ)] (univ : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← himg]
      exact (isometry_euclideanSplitJoin_zero (n := 3)).hausdorffMeasure_image
        (Or.inl (Nat.cast_nonneg 2)) univ
    rw [hmeas_eq, ← Measure.euclideanHausdorffMeasure_lt_top_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2] at hfin
    exact absurd hfin (by simp)

/-- Real boundary Slobodeckij Hilbert norm
$\|u\|_{W^{s,p}(\partial\Omega)} = (\|u\|_{L^p(\sigma_{\partial\Omega})}^2 +
[u]_{W^{s,p}(\mathbb{R}^3, \sigma_{\partial\Omega})}^2)^{1/2}$. -/
def boundarySlobodeckijNorm (s p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  Real.sqrt ((eLpNorm u (ENNReal.ofReal p) (frontierSurfaceMeasure Ω)).toReal ^ 2 +
    (gagliardoSeminorm 2 s p univ (frontierSurfaceMeasure Ω) u).toReal ^ 2)

/-- Function-level unfolding of `boundarySlobodeckijNorm`. -/
theorem boundarySlobodeckijNorm_def (s p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    boundarySlobodeckijNorm s p Ω = fun u ↦
      Real.sqrt ((eLpNorm u (ENNReal.ofReal p) (frontierSurfaceMeasure Ω)).toReal ^ 2 +
        (gagliardoSeminorm 2 s p univ (frontierSurfaceMeasure Ω) u).toReal ^ 2) := by rfl

/-- Pointwise evaluation of `boundarySlobodeckijNorm`. -/
@[grind =] theorem boundarySlobodeckijNorm_apply (s p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boundarySlobodeckijNorm s p Ω u =
      Real.sqrt ((eLpNorm u (ENNReal.ofReal p) (frontierSurfaceMeasure Ω)).toReal ^ 2 +
        (gagliardoSeminorm 2 s p univ (frontierSurfaceMeasure Ω) u).toReal ^ 2) := by rfl

/-- Nonnegativity of `boundarySlobodeckijNorm`. -/
theorem boundarySlobodeckijNorm_nonneg (s p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : 0 ≤ boundarySlobodeckijNorm s p Ω u :=
  Real.sqrt_nonneg _

/-- Vanishing of `boundarySlobodeckijNorm` at $p = 2$ on `fun _ ↦ 0`. -/
@[simp] theorem boundarySlobodeckijNorm_two_zero (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    boundarySlobodeckijNorm s 2 Ω (fun _ ↦ 0) = 0 := by
  have hz : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) = 0 := rfl
  rw [boundarySlobodeckijNorm_apply, gagliardoSeminorm_const 2 s zero_lt_two, hz, eLpNorm_zero]
  simp

/-- Invariance of `boundarySlobodeckijNorm` at $p = 2$ under negation. -/
@[simp] theorem boundarySlobodeckijNorm_two_neg (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boundarySlobodeckijNorm s 2 Ω (-u) = boundarySlobodeckijNorm s 2 Ω u := by
  rw [boundarySlobodeckijNorm_apply, boundarySlobodeckijNorm_apply, eLpNorm_neg,
    gagliardoSeminorm_neg]

private lemma sqrt_add_sq_add_le {a₁ b₁ a₂ b₂ c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hca : c ≤ a₁ + a₂) (hdb : d ≤ b₁ + b₂) :
    Real.sqrt (c ^ 2 + d ^ 2) ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have hnorm (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  refine (Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ hc hca 2) (pow_le_pow_left₀ hd hdb 2))).trans ?_
  have hadd : (⟨a₁ + a₂, b₁ + b₂⟩ : ℂ) = ⟨a₁, b₁⟩ + ⟨a₂, b₂⟩ := Complex.ext (by simp) (by simp)
  simpa only [hnorm, hadd] using norm_add_le (⟨a₁, b₁⟩ : ℂ) ⟨a₂, b₂⟩

/-- Minkowski triangle inequality for `boundarySlobodeckijNorm` at $p = 2$. -/
theorem boundarySlobodeckijNorm_two_add_le {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemBoundarySlobodeckij s 2 Ω u) (hv : MemBoundarySlobodeckij s 2 Ω v) :
    boundarySlobodeckijNorm s 2 Ω (u + v) ≤
      boundarySlobodeckijNorm s 2 Ω u + boundarySlobodeckijNorm s 2 Ω v := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff] at hu hv
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hu2 : MemLp u 2 (frontierSurfaceMeasure Ω) := by simpa [h2, Measure.restrict_univ] using hu.1
  have hv2 : MemLp v 2 (frontierSurfaceMeasure Ω) := by simpa [h2, Measure.restrict_univ] using hv.1
  have hgag_le := gagliardoSeminorm_two_add_le 2 s univ (frontierSurfaceMeasure Ω)
    hu.1.aemeasurable hv.1.aemeasurable
  have h_lp : (eLpNorm (u + v) (ENNReal.ofReal 2) (frontierSurfaceMeasure Ω)).toReal ≤
      (eLpNorm u (ENNReal.ofReal 2) (frontierSurfaceMeasure Ω)).toReal +
        (eLpNorm v (ENNReal.ofReal 2) (frontierSurfaceMeasure Ω)).toReal := by
    rw [h2, ← ENNReal.toReal_add hu2.eLpNorm_lt_top.ne hv2.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hu2.eLpNorm_lt_top.ne, hv2.eLpNorm_lt_top.ne⟩)
      (eLpNorm_add_le one_le_two)
  have h_gag : (gagliardoSeminorm 2 s 2 univ (frontierSurfaceMeasure Ω) (u + v)).toReal ≤
      (gagliardoSeminorm 2 s 2 univ (frontierSurfaceMeasure Ω) u).toReal +
        (gagliardoSeminorm 2 s 2 univ (frontierSurfaceMeasure Ω) v).toReal := by
    rw [← ENNReal.toReal_add hu.2.ne hv.2.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.2.ne, hv.2.ne⟩) hgag_le
  rw [boundarySlobodeckijNorm_apply, boundarySlobodeckijNorm_apply, boundarySlobodeckijNorm_apply]
  exact sqrt_add_sq_add_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg h_lp h_gag

end MeasureTheory

end
