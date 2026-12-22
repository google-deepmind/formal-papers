module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Topology.CompactOpen
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Chern
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Contracted
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.SphereModuli
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Tangent
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.ThreePointed
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Holomorphic Curves in Complex Projective Space and Weierstrass Lifting

This module develops the foundational theory of entire holomorphic curves
$f : \mathbb{C} \to \mathbb{CP}^n$ on the complex manifold carrier
`TauCeti.ComplexProjectiveSpace n`, endowed with the compact-open topology (uniform convergence on
compact subsets with respect to the Fubini--Study metric), together with homogeneous-coordinate
perturbation bounds, global reduced representations via Weierstrass factorization, uniqueness of
reduced representations up to nowhere-vanishing entire factors, and canonical lifting of tuples of
meromorphic functions to projective curves.

## Main declarations

- `ValueDistribution.ofHomogeneous`: homogeneous projective projection
  $[v_0 : \dots : v_n] \in \mathbb{CP}^n$ from coordinate tuples
  $v : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$ with at least one nonzero entry, with scale
  invariance, affine-chart evaluation, continuity, and holomorphicity (`ofHomogeneous_smul`,
  `ofHomogeneous_eq_iff`, `affineChart_ofHomogeneous`, `ofHomogeneous_insertNth_one`,
  `contMDiffOn_ofHomogeneous`, `contMDiff_ofHomogeneous`, `mdifferentiable_ofHomogeneous`).
- `ValueDistribution.norm_normalize_sub_le`,
  `ValueDistribution.fubiniStudyDist_ofNeZero_lt`, and
  `ValueDistribution.fubiniStudyDist_ofHomogeneous_lt`: quantitative Fubini--Study perturbation
  bounds for normalized and homogeneous coordinate vectors.
- `ValueDistribution.EntireCurve`: the space of entire holomorphic curves
  $f : \mathbb{C} \to \mathbb{CP}^n$ equipped with the compact-open topology, complex and real
  $C^\infty$ smoothness (`EntireCurve.contMDiff`, `EntireCurve.contMDiff_real`), translations
  (`EntireCurve.shift`), constant and homogeneous constructors (`EntireCurve.const`,
  `EntireCurve.ofHomogeneous`), and characterization of compact-open convergence and closures by
  uniform Fubini--Study approximation on compact sets
  (`tendsto_entireCurve_iff_forall_compact_fubiniStudyDist`,
  `exists_seq_tendsto_entireCurve_of_forall_compact_fubiniStudyDist`,
  `mem_closure_range_entireCurve_iff`).
- `ValueDistribution.ReducedRepresentation`,
  `ValueDistribution.exists_reducedRepresentation`,
  `ValueDistribution.ReducedRepresentation.exists_rescaledOnClosedBall`,
  `ValueDistribution.ReducedRepresentation.exists_mul_eq`,
  `ValueDistribution.ReducedRepresentation.zeroMultiplicity_zero_eq`, and
  `ValueDistribution.ReducedRepresentation.div_zero_eq`: global coprime entire representations of
  projective curves, rescaling on closed disks, and uniqueness up to nowhere-vanishing entire
  factors.
- `ValueDistribution.ofMeromorphicTuple`: canonical lifting of an $n$-tuple of meromorphic
  functions $(h_0, \dots, h_{n-1})$ on $\mathbb{C}$ to a projective curve $F : \mathbb{C} \to
  \mathbb{CP}^n$ with a reduced representation whose zeroth coordinate has zero multiplicity
  $\max_j \mathrm{ord}^-_z(h_j) \le \sum_j \mathrm{ord}^-_z(h_j)$ and agrees with the affine
  embedding $[1 : h_0(z) : \dots : h_{n-1}(z)]$ away from poles.
- Base and sharpness examples: `ReducedRepresentation.const`, `EntireCurve.projLineId`,
  `ReducedRepresentation.projLineId`, and `not_coprime_diag_id`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Zhangchi Chen, Dinh Tuan Huynh, Song-Yan Xie, *Universal Entire Curves in Projective Spaces
  with Slow Growth*, arXiv:2304.04929 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Manifold Metric Set Topology
open TauCeti.ComplexProjectiveSpace
open scoped ContDiff

namespace ValueDistribution

/-! ### 1. Homogeneous Projective Coordinates -/

section HomogeneousCoordinates

private lemma toLp_ne_zero_of_exists {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : ∃ j, v j ≠ 0) :
    (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0 := by
  rcases hv with ⟨j, hj⟩
  intro h
  exact hj (by simpa using congrArg (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x j) h)

/-- Homogeneous projective class $[v_0 : \dots : v_n] \in \mathbb{CP}^n$ of a tuple
$v : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$ having at least one nonzero entry. -/
@[expose] def ofHomogeneous {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : ∃ j, v j ≠ 0) :
    TauCeti.ComplexProjectiveSpace n :=
  TauCeti.ComplexProjectiveSpace.ofNeZero (WithLp.toLp 2 v) (by
    rcases hv with ⟨j, hj⟩
    intro h
    exact hj (by simpa using congrArg (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x j) h))

/-- Unfolding identity expressing `ofHomogeneous` via `ofNeZero` on `WithLp.toLp 2`. -/
theorem ofHomogeneous_def {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : ∃ j, v j ≠ 0)
    (hv' : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0) :
    ofHomogeneous v hv = TauCeti.ComplexProjectiveSpace.ofNeZero (WithLp.toLp 2 v) hv' :=
  rfl

/-- Scale invariance of homogeneous coordinates under nonzero complex scalars. -/
@[simp]
theorem ofHomogeneous_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) {v : Fin (n + 1) → ℂ}
    (hv : ∃ j, v j ≠ 0) (hcv : ∃ j, (c • v) j ≠ 0) :
    ofHomogeneous (c • v) hcv = ofHomogeneous v hv := by
  have hv' : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0 := toLp_ne_zero_of_exists hv
  rw [ofHomogeneous_def (c • v) hcv (by simpa using smul_ne_zero hc hv'),
    ofHomogeneous_def v hv hv']
  simpa using TauCeti.ComplexProjectiveSpace.ofNeZero_smul hc hv'

/-- Two nonzero homogeneous coordinate tuples define the same point of $\mathbb{CP}^n$ if and only
if they differ by a nonzero complex scalar factor. -/
theorem ofHomogeneous_eq_iff {n : ℕ} {v w : Fin (n + 1) → ℂ} (hv : ∃ j, v j ≠ 0)
    (hw : ∃ j, w j ≠ 0) :
    ofHomogeneous v hv = ofHomogeneous w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ j, c * w j = v j := by
  rw [ofHomogeneous_def v hv (toLp_ne_zero_of_exists hv),
    ofHomogeneous_def w hw (toLp_ne_zero_of_exists hw),
    TauCeti.ComplexProjectiveSpace.ofNeZero_eq_ofNeZero_iff]
  constructor
  · rintro ⟨c, hc, hcw⟩
    refine ⟨c, hc, fun j ↦ ?_⟩
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x j) hcw
  · rintro ⟨c, hc, hcw⟩
    refine ⟨c, hc, ?_⟩
    ext j
    simpa using hcw j

/-- The projective point $[v_0 : \dots : v_n]$ belongs to the $k$-th standard affine open
$U_k \subseteq \mathbb{CP}^n$ if and only if $v_k \neq 0$. -/
theorem ofHomogeneous_mem_affineOpen_iff {n : ℕ} (k : Fin (n + 1)) {v : Fin (n + 1) → ℂ}
    (hv : ∃ j, v j ≠ 0) :
    ofHomogeneous v hv ∈ TauCeti.ComplexProjectiveSpace.affineOpen k ↔ v k ≠ 0 := by
  rw [ofHomogeneous_def v hv (toLp_ne_zero_of_exists hv),
    TauCeti.ComplexProjectiveSpace.ofNeZero_mem_affineOpen_iff]

/-- Evaluation of coordinate ratios on a homogeneous coordinate tuple. -/
@[simp]
theorem ratio_ofHomogeneous {n : ℕ} (k j : Fin (n + 1)) {v : Fin (n + 1) → ℂ}
    (hv : ∃ i, v i ≠ 0) :
    TauCeti.ComplexProjectiveSpace.ratio k j (ofHomogeneous v hv) = v j / v k := by
  rw [ofHomogeneous_def v hv (toLp_ne_zero_of_exists hv),
    TauCeti.ComplexProjectiveSpace.ratio_ofNeZero]

/-- Evaluation of the $k$-th standard affine chart on a homogeneous coordinate tuple. -/
theorem affineChart_ofHomogeneous {n : ℕ} (k : Fin (n + 1)) {v : Fin (n + 1) → ℂ}
    (hv : ∃ i, v i ≠ 0) (j : Fin n) :
    TauCeti.ComplexProjectiveSpace.affineChart k (ofHomogeneous v hv) j =
      v (k.succAbove j) / v k := by
  rw [TauCeti.ComplexProjectiveSpace.affineChart_apply, ratio_ofHomogeneous]

/-- Inserting $1$ at coordinate $k$ recovers the standard affine parametrization `affineParam k`. -/
theorem ofHomogeneous_insertNth_one {n : ℕ} (k : Fin (n + 1)) (z : Fin n → ℂ) :
    ofHomogeneous (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) ⟨k, by simp⟩ =
      TauCeti.ComplexProjectiveSpace.affineParam k z := by
  have hmem :
      ofHomogeneous (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) ⟨k, by simp⟩ ∈ affineOpen k := by
    simp
  have hrat :
      (fun j : Fin n ↦
          ratio k (k.succAbove j)
            (ofHomogeneous (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) ⟨k, by simp⟩)) = z := by
    ext j
    simp
  rw [← affineParam_ratio k hmem, hrat]

/-- Projectivization of a continuous nowhere-simultaneously-vanishing coordinate tuple is
continuous. -/
@[fun_prop]
theorem continuous_ofHomogeneous {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : Fin (n + 1) → X → ℂ} (hf : ∀ j, Continuous (f j)) (hf₀ : ∀ x, ∃ j, f j x ≠ 0) :
    Continuous (fun x ↦ ofHomogeneous (fun j ↦ f j x) (hf₀ x)) := by
  have hvec : Continuous (fun x : X ↦ (WithLp.toLp 2 (fun j ↦ f j x) :
      EuclideanSpace ℂ (Fin (n + 1)))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp (continuous_pi hf)
  refine (TauCeti.ComplexProjectiveSpace.continuous_ofNeZero hvec
    (fun x ↦ toLp_ne_zero_of_exists (hf₀ x))).congr fun x ↦ ?_
  rfl

/-- Holomorphic smoothness on an open subset $s \subseteq \mathbb{C}$ of the projective curve
determined by holomorphic coordinate functions without common zeros. -/
theorem contMDiffOn_ofHomogeneous {n : ℕ} {s : Set ℂ} (hs : IsOpen s)
    {f : Fin (n + 1) → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) s)
    (hf₀ : ∀ z, ∃ j, f j z ≠ 0) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω)
      (fun z ↦ ofHomogeneous (fun j ↦ f j z) (hf₀ z)) s := by
  intro z hz
  obtain ⟨k, hk⟩ := hf₀ z
  let U : Set ℂ := s ∩ {w : ℂ | f k w ≠ 0}
  have hU_open : IsOpen U :=
    (hf k).continuousOn.isOpen_inter_preimage hs isOpen_ne
  have hzU : z ∈ U := ⟨hz, hk⟩
  let g : ℂ → Fin n → ℂ := fun w j ↦ f (k.succAbove j) w / f k w
  have hg_diff : DifferentiableOn ℂ g U := by
    rw [differentiableOn_pi]
    intro j
    exact ((hf (k.succAbove j)).mono Set.inter_subset_left).div
      ((hf k).mono Set.inter_subset_left) (fun w hw ↦ hw.2)
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hg_cma : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) g z :=
    contMDiffAt_iff_contDiffAt.mpr ((hg_an z hzU).contDiffAt.of_le le_top)
  have hcomp :
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω)
        ((affineChart k).symm ∘ g) z :=
    ContMDiffAt.comp z (contMDiff_affineChart_symm k (∞ : ℕ∞ω)).contMDiffAt hg_cma
  have heq :
      (fun w ↦ ofHomogeneous (fun j ↦ f j w) (hf₀ w)) =ᶠ[𝓝 z]
        ((affineChart k).symm ∘ g) := by
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    have hmem : ofHomogeneous (fun j ↦ f j w) (hf₀ w) ∈ (affineChart k).source := by
      rw [affineChart_source, ofHomogeneous_mem_affineOpen_iff]
      exact hw.2
    have hchart : affineChart k (ofHomogeneous (fun j ↦ f j w) (hf₀ w)) = g w := by
      ext j
      exact affineChart_ofHomogeneous k (hf₀ w) j
    rw [Function.comp_apply, ← hchart, (affineChart k).left_inv hmem]
  exact (hcomp.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- Global complex smoothness of the projective curve defined by entire coprime coordinates. -/
theorem contMDiff_ofHomogeneous {n : ℕ} {f : Fin (n + 1) → ℂ → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) (hf₀ : ∀ z, ∃ j, f j z ≠ 0) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω)
      (fun z ↦ ofHomogeneous (fun j ↦ f j z) (hf₀ z)) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_ofHomogeneous isOpen_univ (fun j ↦ (hf j).differentiableOn) hf₀

/-- Complex manifold differentiability of the projective curve defined by entire coprime
coordinates. -/
theorem mdifferentiable_ofHomogeneous {n : ℕ} {f : Fin (n + 1) → ℂ → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) (hf₀ : ∀ z, ∃ j, f j z ≠ 0) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ)
      (fun z ↦ ofHomogeneous (fun j ↦ f j z) (hf₀ z)) :=
  (contMDiff_ofHomogeneous hf hf₀).mdifferentiable (by simp)

end HomogeneousCoordinates

/-! ### 2. Fubini--Study Distance Perturbation on Homogeneous Vectors -/

section FubiniStudyPerturbation

/-- Quantitative Lipschitz estimate for radial normalization around a vector of norm at least $1$:
if $\|v\| \ge 1$ and $\|w - v\| \le 1 / 2$, then
$\|w / \|w\| - v / \|v\|\| \le 2 \|w - v\|$. -/
theorem norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} (hv : 1 ≤ ‖v‖) (hw : ‖w - v‖ ≤ 1 / 2) :
    ‖NormedSpace.normalize w - NormedSpace.normalize v‖ ≤ 2 * ‖w - v‖ := by
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
  have hrev : ‖v‖ - ‖w‖ ≤ ‖w - v‖ := by
    have := norm_sub_norm_le v w
    rwa [norm_sub_rev] at this
  have hw_pos : 0 < ‖w‖ := by linarith
  have hdecomp :
      NormedSpace.normalize w - NormedSpace.normalize v =
        ‖v‖⁻¹ • (w - v) + (‖w‖⁻¹ - ‖v‖⁻¹) • w := by
    simp only [NormedSpace.normalize, smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have h1 : ‖‖v‖⁻¹ • (w - v)‖ = ‖v‖⁻¹ * ‖w - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
  have h2 : ‖(‖w‖⁻¹ - ‖v‖⁻¹) • w‖ = ‖v‖⁻¹ * |‖v‖ - ‖w‖| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : ‖w‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖w‖) / (‖w‖ * ‖v‖) := by
      field_simp [hv_pos.ne', hw_pos.ne']
    rw [hinv, abs_div, abs_of_pos (mul_pos hw_pos hv_pos)]
    field_simp [hv_pos.ne', hw_pos.ne']
  have habs : |‖v‖ - ‖w‖| ≤ ‖w - v‖ := by
    rw [← Real.norm_eq_abs, norm_sub_rev]
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le w v
  have hinv_le : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  calc
    ‖‖v‖⁻¹ • (w - v) + (‖w‖⁻¹ - ‖v‖⁻¹) • w‖
        ≤ ‖‖v‖⁻¹ • (w - v)‖ + ‖(‖w‖⁻¹ - ‖v‖⁻¹) • w‖ := norm_add_le _ _
    _ = ‖v‖⁻¹ * ‖w - v‖ + ‖v‖⁻¹ * |‖v‖ - ‖w‖| := by rw [h1, h2]
    _ ≤ ‖v‖⁻¹ * ‖w - v‖ + ‖v‖⁻¹ * ‖w - v‖ := by gcongr
    _ = (2 * ‖v‖⁻¹) * ‖w - v‖ := by ring
    _ ≤ (2 * 1) * ‖w - v‖ := by gcongr
    _ = 2 * ‖w - v‖ := by ring

/-- Fubini--Study perturbation bound in Euclidean coordinates on $\mathbb{C}^{n+1}$: if
$\|v\|_2 \ge 1$ and $\|w - v\|_2 < \min(1/2, \varepsilon / (\pi + 1))$, then
$d_{\mathrm{FS}}([v], [w]) < \varepsilon$. -/
theorem fubiniStudyDist_ofNeZero_lt {n : ℕ} {v w : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : 1 ≤ ‖v‖) {ε : ℝ} (hε : 0 < ε)
    (hw : ‖w - v‖ < min (1 / 2) (ε / (Real.pi + 1))) (hv0 : v ≠ 0) (hw0 : w ≠ 0) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (TauCeti.ComplexProjectiveSpace.ofNeZero v hv0)
      (TauCeti.ComplexProjectiveSpace.ofNeZero w hw0) < ε := by
  have hw_half : ‖w - v‖ ≤ 1 / 2 := (lt_of_lt_of_le hw (min_le_left _ _)).le
  have hw_eps : ‖w - v‖ < ε / (Real.pi + 1) := lt_of_lt_of_le hw (min_le_right _ _)
  let sv : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv0)⟩
  let sw : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
    ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw0)⟩
  have hchord :
      chordalDist (ofNeZero v hv0) (ofNeZero w hw0) ≤ 2 * ‖w - v‖ := by
    rw [ofNeZero_def v hv0, ofNeZero_def w hw0]
    calc
      chordalDist (mk n sv) (mk n sw) ≤ dist sv sw := chordalDist_mk_le_dist sv sw
      _ = ‖NormedSpace.normalize v - NormedSpace.normalize w‖ := by
            rw [Subtype.dist_eq, dist_eq_norm]
      _ = ‖NormedSpace.normalize w - NormedSpace.normalize v‖ := norm_sub_rev _ _
      _ ≤ 2 * ‖w - v‖ := norm_normalize_sub_le hv₁ hw_half
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hfs_le :
      fubiniStudyDist (ofNeZero v hv0) (ofNeZero w hw0) ≤ Real.pi * ‖w - v‖ := by
    calc
      fubiniStudyDist (ofNeZero v hv0) (ofNeZero w hw0)
          ≤ Real.pi / 2 * chordalDist (ofNeZero v hv0) (ofNeZero w hw0) :=
            fubiniStudyDist_le_pi_div_two_mul_chordalDist _ _
      _ ≤ Real.pi / 2 * (2 * ‖w - v‖) := by gcongr
      _ = Real.pi * ‖w - v‖ := by ring
  have hpi_lt : Real.pi * (ε / (Real.pi + 1)) < ε := by
    have hdenom : 0 < Real.pi + 1 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hdenom]
    nlinarith
  exact lt_of_le_of_lt hfs_le (lt_trans (mul_lt_mul_of_pos_left hw_eps hpi_pos) hpi_lt)

/-- Fubini--Study perturbation bound in coordinatewise form: if $\sum_j |v_j|^2 \ge 1$ and each
coordinate perturbation satisfies
$|w_j - v_j| < \min(1/2, \varepsilon / (\pi + 1)) / \sqrt{n + 1}$, then
$d_{\mathrm{FS}}([v], [w]) < \varepsilon$. -/
theorem fubiniStudyDist_ofHomogeneous_lt {n : ℕ} {v w : Fin (n + 1) → ℂ}
    (hv₁ : 1 ≤ ∑ j, ‖v j‖ ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ j, ‖w j - v j‖ < min (1 / 2) (ε / (Real.pi + 1)) / Real.sqrt (n + 1))
    (hv0 : ∃ j, v j ≠ 0) (hw0 : ∃ j, w j ≠ 0) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (ofHomogeneous v hv0) (ofHomogeneous w hw0) < ε := by
  let V : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 v
  let W : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 w
  have hV_sq : ‖V‖ ^ 2 = ∑ j : Fin (n + 1), ‖v j‖ ^ 2 := by
    simpa [V] using EuclideanSpace.norm_sq_eq V
  have hV₁ : 1 ≤ ‖V‖ := by
    nlinarith [norm_nonneg V, hV_sq, hv₁]
  let δ : ℝ := min (1 / 2) (ε / (Real.pi + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith [Real.pi_pos]))
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr hn_pos
  have hWV_sq : ‖W - V‖ ^ 2 = ∑ j : Fin (n + 1), ‖w j - v j‖ ^ 2 := by
    simpa [W, V] using EuclideanSpace.norm_sq_eq (W - V)
  have hsum_lt : ∑ j : Fin (n + 1), ‖w j - v j‖ ^ 2 < δ ^ 2 := by
    have hterm : ∀ j : Fin (n + 1), ‖w j - v j‖ ^ 2 < δ ^ 2 / (n + 1 : ℝ) := fun j ↦ by
      have h1 : ‖w j - v j‖ ^ 2 < (δ / Real.sqrt (n + 1)) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (w j - v j), div_pos hδ_pos hsqrt_pos]) (hw j)
      rw [div_pow, Real.sq_sqrt hn_pos.le] at h1
      exact h1
    calc
      ∑ j : Fin (n + 1), ‖w j - v j‖ ^ 2
          < ∑ _j : Fin (n + 1), (δ ^ 2 / (n + 1 : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ hterm j)
      _ = (n + 1 : ℝ) * (δ ^ 2 / (n + 1 : ℝ)) := by simp
      _ = δ ^ 2 := by field_simp [hn_pos.ne']
  have hWV_lt : ‖W - V‖ < δ := by
    nlinarith [norm_nonneg (W - V), hδ_pos, hWV_sq, hsum_lt]
  rw [ofHomogeneous_def v hv0 (toLp_ne_zero_of_exists hv0),
    ofHomogeneous_def w hw0 (toLp_ne_zero_of_exists hw0)]
  exact fubiniStudyDist_ofNeZero_lt hV₁ hε hWV_lt
    (toLp_ne_zero_of_exists hv0) (toLp_ne_zero_of_exists hw0)

end FubiniStudyPerturbation

/-! ### 3. Entire Holomorphic Curves and Compact-Open Topology -/

section EntireCurveSection

/-- An entire holomorphic curve $f : \mathbb{C} \to \mathbb{CP}^n$. -/
structure EntireCurve (n : ℕ) extends C(ℂ, TauCeti.ComplexProjectiveSpace n) where
  /-- Complex manifold differentiability of the curve. -/
  mdifferentiable' : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) toFun

namespace EntireCurve

variable {n : ℕ}

/-- Function coercion instance viewing an entire curve as a map $\mathbb{C} \to \mathbb{CP}^n$. -/
instance instFunLike : FunLike (EntireCurve n) ℂ (TauCeti.ComplexProjectiveSpace n) where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for entire holomorphic curves. -/
@[ext]
theorem ext {f g : EntireCurve n} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying continuous map of an `EntireCurve`. -/
@[simp]
theorem toContinuousMap_apply (f : EntireCurve n) (z : ℂ) : f.toContinuousMap z = f z :=
  rfl

/-- Underlying continuity of an entire holomorphic curve. -/
@[fun_prop]
theorem continuous (f : EntireCurve n) : Continuous f :=
  f.continuous_toFun

/-- Complex manifold differentiability of an entire holomorphic curve. -/
theorem mdifferentiable (f : EntireCurve n) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) f :=
  f.mdifferentiable'

/-- Compact-open topology on `EntireCurve n`, induced from
$C(\mathbb{C}, \mathbb{CP}^n)$. -/
instance instTopologicalSpace : TopologicalSpace (EntireCurve n) :=
  TopologicalSpace.induced EntireCurve.toContinuousMap inferInstance

/-- The inclusion `EntireCurve.toContinuousMap` is a topological inducing map. -/
theorem isInducing_toContinuousMap :
    Topology.IsInducing (EntireCurve.toContinuousMap (n := n)) :=
  ⟨rfl⟩

/-- Continuity of the inclusion `EntireCurve.toContinuousMap`. -/
@[fun_prop]
theorem continuous_toContinuousMap :
    Continuous (EntireCurve.toContinuousMap (n := n)) :=
  isInducing_toContinuousMap.continuous

/-- Every entire holomorphic curve $f : \mathbb{C} \to \mathbb{CP}^n$ is complex $C^\infty$
smooth. -/
theorem contMDiff (f : EntireCurve n) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) f := by
  intro z
  obtain ⟨k, hk⟩ := exists_mem_affineOpen (f z)
  let U : Set ℂ := f ⁻¹' affineOpen k
  have hU_open : IsOpen U := (isOpen_affineOpen k).preimage f.continuous
  have hzU : z ∈ U := hk
  let g : ℂ → Fin n → ℂ := fun w ↦ affineChart k (f w)
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w hw
    have hf_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) f w := f.mdifferentiable w
    have hc_mdiff :
        MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart k) (f w) :=
      ((contMDiffOn_affineChart k (∞ : ℕ∞ω)).mdifferentiableOn (by simp) (f w) hw).mdifferentiableAt
        ((isOpen_affineOpen k).mem_nhds hw)
    have hcomp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) g w :=
      hc_mdiff.comp w hf_mdiff
    exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hg_cma : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) g z :=
    contMDiffAt_iff_contDiffAt.mpr ((hg_an z hzU).contDiffAt.of_le le_top)
  have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω)
      ((affineChart k).symm ∘ g) z :=
    ContMDiffAt.comp z (contMDiff_affineChart_symm k (∞ : ℕ∞ω)).contMDiffAt hg_cma
  have heq : f =ᶠ[𝓝 z] ((affineChart k).symm ∘ g) := by
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    have hmem : f w ∈ (affineChart k).source := by
      rw [affineChart_source]
      exact hw
    exact ((affineChart k).left_inv hmem).symm
  exact hcomp.congr_of_eventuallyEq heq

/-- Every entire holomorphic curve $f : \mathbb{C} \to \mathbb{CP}^n$ is real $C^\infty$
smooth. -/
theorem contMDiff_real (f : EntireCurve n) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) (∞ : ℕ∞ω) f := by
  intro z
  have hc := f.contMDiff z
  rw [contMDiffAt_iff] at hc ⊢
  refine ⟨hc.1, ?_⟩
  simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
    hc.2.restrict_scalars ℝ

/-- Translation (shift) $z \mapsto f(z + c)$ of an entire holomorphic curve. -/
@[expose] def shift (c : ℂ) (f : EntireCurve n) : EntireCurve n where
  toFun z := f (z + c)
  continuous_toFun := f.continuous.comp (continuous_id.add continuous_const)
  mdifferentiable' z :=
    (f.mdifferentiable (z + c)).comp z
      (mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.add_const c))

/-- Evaluation of a shifted entire curve. -/
@[simp]
theorem shift_apply (c : ℂ) (f : EntireCurve n) (z : ℂ) : f.shift c z = f (z + c) :=
  rfl

/-- Constant entire curve with value $p \in \mathbb{CP}^n$. -/
@[expose] def const (p : TauCeti.ComplexProjectiveSpace n) : EntireCurve n where
  toFun _ := p
  continuous_toFun := continuous_const
  mdifferentiable' := mdifferentiable_const

/-- Evaluation of a constant entire curve. -/
@[simp]
theorem const_apply (p : TauCeti.ComplexProjectiveSpace n) (z : ℂ) :
    EntireCurve.const p z = p :=
  rfl

/-- Entire holomorphic curve defined by $(n + 1)$ coprime entire coordinate functions. -/
@[expose] def ofHomogeneous (f : Fin (n + 1) → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j))
    (hf₀ : ∀ z, ∃ j, f j z ≠ 0) : EntireCurve n where
  toFun z := ValueDistribution.ofHomogeneous (fun j ↦ f j z) (hf₀ z)
  continuous_toFun := continuous_ofHomogeneous (fun j ↦ (hf j).continuous) hf₀
  mdifferentiable' := mdifferentiable_ofHomogeneous hf hf₀

/-- Evaluation of an entire curve constructed from homogeneous coordinates. -/
@[simp]
theorem ofHomogeneous_apply (f : Fin (n + 1) → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j))
    (hf₀ : ∀ z, ∃ j, f j z ≠ 0) (z : ℂ) :
    EntireCurve.ofHomogeneous f hf hf₀ z =
      ValueDistribution.ofHomogeneous (fun j ↦ f j z) (hf₀ z) :=
  rfl

end EntireCurve

/-- Compact-open convergence of entire holomorphic curves is equivalent to uniform Fubini--Study
convergence on every compact subset of $\mathbb{C}$. -/
theorem tendsto_entireCurve_iff_forall_compact_fubiniStudyDist {n : ℕ} {ι : Type*}
    {l : Filter ι} {F : ι → EntireCurve n} {f : EntireCurve n} :
    Tendsto F l (𝓝 f) ↔
      ∀ K : Set ℂ, IsCompact K → ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ K,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist (F i z) (f z) < ε := by
  let hFS : C(TauCeti.ComplexProjectiveSpace n, WithFubiniStudy n) :=
    (withFubiniStudyHomeomorph n).toContinuousMap
  have hind : Topology.IsInducing (hFS.comp : C(ℂ, TauCeti.ComplexProjectiveSpace n) →
      C(ℂ, WithFubiniStudy n)) :=
    ContinuousMap.isInducing_postcomp hFS (withFubiniStudyHomeomorph n).isInducing
  have h_ind_tendsto :
      Tendsto (EntireCurve.toContinuousMap ∘ F) l (𝓝 f.toContinuousMap) ↔
        Tendsto (hFS.comp ∘ (EntireCurve.toContinuousMap ∘ F)) l (𝓝 (hFS.comp f.toContinuousMap)) :=
    hind.tendsto_nhds_iff
  rw [EntireCurve.isInducing_toContinuousMap.tendsto_nhds_iff, h_ind_tendsto,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_forall_isCompact]
  constructor
  · intro h K hK ε hε
    have hU := Metric.tendstoUniformlyOn_iff.mp (h K hK) ε hε
    filter_upwards [hU] with i hi z hz
    have hdist : dist (WithFubiniStudy.ofProj (f z)) (WithFubiniStudy.ofProj (F i z)) < ε := by
      simpa [hFS, ContinuousMap.comp_apply, withFubiniStudyHomeomorph_apply] using hi z hz
    rw [dist_ofProj, fubiniStudyDist_comm] at hdist
    exact hdist
  · intro h K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h K hK ε hε] with i hi z hz
    have hdist : fubiniStudyDist (f z) (F i z) < ε := by
      rw [fubiniStudyDist_comm]
      exact hi z hz
    simpa [hFS, ContinuousMap.comp_apply, withFubiniStudyHomeomorph_apply, dist_ofProj] using hdist

/-- Sequential exhaustion criterion: if a family of entire curves approximates $f$ arbitrarily
closely in the Fubini--Study metric on every compact set, then a sequence from the family converges
to $f$ in the compact-open topology. -/
theorem exists_seq_tendsto_entireCurve_of_forall_compact_fubiniStudyDist {n : ℕ} {ι : Type*}
    {F : ι → EntireCurve n} {f : EntireCurve n}
    (h : ∀ K : Set ℂ, IsCompact K → ∀ ε > 0, ∃ i, ∀ z ∈ K,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist (F i z) (f z) < ε) :
    ∃ u : ℕ → ι, Tendsto (fun k ↦ F (u k)) atTop (𝓝 f) := by
  have hstep : ∀ k : ℕ, ∃ i : ι, ∀ z ∈ closedBall (0 : ℂ) (k : ℝ),
      fubiniStudyDist (F i z) (f z) < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦
    h (closedBall (0 : ℂ) (k : ℝ)) (isCompact_closedBall 0 k) (1 / ((k : ℝ) + 1)) (by positivity)
  choose u hu using hstep
  refine ⟨u, tendsto_entireCurve_iff_forall_compact_fubiniStudyDist.mpr ?_⟩
  intro K hK ε hε
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge R
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  rw [eventually_atTop]
  refine ⟨max N₁ N₂, fun k hk z hz ↦ ?_⟩
  have hk₁ : R ≤ (k : ℝ) := hN₁.trans (Nat.cast_le.mpr (le_of_max_le_left hk))
  have hk₂ : (1 : ℝ) / ((k : ℝ) + 1) < ε := by
    have hle : (N₂ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      gcongr
      exact le_of_max_le_right hk
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hN₂
  have hz_ball : z ∈ closedBall (0 : ℂ) (k : ℝ) :=
    closedBall_subset_closedBall hk₁ (hKR hz)
  exact lt_trans (hu k z hz_ball) hk₂

/-- Characterization of the closure of a range of entire curves in the compact-open topology via
uniform Fubini--Study approximation on compact subsets of $\mathbb{C}$. -/
theorem mem_closure_range_entireCurve_iff {n : ℕ} {ι : Type*} {F : ι → EntireCurve n}
    {f : EntireCurve n} :
    f ∈ closure (Set.range F) ↔
      ∀ K : Set ℂ, IsCompact K → ∀ ε > 0, ∃ i, ∀ z ∈ K,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist (F i z) (f z) < ε := by
  constructor
  · intro hf K hK ε hε
    have hnhds :
        {g : EntireCurve n | ∀ z ∈ K, fubiniStudyDist (g z) (f z) < ε} ∈ 𝓝 f := by
      have hid :=
        (tendsto_entireCurve_iff_forall_compact_fubiniStudyDist
          (F := id) (l := 𝓝 f) (f := f)).mp tendsto_id K hK ε hε
      exact hid
    obtain ⟨g, hg, i, rfl⟩ := (mem_closure_iff_nhds.mp hf) _ hnhds
    exact ⟨i, hg⟩
  · intro h
    obtain ⟨u, hu⟩ := exists_seq_tendsto_entireCurve_of_forall_compact_fubiniStudyDist h
    exact mem_closure_of_tendsto hu (Eventually.of_forall fun k ↦ ⟨u k, rfl⟩)

end EntireCurveSection

/-! ### 4. Reduced Representations and Weierstrass Lifting -/

section ReducedRepresentations

/-- A global reduced representation of an entire holomorphic curve
$f : \mathbb{C} \to \mathbb{CP}^n$: $(n + 1)$ entire coordinate functions without common zeros
whose homogeneous class equals $f$ pointwise. -/
structure ReducedRepresentation {n : ℕ} (f : EntireCurve n) where
  /-- The $(n + 1)$ entire coordinate functions. -/
  coords : Fin (n + 1) → ℂ → ℂ
  /-- Each coordinate function is entire. -/
  differentiable : ∀ j, Differentiable ℂ (coords j)
  /-- The coordinate functions have no common zero in $\mathbb{C}$. -/
  coprime : ∀ z, ∃ j, coords j z ≠ 0
  /-- Pointwise homogeneous representation of $f$. -/
  eq_ofHomogeneous : ∀ z, f z = ofHomogeneous (fun j ↦ coords j z) (coprime z)

namespace ReducedRepresentation

variable {n : ℕ} {f : EntireCurve n}

/-- Scaling a reduced representation by a nonzero complex constant yields another reduced
representation of the same entire curve. -/
@[expose] def smul (rep : ReducedRepresentation f) {c : ℂ} (hc : c ≠ 0) :
    ReducedRepresentation f where
  coords j z := c * rep.coords j z
  differentiable j := (differentiable_const c).mul (rep.differentiable j)
  coprime z :=
    let ⟨j, hj⟩ := rep.coprime z
    ⟨j, mul_ne_zero hc hj⟩
  eq_ofHomogeneous z := by
    rw [rep.eq_ofHomogeneous z]
    exact (ofHomogeneous_smul hc (rep.coprime z) _).symm

/-- Evaluation of a scalar-rescaled reduced representation. -/
@[simp]
theorem smul_coords (rep : ReducedRepresentation f) {c : ℂ} (hc : c ≠ 0) (j : Fin (n + 1))
    (z : ℂ) : (rep.smul hc).coords j z = c * rep.coords j z :=
  rfl

/-- Every reduced representation can be rescaled by a nonzero constant so that
$\sum_j |g_j(z)|^2 \ge 1$ on any given closed disk $\overline{B}(0, R)$. -/
theorem exists_rescaledOnClosedBall (rep : ReducedRepresentation f) (R : ℝ) :
    ∃ rep' : ReducedRepresentation f,
      ∀ z ∈ closedBall (0 : ℂ) R, 1 ≤ ∑ j, ‖rep'.coords j z‖ ^ 2 := by
  by_cases hne : (closedBall (0 : ℂ) R).Nonempty
  · let φ : ℂ → ℝ := fun z ↦ ∑ j : Fin (n + 1), ‖rep.coords j z‖ ^ 2
    have hφ_cont : Continuous φ := by
      have hterm : ∀ j : Fin (n + 1), Continuous (fun z ↦ ‖rep.coords j z‖ ^ 2) := fun j ↦
        ((rep.differentiable j).continuous.norm).pow 2
      fun_prop
    have hφ_pos : ∀ z : ℂ, 0 < φ z := fun z ↦ by
      obtain ⟨j, hj⟩ := rep.coprime z
      have hj_pos : 0 < ‖rep.coords j z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj)
      exact lt_of_lt_of_le hj_pos
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖rep.coords i z‖) (Finset.mem_univ j))
    obtain ⟨z₀, -, hz₀_min⟩ :=
      (isCompact_closedBall (0 : ℂ) R).exists_isMinOn hne hφ_cont.continuousOn
    let m : ℝ := φ z₀
    have hm_pos : 0 < m := hφ_pos z₀
    let c : ℂ := ((Real.sqrt m)⁻¹ : ℝ)
    have hc_ne : c ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hm_pos).ne')
    refine ⟨rep.smul hc_ne, fun z hz ↦ ?_⟩
    have hc_norm_sq : ‖c‖ ^ 2 = m⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg m)),
        inv_pow, Real.sq_sqrt hm_pos.le]
    have hsum :
        ∑ j : Fin (n + 1), ‖(rep.smul hc_ne).coords j z‖ ^ 2 = m⁻¹ * φ z := by
      simp only [smul_coords, norm_mul, mul_pow, ← Finset.mul_sum, hc_norm_sq, φ]
    rw [hsum]
    have hle : m ≤ φ z := hz₀_min hz
    rw [inv_mul_eq_div, one_le_div hm_pos]
    exact hle
  · refine ⟨rep, fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩

/-- Any two reduced representations of the same entire curve differ by multiplication by a global
nowhere-vanishing entire function. -/
theorem exists_mul_eq (rep₁ rep₂ : ReducedRepresentation f) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ (∀ z, u z ≠ 0) ∧
      ∀ j z, rep₂.coords j z = u z * rep₁.coords j z := by
  have hex : ∀ z : ℂ, ∃ c : ℂ, c ≠ 0 ∧ ∀ j, c * rep₁.coords j z = rep₂.coords j z := fun z ↦ by
    have heq :
        ofHomogeneous (fun j ↦ rep₂.coords j z) (rep₂.coprime z) =
          ofHomogeneous (fun j ↦ rep₁.coords j z) (rep₁.coprime z) := by
      rw [← rep₂.eq_ofHomogeneous z, ← rep₁.eq_ofHomogeneous z]
    exact (ofHomogeneous_eq_iff (rep₂.coprime z) (rep₁.coprime z)).mp heq
  choose u hu_ne hu_eq using hex
  refine ⟨u, ?_, hu_ne, fun j z ↦ (hu_eq z j).symm⟩
  intro z
  obtain ⟨j, hj⟩ := rep₁.coprime z
  have hopen : IsOpen {w : ℂ | rep₁.coords j w ≠ 0} :=
    isOpen_ne.preimage (rep₁.differentiable j).continuous
  have hev : u =ᶠ[𝓝 z] fun w ↦ rep₂.coords j w / rep₁.coords j w := by
    filter_upwards [hopen.mem_nhds hj] with w hw
    exact (eq_div_iff hw).mpr (hu_eq w j)
  have hdiv : DifferentiableAt ℂ (fun w ↦ rep₂.coords j w / rep₁.coords j w) z :=
    (rep₂.differentiable j z).div (rep₁.differentiable j z) hj
  exact hdiv.congr_of_eventuallyEq hev

/-- For each coordinate index $j$, the zero multiplicity of the $j$-th coordinate of a reduced
representation depends only on the entire curve $f$. -/
theorem zeroMultiplicity_eq (rep₁ rep₂ : ReducedRepresentation f) (j : Fin (n + 1)) (z : ℂ) :
    zeroMultiplicity (rep₁.coords j) z = zeroMultiplicity (rep₂.coords j) z := by
  obtain ⟨u, hu_diff, hu_ne, hu_eq⟩ := rep₁.exists_mul_eq rep₂
  have hu_an : AnalyticAt ℂ u z :=
    (hu_diff.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have h1_an : AnalyticAt ℂ (rep₁.coords j) z :=
    ((rep₁.differentiable j).differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have h2_an : AnalyticAt ℂ (rep₂.coords j) z :=
    ((rep₂.differentiable j).differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hcoord : rep₂.coords j = u * rep₁.coords j := funext fun w ↦ hu_eq j w
  have hu_ord : meromorphicOrderAt u z = 0 :=
    hu_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hu_ne z)
  have hord : meromorphicOrderAt (rep₂.coords j) z = meromorphicOrderAt (rep₁.coords j) z := by
    rw [hcoord, meromorphicOrderAt_mul hu_an.meromorphicAt h1_an.meromorphicAt, hu_ord, zero_add]
  have hdiv :
      MeromorphicOn.divisor (rep₂.coords j) univ z =
        MeromorphicOn.divisor (rep₁.coords j) univ z := by
    rw [(meromorphicOn_univ.mpr (fun w ↦ ((rep₂.differentiable j).differentiableOn.analyticOnNhd
        isOpen_univ w (mem_univ w)).meromorphicAt)).divisor_apply (mem_univ z),
      (meromorphicOn_univ.mpr (fun w ↦ ((rep₁.differentiable j).differentiableOn.analyticOnNhd
        isOpen_univ w (mem_univ w)).meromorphicAt)).divisor_apply (mem_univ z), hord]
  rw [zeroMultiplicity_def, zeroMultiplicity_def, hdiv]

/-- Independence of the zero multiplicity of the $0$-th homogeneous coordinate across reduced
representations. -/
theorem zeroMultiplicity_zero_eq (rep₁ rep₂ : ReducedRepresentation f) (z : ℂ) :
    zeroMultiplicity (rep₁.coords 0) z = zeroMultiplicity (rep₂.coords 0) z :=
  rep₁.zeroMultiplicity_eq rep₂ 0 z

/-- Independence of the coordinate ratios $g_j(z) / g_0(z)$ across reduced representations. -/
theorem div_zero_eq (rep₁ rep₂ : ReducedRepresentation f) (j : Fin (n + 1)) (z : ℂ) :
    rep₁.coords j z / rep₁.coords 0 z = rep₂.coords j z / rep₂.coords 0 z := by
  obtain ⟨u, -, hu_ne, hu_eq⟩ := rep₁.exists_mul_eq rep₂
  rw [hu_eq j z, hu_eq 0 z, mul_div_mul_left _ _ (hu_ne z)]

end ReducedRepresentation

private lemma poleMultiplicity_eq_zero_of_meromorphicOrderAt_eq_top {g : ℂ → ℂ} {z : ℂ}
    (hg : Meromorphic g) (htop : meromorphicOrderAt g z = ⊤) :
    poleMultiplicity g z = 0 := by
  rw [poleMultiplicity_def, (meromorphicOn_univ.mpr hg).divisor_apply (mem_univ z), htop]
  simp

private lemma meromorphicOrderAt_eq_neg_poleMultiplicity {g : ℂ → ℂ} {z : ℂ}
    (hg : Meromorphic g) (hpos : 0 < poleMultiplicity g z) :
    meromorphicOrderAt g z = (-(poleMultiplicity g z : ℤ) : WithTop ℤ) := by
  have hne_top : meromorphicOrderAt g z ≠ ⊤ := fun htop ↦
    hpos.ne' (poleMultiplicity_eq_zero_of_meromorphicOrderAt_eq_top hg htop)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hdiv : MeromorphicOn.divisor g univ z = m := by
    rw [(meromorphicOn_univ.mpr hg).divisor_apply (mem_univ z), ← hm]
    rfl
  rw [poleMultiplicity_def, hdiv] at hpos ⊢
  have hm_neg : m < 0 := by omega
  have hcast : -(((-m).toNat : ℤ)) = m := by omega
  rw [← hm]
  exact_mod_cast hcast.symm

private lemma add_meromorphicOrderAt_nonneg_of_poleMultiplicity_le {g : ℂ → ℂ} {z : ℂ}
    {d : ℕ} (hg : Meromorphic g) (hd : poleMultiplicity g z ≤ d) :
    0 ≤ (d : WithTop ℤ) + meromorphicOrderAt g z := by
  cases h : meromorphicOrderAt g z with
  | top => simp
  | coe m =>
    have hdiv : MeromorphicOn.divisor g univ z = m := by
      rw [(meromorphicOn_univ.mpr hg).divisor_apply (mem_univ z), h]
      rfl
    rw [poleMultiplicity_def, hdiv] at hd
    norm_cast
    omega

private def supPoleDivisor {ι : Type*} [Fintype ι] (h : ι → ℂ → ℂ) :
    Function.locallyFinsupp ℂ ℕ where
  toFun z := Finset.univ.sup (fun j ↦ poleMultiplicity (h j) z)
  supportWithinDomain' _ _ := mem_univ _
  supportLocallyFiniteWithinDomain' := by
    intro z _
    have hloc : ∀ j : ι, ∃ t ∈ 𝓝 z,
        Set.Finite (t ∩ Function.support (MeromorphicOn.divisor (h j) univ)) := fun j ↦
      (MeromorphicOn.divisor (h j) univ).supportLocallyFiniteWithinDomain z (mem_univ z)
    choose t ht_nhds ht_fin using hloc
    refine ⟨⋂ j : ι, t j, Filter.iInter_mem.mpr ht_nhds, ?_⟩
    refine (Set.finite_iUnion ht_fin).subset ?_
    rintro w ⟨hw_inter, hw_supp⟩
    simp only [Function.mem_support, ne_eq] at hw_supp
    have hpos : 0 < Finset.univ.sup (fun j ↦ poleMultiplicity (h j) w) :=
      Nat.pos_of_ne_zero hw_supp
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset ι), 0 < poleMultiplicity (h j) w := by
      by_contra hall
      push Not at hall
      have hzero : Finset.univ.sup (fun j ↦ poleMultiplicity (h j) w) = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ hall j (Finset.mem_univ j))
      omega
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iInter.mp hw_inter j, ?_⟩
    rw [Function.mem_support]
    intro hzero
    rw [poleMultiplicity_def, hzero] at hj
    simp at hj

private lemma supPoleDivisor_apply {ι : Type*} [Fintype ι] (h : ι → ℂ → ℂ) (z : ℂ) :
    supPoleDivisor h z = Finset.univ.sup (fun j ↦ poleMultiplicity (h j) z) :=
  rfl

private lemma ratio_eq_div_ratio {n : ℕ} (k l j : Fin (n + 1))
    {p : TauCeti.ComplexProjectiveSpace n} (hp : p ∈ affineOpen l) :
    ratio k j p = ratio l j p / ratio l k p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [mk_mem_affineOpen_iff] at hp
    rw [ratio_mk, ratio_mk, ratio_mk]
    exact (div_div_div_cancel_right₀ hp (v.val j) (v.val k)).symm

private lemma analyticOnNhd_ratio_comp_entireCurve {n : ℕ} (f : EntireCurve n)
    (l i : Fin (n + 1)) :
    AnalyticOnNhd ℂ (fun w ↦ ratio l i (f w)) (f ⁻¹' affineOpen l) := by
  have hU_open : IsOpen (f ⁻¹' affineOpen l) := (isOpen_affineOpen l).preimage f.continuous
  refine DifferentiableOn.analyticOnNhd ?_ hU_open
  by_cases hil : i = l
  · subst hil
    have hcongr : Set.EqOn (fun w ↦ ratio i i (f w)) (fun _ ↦ (1 : ℂ)) (f ⁻¹' affineOpen i) :=
      fun w hw ↦ ratio_self_eq_one i hw
    exact (differentiableOn_const (1 : ℂ)).congr hcongr
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hil
    intro w hw
    have hf_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) f w := f.mdifferentiable w
    have hc_mdiff :
        MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart l) (f w) :=
      ((contMDiffOn_affineChart l (∞ : ℕ∞ω)).mdifferentiableOn (by simp) (f w) hw).mdifferentiableAt
        ((isOpen_affineOpen l).mem_nhds hw)
    have hchart_diff : DifferentiableAt ℂ (fun u ↦ affineChart l (f u)) w :=
      mdifferentiableAt_iff_differentiableAt.mp (hc_mdiff.comp w hf_mdiff)
    have hcoord_diff : DifferentiableAt ℂ (fun u ↦ affineChart l (f u) m) w :=
      (differentiableAt_pi.mp hchart_diff) m
    simpa [affineChart_apply] using hcoord_diff.differentiableWithinAt

private lemma exists_mem_affineOpen_eventually_nhdsNE {n : ℕ} (f : EntireCurve n)
    {k : Fin (n + 1)} (hk₀ : ∃ z₀ : ℂ, f z₀ ∈ affineOpen k) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ∈ affineOpen k := by
  let S : Set ℂ := interior (f ⁻¹' affineOpen k)ᶜ
  have hS_open : IsOpen S := isOpen_interior
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro w hw
    obtain ⟨l, hl⟩ := exists_mem_affineOpen (f w)
    have hU_open : IsOpen (f ⁻¹' affineOpen l) := (isOpen_affineOpen l).preimage f.continuous
    obtain ⟨δ, hδ_pos, hB_sub⟩ := Metric.isOpen_iff.mp hU_open w hl
    have hB_open : IsOpen (ball w δ) := isOpen_ball
    have hB_nhds : ball w δ ∈ 𝓝 w := hB_open.mem_nhds (mem_ball_self hδ_pos)
    obtain ⟨w₀, hw₀B, hw₀S⟩ := (mem_closure_iff_nhds.mp hw) (ball w δ) hB_nhds
    have han : AnalyticOnNhd ℂ (fun u ↦ ratio l k (f u)) (ball w δ) :=
      (analyticOnNhd_ratio_comp_entireCurve f l k).mono hB_sub
    have hev_zero : (fun u ↦ ratio l k (f u)) =ᶠ[𝓝 w₀] 0 := by
      have hsub : S ⊆ (f ⁻¹' affineOpen k)ᶜ := interior_subset
      filter_upwards [hS_open.mem_nhds hw₀S, hB_open.mem_nhds hw₀B] with u huS huB
      have hu_not : f u ∉ affineOpen k := hsub huS
      have hu_l : f u ∈ affineOpen l := hB_sub huB
      by_contra hne
      have hkk : ratio k k (f u) = 1 := by
        rw [ratio_eq_div_ratio k l k hu_l, div_self hne]
      exact hu_not ((mem_affineOpen_iff k (f u)).mpr (by rw [hkk]; exact one_ne_zero))
    have hzero_on : Set.EqOn (fun u ↦ ratio l k (f u)) 0 (ball w δ) :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w δ).isPreconnected
        hw₀B hev_zero
    have hB_sub_compl : ball w δ ⊆ (f ⁻¹' affineOpen k)ᶜ := fun u hu hu_mem ↦ by
      have hu_l : f u ∈ affineOpen l := hB_sub hu
      have hzero : ratio l k (f u) = 0 := hzero_on hu
      have hkk : ratio k k (f u) = 0 := by
        rw [ratio_eq_div_ratio k l k hu_l, hzero, div_zero]
      exact (mem_affineOpen_iff k (f u)).mp hu_mem hkk
    exact mem_interior.mpr ⟨ball w δ, hB_sub_compl, hB_open, mem_ball_self hδ_pos⟩
  have hS_empty : S = ∅ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h | h
    · exact h
    · exfalso
      obtain ⟨z₀, hz₀⟩ := hk₀
      have hz₀S : z₀ ∈ S := h.symm ▸ mem_univ z₀
      exact (interior_subset hz₀S : f z₀ ∉ affineOpen k) hz₀
  obtain ⟨l, hl⟩ := exists_mem_affineOpen (f z)
  have hU_open : IsOpen (f ⁻¹' affineOpen l) := (isOpen_affineOpen l).preimage f.continuous
  have han : AnalyticAt ℂ (fun u ↦ ratio l k (f u)) z :=
    analyticOnNhd_ratio_comp_entireCurve f l k z hl
  have hnot_ev_zero : ¬ (fun u ↦ ratio l k (f u)) =ᶠ[𝓝 z] 0 := by
    intro hev
    have hsub : (f ⁻¹' affineOpen k)ᶜ ∈ 𝓝 z := by
      filter_upwards [hev, hU_open.mem_nhds hl] with u hu hu_l hu_mem
      have hu0 : ratio l k (f u) = 0 := hu
      have hkk : ratio k k (f u) = 0 := by
        rw [ratio_eq_div_ratio k l k hu_l, hu0, div_zero]
      exact (mem_affineOpen_iff k (f u)).mp hu_mem hkk
    have hzS : z ∈ S := mem_interior_iff_mem_nhds.mpr hsub
    rw [hS_empty] at hzS
    exact hzS
  have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z, ratio l k (f w) ≠ 0 :=
    han.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_ev_zero
  filter_upwards [hne_nhdsNE, nhdsWithin_le_nhds (hU_open.mem_nhds hl)] with w hne hw_l
  rw [mem_affineOpen_iff, ratio_eq_div_ratio k l k hw_l, div_self hne]
  exact one_ne_zero

/-- **Existence of global reduced representations**: every entire holomorphic curve
$f : \mathbb{C} \to \mathbb{CP}^n$ admits a global reduced representation by $(n + 1)$ coprime
entire functions. -/
theorem exists_reducedRepresentation {n : ℕ} (f : EntireCurve n) :
    Nonempty (ReducedRepresentation f) := by
  obtain ⟨k, hk0⟩ := exists_mem_affineOpen (f 0)
  let r : Fin (n + 1) → ℂ → ℂ := fun j z ↦ ratio k j (f z)
  have hr_mero : ∀ j : Fin (n + 1), Meromorphic (r j) := fun j z ↦ by
    obtain ⟨l, hl⟩ := exists_mem_affineOpen (f z)
    have hU_open : IsOpen (f ⁻¹' affineOpen l) := (isOpen_affineOpen l).preimage f.continuous
    have haj : AnalyticAt ℂ (fun w ↦ ratio l j (f w)) z :=
      analyticOnNhd_ratio_comp_entireCurve f l j z hl
    have hak : AnalyticAt ℂ (fun w ↦ ratio l k (f w)) z :=
      analyticOnNhd_ratio_comp_entireCurve f l k z hl
    have hdiv : MeromorphicAt (fun w ↦ ratio l j (f w) / ratio l k (f w)) z :=
      haj.meromorphicAt.div hak.meromorphicAt
    refine hdiv.congr ?_
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hl)] with w hw
    exact (ratio_eq_div_ratio k l j hw).symm
  let D : Function.locallyFinsupp ℂ ℕ := supPoleDivisor r
  obtain ⟨g₀, hg₀_diff, -, hg₀_ne_top, -, hg₀_ord, hg₀_zero⟩ :=
    Complex.exists_differentiable_divisor_eq_natCast D
  have hg₀_an : ∀ z, AnalyticAt ℂ g₀ z := fun z ↦
    (hg₀_diff.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  let g : Fin (n + 1) → ℂ → ℂ := fun j ↦ toMeromorphicNFOn (fun z ↦ g₀ z * r j z) univ
  have hgr_mero : ∀ j : Fin (n + 1), MeromorphicOn (fun z ↦ g₀ z * r j z) univ := fun j ↦
    meromorphicOn_univ.mpr (fun z ↦ (hg₀_an z).meromorphicAt.mul (hr_mero j z))
  have hg_nf : ∀ j : Fin (n + 1), MeromorphicNFOn (g j) univ := fun j ↦
    meromorphicNFOn_toMeromorphicNFOn _ univ
  have hg_diff : ∀ j : Fin (n + 1), Differentiable ℂ (g j) := fun j ↦ by
    have han : AnalyticOnNhd ℂ (g j) univ := fun z _ ↦ by
      have hmul : meromorphicOrderAt (fun w ↦ g₀ w * r j w) z =
          meromorphicOrderAt g₀ z + meromorphicOrderAt (r j) z :=
        meromorphicOrderAt_mul (hg₀_an z).meromorphicAt (hr_mero j z)
      rw [← (hg_nf j (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn (hgr_mero j) (mem_univ z), hmul, hg₀_ord z]
      exact add_meromorphicOrderAt_nonneg_of_poleMultiplicity_le (hr_mero j)
        (Finset.le_sup (f := fun i ↦ poleMultiplicity (r i) z) (Finset.mem_univ j))
    exact differentiableOn_univ.mp han.differentiableOn
  have hg_k : ∀ z : ℂ, g k z = g₀ z := fun z ↦ by
    have hev_nhdsNE : (fun w ↦ g₀ w * r k w) =ᶠ[𝓝[≠] z] g₀ := by
      filter_upwards [exists_mem_affineOpen_eventually_nhdsNE f ⟨0, hk0⟩ z] with w hw
      simp [r, ratio_self_eq_one k hw]
    have hnf_g : MeromorphicNFAt (g k) z := hg_nf k (mem_univ z)
    have hnf_0 : MeromorphicNFAt g₀ z := (hg₀_an z).meromorphicNFAt
    have hto : g k =ᶠ[𝓝[≠] z] g₀ :=
      ((hgr_mero k).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).trans hev_nhdsNE
    exact ((hnf_g.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf_0).mp hto).eq_of_nhds
  have hg_cop : ∀ z : ℂ, ∃ j : Fin (n + 1), g j z ≠ 0 := fun z ↦ by
    by_cases hDz : D z = 0
    · refine ⟨k, ?_⟩
      rw [hg_k z]
      intro hz0
      have hpos : 0 < D z := (hg₀_zero z).mp hz0
      omega
    · have hDz_pos : 0 < D z := Nat.pos_of_ne_zero hDz
      obtain ⟨j, -, hj_sup⟩ :=
        Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty
          (fun i ↦ poleMultiplicity (r i) z)
      have hj_eq : poleMultiplicity (r j) z = D z := by
        simpa [D, supPoleDivisor_apply] using hj_sup.symm
      refine ⟨j, ?_⟩
      have hmul : meromorphicOrderAt (fun w ↦ g₀ w * r j w) z =
          meromorphicOrderAt g₀ z + meromorphicOrderAt (r j) z :=
        meromorphicOrderAt_mul (hg₀_an z).meromorphicAt (hr_mero j z)
      rw [← (hg_nf j (mem_univ z)).meromorphicOrderAt_eq_zero_iff,
        meromorphicOrderAt_toMeromorphicNFOn (hgr_mero j) (mem_univ z), hmul, hg₀_ord z]
      have hpos_j : 0 < poleMultiplicity (r j) z := hj_eq.symm ▸ hDz_pos
      rw [meromorphicOrderAt_eq_neg_poleMultiplicity (hr_mero j) hpos_j, hj_eq]
      norm_cast
      simp
  have hF_cont : Continuous (fun z ↦ ofHomogeneous (fun j ↦ g j z) (hg_cop z)) :=
    continuous_ofHomogeneous (fun j ↦ (hg_diff j).continuous) hg_cop
  have hg_eq : ∀ z : ℂ, f z = ofHomogeneous (fun j ↦ g j z) (hg_cop z) := fun z ↦ by
    have hev : f =ᶠ[𝓝[≠] z] fun w ↦ ofHomogeneous (fun j ↦ g j w) (hg_cop w) := by
      have hg₀_ne_ev : ∀ᶠ w in 𝓝[≠] z, g₀ w ≠ 0 :=
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg₀_an z).meromorphicAt).mp
          (hg₀_ne_top z)
      filter_upwards [exists_mem_affineOpen_eventually_nhdsNE f ⟨0, hk0⟩ z, hg₀_ne_ev]
        with w hw_open hg₀_w
      have hgw : ∀ j, g j w = g₀ w * r j w := fun j ↦ by
        have hr_an : AnalyticAt ℂ (r j) w :=
          analyticOnNhd_ratio_comp_entireCurve f k j w hw_open
        have hmul_nf : MeromorphicNFAt (fun u ↦ g₀ u * r j u) w :=
          ((hg₀_an w).mul hr_an).meromorphicNFAt
        have hto : g j =ᶠ[𝓝[≠] w] fun u ↦ g₀ u * r j u :=
          (hgr_mero j).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ w)
        exact (((hg_nf j (mem_univ w)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
          hmul_nf).mp hto).eq_of_nhds
      have hrw_cop : ∃ j, r j w ≠ 0 := ⟨k, by simp [r, ratio_self_eq_one k hw_open]⟩
      have hsmul : (fun j ↦ g j w) = g₀ w • (fun j ↦ r j w) := funext hgw
      have hcop_smul : ∃ j, (g₀ w • fun j ↦ r j w) j ≠ 0 := by
        simpa only [← hsmul] using hg_cop w
      have h1 : ofHomogeneous (fun j ↦ g j w) (hg_cop w) =
          ofHomogeneous (fun j ↦ r j w) hrw_cop := by
        have h' : ofHomogeneous (g₀ w • fun j ↦ r j w) hcop_smul =
            ofHomogeneous (fun j ↦ r j w) hrw_cop :=
          ofHomogeneous_smul hg₀_w hrw_cop hcop_smul
        simpa only [hsmul] using h'
      rw [h1]
      have hmem : ofHomogeneous (fun j ↦ r j w) hrw_cop ∈ affineOpen k := by
        rw [ofHomogeneous_mem_affineOpen_iff]
        simp [r, ratio_self_eq_one k hw_open]
      rw [← affineParam_ratio k hw_open, ← affineParam_ratio k hmem]
      congr 1
      ext j
      simp [r, ratio_self_eq_one k hw_open]
    exact tendsto_nhds_unique (f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  exact ⟨⟨g, hg_diff, hg_cop, hg_eq⟩⟩

private def ofMeromorphicTupleImpl {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) :
    { p : Σ F : EntireCurve n, ReducedRepresentation F //
      (∀ z, zeroMultiplicity (p.2.coords 0) z =
        Finset.univ.sup (fun j ↦ poleMultiplicity (h j) z)) ∧
      (∀ z, (∀ j, AnalyticAt ℂ (h j) z) →
        p.2.coords 0 z ≠ 0 ∧ p.1 z = affineParam 0 (fun j ↦ h j z)) ∧
      (∀ j, p.2.coords j.succ =ᶠ[Filter.codiscrete ℂ] fun z ↦ p.2.coords 0 z * h j z) } := by
  let D : Function.locallyFinsupp ℂ ℕ := supPoleDivisor h
  have hex := Complex.exists_differentiable_divisor_eq_natCast D
  let g₀ : ℂ → ℂ := Classical.choose hex
  have hg₀_spec := Classical.choose_spec hex
  have hg₀_diff : Differentiable ℂ g₀ := hg₀_spec.1
  have hg₀_div : MeromorphicOn.divisor g₀ univ = D.mapRange Nat.cast Nat.cast_zero :=
    hg₀_spec.2.2.2.1
  have hg₀_ord : ∀ z, meromorphicOrderAt g₀ z = (D z : WithTop ℤ) := hg₀_spec.2.2.2.2.1
  have hg₀_zero : ∀ z, g₀ z = 0 ↔ 0 < D z := hg₀_spec.2.2.2.2.2
  have hg₀_an : ∀ z, AnalyticAt ℂ g₀ z := fun z ↦
    (hg₀_diff.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  let coords : Fin (n + 1) → ℂ → ℂ :=
    Fin.cases g₀ (fun j ↦ toMeromorphicNFOn (fun z ↦ g₀ z * h j z) univ)
  have hgh_mero : ∀ j : Fin n, MeromorphicOn (fun z ↦ g₀ z * h j z) univ := fun j ↦
    meromorphicOn_univ.mpr (fun z ↦ (hg₀_an z).meromorphicAt.mul (hh j z))
  have hcoords_diff : ∀ i : Fin (n + 1), Differentiable ℂ (coords i) :=
    Fin.cases hg₀_diff fun j ↦ by
      have hnf : MeromorphicNFOn (toMeromorphicNFOn (fun z ↦ g₀ z * h j z) univ) univ :=
        meromorphicNFOn_toMeromorphicNFOn _ univ
      have han : AnalyticOnNhd ℂ (toMeromorphicNFOn (fun z ↦ g₀ z * h j z) univ) univ :=
        fun z _ ↦ by
          have hmul : meromorphicOrderAt (fun w ↦ g₀ w * h j w) z =
              meromorphicOrderAt g₀ z + meromorphicOrderAt (h j) z :=
            meromorphicOrderAt_mul (hg₀_an z).meromorphicAt (hh j z)
          rw [← (hnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
            meromorphicOrderAt_toMeromorphicNFOn (hgh_mero j) (mem_univ z), hmul, hg₀_ord z]
          exact add_meromorphicOrderAt_nonneg_of_poleMultiplicity_le (hh j)
            (Finset.le_sup (f := fun i ↦ poleMultiplicity (h i) z) (Finset.mem_univ j))
      exact differentiableOn_univ.mp han.differentiableOn
  have hcoords_cop : ∀ z : ℂ, ∃ i : Fin (n + 1), coords i z ≠ 0 := fun z ↦ by
    by_cases hDz : D z = 0
    · refine ⟨0, ?_⟩
      change g₀ z ≠ 0
      intro hz0
      have hpos : 0 < D z := (hg₀_zero z).mp hz0
      omega
    · have hDz_pos : 0 < D z := Nat.pos_of_ne_zero hDz
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : D z = 0 := by
          simp [D, supPoleDivisor_apply, hemp]
        omega
      obtain ⟨j, -, hj_sup⟩ :=
        Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hne
          (fun i ↦ poleMultiplicity (h i) z)
      have hj_eq : poleMultiplicity (h j) z = D z := by
        simpa [D, supPoleDivisor_apply] using hj_sup.symm
      refine ⟨j.succ, ?_⟩
      change toMeromorphicNFOn (fun w ↦ g₀ w * h j w) univ z ≠ 0
      have hnf : MeromorphicNFAt (toMeromorphicNFOn (fun w ↦ g₀ w * h j w) univ) z :=
        meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ z)
      have hmul : meromorphicOrderAt (fun w ↦ g₀ w * h j w) z =
          meromorphicOrderAt g₀ z + meromorphicOrderAt (h j) z :=
        meromorphicOrderAt_mul (hg₀_an z).meromorphicAt (hh j z)
      rw [← hnf.meromorphicOrderAt_eq_zero_iff,
        meromorphicOrderAt_toMeromorphicNFOn (hgh_mero j) (mem_univ z), hmul, hg₀_ord z]
      have hpos_j : 0 < poleMultiplicity (h j) z := hj_eq.symm ▸ hDz_pos
      rw [meromorphicOrderAt_eq_neg_poleMultiplicity (hh j) hpos_j, hj_eq]
      norm_cast
      simp
  let F : EntireCurve n := EntireCurve.ofHomogeneous coords hcoords_diff hcoords_cop
  let rep : ReducedRepresentation F :=
    ⟨coords, hcoords_diff, hcoords_cop, fun z ↦
      EntireCurve.ofHomogeneous_apply coords hcoords_diff hcoords_cop z⟩
  refine ⟨⟨F, rep⟩, ?_, ?_, ?_⟩
  · intro z
    change zeroMultiplicity g₀ z = Finset.univ.sup (fun j ↦ poleMultiplicity (h j) z)
    rw [zeroMultiplicity_def, hg₀_div]
    simp [D, supPoleDivisor_apply]
  · intro z hz
    have hDz : D z = 0 := by
      have hle : D z ≤ 0 := by
        rw [supPoleDivisor_apply]
        exact Finset.sup_le fun j _ ↦ by
          rw [poleMultiplicity_eq_zero_of_analyticAt (hz j)]
      omega
    have hg₀z : g₀ z ≠ 0 := by
      intro h0
      have hpos : 0 < D z := (hg₀_zero z).mp h0
      omega
    refine ⟨hg₀z, ?_⟩
    have hsucc : ∀ j : Fin n, coords j.succ z = g₀ z * h j z := fun j ↦ by
      change toMeromorphicNFOn (fun w ↦ g₀ w * h j w) univ z = g₀ z * h j z
      have hnf1 : MeromorphicNFAt (toMeromorphicNFOn (fun w ↦ g₀ w * h j w) univ) z :=
        meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ z)
      have hnf2 : MeromorphicNFAt (fun w ↦ g₀ w * h j w) z :=
        ((hg₀_an z).mul (hz j)).meromorphicNFAt
      have hto : toMeromorphicNFOn (fun w ↦ g₀ w * h j w) univ =ᶠ[𝓝[≠] z]
          fun w ↦ g₀ w * h j w :=
        (hgh_mero j).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
      exact ((hnf1.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf2).mp hto).eq_of_nhds
    have hvec :
        (fun i : Fin (n + 1) ↦ coords i z) =
          g₀ z • Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ h j z) := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [coords]
      · simpa using hsucc j
    have hcop_smul :
        ∃ i, (g₀ z • Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ h j z)) i ≠ 0 := by
      simpa only [← hvec] using hcoords_cop z
    change ofHomogeneous (fun i ↦ coords i z) (hcoords_cop z) =
      affineParam 0 (fun j ↦ h j z)
    have hsmul :
        ofHomogeneous (g₀ z • Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ h j z)) hcop_smul =
          ofHomogeneous (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ h j z)) ⟨0, by simp⟩ :=
      ofHomogeneous_smul hg₀z ⟨0, by simp⟩ hcop_smul
    rw [← ofHomogeneous_insertNth_one 0 (fun j ↦ h j z)]
    simpa only [hvec] using hsmul
  · intro j
    change toMeromorphicNFOn (fun z ↦ g₀ z * h j z) univ =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ g₀ z * h j z
    exact (toMeromorphicNFOn_eqOn_codiscrete (hgh_mero j)).symm

/-- Canonical Weierstrass lift of an $n$-tuple of meromorphic functions $(h_0, \dots, h_{n-1})$ on
$\mathbb{C}$ to an entire curve $F : \mathbb{C} \to \mathbb{CP}^n$ together with a reduced
representation. -/
def ofMeromorphicTuple {n : ℕ} (h : Fin n → ℂ → ℂ) (hh : ∀ j, Meromorphic (h j)) :
    Σ F : EntireCurve n, ReducedRepresentation F :=
  (ofMeromorphicTupleImpl h hh).val

/-- The zero multiplicity of the zeroth coordinate in `ofMeromorphicTuple h hh` at $z$ equals the
maximum pole multiplicity of the components $h_j$ at $z$. -/
theorem ofMeromorphicTuple_zeroMultiplicity_zero {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) (z : ℂ) :
    zeroMultiplicity ((ofMeromorphicTuple h hh).2.coords 0) z =
      Finset.univ.sup (fun j ↦ poleMultiplicity (h j) z) := by
  unfold ofMeromorphicTuple
  exact (ofMeromorphicTupleImpl h hh).property.1 z

/-- Upper bound on the zeroth-coordinate zero multiplicity of `ofMeromorphicTuple h hh` by the sum
of component pole multiplicities. -/
theorem ofMeromorphicTuple_zeroMultiplicity_zero_le_sum {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) (z : ℂ) :
    zeroMultiplicity ((ofMeromorphicTuple h hh).2.coords 0) z ≤
      ∑ j : Fin n, poleMultiplicity (h j) z := by
  rw [ofMeromorphicTuple_zeroMultiplicity_zero]
  exact Finset.sup_le fun j _ ↦
    Finset.single_le_sum (f := fun i ↦ poleMultiplicity (h i) z)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- At every point $z \in \mathbb{C}$ where all components $h_j$ are analytic, the zeroth
coordinate of `ofMeromorphicTuple h hh` is nonzero and the lifted curve equals
$[1 : h_0(z) : \dots : h_{n-1}(z)]$. -/
theorem ofMeromorphicTuple_apply_of_analyticAt {n : ℕ} {h : Fin n → ℂ → ℂ}
    (hh : ∀ j, Meromorphic (h j)) {z : ℂ} (hz : ∀ j, AnalyticAt ℂ (h j) z) :
    (ofMeromorphicTuple h hh).2.coords 0 z ≠ 0 ∧
      (ofMeromorphicTuple h hh).1 z =
        TauCeti.ComplexProjectiveSpace.affineParam 0 (fun j ↦ h j z) := by
  unfold ofMeromorphicTuple
  exact (ofMeromorphicTupleImpl h hh).property.2.1 z hz

/-- On the codiscrete filter of $\mathbb{C}$, the $j$-th shifted coordinate of
`ofMeromorphicTuple h hh` equals the product of the zeroth coordinate and $h_j$. -/
theorem ofMeromorphicTuple_coords_succ_eventuallyEq {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) (j : Fin n) :
    (ofMeromorphicTuple h hh).2.coords j.succ =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ (ofMeromorphicTuple h hh).2.coords 0 z * h j z := by
  unfold ofMeromorphicTuple
  exact (ofMeromorphicTupleImpl h hh).property.2.2 j

end ReducedRepresentations

/-! ### 5. Base and Sharpness Benchmarks -/

section Benchmarks

/-- Explicit reduced representation of a constant entire curve `EntireCurve.const p`. -/
def ReducedRepresentation.const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    ReducedRepresentation (EntireCurve.const p) :=
  let v := Classical.choose (TauCeti.ComplexProjectiveSpace.mk_surjective n p)
  have hv_eq : TauCeti.ComplexProjectiveSpace.mk n v = p :=
    Classical.choose_spec (TauCeti.ComplexProjectiveSpace.mk_surjective n p)
  have hv_ne : ∃ j, v.val j ≠ 0 := by
    by_contra h
    push Not at h
    have hv0 : (v : EuclideanSpace ℂ (Fin (n + 1))) = 0 := by ext j; exact h j
    exact ne_zero_of_mem_unit_sphere v hv0
  { coords := fun j _ ↦ v.val j
    differentiable := fun _ ↦ differentiable_const _
    coprime := fun _ ↦ hv_ne
    eq_ofHomogeneous := fun _ ↦ by
      rw [EntireCurve.const_apply, ← hv_eq,
        ofHomogeneous_def _ hv_ne (ne_zero_of_mem_unit_sphere v)]
      exact (ofNeZero_coe_sphere v).symm }

/-- The projective line embedding $z \mapsto [1 : z] \in \mathbb{CP}^1$. -/
@[expose] def EntireCurve.projLineId : EntireCurve 1 :=
  EntireCurve.ofHomogeneous ![fun _ ↦ 1, id]
    (fun j ↦ by fin_cases j <;> [exact differentiable_const 1; exact differentiable_id])
    (fun _ ↦ ⟨0, one_ne_zero⟩)

/-- Evaluation of `EntireCurve.projLineId` via the standard affine chart parametrization. -/
@[simp]
theorem EntireCurve.projLineId_apply (z : ℂ) :
    EntireCurve.projLineId z = TauCeti.ComplexProjectiveSpace.affineParam 0 (fun _ ↦ z) := by
  rw [EntireCurve.projLineId, EntireCurve.ofHomogeneous_apply,
    ← ofHomogeneous_insertNth_one 0 (fun _ ↦ z)]
  congr 1
  ext j
  fin_cases j <;> simp

/-- Explicit reduced representation $(1, z)$ of the projective line curve $z \mapsto [1 : z]$. -/
@[expose] def ReducedRepresentation.projLineId :
    ReducedRepresentation EntireCurve.projLineId where
  coords := ![fun _ ↦ 1, id]
  differentiable j := by fin_cases j <;> [exact differentiable_const 1; exact differentiable_id]
  coprime _ := ⟨0, one_ne_zero⟩
  eq_ofHomogeneous _ := rfl

/-- Negative sharpness witness: the non-coprime coordinate pair $(z, z)$ fails the coprimality
condition of a reduced representation at $z = 0$. -/
theorem not_coprime_diag_id :
    ¬ ∀ z : ℂ, ∃ j : Fin 2, (![id, id] : Fin 2 → ℂ → ℂ) j z ≠ 0 := by
  intro h
  obtain ⟨j, hj⟩ := h 0
  fin_cases j <;> exact hj rfl

end Benchmarks

end ValueDistribution
