module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flowbox Straightening Charts and Parametric Transport Integration on 4-Manifolds

This module constructs local flowbox straightening coordinate charts on boundaryless smooth
4-manifolds for any smooth vector field $X$ around any point $x_0$ with $X(x_0) \ne 0$, together
with a smooth parametric integral solver for the linear first-order transport equation
$X(\Theta) = f$ parameterized by arbitrary smooth functions $\tilde{\Theta} : \mathbb{R}^3 \to
\mathbb{R}$ of the three transverse coordinates. All results hold under standard Lean axioms.

## Main declarations

* `Lorentzian.flowboxPoint`: splits coordinates $(\tau, y^1, y^2, y^3) \in \mathbb{R} \times
  \mathbb{R}^3$ into a point of $\mathbb{R}^4$.
* `Lorentzian.FlowboxTransportChart`: bundled local straightening chart `(W, Ψ)` on a convex open
  coordinate cube $\prod_{i=0}^3 (a_i, b_i) \subset \mathbb{R}^4$ pushing a smooth vector field
  $X$ forward to $\partial / \partial x^0$, with initial slice coordinate $c_0 \in (a_0, b_0)$.
* `Lorentzian.FlowboxTransportChart.transCoords`, `Lorentzian.FlowboxTransportChart.transCube`,
  `Lorentzian.FlowboxTransportChart.exists_transCoords_slice`: smooth transverse projection
  $W \to \mathbb{R}^3$ and surjectivity of the initial slice $\{x \in W \mid \Psi(x)_0 = c_0\}$
  onto the open transverse cube $\prod_{j=1}^3 (a_j, b_j) \subset \mathbb{R}^3$.
* `Lorentzian.FlowboxTransportChart.solve`,
  `Lorentzian.FlowboxTransportChart.solve_smooth_and_deriv`,
  `Lorentzian.FlowboxTransportChart.solveOn`,
  `Lorentzian.FlowboxTransportChart.solveOn_smooth_and_deriv`: smooth parametric integral solver
  for $X(\Theta) = f$ with prescribed initial-slice data $\tilde{\Theta}$ on $\mathbb{R}^3$.
* `Lorentzian.exists_flowboxTransportChart`: existence of a `FlowboxTransportChart` centered at
  any point $x_0 \in M$ where $X(x_0) \ne 0$, satisfying $x_0 \in W$ and $\Psi(x_0)_0 = c_0$.

## References

* Govind Menon, Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic
  Fields*, arXiv:2603.14046 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Interval Manifold Topology

noncomputable section

namespace Lorentzian

/-- Assemble a longitudinal parameter $\tau \in \mathbb{R}$ and transverse vector
$y \in \mathbb{R}^3$ into $(\tau, y_0, y_1, y_2) \in \mathbb{R}^4$. -/
def flowboxPoint (τ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  τ • EuclideanSpace.single 0 (1 : ℝ) +
    ∑ i : Fin 3, y i • EuclideanSpace.single i.succ (1 : ℝ)

/-- Explicit linear-combination formula for `flowboxPoint`. -/
theorem flowboxPoint_def (τ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    flowboxPoint τ y =
      τ • EuclideanSpace.single 0 (1 : ℝ) +
        ∑ i : Fin 3, y i • EuclideanSpace.single i.succ (1 : ℝ) := by
  rfl

@[simp]
theorem flowboxPoint_zero (τ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    flowboxPoint τ y 0 = τ := by
  simp [flowboxPoint, WithLp.ofLp_sum, WithLp.ofLp_smul]

@[simp]
theorem flowboxPoint_succ (τ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    flowboxPoint τ y i.succ = y i := by
  simp [flowboxPoint, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply, Fin.succ_inj]

private def transProjCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, (EuclideanSpace.proj i.succ).smulRight (EuclideanSpace.single i (1 : ℝ))

private theorem transProjCLM_apply (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    transProjCLM z i = z i.succ := by
  simp [transProjCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]

private theorem flowboxPoint_zero_transProjCLM (z : EuclideanSpace ℝ (Fin 4)) :
    flowboxPoint (z 0) (transProjCLM z) = z := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i
    simp [transProjCLM_apply]

private theorem contDiff_flowboxPoint_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ flowboxPoint p.1 p.2) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
    p.1 • EuclideanSpace.single 0 (1 : ℝ) +
      ∑ i : Fin 3, (EuclideanSpace.proj i p.2) • EuclideanSpace.single i.succ (1 : ℝ))
  fun_prop

/-- Bundled local flowbox straightening chart `(W, Ψ)` on a smooth 4-manifold `M` mapping `W`
diffeomorphically onto an open coordinate cube $\prod_{i=0}^3 (a_i, b_i) \subset \mathbb{R}^4$
containing an initial slice $x^0 = c_0$ and pushing the vector field `X` forward to the first
coordinate basis vector $\partial / \partial x^0$. -/
structure FlowboxTransportChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) where
  /-- Open flowbox domain `W : Opens M`. -/
  W : Opens M
  /-- Straightening partial diffeomorphism into `EuclideanSpace ℝ (Fin 4)`. -/
  Ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M (EuclideanSpace ℝ (Fin 4)) ∞
  /-- Inclusion of `W` into `Ψ.source`. -/
  W_subset_source : (W : Set M) ⊆ Ψ.source
  /-- Lower coordinate bounds of the target open cube in `ℝ⁴`. -/
  a : Fin 4 → ℝ
  /-- Upper coordinate bounds of the target open cube in `ℝ⁴`. -/
  b : Fin 4 → ℝ
  /-- Nondegeneracy of each coordinate interval `(a i, b i)`. -/
  hab : ∀ i : Fin 4, a i < b i
  /-- Initial longitudinal coordinate slice $x^0 = c_0$. -/
  c₀ : ℝ
  /-- The initial slice coordinate lies strictly inside `(a 0, b 0)`. -/
  hc₀ : c₀ ∈ Set.Ioo (a 0) (b 0)
  /-- Identification of `W` with the preimage of the open coordinate cube under `Ψ`. -/
  W_eq : (W : Set M) = Ψ.source ∩ Ψ ⁻¹' {z | ∀ i : Fin 4, z i ∈ Set.Ioo (a i) (b i)}
  /-- Inclusion of the open coordinate cube inside `Ψ.target`. -/
  cube_subset_target : {z : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, z i ∈ Set.Ioo (a i) (b i)} ⊆
    Ψ.target
  /-- Flowbox straightening identity sending `X` to $\partial / \partial x^0$ on `W`. -/
  mfderiv_Ψ_X : ∀ x : W,
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Ψ x.val (X x.val) = EuclideanSpace.single 0 (1 : ℝ)

namespace FlowboxTransportChart

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}

/-- The open coordinate cube $\prod_{i=0}^3 (a_i, b_i) \subset \mathbb{R}^4$ forming the image of
`T.W` under `T.Ψ`. -/
def cube (T : FlowboxTransportChart (I := I) X) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | ∀ i : Fin 4, z i ∈ Set.Ioo (T.a i) (T.b i)}

/-- Unfolded membership characterization of `T.cube`. -/
@[simp]
theorem mem_cube_iff (T : FlowboxTransportChart (I := I) X) (z : EuclideanSpace ℝ (Fin 4)) :
    z ∈ T.cube ↔ ∀ i : Fin 4, z i ∈ Set.Ioo (T.a i) (T.b i) := by
  rfl

/-- Openness of the coordinate cube `T.cube` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_cube (T : FlowboxTransportChart (I := I) X) : IsOpen T.cube := by
  have heq : T.cube = ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (T.a i) (T.b i) := by
    ext z
    simp [cube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Every point `x : T.W` maps into `T.cube` under `T.Ψ`. -/
theorem apply_mem_cube (T : FlowboxTransportChart (I := I) X) (x : T.W) :
    T.Ψ x.val ∈ T.cube := by
  have hx : x.val ∈ (T.W : Set M) := x.property
  rw [T.W_eq] at hx
  exact hx.2

/-- Inverse of `T.Ψ` maps every point of `T.cube` into `T.W`. -/
theorem symm_mem_W (T : FlowboxTransportChart (I := I) X) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ T.cube) : T.Ψ.symm z ∈ T.W := by
  have hzt : z ∈ T.Ψ.target := T.cube_subset_target hz
  change T.Ψ.symm z ∈ (T.W : Set M)
  rw [T.W_eq]
  refine ⟨T.Ψ.map_target hzt, ?_⟩
  change T.Ψ (T.Ψ.symm z) ∈ T.cube
  rwa [PartialDiffeomorph.symm_toPartialEquiv, T.Ψ.right_inv hzt]

/-- Transverse 3-coordinate projection
$x_{\mathrm{trans}} = (x^1, x^2, x^3) : W \to \mathbb{R}^3$. -/
def transCoords (T : FlowboxTransportChart (I := I) X) (x : T.W) : EuclideanSpace ℝ (Fin 3) :=
  transProjCLM (T.Ψ x.val)

@[simp]
theorem transCoords_apply (T : FlowboxTransportChart (I := I) X) (x : T.W) (i : Fin 3) :
    T.transCoords x i = T.Ψ x.val i.succ := by
  exact transProjCLM_apply (T.Ψ x.val) i

/-- Smoothness of the transverse coordinate map `T.transCoords : T.W → ℝ³`. -/
theorem contMDiff_transCoords (T : FlowboxTransportChart (I := I) X) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ T.transCoords := by
  exact transProjCLM.contDiff.contMDiff.comp
    (T.Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ T.W_subset_source x.property)

/-- Open transverse coordinate cube $\prod_{j=1}^3 (a_j, b_j) \subset \mathbb{R}^3$ parameterizing
the integral curves of `X` in `T.W`. -/
def transCube (T : FlowboxTransportChart (I := I) X) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i : Fin 3, y i ∈ Set.Ioo (T.a i.succ) (T.b i.succ)}

@[simp]
theorem mem_transCube_iff (T : FlowboxTransportChart (I := I) X) (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ T.transCube ↔ ∀ i : Fin 3, y i ∈ Set.Ioo (T.a i.succ) (T.b i.succ) := by
  rfl

/-- Openness of `T.transCube` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_transCube (T : FlowboxTransportChart (I := I) X) : IsOpen T.transCube := by
  have heq : T.transCube =
      ⋂ i : Fin 3, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (T.a i.succ) (T.b i.succ) := by
    ext y
    simp [transCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Transverse coordinates of every point in `T.W` belong to `T.transCube`. -/
theorem transCoords_mem_transCube (T : FlowboxTransportChart (I := I) X) (x : T.W) :
    T.transCoords x ∈ T.transCube := fun i ↦ by
  rw [transCoords_apply]
  exact T.apply_mem_cube x i.succ

/-- Every point `y` in the open transverse cube `T.transCube` is realized by a point `x : T.W` on
the initial slice `T.Ψ x.1 0 = T.c₀`. -/
theorem exists_transCoords_slice (T : FlowboxTransportChart (I := I) X)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ T.transCube) :
    ∃ x : T.W, T.Ψ x.val 0 = T.c₀ ∧ T.transCoords x = y := by
  let z := flowboxPoint T.c₀ y
  have hz : z ∈ T.cube := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa [z] using T.hc₀
    · intro i
      simpa [z] using hy i
  have hzt : z ∈ T.Ψ.target := T.cube_subset_target hz
  refine ⟨⟨T.Ψ.symm z, T.symm_mem_W hz⟩, ?_, ?_⟩
  · simp [T.Ψ.right_inv hzt, z]
  · ext i
    simp [T.Ψ.right_inv hzt, z]

/-- Parametric integral solution
$\Theta(x) = \tilde{\Theta}(x^1, x^2, x^3) +
\int_{c_0}^{x^0} f(\Psi^{-1}(\tau, x^1, x^2, x^3))\,d\tau$
of the linear transport equation $X(\Theta) = f$ on `T.W`. -/
def solve (T : FlowboxTransportChart (I := I) X) (f : M → ℝ)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) : ℝ :=
  let t := T.Ψ x.val 0
  let y := T.transCoords x
  Θtilde y +
    (t - T.c₀) * ∫ s in (0 : ℝ)..1, f (T.Ψ.symm (flowboxPoint (T.c₀ + s * (t - T.c₀)) y))

/-- Explicit parametric-integral formula for `T.solve`. -/
theorem solve_def (T : FlowboxTransportChart (I := I) X) (f : M → ℝ)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    T.solve f Θtilde x =
      Θtilde (T.transCoords x) +
        (T.Ψ x.val 0 - T.c₀) * ∫ s in (0 : ℝ)..1,
          f (T.Ψ.symm (flowboxPoint (T.c₀ + s * (T.Ψ x.val 0 - T.c₀)) (T.transCoords x))) := by
  rfl

@[simp]
theorem solve_zero (T : FlowboxTransportChart (I := I) X)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    T.solve 0 Θtilde x = Θtilde (T.transCoords x) := by
  simp [solve]

/-- On the initial slice `T.Ψ x.1 0 = T.c₀`, `T.solve f Θtilde x` agrees with the initial data
`Θtilde (T.transCoords x)`. -/
theorem solve_of_slice (T : FlowboxTransportChart (I := I) X) (f : M → ℝ)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) {x : T.W} (hx : T.Ψ x.val 0 = T.c₀) :
    T.solve f Θtilde x = Θtilde (T.transCoords x) := by
  simp [solve, hx]

/-- The difference of two solutions with the same source `f` depends only on the transverse
initial data difference $\tilde{\Theta}_1 - \tilde{\Theta}_2$. -/
@[simp]
theorem solve_sub_solve (T : FlowboxTransportChart (I := I) X) (f : M → ℝ)
    (Θtilde₁ Θtilde₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    T.solve f Θtilde₁ x - T.solve f Θtilde₂ x =
      Θtilde₁ (T.transCoords x) - Θtilde₂ (T.transCoords x) := by
  simp only [solve]
  ring

private theorem mem_Ioo_segment {a b c₀ t s : ℝ} (hc₀ : c₀ ∈ Set.Ioo a b)
    (ht : t ∈ Set.Ioo a b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    c₀ + s * (t - c₀) ∈ Set.Ioo a b := by
  have hconv := (convex_Ioo a b) hc₀ ht (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have heq : (1 - s) • c₀ + s • t = c₀ + s * (t - c₀) := by
    simp only [smul_eq_mul]
    ring
  rwa [← heq]

/-- Smoothness and transport derivative identity $X(\Theta) = f$ on `T.W` for any source `f`
that is smooth on `T.W` (`ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f T.W`) and any smooth transverse initial data
`Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem solve_smooth_and_deriv_of_contMDiffOn
    (T : FlowboxTransportChart (I := I) X)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f T.W)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ : ContDiff ℝ ∞ Θtilde) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (T.solve f Θtilde) ∧
      ∀ x : T.W, mvfderiv I (T.solve f Θtilde) x (VectorField.mpullback I I Subtype.val X x) =
        f x.val := by
  have hcube_open : IsOpen T.cube := T.isOpen_cube
  have hsymm_maps : MapsTo T.Ψ.symm T.cube T.W := fun z hz ↦ T.symm_mem_W hz
  have hfψ_md : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ (f ∘ T.Ψ.symm) T.cube :=
    hf.comp (T.Ψ.symm.contMDiffOn.mono T.cube_subset_target) hsymm_maps
  have hfψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ T.Ψ.symm) T.cube :=
    contMDiffOn_iff_contDiffOn.mp (hfψ_md.of_le (by simp))
  let F_ker : EuclideanSpace ℝ (Fin 4) → ℝ → ℝ :=
    fun z s ↦ f (T.Ψ.symm (flowboxPoint (T.c₀ + s * (z 0 - T.c₀)) (transProjCLM z)))
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_ker.uncurry (T.cube ×ˢ Set.Icc (0 : ℝ) 1) := by
    let mapP : EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun q ↦ flowboxPoint (T.c₀ + q.2 * (EuclideanSpace.proj 0 q.1 - T.c₀)) (transProjCLM q.1)
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦
          (T.c₀ + q.2 * (EuclideanSpace.proj 0 q.1 - T.c₀), transProjCLM q.1)) := by
      fun_prop
    have hmap_cd : ContDiff ℝ (⊤ : ℕ∞) mapP := contDiff_flowboxPoint_uncurry.comp harg
    have hmaps : MapsTo mapP (T.cube ×ˢ Set.Icc (0 : ℝ) 1) T.cube := by
      rintro ⟨z, s⟩ ⟨hz, hs⟩ k
      refine Fin.cases ?_ ?_ k
      · simpa [mapP] using mem_Ioo_segment T.hc₀ (hz 0) hs
      · intro i
        simpa [mapP, transProjCLM_apply] using hz i.succ
    exact hfψ_cd.comp hmap_cd.contDiffOn hmaps
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 4) ↦
      ∫ s in Set.Ioc (0 : ℝ) 1, F_ker z s) T.cube :=
    ContDiffOn.parametric_integral hcube_open isCompact_Icc Ioc_subset_Icc_self hF_cd (by simp)
  let Φ₀ : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦
    Θtilde (transProjCLM z) + (z 0 - T.c₀) * ∫ s in (0 : ℝ)..1, F_ker z s
  have hΦ₀_eq : ∀ z, Φ₀ z =
      Θtilde (transProjCLM z) + (z 0 - T.c₀) * ∫ s in Set.Ioc (0 : ℝ) 1, F_ker z s :=
    fun z ↦ by simp only [Φ₀, intervalIntegral.integral_of_le zero_le_one]
  have hΦ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₀ T.cube := by
    rw [show Φ₀ = fun z ↦ Θtilde (transProjCLM z) +
      (EuclideanSpace.proj 0 z - T.c₀) * ∫ s in Set.Ioc (0 : ℝ) 1, F_ker z s from funext hΦ₀_eq]
    have hΘ_part : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 4) ↦
        Θtilde (transProjCLM z)) := (hΘ.of_le (by simp)).comp transProjCLM.contDiff
    have hlin_part : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 4) ↦
        EuclideanSpace.proj 0 z - T.c₀) :=
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.sub
        contDiff_const
    exact hΘ_part.contDiffOn.add (hlin_part.contDiffOn.mul hG_cd)
  have hψW : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun x : T.W ↦ T.Ψ x.val) :=
    T.Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ T.W_subset_source x.property
  have hsolve_eq : T.solve f Θtilde = Φ₀ ∘ fun x : T.W ↦ T.Ψ x.val := rfl
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hsolve_eq]
    exact hΦ₀_cd.contMDiffOn.comp_contMDiff hψW T.apply_mem_cube
  · have hzx : T.Ψ x.val ∈ T.cube := T.apply_mem_cube x
    set z := T.Ψ x.val
    set t := z 0
    set y := transProjCLM z
    have ht : t ∈ Set.Ioo (T.a 0) (T.b 0) := hzx 0
    let g_y : ℝ → ℝ := fun τ ↦ f (T.Ψ.symm (flowboxPoint τ y))
    have hΦ_int : ∀ τ ∈ Set.Ioo (T.a 0) (T.b 0),
        Φ₀ (flowboxPoint τ y) = Θtilde y + ∫ u in T.c₀..τ, g_y u := fun τ _ ↦ by
      have hproj_fp : transProjCLM (flowboxPoint τ y) = y := by
        ext i
        rw [transProjCLM_apply, flowboxPoint_succ]
      dsimp only [Φ₀]
      rw [hproj_fp, flowboxPoint_zero]
      congr 1
      have hch := intervalIntegral.smul_integral_comp_add_mul (τ - T.c₀) T.c₀ (f := g_y)
        (a := (0 : ℝ)) (b := 1)
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hch
      rw [← hch]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [F_ker, g_y]
      rw [hproj_fp, flowboxPoint_zero, mul_comm (τ - T.c₀) s]
    have hgy_cont : ContinuousOn g_y (Set.Ioo (T.a 0) (T.b 0)) := by
      have hline_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ flowboxPoint τ y) :=
        contDiff_flowboxPoint_uncurry.comp (contDiff_id.prodMk contDiff_const)
      refine hfψ_cd.continuousOn.comp hline_cd.continuous.continuousOn fun τ hτ k ↦ ?_
      refine Fin.cases ?_ ?_ k
      · simpa using hτ
      · intro i
        simpa [y, transProjCLM_apply] using hzx i.succ
    have huIcc : Set.uIcc T.c₀ t ⊆ Set.Ioo (T.a 0) (T.b 0) := by
      intro u hu
      rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [T.hc₀.1, ht.1], by linarith [T.hc₀.2, ht.2]⟩
    have hgy_int : IntervalIntegrable g_y volume T.c₀ t :=
      (hgy_cont.mono huIcc).intervalIntegrable
    have hgy_cat : ContinuousAt g_y t :=
      (hgy_cont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
    have hderiv_int : HasDerivAt (fun τ ↦ ∫ u in T.c₀..τ, g_y u) (g_y t) t :=
      intervalIntegral.integral_hasDerivAt_right hgy_int
        (hgy_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hgy_cat
    have hderiv_slice : HasDerivAt (fun τ ↦ Φ₀ (flowboxPoint τ y)) (g_y t) t := by
      have hev : (fun τ ↦ Φ₀ (flowboxPoint τ y)) =ᶠ[𝓝 t]
          fun τ ↦ Θtilde y + ∫ u in T.c₀..τ, g_y u := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        exact hΦ_int τ hτ
      exact (((hasDerivAt_const t (Θtilde y)).add hderiv_int).congr_of_eventuallyEq
        hev).congr_deriv (by simp)
    have hfp_eq : flowboxPoint t y = z := flowboxPoint_zero_transProjCLM z
    have hΦ₀_diff : DifferentiableAt ℝ Φ₀ z :=
      (hΦ₀_cd.contDiffAt (hcube_open.mem_nhds hzx)).differentiableAt (by simp)
    have hline_deriv : HasDerivAt (fun τ : ℝ ↦ flowboxPoint τ y)
        (EuclideanSpace.single 0 (1 : ℝ)) t := by
      change HasDerivAt (fun τ : ℝ ↦ τ • EuclideanSpace.single 0 (1 : ℝ) +
        ∑ i : Fin 3, y i • EuclideanSpace.single i.succ (1 : ℝ))
        (EuclideanSpace.single 0 (1 : ℝ)) t
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add_const
        (∑ i : Fin 3, y i • EuclideanSpace.single i.succ (1 : ℝ))
    have hΦ₀_fderiv : HasFDerivAt Φ₀ (fderiv ℝ Φ₀ z) (flowboxPoint t y) :=
      hfp_eq.symm ▸ hΦ₀_diff.hasFDerivAt
    have hcomp_deriv : HasDerivAt (fun τ ↦ Φ₀ (flowboxPoint τ y))
        ((fderiv ℝ Φ₀ z) (EuclideanSpace.single 0 (1 : ℝ))) t := by
      change HasDerivAt (Φ₀ ∘ fun τ ↦ flowboxPoint τ y) _ t
      exact hΦ₀_fderiv.comp_hasDerivAt t hline_deriv
    have hfderiv_val : (fderiv ℝ Φ₀ z) (EuclideanSpace.single 0 (1 : ℝ)) = g_y t :=
      hcomp_deriv.unique hderiv_slice
    have hψW_at : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun w : T.W ↦ T.Ψ w.val) x := hψW.mdifferentiableAt (by simp)
    have hmf_ψW : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun w : T.W ↦ T.Ψ w.val) x (VectorField.mpullback I I Subtype.val X x) =
        EuclideanSpace.single 0 (1 : ℝ) := by
      have hcompW : (fun w : T.W ↦ T.Ψ w.val) = T.Ψ ∘ (Subtype.val : T.W → M) := rfl
      have hΨ_at : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) T.Ψ x.val :=
        (T.Ψ.contMDiffOn.contMDiffAt
          (T.Ψ.open_source.mem_nhds (T.W_subset_source x.property))).mdifferentiableAt (by simp)
      have hmp : (mfderiv I I (Subtype.val : T.W → M) x)
          (VectorField.mpullback I I Subtype.val X x) = X x.val := by
        rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
        exact (tangentSpaceOpenEquiv (I := I) x).apply_symm_apply (X x.val)
      rw [hcompW, mfderiv_comp x hΨ_at (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
        ContinuousLinearMap.comp_apply, hmp, T.mfderiv_Ψ_X x]
    have hΦ₀_mf : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) Φ₀ z (fderiv ℝ Φ₀ z) :=
      hΦ₀_diff.hasFDerivAt.hasMFDerivAt
    rw [hsolve_eq, _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      (hΦ₀_mf.comp x hψW_at.hasMFDerivAt).mfderiv, ContinuousLinearMap.comp_apply,
      NormedSpace.fromTangentSpace_apply]
    change (fderiv ℝ Φ₀ z)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun w : T.W ↦ T.Ψ w.val) x
        (VectorField.mpullback I I Subtype.val X x)) = f x.val
    rw [hmf_ψW, hfderiv_val]
    dsimp only [g_y]
    rw [hfp_eq]
    congr 1
    simpa only [PartialDiffeomorph.symm_toPartialEquiv] using
      T.Ψ.left_inv (T.W_subset_source x.property)

/-- Smoothness and transport derivative $X(\Theta) = f$ on `T.W` for any smooth global source
`f : M → ℝ` and smooth 3-variable initial data `Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem solve_smooth_and_deriv
    (T : FlowboxTransportChart (I := I) X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ : ContDiff ℝ ∞ Θtilde) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (T.solve f Θtilde) ∧
      ∀ x : T.W, mvfderiv I (T.solve f Θtilde) x (VectorField.mpullback I I Subtype.val X x) =
        f x.val := by
  exact T.solve_smooth_and_deriv_of_contMDiffOn hf.contMDiffOn Θtilde hΘ

/-- Directional derivative of `T.solve f Θtilde` along any local tangent vector `v` on `T.W`
representing `X x.1` via `tangentSpaceOpenEquiv`. -/
theorem mvfderiv_solve_of_tangentSpaceOpenEquiv
    (T : FlowboxTransportChart (I := I) X)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f T.W)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ : ContDiff ℝ ∞ Θtilde)
    (x : T.W) {v : TangentSpace I x} (hv : tangentSpaceOpenEquiv (I := I) x v = X x.val) :
    mvfderiv I (T.solve f Θtilde) x v = f x.val := by
  have hveq : v = VectorField.mpullback I I Subtype.val X x := by
    rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
    exact (tangentSpaceOpenEquiv (I := I) x).injective
      (hv.trans ((tangentSpaceOpenEquiv (I := I) x).apply_symm_apply (X x.val)).symm)
  rw [hveq]
  exact (T.solve_smooth_and_deriv_of_contMDiffOn hf Θtilde hΘ).2 x

/-- Parametric integral solver for a source function `f : T.W → ℝ` defined directly on the
flowbox domain `T.W`. -/
def solveOn (T : FlowboxTransportChart (I := I) X) (f : T.W → ℝ)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) : ℝ :=
  T.solve (Function.extend Subtype.val f 0) Θtilde x

/-- Unfolded relation between `T.solveOn` and `T.solve`. -/
theorem solveOn_def (T : FlowboxTransportChart (I := I) X) (f : T.W → ℝ)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    T.solveOn f Θtilde x = T.solve (Function.extend Subtype.val f 0) Θtilde x := by
  rfl

@[simp]
theorem solveOn_zero (T : FlowboxTransportChart (I := I) X)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    T.solveOn 0 Θtilde x = Θtilde (T.transCoords x) := by
  have hext : Function.extend (Subtype.val : T.W → M) (0 : T.W → ℝ) 0 = 0 := by
    ext m
    by_cases hm : ∃ x : T.W, x.val = m
    · obtain ⟨x, rfl⟩ := hm
      exact Subtype.val_injective.extend_apply (0 : T.W → ℝ) 0 x
    · exact Function.extend_apply' _ _ _ hm
  simp [solveOn, hext]

/-- Evaluation of `T.solveOn f Θtilde` on the initial slice `T.Ψ x.1 0 = T.c₀`. -/
theorem solveOn_of_slice (T : FlowboxTransportChart (I := I) X) (f : T.W → ℝ)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) {x : T.W} (hx : T.Ψ x.val 0 = T.c₀) :
    T.solveOn f Θtilde x = Θtilde (T.transCoords x) := by
  exact T.solve_of_slice _ Θtilde hx

@[simp]
theorem solveOn_sub_solveOn (T : FlowboxTransportChart (I := I) X) (f : T.W → ℝ)
    (Θtilde₁ Θtilde₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    T.solveOn f Θtilde₁ x - T.solveOn f Θtilde₂ x =
      Θtilde₁ (T.transCoords x) - Θtilde₂ (T.transCoords x) := by
  exact T.solve_sub_solve _ Θtilde₁ Θtilde₂ x

/-- Smoothness and transport derivative $X(\Theta) = f$ on `T.W` for a smooth local source
`f : T.W → ℝ` and smooth 3-variable initial data `Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem solveOn_smooth_and_deriv
    (T : FlowboxTransportChart (I := I) X)
    {f : T.W → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ : ContDiff ℝ ∞ Θtilde) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (T.solveOn f Θtilde) ∧
      ∀ x : T.W, mvfderiv I (T.solveOn f Θtilde) x (VectorField.mpullback I I Subtype.val X x) =
        f x := by
  have hext_on : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Function.extend Subtype.val f 0) T.W := by
    intro m hm
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_subtype_iff (U := T.W) (x := ⟨m, hm⟩)).mp ?_
    have hfun : (fun y : T.W ↦ Function.extend Subtype.val f 0 y.val) = f :=
      funext fun y ↦ Subtype.val_injective.extend_apply f 0 y
    simpa [hfun] using hf ⟨m, hm⟩
  obtain ⟨hsm, hder⟩ := T.solve_smooth_and_deriv_of_contMDiffOn hext_on Θtilde hΘ
  have hsolveOn_eq : T.solveOn f Θtilde = T.solve (Function.extend Subtype.val f 0) Θtilde := rfl
  refine ⟨hsolveOn_eq ▸ hsm, fun x ↦ ?_⟩
  rw [hsolveOn_eq, hder x, Subtype.val_injective.extend_apply f 0 x]

end BasicAPI

end FlowboxTransportChart

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def prodFin3EquivFin4 : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ flowboxPoint p.1 p.2
      map_add' := fun p q ↦ by
        ext k
        refine Fin.cases ?_ ?_ k <;> simp
      map_smul' := fun r p ↦ by
        ext k
        refine Fin.cases ?_ ?_ k <;> simp
      invFun := fun z ↦ (z 0, transProjCLM z)
      left_inv := fun ⟨τ, y⟩ ↦ by
        refine Prod.ext (flowboxPoint_zero τ y) ?_
        ext i
        rw [transProjCLM_apply, flowboxPoint_succ]
      right_inv := flowboxPoint_zero_transProjCLM }

/-- Around any point `x₀ : M` on a boundaryless smooth 4-manifold where a smooth vector field `X`
satisfies `X x₀ ≠ 0`, there exists a `FlowboxTransportChart X` containing `x₀` whose initial slice
passes through `x₀` (`T.Ψ x₀ 0 = T.c₀`). -/
theorem exists_flowboxTransportChart (h4 : Module.finrank ℝ E = 4)
    (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) {x₀ : M} (hX0 : X x₀ ≠ 0) :
    ∃ T : FlowboxTransportChart (I := I) X, x₀ ∈ T.W ∧ T.Ψ x₀ 0 = T.c₀ := by
  obtain ⟨e, u₀, he, hx₀e, hu₀, hderiv_e⟩ :=
    TauCeti.exists_chart_mfderiv_eq_const (m := (⊤ : ℕ∞)) (n := (∞ : ℕ∞ω)) le_top (by simp)
      BoundarylessManifold.isInteriorPoint
      (X.contMDiff.of_le (by simp)).contMDiffOn Filter.univ_mem hX0
  let L0 : Submodule ℝ E := Submodule.span ℝ {u₀}
  have hL0 : Module.finrank ℝ L0 = 1 := finrank_span_singleton hu₀
  obtain ⟨K, hK⟩ := L0.exists_isCompl
  have hK3 : Module.finrank ℝ K = 3 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hK
    omega
  let u₀L : L0 := ⟨u₀, Submodule.subset_span (Set.mem_singleton u₀)⟩
  let fL : ℝ →ₗ[ℝ] L0 :=
    { toFun := fun r ↦ ⟨r • u₀, Submodule.smul_mem _ r u₀L.property⟩
      map_add' := fun r s ↦ Subtype.ext (add_smul r s u₀)
      map_smul' := fun r s ↦ Subtype.ext (mul_smul r s u₀) }
  have hfL_bij : Function.Bijective fL := by
    refine ⟨fun r s hrs ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hsub : (r - s) • u₀ = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact congrArg Subtype.val hrs
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu₀)
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨r, rfl⟩
  let eL : L0 ≃ₗ[ℝ] ℝ := (LinearEquiv.ofBijective fL hfL_bij).symm
  have heL_u₀ : eL u₀L = 1 := by
    have hu1 : fL 1 = u₀L := Subtype.ext (one_smul ℝ u₀)
    rw [← hu1]
    exact (LinearEquiv.ofBijective fL hfL_bij).symm_apply_apply 1
  let bK := Module.finBasisOfFinrankEq ℝ K hK3
  let eK : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    bK.equiv (PiLp.basisFun 2 ℝ (Fin 3)) (Equiv.refl (Fin 3))
  let A₀ : E ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    ((Submodule.prodEquivOfIsCompl L0 K hK).symm.trans (eL.prodCongr eK)).toContinuousLinearEquiv
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := A₀.trans prodFin3EquivFin4
  have hAu₀ : A u₀ = EuclideanSpace.single 0 (1 : ℝ) := by
    have hprod : (Submodule.prodEquivOfIsCompl L0 K hK) (u₀L, (0 : K)) = u₀ := by
      simp [u₀L]
    have hA₀ : A₀ u₀ = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := by
      change (eL.prodCongr eK) ((Submodule.prodEquivOfIsCompl L0 K hK).symm u₀) = (1, 0)
      rw [← hprod, LinearEquiv.symm_apply_apply]
      simp [heL_u₀]
    change prodFin3EquivFin4 (A₀ u₀) = EuclideanSpace.single 0 (1 : ℝ)
    rw [hA₀]
    change flowboxPoint 1 0 = EuclideanSpace.single 0 (1 : ℝ)
    ext k
    refine Fin.cases ?_ ?_ k <;> simp
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  let Ψ := Φ.trans (A.toPartialDiffeomorph (n := ∞))
  have hA_src : (A.toPartialDiffeomorph (n := ∞)).source = Set.univ := by
    rw [A.toPartialDiffeomorph_toPartialEquiv]
    rfl
  have hx₀Ψ : x₀ ∈ Ψ.source := by
    change x₀ ∈ (Φ.trans (A.toPartialDiffeomorph (n := ∞))).source
    rw [PartialDiffeomorph.trans_source, hA_src]
    exact ⟨by rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source], trivial⟩
  set z₀ : EuclideanSpace ℝ (Fin 4) := Ψ x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ψ.open_target z₀ (Ψ.map_source hx₀Ψ)
  let δ : ℝ := r / 5
  have hδ : 0 < δ := by positivity
  let a : Fin 4 → ℝ := fun i ↦ z₀ i - δ
  let b : Fin 4 → ℝ := fun i ↦ z₀ i + δ
  have hab : ∀ i : Fin 4, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hc₀ : z₀ 0 ∈ Set.Ioo (a 0) (b 0) := by dsimp [a, b]; constructor <;> linarith
  have hcube_sub : {z : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, z i ∈ Set.Ioo (a i) (b i)} ⊆
      Ψ.target := by
    intro z hz
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsum : z - z₀ = ∑ i : Fin 4, (z i - z₀ i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    rw [hsum]
    have hle1 : ‖∑ i : Fin 4, (z i - z₀ i) • EuclideanSpace.single i (1 : ℝ)‖ ≤
        ∑ i : Fin 4, ‖(z i - z₀ i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    have hterm : ∀ i : Fin 4, ‖(z i - z₀ i) • EuclideanSpace.single i (1 : ℝ)‖ ≤ δ := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_le]
      have hzi := hz i
      dsimp [a, b] at hzi
      constructor <;> linarith [hzi.1, hzi.2]
    have hle2 : ∑ i : Fin 4, ‖(z i - z₀ i) • EuclideanSpace.single i (1 : ℝ)‖ ≤
        ∑ _i : Fin 4, δ := Finset.sum_le_sum fun i _ ↦ hterm i
    have hsum_δ : (∑ _i : Fin 4, δ) = 4 * δ := by simp
    dsimp [δ] at hle2 hsum_δ
    linarith
  have hcube_open : IsOpen {z : EuclideanSpace ℝ (Fin 4) | ∀ i, z i ∈ Set.Ioo (a i) (b i)} := by
    have heq : {z : EuclideanSpace ℝ (Fin 4) | ∀ i, z i ∈ Set.Ioo (a i) (b i)} =
        ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (a i) (b i) := by
      ext z
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  let W : Opens M :=
    ⟨Ψ.source ∩ Ψ ⁻¹' {z | ∀ i : Fin 4, z i ∈ Set.Ioo (a i) (b i)},
      Ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hcube_open⟩
  have hx₀W : x₀ ∈ W := by
    refine ⟨hx₀Ψ, fun i ↦ ?_⟩
    dsimp [a, b, z₀]
    constructor <;> linarith
  have hmf : ∀ x : W,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Ψ x.val (X x.val) =
        EuclideanSpace.single 0 (1 : ℝ) := by
    intro x
    have hxΦ : x.val ∈ Φ.source := by
      have hx' : x.val ∈ (Φ.trans (A.toPartialDiffeomorph (n := ∞))).source := x.property.1
      rw [PartialDiffeomorph.trans_source] at hx'
      exact hx'.1
    have hxe : x.val ∈ e.source := by
      rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source] at hxΦ
    have hΦd : MDifferentiableAt I 𝓘(ℝ, E) Φ x.val :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).mdifferentiableAt (by simp)
    have hAd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A (Φ x.val) :=
      A.differentiableAt.mdifferentiableAt
    have hA_coe : (A.toPartialDiffeomorph (n := ∞) : E → EuclideanSpace ℝ (Fin 4)) = A := by
      rw [A.toPartialDiffeomorph_toPartialEquiv]
      rfl
    have hΨ_coe : (Ψ : M → EuclideanSpace ℝ (Fin 4)) = A ∘ Φ := by
      change ⇑(Φ.trans (A.toPartialDiffeomorph (n := ∞))) = A ∘ Φ
      rw [PartialDiffeomorph.coe_trans, hA_coe]
    rw [hΨ_coe, mfderiv_comp x.val hAd hΦd, ContinuousLinearMap.comp_apply, A.mfderiv_eq]
    have hΦ_eq : (Φ : M → E) = I ∘ e :=
      e.coe_toPartialDiffeomorphOfMemMaximalAtlas he
    rw [hΦ_eq, hderiv_e x.val hxe]
    exact hAu₀
  exact ⟨⟨W, Ψ, inter_subset_left, a, b, hab, z₀ 0, hc₀, rfl, hcube_sub, hmf⟩, hx₀W, rfl⟩

end Existence

end Lorentzian
