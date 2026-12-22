module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Parametric Manifold Velocity Fields and Differential Commutation

Smoothness of parameter-velocity fields and commutation of parameter differentiation with the
manifold differential `mfderiv` for smooth $1$-parameter families $X : \mathbb{R} \to M \to V$ on
boundaryless smooth manifolds $M$ taking values in a real normed or inner product space $V$:

1. **Parameter-velocity fields**: `Manifold.paramVelocity` defines the pointwise parameter
   derivative $\partial_r X(r_0, p)$ at $r_0 \in \mathbb{R}$, together with `_def`, `@[simp]`
   evaluation, and scalar-multiplication lemmas (`Manifold.paramVelocity_const_smul`,
   `Manifold.paramVelocity_const_smul_apply`, `Manifold.contMDiffOn_uncurry_const_smul_iff`).
2. **Smoothness and differential commutation on boundaryless manifolds**: for a family $X$ jointly
   smooth on $U \times M$ with $U \subseteq \mathbb{R}$ open and $r_0 \in U$, reading $X$ in
   extended charts and applying `TauCeti.contDiffAt_deriv_slice_left` and
   `ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt` shows that the velocity field
   `Manifold.paramVelocity X r₀` is $C^\infty$ (`Manifold.contMDiff_paramVelocity`) and that
   $\partial_r (d(X_r)_p v)|_{r = r_0} = d(\partial_r X|_{r = r_0})_p v$
   (`Manifold.hasDerivAt_mfderiv_apply`, `Manifold.deriv_mfderiv_apply`,
   `Manifold.hasDerivAt_mfderiv_apply_of_hasDerivAt`).
3. **Inner-product variation of differentials**: when $V$ is a real inner product space,
   differentiating $\langle d(X_r)_p u, d(\Xi_r)_p w \rangle$ yields the Leibniz identity
   (`Manifold.hasDerivAt_inner_mfderiv`) and the linearized orthogonality / isometric-variation
   identity (`Manifold.inner_mfderiv_paramVelocity_eq_zero_of_forall`), illustrated on a concrete
   nonlinear saddle-bending family $\mathbb{R} \to \mathbb{R}^2 \to \mathbb{R}^3$
   (`Manifold.saddleBending_paramVelocity_and_mfderiv`).

## Main declarations

* `Manifold.paramVelocity`, `Manifold.paramVelocity_def`, `Manifold.paramVelocity_apply`,
  `Manifold.paramVelocity_const_smul`, `Manifold.paramVelocity_const_smul_apply`.
* `Manifold.contMDiffOn_uncurry_const_smul_iff`, `Manifold.contMDiffAt_uncurry_of_mem`,
  `Manifold.contMDiff_slice_of_contMDiffOn_uncurry`, `Manifold.hasDerivAt_paramVelocity`.
* `Manifold.contMDiff_paramVelocity`, `Manifold.hasDerivAt_mfderiv_apply`,
  `Manifold.deriv_mfderiv_apply`, `Manifold.hasDerivAt_mfderiv_apply_of_hasDerivAt`.
* `Manifold.hasDerivAt_inner_mfderiv`,
  `Manifold.inner_mfderiv_paramVelocity_eq_zero_of_forall`.
* `Manifold.saddleBending_paramVelocity_and_mfderiv`.

## References

* Victor Alexandrov, *A note on the first-order flexes of smooth surfaces which are tangent to
  the set of all nonrigid surfaces*, arXiv:2109.03503 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace Manifold

section Velocity

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The parameter-velocity field $\partial_r X(r_0, \cdot) : M \to V$ of a $1$-parameter family
$X : \mathbb{R} \to M \to V$ at $r_0 \in \mathbb{R}$. If $r \mapsto X(r, p)$ is not differentiable
at $r_0$, this takes Mathlib's junk value $0$. -/
noncomputable def paramVelocity (X : ℝ → M → V) (r₀ : ℝ) (p : M) : V :=
  _root_.deriv (fun r ↦ X r p) r₀

/-- Function-level unfolding formula for `Manifold.paramVelocity`. -/
theorem paramVelocity_def (X : ℝ → M → V) (r₀ : ℝ) :
    paramVelocity X r₀ = fun p ↦ _root_.deriv (fun r ↦ X r p) r₀ :=
  rfl

@[simp, grind =]
theorem paramVelocity_apply (X : ℝ → M → V) (r₀ : ℝ) (p : M) :
    paramVelocity X r₀ p = _root_.deriv (fun r ↦ X r p) r₀ :=
  rfl

/-- Scaling a $1$-parameter family $X$ by a real constant $c$ scales its parameter-velocity field
by $c$. -/
@[simp]
theorem paramVelocity_const_smul (c : ℝ) (X : ℝ → M → V) (r₀ : ℝ) :
    paramVelocity (fun r p ↦ c • X r p) r₀ = fun p ↦ c • paramVelocity X r₀ p := by
  ext p
  exact deriv_fun_const_smul_field c (fun r ↦ X r p)

/-- Pointwise evaluation of `Manifold.paramVelocity` on a constant-scaled family. -/
theorem paramVelocity_const_smul_apply (c : ℝ) (X : ℝ → M → V) (r₀ : ℝ) (p : M) :
    paramVelocity (fun r p ↦ c • X r p) r₀ p = c • paramVelocity X r₀ p :=
  congr_fun (paramVelocity_const_smul c X r₀) p

end Velocity

section ChartedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scaling a $1$-parameter family $X : \mathbb{R} \to M \to V$ by a nonzero scalar $c \neq 0$
preserves joint $C^\infty$ smoothness on $U \times M$. -/
theorem contMDiffOn_uncurry_const_smul_iff {U : Set ℝ} {X : ℝ → M → V} {c : ℝ} (hc : c ≠ 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      (Function.uncurry fun r p ↦ c • X r p) (U ×ˢ Set.univ) ↔
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (ContinuousLinearMap.lsmul ℝ ℝ c : V →L[ℝ] V).contMDiff.comp_contMDiffOn h⟩
  have hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun q : ℝ × M ↦ c⁻¹ • (c • X q.1 q.2)) (U ×ˢ Set.univ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ c⁻¹ : V →L[ℝ] V).contMDiff.comp_contMDiffOn h
  exact hinv.congr fun q _ ↦ (inv_smul_smul₀ hc (X q.1 q.2)).symm

/-- A family $X : \mathbb{R} \to M \to V$ jointly smooth on $U \times M$ with $U \subseteq
\mathbb{R}$ open is jointly smooth at $(r, p)$ for every $r \in U$ and $p \in M$. -/
theorem contMDiffAt_uncurry_of_mem {U : Set ℝ} (hU : IsOpen U) {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    {r : ℝ} (hr : r ∈ U) (p : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (r, p) :=
  hX.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hr, mem_univ p⟩)

/-- Each fixed-parameter slice $X_r : M \to V$ of a family jointly smooth on $U \times M$ with
$U \subseteq \mathbb{R}$ open is $C^\infty$ on $M$ for $r \in U$. -/
theorem contMDiff_slice_of_contMDiffOn_uncurry {U : Set ℝ} (hU : IsOpen U) {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    {r : ℝ} (hr : r ∈ U) :
    ContMDiff I 𝓘(ℝ, V) ∞ (X r) :=
  fun p ↦ (contMDiffAt_uncurry_of_mem hU hX hr p).curry_right

/-- For $X : \mathbb{R} \to M \to V$ jointly smooth on $U \times M$ with $U$ open and $r_0 \in U$,
each parameter curve $r \mapsto X(r, p)$ has derivative `paramVelocity X r₀ p` at $r_0$. -/
theorem hasDerivAt_paramVelocity {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ} (hr₀ : r₀ ∈ U)
    {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (p : M) :
    HasDerivAt (fun r ↦ X r p) (paramVelocity X r₀ p) r₀ := by
  have hcurve : ContDiffAt ℝ ∞ (fun r ↦ X r p) r₀ :=
    (contMDiffAt_uncurry_of_mem hU hX hr₀ p).curry_left.contDiffAt
  exact (hcurve.differentiableAt (by simp)).hasDerivAt

end ChartedSpace

section MFDerivChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a boundaryless manifold, the differential `mfderiv I 𝓘(ℝ, V) f p` of a map $f : M \to V$
differentiable at $p$ agrees with the Euclidean Fréchet derivative of $f \circ
(\mathrm{extChartAt}\,I\,p)^{-1}$ at $\mathrm{extChartAt}\,I\,p\,p$. -/
private lemma mfderiv_apply_eq_fderiv_comp_extChartAt_symm {f : M → V} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f p) (v : TangentSpace I p) :
    (mfderiv I 𝓘(ℝ, V) f p v : V) =
      fderiv ℝ (fun z ↦ f ((extChartAt I p).symm z)) (extChartAt I p p)
        (tangentSpaceCastModel I p v) := by
  rw [hf.mfderiv, I.range_eq_univ, fderivWithin_univ]
  rfl

end MFDerivChart

section BoundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint Euclidean $C^\infty$ smoothness of a parametric family read in the inverse extended chart
at $p_0 \in M$ around $(r_0, \mathrm{extChartAt}\,I\,p_0\,p_0)$. -/
private lemma contDiffAt_comp_extChartAt_symm {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ} (hr₀ : r₀ ∈ U)
    {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (p₀ : M) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E ↦ X z.1 ((extChartAt I p₀).symm z.2))
      (r₀, extChartAt I p₀ p₀) := by
  let φ := extChartAt I p₀
  have hφ : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ p₀) :=
    (contMDiffOn_extChartAt_symm p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds (mem_extChartAt_target p₀))
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ Prod.fst (r₀, φ p₀) :=
    contDiff_fst.contMDiff.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × E) I ∞ (fun z : ℝ × E ↦ φ.symm z.2) (r₀, φ p₀) :=
    hφ.comp (r₀, φ p₀) contDiff_snd.contMDiff.contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, V) ∞
      (fun z : ℝ × E ↦ Function.uncurry X (z.1, φ.symm z.2)) (r₀, φ p₀) :=
    (contMDiffAt_uncurry_of_mem hU hX hr₀ p₀).comp₂_of_eq hfst hsnd
      (Prod.ext rfl (extChartAt_to_inv p₀))
  exact hcomp.contDiffAt

/-- For a family $X : \mathbb{R} \to M \to V$ jointly $C^\infty$ on $U \times M$ with $U$ open,
$r_0 \in U$, and $M$ boundaryless, the parameter-velocity field `paramVelocity X r₀` is $C^\infty$
on $M$. -/
theorem contMDiff_paramVelocity {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ} (hr₀ : r₀ ∈ U)
    {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ)) :
    ContMDiff I 𝓘(ℝ, V) ∞ (paramVelocity X r₀) := by
  intro p₀
  rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source H p₀), I.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  have hG := contDiffAt_comp_extChartAt_symm hU hr₀ hX p₀
  refine contDiffAt_infty.2 fun n ↦ ?_
  have hGn : ContDiffAt ℝ ((n : ℕ∞ω) + 1)
      (fun z : ℝ × E ↦ X z.1 ((extChartAt I p₀).symm z.2)) (r₀, extChartAt I p₀ p₀) :=
    hG.of_le (by exact_mod_cast le_top (a := (n + 1 : ℕ∞)))
  exact TauCeti.contDiffAt_deriv_slice_left hGn

/-- Commutation of parameter differentiation and the manifold differential `mfderiv`: for $X :
\mathbb{R} \to M \to V$ jointly $C^\infty$ on $U \times M$ with $U$ open, $r_0 \in U$, and $M$
boundaryless, the curve $r \mapsto d(X_r)_p v$ has derivative $d(\partial_r X|_{r = r_0})_p v$ at
$r_0$. -/
theorem hasDerivAt_mfderiv_apply {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ} (hr₀ : r₀ ∈ U)
    {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (p : M) (v : TangentSpace I p) :
    HasDerivAt (fun r ↦ mfderiv I 𝓘(ℝ, V) (X r) p v)
      (mfderiv I 𝓘(ℝ, V) (paramVelocity X r₀) p v) r₀ := by
  let φ := extChartAt I p
  let u₀ : E := φ p
  let w₀ : E := tangentSpaceCastModel I p v
  have hG : ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun z : ℝ × E ↦ X z.1 (φ.symm z.2)) (r₀, u₀) :=
    (contDiffAt_comp_extChartAt_symm hU hr₀ hX p).of_le (by simp)
  have hvel : ∀ᶠ z in 𝓝 u₀,
      HasDerivAt (fun r ↦ X r (φ.symm z)) (paramVelocity X r₀ (φ.symm z)) r₀ :=
    Eventually.of_forall fun z ↦ hasDerivAt_paramVelocity hU hr₀ hX (φ.symm z)
  have hfd : HasDerivAt (fun r ↦ fderiv ℝ (fun z ↦ X r (φ.symm z)) u₀ w₀)
      (fderiv ℝ (fun z ↦ paramVelocity X r₀ (φ.symm z)) u₀ w₀) r₀ := by
    simpa only [ContinuousLinearMap.map_zero, add_zero] using
      (hG.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel).clm_apply
        (hasDerivAt_const r₀ w₀)
  have hvel_mdiff : MDifferentiableAt I 𝓘(ℝ, V) (paramVelocity X r₀) p :=
    (contMDiff_paramVelocity hU hr₀ hX p).mdifferentiableAt (by simp)
  rw [mfderiv_apply_eq_fderiv_comp_extChartAt_symm hvel_mdiff v]
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hr₀] with r hr
  have hXr_mdiff : MDifferentiableAt I 𝓘(ℝ, V) (X r) p :=
    (contMDiff_slice_of_contMDiffOn_uncurry hU hX hr p).mdifferentiableAt (by simp)
  exact mfderiv_apply_eq_fderiv_comp_extChartAt_symm hXr_mdiff v

/-- Derivative form of `Manifold.hasDerivAt_mfderiv_apply`: differentiating $r \mapsto d(X_r)_p v$
at $r_0$ gives $d(\partial_r X|_{r = r_0})_p v$. -/
theorem deriv_mfderiv_apply {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ} (hr₀ : r₀ ∈ U)
    {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (p : M) (v : TangentSpace I p) :
    _root_.deriv (fun r ↦ mfderiv I 𝓘(ℝ, V) (X r) p v) r₀ =
      mfderiv I 𝓘(ℝ, V) (paramVelocity X r₀) p v :=
  (hasDerivAt_mfderiv_apply hU hr₀ hX p v).deriv

/-- Variant of `Manifold.hasDerivAt_mfderiv_apply` given an explicit pointwise velocity witness
$W : M \to V$ satisfying `HasDerivAt (fun r ↦ X r p) (W p) r₀` for all $p \in M$. -/
theorem hasDerivAt_mfderiv_apply_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ}
    (hr₀ : r₀ ∈ U) {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    {W : M → V} (hW : ∀ p : M, HasDerivAt (fun r ↦ X r p) (W p) r₀)
    (p : M) (v : TangentSpace I p) :
    HasDerivAt (fun r ↦ mfderiv I 𝓘(ℝ, V) (X r) p v) (mfderiv I 𝓘(ℝ, V) W p v) r₀ := by
  have hWeq : W = paramVelocity X r₀ := funext fun q ↦ ((hW q).deriv).symm
  rw [hWeq]
  exact hasDerivAt_mfderiv_apply hU hr₀ hX p v

end BoundarylessManifold

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Leibniz rule for the inner product of manifold differentials along two $1$-parameter families
$X, \Xi : \mathbb{R} \to M \to V$ jointly $C^\infty$ on $U \times M$ with $U$ open and
$r_0 \in U$. -/
theorem hasDerivAt_inner_mfderiv {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ} (hr₀ : r₀ ∈ U)
    {X Ξ : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hΞ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry Ξ) (U ×ˢ Set.univ))
    (p : M) (u w : TangentSpace I p) :
    HasDerivAt (fun r ↦ ⟪mfderiv I 𝓘(ℝ, V) (X r) p u, mfderiv I 𝓘(ℝ, V) (Ξ r) p w⟫_ℝ)
      (⟪mfderiv I 𝓘(ℝ, V) (paramVelocity X r₀) p u, mfderiv I 𝓘(ℝ, V) (Ξ r₀) p w⟫_ℝ +
        ⟪mfderiv I 𝓘(ℝ, V) (X r₀) p u, mfderiv I 𝓘(ℝ, V) (paramVelocity Ξ r₀) p w⟫_ℝ) r₀ := by
  have h1 := hasDerivAt_mfderiv_apply hU hr₀ hX p u
  have h2 := hasDerivAt_mfderiv_apply hU hr₀ hΞ p w
  exact (h1.inner ℝ h2).congr_deriv (add_comm _ _)

/-- If $\langle d(X_r)_p u, d(\Xi_r)_p w \rangle = 0$ for all $r \in U$ on an open neighborhood
$U \ni r_0$, then differentiating at $r_0$ yields the linearized orthogonality identity
$\langle d(\partial_r X|_{r = r_0})_p u, d(\Xi_{r_0})_p w \rangle +
\langle d(X_{r_0})_p u, d(\partial_r \Xi|_{r = r_0})_p w \rangle = 0$. -/
theorem inner_mfderiv_paramVelocity_eq_zero_of_forall {U : Set ℝ} (hU : IsOpen U)
    {r₀ : ℝ} (hr₀ : r₀ ∈ U) {X Ξ : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hΞ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry Ξ) (U ×ˢ Set.univ))
    {p : M} {u w : TangentSpace I p}
    (horth : ∀ r ∈ U, ⟪mfderiv I 𝓘(ℝ, V) (X r) p u, mfderiv I 𝓘(ℝ, V) (Ξ r) p w⟫_ℝ = 0) :
    ⟪mfderiv I 𝓘(ℝ, V) (paramVelocity X r₀) p u, mfderiv I 𝓘(ℝ, V) (Ξ r₀) p w⟫_ℝ +
      ⟪mfderiv I 𝓘(ℝ, V) (X r₀) p u, mfderiv I 𝓘(ℝ, V) (paramVelocity Ξ r₀) p w⟫_ℝ = 0 := by
  have hzero : HasDerivAt
      (fun r ↦ ⟪mfderiv I 𝓘(ℝ, V) (X r) p u, mfderiv I 𝓘(ℝ, V) (Ξ r) p w⟫_ℝ) 0 r₀ := by
    refine (hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hr₀] with r hr
    exact horth r hr
  exact (hasDerivAt_inner_mfderiv hU hr₀ hX hΞ p u w).unique hzero

end InnerProductSpace

section Benchmark

/-- Non-degenerate benchmark on $M = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) and
$V = \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`): the nonlinear saddle-bending family
$X_r(x, y) = (x, y, r(x^2 - y^2))$ satisfies joint $C^\infty$ smoothness on
$\mathbb{R} \times \mathbb{R}^2$, has non-zero velocity $(0, 0, 1)$ at $r_0 = 0$, $p = (1, 0)$,
has non-zero commuted differential $\partial_r(d(X_r)_p e_0)|_{r = 0} = (0, 0, 2) \neq 0$, and
satisfies linearized orthogonality along $(e_0, e_1)$. -/
theorem saddleBending_paramVelocity_and_mfderiv :
    let b₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    let b₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
    let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
    let X : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun r q ↦
      q 0 • b₀ + q 1 • b₁ + (r * (q 0 ^ 2 - q 1 ^ 2)) • b₂
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm p
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm
        (EuclideanSpace.single (1 : Fin 2) 1)
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X) (Set.univ ×ˢ Set.univ) ∧
      paramVelocity X 0 p = b₂ ∧
      paramVelocity X 0 p ≠ 0 ∧
      _root_.deriv
          (fun r ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p e₀) 0 = (2 : ℝ) • b₂ ∧
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (paramVelocity X 0) p e₀ : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (paramVelocity X 0) p e₀,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (X 0) p e₁⟫_ℝ +
        ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (X 0) p e₀,
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (paramVelocity X 0) p e₁⟫_ℝ = 0 := by
  intro b₀ b₁ b₂ X p e₀ e₁
  have hX_cd : ContDiff ℝ ∞ (Function.uncurry X) := by
    have hq0 : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hq1 : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    exact ((hq0.smul contDiff_const).add (hq1.smul contDiff_const)).add
      ((contDiff_fst.mul ((hq0.pow 2).sub (hq1.pow 2))).smul contDiff_const)
  have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X) (Set.univ ×ˢ Set.univ) := by
    have hid : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (@id (ℝ × EuclideanSpace ℝ (Fin 2))) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (hX_cd.contMDiff.comp hid).contMDiffOn
  have hvel_eq : paramVelocity X 0 = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (q 0 ^ 2 - q 1 ^ 2) • b₂ := by
    ext q
    have hd : HasDerivAt (fun r : ℝ ↦ X r q) ((q 0 ^ 2 - q 1 ^ 2) • b₂) 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (r * (q 0 ^ 2 - q 1 ^ 2)) • b₂)
          ((1 * (q 0 ^ 2 - q 1 ^ 2)) • b₂) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (q 0 ^ 2 - q 1 ^ 2)).smul_const b₂
      simpa only [one_mul, zero_add] using
        (hasDerivAt_const (0 : ℝ) (q 0 • b₀ + q 1 • b₁)).fun_add hlin
    rw [paramVelocity_apply, hd.deriv]
  have hp0 : p 0 = 1 := by simp [p]
  have hp1 : p 1 = 0 := by simp [p]
  have hvel_p : paramVelocity X 0 p = b₂ := by
    rw [congr_fun hvel_eq p, hp0, hp1]
    norm_num
  have hb2_ne : b₂ ≠ 0 := by
    intro h0
    have h2 : b₂ 2 = 0 := by rw [h0]; rfl
    simp [b₂] at h2
  have hvel_ne : paramVelocity X 0 p ≠ 0 := hvel_p ▸ hb2_ne
  have hproj0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hproj1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsub : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 - q 1 ^ 2)
      ((2 • p 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (2 • p 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (hproj0.pow 2).fun_sub (hproj1.pow 2)
  have hmfd_vel : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (paramVelocity X 0) p e₀ : EuclideanSpace ℝ (Fin 3)) = (2 : ℝ) • b₂ := by
    have hdiff_vel : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (paramVelocity X 0) p :=
      (contMDiff_paramVelocity isOpen_univ (mem_univ (0 : ℝ)) hX p).mdifferentiableAt (by simp)
    rw [mfderiv_apply_eq_fderiv_comp_extChartAt_symm hdiff_vel e₀]
    change fderiv ℝ (paramVelocity X 0) p p = (2 : ℝ) • b₂
    rw [hvel_eq, (hsub.smul_const b₂).fderiv]
    simp [p]
  have hderiv_mfd : _root_.deriv
      (fun r ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p e₀) 0 = (2 : ℝ) • b₂ := by
    rw [deriv_mfderiv_apply isOpen_univ (mem_univ (0 : ℝ)) hX p e₀]
    exact hmfd_vel
  have hmfd_ne : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (paramVelocity X 0) p e₀ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [hmfd_vel]
    exact smul_ne_zero two_ne_zero hb2_ne
  have horth : ∀ r ∈ (Set.univ : Set ℝ),
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p e₀,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p e₁⟫_ℝ =
        0 := by
    intro r hr
    have hXr_mdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p :=
      (contMDiff_slice_of_contMDiffOn_uncurry isOpen_univ hX hr p).mdifferentiableAt (by simp)
    have hXr_fd : HasFDerivAt (X r)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₀ +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight b₁ +
          (r • ((2 • p 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
            (2 • p 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight b₂) p :=
      ((hproj0.smul_const b₀).add (hproj1.smul_const b₁)).add
        ((hsub.const_mul r).smul_const b₂)
    have he₀_val : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (X r) p e₀ : EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (X r) p p :=
      mfderiv_apply_eq_fderiv_comp_extChartAt_symm hXr_mdiff e₀
    have he₁_val : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (X r) p e₁ : EuclideanSpace ℝ (Fin 3)) =
        fderiv ℝ (X r) p (EuclideanSpace.single (1 : Fin 2) 1) :=
      mfderiv_apply_eq_fderiv_comp_extChartAt_symm hXr_mdiff e₁
    change @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p e₀)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p e₁) = 0
    rw [he₀_val, he₁_val, hXr_fd.fderiv, PiLp.inner_apply]
    simp [b₀, b₁, b₂, p]
  exact ⟨hX, hvel_p, hvel_ne, hderiv_mfd, hmfd_ne,
    inner_mfderiv_paramVelocity_eq_zero_of_forall isOpen_univ (mem_univ (0 : ℝ)) hX hX horth⟩

end Benchmark

end Manifold
