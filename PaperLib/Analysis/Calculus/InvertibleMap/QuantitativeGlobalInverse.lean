/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Calculus.GlobalInverse.Basic
import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.SeparatedMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Invariance of Domain Ball Inverse and Hadamard's Global Inverse Function Theorem

Develops quantitative local inversion on closed balls via Brouwer's invariance of domain and
provides the real Banach-space Hadamard global inverse interface delegated to
`PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy`:

1. **Compact-domain interior and frontier preservation**: for a continuous injective map
   $f : E \to F$ on a compact subset $K \subseteq E$ between finite-dimensional real normed spaces
   of equal dimension, $f(\mathrm{int}(K)) \subseteq \mathrm{int}(f(K))$
   (`PaperLib.Analysis.interior_image_subset_image_interior`) and
   $\partial(f(K)) \subseteq f(\partial K)$
   (`PaperLib.Analysis.frontier_image_subset_image_frontier`).
2. **Quantitative closed-ball local inverse theorem**: if $f : E \to F$ is continuous and
   $m$-coercive ($\|f(x) - f(y)\| \ge m \|x - y\|$, $m > 0$) on $\overline{B}(z, r)$ ($r > 0$),
   then $\overline{B}(f(z), r m) \subseteq f(\overline{B}(z, r))$
   (`PaperLib.Analysis.closedBall_subset_image_closedBall`), admitting an explicit
   $m^{-1}$-Lipschitz local inverse `PaperLib.Analysis.closedBallLocalInverse` on
   $\overline{B}(f(z), r m)$.
3. **Hadamard's global inverse function theorem (delegated to `GlobalInverse.HadamardLevy`)**:
   for a $C^n$ map ($1 \le n$) between real Banach spaces whose Fréchet derivative $Df(x)$ is
   everywhere a continuous linear isomorphism with uniformly bounded inverse
   $\|(Df(x))^{-1}\| \le C$, `isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le`
   yields the global homeomorphism `PaperLib.Analysis.hadamardHomeomorph` whose inverse is $C^n$,
   $C$-Lipschitz, and satisfies $D(f^{-1})(y) = (Df(f^{-1}(y)))^{-1}$, along with unique
   straight-segment path lifting (`PaperLib.Analysis.exists_segmentLift`,
   `PaperLib.Analysis.eqOn_segmentLift`), surjectivity
   (`PaperLib.Analysis.surjective_of_norm_fderiv_symm_le`), and global injectivity
   (`PaperLib.Analysis.injective_of_norm_fderiv_symm_le`).
4. **Non-degenerate positive and sharpness witnesses**: the nonlinear smooth planar shear map
   $f(x, y) = (x + \frac{1}{2}\sin y, y)$ on `EuclideanSpace ℝ (Fin 2)` and the real exponential
   $\exp : \mathbb{R} \to \mathbb{R}$ exhibiting necessity of the uniform inverse-derivative bound.

## Main declarations

* `PaperLib.Analysis.interior_image_subset_image_interior`,
  `PaperLib.Analysis.frontier_image_subset_image_frontier`
* `PaperLib.Analysis.closedBall_subset_image_closedBall`,
  `PaperLib.Analysis.closedBallLocalInverse`, `PaperLib.Analysis.closedBallLocalInverse_def`,
  `PaperLib.Analysis.closedBallLocalInverse_mem`,
  `PaperLib.Analysis.apply_closedBallLocalInverse`,
  `PaperLib.Analysis.closedBallLocalInverse_apply`,
  `PaperLib.Analysis.norm_closedBallLocalInverse_sub_le`,
  `PaperLib.Analysis.lipschitzOnWith_closedBallLocalInverse`,
  `PaperLib.Analysis.exists_closedBall_localInverse`
* `PaperLib.Analysis.exists_segmentLift`, `PaperLib.Analysis.eqOn_segmentLift`,
  `PaperLib.Analysis.existsUnique_segmentLift_Icc`,
  `PaperLib.Analysis.surjective_of_norm_fderiv_symm_le`,
  `PaperLib.Analysis.injective_of_norm_fderiv_symm_le`, `PaperLib.Analysis.hadamardHomeomorph`,
  `PaperLib.Analysis.coe_hadamardHomeomorph`, `PaperLib.Analysis.hadamardHomeomorph_apply`,
  `PaperLib.Analysis.apply_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.hadamardHomeomorph_symm_apply`,
  `PaperLib.Analysis.hasFDerivAt_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.contDiff_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.norm_hadamardHomeomorph_symm_sub_le`,
  `PaperLib.Analysis.lipschitzWith_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.exists_global_diffeomorph_of_fderiv_equiv`
* `PaperLib.Analysis.planarShearMap`, `PaperLib.Analysis.planarShearMap_apply`,
  `PaperLib.Analysis.planarShearDeriv`, `PaperLib.Analysis.planarShearDeriv_apply`,
  `PaperLib.Analysis.planarShearDeriv_symm_apply`, `PaperLib.Analysis.fderiv_planarShearMap`,
  `PaperLib.Analysis.planarShearMap_not_continuousLinearMap`

## References

* Jianxing Du, Xifeng Su, *Anti-integrable limits for generalized Frenkel-Kontorova models on
  almost-periodic media*, arXiv:2501.12142 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

namespace PaperLib.Analysis

private lemma dite_mem_eq {α : Sort*} {P : Prop} [Decidable P] (h : P) (f : P → α) (b : α) :
    (if hp : P then f hp else b) = f h := by
  split_ifs
  rfl

private lemma classical_dite_eq {α : Sort*} {P : Prop} (h : P) (f : P → α) (b : α) :
    @dite α P (Classical.propDecidable P) f (fun _ ↦ b) = f h := by
  by_cases hp : P
  · simp [hp]
  · exact absurd h hp

/-! ### Compact-Domain Interior and Frontier Preservation -/

section CompactInteriorFrontier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- If $f : E \to F$ is continuous and injective on a subset $K \subseteq E$ between
finite-dimensional real normed spaces of equal dimension, then $f$ maps the interior of $K$ into
the interior of $f(K)$. -/
theorem interior_image_subset_image_interior
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {K : Set E} {f : E → F}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) :
    f '' interior K ⊆ interior (f '' K) :=
  interior_maximal (image_mono interior_subset)
    (isOpen_interior.image_of_continuousOn_of_injOn
      (hf.mono interior_subset) (hinj.mono interior_subset) hEF)

/-- If $f : E \to F$ is continuous and injective on a compact subset $K \subseteq E$ between
finite-dimensional real normed spaces of equal dimension, then the topological frontier of $f(K)$
is contained in the image of the topological frontier of $K$. -/
theorem frontier_image_subset_image_frontier
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContinuousOn f K) (hinj : Set.InjOn f K) :
    frontier (f '' K) ⊆ f '' frontier K := by
  intro y hy
  have hclosed_img : IsClosed (f '' K) := (hK.image_of_continuousOn hf).isClosed
  rw [frontier, hclosed_img.closure_eq, Set.mem_sdiff] at hy
  obtain ⟨⟨x, hxK, rfl⟩, hy_nint⟩ := hy
  refine ⟨x, ⟨subset_closure hxK, fun hx_int ↦ ?_⟩, rfl⟩
  exact hy_nint (interior_image_subset_image_interior hEF hf hinj ⟨x, hx_int, rfl⟩)

end CompactInteriorFrontier

/-! ### Quantitative Closed-Ball Local Inverse Theorem -/

section ClosedBallLocalInverse

private lemma injOn_of_coercive {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {z : E} {r m : ℝ} (hm : 0 < m) {f : E → F}
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    Set.InjOn f (closedBall z r) := by
  intro x hx y hy hxy
  have hle : m * ‖x - y‖ ≤ 0 := by
    have h := hlip x hx y hy
    rwa [hxy, sub_self, norm_zero] at h
  have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Quantitative closed-ball image inclusion**: if $f : E \to F$ between finite-dimensional real
normed spaces of equal dimension is continuous on $\overline{B}(z, r)$ ($r > 0$) and satisfies
$m \|x - y\| \le \|f(x) - f(y)\|$ ($m > 0$) on $\overline{B}(z, r)$, then
$\overline{B}(f(z), r m) \subseteq f(\overline{B}(z, r))$. -/
theorem closedBall_subset_image_closedBall
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    closedBall (f z) (r * m) ⊆ f '' closedBall z r := by
  by_cases hF0 : Module.finrank ℝ F = 0
  · have hsub : Subsingleton F := Module.finrank_zero_iff.mp hF0
    intro y _
    exact ⟨z, mem_closedBall_self hr.le, Subsingleton.elim (f z) y⟩
  have hK : IsCompact (closedBall z r) := isCompact_closedBall z r
  have hinj : Set.InjOn f (closedBall z r) := injOn_of_coercive hm hlip
  have hrm_pos : 0 < r * m := mul_pos hr hm
  have hdisj : Disjoint (ball (f z) (r * m)) (frontier (f '' closedBall z r)) := by
    rw [disjoint_left]
    intro y hy_ball hy_fr
    obtain ⟨x, hx_fr, rfl⟩ := frontier_image_subset_image_frontier hEF hK hf hinj hy_fr
    have hx_sph : x ∈ sphere z r := frontier_closedBall_subset_sphere hx_fr
    have hx_cb : x ∈ closedBall z r := sphere_subset_closedBall hx_sph
    have hz_cb : z ∈ closedBall z r := mem_closedBall_self hr.le
    have hdist : r * m ≤ ‖f x - f z‖ := by
      calc r * m = m * ‖x - z‖ := by rw [mul_comm, ← dist_eq_norm, mem_sphere.mp hx_sph]
        _ ≤ ‖f x - f z‖ := hlip x hx_cb z hz_cb
    have hy_lt : ‖f x - f z‖ < r * m := by simpa [dist_eq_norm] using mem_ball.mp hy_ball
    exact lt_irrefl _ (hdist.trans_lt hy_lt)
  have hball_sub : ball (f z) (r * m) ⊆ f '' closedBall z r := by
    have hpre : IsPreconnected (ball (f z) (r * m)) := (convex_ball (f z) (r * m)).isPreconnected
    have hsub_union :
        ball (f z) (r * m) ⊆ interior (f '' closedBall z r) ∪ (closure (f '' closedBall z r))ᶜ := by
      intro y hy
      by_cases hy_cl : y ∈ closure (f '' closedBall z r)
      · left
        by_contra hy_int
        exact disjoint_left.mp hdisj hy ⟨hy_cl, hy_int⟩
      · exact Or.inr hy_cl
    have hdisj_uv : Disjoint (interior (f '' closedBall z r)) (closure (f '' closedBall z r))ᶜ :=
      disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
    have hne : (ball (f z) (r * m) ∩ interior (f '' closedBall z r)).Nonempty := by
      refine ⟨f z, mem_ball_self hrm_pos, ?_⟩
      have hz_int : z ∈ interior (closedBall z r) :=
        interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)
      exact interior_image_subset_image_interior hEF hf hinj ⟨z, hz_int, rfl⟩
    exact (hpre.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      hdisj_uv hsub_union hne).trans interior_subset
  rw [← closure_ball (f z) hrm_pos.ne']
  exact closure_minimal hball_sub (hK.image_of_continuousOn hf).isClosed

/-- Local inverse of a coercive continuous map $f : E \to F$ on $\overline{B}(f(z), r m)$,
returning a preimage in $\overline{B}(z, r)$ for points in $\overline{B}(f(z), r m)$ and
defaulting to $z$ outside. -/
noncomputable def closedBallLocalInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    F → E :=
  fun y ↦
    @dite E (y ∈ closedBall (f z) (r * m)) (Classical.propDecidable _)
      (fun hy ↦ (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose)
      (fun _ ↦ z)

/-- Definitional unfolding of `PaperLib.Analysis.closedBallLocalInverse`. -/
theorem closedBallLocalInverse_def
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    closedBallLocalInverse hEF hr hm hf hlip =
      fun y ↦
        @dite E (y ∈ closedBall (f z) (r * m)) (Classical.propDecidable _)
          (fun hy ↦ (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose)
          (fun _ ↦ z) := by
  rfl

/-- Points in $\overline{B}(f(z), r m)$ are mapped into $\overline{B}(z, r)$ by
`PaperLib.Analysis.closedBallLocalInverse`. -/
theorem closedBallLocalInverse_mem
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {y : F} (hy : y ∈ closedBall (f z) (r * m)) :
    closedBallLocalInverse hEF hr hm hf hlip y ∈ closedBall z r := by
  rw [closedBallLocalInverse_def]
  dsimp only
  rw [classical_dite_eq hy]
  exact (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose_spec.1

/-- `PaperLib.Analysis.closedBallLocalInverse` is a right inverse to $f$ on
$\overline{B}(f(z), r m)$. -/
theorem apply_closedBallLocalInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {y : F} (hy : y ∈ closedBall (f z) (r * m)) :
    f (closedBallLocalInverse hEF hr hm hf hlip y) = y := by
  rw [closedBallLocalInverse_def]
  dsimp only
  rw [classical_dite_eq hy]
  exact (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose_spec.2

/-- `PaperLib.Analysis.closedBallLocalInverse` is a left inverse to $f$ for points
$x \in \overline{B}(z, r)$ whose image lies in $\overline{B}(f(z), r m)$. -/
@[simp]
theorem closedBallLocalInverse_apply
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {x : E} (hx : x ∈ closedBall z r) (hfx : f x ∈ closedBall (f z) (r * m)) :
    closedBallLocalInverse hEF hr hm hf hlip (f x) = x :=
  injOn_of_coercive hm hlip (closedBallLocalInverse_mem hEF hr hm hf hlip hfx) hx
    (apply_closedBallLocalInverse hEF hr hm hf hlip hfx)

/-- `PaperLib.Analysis.closedBallLocalInverse` is $m^{-1}$-Lipschitz on
$\overline{B}(f(z), r m)$. -/
theorem norm_closedBallLocalInverse_sub_le
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {y₁ y₂ : F} (hy₁ : y₁ ∈ closedBall (f z) (r * m)) (hy₂ : y₂ ∈ closedBall (f z) (r * m)) :
    ‖closedBallLocalInverse hEF hr hm hf hlip y₁ -
        closedBallLocalInverse hEF hr hm hf hlip y₂‖ ≤ m⁻¹ * ‖y₁ - y₂‖ := by
  have hx₁ := closedBallLocalInverse_mem hEF hr hm hf hlip hy₁
  have hx₂ := closedBallLocalInverse_mem hEF hr hm hf hlip hy₂
  have hcoerc := hlip _ hx₁ _ hx₂
  rw [apply_closedBallLocalInverse hEF hr hm hf hlip hy₁,
    apply_closedBallLocalInverse hEF hr hm hf hlip hy₂] at hcoerc
  calc ‖closedBallLocalInverse hEF hr hm hf hlip y₁ -
          closedBallLocalInverse hEF hr hm hf hlip y₂‖
      = m⁻¹ * (m * ‖closedBallLocalInverse hEF hr hm hf hlip y₁ -
          closedBallLocalInverse hEF hr hm hf hlip y₂‖) :=
        (inv_mul_cancel_left₀ hm.ne' _).symm
    _ ≤ m⁻¹ * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hm.le)

/-- `LipschitzOnWith` form of the inverse Lipschitz estimate for
`PaperLib.Analysis.closedBallLocalInverse` on $\overline{B}(f(z), r m)$. -/
theorem lipschitzOnWith_closedBallLocalInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    LipschitzOnWith m⁻¹.toNNReal
      (closedBallLocalInverse hEF hr hm hf hlip) (closedBall (f z) (r * m)) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  simp only [Real.coe_toNNReal m⁻¹ (inv_nonneg.mpr hm.le)]
  intro y₁ hy₁ y₂ hy₂
  exact norm_closedBallLocalInverse_sub_le hEF hr hm hf hlip hy₁ hy₂

/-- Existential form of the quantitative closed-ball local inverse theorem bundling the local
inverse map $g : F \to E$ together with range containment, right- and left-inverse identities,
and the $m^{-1}$-Lipschitz estimate on $\overline{B}(f(z), r m)$. -/
theorem exists_closedBall_localInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    ∃ g : F → E,
      (∀ y ∈ closedBall (f z) (r * m), g y ∈ closedBall z r) ∧
      (∀ y ∈ closedBall (f z) (r * m), f (g y) = y) ∧
      (∀ x ∈ closedBall z r, f x ∈ closedBall (f z) (r * m) → g (f x) = x) ∧
      (∀ y₁ ∈ closedBall (f z) (r * m), ∀ y₂ ∈ closedBall (f z) (r * m),
        ‖g y₁ - g y₂‖ ≤ m⁻¹ * ‖y₁ - y₂‖) :=
  ⟨closedBallLocalInverse hEF hr hm hf hlip,
    fun _ hy ↦ closedBallLocalInverse_mem hEF hr hm hf hlip hy,
    fun _ hy ↦ apply_closedBallLocalInverse hEF hr hm hf hlip hy,
    fun _ hx hfx ↦ closedBallLocalInverse_apply hEF hr hm hf hlip hx hfx,
    fun _ hy₁ _ hy₂ ↦ norm_closedBallLocalInverse_sub_le hEF hr hm hf hlip hy₁ hy₂⟩

end ClosedBallLocalInverse

/-! ### Hadamard's Global Inverse Function Theorem -/

section HadamardGlobalInverse

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniqueness of continuous path lifts along a $C^n$ map ($1 \le n$) with everywhere-invertible
Fréchet derivative on any closed interval $[a, b]$. -/
theorem eqOn_segmentLift
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (h0 : γ₁ t₀ = γ₂ t₀) (heq : ∀ t ∈ Icc a b, f (γ₁ t) = f (γ₂ t)) :
    Set.EqOn γ₁ γ₂ (Icc a b) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hloc : IsLocalHomeomorph f := fun x ↦ by
    have hs : HasStrictFDerivAt f (df x : E →L[ℝ] F) x :=
      (hf.contDiffAt (x := x)).hasStrictFDerivAt
        ((hf.differentiable hn0 x).hasFDerivAt.congr_fderiv (hdf x).symm) hn0
    exact ⟨hs.toOpenPartialHomeomorph f, hs.mem_toOpenPartialHomeomorph_source, rfl⟩
  exact (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hloc.isLocallyInjective
    (convex_Icc a b).isPreconnected hγ₁ hγ₂ heq ht₀ h0

/-- **Hadamard's global inverse function theorem (bundled homeomorphism)**: if $E$ and $F$ are
real Banach spaces and $f : E \to F$ is of class $C^n$ ($1 \le n$) with everywhere-invertible
Fréchet derivative $Df(x) = df(x)$ satisfying $\|(df(x))^{-1}\| \le C$, then $f$ is a global
homeomorphism `E ≃ₜ F`. -/
noncomputable def hadamardHomeomorph
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    E ≃ₜ F :=
  let _ := hC
  (isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le
    hn hf hdf hinv).1.toContDiffDiffeomorph.toHomeomorph

/-- Coercion of `PaperLib.Analysis.hadamardHomeomorph` to a function recovers $f$. -/
theorem coe_hadamardHomeomorph
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    (hadamardHomeomorph hn hf hdf hC hinv : E → F) = f := by
  rfl

/-- Pointwise evaluation of `PaperLib.Analysis.hadamardHomeomorph` recovers $f(x)$. -/
@[simp, grind =]
theorem hadamardHomeomorph_apply
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (x : E) :
    hadamardHomeomorph hn hf hdf hC hinv x = f x := by
  rfl

/-- Right-inverse identity for `PaperLib.Analysis.hadamardHomeomorph`. -/
theorem apply_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y : F) :
    f ((hadamardHomeomorph hn hf hdf hC hinv).symm y) = y :=
  (hadamardHomeomorph hn hf hdf hC hinv).apply_symm_apply y

/-- Left-inverse identity for `PaperLib.Analysis.hadamardHomeomorph`. -/
@[simp]
theorem hadamardHomeomorph_symm_apply
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (x : E) :
    (hadamardHomeomorph hn hf hdf hC hinv).symm (f x) = x :=
  (hadamardHomeomorph hn hf hdf hC hinv).symm_apply_apply x

/-- Surjectivity part of Hadamard's global inverse function theorem: under the uniform
inverse-derivative bound $\|(Df(x))^{-1}\| \le C$, $f : E \to F$ is surjective. -/
theorem surjective_of_norm_fderiv_symm_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    Function.Surjective f := by
  let _ := hC
  exact (isContDiffDiffeomorph_of_norm_fderiv_symm_le hn hf hdf hinv).surjective

/-- Global injectivity part of Hadamard's global inverse function theorem via straight-line
homotopy lifting and compactness of $[0, 1]$. -/
theorem injective_of_norm_fderiv_symm_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    Function.Injective f := by
  let _ := hC
  exact (isContDiffDiffeomorph_of_norm_fderiv_symm_le hn hf hdf hinv).injective

/-- Fréchet derivative of the inverse of `PaperLib.Analysis.hadamardHomeomorph`: at every
$y \in F$, $D(e^{-1})(y) = (df(e^{-1}(y)))^{-1}$. -/
theorem hasFDerivAt_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y : F) :
    HasFDerivAt (hadamardHomeomorph hn hf hdf hC hinv).symm
      ((df ((hadamardHomeomorph hn hf hdf hC hinv).symm y)).symm : F →L[ℝ] E) y := by
  let _ := hC
  let eD := (isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le
    hn hf hdf hinv).1.toContDiffDiffeomorph
  let x := eD.symm y
  have hdiff : DifferentiableAt ℝ eD.symm y :=
    (eD.contDiff_symm.differentiable (zero_lt_one.trans_le hn).ne') y
  have hcomp : (fderiv ℝ eD.symm y).comp (df x : E →L[ℝ] F) = ContinuousLinearMap.id ℝ E := by
    have h := eD.fderiv_symm_comp_fderiv hn x
    simpa [eD, x, hdf x] using h
  have hsymm_eq : fderiv ℝ eD.symm y = ((df x).symm : F →L[ℝ] E) := by
    ext w
    simpa using DFunLike.congr_fun hcomp ((df x).symm w)
  exact hsymm_eq ▸ hdiff.hasFDerivAt

/-- Higher regularity of the inverse of `PaperLib.Analysis.hadamardHomeomorph`: if $f$ is of
class $C^n$ ($1 \le n$), then $e^{-1}$ is of class $C^n$. -/
theorem contDiff_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    ContDiff ℝ n (hadamardHomeomorph hn hf hdf hC hinv).symm :=
  let _ := hC
  (isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le
    hn hf hdf hinv).1.toContDiffDiffeomorph.contDiff_symm

/-- Global $C$-Lipschitz inequality for the inverse of `PaperLib.Analysis.hadamardHomeomorph`. -/
theorem norm_hadamardHomeomorph_symm_sub_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y₁ y₂ : F) :
    ‖(hadamardHomeomorph hn hf hdf hC hinv).symm y₁ -
        (hadamardHomeomorph hn hf hdf hC hinv).symm y₂‖ ≤ C * ‖y₁ - y₂‖ := by
  have hbound := (isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le
    hn hf hdf hinv).2 ((hadamardHomeomorph hn hf hdf hC hinv).symm y₁)
    ((hadamardHomeomorph hn hf hdf hC hinv).symm y₂)
  rwa [apply_hadamardHomeomorph_symm hn hf hdf hC hinv y₁,
    apply_hadamardHomeomorph_symm hn hf hdf hC hinv y₂] at hbound

/-- `LipschitzWith` formulation of the global $C$-Lipschitz property for the inverse of
`PaperLib.Analysis.hadamardHomeomorph`. -/
theorem lipschitzWith_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    LipschitzWith C.toNNReal (hadamardHomeomorph hn hf hdf hC hinv).symm := by
  rw [lipschitzWith_iff_norm_sub_le]
  simp only [Real.coe_toNNReal C hC.le]
  exact norm_hadamardHomeomorph_symm_sub_le hn hf hdf hC hinv

/-- **Straight-segment path lifting**: under the hypotheses of Hadamard's global inverse function
theorem, for any initial point $x_0 \in E$ and target $y_1 \in F$, there exists a continuous path
$\gamma : \mathbb{R} \to E$ on $[0, 1]$ with $\gamma(0) = x_0$,
$f(\gamma(t)) = (1 - t) f(x_0) + t y_1$ for all $t \in [0, 1]$, and
$\|\gamma(t) - \gamma(s)\| \le C \|y_1 - f(x_0)\| |t - s|$ for all $s, t \in [0, 1]$. -/
theorem exists_segmentLift
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C)
    (x₀ : E) (y₁ : F) :
    ∃ γ : ℝ → E,
      ContinuousOn γ (Icc (0 : ℝ) 1) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = (1 - t) • f x₀ + t • y₁) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖γ t - γ s‖ ≤ C * ‖y₁ - f x₀‖ * |t - s|) := by
  let e := hadamardHomeomorph hn hf hdf hC hinv
  let ℓ : ℝ → F := fun t ↦ (1 - t) • f x₀ + t • y₁
  refine ⟨fun t ↦ e.symm (ℓ t), (e.continuous_invFun.comp (by fun_prop)).continuousOn, ?_,
    fun t _ ↦ apply_hadamardHomeomorph_symm hn hf hdf hC hinv (ℓ t), fun s _ t _ ↦ ?_⟩
  · simp [ℓ, e]
  · have hlip := norm_hadamardHomeomorph_symm_sub_le hn hf hdf hC hinv (ℓ t) (ℓ s)
    have hdiff : ℓ t - ℓ s = (t - s) • (y₁ - f x₀) := by
      simp only [ℓ, sub_smul, one_smul, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hlip
    calc ‖e.symm (ℓ t) - e.symm (ℓ s)‖
        ≤ C * (|t - s| * ‖y₁ - f x₀‖) := hlip
      _ = C * ‖y₁ - f x₀‖ * |t - s| := by ring

/-- Subtype `ExistsUnique` form of straight-segment path lifting on $[0, 1]$. -/
theorem existsUnique_segmentLift_Icc
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C)
    (x₀ : E) (y₁ : F) :
    ∃! γ : Icc (0 : ℝ) 1 → E,
      Continuous γ ∧
      γ ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧
      (∀ t : Icc (0 : ℝ) 1, f (γ t) = (1 - (t : ℝ)) • f x₀ + (t : ℝ) • y₁) ∧
      (∀ s t : Icc (0 : ℝ) 1,
        ‖γ t - γ s‖ ≤ C * ‖y₁ - f x₀‖ * |(t : ℝ) - (s : ℝ)|) := by
  obtain ⟨γ, hγ_cont, hγ0, hγ_eq, hγ_lip⟩ := exists_segmentLift hn hf hdf hC hinv x₀ y₁
  refine ⟨fun t ↦ γ t.val, ⟨continuousOn_iff_continuous_domRestrict.1 hγ_cont, hγ0,
    fun t ↦ hγ_eq t.val t.property, fun s t ↦ hγ_lip s.val s.property t.val t.property⟩, ?_⟩
  rintro γ' ⟨hγ'_cont, hγ'0, hγ'_eq, -⟩
  classical
  let extγ' : ℝ → E := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ' ⟨t, ht⟩ else x₀
  have hext_cont : ContinuousOn extγ' (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hγ'_cont using 1
    ext t
    exact dite_mem_eq t.property (fun ht ↦ γ' ⟨t, ht⟩) x₀
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have heq := eqOn_segmentLift hn hf hdf h0_mem hext_cont hγ_cont
    (by
      change (if ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 then γ' ⟨0, ht⟩ else x₀) = γ 0
      rw [dite_mem_eq h0_mem (fun ht ↦ γ' ⟨0, ht⟩) x₀, hγ'0, hγ0])
    fun t ht ↦ by
      change f (if hp : t ∈ Icc (0 : ℝ) 1 then γ' ⟨t, hp⟩ else x₀) = f (γ t)
      rw [dite_mem_eq ht (fun hp ↦ γ' ⟨t, hp⟩) x₀]
      exact (hγ'_eq ⟨t, ht⟩).trans (hγ_eq t ht).symm
  ext t
  have ht_eq := heq t.property
  change (if hp : (t : ℝ) ∈ Icc (0 : ℝ) 1 then γ' ⟨t, hp⟩ else x₀) = γ t at ht_eq
  rwa [dite_mem_eq t.property (fun hp ↦ γ' ⟨t, hp⟩) x₀] at ht_eq

/-- Existential form of Hadamard's global inverse function theorem on real Banach spaces,
bundling the global homeomorphism $e : E \simeq_t F$ together with $\Uparrow e = f$,
$C^n$-regularity of $e^{-1}$, the pointwise derivative formula
$D(e^{-1})(y) = (df(e^{-1}(y)))^{-1}$, and the global $C$-Lipschitz bound on $e^{-1}$. -/
theorem exists_global_diffeomorph_of_fderiv_equiv
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    ∃ e : E ≃ₜ F,
      (⇑e = f) ∧
      ContDiff ℝ n e.symm ∧
      (∀ y, HasFDerivAt e.symm ((df (e.symm y)).symm : F →L[ℝ] E) y) ∧
      (∀ y₁ y₂, ‖e.symm y₁ - e.symm y₂‖ ≤ C * ‖y₁ - y₂‖) :=
  ⟨hadamardHomeomorph hn hf hdf hC hinv,
    rfl,
    contDiff_hadamardHomeomorph_symm hn hf hdf hC hinv,
    hasFDerivAt_hadamardHomeomorph_symm hn hf hdf hC hinv,
    norm_hadamardHomeomorph_symm_sub_le hn hf hdf hC hinv⟩

end HadamardGlobalInverse

/-! ### Non-Degenerate Positive and Sharpness Witnesses -/

section Witnesses

/-- Smooth nonlinear shear map $f(x, y) = (x + \frac{1}{2}\sin y, y)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarShearMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p + ((1 / 2 : ℝ) * Real.sin (p 1)) • !₂[(1 : ℝ), 0]

/-- Pointwise evaluation of `PaperLib.Analysis.planarShearMap`. -/
theorem planarShearMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarShearMap p = p + ((1 / 2 : ℝ) * Real.sin (p 1)) • !₂[(1 : ℝ), 0] := by rfl

/-- Pointwise Fréchet derivative of `PaperLib.Analysis.planarShearMap` as a continuous linear
equivalence on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarShearDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let fwd : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (((1 / 2 : ℝ) * Real.cos (p 1)) • proj₁).smulRight e₀
  let inv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
      (((1 / 2 : ℝ) * Real.cos (p 1)) • proj₁).smulRight e₀
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (by
      ext w
      have he0 : e₀ 1 = 0 := rfl
      simp [fwd, inv, proj₁, he0])
    (by
      ext v
      have he0 : e₀ 1 = 0 := rfl
      simp [fwd, inv, proj₁, he0])

private lemma norm_e2Unit0 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [EuclideanSpace.norm_eq]

/-- Pointwise evaluation of `PaperLib.Analysis.planarShearDeriv` on a tangent vector. -/
theorem planarShearDeriv_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    planarShearDeriv p v =
      v + (((1 / 2 : ℝ) * Real.cos (p 1)) * v 1) • !₂[(1 : ℝ), 0] := by
  simp [planarShearDeriv]

/-- Pointwise evaluation of `(PaperLib.Analysis.planarShearDeriv p).symm` on a tangent vector. -/
theorem planarShearDeriv_symm_apply (p w : EuclideanSpace ℝ (Fin 2)) :
    (planarShearDeriv p).symm w =
      w - (((1 / 2 : ℝ) * Real.cos (p 1)) * w 1) • !₂[(1 : ℝ), 0] := by
  simp [planarShearDeriv]

private lemma contDiff_planarShearMap : ContDiff ℝ ⊤ planarShearMap := by
  unfold planarShearMap
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) := contDiff_id
  have hproj : ContDiff ℝ ⊤ proj₁ := proj₁.contDiff
  have hsin : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * Real.sin (proj₁ p)) :=
    contDiff_const.mul (Real.contDiff_sin.comp hproj)
  exact h1.add (hsin.smul contDiff_const)

/-- At every $p \in \mathbb{R}^2$, the Fréchet derivative of `PaperLib.Analysis.planarShearMap`
is given by `PaperLib.Analysis.planarShearDeriv p`. -/
theorem fderiv_planarShearMap (p : EuclideanSpace ℝ (Fin 2)) :
    (planarShearDeriv p : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      fderiv ℝ planarShearMap p := by
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p := hasFDerivAt_id p
  have hproj : HasFDerivAt proj₁ proj₁ p := proj₁.hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (proj₁ p)).hasFDerivAt.comp p hproj
  have hmul := hsin.const_mul (1 / 2 : ℝ)
  have hsmul := hmul.smul_const e₀
  have hadd : HasFDerivAt planarShearMap _ p := h1.add hsmul
  rw [hadd.fderiv]
  ext v i
  fin_cases i <;> simp [planarShearDeriv_apply, proj₁, e₀, mul_assoc, mul_comm]

private lemma norm_planarShearDeriv_symm_le (p : EuclideanSpace ℝ (Fin 2)) :
    ‖((planarShearDeriv p).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  rw [ContinuousLinearEquiv.coe_coe, planarShearDeriv_symm_apply]
  have hw1 : |w 1| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)
  have hcos : |(1 / 2 : ℝ) * Real.cos (p 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  calc ‖w - (((1 / 2 : ℝ) * Real.cos (p 1)) * w 1) • !₂[(1 : ℝ), 0]‖
      ≤ ‖w‖ + ‖(((1 / 2 : ℝ) * Real.cos (p 1)) * w 1) • !₂[(1 : ℝ), 0]‖ := norm_sub_le _ _
    _ = ‖w‖ + |(1 / 2 : ℝ) * Real.cos (p 1)| * |w 1| *
          ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    _ = ‖w‖ + |(1 / 2 : ℝ) * Real.cos (p 1)| * |w 1| := by rw [norm_e2Unit0, mul_one]
    _ ≤ ‖w‖ + (1 / 2 : ℝ) * ‖w‖ := by gcongr
    _ ≤ 2 * ‖w‖ := by linarith [norm_nonneg w]

/-- The map `PaperLib.Analysis.planarShearMap` is genuinely nonlinear on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarShearMap_not_continuousLinearMap :
    ¬ ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = planarShearMap := by
  rintro ⟨T, hT⟩
  let p : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 2]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = Real.pi / 2 := rfl
  have h2p0 : ((2 : ℝ) • p) 0 = 0 := by simp [hp0]
  have h2p1 : ((2 : ℝ) • p) 1 = Real.pi := by simp [hp1]; ring
  have hlin : planarShearMap ((2 : ℝ) • p) = (2 : ℝ) • planarShearMap p := by
    rw [← hT, map_smul]
  have hcoord0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hlin
  simp [planarShearMap, h2p0, h2p1, hp1] at hcoord0

/-- Non-degenerate global diffeomorphism witness on `EuclideanSpace ℝ (Fin 2)`:
`PaperLib.Analysis.planarShearMap` is $C^\infty$ and nonlinear with $\|(Df(p))^{-1}\| \le 2$
everywhere, hence yields a global $C^\infty$ diffeomorphism with $2$-Lipschitz inverse. -/
private theorem planarShearMap_global_diffeomorph_witness :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (⇑e = planarShearMap) ∧
      ContDiff ℝ ⊤ e.symm ∧
      (∀ y, HasFDerivAt e.symm ((planarShearDeriv (e.symm y)).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y) ∧
      (∀ y₁ y₂, ‖e.symm y₁ - e.symm y₂‖ ≤ 2 * ‖y₁ - y₂‖) :=
  exists_global_diffeomorph_of_fderiv_equiv (by simp) contDiff_planarShearMap
    fderiv_planarShearMap (by norm_num) norm_planarShearDeriv_symm_le

/-- Non-degenerate closed-ball local inverse witness on `EuclideanSpace ℝ (Fin 2)`:
`PaperLib.Analysis.planarShearMap` is $\frac{1}{2}$-coercive on $\overline{B}(0, 2)$, so its image
covers $\overline{B}(0, 1)$ and admits a $2$-Lipschitz local inverse on $\overline{B}(0, 1)$. -/
private theorem planarShearMap_closedBall_witness :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      planarShearMap '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ∧
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, planarShearMap (g y) = y) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        planarShearMap x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        g (planarShearMap x) = x) ∧
      (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖g y₁ - g y₂‖ ≤ 2 * ‖y₁ - y₂‖) := by
  have hcoerc : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      (1 / 2 : ℝ) * ‖p - q‖ ≤ ‖planarShearMap p - planarShearMap q‖ := by
    intro p _ q _
    have hdiff : p - q = (planarShearMap p - planarShearMap q) -
        ((1 / 2 : ℝ) * (Real.sin (p 1) - Real.sin (q 1))) • !₂[(1 : ℝ), 0] := by
      ext i
      simp [planarShearMap]
      ring
    have hsin : |Real.sin (p 1) - Real.sin (q 1)| ≤ ‖p - q‖ := by
      have hpq1 : |(p - q) 1| ≤ ‖p - q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) (1 : Fin 2)
      have hlip_sin : |Real.sin (p 1) - Real.sin (q 1)| ≤ |p 1 - q 1| := by
        have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
          (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
          (mem_univ (q 1)) (mem_univ (p 1))
        simpa [Real.norm_eq_abs] using h
      exact hlip_sin.trans (by simpa using hpq1)
    have hle : ‖p - q‖ ≤ ‖planarShearMap p - planarShearMap q‖ + (1 / 2 : ℝ) * ‖p - q‖ := by
      calc ‖p - q‖
          = ‖(planarShearMap p - planarShearMap q) -
              ((1 / 2 : ℝ) * (Real.sin (p 1) - Real.sin (q 1))) • !₂[(1 : ℝ), 0]‖ := by
            rw [hdiff]
        _ ≤ ‖planarShearMap p - planarShearMap q‖ +
              ‖((1 / 2 : ℝ) * (Real.sin (p 1) - Real.sin (q 1))) • !₂[(1 : ℝ), 0]‖ :=
            norm_sub_le _ _
        _ = ‖planarShearMap p - planarShearMap q‖ +
              (1 / 2 : ℝ) * |Real.sin (p 1) - Real.sin (q 1)| *
                ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), mul_assoc]
        _ = ‖planarShearMap p - planarShearMap q‖ +
              (1 / 2 : ℝ) * |Real.sin (p 1) - Real.sin (q 1)| := by rw [norm_e2Unit0, mul_one]
        _ ≤ ‖planarShearMap p - planarShearMap q‖ + (1 / 2 : ℝ) * ‖p - q‖ := by gcongr
    linarith
  have hf0 : planarShearMap (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> simp [planarShearMap]
  have hrm : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hsub := closedBall_subset_image_closedBall (E := EuclideanSpace ℝ (Fin 2))
    (F := EuclideanSpace ℝ (Fin 2)) rfl (by norm_num) (by norm_num)
    contDiff_planarShearMap.continuous.continuousOn hcoerc
  rw [hf0, hrm] at hsub
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_closedBall_localInverse
    (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2))
    rfl (by norm_num) (by norm_num) contDiff_planarShearMap.continuous.continuousOn hcoerc
  rw [hf0, hrm] at hg1 hg2 hg3 hg4
  have hg4' : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖g y₁ - g y₂‖ ≤ 2 * ‖y₁ - y₂‖ := by
    simpa only [one_div, inv_inv] using hg4
  exact ⟨hsub, g, hg1, hg2, hg3, hg4'⟩

/-- Sharpness witness for Hadamard's global inverse function theorem: $\exp : \mathbb{R} \to
\mathbb{R}$ is $C^\infty$ with invertible derivative everywhere, yet has no uniform upper bound on
$\|(D\exp(x))^{-1}\|$ and fails surjectivity onto $-1$. -/
private theorem exp_sharpness_witness :
    ContDiff ℝ ⊤ Real.exp ∧
    (∃ df : ℝ → (ℝ ≃L[ℝ] ℝ),
      (∀ x, (df x : ℝ →L[ℝ] ℝ) = fderiv ℝ Real.exp x) ∧
      (∀ C : ℝ, ∃ x : ℝ, C < ‖((df x).symm : ℝ →L[ℝ] ℝ)‖)) ∧
    (-1 : ℝ) ∉ range Real.exp := by
  refine ⟨Real.contDiff_exp, ?_, ?_⟩
  · let df : ℝ → (ℝ ≃L[ℝ] ℝ) := fun x ↦
      ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
    refine ⟨df, fun x ↦ ?_, fun C ↦ ?_⟩
    · rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
      ext
      simp [df]
    · let y : ℝ := max C 0 + 1
      have hy_pos : 0 < y := by positivity
      refine ⟨-Real.log y, ?_⟩
      have hval : ((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ) 1 = y := by
        rw [ContinuousLinearEquiv.coe_coe, (df (-Real.log y)).symm_apply_eq]
        simp [df, Real.exp_neg, Real.exp_log hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hnorm : y ≤ ‖((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ)‖ := by
        calc y = ‖(((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ) 1)‖ := by
              rw [hval, Real.norm_of_nonneg hy_pos.le]
          _ ≤ ‖((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ)‖ * ‖(1 : ℝ)‖ :=
              ((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ).le_opNorm 1
          _ = ‖((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ)‖ := by simp
      have hCy : C < y := by linarith [le_max_left C 0]
      exact hCy.trans_le hnorm
  · rintro ⟨x, hx⟩
    linarith [Real.exp_pos x]

end Witnesses

end PaperLib.Analysis
