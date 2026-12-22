/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# The $C^{1,1}$ Glaeser–Whitney Almost-Minimal Extension Theorem in Hilbert Spaces

Explicit convex-duality construction and almost-minimality characterization for the Glaeser–Whitney
$C^{1,1}$ extension problem on arbitrary subsets of a real Hilbert space (Daniilidis, Haddou,
Le Gruyer, and Ley, 2018), together with the practical finite and Euclidean extension criteria:

1. **Glaeser–Whitney quantities & constants**: pairwise coefficients `glaeserWhitneyCoeffA` and
   `glaeserWhitneyCoeffB`, the tight Glaeser–Whitney modulus `glaeserWhitneyGamma1`, global
   gradient Lipschitz constant `gradLipConst`, the decoupled quotient constants `glaeserWhitneyK1`
   and `glaeserWhitneyK2`, the quadratic regularization modulus `glaeserWhitneyMu`, and the
   practical extension constant `cWConstant < 32`.
2. **Explicit convexified conjugate construction (`glaeserWhitneyConvexExtension`,
   `glaeserWhitneyExtension`)**: adding $(\bar{\mu}/2)\|\cdot\|^2$ converts the data on $S$ into
   an $M^{-1}$-strongly convex proper lower semicontinuous dual potential $\Phi$ whose Fenchel
   conjugate $F = \Phi^\star$ is globally convex with $(2\bar{\mu})$-Lipschitz gradient and
   interpolates $(\tilde{\alpha}, \tilde{v})$ on $S$; subtracting $(\bar{\mu}/2)\|\cdot\|^2$
   recovers an explicit $C^{1,1}_{\bar{\mu}}$ interpolant $G$ via Moreau–Zălinescu cocoercivity.
3. **Almost-minimality (`glaeserWhitneyGamma1_univ_eq_gradLipConst`,
   `glaeserWhitney_extension_almostMinimal`)**: showing $\Gamma_1(\mathbb{H}, G, \nabla G) =
   \mathrm{Lip}(\nabla G)$ for every $C^{1,1}$ function and proving that `glaeserWhitneyExtension`
   achieves $\mathrm{Lip}(\nabla G) \le \frac{5 + \sqrt{29}}{2}\,\Gamma_1(S, \alpha, v)$ (via
   $(2 + \sqrt{5})\,\Gamma_1(S, \alpha, v)$).
4. **Practical criterion (`practical_whitney_extension`, `practical_whitney_extension_pos`,
   `practical_whitney_extension_euclidean`)**: any $1$-jet $(\alpha, v)$ on a nonempty subset $S$ of
   a Hilbert space (or `EuclideanSpace ℝ (Fin m)`) satisfying $\lVert v(p) - v(q)\rVert \le
   M\lVert p - q\rVert$ and $|\alpha(p) - \alpha(q) - \langle v(q), p - q\rangle| \le
   M\lVert p - q\rVert^2$ extends globally with Lipschitz gradient constant $c_W M < 32 M$.
5. **Witnesses**: a concrete non-affine, non-convex two-point extension on any `[Nontrivial H]`
   with positive gradient Lipschitz constant, and a countable sharpness example showing that the
   quadratic remainder bound cannot be dropped even when $K_2 = 0$.

## Main declarations

* `Convex.glaeserWhitneyCoeffA`, `Convex.glaeserWhitneyCoeffB`, `Convex.glaeserWhitneyGamma1`,
  `Convex.gradLipConst`, `Convex.glaeserWhitneyK1`, `Convex.glaeserWhitneyK2`,
  `Convex.glaeserWhitneyMu`, `Convex.cWConstant`, `Convex.cWConstant_lt_32`.
* `Convex.glaeserWhitneyConvexExtensionWith`, `Convex.glaeserWhitneyExtensionWith`,
  `Convex.glaeserWhitneyConvexExtension`, `Convex.glaeserWhitneyExtension`,
  `Convex.glaeserWhitneyConvexExtensionWith_spec`, `Convex.glaeserWhitneyExtensionWith_spec`.
* `Convex.glaeserWhitneyGamma1_le_of_hasLipschitzGrad`,
  `Convex.glaeserWhitneyGamma1_univ_eq_gradLipConst`,
  `Convex.glaeserWhitney_extension_almostMinimal`,
  `Convex.glaeserWhitney_extension_almostMinimal_of_finite`.
* `Convex.practical_whitney_extension`, `Convex.practical_whitney_extension_pos`,
  `Convex.practical_whitney_extension_euclidean`.
* `Convex.glaeserWhitney_positive_witness`, `Convex.glaeserWhitney_sharpness_no_c11_extension`.

## References

* Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting
  Methods*, arXiv:2608.20859 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Glaeser–Whitney constants and quotient quantities -/

section Constants

section NormedOnly

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Pairwise gradient difference quotient $B(s_1, s_2) = \lVert v(s_1) - v(s_2) \rVert /
\lVert s_1 - s_2 \rVert$ (returning `0` on the diagonal `s₁ = s₂`). -/
def glaeserWhitneyCoeffB (v : H → H) (s₁ s₂ : H) : ℝ :=
  ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖

/-- Definitional unfolding of `Convex.glaeserWhitneyCoeffB`. -/
theorem glaeserWhitneyCoeffB_def (v : H → H) (s₁ s₂ : H) :
    glaeserWhitneyCoeffB v s₁ s₂ = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ := rfl

/-- On the diagonal `s₁ = s₂`, `glaeserWhitneyCoeffB` vanishes. -/
@[simp, grind =]
theorem glaeserWhitneyCoeffB_self (v : H → H) (s : H) :
    glaeserWhitneyCoeffB v s s = 0 := by simp [glaeserWhitneyCoeffB]

/-- Symmetry of `glaeserWhitneyCoeffB` in `(s₁, s₂)`. -/
theorem glaeserWhitneyCoeffB_swap (v : H → H) (s₁ s₂ : H) :
    glaeserWhitneyCoeffB v s₂ s₁ = glaeserWhitneyCoeffB v s₁ s₂ := by
  rw [glaeserWhitneyCoeffB_def, glaeserWhitneyCoeffB_def, norm_sub_rev (v s₂), norm_sub_rev s₂]

/-- `glaeserWhitneyCoeffB` is always nonnegative. -/
theorem glaeserWhitneyCoeffB_nonneg (v : H → H) (s₁ s₂ : H) :
    0 ≤ glaeserWhitneyCoeffB v s₁ s₂ := by
  rw [glaeserWhitneyCoeffB_def]; positivity

/-- Global Lipschitz constant of a vector field `g : H → H`, defined as the supremum of difference
quotients $\lVert g(x) - g(y) \rVert / \lVert x - y \rVert$ over distinct pairs `x ≠ y`. -/
def gradLipConst (g : H → H) : ℝ :=
  sSup { r : ℝ | ∃ x y : H, x ≠ y ∧ r = ‖g x - g y‖ / ‖x - y‖ }

/-- Definitional unfolding of `Convex.gradLipConst`. -/
theorem gradLipConst_def (g : H → H) :
    gradLipConst g = sSup { r : ℝ | ∃ x y : H, x ≠ y ∧ r = ‖g x - g y‖ / ‖x - y‖ } := rfl

/-- `gradLipConst` is always nonnegative. -/
theorem gradLipConst_nonneg (g : H → H) : 0 ≤ gradLipConst g :=
  Real.sSup_nonneg <| by rintro r ⟨_, _, _, rfl⟩; positivity

/-- Any constant vector field has `gradLipConst` equal to `0`. -/
@[simp]
theorem gradLipConst_const (c : H) : gradLipConst (fun _ : H ↦ c) = 0 := by
  rw [gradLipConst_def]
  exact le_antisymm (Real.sSup_le (by rintro r ⟨x, y, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro r ⟨x, y, _, rfl⟩; simp))

/-- Second decoupled Glaeser–Whitney quotient constant
$K_2(S, v) = \sup_{s_1 \neq s_2 \in S} \lVert v(s_1) - v(s_2) \rVert / \lVert s_1 - s_2 \rVert$. -/
def glaeserWhitneyK2 (S : Set H) (v : H → H) : ℝ :=
  sSup { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ }

/-- Definitional unfolding of `Convex.glaeserWhitneyK2`. -/
theorem glaeserWhitneyK2_def (S : Set H) (v : H → H) :
    glaeserWhitneyK2 S v =
      sSup { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ } := rfl

/-- `glaeserWhitneyK2` is always nonnegative. -/
theorem glaeserWhitneyK2_nonneg (S : Set H) (v : H → H) : 0 ≤ glaeserWhitneyK2 S v :=
  Real.sSup_nonneg <| by rintro r ⟨_, _, _, _, _, rfl⟩; positivity

/-- `glaeserWhitneyK2` vanishes on the empty set. -/
@[simp, grind =]
theorem glaeserWhitneyK2_empty (v : H → H) : glaeserWhitneyK2 (∅ : Set H) v = 0 := by
  simp [glaeserWhitneyK2]

/-- `glaeserWhitneyK2` vanishes on any singleton `{s}`. -/
@[simp, grind =]
theorem glaeserWhitneyK2_singleton (s : H) (v : H → H) :
    glaeserWhitneyK2 ({s} : Set H) v = 0 := by
  rw [glaeserWhitneyK2_def]
  have hemp : { r : ℝ | ∃ s₁ ∈ ({s} : Set H), ∃ s₂ ∈ ({s} : Set H), s₁ ≠ s₂ ∧
      r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ } = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨s₁, rfl, s₂, rfl, hne, _⟩; exact hne rfl
  rw [hemp, Real.sSup_empty]

/-- On `Set.univ`, `glaeserWhitneyK2` equals `gradLipConst`. -/
@[simp, grind =]
theorem glaeserWhitneyK2_univ_eq_gradLipConst (g : H → H) :
    glaeserWhitneyK2 (Set.univ : Set H) g = gradLipConst g := by
  simp [glaeserWhitneyK2_def, gradLipConst_def]

/-- Finite sets automatically satisfy `BddAbove` for the `glaeserWhitneyK2` quotient set. -/
theorem bddAbove_glaeserWhitneyK2Set_of_finite {S : Set H} (hS : S.Finite) (v : H → H) :
    BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ } := by
  have himg : ((fun p : H × H ↦ ‖v p.1 - v p.2‖ / ‖p.1 - p.2‖) '' (S ×ˢ S)).Finite :=
    (hS.prod hS).image _
  exact himg.bddAbove.mono <| by
    rintro r ⟨s₁, hs₁, s₂, hs₂, _, rfl⟩; exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩

end NormedOnly

section InnerOnly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pairwise Glaeser–Whitney signed curvature quotient
$A(s_1, s_2) = (2(\alpha(s_1) - \alpha(s_2)) + \langle v(s_1) + v(s_2), s_2 - s_1 \rangle) /
\lVert s_1 - s_2 \rVert^2$ (returning `0` on the diagonal `s₁ = s₂`). -/
def glaeserWhitneyCoeffA (α : H → ℝ) (v : H → H) (s₁ s₂ : H) : ℝ :=
  (2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫) / ‖s₁ - s₂‖ ^ 2

/-- Definitional unfolding of `Convex.glaeserWhitneyCoeffA`. -/
theorem glaeserWhitneyCoeffA_def (α : H → ℝ) (v : H → H) (s₁ s₂ : H) :
    glaeserWhitneyCoeffA α v s₁ s₂ =
      (2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫) / ‖s₁ - s₂‖ ^ 2 := rfl

/-- On the diagonal `s₁ = s₂`, `glaeserWhitneyCoeffA` vanishes. -/
@[simp, grind =]
theorem glaeserWhitneyCoeffA_self (α : H → ℝ) (v : H → H) (s : H) :
    glaeserWhitneyCoeffA α v s s = 0 := by simp [glaeserWhitneyCoeffA]

/-- Antisymmetry of `glaeserWhitneyCoeffA` in `(s₁, s₂)`. -/
theorem glaeserWhitneyCoeffA_swap (α : H → ℝ) (v : H → H) (s₁ s₂ : H) :
    glaeserWhitneyCoeffA α v s₂ s₁ = -glaeserWhitneyCoeffA α v s₁ s₂ := by
  rw [glaeserWhitneyCoeffA_def, glaeserWhitneyCoeffA_def, norm_sub_rev s₂ s₁,
    add_comm (v s₂) (v s₁), show s₁ - s₂ = -(s₂ - s₁) by abel, inner_neg_right, ← neg_div]
  congr 1; ring

/-- The tight Glaeser–Whitney modulus
$\Gamma_1(S, \alpha, v) = \sup_{s_1 \neq s_2 \in S} \bigl(\sqrt{A(s_1, s_2)^2 + B(s_1, s_2)^2} +
|A(s_1, s_2)|\bigr)$. -/
def glaeserWhitneyGamma1 (S : Set H) (α : H → ℝ) (v : H → H) : ℝ :=
  sSup { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
    r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
      |glaeserWhitneyCoeffA α v s₁ s₂| }

/-- Definitional unfolding of `Convex.glaeserWhitneyGamma1`. -/
theorem glaeserWhitneyGamma1_def (S : Set H) (α : H → ℝ) (v : H → H) :
    glaeserWhitneyGamma1 S α v =
      sSup { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
        r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
          |glaeserWhitneyCoeffA α v s₁ s₂| } := rfl

/-- `glaeserWhitneyGamma1` is always nonnegative. -/
theorem glaeserWhitneyGamma1_nonneg (S : Set H) (α : H → ℝ) (v : H → H) :
    0 ≤ glaeserWhitneyGamma1 S α v :=
  Real.sSup_nonneg <| by rintro r ⟨_, _, _, _, _, rfl⟩; positivity

/-- `glaeserWhitneyGamma1` vanishes on the empty set. -/
@[simp, grind =]
theorem glaeserWhitneyGamma1_empty (α : H → ℝ) (v : H → H) :
    glaeserWhitneyGamma1 (∅ : Set H) α v = 0 := by simp [glaeserWhitneyGamma1]

/-- `glaeserWhitneyGamma1` vanishes on any singleton `{s}`. -/
@[simp, grind =]
theorem glaeserWhitneyGamma1_singleton (s : H) (α : H → ℝ) (v : H → H) :
    glaeserWhitneyGamma1 ({s} : Set H) α v = 0 := by
  rw [glaeserWhitneyGamma1_def]
  have hemp : { r : ℝ | ∃ s₁ ∈ ({s} : Set H), ∃ s₂ ∈ ({s} : Set H), s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| } = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨s₁, rfl, s₂, rfl, hne, _⟩; exact hne rfl
  rw [hemp, Real.sSup_empty]

/-- Monotonicity of `glaeserWhitneyGamma1` with respect to set inclusion when the larger modulus set
is bounded above. -/
theorem glaeserWhitneyGamma1_mono {S T : Set H} {α : H → ℝ} {v : H → H} (hST : S ⊆ T)
    (hBdd : BddAbove { r : ℝ | ∃ s₁ ∈ T, ∃ s₂ ∈ T, s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| }) :
    glaeserWhitneyGamma1 S α v ≤ glaeserWhitneyGamma1 T α v := by
  refine Real.sSup_le ?_ (glaeserWhitneyGamma1_nonneg T α v)
  rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
  exact le_csSup hBdd ⟨s₁, hST hs₁, s₂, hST hs₂, hne, rfl⟩

/-- If `f` has `L`-Lipschitz gradient `g`, then the `gradLipConst` quotient set is bounded above
by `L`. -/
theorem bddAbove_gradLipConstSet_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L f g) :
    BddAbove { r : ℝ | ∃ x y : H, x ≠ y ∧ r = ‖g x - g y‖ / ‖x - y‖ } := by
  refine ⟨L, ?_⟩
  rintro r ⟨x, y, hne, rfl⟩
  exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2 (hLip.lipschitz x y)

/-- If `f` has `L`-Lipschitz gradient `g`, then `gradLipConst g ≤ L`. -/
theorem gradLipConst_le_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L f g) : gradLipConst g ≤ L := by
  refine Real.sSup_le ?_ hLip.nonneg
  rintro r ⟨x, y, hne, rfl⟩
  exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2 (hLip.lipschitz x y)

/-- First decoupled Glaeser–Whitney quotient constant
$K_1(S, \alpha, v) = \sup_{s_1 \neq s_2 \in S}
|\alpha(s_2) - \alpha(s_1) - \langle v(s_1), s_2 - s_1\rangle| / \lVert s_1 - s_2 \rVert^2$. -/
def glaeserWhitneyK1 (S : Set H) (α : H → ℝ) (v : H → H) : ℝ :=
  sSup { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
    r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 }

/-- Definitional unfolding of `Convex.glaeserWhitneyK1`. -/
theorem glaeserWhitneyK1_def (S : Set H) (α : H → ℝ) (v : H → H) :
    glaeserWhitneyK1 S α v =
      sSup { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
        r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 } := rfl

/-- `glaeserWhitneyK1` is always nonnegative. -/
theorem glaeserWhitneyK1_nonneg (S : Set H) (α : H → ℝ) (v : H → H) :
    0 ≤ glaeserWhitneyK1 S α v :=
  Real.sSup_nonneg <| by rintro r ⟨_, _, _, _, _, rfl⟩; positivity

/-- `glaeserWhitneyK1` vanishes on the empty set. -/
@[simp, grind =]
theorem glaeserWhitneyK1_empty (α : H → ℝ) (v : H → H) :
    glaeserWhitneyK1 (∅ : Set H) α v = 0 := by simp [glaeserWhitneyK1]

/-- `glaeserWhitneyK1` vanishes on any singleton `{s}`. -/
@[simp, grind =]
theorem glaeserWhitneyK1_singleton (s : H) (α : H → ℝ) (v : H → H) :
    glaeserWhitneyK1 ({s} : Set H) α v = 0 := by
  rw [glaeserWhitneyK1_def]
  have hemp : { r : ℝ | ∃ s₁ ∈ ({s} : Set H), ∃ s₂ ∈ ({s} : Set H), s₁ ≠ s₂ ∧
      r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 } = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨s₁, rfl, s₂, rfl, hne, _⟩; exact hne rfl
  rw [hemp, Real.sSup_empty]

/-- Finite sets automatically satisfy `BddAbove` for the `glaeserWhitneyK1` quotient set. -/
theorem bddAbove_glaeserWhitneyK1Set_of_finite {S : Set H} (hS : S.Finite) (α : H → ℝ)
    (v : H → H) :
    BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 } := by
  have himg : ((fun p : H × H ↦ |α p.2 - α p.1 - ⟪v p.1, p.2 - p.1⟫| / ‖p.1 - p.2‖ ^ 2) ''
      (S ×ˢ S)).Finite := (hS.prod hS).image _
  exact himg.bddAbove.mono <| by
    rintro r ⟨s₁, hs₁, s₂, hs₂, _, rfl⟩; exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩

private lemma glaeserWhitney_coeffB_le_gamma1_term (α : H → ℝ) (v : H → H) (s₁ s₂ : H) :
    glaeserWhitneyCoeffB v s₁ s₂ ≤
      Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| := by
  have hB : glaeserWhitneyCoeffB v s₁ s₂ ≤
      Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (glaeserWhitneyCoeffB_nonneg v s₁ s₂)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (glaeserWhitneyCoeffA α v s₁ s₂)])
  linarith [abs_nonneg (glaeserWhitneyCoeffA α v s₁ s₂)]

private lemma glaeserWhitney_two_mul_k1_term_le (α : H → ℝ) (v : H → H) {s₁ s₂ : H}
    (hne : s₁ ≠ s₂) :
    2 * (|α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2) ≤
      Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| := by
  have hn : 0 < ‖s₁ - s₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hid : 2 * (α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫) =
      -(2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫) + ⟪v s₂ - v s₁, s₂ - s₁⟫ := by
    rw [inner_sub_left, inner_add_left]; ring
  have hcs : |⟪v s₂ - v s₁, s₂ - s₁⟫| ≤ ‖v s₁ - v s₂‖ * ‖s₁ - s₂‖ := by
    simpa [norm_sub_rev] using abs_real_inner_le_norm (v s₂ - v s₁) (s₂ - s₁)
  have htri : 2 * |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| ≤
      |2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫| + ‖v s₁ - v s₂‖ * ‖s₁ - s₂‖ := by
    calc 2 * |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫|
        = |2 * (α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫)| := by
          conv_rhs => rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |-(2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫) + ⟪v s₂ - v s₁, s₂ - s₁⟫| := by rw [hid]
      _ ≤ |-(2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫)| + |⟪v s₂ - v s₁, s₂ - s₁⟫| :=
          abs_add_le _ _
      _ ≤ |2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫| + ‖v s₁ - v s₂‖ * ‖s₁ - s₂‖ := by
          rw [abs_neg]; linarith
  have hdiv : 2 * (|α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2) ≤
      |glaeserWhitneyCoeffA α v s₁ s₂| + glaeserWhitneyCoeffB v s₁ s₂ := by
    rw [glaeserWhitneyCoeffA_def, glaeserWhitneyCoeffB_def, abs_div,
      abs_of_pos (sq_pos_of_pos hn)]
    have h1 : ‖v s₁ - v s₂‖ * ‖s₁ - s₂‖ / ‖s₁ - s₂‖ ^ 2 = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ := by
      field_simp [hn.ne']
    rw [← h1, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right htri (sq_nonneg _)
  have hB : glaeserWhitneyCoeffB v s₁ s₂ ≤
      Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (glaeserWhitneyCoeffB_nonneg v s₁ s₂)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (glaeserWhitneyCoeffA α v s₁ s₂)])
  linarith

/-- `BddAbove` of the `glaeserWhitneyGamma1` set is equivalent to `BddAbove` of both the
`glaeserWhitneyK1` and `glaeserWhitneyK2` sets. -/
theorem bddAbove_glaeserWhitneyGamma1Set_iff {S : Set H} {α : H → ℝ} {v : H → H} :
    BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| } ↔
    BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 } ∧
    BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ } := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨⟨U / 2, fun r ⟨s₁, hs₁, s₂, hs₂, hne, hr⟩ ↦ by
      subst hr; linarith [glaeserWhitney_two_mul_k1_term_le α v hne,
        hU ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩]⟩,
      ⟨U, fun r ⟨s₁, hs₁, s₂, hs₂, hne, hr⟩ ↦ by
        subst hr; rw [← glaeserWhitneyCoeffB_def]
        linarith [glaeserWhitney_coeffB_le_gamma1_term α v s₁ s₂,
          hU ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩]⟩⟩
  · rintro ⟨⟨U₁, hU₁⟩, ⟨U₂, hU₂⟩⟩
    let M₁ := max U₁ 0; let M₂ := max U₂ 0
    refine ⟨Real.sqrt ((2 * M₁) ^ 2 + M₂ ^ 2) + 2 * M₁, ?_⟩
    rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    have hn : 0 < ‖s₁ - s₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hq1 := (hU₁ ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩).trans (le_max_left U₁ 0)
    have hq2 := (hU₁ ⟨s₂, hs₂, s₁, hs₁, hne.symm, rfl⟩).trans (le_max_left U₁ 0)
    have hB : glaeserWhitneyCoeffB v s₁ s₂ ≤ M₂ :=
      (hU₂ ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩).trans (le_max_left _ _)
    have hAid : 2 * (α s₁ - α s₂) + ⟪v s₁ + v s₂, s₂ - s₁⟫ =
        (α s₁ - α s₂ - ⟪v s₂, s₁ - s₂⟫) - (α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫) := by
      rw [show s₁ - s₂ = -(s₂ - s₁) by abel, inner_neg_right, inner_add_left]; ring
    have hA : |glaeserWhitneyCoeffA α v s₁ s₂| ≤ 2 * M₁ := by
      rw [glaeserWhitneyCoeffA_def, abs_div, abs_of_pos (sq_pos_of_pos hn), hAid]
      have htri := abs_sub (α s₁ - α s₂ - ⟪v s₂, s₁ - s₂⟫) (α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫)
      rw [norm_sub_rev s₂ s₁] at hq2
      have hdiv : (|α s₁ - α s₂ - ⟪v s₂, s₁ - s₂⟫| + |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫|) /
          ‖s₁ - s₂‖ ^ 2 ≤ 2 * M₁ := by rw [add_div]; linarith
      exact (div_le_div_of_nonneg_right htri (sq_nonneg _)).trans hdiv
    have hsq : glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2 ≤
        (2 * M₁) ^ 2 + M₂ ^ 2 := by
      have ha2 : glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 ≤ (2 * M₁) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
      have hb2 : glaeserWhitneyCoeffB v s₁ s₂ ^ 2 ≤ M₂ ^ 2 :=
        pow_le_pow_left₀ (glaeserWhitneyCoeffB_nonneg v s₁ s₂) hB 2
      linarith
    linarith [Real.sqrt_le_sqrt hsq]

/-- Under boundedness of the `Γ₁` set, `2 * glaeserWhitneyK1 S α v ≤ glaeserWhitneyGamma1 S α v`. -/
theorem two_mul_glaeserWhitneyK1_le_glaeserWhitneyGamma1 {S : Set H} {α : H → ℝ} {v : H → H}
    (hBdd : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| }) :
    2 * glaeserWhitneyK1 S α v ≤ glaeserWhitneyGamma1 S α v := by
  have hk1 : glaeserWhitneyK1 S α v ≤ glaeserWhitneyGamma1 S α v / 2 := by
    refine Real.sSup_le ?_ (div_nonneg (glaeserWhitneyGamma1_nonneg S α v) (by norm_num))
    rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    have h1 := glaeserWhitney_two_mul_k1_term_le α v hne
    have h2 : Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| ≤ glaeserWhitneyGamma1 S α v :=
      le_csSup hBdd ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    linarith
  linarith

/-- Under boundedness of the `Γ₁` set, `glaeserWhitneyK2 S v ≤ glaeserWhitneyGamma1 S α v`. -/
theorem glaeserWhitneyK2_le_glaeserWhitneyGamma1 {S : Set H} {α : H → ℝ} {v : H → H}
    (hBdd : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| }) :
    glaeserWhitneyK2 S v ≤ glaeserWhitneyGamma1 S α v := by
  refine Real.sSup_le ?_ (glaeserWhitneyGamma1_nonneg S α v)
  rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
  have h1 := glaeserWhitney_coeffB_le_gamma1_term α v s₁ s₂
  have h2 : Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
      |glaeserWhitneyCoeffA α v s₁ s₂| ≤ glaeserWhitneyGamma1 S α v :=
    le_csSup hBdd ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
  rw [← glaeserWhitneyCoeffB_def]
  linarith

end InnerOnly

section ScalarConsts

/-- Convexification modulus $\bar{\mu}(K_1, K_2) = 2 K_1 + K_2 + \sqrt{(2 K_1 + K_2)^2 + K_2^2}$
solving $(\bar{\mu} / 2 - K_1) = (K_2 + \bar{\mu})^2 / (4 \bar{\mu})$. -/
def glaeserWhitneyMu (K₁ K₂ : ℝ) : ℝ :=
  2 * K₁ + K₂ + Real.sqrt ((2 * K₁ + K₂) ^ 2 + K₂ ^ 2)

/-- Definitional unfolding of `Convex.glaeserWhitneyMu`. -/
theorem glaeserWhitneyMu_def (K₁ K₂ : ℝ) :
    glaeserWhitneyMu K₁ K₂ = 2 * K₁ + K₂ + Real.sqrt ((2 * K₁ + K₂) ^ 2 + K₂ ^ 2) := rfl

/-- At `K₁ = 0, K₂ = 0`, `glaeserWhitneyMu 0 0 = 0`. -/
@[simp, grind =]
theorem glaeserWhitneyMu_zero : glaeserWhitneyMu 0 0 = 0 := by simp [glaeserWhitneyMu]

/-- `glaeserWhitneyMu` is always nonnegative for all real inputs. -/
theorem glaeserWhitneyMu_nonneg (K₁ K₂ : ℝ) : 0 ≤ glaeserWhitneyMu K₁ K₂ := by
  rw [glaeserWhitneyMu_def]; set b : ℝ := 2 * K₁ + K₂
  have hsq : |b| ≤ Real.sqrt (b ^ 2 + K₂ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg K₂])
  linarith [neg_abs_le b]

/-- For nonnegative `K₁, K₂`, `glaeserWhitneyMu K₁ K₂ = 0` holds iff `K₁ = 0 ∧ K₂ = 0`. -/
theorem glaeserWhitneyMu_eq_zero_iff {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    glaeserWhitneyMu K₁ K₂ = 0 ↔ K₁ = 0 ∧ K₂ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  rw [glaeserWhitneyMu_def] at h
  have hs : 0 ≤ Real.sqrt ((2 * K₁ + K₂) ^ 2 + K₂ ^ 2) := Real.sqrt_nonneg _
  have hb0 : 2 * K₁ + K₂ = 0 := by linarith
  have hk2 : K₂ = 0 := by
    have hs0 : Real.sqrt ((2 * K₁ + K₂) ^ 2 + K₂ ^ 2) = 0 := by linarith
    have hsq := congrArg (· ^ 2) hs0
    rw [Real.sq_sqrt (by positivity), zero_pow (by decide : 2 ≠ 0)] at hsq
    nlinarith [sq_nonneg K₁]
  exact ⟨by linarith, hk2⟩

/-- Monotonicity of `glaeserWhitneyMu` in `K₁` and `K₂` for `0 ≤ K₁, 0 ≤ K₂`. -/
theorem glaeserWhitneyMu_mono {K₁ K₁' K₂ K₂' : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h1 : K₁ ≤ K₁') (h2 : K₂ ≤ K₂') :
    glaeserWhitneyMu K₁ K₂ ≤ glaeserWhitneyMu K₁' K₂' := by
  rw [glaeserWhitneyMu_def, glaeserWhitneyMu_def]
  have hsq : (2 * K₁ + K₂) ^ 2 + K₂ ^ 2 ≤ (2 * K₁' + K₂') ^ 2 + K₂' ^ 2 := by
    nlinarith [sq_nonneg ((2 * K₁' + K₂') - (2 * K₁ + K₂)), sq_nonneg (K₂' - K₂)]
  linarith [Real.sqrt_le_sqrt hsq]

/-- Diagonal evaluation `glaeserWhitneyMu M M = (3 + Real.sqrt 10) * M` for `0 ≤ M`. -/
theorem glaeserWhitneyMu_self {M : ℝ} (hM : 0 ≤ M) :
    glaeserWhitneyMu M M = (3 + Real.sqrt 10) * M := by
  rw [glaeserWhitneyMu_def, show (2 * M + M) ^ 2 + M ^ 2 = 10 * M ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq hM]
  ring

/-- Key quadratic identity: when `0 < glaeserWhitneyMu K₁ K₂`,
`μ / 2 - K₁ = (K₂ + μ) ^ 2 / (2 * (2 * μ))` where `μ = glaeserWhitneyMu K₁ K₂`. -/
theorem glaeserWhitneyMu_half_sub_eq {K₁ K₂ : ℝ} (hμ : 0 < glaeserWhitneyMu K₁ K₂) :
    glaeserWhitneyMu K₁ K₂ / 2 - K₁ =
      (K₂ + glaeserWhitneyMu K₁ K₂) ^ 2 / (2 * (2 * glaeserWhitneyMu K₁ K₂)) := by
  set μb : ℝ := glaeserWhitneyMu K₁ K₂
  set b : ℝ := 2 * K₁ + K₂
  have hdiff : μb - b = Real.sqrt (b ^ 2 + K₂ ^ 2) := by
    dsimp only [μb, b, glaeserWhitneyMu]; ring
  have hsq : (μb - b) ^ 2 = b ^ 2 + K₂ ^ 2 := by rw [hdiff, Real.sq_sqrt (by positivity)]
  have hquad : (K₂ + μb) ^ 2 = 4 * μb * (μb / 2 - K₁) := by
    dsimp only [b] at hsq; linear_combination -hsq
  rw [hquad]; field_simp [hμ.ne']; ring

/-- Practical extension constant $c_W = \frac{5 + \sqrt{29}}{2}\,(3 + \sqrt{10}) < 32$. -/
def cWConstant : ℝ := (5 + Real.sqrt 29) / 2 * (3 + Real.sqrt 10)

/-- Definitional unfolding of `Convex.cWConstant`. -/
theorem cWConstant_def :
    cWConstant = (5 + Real.sqrt 29) / 2 * (3 + Real.sqrt 10) := rfl

/-- `cWConstant` is strictly positive. -/
theorem cWConstant_pos : 0 < cWConstant := by rw [cWConstant_def]; positivity

/-- Lower bound `3 + Real.sqrt 10 ≤ cWConstant`. -/
theorem three_add_sqrt_ten_le_cWConstant : 3 + Real.sqrt 10 ≤ cWConstant := by
  rw [cWConstant_def]
  have hge : 1 ≤ (5 + Real.sqrt 29) / 2 := by linarith [Real.sqrt_nonneg 29]
  calc 3 + Real.sqrt 10 = 1 * (3 + Real.sqrt 10) := (one_mul _).symm
    _ ≤ (5 + Real.sqrt 29) / 2 * (3 + Real.sqrt 10) :=
        mul_le_mul_of_nonneg_right hge (by positivity)

/-- Numerical upper bound `cWConstant < 32`. -/
theorem cWConstant_lt_32 : cWConstant < 32 := by
  rw [cWConstant_def]
  have h29 : Real.sqrt 29 < 53852 / 10000 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have h10 : Real.sqrt 10 < 31623 / 10000 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  nlinarith [show (0 : ℝ) ≤ (5 + Real.sqrt 29) / 2 by positivity,
    show (0 : ℝ) ≤ 3 + Real.sqrt 10 by positivity]

/-- Comparison constant inequality `2 + Real.sqrt 5 ≤ (5 + Real.sqrt 29) / 2`. -/
theorem two_add_sqrt_five_le_five_add_sqrt_29_div_two :
    2 + Real.sqrt 5 ≤ (5 + Real.sqrt 29) / 2 := by
  have h5 : Real.sqrt 5 < 23 / 10 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have h29 : (5 : ℝ) < Real.sqrt 29 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end ScalarConsts

section MuGammaBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Upper bound `glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) ≤
(2 + Real.sqrt 5) * glaeserWhitneyGamma1 S α v` whenever `BddAbove` holds. -/
theorem glaeserWhitneyMu_le_two_add_sqrt_five_mul_gamma1 {S : Set H} {α : H → ℝ} {v : H → H}
    (hBdd : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| }) :
    glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) ≤
      (2 + Real.sqrt 5) * glaeserWhitneyGamma1 S α v := by
  set K₁ := glaeserWhitneyK1 S α v
  set K₂ := glaeserWhitneyK2 S v
  set Γ := glaeserWhitneyGamma1 S α v
  have hK₁_le := two_mul_glaeserWhitneyK1_le_glaeserWhitneyGamma1 hBdd
  have hK₂_le := glaeserWhitneyK2_le_glaeserWhitneyGamma1 hBdd
  have hK₁_nn := glaeserWhitneyK1_nonneg S α v
  have hK₂_nn := glaeserWhitneyK2_nonneg S v
  have hΓ_nn := glaeserWhitneyGamma1_nonneg S α v
  rw [glaeserWhitneyMu_def]
  have hsq : (2 * K₁ + K₂) ^ 2 + K₂ ^ 2 ≤ 5 * Γ ^ 2 := by
    have ha := pow_le_pow_left₀ (by linarith) (by linarith : 2 * K₁ + K₂ ≤ 2 * Γ) 2
    have hb := pow_le_pow_left₀ hK₂_nn hK₂_le 2
    linarith
  have hsqrt : Real.sqrt ((2 * K₁ + K₂) ^ 2 + K₂ ^ 2) ≤ Real.sqrt 5 * Γ := by
    calc Real.sqrt ((2 * K₁ + K₂) ^ 2 + K₂ ^ 2)
        ≤ Real.sqrt (5 * Γ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 5 * Γ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΓ_nn]
  linarith

/-- Upper bound `glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) ≤
((5 + Real.sqrt 29) / 2) * glaeserWhitneyGamma1 S α v` whenever `BddAbove` holds. -/
theorem glaeserWhitneyMu_le_five_add_sqrt_29_div_two_mul_gamma1 {S : Set H} {α : H → ℝ}
    {v : H → H}
    (hBdd : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA α v s₁ s₂ ^ 2 + glaeserWhitneyCoeffB v s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA α v s₁ s₂| }) :
    glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) ≤
      ((5 + Real.sqrt 29) / 2) * glaeserWhitneyGamma1 S α v :=
  (glaeserWhitneyMu_le_two_add_sqrt_five_mul_gamma1 hBdd).trans
    (mul_le_mul_of_nonneg_right two_add_sqrt_five_le_five_add_sqrt_29_div_two
      (glaeserWhitneyGamma1_nonneg S α v))

end MuGammaBounds

end Constants

/-! ### 2. Explicit convexified dual construction -/

section Construction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dual potential `Φ(p) = ψ(p) + (2 M)⁻¹ ‖p‖²` used in the explicit Glaeser–Whitney construction
for `M = 2 * μ` (`μ > 0`). -/
def glaeserWhitneyPotential (S : Set H) (α : H → ℝ) (v : H → H) (μ : ℝ) (p : H) : EReal :=
  let M : ℝ := 2 * μ
  (⨆ s : S,
    (((⟪v s.val + μ • s.val, s.val⟫ - (α s.val + (μ / 2) * ‖s.val‖ ^ 2) -
        (2 * M)⁻¹ * ‖v s.val + μ • s.val‖ ^ 2 +
        ⟪s.val - M⁻¹ • (v s.val + μ • s.val), p - (v s.val + μ • s.val)⟫ : ℝ) : EReal))) +
    (((2 * M)⁻¹ * ‖p‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Convex.glaeserWhitneyPotential`. -/
theorem glaeserWhitneyPotential_def (S : Set H) (α : H → ℝ) (v : H → H) (μ : ℝ) (p : H) :
    glaeserWhitneyPotential S α v μ p =
      (⨆ s : S,
        (((⟪v s.val + μ • s.val, s.val⟫ - (α s.val + (μ / 2) * ‖s.val‖ ^ 2) -
            (2 * (2 * μ))⁻¹ * ‖v s.val + μ • s.val‖ ^ 2 +
            ⟪s.val - (2 * μ)⁻¹ • (v s.val + μ • s.val), p - (v s.val + μ • s.val)⟫ : ℝ) : EReal))) +
        (((2 * (2 * μ))⁻¹ * ‖p‖ ^ 2 : ℝ) : EReal) := rfl

/-- Explicit convexified interpolant `F` associated with `K₁, K₂ : ℝ`: an affine function when
`glaeserWhitneyMu K₁ K₂ = 0`, and the Fenchel conjugate of `glaeserWhitneyPotential` when
`0 < glaeserWhitneyMu K₁ K₂`. -/
def glaeserWhitneyConvexExtensionWith (S : Set H) (α : H → ℝ) (v : H → H)
    (K₁ K₂ : ℝ) (x : H) : ℝ := by
  classical
  exact if glaeserWhitneyMu K₁ K₂ = 0 then
    let s₀ : H := if h : S.Nonempty then h.some else 0
    α s₀ + ⟪v s₀, x - s₀⟫
  else
    (TauCeti.fenchelConjugate (innerₗ H)
      (glaeserWhitneyPotential S α v (glaeserWhitneyMu K₁ K₂)) x).toReal

/-- Definitional unfolding of `Convex.glaeserWhitneyConvexExtensionWith`. -/
theorem glaeserWhitneyConvexExtensionWith_def (S : Set H) (α : H → ℝ) (v : H → H)
    (K₁ K₂ : ℝ) (x : H) :
    glaeserWhitneyConvexExtensionWith S α v K₁ K₂ x =
      (by
        classical
        exact if glaeserWhitneyMu K₁ K₂ = 0 then
          let s₀ : H := if h : S.Nonempty then h.some else 0
          α s₀ + ⟪v s₀, x - s₀⟫
        else
          (TauCeti.fenchelConjugate (innerₗ H)
            (glaeserWhitneyPotential S α v (glaeserWhitneyMu K₁ K₂)) x).toReal) := rfl

/-- Explicit Glaeser–Whitney interpolant `G x = F x - (μ / 2) * ‖x‖ ^ 2` with explicit bounds
`K₁, K₂ : ℝ`. -/
def glaeserWhitneyExtensionWith (S : Set H) (α : H → ℝ) (v : H → H)
    (K₁ K₂ : ℝ) (x : H) : ℝ :=
  glaeserWhitneyConvexExtensionWith S α v K₁ K₂ x - (glaeserWhitneyMu K₁ K₂ / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `Convex.glaeserWhitneyExtensionWith`. -/
theorem glaeserWhitneyExtensionWith_def (S : Set H) (α : H → ℝ) (v : H → H)
    (K₁ K₂ : ℝ) (x : H) :
    glaeserWhitneyExtensionWith S α v K₁ K₂ x =
      glaeserWhitneyConvexExtensionWith S α v K₁ K₂ x -
        (glaeserWhitneyMu K₁ K₂ / 2) * ‖x‖ ^ 2 := rfl

/-- Evaluation lemma for `Convex.glaeserWhitneyExtensionWith`. -/
@[simp, grind =]
theorem glaeserWhitneyExtensionWith_apply (S : Set H) (α : H → ℝ) (v : H → H)
    (K₁ K₂ : ℝ) (x : H) :
    glaeserWhitneyExtensionWith S α v K₁ K₂ x =
      glaeserWhitneyConvexExtensionWith S α v K₁ K₂ x -
        (glaeserWhitneyMu K₁ K₂ / 2) * ‖x‖ ^ 2 := rfl

/-- Canonical convexified Glaeser–Whitney extension using `K₁ = glaeserWhitneyK1 S α v` and
`K₂ = glaeserWhitneyK2 S v`. -/
def glaeserWhitneyConvexExtension (S : Set H) (α : H → ℝ) (v : H → H) (x : H) : ℝ :=
  glaeserWhitneyConvexExtensionWith S α v (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) x

/-- Definitional unfolding of `Convex.glaeserWhitneyConvexExtension`. -/
theorem glaeserWhitneyConvexExtension_def (S : Set H) (α : H → ℝ) (v : H → H) (x : H) :
    glaeserWhitneyConvexExtension S α v x =
      glaeserWhitneyConvexExtensionWith S α v
        (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) x := rfl

/-- Canonical Glaeser–Whitney $C^{1,1}$ extension using `K₁ = glaeserWhitneyK1 S α v` and
`K₂ = glaeserWhitneyK2 S v`. -/
def glaeserWhitneyExtension (S : Set H) (α : H → ℝ) (v : H → H) (x : H) : ℝ :=
  glaeserWhitneyExtensionWith S α v (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) x

/-- Definitional unfolding of `Convex.glaeserWhitneyExtension`. -/
theorem glaeserWhitneyExtension_def (S : Set H) (α : H → ℝ) (v : H → H) (x : H) :
    glaeserWhitneyExtension S α v x =
      glaeserWhitneyExtensionWith S α v
        (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) x := rfl

/-- Decomposition of `glaeserWhitneyExtension` in terms of `glaeserWhitneyConvexExtension`. -/
@[simp, grind =]
theorem glaeserWhitneyExtension_apply (S : Set H) (α : H → ℝ) (v : H → H) (x : H) :
    glaeserWhitneyExtension S α v x =
      glaeserWhitneyConvexExtension S α v x -
        (glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v) / 2) * ‖x‖ ^ 2 := rfl

private lemma iSup_add_coe_ereal {ι : Type*} (f : ι → EReal) (c : ℝ) :
    (⨆ i, f i) + (c : EReal) = ⨆ i, (f i + (c : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add (le_iSup f i) le_rfl)
  set R : EReal := ⨆ i, (f i + (c : EReal))
  induction hR : R using EReal.rec with
  | bot =>
    have hbot : ∀ i, f i = ⊥ := fun i ↦ by
      have hle : f i + (c : EReal) ≤ ⊥ := by
        rw [← hR]; exact le_iSup (fun j ↦ f j + (c : EReal)) i
      exact (EReal.add_eq_bot_iff.1 (le_bot_iff.1 hle)).resolve_right (EReal.coe_ne_bot c)
    rw [iSup_eq_bot.2 hbot, EReal.bot_add]
  | top => exact le_top
  | coe r =>
    have hle : ∀ i, f i ≤ ((r - c : ℝ) : EReal) := fun i ↦ by
      have hi : f i + (c : EReal) ≤ (r : EReal) := by
        rw [← hR]; exact le_iSup (fun j ↦ f j + (c : EReal)) i
      induction hfi : f i using EReal.rec with
      | bot => exact bot_le
      | top =>
        rw [hfi, EReal.top_add_coe] at hi
        exact absurd (top_le_iff.1 hi) (EReal.coe_ne_top r)
      | coe s =>
        rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
        rw [EReal.coe_le_coe_iff]; linarith
    have hadd := add_le_add (iSup_le hle) (le_rfl : (c : EReal) ≤ (c : EReal))
    rwa [← EReal.coe_add, sub_add_cancel] at hadd

private lemma add_coe_sub_coe_ereal (x : EReal) (c : ℝ) :
    x + (c : EReal) - (c : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right]

private lemma glaeserWhitney_swapped_identity (α : H → ℝ) (v : H → H) (μ : ℝ) (s₁ s₂ : H) :
    let αt : H → ℝ := fun s ↦ α s + (μ / 2) * ‖s‖ ^ 2
    let vt : H → H := fun s ↦ v s + μ • s
    αt s₁ - αt s₂ - ⟪vt s₂, s₁ - s₂⟫ =
      (α s₁ - α s₂ - ⟪v s₂, s₁ - s₂⟫) + (μ / 2) * ‖s₁ - s₂‖ ^ 2 := by
  intro αt vt
  have hnorm : ‖s₁‖ ^ 2 - ‖s₂‖ ^ 2 - 2 * ⟪s₂, s₁ - s₂⟫ = ‖s₁ - s₂‖ ^ 2 := by
    have hexp := norm_add_sq_real s₂ (s₁ - s₂)
    rw [add_sub_cancel] at hexp; linarith
  dsimp only [αt, vt]; rw [inner_add_left, real_inner_smul_left]
  linear_combination (μ / 2) * hnorm

private lemma glaeserWhitney_beta_diff_identity (α : H → ℝ) (v : H → H) (μ : ℝ) (s₁ s₂ : H) :
    let M : ℝ := 2 * μ
    let αt : H → ℝ := fun s ↦ α s + (μ / 2) * ‖s‖ ^ 2
    let vt : H → H := fun s ↦ v s + μ • s
    let β : H → ℝ := fun s ↦ ⟪vt s, s⟫ - αt s - (2 * M)⁻¹ * ‖vt s‖ ^ 2
    let w : H → H := fun s ↦ s - M⁻¹ • vt s
    β s₂ - (β s₁ + ⟪w s₁, vt s₂ - vt s₁⟫) =
      (αt s₁ - αt s₂ - ⟪vt s₂, s₁ - s₂⟫) - (2 * M)⁻¹ * ‖vt s₁ - vt s₂‖ ^ 2 := by
  intro M αt vt β w
  have hnorm : ‖vt s₂‖ ^ 2 - ‖vt s₁‖ ^ 2 - 2 * ⟪vt s₁, vt s₂ - vt s₁⟫ = ‖vt s₁ - vt s₂‖ ^ 2 := by
    have hexp := norm_add_sq_real (vt s₁) (vt s₂ - vt s₁)
    rw [add_sub_cancel, norm_sub_rev (vt s₂) (vt s₁)] at hexp; linarith
  dsimp only [β, w]
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    inner_sub_right, real_inner_comm (vt s₂) s₁, real_inner_comm s₁ (vt s₁)]
  by_cases hM : M = 0
  · simp [hM]; ring
  · rw [← hnorm, inner_sub_right]; field_simp [hM]; ring

private lemma glaeserWhitney_quad_lower_identity (α : H → ℝ) (v : H → H) (μ : ℝ) (s p : H) :
    let M : ℝ := 2 * μ
    let αt : H → ℝ := fun z ↦ α z + (μ / 2) * ‖z‖ ^ 2
    let vt : H → H := fun z ↦ v z + μ • z
    let β : H → ℝ := fun z ↦ ⟪vt z, z⟫ - αt z - (2 * M)⁻¹ * ‖vt z‖ ^ 2
    let w : H → H := fun z ↦ z - M⁻¹ • vt z
    β s + ⟪w s, p - vt s⟫ + (2 * M)⁻¹ * ‖p‖ ^ 2 =
      ⟪s, p⟫ - αt s + (2 * M)⁻¹ * ‖p - vt s‖ ^ 2 := by
  intro M αt vt β w
  have hnorm : ‖p - vt s‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, vt s⟫ + ‖vt s‖ ^ 2 :=
    norm_sub_sq_real p (vt s)
  dsimp only [β, w]
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_comm (vt s) s, real_inner_comm p (vt s), real_inner_self_eq_norm_sq]
  by_cases hM : M = 0
  · simp [hM]
  · rw [hnorm]; field_simp [hM]; ring

section SpecWithComplete

variable [CompleteSpace H]

/-- Full specification of the convexified Glaeser–Whitney extension
`glaeserWhitneyConvexExtensionWith` given nonnegative bounds `K₁, K₂` satisfying the
Glaeser–Whitney inequalities on `S`: `F` is globally convex, interpolates
`α s + (μ / 2) * ‖s‖ ^ 2` with gradient `v s + μ • s` on `S`, has `(2 * μ)`-Lipschitz gradient
`gradient F`, and `gradient F` is `(2 * μ)⁻¹`-cocoercive whenever `0 < μ`. -/
theorem glaeserWhitneyConvexExtensionWith_spec {S : Set H} (hSne : S.Nonempty)
    (α : H → ℝ) (v : H → H) {K₁ K₂ : ℝ} (hK₁_nn : 0 ≤ K₁) (hK₂_nn : 0 ≤ K₂)
    (hK₁ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| ≤ K₁ * ‖s₁ - s₂‖ ^ 2)
    (hK₂ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ‖v s₁ - v s₂‖ ≤ K₂ * ‖s₁ - s₂‖) :
    let μb := glaeserWhitneyMu K₁ K₂
    let F := glaeserWhitneyConvexExtensionWith S α v K₁ K₂
    ConvexOn ℝ Set.univ F ∧
      (∀ s ∈ S, F s = α s + (μb / 2) * ‖s‖ ^ 2 ∧ HasGradientAt F (v s + μb • s) s) ∧
      TauCeti.HasLipschitzGrad (2 * μb) F (gradient F) ∧
      (0 < μb → IsCocoercive (2 * μb)⁻¹ (gradient F)) := by
  intro μb F
  have hμ_nn : 0 ≤ μb := glaeserWhitneyMu_nonneg K₁ K₂
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have hμ0' : glaeserWhitneyMu K₁ K₂ = 0 := hμ0.symm
    obtain ⟨rfl, rfl⟩ := (glaeserWhitneyMu_eq_zero_iff hK₁_nn hK₂_nn).1 hμ0'
    let s₀ : H := hSne.some; have hs₀ : s₀ ∈ S := hSne.some_mem
    have hF_eq : F = fun x ↦ α s₀ + ⟪v s₀, x - s₀⟫ := by
      ext x; simp [F, glaeserWhitneyConvexExtensionWith, hμ0', hSne, s₀]
    have hv_const : ∀ s ∈ S, v s = v s₀ := fun s hs ↦ by
      have hle := hK₂ s hs s₀ hs₀; rw [zero_mul] at hle
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
    have hα_aff : ∀ s ∈ S, α s = α s₀ + ⟪v s₀, s - s₀⟫ := fun s hs ↦ by
      have hle := hK₁ s₀ hs₀ s hs; rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hle; linarith
    have hF_grad : ∀ x : H, HasGradientAt F (v s₀) x := fun x ↦ by
      rw [hF_eq, hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun y : H ↦ α s₀ + ⟪v s₀, y - s₀⟫) (innerSL ℝ (v s₀)) x :=
        ((innerSL ℝ (v s₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const s₀)).const_add (α s₀)
      have hdual : innerSL ℝ (v s₀) = InnerProductSpace.toDual ℝ H (v s₀) := by ext y; simp
      rwa [← hdual]
    have hgrad_eq : gradient F = fun _ ↦ v s₀ := funext fun x ↦ (hF_grad x).gradient
    refine ⟨?_, fun s hs ↦ ⟨?_, ?_⟩, ?_, fun hlt ↦ absurd hμ0' hlt.ne'⟩
    · rw [hF_eq, show (fun x : H ↦ α s₀ + ⟪v s₀, x - s₀⟫) =
          fun x ↦ ⟪v s₀, x⟫ + (α s₀ - ⟪v s₀, s₀⟫) from funext fun x ↦ by
        rw [inner_sub_right]; ring]
      exact ((innerSL ℝ (v s₀)).toLinearMap.convexOn convex_univ).add
        (convexOn_const _ convex_univ)
    · rw [hF_eq, hα_aff s hs]; dsimp only [μb]; rw [hμ0']; simp
    · rw [hv_const s hs]; dsimp only [μb]; rw [hμ0', zero_smul, add_zero]; exact hF_grad s
    · refine ⟨by linarith, fun x ↦ ?_, fun x y ↦ ?_⟩
      · rw [hgrad_eq]
        have hfd := (hF_grad x).hasFDerivAt
        have hdual : InnerProductSpace.toDual ℝ H (v s₀) = innerSL ℝ (v s₀) := by ext y; simp
        rwa [← hdual]
      · rw [hgrad_eq, sub_self, norm_zero]; positivity
  · have hμ_ne : μb ≠ 0 := hμ_pos.ne'
    let M : ℝ := 2 * μb; have hM_pos : 0 < M := by positivity
    let αt : H → ℝ := fun s ↦ α s + (μb / 2) * ‖s‖ ^ 2
    let vt : H → H := fun s ↦ v s + μb • s
    let β : H → ℝ := fun s ↦ ⟪vt s, s⟫ - αt s - (2 * M)⁻¹ * ‖vt s‖ ^ 2
    let w : H → H := fun s ↦ s - M⁻¹ • vt s
    let ψ : H → EReal := fun p ↦ ⨆ s : S, ((β s.val + ⟪w s.val, p - vt s.val⟫ : ℝ) : EReal)
    let Φ : H → EReal := glaeserWhitneyPotential S α v μb
    have hΦ_eq : ∀ p : H, Φ p = ψ p + (((2 * M)⁻¹ * ‖p‖ ^ 2 : ℝ) : EReal) := fun _ ↦ rfl
    have hF_eq : F = fun x ↦ (TauCeti.fenchelConjugate (innerₗ H) Φ x).toReal := by
      ext x; dsimp only [F, Φ, M, μb]
      simp [glaeserWhitneyConvexExtensionWith, show glaeserWhitneyMu K₁ K₂ ≠ 0 from hμ_ne]
    have hbeta_le : ∀ s₁ ∈ S, ∀ s₂ ∈ S, β s₁ + ⟪w s₁, vt s₂ - vt s₁⟫ ≤ β s₂ := by
      intro s₁ hs₁ s₂ hs₂
      have hsw := glaeserWhitney_swapped_identity α v μb s₁ s₂
      have hk1_low : -K₁ * ‖s₁ - s₂‖ ^ 2 ≤ α s₁ - α s₂ - ⟪v s₂, s₁ - s₂⟫ := by
        have habs := hK₁ s₂ hs₂ s₁ hs₁; rw [norm_sub_rev s₂ s₁] at habs
        linarith [(abs_le.1 habs).1]
      have hlow1 : (μb / 2 - K₁) * ‖s₁ - s₂‖ ^ 2 ≤ αt s₁ - αt s₂ - ⟪vt s₂, s₁ - s₂⟫ := by
        change (μb / 2 - K₁) * ‖s₁ - s₂‖ ^ 2 ≤
          (α s₁ + (μb / 2) * ‖s₁‖ ^ 2) - (α s₂ + (μb / 2) * ‖s₂‖ ^ 2) - ⟪v s₂ + μb • s₂, s₁ - s₂⟫
        linarith [hsw]
      have hvt_lip : ‖vt s₁ - vt s₂‖ ≤ (K₂ + μb) * ‖s₁ - s₂‖ := by
        have hdiff : vt s₁ - vt s₂ = (v s₁ - v s₂) + μb • (s₁ - s₂) := by
          dsimp only [vt]; module
        rw [hdiff]
        calc ‖(v s₁ - v s₂) + μb • (s₁ - s₂)‖
            ≤ ‖v s₁ - v s₂‖ + ‖μb • (s₁ - s₂)‖ := norm_add_le _ _
          _ ≤ K₂ * ‖s₁ - s₂‖ + μb * ‖s₁ - s₂‖ := by
              rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
              exact add_le_add (hK₂ s₁ hs₁ s₂ hs₂) le_rfl
          _ = (K₂ + μb) * ‖s₁ - s₂‖ := by ring
      have hquad_upp : (2 * M)⁻¹ * ‖vt s₁ - vt s₂‖ ^ 2 ≤ (μb / 2 - K₁) * ‖s₁ - s₂‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hvt_lip 2
        calc (2 * M)⁻¹ * ‖vt s₁ - vt s₂‖ ^ 2
            ≤ (2 * M)⁻¹ * ((K₂ + μb) * ‖s₁ - s₂‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((K₂ + μb) ^ 2 / (2 * M)) * ‖s₁ - s₂‖ ^ 2 := by ring
          _ = (μb / 2 - K₁) * ‖s₁ - s₂‖ ^ 2 := by rw [glaeserWhitneyMu_half_sub_eq hμ_pos]
      have hbd := glaeserWhitney_beta_diff_identity α v μb s₁ s₂
      change β s₂ - (β s₁ + ⟪w s₁, vt s₂ - vt s₁⟫) =
        (αt s₁ - αt s₂ - ⟪vt s₂, s₁ - s₂⟫) - (2 * M)⁻¹ * ‖vt s₁ - vt s₂‖ ^ 2 at hbd
      linarith
    have hpsi_val : ∀ s ∈ S, ψ (vt s) = (β s : EReal) := fun s hs ↦ by
      refine le_antisymm (iSup_le fun t ↦ EReal.coe_le_coe_iff.2
          (hbeta_le t.val t.property s hs)) ?_
      have hle := le_iSup (fun t : S ↦ ((β t.val + ⟪w t.val, vt s - vt t.val⟫ : ℝ) : EReal)) ⟨s, hs⟩
      simpa [ψ] using hle
    have hPhi_val : ∀ s ∈ S, Φ (vt s) = ((⟪s, vt s⟫ - αt s : ℝ) : EReal) := fun s hs ↦ by
      rw [hΦ_eq, hpsi_val s hs, ← EReal.coe_add]; congr 1
      have hlow := glaeserWhitney_quad_lower_identity α v μb s (vt s)
      dsimp only [M, αt, vt, β, w] at hlow ⊢
      simpa [sub_self, inner_zero_right, norm_zero] using hlow
    have hPhi_ge : ∀ s ∈ S, ∀ p : H, ((⟪s, p⟫ - αt s : ℝ) : EReal) ≤ Φ p := fun s hs p ↦ by
      have hle_psi : ((β s + ⟪w s, p - vt s⟫ : ℝ) : EReal) ≤ ψ p :=
        le_iSup (fun t : S ↦ ((β t.val + ⟪w t.val, p - vt t.val⟫ : ℝ) : EReal)) ⟨s, hs⟩
      have hlow : β s + ⟪w s, p - vt s⟫ + (2 * M)⁻¹ * ‖p‖ ^ 2 =
          ⟪s, p⟫ - αt s + (2 * M)⁻¹ * ‖p - vt s‖ ^ 2 :=
        glaeserWhitney_quad_lower_identity α v μb s p
      have hnn : ⟪s, p⟫ - αt s ≤ ⟪s, p⟫ - αt s + (2 * M)⁻¹ * ‖p - vt s‖ ^ 2 := by
        linarith [show 0 ≤ (2 * M)⁻¹ * ‖p - vt s‖ ^ 2 by positivity]
      calc ((⟪s, p⟫ - αt s : ℝ) : EReal)
          ≤ ((⟪s, p⟫ - αt s + (2 * M)⁻¹ * ‖p - vt s‖ ^ 2 : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.2 hnn
        _ = ((β s + ⟪w s, p - vt s⟫ : ℝ) : EReal) + (((2 * M)⁻¹ * ‖p‖ ^ 2 : ℝ) : EReal) := by
            rw [← hlow, ← EReal.coe_add]
        _ ≤ Φ p := add_le_add hle_psi le_rfl
    have hs_sub : ∀ s ∈ S, s ∈ TauCeti.subdifferential (innerₗ H) Φ (vt s) := fun s hs ↦ by
      rw [TauCeti.mem_subdifferential_iff, hPhi_val s hs]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun p ↦ ?_⟩
      rw [innerₗ_apply_apply, ← EReal.coe_add,
        show ⟪s, vt s⟫ - αt s + ⟪p - vt s, s⟫ = ⟪s, p⟫ - αt s by
          rw [inner_sub_left, real_inner_comm p s, real_inner_comm (vt s) s]; ring]
      exact hPhi_ge s hs p
    have hprop : VariationalAnalysis.IsProperPotential Φ := by
      obtain ⟨s₀, hs₀⟩ := hSne
      refine ⟨fun p hbot ↦ ?_, vt s₀, by rw [hPhi_val s₀ hs₀]; exact EReal.coe_ne_top _⟩
      have hle := hPhi_ge s₀ hs₀ p; rw [hbot, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    have hpsi_conv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2} := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hq₁ hq₂ ⊢
      refine iSup_le fun s ↦ ?_
      have hs₁ := EReal.coe_le_coe_iff.1 <|
        (le_iSup (fun t : S ↦ ((β t.val + ⟪w t.val, q₁.1 - vt t.val⟫ : ℝ) : EReal)) s).trans hq₁
      have hs₂ := EReal.coe_le_coe_iff.1 <|
        (le_iSup (fun t : S ↦ ((β t.val + ⟪w t.val, q₂.1 - vt t.val⟫ : ℝ) : EReal)) s).trans hq₂
      rw [EReal.coe_le_coe_iff, show (a • q₁.1 + b • q₂.1) - vt s.val =
          a • (q₁.1 - vt s.val) + b • (q₂.1 - vt s.val) by
        calc a • q₁.1 + b • q₂.1 - vt s.val
            = a • q₁.1 + b • q₂.1 - (a + b) • vt s.val := by rw [hab, one_smul]
          _ = a • (q₁.1 - vt s.val) + b • (q₂.1 - vt s.val) := by module,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hsum : β s.val = a * β s.val + b * β s.val := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hs₁ ha, mul_le_mul_of_nonneg_left hs₂ hb]
    have hstr : VariationalAnalysis.IsStronglyConvexWith M⁻¹ Φ := by
      rw [VariationalAnalysis.isStronglyConvexWith_iff]
      rwa [show {q : H × ℝ | Φ q.1 - (((M⁻¹ / 2) * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤ q.2} =
          {q : H × ℝ | ψ q.1 ≤ q.2} from Set.ext fun q ↦ by
        simp only [mem_ofPred_eq]
        rw [hΦ_eq q.1, show M⁻¹ / 2 = (2 * M)⁻¹ by ring, add_coe_sub_coe_ereal]]
    have hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2} :=
      hstr.convex_epigraph (inv_nonneg.2 hM_pos.le)
    have hlsc : LowerSemicontinuous Φ := by
      have : Nonempty S := hSne.to_subtype
      have hPhi_sup : Φ = fun p ↦ ⨆ s : S,
          (((β s.val + ⟪w s.val, p - vt s.val⟫ + (2 * M)⁻¹ * ‖p‖ ^ 2 : ℝ) : EReal)) := by
        ext p; rw [hΦ_eq p]; dsimp only [ψ]; rw [iSup_add_coe_ereal]
        exact iSup_congr fun s ↦ by rw [← EReal.coe_add]
      rw [hPhi_sup]
      refine lowerSemicontinuous_iSup fun s ↦ Continuous.lowerSemicontinuous <|
        continuous_coe_real_ereal.comp <| (continuous_const.add <|
          Continuous.inner continuous_const (continuous_id.sub continuous_const)).add
            (continuous_const.mul (continuous_norm.pow 2))
    obtain ⟨hfin, hgrad_all, hLip_F, hsub_sing, hcoc, _⟩ :=
      VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
        hprop hconv hlsc (inv_pos.2 hM_pos) hstr
    rw [inv_inv] at hLip_F
    have hF_conv : ConvexOn ℝ Set.univ F := by
      have hdom : {x : H | TauCeti.fenchelConjugate (innerₗ H) Φ x ≠ ⊤} = Set.univ :=
        Set.eq_univ_of_forall hfin
      have hc := TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) Φ)
        (fun x ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) hprop.exists_ne_top.choose_spec x)
      rwa [hdom, ← hF_eq] at hc
    refine ⟨hF_conv, fun s hs ↦ ⟨?_, ?_⟩, ?_, fun _ ↦ ?_⟩
    · have hfc := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) (hs_sub s hs)
      rw [innerₗ_apply_apply, hPhi_val s hs, real_inner_comm (vt s) s, ← EReal.coe_sub,
        sub_sub_cancel] at hfc
      rw [hF_eq]; change (TauCeti.fenchelConjugate (innerₗ H) Φ s).toReal = αt s
      rw [hfc, EReal.toReal_coe]
    · have hrec := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
        (innerₗ H) (hs_sub s hs)
      have hflip : (innerₗ H).flip = innerₗ H := by ext x y; exact real_inner_comm x y
      rw [hflip, hsub_sing s, mem_singleton_iff] at hrec
      rw [hF_eq]
      change HasGradientAt (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) Φ y).toReal) (vt s) s
      rw [hrec]; exact hgrad_all s
    · simpa only [← hF_eq, M] using hLip_F
    · simpa only [← hF_eq, M] using hcoc

/-- Full specification of the explicit Glaeser–Whitney interpolant `glaeserWhitneyExtensionWith`
given nonnegative bounds `K₁, K₂` satisfying the Glaeser–Whitney inequalities on `S`. -/
theorem glaeserWhitneyExtensionWith_spec {S : Set H} (hSne : S.Nonempty)
    (α : H → ℝ) (v : H → H) {K₁ K₂ : ℝ} (hK₁_nn : 0 ≤ K₁) (hK₂_nn : 0 ≤ K₂)
    (hK₁ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| ≤ K₁ * ‖s₁ - s₂‖ ^ 2)
    (hK₂ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ‖v s₁ - v s₂‖ ≤ K₂ * ‖s₁ - s₂‖) :
    let μb := glaeserWhitneyMu K₁ K₂
    let G := glaeserWhitneyExtensionWith S α v K₁ K₂
    (∀ s ∈ S, G s = α s ∧ HasGradientAt G (v s) s) ∧
      TauCeti.HasLipschitzGrad μb G (gradient G) := by
  intro μb G
  let F := glaeserWhitneyConvexExtensionWith S α v K₁ K₂
  have hμ_nn : 0 ≤ μb := glaeserWhitneyMu_nonneg K₁ K₂
  obtain ⟨_, hF_interp, hF_Lip, hF_coc⟩ :=
    glaeserWhitneyConvexExtensionWith_spec hSne α v hK₁_nn hK₂_nn hK₁ hK₂
  have hG_grad : ∀ x : H, HasGradientAt G (gradient F x - μb • x) x := fun x ↦ by
    have hsub := (hF_Lip.hasFDerivAt x).sub
      ((TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H) hμ_nn).hasFDerivAt x)
    have hlin : innerSL ℝ (gradient F x) - innerSL ℝ (μb • x) =
        InnerProductSpace.toDual ℝ H (gradient F x - μb • x) := by ext y; simp
    rw [hlin] at hsub
    exact hasGradientAt_iff_hasFDerivAt.2 hsub
  have hgrad_G : ∀ x : H, gradient G x = gradient F x - μb • x := fun x ↦ (hG_grad x).gradient
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, hμ_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only [G]; rw [glaeserWhitneyExtensionWith_apply, (hF_interp s hs).1]; ring
  · have hFs := (hF_interp s hs).2
    have heq : gradient F s - μb • s = v s := by rw [hFs.gradient]; abel
    rw [← heq]; exact hG_grad s
  · have hfd := (hG_grad x).hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ H (gradient F x - μb • x) =
        innerSL ℝ (gradient G x) := by ext y; simp [hgrad_G x]
    rwa [hdual] at hfd
  · rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
    · have hF_lip0 := hF_Lip.lipschitz x y
      dsimp only [μb] at hμ0
      rw [← hμ0, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hF_lip0
      rw [hgrad_G x, hgrad_G y]
      dsimp only [μb, F] at hF_lip0 ⊢
      simp only [← hμ0, zero_smul, sub_zero, zero_mul, hF_lip0, sub_self, norm_zero, le_refl]
    · have hcoc := hF_coc hμ_pos x y
      have hcoc' : ‖gradient F x - gradient F y‖ ^ 2 ≤
          2 * μb * ⟪gradient F x - gradient F y, x - y⟫ := by
        have hmul := mul_le_mul_of_nonneg_left hcoc (by positivity : 0 ≤ 2 * μb)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * μb ≠ 0), one_mul] at hmul
      have hsq : ‖gradient G x - gradient G y‖ ^ 2 ≤ μb ^ 2 * ‖x - y‖ ^ 2 := by
        rw [hgrad_G x, hgrad_G y,
          show (gradient F x - μb • x) - (gradient F y - μb • y) =
            (gradient F x - gradient F y) - μb • (x - y) by module,
          norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ_pos.le,
          mul_pow]
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hμ_pos.le (norm_nonneg _))
        (by rw [← sq, ← sq, mul_pow]; exact hsq)

end SpecWithComplete

end Construction

/-! ### 3. Almost-minimality and $\Gamma_1(\mathbb{H}, G, \nabla G) = \mathrm{Lip}(\nabla G)$ -/

section AlmostMinimal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma glaeserWhitneyGamma1_term_le_of_hasLipschitzGrad {L : ℝ} {G : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L G g) {x y : H} (hne : x ≠ y) :
    Real.sqrt (glaeserWhitneyCoeffA G g x y ^ 2 + glaeserWhitneyCoeffB g x y ^ 2) +
      |glaeserWhitneyCoeffA G g x y| ≤ L := by
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hnx : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hn
  rcases hLip.nonneg.eq_or_lt with rfl | hL_pos
  · have hgx : g x = g y := by
      have hle := hLip.lipschitz x y; rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle
    have hGx : |G y - G x - ⟪g x, y - x⟫| ≤ 0 := by simpa using hLip.abs_sub_sub_inner_le x y
    have hGy : G y - G x = ⟪g x, y - x⟫ := sub_eq_zero.1 (abs_nonpos_iff.1 hGx)
    have hA0 : glaeserWhitneyCoeffA G g x y = 0 := by
      rw [glaeserWhitneyCoeffA_def]
      have hnum : 2 * (G x - G y) + ⟪g x + g y, y - x⟫ = 0 := by
        rw [← hgx, ← two_smul ℝ (g x), real_inner_smul_left, ← hGy]; ring
      rw [hnum, zero_div]
    have hB0 : glaeserWhitneyCoeffB g x y = 0 := by
      rw [glaeserWhitneyCoeffB_def, hgx, sub_self, norm_zero, zero_div]
    simp [hA0, hB0]
  · set A : ℝ := glaeserWhitneyCoeffA G g x y
    set B : ℝ := glaeserWhitneyCoeffB g x y
    set t : ℝ := if 0 ≤ A then (2 * L)⁻¹ else -(2 * L)⁻¹
    set z : H := (1 / 2 : ℝ) • (x + y) + t • (g x - g y)
    have hzx : z - x = t • (g x - g y) + (1 / 2 : ℝ) • (y - x) := by dsimp only [z]; module
    have hzy : z - y = t • (g x - g y) - (1 / 2 : ℝ) • (y - x) := by dsimp only [z]; module
    have hcomb : |2 * ((G z - G y - ⟪g y, z - y⟫) - (G z - G x - ⟪g x, z - x⟫))| ≤
        L * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) := by
      have h1 := (abs_sub _ _).trans (add_le_add (hLip.abs_sub_sub_inner_le y z)
        (hLip.abs_sub_sub_inner_le x z))
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul] at h2
      linarith
    have hlhs_id : 2 * ((G z - G y - ⟪g y, z - y⟫) - (G z - G x - ⟪g x, z - x⟫)) =
        2 * (G x - G y) + ⟪g x + g y, y - x⟫ + 2 * t * ‖g x - g y‖ ^ 2 := by
      rw [hzx, hzy, inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, inner_add_left,
        ← real_inner_self_eq_norm_sq, inner_sub_left]
      ring
    have hrhs_id : ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + 2 * t ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [hzx, hzy, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, mul_pow, sq_abs,
        norm_sub_rev y x]
      ring
    rw [hlhs_id, hrhs_id] at hcomb
    have hdiv : |A + 2 * t * B ^ 2| ≤ L / 2 + 2 * L * t ^ 2 * B ^ 2 := by
      have hid1 : (2 * (G x - G y) + ⟪g x + g y, y - x⟫ + 2 * t * ‖g x - g y‖ ^ 2) /
          ‖x - y‖ ^ 2 = A + 2 * t * B ^ 2 := by
        dsimp only [A, B, glaeserWhitneyCoeffA, glaeserWhitneyCoeffB]; rw [div_pow, add_div]
        congr 1; ring
      have hid2 : L * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2 + 2 * t ^ 2 * ‖g x - g y‖ ^ 2) / ‖x - y‖ ^ 2 =
          L / 2 + 2 * L * t ^ 2 * B ^ 2 := by
        dsimp only [B, glaeserWhitneyCoeffB]; rw [div_pow]; field_simp [hn.ne']
      have h1 := div_le_div_of_nonneg_right hcomb hnx.le
      conv_lhs at h1 => rw [← abs_of_pos hnx, ← abs_div]
      rwa [hid1, hid2] at h1
    have ht2 : 2 * L * t ^ 2 = (2 * L)⁻¹ := by
      dsimp only [t]; split_ifs <;> field_simp [hL_pos.ne']
    have hB_nn : 0 ≤ B := glaeserWhitneyCoeffB_nonneg g x y
    have tabs_eq : |A + 2 * t * B ^ 2| = |A| + L⁻¹ * B ^ 2 := by
      dsimp only [t]; split_ifs with hA
      · rw [abs_of_nonneg (by positivity), abs_of_nonneg hA]; field_simp [hL_pos.ne']
      · have hA_neg : A < 0 := not_le.1 hA
        have hneg : A + 2 * -(2 * L)⁻¹ * B ^ 2 < 0 := by
          linarith [show 0 ≤ (2 * L)⁻¹ * B ^ 2 by positivity]
        rw [abs_of_neg hneg, abs_of_neg hA_neg]; field_simp [hL_pos.ne']; ring
    rw [ht2, tabs_eq] at hdiv
    have hkey : |A| + (2 * L)⁻¹ * B ^ 2 ≤ L / 2 := by
      have hid : L⁻¹ * B ^ 2 - (2 * L)⁻¹ * B ^ 2 = (2 * L)⁻¹ * B ^ 2 := by
        field_simp [hL_pos.ne']; ring
      linarith
    have hLA_nn : 0 ≤ L - |A| := by linarith [show 0 ≤ (2 * L)⁻¹ * B ^ 2 by positivity]
    have hsq : A ^ 2 + B ^ 2 ≤ (L - |A|) ^ 2 := by
      have h2L : 2 * L * |A| + B ^ 2 ≤ L ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 * L)
        have h2 : 2 * L * (|A| + (2 * L)⁻¹ * B ^ 2) = 2 * L * |A| + B ^ 2 := by
          field_simp [hL_pos.ne']
        linarith [show 2 * L * (L / 2) = L ^ 2 by ring]
      nlinarith [sq_abs A]
    have hsqrt : Real.sqrt (A ^ 2 + B ^ 2) ≤ L - |A| := by
      calc Real.sqrt (A ^ 2 + B ^ 2)
          ≤ Real.sqrt ((L - |A|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = L - |A| := Real.sqrt_sq hLA_nn
    linarith

/-- If `G` has `L`-Lipschitz gradient `g`, then the `glaeserWhitneyGamma1` modulus set over
`Set.univ` is bounded above by `L`. -/
theorem bddAbove_glaeserWhitneyGamma1Set_univ_of_hasLipschitzGrad {L : ℝ} {G : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L G g) :
    BddAbove { r : ℝ | ∃ s₁ ∈ (Set.univ : Set H), ∃ s₂ ∈ (Set.univ : Set H), s₁ ≠ s₂ ∧
      r = Real.sqrt (glaeserWhitneyCoeffA G g s₁ s₂ ^ 2 + glaeserWhitneyCoeffB g s₁ s₂ ^ 2) +
        |glaeserWhitneyCoeffA G g s₁ s₂| } := by
  refine ⟨L, ?_⟩; rintro r ⟨x, _, y, _, hne, rfl⟩
  exact glaeserWhitneyGamma1_term_le_of_hasLipschitzGrad hLip hne

/-- Every $C^{1,1}_L$ function `G` with gradient field `g` satisfies
`glaeserWhitneyGamma1 Set.univ G g ≤ L`. -/
theorem glaeserWhitneyGamma1_le_of_hasLipschitzGrad {L : ℝ} {G : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L G g) :
    glaeserWhitneyGamma1 (Set.univ : Set H) G g ≤ L := by
  refine Real.sSup_le ?_ hLip.nonneg; rintro r ⟨x, _, y, _, hne, rfl⟩
  exact glaeserWhitneyGamma1_term_le_of_hasLipschitzGrad hLip hne

/-- Exact identification $\Gamma_1(\mathbb{H}, G, g) = \mathrm{Lip}(g)$ for any `HasLipschitzGrad`
pair `(G, g)`. -/
theorem glaeserWhitneyGamma1_univ_eq_gradLipConst_of_hasLipschitzGrad {L : ℝ} {G : H → ℝ}
    {g : H → H} (hLip : TauCeti.HasLipschitzGrad L G g) :
    glaeserWhitneyGamma1 (Set.univ : Set H) G g = gradLipConst g := by
  have hBddG := bddAbove_glaeserWhitneyGamma1Set_univ_of_hasLipschitzGrad hLip
  have hBddL := bddAbove_gradLipConstSet_of_hasLipschitzGrad hLip
  refine le_antisymm ?_ ?_
  · refine glaeserWhitneyGamma1_le_of_hasLipschitzGrad
      ⟨gradLipConst_nonneg g, hLip.hasFDerivAt, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hxy))).1
        (le_csSup hBddL ⟨x, y, hxy, rfl⟩)
  · refine Real.sSup_le ?_ (glaeserWhitneyGamma1_nonneg Set.univ G g)
    rintro r ⟨x, y, hne, rfl⟩
    have hmem : Real.sqrt (glaeserWhitneyCoeffA G g x y ^ 2 + glaeserWhitneyCoeffB g x y ^ 2) +
        |glaeserWhitneyCoeffA G g x y| ≤ glaeserWhitneyGamma1 (Set.univ : Set H) G g :=
      le_csSup hBddG ⟨x, mem_univ x, y, mem_univ y, hne, rfl⟩
    have hB := glaeserWhitney_coeffB_le_gamma1_term G g x y
    rw [← glaeserWhitneyCoeffB_def]
    linarith

section HilbertAlmostMinimal

variable [CompleteSpace H]

/-- Exact identification $\Gamma_1(\mathbb{H}, G, \nabla G) = \mathrm{Lip}(\nabla G)$ for any
$C^{1,1}_L$ function `G` on a Hilbert space. -/
theorem glaeserWhitneyGamma1_univ_eq_gradLipConst {L : ℝ} {G : H → ℝ}
    (hLip : TauCeti.HasLipschitzGrad L G (gradient G)) :
    glaeserWhitneyGamma1 (Set.univ : Set H) G (gradient G) = gradLipConst (gradient G) :=
  glaeserWhitneyGamma1_univ_eq_gradLipConst_of_hasLipschitzGrad hLip

/-- **The $C^{1,1}$ Glaeser–Whitney almost-minimal extension theorem**: given nonempty `S ⊆ H` with
bounded Glaeser–Whitney quotient sets on `S`, the explicit convexified conjugate extension
`F = glaeserWhitneyConvexExtension S α v` and its quadratic de-convexification
`G = glaeserWhitneyExtension S α v` satisfy full interpolation, `HasLipschitzGrad` bounds, and
almost-minimality
$\Gamma_1(S, \alpha, v) \le \Gamma_1(\mathbb{H}, G, \nabla G) = \mathrm{Lip}(\nabla G) \le
\frac{5 + \sqrt{29}}{2}\,\Gamma_1(S, \alpha, v)$. -/
theorem glaeserWhitney_extension_almostMinimal {S : Set H} (hSne : S.Nonempty)
    (α : H → ℝ) (v : H → H)
    (hBdd1 : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 })
    (hBdd2 : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ }) :
    let μb := glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v)
    let F := glaeserWhitneyConvexExtension S α v
    let G := glaeserWhitneyExtension S α v
    ConvexOn ℝ Set.univ F ∧
      (∀ s ∈ S, F s = α s + (μb / 2) * ‖s‖ ^ 2 ∧ HasGradientAt F (v s + μb • s) s) ∧
      TauCeti.HasLipschitzGrad (2 * μb) F (gradient F) ∧
      (∀ x : H, G x = F x - (μb / 2) * ‖x‖ ^ 2) ∧
      (∀ s ∈ S, G s = α s ∧ HasGradientAt G (v s) s) ∧
      TauCeti.HasLipschitzGrad μb G (gradient G) ∧
      glaeserWhitneyGamma1 S α v ≤ glaeserWhitneyGamma1 (Set.univ : Set H) G (gradient G) ∧
      glaeserWhitneyGamma1 (Set.univ : Set H) G (gradient G) = gradLipConst (gradient G) ∧
      gradLipConst (gradient G) ≤ ((5 + Real.sqrt 29) / 2) * glaeserWhitneyGamma1 S α v := by
  intro μb F G
  set K₁ := glaeserWhitneyK1 S α v; set K₂ := glaeserWhitneyK2 S v
  have hK₁_nn := glaeserWhitneyK1_nonneg S α v; have hK₂_nn := glaeserWhitneyK2_nonneg S v
  have hK₁ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| ≤ K₁ * ‖s₁ - s₂‖ ^ 2 := by
    intro s₁ hs₁ s₂ hs₂; by_cases hne : s₁ = s₂
    · subst hne; simp
    · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))).1
        (le_csSup hBdd1 ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩)
  have hK₂ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ‖v s₁ - v s₂‖ ≤ K₂ * ‖s₁ - s₂‖ := by
    intro s₁ hs₁ s₂ hs₂; by_cases hne : s₁ = s₂
    · subst hne; simp
    · exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).1
        (le_csSup hBdd2 ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩)
  obtain ⟨hF_conv, hF_interp, hF_Lip, _⟩ :=
    glaeserWhitneyConvexExtensionWith_spec hSne α v hK₁_nn hK₂_nn hK₁ hK₂
  obtain ⟨hG_interp, hG_Lip⟩ := glaeserWhitneyExtensionWith_spec hSne α v hK₁_nn hK₂_nn hK₁ hK₂
  have hBddG1 := bddAbove_glaeserWhitneyGamma1Set_iff.2 ⟨hBdd1, hBdd2⟩
  have hBdd_univ := bddAbove_glaeserWhitneyGamma1Set_univ_of_hasLipschitzGrad hG_Lip
  have hGamma_le :
      glaeserWhitneyGamma1 S α v ≤ glaeserWhitneyGamma1 (Set.univ : Set H) G (gradient G) := by
    refine Real.sSup_le ?_ (glaeserWhitneyGamma1_nonneg Set.univ G (gradient G))
    rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    have h1 := hG_interp s₁ hs₁; have h2 := hG_interp s₂ hs₂
    have hs1e : G s₁ = α s₁ := h1.1
    have hs2e : G s₂ = α s₂ := h2.1
    have hgs1 : gradient G s₁ = v s₁ := h1.2.gradient
    have hgs2 : gradient G s₂ = v s₂ := h2.2.gradient
    have hA_eq : glaeserWhitneyCoeffA G (gradient G) s₁ s₂ = glaeserWhitneyCoeffA α v s₁ s₂ := by
      rw [glaeserWhitneyCoeffA_def, glaeserWhitneyCoeffA_def, hs1e, hs2e, hgs1, hgs2]
    have hB_eq : glaeserWhitneyCoeffB (gradient G) s₁ s₂ = glaeserWhitneyCoeffB v s₁ s₂ := by
      rw [glaeserWhitneyCoeffB_def, glaeserWhitneyCoeffB_def, hgs1, hgs2]
    rw [← hA_eq, ← hB_eq]
    exact le_csSup hBdd_univ ⟨s₁, mem_univ s₁, s₂, mem_univ s₂, hne, rfl⟩
  refine ⟨hF_conv, hF_interp, hF_Lip, fun _ ↦ rfl, hG_interp, hG_Lip, hGamma_le,
    glaeserWhitneyGamma1_univ_eq_gradLipConst hG_Lip,
    (gradLipConst_le_of_hasLipschitzGrad hG_Lip).trans
      (glaeserWhitneyMu_le_five_add_sqrt_29_div_two_mul_gamma1 hBddG1)⟩

/-- Specialization of `glaeserWhitney_extension_almostMinimal` to finite nonempty subsets `S ⊆ H`,
where quotient boundedness holds automatically. -/
theorem glaeserWhitney_extension_almostMinimal_of_finite {S : Set H} (hSne : S.Nonempty)
    (hSfin : S.Finite) (α : H → ℝ) (v : H → H) :
    let μb := glaeserWhitneyMu (glaeserWhitneyK1 S α v) (glaeserWhitneyK2 S v)
    let F := glaeserWhitneyConvexExtension S α v
    let G := glaeserWhitneyExtension S α v
    ConvexOn ℝ Set.univ F ∧
      (∀ s ∈ S, F s = α s + (μb / 2) * ‖s‖ ^ 2 ∧ HasGradientAt F (v s + μb • s) s) ∧
      TauCeti.HasLipschitzGrad (2 * μb) F (gradient F) ∧
      (∀ x : H, G x = F x - (μb / 2) * ‖x‖ ^ 2) ∧
      (∀ s ∈ S, G s = α s ∧ HasGradientAt G (v s) s) ∧
      TauCeti.HasLipschitzGrad μb G (gradient G) ∧
      glaeserWhitneyGamma1 S α v ≤ glaeserWhitneyGamma1 (Set.univ : Set H) G (gradient G) ∧
      glaeserWhitneyGamma1 (Set.univ : Set H) G (gradient G) = gradLipConst (gradient G) ∧
      gradLipConst (gradient G) ≤ ((5 + Real.sqrt 29) / 2) * glaeserWhitneyGamma1 S α v :=
  glaeserWhitney_extension_almostMinimal hSne α v
    (bddAbove_glaeserWhitneyK1Set_of_finite hSfin α v)
    (bddAbove_glaeserWhitneyK2Set_of_finite hSfin v)

end HilbertAlmostMinimal

end AlmostMinimal

/-! ### 4. Practical Hilbert and Euclidean $C^{1,1}$ extension criteria -/

section PracticalCriterion

/-- **Practical Hilbert-space $C^{1,1}$ extension criterion**: if `(α, v)` on a nonempty subset
`S` of a real Hilbert space satisfies `‖v p - v q‖ ≤ M * ‖p - q‖` and
`|α p - α q - ⟪v q, p - q⟫| ≤ M * ‖p - q‖ ^ 2` for all `p, q ∈ S` (`0 ≤ M`), then there
exists `G : H → ℝ` interpolating `(α, v)` on `S` with `(cWConstant * M)`-Lipschitz gradient. -/
theorem practical_whitney_extension {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hSne : S.Nonempty) (α : H → ℝ) (v : H → H) {M : ℝ}
    (hM : 0 ≤ M)
    (hgrad : ∀ p ∈ S, ∀ q ∈ S,
      ‖v p - v q‖ ≤ M * ‖p - q‖ ∧ |α p - α q - ⟪v q, p - q⟫| ≤ M * ‖p - q‖ ^ 2) :
    ∃ G : H → ℝ, (∀ p ∈ S, G p = α p ∧ HasGradientAt G (v p) p) ∧
      TauCeti.HasLipschitzGrad (cWConstant * M) G (gradient G) ∧
      ∀ x y : H, ‖gradient G x - gradient G y‖ ≤ cWConstant * M * ‖x - y‖ := by
  have hK₁ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| ≤ M * ‖s₁ - s₂‖ ^ 2 :=
    fun s₁ hs₁ s₂ hs₂ ↦ by simpa [norm_sub_rev] using (hgrad s₂ hs₂ s₁ hs₁).2
  have hK₂ : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ‖v s₁ - v s₂‖ ≤ M * ‖s₁ - s₂‖ := fun s₁ hs₁ s₂ hs₂ ↦
    (hgrad s₁ hs₁ s₂ hs₂).1
  obtain ⟨hinterp, hLip⟩ := glaeserWhitneyExtensionWith_spec hSne α v hM hM hK₁ hK₂
  have hmu_le : glaeserWhitneyMu M M ≤ cWConstant * M := by
    rw [glaeserWhitneyMu_self hM]
    exact mul_le_mul_of_nonneg_right three_add_sqrt_ten_le_cWConstant hM
  have hLip' := hLip.mono hmu_le
  exact ⟨glaeserWhitneyExtensionWith S α v M M, hinterp, hLip', hLip'.lipschitz⟩

/-- Positive-constant corollary of `practical_whitney_extension` with strict constant bound
`cWConstant * M < 32 * M` (yielding `32 * M`-Lipschitz gradient as well). -/
theorem practical_whitney_extension_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hSne : S.Nonempty) (α : H → ℝ) (v : H → H) {M : ℝ}
    (hM : 0 < M)
    (hgrad : ∀ p ∈ S, ∀ q ∈ S,
      ‖v p - v q‖ ≤ M * ‖p - q‖ ∧ |α p - α q - ⟪v q, p - q⟫| ≤ M * ‖p - q‖ ^ 2) :
    ∃ G : H → ℝ, (∀ p ∈ S, G p = α p ∧ HasGradientAt G (v p) p) ∧
      TauCeti.HasLipschitzGrad (cWConstant * M) G (gradient G) ∧
      TauCeti.HasLipschitzGrad (32 * M) G (gradient G) ∧
      cWConstant * M < 32 * M := by
  obtain ⟨G, hinterp, hLip, _⟩ := practical_whitney_extension hSne α v hM.le hgrad
  have hlt : cWConstant * M < 32 * M := mul_lt_mul_of_pos_right cWConstant_lt_32 hM
  exact ⟨G, hinterp, hLip, hLip.mono hlt.le, hlt⟩

/-- Euclidean specialization of `practical_whitney_extension` on `EuclideanSpace ℝ (Fin m)`. -/
theorem practical_whitney_extension_euclidean {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hSne : S.Nonempty) (α : EuclideanSpace ℝ (Fin m) → ℝ)
    (v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) {M : ℝ} (hM : 0 ≤ M)
    (hgrad : ∀ p ∈ S, ∀ q ∈ S,
      ‖v p - v q‖ ≤ M * ‖p - q‖ ∧ |α p - α q - ⟪v q, p - q⟫| ≤ M * ‖p - q‖ ^ 2) :
    ∃ G : EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ p ∈ S, G p = α p ∧ HasGradientAt G (v p) p) ∧
      TauCeti.HasLipschitzGrad (cWConstant * M) G (gradient G) ∧
      ∀ x y : EuclideanSpace ℝ (Fin m),
        ‖gradient G x - gradient G y‖ ≤ cWConstant * M * ‖x - y‖ :=
  practical_whitney_extension hSne α v hM hgrad

end PracticalCriterion

/-! ### 5. Positive non-affine witness and sharpness counterexample -/

section Witnesses

/-- **Positive non-affine, non-convex witness** on any nontrivial real Hilbert space `H`:
for `e ≠ 0`, `S = {0, e}`, `α = 0`, and `v 0 = 0`, `v e = e`, the canonical extension
`G = glaeserWhitneyExtension S α v` satisfies `G 0 = G e = 0`, `∇G(0) = 0`, `∇G(e) = e`, and
`1 ≤ gradLipConst (gradient G) ≤ ((5 + Real.sqrt 29) / 2) * (Real.sqrt 2 + 1)`. -/
theorem glaeserWhitney_positive_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (e : H) (S : Set H) (α : H → ℝ) (v : H → H),
      e ≠ 0 ∧ S = {0, e} ∧
      let G := glaeserWhitneyExtension S α v
      (∀ s ∈ S, G s = α s ∧ HasGradientAt G (v s) s) ∧
      G 0 = 0 ∧ G e = 0 ∧ HasGradientAt G 0 0 ∧ HasGradientAt G e e ∧
      TauCeti.HasLipschitzGrad (glaeserWhitneyMu 1 1) G (gradient G) ∧
      1 ≤ gradLipConst (gradient G) ∧ 0 < gradLipConst (gradient G) ∧
      gradLipConst (gradient G) ≤ ((5 + Real.sqrt 29) / 2) * (Real.sqrt 2 + 1) := by
  classical
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  let S : Set H := {0, e}; let α : H → ℝ := fun _ ↦ 0
  let v : H → H := fun x ↦ if x = 0 then 0 else e
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  have hSfin : S.Finite := (Set.finite_singleton e).insert 0
  have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
  have hv0 : v 0 = 0 := by simp [v]
  have hve : v e = e := by simp [v, he]
  have hA0e : glaeserWhitneyCoeffA α v 0 e = 1 := by
    rw [glaeserWhitneyCoeffA_def]; simp [α, hv0, hve, he_pos.ne']
  have hAe0 : glaeserWhitneyCoeffA α v e 0 = -1 := by rw [glaeserWhitneyCoeffA_swap, hA0e]
  have hB0e : glaeserWhitneyCoeffB v 0 e = 1 := by
    rw [glaeserWhitneyCoeffB_def]; simp [hv0, hve, he_pos.ne']
  have hBe0 : glaeserWhitneyCoeffB v e 0 = 1 := by rw [glaeserWhitneyCoeffB_swap, hB0e]
  have hK1_eq : glaeserWhitneyK1 S α v = 1 := by
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ zero_le_one; rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
      rcases hs₁ with hs1 | hs1 <;> rcases hs₂ with hs2 | hs2 <;> rw [hs1, hs2] at hne ⊢
      · exact absurd rfl hne
      · simp [α, hv0]
      · simp [α, hve, he_pos.ne']
      · exact absurd rfl hne
    · refine le_csSup (bddAbove_glaeserWhitneyK1Set_of_finite hSfin α v) ⟨e, by simp [S], 0,
        by simp [S], he, ?_⟩
      simp [α, hve, he_pos.ne']
  have hK2_eq : glaeserWhitneyK2 S v = 1 := by
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ zero_le_one; rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
      rcases hs₁ with hs1 | hs1 <;> rcases hs₂ with hs2 | hs2 <;> rw [hs1, hs2] at hne ⊢
      · exact absurd rfl hne
      · simp [hv0, hve, norm_neg, div_self he_pos.ne']
      · simp [hv0, hve, div_self he_pos.ne']
      · exact absurd rfl hne
    · refine le_csSup (bddAbove_glaeserWhitneyK2Set_of_finite hSfin v) ⟨e, by simp [S], 0,
        by simp [S], he, ?_⟩
      simp only [hv0, hve, sub_zero]; exact (div_self he_pos.ne').symm
  have hBddG1 := bddAbove_glaeserWhitneyGamma1Set_iff.2
    ⟨bddAbove_glaeserWhitneyK1Set_of_finite hSfin α v,
      bddAbove_glaeserWhitneyK2Set_of_finite hSfin v⟩
  have hG1_eq : glaeserWhitneyGamma1 S α v = Real.sqrt 2 + 1 := by
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (by positivity); rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
      rcases hs₁ with hs1 | hs1 <;> rcases hs₂ with hs2 | hs2 <;> rw [hs1, hs2] at hne ⊢
      · exact absurd rfl hne
      · rw [hA0e, hB0e]; norm_num
      · rw [hAe0, hBe0]; norm_num
      · exact absurd rfl hne
    · refine le_csSup hBddG1 ⟨0, by simp [S], e, by simp [S], he.symm, ?_⟩
      rw [hA0e, hB0e]; norm_num
  obtain ⟨_, _, _, _, hG_interp, hG_Lip, _, _, hG_min⟩ :=
    glaeserWhitney_extension_almostMinimal_of_finite hSne hSfin α v
  rw [hK1_eq, hK2_eq] at hG_Lip; rw [hG1_eq] at hG_min
  let G := glaeserWhitneyExtension S α v
  have hG0 := hG_interp 0 (by simp [S]); have hGe := hG_interp e (by simp [S])
  rw [hv0] at hG0; rw [hve] at hGe
  have h1_le : 1 ≤ gradLipConst (gradient G) := by
    refine le_csSup (bddAbove_gradLipConstSet_of_hasLipschitzGrad hG_Lip) ⟨0, e, he.symm, ?_⟩
    rw [hG0.2.gradient, hGe.2.gradient, zero_sub, norm_neg]
    exact (div_self he_pos.ne').symm
  exact ⟨e, S, α, v, he, rfl, hG_interp, hG0.1, hGe.1, hG0.2, hGe.2, hG_Lip, h1_le,
    by linarith, hG_min⟩

/-- **Sharpness counterexample**: dropping the quadratic remainder bound ($K_1 < +\infty$)
invalidates $C^{1,1}$ extension even when $v \equiv 0$ ($K_2 = 0$). On any nontrivial real
Hilbert space `H`, for $p_n = (n + 1)^{-1} e$ ($e \ne 0$),
$S = \{0\} \cup \{p_n : n \in \mathbb{N}\}$, $\alpha(x) = \lVert x \rVert$, and $v \equiv 0$,
$K_2(S, v) = 0$ holds whereas the $K_1$ quotient set is unbounded and no globally $C^{1,1}$
interpolant exists. -/
theorem glaeserWhitney_sharpness_no_c11_extension {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (e : H) (S : Set H) (α : H → ℝ) (v : H → H),
      e ≠ 0 ∧
      BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ } ∧
      glaeserWhitneyK2 S v = 0 ∧
      ¬ BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
        r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 } ∧
      ∀ (L : ℝ) (G : H → ℝ) (g : H → H),
        (∀ s ∈ S, G s = α s ∧ HasGradientAt G (v s) s) → ¬ TauCeti.HasLipschitzGrad L G g := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  let p : ℕ → H := fun n ↦ ((n : ℝ) + 1)⁻¹ • e
  let S : Set H := insert 0 (Set.range p)
  let α : H → ℝ := fun x ↦ ‖x‖; let v : H → H := fun _ ↦ 0
  have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
  have hp_ne : ∀ n : ℕ, 0 ≠ p n := fun n h ↦ by
    have hinv : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact he ((smul_eq_zero.1 h.symm).resolve_left hinv)
  have hBdd2 : BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = ‖v s₁ - v s₂‖ / ‖s₁ - s₂‖ } := ⟨0, by rintro r ⟨_, _, _, _, _, rfl⟩; simp [v]⟩
  have hK2_0 : glaeserWhitneyK2 S v = 0 := le_antisymm
    (Real.sSup_le (by rintro r ⟨_, _, _, _, _, rfl⟩; simp [v]) le_rfl)
    (glaeserWhitneyK2_nonneg S v)
  have hnotBdd1 : ¬ BddAbove { r : ℝ | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      r = |α s₂ - α s₁ - ⟪v s₁, s₂ - s₁⟫| / ‖s₁ - s₂‖ ^ 2 } := by
    rintro ⟨U, hU⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (U * ‖e‖)
    have hmem := hU ⟨0, mem_insert 0 _, p n, mem_insert_of_mem 0 ⟨n, rfl⟩, hp_ne n, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpn_norm : ‖p n‖ = ((n : ℝ) + 1)⁻¹ * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hpn_pos : 0 < ‖p n‖ := by rw [hpn_norm]; positivity
    have hval : |α (p n) - α 0 - ⟪v 0, p n - 0⟫| / ‖0 - p n‖ ^ 2 = ((n : ℝ) + 1) / ‖e‖ := by
      simp only [α, v, norm_zero, sub_zero, inner_zero_left, abs_norm, zero_sub, norm_neg]
      rw [sq, div_mul_eq_div_div, div_self hpn_pos.ne', hpn_norm]
      field_simp [hn_pos.ne', he_pos.ne']
    rw [hval] at hmem
    have hmul := (div_le_iff₀ he_pos).1 hmem
    linarith [lt_add_one (n : ℝ)]
  refine ⟨e, S, α, v, he, hBdd2, hK2_0, hnotBdd1, fun L G g hinterp hLip ↦ ?_⟩
  have hg0 : g 0 = 0 := by
    have heq := (hLip.hasFDerivAt 0).unique (hinterp 0 (mem_insert 0 _)).2.hasFDerivAt
    have hin : ⟪g 0, g 0⟫ = 0 := by
      have h0 := congrArg (fun φ : H →L[ℝ] ℝ ↦ φ (g 0)) heq
      simpa [v] using h0
    exact inner_self_eq_zero.1 hin
  obtain ⟨n, hn⟩ := exists_nat_gt ((L / 2) * ‖e‖)
  have hbd := hLip.abs_sub_sub_inner_le 0 (p n)
  rw [(hinterp (p n) (mem_insert_of_mem 0 ⟨n, rfl⟩)).1, (hinterp 0 (mem_insert 0 _)).1, hg0] at hbd
  simp only [α, norm_zero, sub_zero, inner_zero_left, abs_norm] at hbd
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpn_norm : ‖p n‖ = ((n : ℝ) + 1)⁻¹ * ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hpn_pos : 0 < ‖p n‖ := by rw [hpn_norm]; positivity
  have hdiv : 1 ≤ (L / 2) * ‖p n‖ := by
    have := div_le_div_of_nonneg_right hbd hpn_pos.le
    rwa [div_self hpn_pos.ne', sq, ← mul_assoc, mul_div_assoc, div_self hpn_pos.ne',
      mul_one] at this
  rw [hpn_norm] at hdiv
  have hid : ((n : ℝ) + 1)⁻¹ * ‖e‖ * ((n : ℝ) + 1) = ‖e‖ := by field_simp [hn_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hdiv hn_pos.le
  rw [one_mul, mul_assoc, hid] at hmul
  linarith [lt_add_one (n : ℝ)]

end Witnesses

end Convex

end
