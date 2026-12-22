module

public import PaperLib.Analysis.Quaternion.AxialSphere
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cullen Left Slice Derivatives, Slice Regularity, and Power-Series Closure

This module develops the foundational definitions and algebraic/analytic closure theory of Gentili
and Struppa's Cullen-inspired quaternionic left slice-regular functions on top of
`PaperLib.Analysis.Quaternion.AxialSphere`:

1. **Left slice derivatives, slice-regular functions, and slice domains**:
   Real Fréchet differentiability of $w \mapsto f(\iota_I(w))$ with derivative
   $h \mapsto \iota_I(h) b$ (`PaperLib.Quaternion.HasLeftSliceDerivAt`,
   `PaperLib.Quaternion.leftSliceDeriv`), slice preimages $U_I = \iota_I^{-1}(U)$
   (`PaperLib.Quaternion.slicePreimage`), slice regularity
   (`PaperLib.Quaternion.IsLeftSliceRegularOn`), and slice domains
   (`PaperLib.Quaternion.IsSliceDomain`), requiring openness, connectedness, intersection with
   $\mathbb{R}$, and connectedness of every complex slice preimage $U_I$ for $I \in \mathbb{S}$.
2. **Cullen--Cauchy--Riemann equations, quotient limits, and power-series closure**:
   Equivalence between left slice differentiability, the Cullen--Cauchy--Riemann equation, and the
   punctured quotient limit $\iota_I(h)^{-1}(f(\iota_I(z + h)) - f(\iota_I(z))) \to b$; algebraic
   closure, monomials, polynomials, and convergent power series $\sum_{n=0}^\infty q^n a_n$ on
   $B_{\mathbb{H}}(0, R)$; and failure of slice differentiability for conjugation $q \mapsto
   \bar{q}$.

## Main declarations

- `PaperLib.Quaternion.sliceRightMulCLM`, `PaperLib.Quaternion.HasLeftSliceDerivAt`,
  `PaperLib.Quaternion.leftSliceDeriv`: pointwise left slice derivative along $I \in \mathbb{H}$.
- `PaperLib.Quaternion.slicePreimage`, `PaperLib.Quaternion.IsLeftSliceRegularOn`,
  `PaperLib.Quaternion.IsSliceDomain`: slice preimages, left slice-regular functions, and slice
  domains.
- `PaperLib.Quaternion.hasLeftSliceDerivAt_iff_cullen_cauchy_riemann`,
  `PaperLib.Quaternion.hasLeftSliceDerivAt_iff_tendsto_inv_mul`: Cullen--Cauchy--Riemann and
  quotient-limit characterizations.
- `PaperLib.Quaternion.isLeftSliceRegularOn_tsum_pow_mul_const`: slice regularity of convergent
  right-coefficient quaternionic power series on open balls centered at $0$.

## References

* Amedeo Altavilla, Samuele Mongodi, *Slice regular functions as covering maps and global
  $\star$-roots*, arXiv:2109.06920 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open Quaternion
open scoped Quaternion

namespace PaperLib.Quaternion

/-! ### 1. Left slice derivatives, slice-regular functions, and slice domains -/

section Defs

/-- Continuous $\mathbb{R}$-linear map $\mathbb{C} \to \mathbb{H}$ sending $h \mapsto
\iota_I(h) b$. -/
noncomputable def sliceRightMulCLM (I b : ℍ) : ℂ →L[ℝ] ℍ :=
  ((ContinuousLinearMap.mul ℝ ℍ).flip b).comp (sliceEmbedCLM I)

/-- Unfolding identity for `PaperLib.Quaternion.sliceRightMulCLM`. -/
theorem sliceRightMulCLM_def (I b : ℍ) :
    sliceRightMulCLM I b = ((ContinuousLinearMap.mul ℝ ℍ).flip b).comp (sliceEmbedCLM I) := by rfl

/-- Evaluation of `PaperLib.Quaternion.sliceRightMulCLM I b` at $h \in \mathbb{C}$. -/
@[simp, grind =]
theorem sliceRightMulCLM_apply (I b : ℍ) (h : ℂ) :
    sliceRightMulCLM I b h = sliceEmbed I h * b := by simp [sliceRightMulCLM_def]

/-- Right multiplication by $0$ gives the zero continuous $\mathbb{R}$-linear map. -/
@[simp, grind =]
theorem sliceRightMulCLM_zero (I : ℍ) : sliceRightMulCLM I 0 = 0 := by ext1 h; simp

/-- `PaperLib.Quaternion.sliceRightMulCLM` is additive in the right factor $b$. -/
theorem sliceRightMulCLM_add (I b₁ b₂ : ℍ) :
    sliceRightMulCLM I (b₁ + b₂) = sliceRightMulCLM I b₁ + sliceRightMulCLM I b₂ := by
  ext1 h; simp [mul_add]

/-- `PaperLib.Quaternion.sliceRightMulCLM` preserves subtraction in the right factor $b$. -/
theorem sliceRightMulCLM_sub (I b₁ b₂ : ℍ) :
    sliceRightMulCLM I (b₁ - b₂) = sliceRightMulCLM I b₁ - sliceRightMulCLM I b₂ := by
  ext1 h; simp [mul_sub]

/-- `PaperLib.Quaternion.sliceRightMulCLM` commutes with negation in the right factor $b$. -/
theorem sliceRightMulCLM_neg (I b : ℍ) :
    sliceRightMulCLM I (-b) = -sliceRightMulCLM I b := by ext1 h; simp

/-- `PaperLib.Quaternion.sliceRightMulCLM` is $\mathbb{R}$-homogeneous in the right factor $b$. -/
theorem sliceRightMulCLM_smul (I : ℍ) (r : ℝ) (b : ℍ) :
    sliceRightMulCLM I (r • b) = r • sliceRightMulCLM I b := by ext1 h; simp

/-- $f : \mathbb{H} \to \mathbb{H}$ has *left slice derivative* $b \in \mathbb{H}$ along
$I \in \mathbb{H}$ at $z \in \mathbb{C}$ if $w \mapsto f(\iota_I(w))$ has real Fréchet derivative
$h \mapsto \iota_I(h) b$ at $z$. -/
@[expose] def HasLeftSliceDerivAt (f : ℍ → ℍ) (I : ℍ) (z : ℂ) (b : ℍ) : Prop :=
  HasFDerivAt (fun w : ℂ ↦ f (sliceEmbed I w)) (sliceRightMulCLM I b) z

/-- Unfolding identity for `PaperLib.Quaternion.HasLeftSliceDerivAt`. -/
theorem hasLeftSliceDerivAt_def (f : ℍ → ℍ) (I : ℍ) (z : ℂ) (b : ℍ) :
    HasLeftSliceDerivAt f I z b =
      HasFDerivAt (fun w : ℂ ↦ f (sliceEmbed I w)) (sliceRightMulCLM I b) z := rfl

/-- Characterization of `PaperLib.Quaternion.HasLeftSliceDerivAt` via `HasFDerivAt`. -/
theorem hasLeftSliceDerivAt_iff {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ} :
    HasLeftSliceDerivAt f I z b ↔
      HasFDerivAt (fun w : ℂ ↦ f (sliceEmbed I w)) (sliceRightMulCLM I b) z := Iff.rfl

/-- Left slice differentiability of $f$ along $I$ at $z$ implies real differentiability of
$f \circ \iota_I$ at $z$. -/
theorem HasLeftSliceDerivAt.differentiableAt {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b) :
    DifferentiableAt ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z := HasFDerivAt.differentiableAt hf

/-- Real Fréchet derivative of $f \circ \iota_I$ at $z$ given a left slice derivative $b$. -/
theorem HasLeftSliceDerivAt.fderiv_eq {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b) :
    fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z = sliceRightMulCLM I b := HasFDerivAt.fderiv hf

/-- Left slice differentiability along $I$ at $z$ depends only on the germ of $f \circ \iota_I$
at $z$. -/
theorem HasLeftSliceDerivAt.congr_of_eventuallyEq {f g : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b)
    (hfg : (fun w : ℂ ↦ g (sliceEmbed I w)) =ᶠ[𝓝 z] fun w : ℂ ↦ f (sliceEmbed I w)) :
    HasLeftSliceDerivAt g I z b := HasFDerivAt.congr_of_eventuallyEq hf hfg

/-- Uniqueness of the left slice derivative at $(I, z)$. -/
theorem HasLeftSliceDerivAt.unique {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b₁ b₂ : ℍ}
    (h₁ : HasLeftSliceDerivAt f I z b₁) (h₂ : HasLeftSliceDerivAt f I z b₂) : b₁ = b₂ := by
  simpa using DFunLike.congr_fun (HasFDerivAt.unique h₁ h₂) 1

/-- Left slice derivative $f'_I(z) := \partial_x(f \circ \iota_I)(z)$ along $I$ at $z$. -/
noncomputable def leftSliceDeriv (f : ℍ → ℍ) (I : ℍ) (z : ℂ) : ℍ :=
  fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z 1

/-- Unfolding identity for `PaperLib.Quaternion.leftSliceDeriv`. -/
theorem leftSliceDeriv_def (f : ℍ → ℍ) (I : ℍ) (z : ℂ) :
    leftSliceDeriv f I z = fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z 1 := by rfl

/-- When $f$ has left slice derivative $b$ along $I$ at $z$, `leftSliceDeriv f I z` equals $b$. -/
theorem HasLeftSliceDerivAt.leftSliceDeriv_eq {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b) : leftSliceDeriv f I z = b := by
  simp [leftSliceDeriv_def, hf.fderiv_eq]

/-- $f$ admits a left slice derivative along $I$ at $z$ iff `leftSliceDeriv f I z` is one. -/
theorem exists_hasLeftSliceDerivAt_iff {f : ℍ → ℍ} {I : ℍ} {z : ℂ} :
    (∃ b : ℍ, HasLeftSliceDerivAt f I z b) ↔
      HasLeftSliceDerivAt f I z (leftSliceDeriv f I z) :=
  ⟨fun ⟨_, hb⟩ ↦ hb.leftSliceDeriv_eq.symm ▸ hb, fun h ↦ ⟨_, h⟩⟩

/-- Slice preimage $U_I := \iota_I^{-1}(U) = \{z \in \mathbb{C} \mid \iota_I(z) \in U\}$. -/
@[expose] def slicePreimage (I : ℍ) (U : Set ℍ) : Set ℂ := sliceEmbed I ⁻¹' U

/-- Unfolding identity for `PaperLib.Quaternion.slicePreimage`. -/
theorem slicePreimage_def (I : ℍ) (U : Set ℍ) : slicePreimage I U = sliceEmbed I ⁻¹' U := rfl

/-- Membership in `PaperLib.Quaternion.slicePreimage I U`. -/
@[simp, grind =]
theorem mem_slicePreimage_iff {I : ℍ} {U : Set ℍ} {z : ℂ} :
    z ∈ slicePreimage I U ↔ sliceEmbed I z ∈ U := Iff.rfl

/-- The slice preimage of the empty set is empty. -/
@[simp, grind =]
theorem slicePreimage_empty (I : ℍ) : slicePreimage I ∅ = ∅ := rfl

/-- The slice preimage of $\mathbb{H}$ is $\mathbb{C}$. -/
@[simp, grind =]
theorem slicePreimage_univ (I : ℍ) : slicePreimage I Set.univ = Set.univ := rfl

/-- $f : \mathbb{H} \to \mathbb{H}$ is *left slice regular* on $U \subseteq \mathbb{H}$ if it
admits a left slice derivative along every $I \in \mathbb{S}$ at every $z \in U_I$. -/
@[expose] def IsLeftSliceRegularOn (f : ℍ → ℍ) (U : Set ℍ) : Prop :=
  ∀ ⦃I : ℍ⦄, I ∈ imaginaryUnitSphere → ∀ ⦃z : ℂ⦄, z ∈ slicePreimage I U →
    ∃ b : ℍ, HasLeftSliceDerivAt f I z b

/-- Unfolding identity for `PaperLib.Quaternion.IsLeftSliceRegularOn`. -/
theorem isLeftSliceRegularOn_def (f : ℍ → ℍ) (U : Set ℍ) :
    IsLeftSliceRegularOn f U =
      ∀ ⦃I : ℍ⦄, I ∈ imaginaryUnitSphere → ∀ ⦃z : ℂ⦄, z ∈ slicePreimage I U →
        ∃ b : ℍ, HasLeftSliceDerivAt f I z b := rfl

/-- Characterization of `PaperLib.Quaternion.IsLeftSliceRegularOn`. -/
theorem isLeftSliceRegularOn_iff {f : ℍ → ℍ} {U : Set ℍ} :
    IsLeftSliceRegularOn f U ↔
      ∀ I ∈ imaginaryUnitSphere, ∀ z ∈ slicePreimage I U, ∃ b : ℍ, HasLeftSliceDerivAt f I z b :=
  Iff.rfl

/-- A left slice-regular function on $U$ has left slice derivative `leftSliceDeriv f I z` along
every $I \in \mathbb{S}$ at every $z \in U_I$. -/
theorem IsLeftSliceRegularOn.hasLeftSliceDerivAt {f : ℍ → ℍ} {U : Set ℍ}
    (hf : IsLeftSliceRegularOn f U) {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    HasLeftSliceDerivAt f I z (leftSliceDeriv f I z) :=
  exists_hasLeftSliceDerivAt_iff.mp (hf hI hz)

/-- Monotonicity of left slice regularity with respect to domain inclusion. -/
theorem IsLeftSliceRegularOn.mono {f : ℍ → ℍ} {U V : Set ℍ}
    (hf : IsLeftSliceRegularOn f V) (hUV : U ⊆ V) : IsLeftSliceRegularOn f U :=
  fun _ hI _ hz ↦ hf hI (hUV hz)

/-- Every function $\mathbb{H} \to \mathbb{H}$ is left slice regular on the empty set. -/
theorem isLeftSliceRegularOn_empty (f : ℍ → ℍ) : IsLeftSliceRegularOn f ∅ :=
  fun _ _ _ hz ↦ hz.elim

/-- $U \subseteq \mathbb{H}$ is a *slice domain* if $U$ is open, preconnected, meets $\mathbb{R}$,
and every complex slice preimage $U_I = \iota_I^{-1}(U)$ ($I \in \mathbb{S}$) is preconnected
(equivalently, connected). -/
@[expose] def IsSliceDomain (U : Set ℍ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ (U ∩ Set.range ((↑) : ℝ → ℍ)).Nonempty ∧
    ∀ I ∈ imaginaryUnitSphere, IsPreconnected (slicePreimage I U)

/-- Unfolding identity for `PaperLib.Quaternion.IsSliceDomain`. -/
theorem isSliceDomain_def (U : Set ℍ) :
    IsSliceDomain U =
      (IsOpen U ∧ IsPreconnected U ∧ (U ∩ Set.range ((↑) : ℝ → ℍ)).Nonempty ∧
        ∀ I ∈ imaginaryUnitSphere, IsPreconnected (slicePreimage I U)) := rfl

/-- Characterization of `PaperLib.Quaternion.IsSliceDomain`. -/
theorem isSliceDomain_iff {U : Set ℍ} :
    IsSliceDomain U ↔
      IsOpen U ∧ IsPreconnected U ∧ (U ∩ Set.range ((↑) : ℝ → ℍ)).Nonempty ∧
        ∀ I ∈ imaginaryUnitSphere, IsPreconnected (slicePreimage I U) :=
  Iff.rfl

/-- Every slice domain $U \subseteq \mathbb{H}$ is open. -/
theorem IsSliceDomain.isOpen {U : Set ℍ} (hU : IsSliceDomain U) : IsOpen U := hU.1

/-- Every slice domain $U \subseteq \mathbb{H}$ is preconnected. -/
theorem IsSliceDomain.isPreconnected {U : Set ℍ} (hU : IsSliceDomain U) : IsPreconnected U :=
  hU.2.1

/-- Every slice domain $U \subseteq \mathbb{H}$ intersects the real axis $\mathbb{R}$. -/
theorem IsSliceDomain.inter_real_nonempty {U : Set ℍ} (hU : IsSliceDomain U) :
    (U ∩ Set.range ((↑) : ℝ → ℍ)).Nonempty := hU.2.2.1

/-- Every slice domain $U \subseteq \mathbb{H}$ is connected. -/
theorem IsSliceDomain.isConnected {U : Set ℍ} (hU : IsSliceDomain U) : IsConnected U :=
  ⟨hU.inter_real_nonempty.mono Set.inter_subset_left, hU.isPreconnected⟩

/-- Every slice preimage $U_I = \iota_I^{-1}(U)$ ($I \in \mathbb{S}$) of a slice domain $U$ is
preconnected. -/
theorem IsSliceDomain.isPreconnected_slicePreimage {U : Set ℍ} (hU : IsSliceDomain U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) : IsPreconnected (slicePreimage I U) :=
  hU.2.2.2 I hI

/-- Every slice preimage $U_I = \iota_I^{-1}(U)$ ($I \in \mathbb{S}$) of a slice domain $U$ is
connected. -/
theorem IsSliceDomain.isConnected_slicePreimage {U : Set ℍ} (hU : IsSliceDomain U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) : IsConnected (slicePreimage I U) := by
  obtain ⟨_, hmem, r, rfl⟩ := hU.inter_real_nonempty
  refine ⟨⟨(r : ℂ), ?_⟩, hU.isPreconnected_slicePreimage hI⟩
  simpa [mem_slicePreimage_iff] using hmem

/-- The entire quaternion space $\mathbb{H}$ is a slice domain. -/
theorem isSliceDomain_univ : IsSliceDomain Set.univ :=
  ⟨isOpen_univ, isPreconnected_univ, ⟨0, Set.mem_univ _, 0, coe_zero⟩,
    fun _ _ ↦ isPreconnected_univ⟩

/-- Every open ball of positive radius centered on $\mathbb{R} \subseteq \mathbb{H}$ is a slice
domain. -/
theorem isSliceDomain_ball_coe_real {c R : ℝ} (hR : 0 < R) :
    IsSliceDomain (Metric.ball (c : ℍ) R) := by
  refine ⟨Metric.isOpen_ball, (convex_ball (c : ℍ) R).isPreconnected,
    ⟨(c : ℍ), Metric.mem_ball_self hR, c, rfl⟩, fun I hI ↦ ?_⟩
  have heq : slicePreimage I (Metric.ball (c : ℍ) R) = Metric.ball (c : ℂ) R := by
    ext z
    simp only [mem_slicePreimage_iff, Metric.mem_ball, dist_eq_norm]
    rw [← sliceEmbed_coe_real I c, ← sliceEmbed_sub, norm_sliceEmbed hI]
  rw [heq]
  exact (convex_ball (c : ℂ) R).isPreconnected

/-- The empty set is not a slice domain. -/
theorem not_isSliceDomain_empty : ¬ IsSliceDomain ∅ := fun h ↦ by
  simpa using h.inter_real_nonempty

/-- Non-tautology witness: $B_{\mathbb{H}}(2\mathbf{i}, 1)$ is open and convex but not a slice
domain because it is disjoint from $\mathbb{R}$. -/
theorem not_isSliceDomain_ball_imI_two :
    ¬ IsSliceDomain (Metric.ball (⟨0, 2, 0, 0⟩ : ℍ) 1) := by
  rintro ⟨-, -, ⟨_, hmem, r, rfl⟩, -⟩
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  have hnsq : (4 : ℝ) ≤ normSq ((r : ℍ) - ⟨0, 2, 0, 0⟩) := by
    rw [normSq_def']
    have hre : 0 ≤ ((r : ℍ) - ⟨0, 2, 0, 0⟩).re ^ 2 := sq_nonneg _
    have himI : ((r : ℍ) - ⟨0, 2, 0, 0⟩).imI ^ 2 = 4 := by simp; norm_num
    have himJ : 0 ≤ ((r : ℍ) - ⟨0, 2, 0, 0⟩).imJ ^ 2 := sq_nonneg _
    have himK : 0 ≤ ((r : ℍ) - ⟨0, 2, 0, 0⟩).imK ^ 2 := sq_nonneg _
    linarith
  rw [normSq_eq_norm_mul_self] at hnsq
  nlinarith [norm_nonneg ((r : ℍ) - ⟨0, 2, 0, 0⟩)]

private lemma convex_halfspace_lt (f : ℍ →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {q : ℍ | f q < c} := by
  intro x hx y hy a b ha hb hab
  change f (a • x + b • y) < c
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * f x + b * f y < a * c + b * c := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_add, one_mul]; exact hy
    · have hax : a * f x < a * c := mul_lt_mul_of_pos_left hx ha'
      have hby : b * f y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have h2 : a * c + b * c = c := by linear_combination c * hab
  linarith

private lemma convex_halfspace_gt (f : ℍ →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {q : ℍ | c < f q} := by
  have h := convex_halfspace_lt (-f) (-c)
  convert h using 1
  ext q
  simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_lt_neg_iff]

/-- Non-tautology witness for the slice-connectedness requirement: removing the line
$\{1 + y\mathbf{i} \mid y \in \mathbb{R}\}$ from $\mathbb{H}$ leaves an open connected set
meeting $\mathbb{R}$, yet its $\mathbf{i}$-slice $\{z \in \mathbb{C} \mid \mathrm{Re}(z) \neq 1\}$
is disconnected, so it is not a slice domain. -/
theorem exists_open_connected_inter_real_not_isSliceDomain :
    ∃ U : Set ℍ, IsOpen U ∧ IsConnected U ∧ (U ∩ Set.range ((↑) : ℝ → ℍ)).Nonempty ∧
      ¬ IsSliceDomain U := by
  let U : Set ℍ := {q : ℍ | ¬ (q.re = 1 ∧ q.imJ = 0 ∧ q.imK = 0)}
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have hclosed : IsClosed {q : ℍ | q.re = 1 ∧ q.imJ = 0 ∧ q.imK = 0} :=
      (isClosed_eq continuous_re continuous_const).inter
        ((isClosed_eq continuous_imJ continuous_const).inter
          (isClosed_eq continuous_imK continuous_const))
    exact hclosed.isOpen_compl
  · let fRe : ℍ →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ q.re, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let fJ : ℍ →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ q.imJ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let fK : ℍ →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ q.imK, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let A₁ : Set ℍ := {q : ℍ | fRe q < 1}
    let A₂ : Set ℍ := {q : ℍ | 1 < fRe q}
    let B₁ : Set ℍ := {q : ℍ | 0 < fJ q}
    let B₂ : Set ℍ := {q : ℍ | fJ q < 0}
    let C₁ : Set ℍ := {q : ℍ | 0 < fK q}
    let C₂ : Set ℍ := {q : ℍ | fK q < 0}
    have hA₁ : IsPreconnected A₁ := (convex_halfspace_lt fRe 1).isPreconnected
    have hA₂ : IsPreconnected A₂ := (convex_halfspace_gt fRe 1).isPreconnected
    have hB₁ : IsPreconnected B₁ := (convex_halfspace_gt fJ 0).isPreconnected
    have hB₂ : IsPreconnected B₂ := (convex_halfspace_lt fJ 0).isPreconnected
    have hC₁ : IsPreconnected C₁ := (convex_halfspace_gt fK 0).isPreconnected
    have hC₂ : IsPreconnected C₂ := (convex_halfspace_lt fK 0).isPreconnected
    have h1 : IsPreconnected (A₁ ∪ B₁) :=
      hA₁.union ⟨0, 0, 1, 0⟩ (by simp [A₁, fRe]) (by simp [B₁, fJ]) hB₁
    have h2 : IsPreconnected ((A₁ ∪ B₁) ∪ A₂) :=
      h1.union ⟨2, 0, 1, 0⟩ (Or.inr (by simp [B₁, fJ])) (by simp [A₂, fRe]) hA₂
    have h3 : IsPreconnected (((A₁ ∪ B₁) ∪ A₂) ∪ B₂) :=
      h2.union ⟨0, 0, -1, 0⟩ (Or.inl (Or.inl (by simp [A₁, fRe]))) (by simp [B₂, fJ]) hB₂
    have h4 : IsPreconnected ((((A₁ ∪ B₁) ∪ A₂) ∪ B₂) ∪ C₁) :=
      h3.union ⟨0, 0, 0, 1⟩ (Or.inl (Or.inl (Or.inl (by simp [A₁, fRe])))) (by simp [C₁, fK]) hC₁
    have h5 : IsPreconnected (((((A₁ ∪ B₁) ∪ A₂) ∪ B₂) ∪ C₁) ∪ C₂) :=
      h4.union ⟨0, 0, 0, -1⟩ (Or.inl (Or.inl (Or.inl (Or.inl (by simp [A₁, fRe])))))
        (by simp [C₂, fK]) hC₂
    have hUeq : U = (((((A₁ ∪ B₁) ∪ A₂) ∪ B₂) ∪ C₁) ∪ C₂) := by
      ext q
      simp only [U, A₁, A₂, B₁, B₂, C₁, C₂, fRe, fJ, fK, Set.mem_ofPred_eq, Set.mem_union,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hq
        by_cases hre : q.re = 1
        · by_cases hJ : q.imJ = 0
          · have hK : q.imK ≠ 0 := fun hK ↦ hq ⟨hre, hJ, hK⟩
            rcases lt_or_gt_of_ne hK with h | h
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rcases lt_or_gt_of_ne hJ with h | h
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · rcases lt_or_gt_of_ne hre with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · rintro (((((h | h) | h) | h) | h) | h) ⟨hre, hJ, hK⟩ <;> linarith
    refine ⟨⟨0, ?_⟩, hUeq ▸ h5⟩
    simp [U]
  · exact ⟨0, by simp [U], 0, coe_zero⟩
  · intro hdom
    have hpre := hdom.isPreconnected_slicePreimage imI_mem_imaginaryUnitSphere
    let V₁ : Set ℂ := {z : ℂ | z.re < 1}
    let V₂ : Set ℂ := {z : ℂ | 1 < z.re}
    have hV₁ : IsOpen V₁ := isOpen_lt Complex.continuous_re continuous_const
    have hV₂ : IsOpen V₂ := isOpen_lt continuous_const Complex.continuous_re
    have hsub : slicePreimage ⟨0, 1, 0, 0⟩ U ⊆ V₁ ∪ V₂ := by
      intro z hz
      simp only [mem_slicePreimage_iff, U, Set.mem_ofPred_eq, sliceEmbed_imI] at hz
      have hre : z.re ≠ 1 := fun h ↦ hz ⟨by simpa using h, by simp, by simp⟩
      exact (lt_or_gt_of_ne hre).imp id id
    have hne₁ : (slicePreimage ⟨0, 1, 0, 0⟩ U ∩ V₁).Nonempty :=
      ⟨0, by simp [mem_slicePreimage_iff, U], by simp [V₁]⟩
    have hne₂ : (slicePreimage ⟨0, 1, 0, 0⟩ U ∩ V₂).Nonempty :=
      ⟨2, by simp [mem_slicePreimage_iff, U, sliceEmbed_imI], by simp [V₂]⟩
    obtain ⟨z, -, hz₁, hz₂⟩ := hpre V₁ V₂ hV₁ hV₂ hsub hne₁ hne₂
    simp only [V₁, V₂, Set.mem_ofPred_eq] at hz₁ hz₂
    linarith

end Defs

/-! ### 2. Cullen--Cauchy--Riemann equations, quotient limits, and power-series closure -/

section CauchyRiemannAndAlgebra

private lemma ext_clm_complex_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : ℂ →L[ℝ] E} (h1 : L₁ 1 = L₂ 1) (hI : L₁ Complex.I = L₂ Complex.I) : L₁ = L₂ := by
  ext1 z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  rw [hz, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, hI]

/-- **Cullen--Cauchy--Riemann characterization**: for $I \in \mathbb{S}$, $f$ has left slice
derivative $b$ along $I$ at $z$ iff $f \circ \iota_I$ is real Fréchet differentiable at $z$,
$\partial_x(f \circ \iota_I)(z) = b$, and
$\partial_x(f \circ \iota_I)(z) + I\,\partial_y(f \circ \iota_I)(z) = 0$. -/
theorem hasLeftSliceDerivAt_iff_cullen_cauchy_riemann {f : ℍ → ℍ} {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} {b : ℍ} :
    HasLeftSliceDerivAt f I z b ↔
      DifferentiableAt ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z ∧
        fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z 1 = b ∧
        fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z 1 +
          I * fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I = 0 := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  constructor
  · intro hf
    exact ⟨hf.differentiableAt, by simp [hf.fderiv_eq], by simp [hf.fderiv_eq, ← mul_assoc, hII]⟩
  · rintro ⟨hdiff, hb, hcr⟩
    have h1 : I * fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I = -b :=
      eq_neg_of_add_eq_zero_right (hb ▸ hcr)
    have hLI : fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I = I * b := by
      calc fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I
          = -((-1 : ℍ) * fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I) := by simp
        _ = -(I * (I * fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I)) := by
            rw [← mul_assoc, hII]
        _ = I * b := by rw [h1, mul_neg, neg_neg]
    have hL : fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z = sliceRightMulCLM I b :=
      ext_clm_complex_real (by simp [hb]) (by simp [hLI])
    exact hasLeftSliceDerivAt_iff.mpr (hL ▸ hdiff.hasFDerivAt)

/-- Existential Cullen--Cauchy--Riemann criterion for $I \in \mathbb{S}$. -/
theorem exists_hasLeftSliceDerivAt_iff_cullen_cauchy_riemann {f : ℍ → ℍ} {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} :
    (∃ b : ℍ, HasLeftSliceDerivAt f I z b) ↔
      DifferentiableAt ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z ∧
        fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z 1 +
          I * fderiv ℝ (fun w : ℂ ↦ f (sliceEmbed I w)) z Complex.I = 0 := by
  rw [exists_hasLeftSliceDerivAt_iff, hasLeftSliceDerivAt_iff_cullen_cauchy_riemann hI,
    leftSliceDeriv_def]
  exact ⟨fun ⟨hd, _, hcr⟩ ↦ ⟨hd, hcr⟩, fun ⟨hd, hcr⟩ ↦ ⟨hd, rfl, hcr⟩⟩

/-- **Noncommutative difference-quotient characterization**: for $I \in \mathbb{S}$, $f$ has left
slice derivative $b$ along $I$ at $z$ iff $\iota_I(h)^{-1}(f(\iota_I(z + h)) - f(\iota_I(z))) \to
b$ along $\mathcal{N}_{\neq}(0)$. -/
theorem hasLeftSliceDerivAt_iff_tendsto_inv_mul {f : ℍ → ℍ} {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} {b : ℍ} :
    HasLeftSliceDerivAt f I z b ↔
      Filter.Tendsto
        (fun h : ℂ ↦ (sliceEmbed I h)⁻¹ * (f (sliceEmbed I (z + h)) - f (sliceEmbed I z)))
        (𝓝[≠] 0) (𝓝 b) := by
  rw [hasLeftSliceDerivAt_iff, hasFDerivAt_iff_tendsto,
    Metric.tendsto_nhds_nhds, Metric.tendsto_nhdsWithin_nhds]
  have hnorm_eq : ∀ h : ℂ, h ≠ 0 →
      ‖(sliceEmbed I h)⁻¹ * (f (sliceEmbed I (z + h)) - f (sliceEmbed I z)) - b‖ =
        ‖h‖⁻¹ * ‖f (sliceEmbed I (z + h)) - f (sliceEmbed I z) - sliceRightMulCLM I b h‖ := by
    intro h hh
    have hu0 : sliceEmbed I h ≠ 0 := fun h0 ↦
      hh (norm_eq_zero.mp (by rw [← norm_sliceEmbed hI, h0, norm_zero]))
    have hsub : (sliceEmbed I h)⁻¹ * (f (sliceEmbed I (z + h)) - f (sliceEmbed I z)) - b =
        (sliceEmbed I h)⁻¹ *
          (f (sliceEmbed I (z + h)) - f (sliceEmbed I z) - sliceEmbed I h * b) := by
      symm; rw [mul_sub, inv_mul_cancel_left₀ hu0]
    rw [sliceRightMulCLM_apply, hsub, norm_mul, norm_inv, norm_sliceEmbed hI]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hmem⟩ := h ε hε
    refine ⟨δ, hδ, fun h0 hh0 hdist ↦ ?_⟩
    have hdist' : dist (z + h0) z < δ := by simpa [dist_eq_norm] using hdist
    have hbound := hmem hdist'
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity), add_sub_cancel_left] at hbound
    rw [dist_eq_norm, hnorm_eq h0 hh0]
    exact hbound
  · intro h ε hε
    obtain ⟨δ, hδ, hmem⟩ := h ε hε
    refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    by_cases hxz : x' - z = 0
    · simp [hxz, hε]
    · have hdist : dist (x' - z) 0 < δ := by simpa [dist_eq_norm] using hx'
      have hbound := hmem hxz hdist
      rw [dist_eq_norm, hnorm_eq (x' - z) hxz, add_sub_cancel] at hbound
      exact hbound

/-- Every constant function $q \mapsto c$ has left slice derivative $0$. -/
theorem hasLeftSliceDerivAt_const (c I : ℍ) (z : ℂ) :
    HasLeftSliceDerivAt (fun _ : ℍ ↦ c) I z 0 := by
  simpa [hasLeftSliceDerivAt_iff] using hasFDerivAt_const c z

/-- Every constant function $q \mapsto c$ is left slice regular on any $U \subseteq \mathbb{H}$. -/
theorem isLeftSliceRegularOn_const (c : ℍ) (U : Set ℍ) :
    IsLeftSliceRegularOn (fun _ : ℍ ↦ c) U :=
  fun I _ z _ ↦ ⟨0, hasLeftSliceDerivAt_const c I z⟩

/-- The identity map $q \mapsto q$ has left slice derivative $1$. -/
theorem hasLeftSliceDerivAt_id (I : ℍ) (z : ℂ) :
    HasLeftSliceDerivAt (fun q : ℍ ↦ q) I z 1 := by
  have hclm : sliceRightMulCLM I 1 = sliceEmbedCLM I := by ext1 h; simp
  have hfn : (fun w : ℂ ↦ sliceEmbed I w) = ⇑(sliceEmbedCLM I) :=
    funext fun w ↦ (sliceEmbedCLM_apply I w).symm
  rw [hasLeftSliceDerivAt_iff, hclm, hfn]; exact (sliceEmbedCLM I).hasFDerivAt

/-- The identity map $q \mapsto q$ is left slice regular on any $U \subseteq \mathbb{H}$. -/
theorem isLeftSliceRegularOn_id (U : Set ℍ) : IsLeftSliceRegularOn (fun q : ℍ ↦ q) U :=
  fun I _ z _ ↦ ⟨1, hasLeftSliceDerivAt_id I z⟩

/-- Left slice derivatives add under pointwise addition. -/
theorem HasLeftSliceDerivAt.add {f g : ℍ → ℍ} {I : ℍ} {z : ℂ} {b₁ b₂ : ℍ}
    (hf : HasLeftSliceDerivAt f I z b₁) (hg : HasLeftSliceDerivAt g I z b₂) :
    HasLeftSliceDerivAt (fun q ↦ f q + g q) I z (b₁ + b₂) := by
  rw [hasLeftSliceDerivAt_iff, sliceRightMulCLM_add]; exact HasFDerivAt.add hf hg

/-- Left slice derivatives subtract under pointwise subtraction. -/
theorem HasLeftSliceDerivAt.sub {f g : ℍ → ℍ} {I : ℍ} {z : ℂ} {b₁ b₂ : ℍ}
    (hf : HasLeftSliceDerivAt f I z b₁) (hg : HasLeftSliceDerivAt g I z b₂) :
    HasLeftSliceDerivAt (fun q ↦ f q - g q) I z (b₁ - b₂) := by
  rw [hasLeftSliceDerivAt_iff, sliceRightMulCLM_sub]; exact HasFDerivAt.sub hf hg

/-- Left slice derivatives negate under pointwise negation. -/
theorem HasLeftSliceDerivAt.neg {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b) : HasLeftSliceDerivAt (fun q ↦ -f q) I z (-b) := by
  rw [hasLeftSliceDerivAt_iff, sliceRightMulCLM_neg]; exact HasFDerivAt.neg hf

/-- Left slice derivatives scale under real scalar multiplication. -/
theorem HasLeftSliceDerivAt.real_smul {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (r : ℝ) (hf : HasLeftSliceDerivAt f I z b) :
    HasLeftSliceDerivAt (fun q ↦ r • f q) I z (r • b) := by
  rw [hasLeftSliceDerivAt_iff, sliceRightMulCLM_smul]; exact HasFDerivAt.const_smul hf r

/-- Right multiplication by $c \in \mathbb{H}$ multiplies the left slice derivative on the right by
$c$. -/
theorem HasLeftSliceDerivAt.mul_const {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b) (c : ℍ) :
    HasLeftSliceDerivAt (fun q ↦ f q * c) I z (b * c) := by
  have hcomp : ((ContinuousLinearMap.mul ℝ ℍ).flip c).comp (sliceRightMulCLM I b) =
      sliceRightMulCLM I (b * c) := by ext1 h; simp [mul_assoc]
  rw [hasLeftSliceDerivAt_iff, ← hcomp]
  exact ((ContinuousLinearMap.mul ℝ ℍ).flip c).hasFDerivAt.comp z hf

/-- Left slice derivatives commute with finite sums. -/
theorem HasLeftSliceDerivAt.sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℍ} {b : ι → ℍ}
    {I : ℍ} {z : ℂ} (hf : ∀ i ∈ s, HasLeftSliceDerivAt (f i) I z (b i)) :
    HasLeftSliceDerivAt (fun q ↦ ∑ i ∈ s, f i q) I z (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLeftSliceDerivAt_const 0 I z
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Left slice regularity on $U$ is closed under pointwise addition. -/
theorem IsLeftSliceRegularOn.add {f g : ℍ → ℍ} {U : Set ℍ}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) :
    IsLeftSliceRegularOn (fun q ↦ f q + g q) U := fun _ hI _ hz ↦ by
  obtain ⟨b₁, hb₁⟩ := hf hI hz; obtain ⟨b₂, hb₂⟩ := hg hI hz; exact ⟨b₁ + b₂, hb₁.add hb₂⟩

/-- Left slice regularity on $U$ is closed under pointwise subtraction. -/
theorem IsLeftSliceRegularOn.sub {f g : ℍ → ℍ} {U : Set ℍ}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) :
    IsLeftSliceRegularOn (fun q ↦ f q - g q) U := fun _ hI _ hz ↦ by
  obtain ⟨b₁, hb₁⟩ := hf hI hz; obtain ⟨b₂, hb₂⟩ := hg hI hz; exact ⟨b₁ - b₂, hb₁.sub hb₂⟩

/-- Left slice regularity on $U$ is closed under pointwise negation. -/
theorem IsLeftSliceRegularOn.neg {f : ℍ → ℍ} {U : Set ℍ} (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn (fun q ↦ -f q) U :=
  fun _ hI _ hz ↦ let ⟨b, hb⟩ := hf hI hz; ⟨-b, hb.neg⟩

/-- Left slice regularity on $U$ is closed under real scalar multiplication. -/
theorem IsLeftSliceRegularOn.real_smul {f : ℍ → ℍ} {U : Set ℍ}
    (r : ℝ) (hf : IsLeftSliceRegularOn f U) : IsLeftSliceRegularOn (fun q ↦ r • f q) U :=
  fun _ hI _ hz ↦ let ⟨b, hb⟩ := hf hI hz; ⟨r • b, hb.real_smul r⟩

/-- Left slice regularity on $U$ is closed under right multiplication by quaternionic constants. -/
theorem IsLeftSliceRegularOn.mul_const {f : ℍ → ℍ} {U : Set ℍ}
    (hf : IsLeftSliceRegularOn f U) (c : ℍ) : IsLeftSliceRegularOn (fun q ↦ f q * c) U :=
  fun _ hI _ hz ↦ let ⟨b, hb⟩ := hf hI hz; ⟨b * c, hb.mul_const c⟩

/-- Left slice regularity on $U$ is closed under finite sums. -/
theorem IsLeftSliceRegularOn.sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℍ} {U : Set ℍ}
    (hf : ∀ i ∈ s, IsLeftSliceRegularOn (f i) U) :
    IsLeftSliceRegularOn (fun q ↦ ∑ i ∈ s, f i q) U :=
  fun I hI z hz ↦ ⟨∑ i ∈ s, leftSliceDeriv (f i) I z,
    HasLeftSliceDerivAt.sum fun i hi ↦ (hf i hi).hasLeftSliceDerivAt hI hz⟩

/-- Bridge from complex differentiability: if $I \in \mathbb{S}$ and $f(\iota_I(w)) = \iota_I(F(w))$
near $z$, where $F$ has complex derivative $f'$ at $z$, then $f$ has left slice derivative
$\iota_I(f')$ along $I$ at $z$. -/
theorem hasLeftSliceDerivAt_of_hasDerivAt_sliceEmbed {f : ℍ → ℍ} {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) {F : ℂ → ℂ} {z f' : ℂ}
    (hEq : ∀ᶠ w in 𝓝 z, f (sliceEmbed I w) = sliceEmbed I (F w)) (hF : HasDerivAt F f' z) :
    HasLeftSliceDerivAt f I z (sliceEmbed I f') := by
  have hcomp : (sliceEmbedCLM I).comp (f' • (1 : ℂ →L[ℝ] ℂ)) =
      sliceRightMulCLM I (sliceEmbed I f') := by ext1 h; simp [mul_comm f' h, sliceEmbed_mul hI]
  have hfn : (fun w : ℂ ↦ sliceEmbed I (F w)) = ⇑(sliceEmbedCLM I) ∘ F :=
    funext fun w ↦ (sliceEmbedCLM_apply I (F w)).symm
  have hJF : HasFDerivAt (fun w : ℂ ↦ sliceEmbed I (F w))
      (sliceRightMulCLM I (sliceEmbed I f')) z := by
    rw [hfn, ← hcomp]; exact (sliceEmbedCLM I).hasFDerivAt.comp z hF.complexToReal_fderiv
  exact HasFDerivAt.congr_of_eventuallyEq hJF hEq

/-- For $I \in \mathbb{S}$ and $n \in \mathbb{N}$, $q \mapsto q^n$ has left slice derivative
$n\,\iota_I(z)^{n-1}$ along $I$ at $z$. -/
theorem hasLeftSliceDerivAt_pow {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (n : ℕ) (z : ℂ) :
    HasLeftSliceDerivAt (fun q : ℍ ↦ q ^ n) I z ((n : ℝ) • sliceEmbed I z ^ (n - 1)) := by
  have hderiv := hasLeftSliceDerivAt_of_hasDerivAt_sliceEmbed (f := fun q : ℍ ↦ q ^ n) hI
    (Eventually.of_forall fun w ↦ (sliceEmbed_pow hI w n).symm) (hasDerivAt_pow n z)
  have hn : ((n : ℂ) * z ^ (n - 1)) = (n : ℝ) • z ^ (n - 1) := by simp [Complex.real_smul]
  rwa [hn, sliceEmbed_smul, sliceEmbed_pow hI] at hderiv

/-- Every monomial $q \mapsto q^n$ is left slice regular on any $U \subseteq \mathbb{H}$. -/
theorem isLeftSliceRegularOn_pow (n : ℕ) (U : Set ℍ) :
    IsLeftSliceRegularOn (fun q : ℍ ↦ q ^ n) U :=
  fun _ hI z _ ↦ ⟨(n : ℝ) • sliceEmbed _ z ^ (n - 1), hasLeftSliceDerivAt_pow hI n z⟩

/-- Every right-coefficient polynomial $q \mapsto \sum_{k < n} q^k a_k$ is left slice regular on
any $U \subseteq \mathbb{H}$. -/
theorem isLeftSliceRegularOn_sum_pow_mul_const (n : ℕ) (a : ℕ → ℍ) (U : Set ℍ) :
    IsLeftSliceRegularOn (fun q : ℍ ↦ ∑ k ∈ Finset.range n, q ^ k * a k) U :=
  IsLeftSliceRegularOn.sum fun k _ ↦ (isLeftSliceRegularOn_pow k U).mul_const (a k)

private lemma summable_pow_mul_const_of_norm_lt {a : ℕ → ℍ} {R : ℝ}
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n))
    {q : ℍ} (hq : ‖q‖ < R) : Summable (fun n : ℕ ↦ q ^ n * a n) :=
  Summable.of_norm_bounded (hconv ‖q‖ (norm_nonneg q) hq) fun n ↦ by
    rw [norm_mul, norm_pow, mul_comm]

private lemma summable_nat_mul_pow_mul_norm_of_lt {a : ℕ → ℍ} {R : ℝ}
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1) * ‖a n‖) := by
  set r₁ : ℝ := (r + R) / 2 with hr₁_def
  have hr₁_pos : 0 < r₁ := by linarith
  have hrr₁ : r < r₁ := by linarith
  have hr₁R : r₁ < R := by linarith
  have hq0 : 0 ≤ r / r₁ := div_nonneg hr0 hr₁_pos.le
  have hq1 : ‖r / r₁‖ < 1 := by rw [Real.norm_of_nonneg hq0, div_lt_one hr₁_pos]; exact hrr₁
  have hmaj : Summable (fun m : ℕ ↦ r₁⁻¹ * ((m : ℝ) ^ 1 * (r / r₁) ^ m + (r / r₁) ^ m)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq1).add
      (summable_geometric_of_lt_one hq0 ((div_lt_one hr₁_pos).mpr hrr₁))).mul_left r₁⁻¹
  have htail : ∀ᶠ m : ℕ in atTop, ‖a (m + 1)‖ * r₁ ^ (m + 1) ≤ 1 :=
    (((summable_nat_add_iff 1).mpr (hconv r₁ hr₁_pos.le hr₁R)).tendsto_atTop_zero).eventually
      (ge_mem_nhds zero_lt_one)
  rw [← summable_nat_add_iff 1]
  refine hmaj.of_norm_bounded_eventually_nat ?_
  filter_upwards [htail] with m hm
  simp only [Nat.add_sub_cancel]
  rw [Real.norm_of_nonneg (by positivity)]
  have hr₁m : r₁ ^ m ≠ 0 := pow_ne_zero m hr₁_pos.ne'
  have hid : ((m + 1 : ℕ) : ℝ) * r ^ m * ‖a (m + 1)‖ =
      r₁⁻¹ * ((m : ℝ) ^ 1 * (r / r₁) ^ m + (r / r₁) ^ m) * (‖a (m + 1)‖ * r₁ ^ (m + 1)) := by
    rw [pow_one, div_pow, pow_succ r₁ m]; field_simp [hr₁_pos.ne', hr₁m]; push_cast; ring
  rw [hid]; exact mul_le_of_le_one_right (by positivity) hm

private lemma summable_deriv_pow_mul_const_of_norm_lt {a : ℕ → ℍ} {R : ℝ}
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n))
    {q : ℍ} (hq : ‖q‖ < R) :
    Summable (fun n : ℕ ↦ ((n : ℝ) • q ^ (n - 1)) * a n) :=
  Summable.of_norm_bounded (summable_nat_mul_pow_mul_norm_of_lt hconv (norm_nonneg q) hq) fun n ↦ by
    rw [norm_mul, norm_smul, Real.norm_natCast, norm_pow, mul_assoc]

private noncomputable def sliceRightMulCLML (I : ℍ) : ℍ →L[ℝ] (ℂ →L[ℝ] ℍ) :=
  ((ContinuousLinearMap.compL ℝ ℂ ℍ ℍ).flip (sliceEmbedCLM I)).comp
    (ContinuousLinearMap.mul ℝ ℍ).flip

/-- Term-by-term left slice derivative of $\sum_{n=0}^\infty q^n a_n$ along $I \in \mathbb{S}$ for
$|z| < R$. -/
theorem hasLeftSliceDerivAt_tsum_pow_mul_const {a : ℕ → ℍ} {R : ℝ}
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n))
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : ‖z‖ < R) :
    HasLeftSliceDerivAt (fun q : ℍ ↦ ∑' n : ℕ, q ^ n * a n) I z
      (∑' n : ℕ, ((n : ℝ) • sliceEmbed I z ^ (n - 1)) * a n) := by
  set r : ℝ := (‖z‖ + R) / 2 with hr_def
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hz
  have hr_pos : 0 < r := by linarith [norm_nonneg z]
  have hzr : ‖z‖ < r := by linarith
  have hrR : r < R := by linarith
  have hu := summable_nat_mul_pow_mul_norm_of_lt hconv hr_pos.le hrR
  have hf : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      HasFDerivAt (fun y : ℂ ↦ sliceEmbed I y ^ n * a n)
        (sliceRightMulCLM I (((n : ℝ) • sliceEmbed I w ^ (n - 1)) * a n)) w :=
    fun n w _ ↦ (hasLeftSliceDerivAt_pow hI n w).mul_const (a n)
  have hf' : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      ‖sliceRightMulCLM I (((n : ℝ) • sliceEmbed I w ^ (n - 1)) * a n)‖ ≤
        (n : ℝ) * r ^ (n - 1) * ‖a n‖ := by
    intro n w hw
    have hw_le : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    set d : ℍ := ((n : ℝ) • sliceEmbed I w ^ (n - 1)) * a n
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d) fun h ↦ ?_).trans ?_
    · rw [sliceRightMulCLM_apply, norm_mul, norm_sliceEmbed hI, mul_comm]
    · rw [norm_mul, norm_smul, Real.norm_natCast, norm_pow, norm_sliceEmbed hI]; gcongr
  have hf0 : Summable (fun n : ℕ ↦ sliceEmbed I 0 ^ n * a n) := by
    simpa only [sliceEmbed_zero] using
      summable_pow_mul_const_of_norm_lt hconv (q := 0) (by simpa using hR_pos)
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hf hf' (Metric.mem_ball_self hr_pos) hf0
    (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
  have hsum_d : Summable (fun n : ℕ ↦ ((n : ℝ) • sliceEmbed I z ^ (n - 1)) * a n) :=
    summable_deriv_pow_mul_const_of_norm_lt hconv (by rwa [norm_sliceEmbed hI])
  have hmap : (∑' n : ℕ, sliceRightMulCLM I (((n : ℝ) • sliceEmbed I z ^ (n - 1)) * a n)) =
      sliceRightMulCLM I (∑' n : ℕ, ((n : ℝ) • sliceEmbed I z ^ (n - 1)) * a n) :=
    ((sliceRightMulCLML I).map_tsum hsum_d).symm
  exact hasLeftSliceDerivAt_iff.mpr (hmap ▸ htsum)

/-- Every convergent right-coefficient power series $q \mapsto \sum_{n=0}^\infty q^n a_n$ on
$B_{\mathbb{H}}(0, R)$ is left slice regular on $B_{\mathbb{H}}(0, R)$. -/
theorem isLeftSliceRegularOn_tsum_pow_mul_const {a : ℕ → ℍ} {R : ℝ}
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n)) :
    IsLeftSliceRegularOn (fun q : ℍ ↦ ∑' n : ℕ, q ^ n * a n) (Metric.ball 0 R) := by
  intro I hI z hz
  have hz_lt : ‖z‖ < R := by
    simpa [mem_slicePreimage_iff, Metric.mem_ball, dist_zero_right, norm_sliceEmbed hI] using hz
  exact ⟨_, hasLeftSliceDerivAt_tsum_pow_mul_const hconv hI hz_lt⟩

/-- Non-vacuity witness: $q \mapsto q^2$ is left slice regular on all of $\mathbb{H}$. -/
theorem isLeftSliceRegularOn_sq : IsLeftSliceRegularOn (fun q : ℍ ↦ q ^ 2) Set.univ :=
  isLeftSliceRegularOn_pow 2 Set.univ

/-- Quaternionic conjugation $q \mapsto \bar{q}$ fails to admit a left slice derivative along any
$I \in \mathbb{S}$ at any $z \in \mathbb{C}$. -/
theorem not_hasLeftSliceDerivAt_star {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) (b : ℍ) :
    ¬ HasLeftSliceDerivAt (fun q : ℍ ↦ star q) I z b := by
  intro hb
  have hfun : (fun w : ℂ ↦ star (sliceEmbed I w)) = ⇑(sliceEmbedCLM (-I)) :=
    funext fun w ↦ by rw [sliceEmbedCLM_apply, sliceEmbed_neg_left, star_sliceEmbed hI]
  have hfd : HasFDerivAt (fun w : ℂ ↦ star (sliceEmbed I w)) (sliceEmbedCLM (-I)) z := by
    rw [hfun]; exact (sliceEmbedCLM (-I)).hasFDerivAt
  have heq : sliceRightMulCLM I b = sliceEmbedCLM (-I) := HasFDerivAt.unique hb hfd
  have hb1 : b = 1 := by simpa using DFunLike.congr_fun heq 1
  have hbI : I * b = -I := by simpa using DFunLike.congr_fun heq Complex.I
  rw [hb1, mul_one] at hbI
  have h2I : (2 : ℝ) • I = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hbI
  exact ne_zero_of_mem_imaginaryUnitSphere hI ((smul_eq_zero.mp h2I).resolve_left two_ne_zero)

/-- Non-tautology witness: $q \mapsto \bar{q}$ is not left slice regular on any nonempty subset
$U \subseteq \mathbb{H}$. -/
theorem not_isLeftSliceRegularOn_star {U : Set ℍ} (hU : U.Nonempty) :
    ¬ IsLeftSliceRegularOn (fun q : ℍ ↦ star q) U := by
  intro hreg
  obtain ⟨q, hq⟩ := hU
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ slicePreimage I U := by
    simpa [mem_slicePreimage_iff, hIq] using hq
  obtain ⟨b, hb⟩ := hreg hI hz
  exact not_hasLeftSliceDerivAt_star hI _ b hb

end CauchyRiemannAndAlgebra

end PaperLib.Quaternion
