/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Smooth Strongly Convex Function Classes and Subdifferential Calculus

Extended-real function classes `PaperLib.Optimization.IsSmoothStronglyConvex`
($\mathcal{F}_{\mu, L}(H)$) and `PaperLib.Optimization.IsSmoothStronglyConvexMin`
($\mathcal{F}_{\mu, L}(H)$ with an attained global minimizer $x^\star$), parameterized by strong
convexity modulus $\mu \in \mathbb{R}$ and extended-real subgradient Lipschitz constant
$L \in \mathbb{R} \cup \{\infty\}$, together with Fréchet differentiability equivalences,
Moreau–Rockafellar finite-sum minimizer optimality rules, and quadratic witnesses on real inner
product and Hilbert spaces.

## Main definitions

- `PaperLib.Optimization.IsSubgradLipschitz`: extended-real subgradient Lipschitzness.
- `PaperLib.Optimization.IsSmoothStronglyConvex`: smooth strongly convex class
  $\mathcal{F}_{\mu, L}(H)$.
- `PaperLib.Optimization.IsSmoothStronglyConvexMin`: minimizer-constrained subclass
  $\mathcal{M}_{\mu, L}(x^\star)$.
- `PaperLib.Optimization.quadMinFun`: centered quadratic benchmark potential.

## Main results

- **Subgradient Lipschitzness**: `PaperLib.Optimization.isSubgradLipschitz_def`,
  `PaperLib.Optimization.isSubgradLipschitz_iff`,
  `PaperLib.Optimization.isSubgradLipschitz_top_iff`,
  `PaperLib.Optimization.isSubgradLipschitz_coe_iff`,
  `PaperLib.Optimization.IsSubgradLipschitz.mono`.
- **Smooth strongly convex classes**: `PaperLib.Optimization.isSmoothStronglyConvex_def`,
  `PaperLib.Optimization.isSmoothStronglyConvex_iff`,
  `PaperLib.Optimization.IsSmoothStronglyConvex.ne_bot`,
  `PaperLib.Optimization.IsSmoothStronglyConvex.exists_ne_top`,
  `PaperLib.Optimization.IsSmoothStronglyConvex.convex_epigraph`,
  `PaperLib.Optimization.IsSmoothStronglyConvex.lowerSemicontinuous`,
  `PaperLib.Optimization.IsSmoothStronglyConvex.isClosed_epigraph`,
  `PaperLib.Optimization.IsSmoothStronglyConvex.mono`,
  `PaperLib.Optimization.isSmoothStronglyConvexMin_def`,
  `PaperLib.Optimization.isSmoothStronglyConvexMin_iff`,
  `PaperLib.Optimization.IsSmoothStronglyConvexMin.zero_mem_subdifferential`,
  `PaperLib.Optimization.IsSmoothStronglyConvexMin.ne_top_at`,
  `PaperLib.Optimization.IsSmoothStronglyConvexMin.mono`.
- **Smoothness equivalences & constructors**:
  `PaperLib.Optimization.isSmoothStronglyConvex_coe_iff_hasLipschitzGrad`,
  `PaperLib.Optimization.isSmoothStronglyConvex_coe_iff_isStronglySmoothWith`,
  `PaperLib.Optimization.isSmoothStronglyConvex_coe_of_hasLipschitzGrad`,
  `PaperLib.Optimization.isSmoothStronglyConvex_top_of_strongConvexOn`,
  `PaperLib.Optimization.isSmoothStronglyConvex_top_of_convexOn_continuous`.
- **Moreau–Rockafellar sum & minimizer optimality**:
  `PaperLib.Optimization.isMinOn_add_of_mem_subdifferential_neg`,
  `PaperLib.Optimization.isMinOn_sum_add_iff_exists_mem_subdifferential`,
  `PaperLib.Optimization.isMinOn_sum_iff_exists_mem_subdifferential`,
  `PaperLib.Optimization.isMinOn_add_iff_exists_mem_subdifferential`.
- **Quadratic potential & witnesses**: `PaperLib.Optimization.quadMinFun_def`,
  `PaperLib.Optimization.quadMinFun_apply`,
  `PaperLib.Optimization.isSmoothStronglyConvexMin_quadMinFun`,
  `PaperLib.Optimization.exists_nontrivial_isSmoothStronglyConvexMin`,
  `PaperLib.Optimization.exists_nontrivial_not_isSmoothStronglyConvex`.

## References

- A. B. Taylor, J. M. Hendrickx, F. Glineur, *Smooth strongly convex interpolation and exact
  worst-case performance of first-order methods*, Math. Program. **161** (2017), 307–345,
  doi:10.1007/s10107-016-1009-3.
- H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer (2017), doi:10.1007/978-3-319-48311-5.
- Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer (2018),
  doi:10.1007/978-3-319-91578-4.
* Moslem Zamani, François Glineur, Julien M. Hendrickx, *On the Set of Possible Minimizers of a
  Sum of Convex Functions*, arXiv:2403.05467 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Subgradient Lipschitzness on real inner product spaces -/

section SubgradLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real functional `f : H → EReal` has `L`-Lipschitz subgradients
(`L : WithTop ℝ`) when for every finite realization `L = (L₀ : WithTop ℝ)`, all subgradients
`g₁ ∈ ∂f(x₁)` and `g₂ ∈ ∂f(x₂)` satisfy `‖g₁ - g₂‖ ≤ L₀ * ‖x₁ - x₂‖`. -/
@[expose] def IsSubgradLipschitz (L : WithTop ℝ) (f : H → EReal) : Prop :=
  ∀ L₀ : ℝ, L = (L₀ : WithTop ℝ) → ∀ ⦃x₁ x₂ g₁ g₂ : H⦄,
    g₁ ∈ TauCeti.subdifferential (innerₗ H) f x₁ →
    g₂ ∈ TauCeti.subdifferential (innerₗ H) f x₂ →
    ‖g₁ - g₂‖ ≤ L₀ * ‖x₁ - x₂‖

/-- Definitional unfolding of `PaperLib.Optimization.IsSubgradLipschitz`. -/
theorem isSubgradLipschitz_def (L : WithTop ℝ) (f : H → EReal) :
    IsSubgradLipschitz L f =
      (∀ L₀ : ℝ, L = (L₀ : WithTop ℝ) → ∀ ⦃x₁ x₂ g₁ g₂ : H⦄,
        g₁ ∈ TauCeti.subdifferential (innerₗ H) f x₁ →
        g₂ ∈ TauCeti.subdifferential (innerₗ H) f x₂ →
        ‖g₁ - g₂‖ ≤ L₀ * ‖x₁ - x₂‖) := rfl

/-- Characterization of `PaperLib.Optimization.IsSubgradLipschitz`. -/
@[grind =]
theorem isSubgradLipschitz_iff {L : WithTop ℝ} {f : H → EReal} :
    IsSubgradLipschitz L f ↔
      ∀ L₀ : ℝ, L = (L₀ : WithTop ℝ) → ∀ ⦃x₁ x₂ g₁ g₂ : H⦄,
        g₁ ∈ TauCeti.subdifferential (innerₗ H) f x₁ →
        g₂ ∈ TauCeti.subdifferential (innerₗ H) f x₂ →
        ‖g₁ - g₂‖ ≤ L₀ * ‖x₁ - x₂‖ := Iff.rfl

/-- At `L = ⊤`, `PaperLib.Optimization.IsSubgradLipschitz ⊤ f` holds vacuously for every `f`. -/
@[simp, grind =]
theorem isSubgradLipschitz_top_iff {f : H → EReal} :
    IsSubgradLipschitz ⊤ f ↔ True := by
  simp only [isSubgradLipschitz_iff, WithTop.top_ne_coe, IsEmpty.forall_iff, forall_const]

/-- At a finite `L₀ : ℝ`, `PaperLib.Optimization.IsSubgradLipschitz (L₀ : WithTop ℝ) f` states
that `∂f` is `L₀`-Lipschitz on its graph. -/
@[grind =]
theorem isSubgradLipschitz_coe_iff {L₀ : ℝ} {f : H → EReal} :
    IsSubgradLipschitz (L₀ : WithTop ℝ) f ↔
      ∀ ⦃x₁ x₂ g₁ g₂ : H⦄,
        g₁ ∈ TauCeti.subdifferential (innerₗ H) f x₁ →
        g₂ ∈ TauCeti.subdifferential (innerₗ H) f x₂ →
        ‖g₁ - g₂‖ ≤ L₀ * ‖x₁ - x₂‖ := by
  simp only [isSubgradLipschitz_iff, WithTop.coe_inj, forall_eq']

/-- Monotonicity of `PaperLib.Optimization.IsSubgradLipschitz` in `L : WithTop ℝ`. -/
theorem IsSubgradLipschitz.mono {L₁ L₂ : WithTop ℝ} {f : H → EReal}
    (h : L₁ ≤ L₂) (hf : IsSubgradLipschitz L₁ f) : IsSubgradLipschitz L₂ f := by
  intro L₂₀ hL₂ x₁ x₂ g₁ g₂ hg₁ hg₂
  subst hL₂
  obtain ⟨L₁₀, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  have hle : L₁₀ ≤ L₂₀ := WithTop.coe_le_coe.mp h
  exact (isSubgradLipschitz_coe_iff.mp hf hg₁ hg₂).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end SubgradLipschitz

/-! ### Smooth strongly convex function classes -/

section SmoothStronglyConvexClasses

/-- Class `ℱ_{μ, L}(H)` of proper, lower semicontinuous, `μ`-strongly convex extended-real
functionals on `H` with `L`-Lipschitz subgradients (`L : WithTop ℝ`). -/
class IsSmoothStronglyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (L : WithTop ℝ) (f : H → EReal) : Prop where
  inGamma0 : TauCeti.InGamma0 f
  stronglyConvex : VariationalAnalysis.IsStronglyConvexWith μ f
  subgradLipschitz : IsSubgradLipschitz L f

/-- Class of functionals in `PaperLib.Optimization.IsSmoothStronglyConvex μ L f` attaining their
global minimum on `Set.univ` at `xStar`. -/
class IsSmoothStronglyConvexMin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (L : WithTop ℝ) (xStar : H) (f : H → EReal) : Prop extends
    IsSmoothStronglyConvex μ L f where
  isMinOn : IsMinOn f Set.univ xStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definitional unfolding of `PaperLib.Optimization.IsSmoothStronglyConvex`. -/
theorem isSmoothStronglyConvex_def (μ : ℝ) (L : WithTop ℝ) (f : H → EReal) :
    IsSmoothStronglyConvex μ L f =
      (TauCeti.InGamma0 f ∧ VariationalAnalysis.IsStronglyConvexWith μ f ∧
        IsSubgradLipschitz L f) :=
  propext ⟨fun h ↦ ⟨h.inGamma0, h.stronglyConvex, h.subgradLipschitz⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2,
      h3⟩⟩

/-- Logical characterization of `PaperLib.Optimization.IsSmoothStronglyConvex`. -/
@[grind =]
theorem isSmoothStronglyConvex_iff {μ : ℝ} {L : WithTop ℝ} {f : H → EReal} :
    IsSmoothStronglyConvex μ L f ↔
      TauCeti.InGamma0 f ∧ VariationalAnalysis.IsStronglyConvexWith μ f ∧
        IsSubgradLipschitz L f :=
  ⟨fun h ↦ ⟨h.inGamma0, h.stronglyConvex, h.subgradLipschitz⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A functional in `PaperLib.Optimization.IsSmoothStronglyConvex` never takes the value `⊥`. -/
theorem IsSmoothStronglyConvex.ne_bot {μ : ℝ} {L : WithTop ℝ} {f : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f) (x : H) : f x ≠ ⊥ :=
  hf.inGamma0.isProper.ne_bot x

/-- A functional in `PaperLib.Optimization.IsSmoothStronglyConvex` has nonempty effective domain.
-/
theorem IsSmoothStronglyConvex.exists_ne_top {μ : ℝ} {L : WithTop ℝ} {f : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f) : ∃ x : H, f x ≠ ⊤ :=
  hf.inGamma0.isProper.exists_ne_top

/-- A functional in `PaperLib.Optimization.IsSmoothStronglyConvex` has convex real epigraph. -/
theorem IsSmoothStronglyConvex.convex_epigraph {μ : ℝ} {L : WithTop ℝ} {f : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f) : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} :=
  hf.inGamma0.convex_epigraph

/-- A functional in `PaperLib.Optimization.IsSmoothStronglyConvex` is lower semicontinuous. -/
theorem IsSmoothStronglyConvex.lowerSemicontinuous {μ : ℝ} {L : WithTop ℝ} {f : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f) : LowerSemicontinuous f :=
  hf.inGamma0.lowerSemicontinuous

/-- A functional in `PaperLib.Optimization.IsSmoothStronglyConvex` has closed real epigraph in
`H × ℝ`. -/
theorem IsSmoothStronglyConvex.isClosed_epigraph {μ : ℝ} {L : WithTop ℝ} {f : H → EReal}
    (hf : IsSmoothStronglyConvex μ L f) : IsClosed {p : H × ℝ | f p.1 ≤ p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, r⟩ hnr
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hnr
  obtain ⟨q, hrq, hqf⟩ := EReal.lt_iff_exists_real_btwn.1 hnr
  have hmem : (x, r) ∈ (f ⁻¹' Ioi (q : EReal)) ×ˢ Iio q :=
    ⟨hqf, EReal.coe_lt_coe_iff.1 hrq⟩
  have hopen : IsOpen ((f ⁻¹' Ioi (q : EReal)) ×ˢ Iio q) :=
    (hf.lowerSemicontinuous.isOpen_preimage (q : EReal)).prod isOpen_Iio
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  rintro ⟨x', r'⟩ ⟨hx', hr'⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  exact (EReal.coe_lt_coe_iff.2 hr').trans hx'

/-- Parameter monotonicity of `PaperLib.Optimization.IsSmoothStronglyConvex`: shrinking `μ` and
enlarging `L` preserves membership. -/
theorem IsSmoothStronglyConvex.mono {μ₁ μ₂ : ℝ} {L₁ L₂ : WithTop ℝ} {f : H → EReal}
    (hμ : μ₂ ≤ μ₁) (hL : L₁ ≤ L₂) (hf : IsSmoothStronglyConvex μ₁ L₁ f) :
    IsSmoothStronglyConvex μ₂ L₂ f :=
  ⟨hf.inGamma0, hf.stronglyConvex.mono hμ, hf.subgradLipschitz.mono hL⟩

/-- Definitional unfolding of `PaperLib.Optimization.IsSmoothStronglyConvexMin`. -/
theorem isSmoothStronglyConvexMin_def (μ : ℝ) (L : WithTop ℝ) (xStar : H) (f : H → EReal) :
    IsSmoothStronglyConvexMin μ L xStar f =
      (IsSmoothStronglyConvex μ L f ∧ IsMinOn f Set.univ xStar) :=
  propext ⟨fun h ↦ ⟨h.toIsSmoothStronglyConvex, h.isMinOn⟩,
    fun ⟨h1, h2⟩ ↦ { toIsSmoothStronglyConvex := h1, isMinOn := h2 }⟩

/-- Logical characterization of `PaperLib.Optimization.IsSmoothStronglyConvexMin`. -/
@[grind =]
theorem isSmoothStronglyConvexMin_iff {μ : ℝ} {L : WithTop ℝ} {xStar : H} {f : H → EReal} :
    IsSmoothStronglyConvexMin μ L xStar f ↔
      IsSmoothStronglyConvex μ L f ∧ IsMinOn f Set.univ xStar :=
  ⟨fun h ↦ ⟨h.toIsSmoothStronglyConvex, h.isMinOn⟩,
    fun ⟨h1, h2⟩ ↦ { toIsSmoothStronglyConvex := h1, isMinOn := h2 }⟩

/-- First-order optimality condition for `PaperLib.Optimization.IsSmoothStronglyConvexMin`:
`0 ∈ ∂f(xStar)`. -/
theorem IsSmoothStronglyConvexMin.zero_mem_subdifferential {μ : ℝ} {L : WithTop ℝ} {xStar : H}
    {f : H → EReal} (hf : IsSmoothStronglyConvexMin μ L xStar f) :
    (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f xStar :=
  (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
    ⟨hf.ne_bot, hf.exists_ne_top⟩).mpr hf.isMinOn

/-- At the global minimizer `xStar`, `f xStar` is finite (`≠ ⊤`). -/
theorem IsSmoothStronglyConvexMin.ne_top_at {μ : ℝ} {L : WithTop ℝ} {xStar : H} {f : H → EReal}
    (hf : IsSmoothStronglyConvexMin μ L xStar f) : f xStar ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hf.zero_mem_subdifferential

/-- Parameter monotonicity of `PaperLib.Optimization.IsSmoothStronglyConvexMin`. -/
theorem IsSmoothStronglyConvexMin.mono {μ₁ μ₂ : ℝ} {L₁ L₂ : WithTop ℝ} {xStar : H}
    {f : H → EReal} (hμ : μ₂ ≤ μ₁) (hL : L₁ ≤ L₂)
    (hf : IsSmoothStronglyConvexMin μ₁ L₁ xStar f) :
    IsSmoothStronglyConvexMin μ₂ L₂ xStar f :=
  { toIsSmoothStronglyConvex := hf.toIsSmoothStronglyConvex.mono hμ hL, isMinOn := hf.isMinOn }

end SmoothStronglyConvexClasses

/-! ### Smoothness equivalences and constructors on Hilbert spaces -/

section SmoothnessEquivalences

private lemma exists_hasLipschitzGrad_of_inGamma0_isSubgradLipschitz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L₀ : ℝ} {f : H → EReal} (hf_g0 : TauCeti.InGamma0 f) (hL₀ : 0 ≤ L₀)
    (hf_lip : IsSubgradLipschitz (L₀ : WithTop ℝ) f) :
    (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
      ∃ g : H → H, TauCeti.HasLipschitzGrad L₀ (fun x ↦ (f x).toReal) g := by
  classical
  have hprop : VariationalAnalysis.IsProperPotential f :=
    ⟨hf_g0.isProper.ne_bot, hf_g0.isProper.exists_ne_top⟩
  have hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := hf_g0.convex_epigraph
  have hlsc : LowerSemicontinuous f := hf_g0.lowerSemicontinuous
  set x₀ : H := VariationalAnalysis.proximalOp f 1 0
  set g₀ : H := (1 : ℝ)⁻¹ • ((0 : H) - x₀)
  have hg₀ : g₀ ∈ TauCeti.subdifferential (innerₗ H) f x₀ :=
    VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hprop hconv hlsc zero_lt_one 0
  have hex : ∀ z : H, ∃ g : H, g ∈ TauCeti.subdifferential (innerₗ H) f z := by
    intro z
    let τ : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal ((n : ℝ) + 2 * (L₀ + 1))⁻¹
    have hτ_coe : ∀ n : ℕ, (τ n : ℝ) = ((n : ℝ) + 2 * (L₀ + 1))⁻¹ := fun n ↦
      Real.coe_toNNReal _ (inv_nonneg.2 (by positivity))
    have hτ_pos : ∀ n : ℕ, 0 < τ n := fun n ↦
      Real.toNNReal_pos.2 (inv_pos.2 (by positivity))
    have hτ_mul : ∀ n : ℕ, (τ n : ℝ) * L₀ ≤ 1 / 2 := fun n ↦ by
      have hden : (0 : ℝ) < (n : ℝ) + 2 * (L₀ + 1) := by positivity
      rw [hτ_coe n, inv_mul_le_iff₀ hden]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hτ_lim : Tendsto (fun n : ℕ ↦ (τ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [hτ_coe]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let xseq : ℕ → H := fun n ↦ VariationalAnalysis.proximalOp f (τ n) z
    let gseq : ℕ → H := fun n ↦ ((τ n : ℝ))⁻¹ • (z - xseq n)
    have hgseq : ∀ n : ℕ, gseq n ∈ TauCeti.subdifferential (innerₗ H) f (xseq n) := fun n ↦
      VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hprop hconv hlsc (hτ_pos n) z
    have hx_bd : ∀ n : ℕ, ‖xseq n - z‖ ≤ 2 * (‖g₀‖ + L₀ * ‖z - x₀‖) * (τ n : ℝ) := fun n ↦ by
      have hτn_pos : (0 : ℝ) < τ n := NNReal.coe_pos.2 (hτ_pos n)
      have hzx : z - xseq n = (τ n : ℝ) • gseq n := by
        dsimp only [gseq]
        rw [smul_smul, mul_inv_cancel₀ hτn_pos.ne', one_smul]
      have hxnorm : ‖xseq n - z‖ = (τ n : ℝ) * ‖gseq n‖ := by
        rw [norm_sub_rev, hzx, norm_smul, Real.norm_of_nonneg (τ n).coe_nonneg]
      have hlip_n : ‖gseq n - g₀‖ ≤ L₀ * ‖xseq n - x₀‖ :=
        isSubgradLipschitz_coe_iff.mp hf_lip (hgseq n) hg₀
      have hx_tri : ‖xseq n - x₀‖ ≤ ‖xseq n - z‖ + ‖z - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ z _
      have hg_tri : ‖gseq n‖ ≤ ‖gseq n - g₀‖ + ‖g₀‖ := norm_le_norm_sub_add _ _
      have hg_bd : ‖gseq n‖ ≤ L₀ * ‖xseq n - z‖ + (‖g₀‖ + L₀ * ‖z - x₀‖) := by
        nlinarith
      have hmul : (τ n : ℝ) * ‖gseq n‖ ≤
          ((τ n : ℝ) * L₀) * ‖xseq n - z‖ + (τ n : ℝ) * (‖g₀‖ + L₀ * ‖z - x₀‖) := by
        nlinarith
      have hhalf : ((τ n : ℝ) * L₀) * ‖xseq n - z‖ ≤ (1 / 2) * ‖xseq n - z‖ :=
        mul_le_mul_of_nonneg_right (hτ_mul n) (norm_nonneg _)
      linarith
    have hx_tendsto : Tendsto xseq atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hx_bd ?_
      simpa using hτ_lim.const_mul (2 * (‖g₀‖ + L₀ * ‖z - x₀‖))
    have hg_cauchy : CauchySeq gseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hL1 : 0 < L₀ + 1 := by linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_tendsto.cauchySeq (ε / (L₀ + 1)) (div_pos hε hL1)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hlip_mn : ‖gseq m - gseq n‖ ≤ L₀ * ‖xseq m - xseq n‖ :=
        isSubgradLipschitz_coe_iff.mp hf_lip (hgseq m) (hgseq n)
      have hxm : ‖xseq m - xseq n‖ < ε / (L₀ + 1) := by
        simpa [dist_eq_norm] using hN m hm n hn
      calc ‖gseq m - gseq n‖ ≤ L₀ * ‖xseq m - xseq n‖ := hlip_mn
        _ ≤ (L₀ + 1) * ‖xseq m - xseq n‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L₀ + 1) * (ε / (L₀ + 1)) := mul_lt_mul_of_pos_left hxm hL1
        _ = ε := mul_div_cancel₀ ε hL1.ne'
    obtain ⟨g, hg_tendsto⟩ := cauchySeq_tendsto_of_complete hg_cauchy
    exact ⟨g, TauCeti.mem_subdifferential_of_tendsto hf_g0 hx_tendsto hg_tendsto hgseq⟩
  choose g hg using hex
  have hlip_g : ∀ z₁ z₂ : H, ‖g z₁ - g z₂‖ ≤ L₀ * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    isSubgradLipschitz_coe_iff.mp hf_lip (hg z₁) (hg z₂)
  obtain ⟨hfin, hLip⟩ :=
    VariationalAnalysis.hasLipschitzGrad_of_mem_subdifferential_lipschitz hL₀ hg hlip_g
  exact ⟨hfin, g, hLip⟩

private lemma isSubgradLipschitz_of_inGamma0_hasLipschitzGrad
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L₀ : ℝ} {f : H → EReal} (hf_g0 : TauCeti.InGamma0 f)
    (hfin : ∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L₀ (fun x ↦ (f x).toReal) g) :
    IsSubgradLipschitz (L₀ : WithTop ℝ) f := by
  have hdom : {x : H | f x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun x ↦ (hfin x).2
  have hconv_real : ConvexOn ℝ Set.univ (fun x ↦ (f x).toReal) :=
    hdom ▸ TauCeti.convexOn_toReal hf_g0.convex_epigraph hf_g0.isProper.ne_bot
  have hf_eq : f = fun x ↦ ((f x).toReal : EReal) :=
    funext fun x ↦ (EReal.coe_toReal (hfin x).2 (hfin x).1).symm
  rw [isSubgradLipschitz_coe_iff]
  intro x₁ x₂ g₁ g₂ hg₁ hg₂
  rw [hf_eq] at hg₁ hg₂
  have heq₁ : g₁ = g x₁ :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hconv_real (hLip.hasFDerivAt x₁)).mp hg₁
  have heq₂ : g₂ = g x₂ :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hconv_real (hLip.hasFDerivAt x₂)).mp hg₂
  rw [heq₁, heq₂]
  exact hLip.lipschitz x₁ x₂

/-- For finite `L₀ ≥ 0` and `μ ≥ 0` on a Hilbert space `H`, `IsSmoothStronglyConvex μ ↑L₀ f`
is equivalent to `μ`-strong convexity, everywhere finiteness, and `L₀`-Lipschitz Fréchet gradient
of `x ↦ (f x).toReal`. -/
theorem isSmoothStronglyConvex_coe_iff_hasLipschitzGrad
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hL₀ : 0 ≤ L₀) {f : H → EReal} :
    IsSmoothStronglyConvex μ (L₀ : WithTop ℝ) f ↔
      VariationalAnalysis.IsStronglyConvexWith μ f ∧
        (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        ∃ g : H → H, TauCeti.HasLipschitzGrad L₀ (fun x ↦ (f x).toReal) g := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨hfin, g, hLip⟩ :=
      exists_hasLipschitzGrad_of_inGamma0_isSubgradLipschitz hf.inGamma0 hL₀ hf.subgradLipschitz
    exact ⟨hf.stronglyConvex, hfin, g, hLip⟩
  · rintro ⟨hsc, hfin, g, hLip⟩
    have hepi : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := hsc.convex_epigraph hμ
    have hprop : TauCeti.IsProper f :=
      TauCeti.isProper_iff.mpr ⟨fun x ↦ (hfin x).1, 0, (hfin 0).2⟩
    have hf_eq : f = fun x ↦ ((f x).toReal : EReal) :=
      funext fun x ↦ (EReal.coe_toReal (hfin x).2 (hfin x).1).symm
    have hlsc : LowerSemicontinuous f := by
      rw [hf_eq]
      exact (continuous_coe_real_ereal.comp hLip.continuous).lowerSemicontinuous
    have hg0 : TauCeti.InGamma0 f := TauCeti.inGamma0_iff.mpr ⟨hprop, hepi, hlsc⟩
    exact ⟨hg0, hsc, isSubgradLipschitz_of_inGamma0_hasLipschitzGrad hg0 hfin hLip⟩

/-- For finite `L₀ ≥ 0` on a Hilbert space `H`, `IsSmoothStronglyConvex μ (L₀ : WithTop ℝ) f`
coincides with `TauCeti.InGamma0 f`, `VariationalAnalysis.IsStronglyConvexWith μ f`, and
`VariationalAnalysis.IsStronglySmoothWith L₀ f`. -/
theorem isSmoothStronglyConvex_coe_iff_isStronglySmoothWith
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ L₀ : ℝ} (hL₀ : 0 ≤ L₀) {f : H → EReal} :
    IsSmoothStronglyConvex μ (L₀ : WithTop ℝ) f ↔
      TauCeti.InGamma0 f ∧ VariationalAnalysis.IsStronglyConvexWith μ f ∧
        VariationalAnalysis.IsStronglySmoothWith L₀ f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨hfin, _, hLip⟩ :=
      exists_hasLipschitzGrad_of_inGamma0_isSubgradLipschitz hf.inGamma0 hL₀ hf.subgradLipschitz
    exact ⟨hf.inGamma0, hf.stronglyConvex,
      VariationalAnalysis.isStronglySmoothWith_of_hasLipschitzGrad hfin hLip⟩
  · rintro ⟨hg0, hsc, hsm⟩
    have hprop : VariationalAnalysis.IsProperPotential f :=
      ⟨hg0.isProper.ne_bot, hg0.isProper.exists_ne_top⟩
    obtain ⟨htop, g, hLip⟩ :=
      ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg
        hprop hg0.convex_epigraph hg0.lowerSemicontinuous hL₀).out 1 2).mp hsm
    have hfin : ∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤ := fun x ↦ ⟨hg0.isProper.ne_bot x, htop x⟩
    exact ⟨hg0, hsc, isSubgradLipschitz_of_inGamma0_hasLipschitzGrad hg0 hfin hLip⟩

/-- Constructor for `PaperLib.Optimization.IsSmoothStronglyConvex μ (L₀ : WithTop ℝ)` from a
real-valued `μ`-strongly convex function (`0 ≤ μ`) with `L₀`-Lipschitz gradient. -/
theorem isSmoothStronglyConvex_coe_of_hasLipschitzGrad
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ L₀ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hsc : StrongConvexOn Set.univ μ f) (hLip : TauCeti.HasLipschitzGrad L₀ f g) :
    IsSmoothStronglyConvex μ (L₀ : WithTop ℝ) (fun x ↦ (f x : EReal)) := by
  have hconv : ConvexOn ℝ Set.univ f :=
    hsc.convexOn (fun r ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg r))
  have hg0 : TauCeti.InGamma0 (fun x ↦ (f x : EReal)) :=
    TauCeti.inGamma0_coe_of_convexOn hconv hLip.continuous
  refine ⟨hg0, VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hsc, ?_⟩
  rw [isSubgradLipschitz_coe_iff]
  intro x₁ x₂ g₁ g₂ hg₁ hg₂
  have heq₁ : g₁ = g x₁ :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hconv (hLip.hasFDerivAt x₁)).mp hg₁
  have heq₂ : g₂ = g x₂ :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hconv (hLip.hasFDerivAt x₂)).mp hg₂
  rw [heq₁, heq₂]
  exact hLip.lipschitz x₁ x₂

/-- Constructor for `PaperLib.Optimization.IsSmoothStronglyConvex μ ⊤` from a continuous
`μ`-strongly convex real function (`0 ≤ μ`). -/
theorem isSmoothStronglyConvex_top_of_strongConvexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} {f : H → ℝ} (hμ : 0 ≤ μ) (hcont : Continuous f)
    (hsc : StrongConvexOn Set.univ μ f) :
    IsSmoothStronglyConvex μ ⊤ (fun x ↦ (f x : EReal)) :=
  ⟨TauCeti.inGamma0_coe_of_convexOn
      (hsc.convexOn (fun r ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg r))) hcont,
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hsc,
    isSubgradLipschitz_top_iff.mpr trivial⟩

/-- Constructor for `PaperLib.Optimization.IsSmoothStronglyConvex 0 ⊤` from a continuous convex
real function. -/
theorem isSmoothStronglyConvex_top_of_convexOn_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    IsSmoothStronglyConvex 0 ⊤ (fun x ↦ (f x : EReal)) :=
  isSmoothStronglyConvex_top_of_strongConvexOn le_rfl hcont (strongConvexOn_zero.mpr hconv)

end SmoothnessEquivalences

/-! ### Moreau–Rockafellar subdifferential sum and minimizer rules -/

section SubdifferentialSumAndMinimizers

private lemma mem_subdifferential_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (xStar y : H) :
    y ∈ TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) xStar ↔ y = 0 := by
  have h : (fun _ : H ↦ (0 : EReal)) = fun _ : H ↦ ((0 : ℝ) : EReal) := rfl
  rw [h]
  have hd : HasFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (0 : H)) xStar := by
    simpa using hasFDerivAt_const (0 : ℝ) xStar
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    (g := fun _ : H ↦ (0 : H)) (convexOn_const 0 convex_univ) hd

/-- Sufficient subdifferential optimality condition for sums: if `f₁` and `f₂` never take `⊥`,
`g ∈ ∂f₁(xStar)`, and `-g ∈ ∂f₂(xStar)`, then `xStar` globally minimizes `f₁ + f₂` on `Set.univ`.
-/
theorem isMinOn_add_of_mem_subdifferential_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₁ f₂ : H → EReal} {xStar g : H}
    (hf₁_bot : ∀ x : H, f₁ x ≠ ⊥) (hf₂_bot : ∀ x : H, f₂ x ≠ ⊥)
    (hg₁ : g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar)
    (hg₂ : -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar) :
    IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar := by
  rw [isMinOn_univ_iff]
  intro x
  rcases eq_or_ne (f₁ x) ⊤ with hx₁ | hx₁
  · rw [hx₁, EReal.top_add_of_ne_bot (hf₂_bot x)]
    exact le_top
  rcases eq_or_ne (f₂ x) ⊤ with hx₂ | hx₂
  · rw [hx₂, EReal.add_top_of_ne_bot (hf₁_bot x)]
    exact le_top
  have hxStar₁ : f₁ xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg₁
  have hxStar₂ : f₂ xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg₂
  have h1 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ H) hf₁_bot hxStar₁).1 hg₁ x hx₁
  have h2 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ H) hf₂_bot hxStar₂).1 hg₂ x hx₂
  rw [innerₗ_apply_apply] at h1 h2
  rw [inner_neg_right] at h2
  rw [← EReal.coe_toReal hxStar₁ (hf₁_bot xStar), ← EReal.coe_toReal hxStar₂ (hf₂_bot xStar),
    ← EReal.coe_toReal hx₁ (hf₁_bot x), ← EReal.coe_toReal hx₂ (hf₂_bot x),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private lemma sum_coe_eq_and_mem_subdifferential_sum_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (s : Finset ι) {μ L : ι → ℝ} {f : ι → H → EReal}
    (hf : ∀ i ∈ s, IsSmoothStronglyConvex (μ i) (L i : WithTop ℝ) (f i))
    (hL : ∀ i ∈ s, 0 ≤ L i) (xStar : H) :
    (∃ u : H → ℝ, ConvexOn ℝ Set.univ u ∧ Continuous u ∧
        (∀ x : H, (∑ i ∈ s, f i x) = (u x : EReal))) ∧
      (∀ y : H, y ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ ∑ i ∈ s, f i x) xStar ↔
        ∃ g : ι → H, (∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ H) (f i) xStar) ∧
          ∑ i ∈ s, g i = y) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨⟨fun _ ↦ 0, convexOn_const 0 convex_univ, continuous_const, fun x ↦ by simp⟩,
      fun y ↦ ?_⟩
    simp only [Finset.sum_empty, mem_subdifferential_zero_iff]
    exact ⟨by rintro rfl; exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), rfl⟩,
      fun ⟨_, _, hy⟩ ↦ hy.symm⟩
  | cons a t ha ih =>
    have hfa : IsSmoothStronglyConvex (μ a) (L a : WithTop ℝ) (f a) :=
      hf a (Finset.mem_cons_self a t)
    have hLa : 0 ≤ L a := hL a (Finset.mem_cons_self a t)
    obtain ⟨hfin_a, ga, hLip_a⟩ :=
      exists_hasLipschitzGrad_of_inGamma0_isSubgradLipschitz hfa.inGamma0 hLa hfa.subgradLipschitz
    let ua : H → ℝ := fun x ↦ (f a x).toReal
    have hua_eq : ∀ x : H, f a x = (ua x : EReal) := fun x ↦
      (EReal.coe_toReal (hfin_a x).2 (hfin_a x).1).symm
    have hua_cont : Continuous ua := hLip_a.continuous
    have hua_conv : ConvexOn ℝ Set.univ ua := by
      have hdom : {x : H | f a x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun x ↦ (hfin_a x).2
      exact hdom ▸ TauCeti.convexOn_toReal hfa.convex_epigraph hfa.ne_bot
    obtain ⟨⟨ut, hut_conv, hut_cont, hut_eq⟩, iht⟩ :=
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) (fun i hi ↦ hL i (Finset.mem_cons_of_mem hi))
    refine ⟨⟨fun x ↦ ua x + ut x, hua_conv.add hut_conv, hua_cont.add hut_cont, fun x ↦ ?_⟩,
      fun y ↦ ?_⟩
    · rw [Finset.sum_cons, hua_eq x, hut_eq x, ← EReal.coe_add]
    · have hsum_fun : (fun x ↦ ∑ i ∈ Finset.cons a t ha, f i x) =
          f a + fun x ↦ (ut x : EReal) := by
        ext x
        rw [Finset.sum_cons, Pi.add_apply, hut_eq x]
      have hut_g0 := TauCeti.inGamma0_coe_of_convexOn hut_conv hut_cont
      obtain ⟨x₀, hx₀⟩ := hfa.exists_ne_top
      have hqual : ∃ z₀ : H, f a z₀ ≠ ⊤ ∧ (ut z₀ : EReal) ≠ ⊤ ∧
          ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (ut w : EReal) ≤ M :=
        ⟨x₀, hx₀, EReal.coe_ne_top (ut x₀), ut x₀ + 1,
          (hut_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (ut x₀)))).mono
            fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
      have hadd_sub := TauCeti.subdifferential_innerₗ_add_eq
        hfa.convex_epigraph hut_g0.convex_epigraph hfa.ne_bot
        (fun w ↦ EReal.coe_ne_bot (ut w)) hqual xStar
      have hut_fun : (fun x ↦ (ut x : EReal)) = fun x ↦ ∑ i ∈ t, f i x :=
        funext fun x ↦ (hut_eq x).symm
      rw [hsum_fun, hadd_sub, hut_fun, Set.mem_add]
      constructor
      · rintro ⟨ya, hya, yt, hyt, rfl⟩
        obtain ⟨gt, hgt, rfl⟩ := (iht yt).1 hyt
        refine ⟨fun i ↦ if i = a then ya else gt i, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_cons.1 hi with rfl | hit
          · simp [hya]
          · have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
            simp [hne, hgt i hit]
        · rw [Finset.sum_cons]
          simp only [↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun i hit ↦ ite_eq_right fun h ↦ absurd (h ▸ hit) ha
      · rintro ⟨g, hg, rfl⟩
        rw [Finset.sum_cons]
        exact Set.add_mem_add (hg a (Finset.mem_cons_self a t))
          ((iht (∑ i ∈ t, g i)).2 ⟨g, fun i hit ↦ hg i (Finset.mem_cons_of_mem hit), rfl⟩)

/-- **Moreau–Rockafellar global minimizer characterization for finite sums plus an extended-real
potential**: when each `f i` (`i ∈ s`) has finite subgradient Lipschitz constant `0 ≤ L i` and
`fLast` lies in `IsSmoothStronglyConvex μLast LLast`, `xStar` globally minimizes
`x ↦ (∑ i ∈ s, f i x) + fLast x` if and only if there exist `g i ∈ ∂(f i)(xStar)` (`i ∈ s`) with
`-(∑ i ∈ s, g i) ∈ ∂fLast(xStar)`. -/
theorem isMinOn_sum_add_iff_exists_mem_subdifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {s : Finset ι} {μ L : ι → ℝ} {f : ι → H → EReal}
    (hf : ∀ i ∈ s, IsSmoothStronglyConvex (μ i) (L i : WithTop ℝ) (f i))
    (hL : ∀ i ∈ s, 0 ≤ L i) {μLast : ℝ} {LLast : WithTop ℝ} {fLast : H → EReal}
    (hfLast : IsSmoothStronglyConvex μLast LLast fLast) {xStar : H} :
    IsMinOn (fun x ↦ (∑ i ∈ s, f i x) + fLast x) Set.univ xStar ↔
      ∃ g : ι → H, (∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ H) (f i) xStar) ∧
        -(∑ i ∈ s, g i) ∈ TauCeti.subdifferential (innerₗ H) fLast xStar := by
  obtain ⟨⟨u, hu_conv, hu_cont, hu_eq⟩, hsub_sum⟩ :=
    sum_coe_eq_and_mem_subdifferential_sum_iff s hf hL xStar
  have hprop : VariationalAnalysis.IsProperPotential (fun x ↦ (∑ i ∈ s, f i x) + fLast x) := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only
      rw [hu_eq x, EReal.add_ne_bot_iff]
      exact ⟨EReal.coe_ne_bot _, hfLast.ne_bot x⟩
    · obtain ⟨x₀, hx₀⟩ := hfLast.exists_ne_top
      exact ⟨x₀, by dsimp only; rw [hu_eq x₀]; exact EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩
  rw [← VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hprop]
  have hfun_eq : (fun x ↦ (∑ i ∈ s, f i x) + fLast x) =
      fLast + fun x ↦ (u x : EReal) := by
    ext x
    rw [Pi.add_apply, hu_eq x, add_comm]
  have hu_g0 := TauCeti.inGamma0_coe_of_convexOn hu_conv hu_cont
  obtain ⟨x₀, hx₀⟩ := hfLast.exists_ne_top
  have hqual : ∃ z₀ : H, fLast z₀ ≠ ⊤ ∧ (u z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (u w : EReal) ≤ M :=
    ⟨x₀, hx₀, EReal.coe_ne_top (u x₀), u x₀ + 1,
      (hu_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (u x₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hadd_sub := TauCeti.subdifferential_innerₗ_add_eq
    hfLast.convex_epigraph hu_g0.convex_epigraph hfLast.ne_bot
    (fun w ↦ EReal.coe_ne_bot (u w)) hqual xStar
  have hu_fun : (fun x ↦ (u x : EReal)) = fun x ↦ ∑ i ∈ s, f i x :=
    funext fun x ↦ (hu_eq x).symm
  rw [hfun_eq, hadd_sub, hu_fun, Set.mem_add]
  constructor
  · rintro ⟨z, hz, y, hy, hzy⟩
    have hneg : z = -y := eq_neg_of_add_eq_zero_left hzy
    obtain ⟨g, hg, rfl⟩ := (hsub_sum y).1 hy
    exact ⟨g, hg, hneg ▸ hz⟩
  · rintro ⟨g, hg, hglast⟩
    exact ⟨-(∑ i ∈ s, g i), hglast, ∑ i ∈ s, g i, (hsub_sum _).2 ⟨g, hg, rfl⟩,
      neg_add_cancel _⟩

/-- **Moreau–Rockafellar global minimizer characterization for finite sums**: when each `f i`
(`i ∈ s`) has finite subgradient Lipschitz constant `0 ≤ L i`, `xStar` globally minimizes
`x ↦ ∑ i ∈ s, f i x` if and only if there exist `g i ∈ ∂(f i)(xStar)` (`i ∈ s`) summing to `0`.
-/
theorem isMinOn_sum_iff_exists_mem_subdifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {s : Finset ι} {μ L : ι → ℝ} {f : ι → H → EReal}
    (hf : ∀ i ∈ s, IsSmoothStronglyConvex (μ i) (L i : WithTop ℝ) (f i))
    (hL : ∀ i ∈ s, 0 ≤ L i) {xStar : H} :
    IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar ↔
      ∃ g : ι → H, (∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ H) (f i) xStar) ∧
        ∑ i ∈ s, g i = 0 := by
  have h0 : IsSmoothStronglyConvex 0 ⊤ (fun _ : H ↦ (0 : EReal)) :=
    isSmoothStronglyConvex_top_of_convexOn_continuous
      (convexOn_const 0 convex_univ) continuous_const
  have hiff := isMinOn_sum_add_iff_exists_mem_subdifferential hf hL h0 (xStar := xStar)
  simpa only [add_zero, mem_subdifferential_zero_iff, neg_eq_zero] using hiff

/-- **Moreau–Rockafellar global minimizer characterization for binary sums**: when `f₁` has finite
subgradient Lipschitz constant `0 ≤ L₁` and `f₂` lies in `IsSmoothStronglyConvex μ₂ L₂`, `xStar`
globally minimizes `f₁ + f₂` if and only if `∃ g, g ∈ ∂f₁(xStar) ∧ -g ∈ ∂f₂(xStar)`. -/
theorem isMinOn_add_iff_exists_mem_subdifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ : ℝ} {L₂ : WithTop ℝ} {f₁ f₂ : H → EReal}
    (hf₁ : IsSmoothStronglyConvex μ₁ (L₁ : WithTop ℝ) f₁) (hL₁ : 0 ≤ L₁)
    (hf₂ : IsSmoothStronglyConvex μ₂ L₂ f₂) {xStar : H} :
    IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ↔
      ∃ g : H, g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar ∧
        -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar := by
  have hiff := isMinOn_sum_add_iff_exists_mem_subdifferential
    (s := ({()} : Finset Unit)) (μ := fun _ ↦ μ₁) (L := fun _ ↦ L₁) (f := fun _ ↦ f₁)
    (fun _ _ ↦ hf₁) (fun _ _ ↦ hL₁) hf₂ (xStar := xStar)
  simp only [Finset.sum_singleton, Finset.mem_singleton] at hiff
  rw [hiff]
  exact ⟨fun ⟨g, hg₁, hg₂⟩ ↦ ⟨g (), hg₁ () trivial, hg₂⟩,
    fun ⟨g, hg₁, hg₂⟩ ↦ ⟨fun _ ↦ g, fun _ _ ↦ hg₁, hg₂⟩⟩

end SubdifferentialSumAndMinimizers

/-! ### Quadratic benchmark potential and non-vacuity / sharpness witnesses -/

section QuadraticAndWitnesses

/-- Centered quadratic potential `x ↦ ((c / 2) * ‖x - xStar‖ ^ 2 : EReal)` with curvature `c` and
minimizer `xStar`. -/
@[expose] def quadMinFun {H : Type*} [NormedAddCommGroup H]
    (c : ℝ) (xStar : H) (x : H) : EReal :=
  (((c / 2) * ‖x - xStar‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `PaperLib.Optimization.quadMinFun`. -/
theorem quadMinFun_def {H : Type*} [NormedAddCommGroup H]
    (c : ℝ) (xStar : H) (x : H) :
    quadMinFun c xStar x = (((c / 2) * ‖x - xStar‖ ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation formula for `PaperLib.Optimization.quadMinFun`. -/
@[simp, grind =]
theorem quadMinFun_apply {H : Type*} [NormedAddCommGroup H]
    (c : ℝ) (xStar : H) (x : H) :
    quadMinFun c xStar x = (((c / 2) * ‖x - xStar‖ ^ 2 : ℝ) : EReal) := rfl

/-- For `0 ≤ c`, `quadMinFun c xStar` belongs to
`IsSmoothStronglyConvexMin c (c : WithTop ℝ) xStar`. -/
theorem isSmoothStronglyConvexMin_quadMinFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (hc : 0 ≤ c) (xStar : H) :
    IsSmoothStronglyConvexMin c (c : WithTop ℝ) xStar (quadMinFun c xStar) := by
  let f₀ : H → ℝ := fun x ↦ (c / 2) * ‖x - xStar‖ ^ 2
  have hsc : StrongConvexOn Set.univ c f₀ := by
    rw [strongConvexOn_iff_convex]
    have hlin : (fun x : H ↦ f₀ x - c / 2 * ‖x‖ ^ 2) =
        fun x : H ↦ innerSL ℝ ((-c) • xStar) x + (c / 2) * ‖xStar‖ ^ 2 := by
      ext x
      dsimp only [f₀]
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm, norm_sub_sq_real x xStar]
      ring
    rw [hlin]
    exact ((innerSL ℝ ((-c) • xStar)).toLinearMap.convexOn convex_univ).add
      (convexOn_const _ convex_univ)
  have hLip : TauCeti.HasLipschitzGrad c f₀ (fun x ↦ c • (x - xStar)) := by
    refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hnorm : HasFDerivAt (fun z : H ↦ ‖z - xStar‖ ^ 2) (2 • innerSL ℝ (x - xStar)) x := by
        simpa using ((hasFDerivAt_id x).sub_const xStar).norm_sq
      convert hnorm.const_mul (c / 2) using 1
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
      ring
    · rw [show c • (x - xStar) - c • (y - xStar) = c • (x - y) by module,
        norm_smul, Real.norm_of_nonneg hc]
  have hssc : IsSmoothStronglyConvex c (c : WithTop ℝ) (quadMinFun c xStar) :=
    isSmoothStronglyConvex_coe_of_hasLipschitzGrad hc hsc hLip
  refine { toIsSmoothStronglyConvex := hssc, isMinOn := ?_ }
  rw [isMinOn_univ_iff]
  intro x
  rw [quadMinFun_apply, quadMinFun_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    EReal.coe_le_coe_iff]
  positivity

/-- Positive `[Nontrivial]` witness for `PaperLib.Optimization.IsSmoothStronglyConvexMin`: on any
nontrivial real inner product space `H`, there exist `0 < μ ≤ L₀`, `xStar ≠ 0`, and `f : H → EReal`
satisfying `IsSmoothStronglyConvexMin μ (L₀ : WithTop ℝ) xStar f`. -/
theorem exists_nontrivial_isSmoothStronglyConvexMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ L₀ : ℝ) (xStar : H) (f : H → EReal),
      0 < μ ∧ μ ≤ L₀ ∧ xStar ≠ 0 ∧ IsSmoothStronglyConvexMin μ (L₀ : WithTop ℝ) xStar f := by
  obtain ⟨xStar, hxStar⟩ := exists_ne (0 : H)
  exact ⟨1, 1, xStar, quadMinFun 1 xStar, zero_lt_one, le_rfl, hxStar,
    isSmoothStronglyConvexMin_quadMinFun 1 zero_le_one xStar⟩

/-- Negative `[Nontrivial]` witness for `PaperLib.Optimization.IsSmoothStronglyConvex`: on any
nontrivial real inner product space `H`, `x ↦ (‖x‖ : EReal)` lies in `TauCeti.InGamma0` yet fails
`IsSmoothStronglyConvex μ (L₀ : WithTop ℝ)` for every `μ : ℝ` and every finite `L₀ : ℝ`. -/
theorem exists_nontrivial_not_isSmoothStronglyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ f : H → EReal, TauCeti.InGamma0 f ∧
      ∀ (μ : ℝ) (L₀ : ℝ), ¬ IsSmoothStronglyConvex μ (L₀ : WithTop ℝ) f := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  let v : H := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  let f : H → EReal := fun x ↦ (‖x‖ : EReal)
  refine ⟨f, TauCeti.inGamma0_coe_of_convexOn (convexOn_norm convex_univ) continuous_norm,
    fun μ L₀ hf ↦ ?_⟩
  have hv_sub : v ∈ TauCeti.subdifferential (innerₗ H) f 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [norm_zero, zero_add, sub_zero, innerₗ_apply_apply]
    calc ⟪x', v⟫_ℝ ≤ ‖x'‖ * ‖v‖ := real_inner_le_norm x' v
      _ = ‖x'‖ := by rw [hv_norm, mul_one]
  have hnegv_sub : -v ∈ TauCeti.subdifferential (innerₗ H) f 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [norm_zero, zero_add, sub_zero, innerₗ_apply_apply]
    calc ⟪x', -v⟫_ℝ ≤ ‖x'‖ * ‖-v‖ := real_inner_le_norm x' (-v)
      _ = ‖x'‖ := by rw [norm_neg, hv_norm, mul_one]
  have hlip := isSubgradLipschitz_coe_iff.mp hf.subgradLipschitz hv_sub hnegv_sub
  have hv2 : v - (-v) = (2 : ℝ) • v := by module
  rw [sub_zero, norm_zero, mul_zero, hv2, norm_smul, Real.norm_ofNat, hv_norm, mul_one] at hlip
  linarith

end QuadraticAndWitnesses

end PaperLib.Optimization

end
