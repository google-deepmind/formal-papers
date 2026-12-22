module

public import PaperLib.Analysis.Calculus.IteratedDifferentiable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Mean-Square Differentiability of Random Fields and Loève's Covariance Theorem

This module develops the $L^2(\Omega, P)$ mean-square directional differentiability of order
$\kappa \in \mathbb{N}$ for real-valued random fields `Z : E → Ω → ℝ` over a real normed space
`E`, together with Loève's equivalence relating mean-square differentiability to pointwise
differentiability of order $2\kappa$ of the covariance function at the origin:

1. **Genuine $L^2(P)$ Mean-Square Differentiability**: `l2Eval`,
   `IsMeanSquareDifferentiableAlongAt`, `IsMeanSquareDifferentiable`, first-order `L²(P)`
   difference-quotient characterization, monotonicity, mean-square continuity, and modification
   invariance.
2. **Stationary Hilbert-Space Curves and Loève's Theorem**: pointwise and global $\kappa$-th order
   differentiability of `f : ℝ → H` (`⟪f s, f t⟫_ℝ = φ (s - t)`) iff
   `IteratedDifferentiableAt ℝ (2 * κ) φ 0`, with specializations to stationary and isotropic
   `L²(P)` random fields.

## Main declarations

* `ProbabilityTheory.l2Eval`, `ProbabilityTheory.l2Eval_def`, `ProbabilityTheory.l2Eval_eq_toLp`,
  `ProbabilityTheory.l2Eval_ae_eq`, `ProbabilityTheory.l2Eval_congr_ae`,
  `ProbabilityTheory.l2Eval_sub_const`, `ProbabilityTheory.inner_l2Eval`,
  `ProbabilityTheory.norm_sq_l2Eval`.
* `ProbabilityTheory.IsMeanSquareDifferentiableAlongAt`,
  `ProbabilityTheory.isMeanSquareDifferentiableAlongAt_def`,
  `ProbabilityTheory.isMeanSquareDifferentiableAlongAt_zero_iff`,
  `ProbabilityTheory.isMeanSquareDifferentiableAlongAt_one_iff`,
  `ProbabilityTheory.IsMeanSquareDifferentiableAlongAt.of_le`,
  `ProbabilityTheory.IsMeanSquareDifferentiableAlongAt.memLp_two`,
  `ProbabilityTheory.IsMeanSquareDifferentiableAlongAt.tendsto_integral_sub_sq`,
  `ProbabilityTheory.IsMeanSquareDifferentiableAlongAt.congr_of_ae`,
  `ProbabilityTheory.IsMeanSquareDifferentiable`,
  `ProbabilityTheory.isMeanSquareDifferentiable_def`,
  `ProbabilityTheory.isMeanSquareDifferentiable_iff_forall_alongAt`,
  `ProbabilityTheory.isMeanSquareDifferentiable_zero_iff`,
  `ProbabilityTheory.IsMeanSquareDifferentiable.of_le`,
  `ProbabilityTheory.IsMeanSquareDifferentiable.alongAt`,
  `ProbabilityTheory.IsMeanSquareDifferentiable.congr_of_ae`.
* `ProbabilityTheory.iteratedDifferentiableAt_stationary_zero_iff`,
  `ProbabilityTheory.iteratedDifferentiableAt_stationary_iff`,
  `ProbabilityTheory.iteratedDifferentiable_stationary_iff`,
  `ProbabilityTheory.isMeanSquareDifferentiableAlongAt_iff_covariance`,
  `ProbabilityTheory.isMeanSquareDifferentiable_iff_covariance`,
  `ProbabilityTheory.isMeanSquareDifferentiable_iff_radial_covariance`.

## References

* Alfredo Alegría, Fabián Ramírez, Emilio Porcu, *Hybrid Parametric Classes of Isotropic
  Covariance Functions for Spatial Random Fields*, arXiv:2301.05602 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Mean-Square Differentiability in $L^2(\Omega, P)$ -/

section L2EvalSection

variable {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Canonical embedding of `Z x : Ω → ℝ` into `Lp ℝ 2 P` when `MemLp (Z x) 2 P`, else `0`. -/
def l2Eval (Z : E → Ω → ℝ) (x : E) : Lp ℝ 2 P :=
  let _ := Classical.propDecidable (MemLp (Z x) 2 P)
  if h : MemLp (Z x) 2 P then h.toLp (Z x) else 0

/-- Definitional expansion of `ProbabilityTheory.l2Eval` under any `Decidable` instance. -/
theorem l2Eval_def (Z : E → Ω → ℝ) (x : E) [Decidable (MemLp (Z x) 2 P)] :
    l2Eval P Z x = if h : MemLp (Z x) 2 P then h.toLp (Z x) else 0 := by
  dsimp [l2Eval]; congr 2

variable {P}

/-- When `MemLp (Z x) 2 P`, `l2Eval P Z x` equals `hZ.toLp (Z x)`. -/
theorem l2Eval_eq_toLp {Z : E → Ω → ℝ} {x : E} (hZ : MemLp (Z x) 2 P) :
    l2Eval P Z x = hZ.toLp (Z x) := by
  classical
  rw [l2Eval_def]
  split_ifs
  rfl

/-- Almost-everywhere equality between `l2Eval P Z x` and `Z x` when `MemLp (Z x) 2 P`. -/
theorem l2Eval_ae_eq {Z : E → Ω → ℝ} {x : E} (hZ : MemLp (Z x) 2 P) :
    (l2Eval P Z x : Ω → ℝ) =ᵐ[P] Z x := by
  rw [l2Eval_eq_toLp hZ]; exact hZ.coeFn_toLp

/-- Almost-everywhere equal random variables induce identical elements under `l2Eval`. -/
theorem l2Eval_congr_ae {Z₁ Z₂ : E → Ω → ℝ} {x : E} (h : Z₁ x =ᵐ[P] Z₂ x) :
    l2Eval P Z₁ x = l2Eval P Z₂ x := by
  classical
  by_cases h1 : MemLp (Z₁ x) 2 P
  · have h2 : MemLp (Z₂ x) 2 P := h1.ae_eq h
    rw [l2Eval_eq_toLp h1, l2Eval_eq_toLp h2]
    exact Lp.ext ((h1.coeFn_toLp.trans h).trans h2.coeFn_toLp.symm)
  · have h2 : ¬ MemLp (Z₂ x) 2 P := fun h2 ↦ h1 (h2.ae_eq h.symm)
    rw [l2Eval_def, l2Eval_def]
    split_ifs
    rfl

/-- Shifting a square-integrable field on a finite measure space by a constant `m` shifts `l2Eval`
by `(memLp_const m).toLp (fun _ ↦ m)`. -/
theorem l2Eval_sub_const [IsFiniteMeasure P] {Z : E → Ω → ℝ} {x : E}
    (hZ : MemLp (Z x) 2 P) (m : ℝ) :
    l2Eval P (fun y ω ↦ Z y ω - m) x = l2Eval P Z x - (memLp_const m).toLp (fun _ ↦ m) := by
  have hsub : MemLp (fun ω ↦ Z x ω - m) 2 P := hZ.sub (memLp_const m)
  rw [l2Eval_eq_toLp hsub, l2Eval_eq_toLp hZ]
  refine Lp.ext ?_
  filter_upwards [hsub.coeFn_toLp, Lp.coeFn_sub (hZ.toLp (Z x)) ((memLp_const m).toLp (fun _ ↦ m)),
    hZ.coeFn_toLp, (memLp_const m).coeFn_toLp] with ω h1 h2 h3 h4
  simp only [Pi.sub_apply] at h2 ⊢; linarith

/-- The `L²(P)` inner product of `l2Eval P Z x` and `l2Eval P Z y` equals `∫ ω, Z x ω * Z y ω ∂P`
for square-integrable evaluations. -/
theorem inner_l2Eval {Z : E → Ω → ℝ} {x y : E}
    (hx : MemLp (Z x) 2 P) (hy : MemLp (Z y) 2 P) :
    ⟪l2Eval P Z x, l2Eval P Z y⟫_ℝ = ∫ ω, Z x ω * Z y ω ∂P := by
  rw [L2.inner_def]
  exact integral_congr_ae ((l2Eval_ae_eq hx).mp ((l2Eval_ae_eq hy).mono fun ω hωy hωx ↦ by
    simp [hωx, hωy, mul_comm]))

/-- Squared `L²(P)` norm of `l2Eval P Z x` as `∫ ω, Z x ω ^ 2 ∂P`. -/
theorem norm_sq_l2Eval {Z : E → Ω → ℝ} {x : E} (hx : MemLp (Z x) 2 P) :
    ‖l2Eval P Z x‖ ^ 2 = ∫ ω, Z x ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_l2Eval hx hx]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

end L2EvalSection

section L2MeanSquareDiff

variable {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise `κ`-th order **mean-square differentiability** of a real-valued random field
`Z : E → Ω → ℝ` at `x : E` along direction `u : E`: `Z x ∈ L²(P)` (and in a neighborhood along
the ray `x + t • u` for `κ ≥ 1`), and `t ↦ l2Eval P Z (x + t • u)` is `IteratedDifferentiableAt ℝ κ`
at `0`. -/
def IsMeanSquareDifferentiableAlongAt (Z : E → Ω → ℝ) (κ : ℕ) (x u : E) : Prop :=
  (if κ = 0 then MemLp (Z x) 2 P else ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (Z (x + t • u)) 2 P) ∧
    IteratedDifferentiableAt ℝ κ (fun t : ℝ ↦ l2Eval P Z (x + t • u)) 0

/-- Definitional expansion of `IsMeanSquareDifferentiableAlongAt`. -/
theorem isMeanSquareDifferentiableAlongAt_def (Z : E → Ω → ℝ) (κ : ℕ) (x u : E) :
    IsMeanSquareDifferentiableAlongAt P Z κ x u ↔
      (if κ = 0 then MemLp (Z x) 2 P else ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (Z (x + t • u)) 2 P) ∧
        IteratedDifferentiableAt ℝ κ (fun t : ℝ ↦ l2Eval P Z (x + t • u)) 0 := Iff.rfl

/-- Zero-order directional mean-square differentiability at `x` reduces to `MemLp (Z x) 2 P`. -/
@[simp, grind =]
theorem isMeanSquareDifferentiableAlongAt_zero_iff (Z : E → Ω → ℝ) (x u : E) :
    IsMeanSquareDifferentiableAlongAt P Z 0 x u ↔ MemLp (Z x) 2 P := by
  simp [IsMeanSquareDifferentiableAlongAt]

/-- First-order directional mean-square differentiability at `x` along `u` is equivalent to local
`L²(P)` membership along `x + t • u` together with existence of a mean-square directional
derivative `D ∈ L²(P)` satisfying `∫ ω, ((Z (x + h • u) ω - Z x ω) / h - D ω) ^ 2 ∂P → 0`. -/
theorem isMeanSquareDifferentiableAlongAt_one_iff {Z : E → Ω → ℝ} {x u : E} :
    IsMeanSquareDifferentiableAlongAt P Z 1 x u ↔
      (∀ᶠ t in 𝓝 (0 : ℝ), MemLp (Z (x + t • u)) 2 P) ∧
        ∃ D : Ω → ℝ, MemLp D 2 P ∧
          Tendsto (fun h : ℝ ↦ ∫ ω, ((Z (x + h • u) ω - Z x ω) / h - D ω) ^ 2 ∂P)
            (𝓝[≠] 0) (𝓝 0) := by
  simp only [IsMeanSquareDifferentiableAlongAt, one_ne_zero, ↓reduceIte,
    iteratedDifferentiableAt_one]
  refine and_congr_right fun hmem ↦ ?_
  have hx : MemLp (Z x) 2 P := by simpa using hmem.self_of_nhds
  let f : ℝ → Lp ℝ 2 P := fun t ↦ l2Eval P Z (x + t • u)
  have hev_diff : ∀ D_Lp : Lp ℝ 2 P, ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖h⁻¹ • (f (0 + h) - f 0) - D_Lp‖ ^ 2 =
        ∫ ω, ((Z (x + h • u) ω - Z x ω) / h - D_Lp ω) ^ 2 ∂P := fun D_Lp ↦ by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh _
    have h_ae : (⇑(h⁻¹ • (f (0 + h) - f 0) - D_Lp) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ (Z (x + h • u) ω - Z x ω) / h - D_Lp ω := by
      filter_upwards [Lp.coeFn_sub (h⁻¹ • (f (0 + h) - f 0)) D_Lp,
        Lp.coeFn_smul h⁻¹ (f (0 + h) - f 0), Lp.coeFn_sub (f (0 + h)) (f 0),
        l2Eval_ae_eq (x := x + h • u) hh, l2Eval_ae_eq (x := x) hx] with ω h1 h2 h3 h4 h5
      simp only [f, zero_add, zero_smul, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]; ring
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (h_ae.mono fun ω hω ↦ ?_)
    dsimp only [Pi.sub_apply] at hω ⊢
    simp only [zero_add] at hω ⊢
    rw [hω]
    simp [sq]
  constructor
  · intro hdiff
    let D_Lp : Lp ℝ 2 P := deriv f 0
    refine ⟨D_Lp, Lp.memLp D_Lp, ?_⟩
    have ht : Tendsto (fun h : ℝ ↦ h⁻¹ • (f (0 + h) - f 0) - D_Lp) (𝓝[≠] 0) (𝓝 0) := by
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).sub_const D_Lp
      rw [sub_self] at hs
      exact hs
    have ht2 : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (f (0 + h) - f 0) - D_Lp‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp ht).pow 2
    exact ht2.congr' (hev_diff D_Lp)
  · rintro ⟨D, hD, hlim⟩
    let D_Lp : Lp ℝ 2 P := hD.toLp D
    have hlim' : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (f (0 + h) - f 0) - D_Lp‖ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      hlim.congr' ((hev_diff D_Lp).mono fun h hh ↦ by
        dsimp only
        rw [hh]
        exact integral_congr_ae (hD.coeFn_toLp.mono fun ω hω ↦ by dsimp [D_Lp]; rw [hω]))
    have hnorm : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (f (0 + h) - f 0) - D_Lp‖) (𝓝[≠] 0) (𝓝 0) := by
      have hs := ((Continuous.tendsto Real.continuous_sqrt 0).comp hlim').congr fun h ↦
        Real.sqrt_sq (norm_nonneg _)
      simpa [Real.sqrt_zero] using hs
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (f (0 + h) - f 0)) (𝓝[≠] 0) (𝓝 D_Lp) :=
      tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
    exact (hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [f] using hslope)).differentiableAt

variable {P}

/-- Monotonicity of directional mean-square differentiability in the order `m ≤ κ`. -/
theorem IsMeanSquareDifferentiableAlongAt.of_le {Z : E → Ω → ℝ} {m κ : ℕ} {x u : E}
    (h : IsMeanSquareDifferentiableAlongAt P Z κ x u) (hmκ : m ≤ κ) :
    IsMeanSquareDifferentiableAlongAt P Z m x u := by
  refine ⟨?_, h.2.of_le hmκ⟩
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]
    by_cases hκ0 : κ = 0
    · subst hκ0; exact h.1
    · have h1 := h.1; simp only [hκ0, ↓reduceIte] at h1
      simpa using h1.self_of_nhds
  · have hκ0 : κ ≠ 0 := by omega
    have h1 := h.1; simp only [hκ0, ↓reduceIte] at h1
    simpa only [hm0, ↓reduceIte] using h1

/-- Extracting `L²(P)` membership at the base point from directional mean-square
differentiability. -/
theorem IsMeanSquareDifferentiableAlongAt.memLp_two {Z : E → Ω → ℝ} {κ : ℕ} {x u : E}
    (h : IsMeanSquareDifferentiableAlongAt P Z κ x u) : MemLp (Z x) 2 P :=
  (h.of_le (Nat.zero_le κ)).1

/-- Mean-square continuity along direction `u` at `x` when `1 ≤ κ`. -/
theorem IsMeanSquareDifferentiableAlongAt.tendsto_integral_sub_sq {Z : E → Ω → ℝ} {κ : ℕ}
    {x u : E} (h : IsMeanSquareDifferentiableAlongAt P Z κ x u) (hκ : 1 ≤ κ) :
    Tendsto (fun h : ℝ ↦ ∫ ω, (Z (x + h • u) ω - Z x ω) ^ 2 ∂P) (𝓝 0) (𝓝 0) := by
  have h1 := h.of_le hκ
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (Z (x + t • u)) 2 P := by simpa using h1.1
  have hcont := (iteratedDifferentiableAt_one.mp h1.2).continuousAt
  have hlim : Tendsto (fun t : ℝ ↦ ‖l2Eval P Z (x + t • u) - l2Eval P Z x‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ l2Eval P Z (x + t • u) - l2Eval P Z x) (𝓝 0) (𝓝 0) := by
      simpa [sub_self] using hcont.tendsto.sub (tendsto_const_nhds (x := l2Eval P Z x))
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp ht).pow 2
  refine hlim.congr' (hmem.mono fun t ht ↦ ?_)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (l2Eval P Z (x + t • u)) (l2Eval P Z x),
    l2Eval_ae_eq ht, l2Eval_ae_eq h1.memLp_two] with ω h1 h2 h3
  dsimp only [Pi.sub_apply] at h1 ⊢
  rw [h1, h2, h3]
  simp [sq]

/-- Modification invariance of directional mean-square differentiability. -/
theorem IsMeanSquareDifferentiableAlongAt.congr_of_ae {Z₁ Z₂ : E → Ω → ℝ} {κ : ℕ} {x u : E}
    (h : IsMeanSquareDifferentiableAlongAt P Z₁ κ x u) (hae : ∀ y, Z₁ y =ᵐ[P] Z₂ y) :
    IsMeanSquareDifferentiableAlongAt P Z₂ κ x u := by
  refine ⟨?_, ?_⟩
  · by_cases hκ : κ = 0
    · subst hκ; simp only [↓reduceIte] at h ⊢; exact h.1.ae_eq (hae x)
    · have h1 := h.1; simp only [hκ, ↓reduceIte] at h1 ⊢
      exact h1.mono fun t ht ↦ ht.ae_eq (hae _)
  · have heq : (fun t : ℝ ↦ l2Eval P Z₂ (x + t • u)) = fun t ↦ l2Eval P Z₁ (x + t • u) :=
      funext fun t ↦ (l2Eval_congr_ae (hae (x + t • u))).symm
    rw [heq]; exact h.2

variable (P)

/-- Global `κ`-th order **mean-square differentiability** of a real-valued random field
`Z : E → Ω → ℝ`: `Z y ∈ L²(P)` for every `y : E`, and every directional `L²(P)` slice
`t ↦ l2Eval P Z (x + t • u)` is `IteratedDifferentiableAt ℝ κ` at `0`. -/
def IsMeanSquareDifferentiable (Z : E → Ω → ℝ) (κ : ℕ) : Prop :=
  (∀ x, MemLp (Z x) 2 P) ∧
    ∀ x u : E, IteratedDifferentiableAt ℝ κ (fun t : ℝ ↦ l2Eval P Z (x + t • u)) 0

/-- Definitional expansion of `IsMeanSquareDifferentiable`. -/
theorem isMeanSquareDifferentiable_def (Z : E → Ω → ℝ) (κ : ℕ) :
    IsMeanSquareDifferentiable P Z κ ↔
      (∀ x, MemLp (Z x) 2 P) ∧
        ∀ x u : E, IteratedDifferentiableAt ℝ κ (fun t : ℝ ↦ l2Eval P Z (x + t • u)) 0 := Iff.rfl

/-- Global `κ`-th order mean-square differentiability holds iff directional `κ`-th order
mean-square differentiability holds at every base point `x` and direction `u`. -/
theorem isMeanSquareDifferentiable_iff_forall_alongAt (Z : E → Ω → ℝ) (κ : ℕ) :
    IsMeanSquareDifferentiable P Z κ ↔
      ∀ x u : E, IsMeanSquareDifferentiableAlongAt P Z κ x u := by
  constructor
  · rintro ⟨hmem, hdiff⟩ x u
    exact ⟨by split_ifs; exacts [hmem x, Eventually.of_forall fun t ↦ hmem (x + t • u)], hdiff x u⟩
  · exact fun h ↦ ⟨fun x ↦ (h x 0).memLp_two, fun x u ↦ (h x u).2⟩

/-- Zero-order mean-square differentiability is equivalent to `Z x ∈ L²(P)` for all `x`. -/
@[simp, grind =]
theorem isMeanSquareDifferentiable_zero_iff (Z : E → Ω → ℝ) :
    IsMeanSquareDifferentiable P Z 0 ↔ ∀ x, MemLp (Z x) 2 P := by
  simp [IsMeanSquareDifferentiable]

variable {P}

/-- Monotonicity of global mean-square differentiability in the order `m ≤ κ`. -/
theorem IsMeanSquareDifferentiable.of_le {Z : E → Ω → ℝ} {m κ : ℕ}
    (h : IsMeanSquareDifferentiable P Z κ) (hmκ : m ≤ κ) :
    IsMeanSquareDifferentiable P Z m :=
  ⟨h.1, fun x u ↦ (h.2 x u).of_le hmκ⟩

/-- Extracting directional mean-square differentiability from global mean-square
differentiability. -/
theorem IsMeanSquareDifferentiable.alongAt {Z : E → Ω → ℝ} {κ : ℕ}
    (h : IsMeanSquareDifferentiable P Z κ) (x u : E) :
    IsMeanSquareDifferentiableAlongAt P Z κ x u :=
  (isMeanSquareDifferentiable_iff_forall_alongAt P Z κ).mp h x u

/-- Modification invariance of global mean-square differentiability. -/
theorem IsMeanSquareDifferentiable.congr_of_ae {Z₁ Z₂ : E → Ω → ℝ} {κ : ℕ}
    (h : IsMeanSquareDifferentiable P Z₁ κ) (hae : ∀ y, Z₁ y =ᵐ[P] Z₂ y) :
    IsMeanSquareDifferentiable P Z₂ κ :=
  (isMeanSquareDifferentiable_iff_forall_alongAt P Z₂ κ).mpr fun x u ↦
    (h.alongAt x u).congr_of_ae hae

end L2MeanSquareDiff

/-! ### 2. Stationary Hilbert-Space Curves and Covariance Regularity (Loève's Theorem) -/

section CovarianceRegularity

private lemma iteratedDifferentiableAt_comp_affine {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {f : ℝ → F} {x₀ c : ℝ} (hc : c ≠ 0) :
    IteratedDifferentiableAt ℝ n (fun t : ℝ ↦ f (x₀ + c * t)) 0 ↔
      IteratedDifferentiableAt ℝ n f x₀ := by
  induction n generalizing f with
  | zero => simp
  | succ m ih =>
    have haff : ∀ t, HasDerivAt (fun s : ℝ ↦ x₀ + c * s) c t := fun t ↦
      (((hasDerivAt_id t).const_mul c).const_add x₀).congr_deriv (by ring)
    have hinv : ∀ y, HasDerivAt (fun z : ℝ ↦ c⁻¹ * (z - x₀)) c⁻¹ y := fun y ↦
      (((hasDerivAt_id y).sub_const x₀).const_mul c⁻¹).congr_deriv (by ring)
    cases m with
    | zero =>
      simp only [Nat.zero_add, iteratedDifferentiableAt_one]
      constructor
      · intro h
        have hcomp := HasDerivAt.scomp_of_eq x₀ h.hasDerivAt (hinv x₀) (by simp)
        have heq : (fun t : ℝ ↦ f (x₀ + c * t)) ∘ (fun z : ℝ ↦ c⁻¹ * (z - x₀)) = f := by
          ext z; simp [Function.comp_apply, mul_inv_cancel_left₀ hc]
        rw [heq] at hcomp
        exact hcomp.differentiableAt
      · intro h
        exact (HasDerivAt.scomp_of_eq 0 h.hasDerivAt (haff 0) (by simp)).differentiableAt
    | succ r =>
      simp only [iteratedDifferentiableAt_succ_succ]
      have htend_fwd : Tendsto (fun t : ℝ ↦ x₀ + c * t) (𝓝 0) (𝓝 x₀) := by
        have ht : Tendsto (fun t : ℝ ↦ x₀ + c * t) (𝓝 0) (𝓝 (x₀ + c * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
        simpa using ht
      have htend_bwd : Tendsto (fun y : ℝ ↦ c⁻¹ * (y - x₀)) (𝓝 x₀) (𝓝 0) := by
        have ht : Tendsto (fun y : ℝ ↦ c⁻¹ * (y - x₀)) (𝓝 x₀) (𝓝 (c⁻¹ * (x₀ - x₀))) :=
          (continuous_const.mul (continuous_id.sub continuous_const)).tendsto x₀
        simpa [sub_self] using ht
      have hnhds : (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s ↦ f (x₀ + c * s)) t) ↔
          ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y := by
        constructor
        · intro h
          refine (htend_bwd.eventually h).mono fun y hy ↦ ?_
          have hcomp := HasDerivAt.scomp y hy.hasDerivAt (hinv y)
          have heq : (fun s : ℝ ↦ f (x₀ + c * s)) ∘ (fun z : ℝ ↦ c⁻¹ * (z - x₀)) = f := by
            ext z; simp [Function.comp_apply, mul_inv_cancel_left₀ hc]
          rw [heq] at hcomp
          exact hcomp.differentiableAt
        · intro h
          refine (htend_fwd.eventually h).mono fun t ht ↦ ?_
          exact (HasDerivAt.scomp t ht.hasDerivAt (haff t)).differentiableAt
      have hderiv_eq : (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) →
          deriv (fun t : ℝ ↦ f (x₀ + c * t)) =ᶠ[𝓝 0] fun t ↦ c • deriv f (x₀ + c * t) :=
        fun h1 ↦ (htend_fwd.eventually h1).mono fun t ht ↦
          (HasDerivAt.scomp t ht.hasDerivAt (haff t)).deriv
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := hnhds.mp h1
        have h2' := ((hderiv_eq h1').iteratedDifferentiableAt_iff.mp h2).const_smul c⁻¹
        have h2'' : IteratedDifferentiableAt ℝ (r + 1) (fun t ↦ deriv f (x₀ + c * t)) 0 := by
          simpa [smul_smul, inv_mul_cancel₀ hc] using h2'
        exact ⟨h1', ih.mp h2''⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hnhds.mpr h1,
          (hderiv_eq h1).symm.iteratedDifferentiableAt_iff.mp ((ih.mpr h2).const_smul c)⟩

section HilbertStationary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma stationary_phi_even {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) (h : ℝ) : φ (-h) = φ h := by
  have h1 := hφ 0 h; have h2 := hφ h 0
  rw [zero_sub] at h1; rw [sub_zero, real_inner_comm] at h2; exact h1.symm.trans h2

omit [CompleteSpace H] in
private lemma stationary_dq_inner {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) (h k s t : ℝ) :
    ⟪h⁻¹ • (f (s + h) - f s), k⁻¹ • (f (t + k) - f t)⟫_ℝ =
      (h * k)⁻¹ * (φ (s - t + h - k) - φ (s - t + h) - φ (s - t - k) + φ (s - t)) := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, hφ, hφ, hφ, hφ,
    show s + h - (t + k) = s - t + h - k by ring,
    show s + h - t = s - t + h by ring, show s - (t + k) = s - t - k by ring, mul_inv]
  ring

omit [CompleteSpace H] in
private lemma stationary_dq_dist_eq {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) (h k s : ℝ) :
    dist (h⁻¹ • (f (s + h) - f s)) (k⁻¹ • (f (s + k) - f s)) =
      dist (h⁻¹ • (f (0 + h) - f 0)) (k⁻¹ • (f (0 + k) - f 0)) := by
  have hsq : ‖h⁻¹ • (f (s + h) - f s) - k⁻¹ • (f (s + k) - f s)‖ ^ 2 =
      ‖h⁻¹ • (f (0 + h) - f 0) - k⁻¹ • (f (0 + k) - f 0)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq (h⁻¹ • (f (s + h) - f s)),
      ← real_inner_self_eq_norm_sq (k⁻¹ • (f (s + k) - f s)),
      ← real_inner_self_eq_norm_sq (h⁻¹ • (f (0 + h) - f 0)),
      ← real_inner_self_eq_norm_sq (k⁻¹ • (f (0 + k) - f 0))]
    rw [stationary_dq_inner hφ h h s s, stationary_dq_inner hφ h k s s,
      stationary_dq_inner hφ k k s s, stationary_dq_inner hφ h h 0 0,
      stationary_dq_inner hφ h k 0 0, stationary_dq_inner hφ k k 0 0]
    simp only [sub_self]
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

private lemma stationary_differentiable_everywhere_and_deriv {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) (hf0 : DifferentiableAt ℝ f 0) :
    (∀ s : ℝ, DifferentiableAt ℝ f s) ∧ Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
      ∀ s t : ℝ, ⟪deriv f s, deriv f t⟫_ℝ = (-deriv (deriv φ)) (s - t) := by
  have hf_diff : ∀ s : ℝ, DifferentiableAt ℝ f s := fun s ↦ by
    have hcauchy0 := (hasDerivAt_iff_tendsto_slope_zero.mp hf0.hasDerivAt).cauchy_map
    rw [Metric.cauchy_iff] at hcauchy0
    have hcauchys : Cauchy ((𝓝[≠] (0 : ℝ)).map (fun h : ℝ ↦ h⁻¹ • (f (s + h) - f s))) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨T, hT, hTdist⟩ := hcauchy0.2 ε hε
      rw [Filter.mem_map] at hT
      refine ⟨(fun h : ℝ ↦ h⁻¹ • (f (s + h) - f s)) ''
          ((fun h : ℝ ↦ h⁻¹ • (f (0 + h) - f 0)) ⁻¹' T), Filter.image_mem_map hT, ?_⟩
      rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
      rw [stationary_dq_dist_eq hφ h k s]
      exact hTdist _ hh _ hk
    obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchys
    exact (hasDerivAt_iff_tendsto_slope_zero.mpr hv).differentiableAt
  have hφ_hasDeriv : ∀ s : ℝ, HasDerivAt φ ⟪deriv f s, f 0⟫_ℝ s := fun s ↦ by
    rw [show φ = fun u : ℝ ↦ ⟪f u, f 0⟫_ℝ from funext fun u ↦ by rw [hφ u 0, sub_zero]]
    simpa using HasDerivAt.inner ℝ (hf_diff s).hasDerivAt (hasDerivAt_const s (f 0))
  have hderiv_φ_eq : ∀ s : ℝ, deriv φ s = -⟪f s, deriv f 0⟫_ℝ := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ ⟪f s, f t⟫_ℝ) ⟪f s, deriv f 0⟫_ℝ 0 := by
      simpa using HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (f s)) (hf_diff 0).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ φ (s - t)) (-deriv φ s) 0 := by
      have hc := HasDerivAt.comp_of_eq (0 : ℝ) (hφ_hasDeriv s)
        ((hasDerivAt_id (0 : ℝ)).const_sub s) (by simp)
      exact hc.congr_deriv (by rw [(hφ_hasDeriv s).deriv]; ring)
    rw [show (fun t : ℝ ↦ ⟪f s, f t⟫_ℝ) = fun t ↦ φ (s - t) from funext fun t ↦ hφ s t] at h1
    linarith [h1.unique h2]
  have hderiv_φ_diff : Differentiable ℝ (deriv φ) := by
    rw [show deriv φ = fun s : ℝ ↦ -⟪f s, deriv f 0⟫_ℝ from funext hderiv_φ_eq]
    exact fun s ↦
      ((HasDerivAt.inner ℝ (hf_diff s).hasDerivAt
        (hasDerivAt_const s (deriv f 0))).neg).differentiableAt
  refine ⟨hf_diff, fun s ↦ (hφ_hasDeriv s).differentiableAt, hderiv_φ_diff, fun s t ↦ ?_⟩
  have hcross : ∀ u : ℝ, ⟪deriv f s, f u⟫_ℝ = deriv φ (s - u) := fun u ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ ⟪f z, f u⟫_ℝ) ⟪deriv f s, f u⟫_ℝ s := by
      simpa using HasDerivAt.inner ℝ (hf_diff s).hasDerivAt (hasDerivAt_const s (f u))
    have h2 : HasDerivAt (fun z : ℝ ↦ φ (z - u)) (deriv φ (s - u)) s := by
      have hc := HasDerivAt.comp s (hφ_hasDeriv (s - u)) ((hasDerivAt_id s).sub_const u)
      exact hc.congr_deriv (by rw [(hφ_hasDeriv (s - u)).deriv]; ring)
    rw [show (fun z : ℝ ↦ ⟪f z, f u⟫_ℝ) = fun z ↦ φ (z - u) from funext fun z ↦ hφ z u] at h1
    exact h1.unique h2
  have hd1 : HasDerivAt (fun u : ℝ ↦ ⟪deriv f s, f u⟫_ℝ) ⟪deriv f s, deriv f t⟫_ℝ t := by
    simpa using HasDerivAt.inner ℝ (hasDerivAt_const t (deriv f s)) (hf_diff t).hasDerivAt
  have hd2 : HasDerivAt (fun u : ℝ ↦ deriv φ (s - u)) (-deriv (deriv φ) (s - t)) t := by
    have hc := HasDerivAt.comp t (hderiv_φ_diff (s - t)).hasDerivAt
      ((hasDerivAt_id t).const_sub s)
    simpa [Function.comp_def] using hc.congr_deriv (by ring)
  rw [show (fun u : ℝ ↦ ⟪deriv f s, f u⟫_ℝ) = fun u ↦ deriv φ (s - u) from funext hcross] at hd1
  simpa [Pi.neg_apply] using hd1.unique hd2

private lemma stationary_differentiableAt_zero_of_two {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) (hφ2 : IteratedDifferentiableAt ℝ 2 φ 0) :
    DifferentiableAt ℝ f 0 := by
  have hφ2' := iteratedDifferentiableAt_succ_succ.mp hφ2
  have hnhd : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ y := hφ2'.1
  have hd2 : DifferentiableAt ℝ (deriv φ) 0 := iteratedDifferentiableAt_one.mp hφ2'.2
  have hd0 : deriv φ 0 = 0 := by
    have h1 := hnhd.self_of_nhds.hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ φ (-y)) (-deriv φ 0) 0 := by
      have hc := HasDerivAt.comp_of_eq (0 : ℝ) h1 (hasDerivAt_id (0 : ℝ)).neg (by simp)
      exact hc.congr_deriv (by ring)
    rw [show (fun y : ℝ ↦ φ (-y)) = φ from funext (stationary_phi_even hφ)] at h2
    linarith [h1.unique h2]
  set c : ℝ := deriv (deriv φ) 0
  have hcauchy : Cauchy ((𝓝[≠] (0 : ℝ)).map (fun h : ℝ ↦ h⁻¹ • (f (0 + h) - f 0))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε₀ hε₀ ↦ ?_⟩
    set ε : ℝ := ε₀ ^ 2 / 13
    obtain ⟨δ₂, _, hδ₂⟩ := Metric.eventually_nhds_iff.mp hnhd
    obtain ⟨δ₁, _, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      (hd2.hasDerivAt.isLittleO.bound (by positivity : 0 < ε))
    set r : ℝ := min δ₁ δ₂ / 3
    have hr : 0 < r := by positivity
    have hr₁ : 2 * r < δ₁ := by
      have : r ≤ δ₁ / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num); linarith
    have hr₂ : 2 * r < δ₂ := by
      have : r ≤ δ₂ / 3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num); linarith
    have hcross : ∀ {h k : ℝ}, 0 < |h| → |h| < r → 0 < |k| → |k| < r → |k| ≤ |h| →
        |⟪h⁻¹ • (f (0 + h) - f 0), k⁻¹ • (f (0 + k) - f 0)⟫_ℝ + c| ≤ 3 * ε := by
      intro h k hh_pos hh_lt hk_pos hk_lt hkh
      have hh0 : h ≠ 0 := abs_pos.mp hh_pos
      have hk0 : k ≠ 0 := abs_pos.mp hk_pos
      let ψ : ℝ → ℝ := fun u ↦ φ (h - u) - φ (-u)
      have hψ_deriv : ∀ u : ℝ, |u| ≤ |k| → HasDerivAt ψ (-deriv φ (h - u) + deriv φ (-u)) u :=
        fun u hu ↦ by
        have hu_h : dist (h - u) 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero]; exact (abs_sub _ _).trans_lt (by linarith)
        have hu_neg : dist (-u) 0 < δ₂ := by rw [Real.dist_eq, sub_zero, abs_neg]; linarith
        have hc1 := HasDerivAt.comp u (hδ₂ hu_h).hasDerivAt ((hasDerivAt_id u).const_sub h)
        have hc2 := HasDerivAt.comp u (hδ₂ hu_neg).hasDerivAt (hasDerivAt_id u).neg
        simpa [ψ, Function.comp_def] using (hc1.fun_sub hc2).congr_deriv (by ring)
      have hab : min 0 k < max 0 k := by
        rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos'
        · rw [min_eq_right hk_neg.le, max_eq_left hk_neg.le]; exact hk_neg
        · rw [min_eq_left hk_pos'.le, max_eq_right hk_pos'.le]; exact hk_pos'
      have hIcc_bound : ∀ u ∈ Icc (min 0 k) (max 0 k), |u| ≤ |k| := fun u hu ↦ by
        rcases le_or_gt 0 k with hk_nn | hk_neg
        · rw [min_eq_left hk_nn, max_eq_right hk_nn] at hu
          rw [abs_of_nonneg hu.1, abs_of_nonneg hk_nn]; exact hu.2
        · rw [min_eq_right hk_neg.le, max_eq_left hk_neg.le] at hu
          rw [abs_of_nonpos hu.2, abs_of_neg hk_neg]; linarith [hu.1]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hab
        (fun u hu ↦ (hψ_deriv u (hIcc_bound u hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hψ_deriv u (hIcc_bound u (Ioo_subset_Icc_self hu)))
      have hξ_le : |ξ| ≤ |k| := hIcc_bound ξ (Ioo_subset_Icc_self hξ)
      have hslope_eq : (ψ (max 0 k) - ψ (min 0 k)) / (max 0 k - min 0 k) = (ψ k - ψ 0) / k := by
        rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos'
        · rw [min_eq_right hk_neg.le, max_eq_left hk_neg.le]; field_simp [hk0]; ring
        · rw [min_eq_left hk_pos'.le, max_eq_right hk_pos'.le, sub_zero]
      rw [hslope_eq] at hslope
      have hinner_eq : ⟪h⁻¹ • (f (0 + h) - f 0), k⁻¹ • (f (0 + k) - f 0)⟫_ℝ =
          (-deriv φ (h - ξ) + deriv φ (-ξ)) / h := by
        rw [stationary_dq_inner hφ]
        simp only [sub_self, zero_add, zero_sub]
        have hψ_diff : φ (h - k) - φ h - φ (-k) + φ 0 = ψ k - ψ 0 := by
          dsimp [ψ]; rw [neg_zero, sub_zero]; ring
        rw [hψ_diff, show (h * k)⁻¹ * (ψ k - ψ 0) = ((ψ k - ψ 0) / k) / h by
          field_simp [hh0, hk0], ← hslope]
      have hb1 : |deriv φ (h - ξ) - c * (h - ξ)| ≤ ε * |h - ξ| := by
        have hd : dist (h - ξ) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]; exact (abs_sub _ _).trans_lt (by linarith)
        simpa [hd0, sub_zero, c, smul_eq_mul, mul_comm, Real.norm_eq_abs] using hδ₁ hd
      have hb2 : |deriv φ (-ξ) - c * (-ξ)| ≤ ε * |ξ| := by
        have hd : dist (-ξ) 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_neg]; linarith
        simpa [hd0, sub_zero, c, smul_eq_mul, mul_comm, Real.norm_eq_abs, abs_neg] using hδ₁ hd
      have hdiff_eq : ⟪h⁻¹ • (f (0 + h) - f 0), k⁻¹ • (f (0 + k) - f 0)⟫_ℝ + c =
          (-(deriv φ (h - ξ) - c * (h - ξ)) + (deriv φ (-ξ) - c * (-ξ))) / h := by
        rw [hinner_eq]; field_simp [hh0]; ring
      rw [hdiff_eq, abs_div]
      calc |-(deriv φ (h - ξ) - c * (h - ξ)) + (deriv φ (-ξ) - c * (-ξ))| / |h|
          ≤ (|deriv φ (h - ξ) - c * (h - ξ)| + |deriv φ (-ξ) - c * (-ξ)|) / |h| := by
            gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        _ ≤ (ε * |h - ξ| + ε * |ξ|) / |h| := by gcongr
        _ ≤ (ε * (2 * |h|) + ε * |h|) / |h| := by
            have h1 : |h - ξ| ≤ 2 * |h| :=
              (abs_sub _ _).trans (by linarith [hξ_le.trans hkh])
            have h2 : |ξ| ≤ |h| := hξ_le.trans hkh
            gcongr
        _ = 3 * ε := by field_simp [hh_pos.ne']; ring
    have hcross_symm : ∀ {h k : ℝ}, 0 < |h| → |h| < r → 0 < |k| → |k| < r →
        |⟪h⁻¹ • (f (0 + h) - f 0), k⁻¹ • (f (0 + k) - f 0)⟫_ℝ + c| ≤ 3 * ε :=
      fun {h k} hh hh' hk hk' ↦
      (le_total |k| |h|).elim (hcross hh hh' hk hk') fun hhk ↦ by
        rw [real_inner_comm]; exact hcross hk hk' hh hh' hhk
    refine ⟨(fun h : ℝ ↦ h⁻¹ • (f (0 + h) - f 0)) '' (({0}ᶜ : Set ℝ) ∩ Metric.ball 0 r),
      Filter.image_mem_map
        (inter_mem_nhdsWithin ({0}ᶜ : Set ℝ) (Metric.ball_mem_nhds (0 : ℝ) hr)), ?_⟩
    rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
    have hh_pos : 0 < |h| := abs_pos.mpr (mem_compl_singleton_iff.mp hh.1)
    have hh_lt : |h| < r := by simpa [Real.dist_eq] using hh.2
    have hk_pos : 0 < |k| := abs_pos.mpr (mem_compl_singleton_iff.mp hk.1)
    have hk_lt : |k| < r := by simpa [Real.dist_eq] using hk.2
    have h1 := (abs_le.mp (hcross_symm hh_pos hh_lt hh_pos hh_lt)).2
    have h2 := (abs_le.mp (hcross_symm hh_pos hh_lt hk_pos hk_lt)).1
    have h3 := (abs_le.mp (hcross_symm hk_pos hk_lt hk_pos hk_lt)).2
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε₀.le ?_
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h12 : 12 * ε < ε₀ ^ 2 := by dsimp [ε]; nlinarith [sq_pos_of_pos hε₀]
    linarith
  obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchy
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr hv).differentiableAt

/-- **Hilbert-space Loève theorem at `0`**: for a stationary curve `f : ℝ → H` into a real
Hilbert space `H` with `⟪f s, f t⟫_ℝ = φ (s - t)`, `f` is `κ`-times pointwise differentiable at
`0` iff `φ` is `2 * κ`-times pointwise differentiable at `0`. -/
theorem iteratedDifferentiableAt_stationary_zero_iff {κ : ℕ} {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) :
    IteratedDifferentiableAt ℝ κ f 0 ↔ IteratedDifferentiableAt ℝ (2 * κ) φ 0 := by
  induction κ generalizing f φ with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, mul_one, iteratedDifferentiableAt_one,
        iteratedDifferentiableAt_succ_succ]
      exact ⟨fun hf0 ↦ let ⟨_, hφ_diff, hderiv_diff, _⟩ :=
        stationary_differentiable_everywhere_and_deriv hφ hf0
        ⟨Eventually.of_forall hφ_diff, hderiv_diff 0⟩,
        fun hφ2 ↦ stationary_differentiableAt_zero_of_two hφ
          (iteratedDifferentiableAt_succ_succ.mpr ⟨hφ2.1, iteratedDifferentiableAt_one.mpr hφ2.2⟩)⟩
    | succ r =>
      rw [show 2 * (r + 2) = 2 * (r + 1) + 2 by ring]
      constructor
      · intro hf
        obtain ⟨_, hφ_diff, hderiv_diff, hcov_deriv⟩ :=
          stationary_differentiable_everywhere_and_deriv hφ (hf.differentiableAt (by omega))
        have hφ1_pos : IteratedDifferentiableAt ℝ (2 * (r + 1)) (deriv (deriv φ)) 0 := by
          simpa using ((ih hcov_deriv).mp (iteratedDifferentiableAt_succ_succ.mp hf).2).neg
        rw [iteratedDifferentiableAt_succ_succ]
        refine ⟨Eventually.of_forall hφ_diff, ?_⟩
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by ring, iteratedDifferentiableAt_succ_succ]
        exact ⟨Eventually.of_forall hderiv_diff, by simpa [show 2 * r + 1 + 1 = 2 * (r + 1) by ring]
          using hφ1_pos⟩
      · intro hφ_high
        have hf0 := stationary_differentiableAt_zero_of_two hφ (hφ_high.of_le (by omega))
        obtain ⟨hf_diff, _, _, hcov_deriv⟩ :=
          stationary_differentiable_everywhere_and_deriv hφ hf0
        have hφ_next := (iteratedDifferentiableAt_succ_succ.mp hφ_high).2
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by ring, iteratedDifferentiableAt_succ_succ]
          at hφ_next
        have hφ1_pos : IteratedDifferentiableAt ℝ (2 * (r + 1)) (deriv (deriv φ)) 0 := by
          simpa [show 2 * r + 1 + 1 = 2 * (r + 1) by ring] using hφ_next.2
        exact iteratedDifferentiableAt_succ_succ.mpr
          ⟨Eventually.of_forall hf_diff, (ih hcov_deriv).mpr hφ1_pos.neg⟩

/-- **Hilbert-space Loève theorem at any point `t₀ : ℝ`**: `IteratedDifferentiableAt ℝ κ f t₀`
iff `IteratedDifferentiableAt ℝ (2 * κ) φ 0`. -/
theorem iteratedDifferentiableAt_stationary_iff {κ : ℕ} {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) (t₀ : ℝ) :
    IteratedDifferentiableAt ℝ κ f t₀ ↔ IteratedDifferentiableAt ℝ (2 * κ) φ 0 := by
  have hsh := (iteratedDifferentiableAt_comp_affine (n := κ) (f := f) (x₀ := t₀) (c := 1)
    one_ne_zero).symm
  simp only [one_mul] at hsh; rw [hsh]
  exact iteratedDifferentiableAt_stationary_zero_iff fun s t ↦ by
    rw [hφ (t₀ + s) (t₀ + t)]; ring_nf

/-- **Global Hilbert-space Loève theorem**: `IteratedDifferentiable ℝ κ f` iff
`IteratedDifferentiableAt ℝ (2 * κ) φ 0`. -/
theorem iteratedDifferentiable_stationary_iff {κ : ℕ} {f : ℝ → H} {φ : ℝ → ℝ}
    (hφ : ∀ s t : ℝ, ⟪f s, f t⟫_ℝ = φ (s - t)) :
    IteratedDifferentiable ℝ κ f ↔ IteratedDifferentiableAt ℝ (2 * κ) φ 0 := by
  simp only [iteratedDifferentiable_iff]
  exact ⟨fun h ↦ (iteratedDifferentiableAt_stationary_iff hφ 0).mp (h 0),
    fun h t₀ ↦ (iteratedDifferentiableAt_stationary_iff hφ t₀).mpr h⟩

end HilbertStationary

section FieldCovarianceEquivalence

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDifferentiableAt_l2Eval_iff_centered {Z : E → Ω → ℝ} {κ : ℕ}
    (hZ : ∀ x, MemLp (Z x) 2 P) (m : ℝ) (x₀ u : E) :
    IteratedDifferentiableAt ℝ κ (fun t : ℝ ↦ l2Eval P Z (x₀ + t • u)) 0 ↔
      IteratedDifferentiableAt ℝ κ (fun t : ℝ ↦ l2Eval P (fun y ω ↦ Z y ω - m) (x₀ + t • u)) 0 :=
  by
  let c : Lp ℝ 2 P := (memLp_const m).toLp (fun _ ↦ m)
  have h1 : (fun t : ℝ ↦ l2Eval P (fun y ω ↦ Z y ω - m) (x₀ + t • u)) =
      fun t : ℝ ↦ l2Eval P Z (x₀ + t • u) - c :=
    funext fun t ↦ l2Eval_sub_const (hZ (x₀ + t • u)) m
  have h2 : (fun t : ℝ ↦ l2Eval P Z (x₀ + t • u)) =
      fun t : ℝ ↦ l2Eval P (fun y ω ↦ Z y ω - m) (x₀ + t • u) + c :=
    funext fun t ↦ by rw [congrFun h1 t]; simp
  exact ⟨fun h ↦ h1 ▸ h.sub (iteratedDifferentiableAt_const c),
    fun h ↦ h2 ▸ h.add (iteratedDifferentiableAt_const c)⟩

/-- **Directional Loève theorem for random fields**: if `Z : E → Ω → ℝ` is square-integrable with
constant mean `m` and stationary covariance `cov[Z x, Z y; P] = C (x - y)`, then `Z` is
`κ`-times mean-square differentiable at `x₀` along `u` iff `t ↦ C (t • u)` is `2 * κ`-times
differentiable at `0`. -/
theorem isMeanSquareDifferentiableAlongAt_iff_covariance {Z : E → Ω → ℝ} {κ : ℕ}
    (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ} (hm : ∀ x, ∫ ω, Z x ω ∂P = m)
    {C : E → ℝ} (hcov : ∀ x y, cov[Z x, Z y; P] = C (x - y)) (x₀ u : E) :
    IsMeanSquareDifferentiableAlongAt P Z κ x₀ u ↔
      IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ C (t • u)) 0 := by
  have hmem : (if κ = 0 then MemLp (Z x₀) 2 P
      else ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (Z (x₀ + t • u)) 2 P) := by
    split_ifs; exacts [hZ x₀, Eventually.of_forall fun t ↦ hZ (x₀ + t • u)]
  rw [isMeanSquareDifferentiableAlongAt_def, and_iff_right hmem,
    iteratedDifferentiableAt_l2Eval_iff_centered hZ m x₀ u]
  refine iteratedDifferentiableAt_stationary_zero_iff fun s t ↦ ?_
  have hs : MemLp (fun ω ↦ Z (x₀ + s • u) ω - m) 2 P := (hZ (x₀ + s • u)).sub (memLp_const m)
  have ht : MemLp (fun ω ↦ Z (x₀ + t • u) ω - m) 2 P := (hZ (x₀ + t • u)).sub (memLp_const m)
  rw [inner_l2Eval (Z := fun y ω ↦ Z y ω - m) hs ht]
  have hcov_eq := hcov (x₀ + s • u) (x₀ + t • u)
  rw [covariance, hm, hm] at hcov_eq
  rw [hcov_eq, show (x₀ + s • u) - (x₀ + t • u) = (s - t) • u by rw [sub_smul]; abel]

/-- **Global Loève theorem for random fields**: under constant mean and stationary covariance
`cov[Z x, Z y; P] = C (x - y)`, `Z` is globally `κ`-times mean-square differentiable iff
`t ↦ C (t • u)` is `2 * κ`-times differentiable at `0` for every direction `u : E`. -/
theorem isMeanSquareDifferentiable_iff_covariance {Z : E → Ω → ℝ} {κ : ℕ}
    (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ} (hm : ∀ x, ∫ ω, Z x ω ∂P = m)
    {C : E → ℝ} (hcov : ∀ x y, cov[Z x, Z y; P] = C (x - y)) :
    IsMeanSquareDifferentiable P Z κ ↔
      ∀ u : E, IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ C (t • u)) 0 := by
  rw [isMeanSquareDifferentiable_iff_forall_alongAt]
  simp_rw [isMeanSquareDifferentiableAlongAt_iff_covariance hZ hm hcov]
  exact ⟨fun h u ↦ h 0 u, fun h _ u ↦ h u⟩

/-- **Isotropic Loève theorem**: when `E` is nontrivial and `Z` has radial covariance
`C h = φ ‖h‖` with even profile `φ (-r) = φ r`, `Z` is `κ`-times mean-square differentiable iff
`IteratedDifferentiableAt ℝ (2 * κ) φ 0`. -/
theorem isMeanSquareDifferentiable_iff_radial_covariance [Nontrivial E] {Z : E → Ω → ℝ} {κ : ℕ}
    (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ} (hm : ∀ x, ∫ ω, Z x ω ∂P = m)
    {C : E → ℝ} (hcov : ∀ x y, cov[Z x, Z y; P] = C (x - y))
    {φ : ℝ → ℝ} (hC : ∀ h : E, C h = φ ‖h‖) (hφ_even : ∀ r : ℝ, φ (-r) = φ r) :
    IsMeanSquareDifferentiable P Z κ ↔ IteratedDifferentiableAt ℝ (2 * κ) φ 0 := by
  rw [isMeanSquareDifferentiable_iff_covariance hZ hm hcov]
  have hprof : ∀ u : E, (fun t : ℝ ↦ C (t • u)) = fun t : ℝ ↦ φ (0 + ‖u‖ * t) := fun u ↦ by
    ext t; rw [zero_add, hC (t • u), norm_smul, Real.norm_eq_abs, mul_comm]
    exact (le_or_gt 0 t).elim (fun ht ↦ by rw [abs_of_nonneg ht])
      fun ht ↦ by rw [abs_of_neg ht, mul_neg, hφ_even]
  constructor
  · intro hall; obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact (iteratedDifferentiableAt_comp_affine (norm_ne_zero_iff.mpr he)).mp (hprof e ▸ hall e)
  · intro hφ u; rw [hprof u]
    by_cases hu : u = 0
    · subst hu; simp only [norm_zero, zero_mul, add_zero]
      exact iteratedDifferentiableAt_const (φ 0)
    · exact (iteratedDifferentiableAt_comp_affine (norm_ne_zero_iff.mpr hu)).mpr hφ

end FieldCovarianceEquivalence

end CovarianceRegularity

end ProbabilityTheory
