module

public import PaperLib.Analysis.PDE.Biharmonic

import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Hard-Constraint Boundary Lifting and Poisson Cutoff Functions for Operator Learning

This module develops reusable infrastructure for exact Dirichlet boundary-condition enforcement in
learned operators (such as hard-constrained DeepONet architectures) together with classical
maximum-principle positivity and interior-supremum attainment for normalized Poisson cutoff
functions on `EuclideanSpace ℝ (Fin d)`:

1. **Hard-constraint boundary lifting (`DeepOperator.hardConstrainedOp`)**: given a boundary
   extension operator `h : G → E → F`, a scalar cutoff `l : E → ℝ`, and a learned residual
   operator `op : G → E → F`, the lifted operator
   `hardConstrainedOp h l op g x = h g x + l x • op g x` matches `h g` identically wherever `l`
   vanishes, deviates strictly wherever `l x ≠ 0` and `op g x ≠ 0` in a torsion-free `ℝ`-module,
   and preserves `ContinuousOn`, `DifferentiableOn`, `Differentiable`, `ContDiffOn`, and `ContDiff`
   regularity.
2. **Classical `C²` Poisson cutoff strict positivity (`DeepOperator.pos_on_of_neg_laplacian_pos`)**:
   for any open bounded domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` and any scalar field
   `u : EuclideanSpace ℝ (Fin d) → ℝ` continuous on `closure Ω`, `C²` on `Ω`, vanishing on
   `frontier Ω`, and satisfying `0 < -Δ u x` throughout `Ω`, compactness of `closure Ω` combined
   with the interior second-derivative test (`0 ≤ ∂_i (∂_i u) x` at any local minimum, summed via
   `PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt`) yields `0 < u x` for all
   `x ∈ Ω`.
3. **Normalized cutoff (`DeepOperator.normalizedCutoff`) and interior `= 1` attainment**:
   normalizing a positive interior cutoff `u` by `M := sSup (u '' closure Ω)` produces
   `normalizedCutoff Ω u x = u x / M` with strictly positive denominator `0 < M`, interior bounds
   `0 < normalizedCutoff Ω u x ≤ 1`, zero trace on `frontier Ω`, and **interior attainment**
   `∃ x_* ∈ Ω, normalizedCutoff Ω u x_* = 1` (so the strict inequality `normalizedCutoff Ω u x < 1`
   cannot hold everywhere on `Ω`).
4. **Concrete 2D polynomial Poisson cutoff witness (`DeepOperator.unitSquareBubble`)**: on the open
   unit square `symmUnitSquare = (-1, 1)² ⊆ EuclideanSpace ℝ (Fin 2)`, the biquadratic bubble
   `unitSquareBubble x = (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2)` satisfies
   `-Δ unitSquareBubble x = 2 * ((1 - (x 0) ^ 2) + (1 - (x 1) ^ 2)) > 0` on `symmUnitSquare`,
   vanishes on `frontier symmUnitSquare`, has supremum `1` on `closure symmUnitSquare`, attains
   `normalizedCutoff symmUnitSquare unitSquareBubble 0 = 1` at the origin, and enforces exact
   Dirichlet boundary values under `hardConstrainedOp`.

## Main declarations

- **Hard-constraint boundary lifting**:
  `DeepOperator.hardConstrainedOp`, `DeepOperator.hardConstrainedOp_def`,
  `DeepOperator.hardConstrainedOp_apply`, `DeepOperator.hardConstrainedOp_eq_of_eq_zero`,
  `DeepOperator.hardConstrainedOp_eq_of_frontier`, `DeepOperator.hardConstrainedOp_ne_of_ne_zero`,
  `DeepOperator.continuousOn_hardConstrainedOp`, `DeepOperator.contDiffOn_hardConstrainedOp`,
  `DeepOperator.contDiff_hardConstrainedOp`, `DeepOperator.differentiableOn_hardConstrainedOp`,
  `DeepOperator.differentiable_hardConstrainedOp`.
- **Classical `C²` Poisson cutoff strict positivity**:
  `DeepOperator.partialDeriv_self_nonneg_of_isLocalMin`,
  `DeepOperator.pos_on_of_neg_laplacian_pos`,
  `DeepOperator.not_forall_pos_of_zero_cutoff`.
- **Normalized cutoff and interior `= 1` attainment**:
  `DeepOperator.normalizedCutoff`, `DeepOperator.normalizedCutoff_def`,
  `DeepOperator.normalizedCutoff_apply`, `DeepOperator.continuousOn_normalizedCutoff`,
  `DeepOperator.contDiffOn_normalizedCutoff`, `DeepOperator.differentiableOn_normalizedCutoff`,
  `DeepOperator.sSup_image_closure_pos`, `DeepOperator.normalizedCutoff_pos_and_le_one`,
  `DeepOperator.normalizedCutoff_nonneg_and_le_one_closure`,
  `DeepOperator.normalizedCutoff_eq_zero_of_mem_frontier`,
  `DeepOperator.exists_normalizedCutoff_eq_one`,
  `DeepOperator.not_forall_normalizedCutoff_lt_one`,
  `DeepOperator.normalizedCutoff_pos_and_le_one_of_neg_laplacian_pos`,
  `DeepOperator.exists_normalizedCutoff_eq_one_of_neg_laplacian_pos`,
  `DeepOperator.hardConstrainedOp_normalizedCutoff_eq_of_frontier`.
- **Concrete 2D polynomial Poisson cutoff witness**:
  `DeepOperator.symmUnitSquare`, `DeepOperator.isOpen_symmUnitSquare`,
  `DeepOperator.mem_symmUnitSquare_zero`, `DeepOperator.nonempty_symmUnitSquare`,
  `DeepOperator.isBounded_symmUnitSquare`, `DeepOperator.closure_symmUnitSquare`,
  `DeepOperator.unitSquareBubble`, `DeepOperator.contDiff_unitSquareBubble`,
  `DeepOperator.laplacian_unitSquareBubble`, `DeepOperator.neg_laplacian_unitSquareBubble`,
  `DeepOperator.neg_laplacian_unitSquareBubble_pos`,
  `DeepOperator.unitSquareBubble_eq_zero_of_mem_frontier`,
  `DeepOperator.unitSquareBubble_pos_on_symmUnitSquare`,
  `DeepOperator.sSup_unitSquareBubble_closure`,
  `DeepOperator.normalizedCutoff_unitSquareBubble_eq`,
  `DeepOperator.normalizedCutoff_unitSquareBubble_zero`,
  `DeepOperator.hardConstrainedOp_unitSquareBubble_eq_of_frontier`.

## References

* Ottar Hellan, *Mesh motion in fluid-structure interaction with deep operator networks*,
  arXiv:2402.00774 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DeepOperator

open Filter Laplacian Set Topology
open scoped ContDiff

/-! ### 1. Hard-Constraint Boundary Lifting (`hardConstrainedOp`) -/

section HardConstrainedOp

/-- Hard-constrained operator ansatz `U(g)(x) = h(g)(x) + l(x) • op(g)(x)` combining a boundary
extension map `h : G → E → F`, a scalar distance/cutoff weight `l : E → ℝ`, and an unconstrained
residual operator `op : G → E → F`. -/
def hardConstrainedOp {E F G : Type*} [Add F] [SMul ℝ F]
    (h : G → E → F) (l : E → ℝ) (op : G → E → F) (g : G) (x : E) : F :=
  h g x + l x • op g x

/-- Operator-level unfolding identity for `hardConstrainedOp`. -/
theorem hardConstrainedOp_def {E F G : Type*} [Add F] [SMul ℝ F]
    (h : G → E → F) (l : E → ℝ) (op : G → E → F) :
    hardConstrainedOp h l op = fun g x ↦ h g x + l x • op g x := rfl

/-- Pointwise evaluation formula `hardConstrainedOp h l op g x = h g x + l x • op g x`. -/
@[simp, grind =]
theorem hardConstrainedOp_apply {E F G : Type*} [Add F] [SMul ℝ F]
    (h : G → E → F) (l : E → ℝ) (op : G → E → F) (g : G) (x : E) :
    hardConstrainedOp h l op g x = h g x + l x • op g x := rfl

/-- Pointwise exact boundary-value preservation: at any point `x` where `h g x = val` and
`l x = 0`, the lifted operator `hardConstrainedOp h l op g x` equals `val`. -/
theorem hardConstrainedOp_eq_of_eq_zero {E F G : Type*} [AddCommMonoid F] [Module ℝ F]
    {h : G → E → F} {l : E → ℝ} (op : G → E → F) {g : G} {x : E} {val : F}
    (hh : h g x = val) (hl : l x = 0) :
    hardConstrainedOp h l op g x = val := by
  rw [hardConstrainedOp_apply, hh, hl, zero_smul, add_zero]

/-- **Exact boundary enforcement**: if `h g` matches `g_val` on a boundary set `Γ` and the cutoff
`l` vanishes on `Γ`, then `hardConstrainedOp h l op g` matches `g_val` identically on `Γ` for
every residual operator `op`. -/
theorem hardConstrainedOp_eq_of_frontier {E F G : Type*} [AddCommMonoid F] [Module ℝ F]
    {h : G → E → F} {l : E → ℝ} (op : G → E → F) {g : G} {g_val : E → F} {Γ : Set E}
    (hh : ∀ x ∈ Γ, h g x = g_val x) (hl : ∀ x ∈ Γ, l x = 0) :
    ∀ x ∈ Γ, hardConstrainedOp h l op g x = g_val x := fun x hx ↦
  hardConstrainedOp_eq_of_eq_zero op (hh x hx) (hl x hx)

/-- **Sharpness of the vanishing-cutoff condition**: in a torsion-free `ℝ`-module `F`, if
`h g x = g_val x`, `l x ≠ 0`, and `op g x ≠ 0`, then `hardConstrainedOp h l op g x ≠ g_val x`. -/
theorem hardConstrainedOp_ne_of_ne_zero {E F G : Type*} [AddCommGroup F] [Module ℝ F]
    [NoZeroSMulDivisors ℝ F] {h : G → E → F} {l : E → ℝ} {op : G → E → F}
    {g : G} {g_val : E → F} {x : E}
    (hh : h g x = g_val x) (hl : l x ≠ 0) (hop : op g x ≠ 0) :
    hardConstrainedOp h l op g x ≠ g_val x := by
  rw [hardConstrainedOp_apply, hh, ne_eq, add_eq_left, smul_eq_zero, not_or]
  exact ⟨hl, hop⟩

/-- `hardConstrainedOp` preserves `ContinuousOn` on any set `Ω`. -/
theorem continuousOn_hardConstrainedOp {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    [ContinuousAdd F] [ContinuousSMul ℝ F]
    {h : G → E → F} {l : E → ℝ} {op : G → E → F} {g : G} {Ω : Set E}
    (hh : ContinuousOn (h g) Ω) (hl : ContinuousOn l Ω) (hop : ContinuousOn (op g) Ω) :
    ContinuousOn (hardConstrainedOp h l op g) Ω :=
  hh.add (hl.smul hop)

/-- `hardConstrainedOp` preserves `ContDiffOn ℝ k` regularity on any set `Ω`. -/
theorem contDiffOn_hardConstrainedOp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {h : G → E → F} {l : E → ℝ} {op : G → E → F} {g : G} {Ω : Set E}
    (hh : ContDiffOn ℝ k (h g) Ω) (hl : ContDiffOn ℝ k l Ω) (hop : ContDiffOn ℝ k (op g) Ω) :
    ContDiffOn ℝ k (hardConstrainedOp h l op g) Ω :=
  hh.add (hl.smul hop)

/-- `hardConstrainedOp` preserves global `ContDiff ℝ k` regularity. -/
theorem contDiff_hardConstrainedOp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {h : G → E → F} {l : E → ℝ} {op : G → E → F} {g : G}
    (hh : ContDiff ℝ k (h g)) (hl : ContDiff ℝ k l) (hop : ContDiff ℝ k (op g)) :
    ContDiff ℝ k (hardConstrainedOp h l op g) :=
  hh.add (hl.smul hop)

/-- `hardConstrainedOp` preserves `DifferentiableOn ℝ` on any set `Ω`. -/
theorem differentiableOn_hardConstrainedOp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : G → E → F} {l : E → ℝ} {op : G → E → F} {g : G} {Ω : Set E}
    (hh : DifferentiableOn ℝ (h g) Ω) (hl : DifferentiableOn ℝ l Ω)
    (hop : DifferentiableOn ℝ (op g) Ω) :
    DifferentiableOn ℝ (hardConstrainedOp h l op g) Ω :=
  hh.add (hl.smul hop)

/-- `hardConstrainedOp` preserves global `Differentiable ℝ` regularity. -/
theorem differentiable_hardConstrainedOp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : G → E → F} {l : E → ℝ} {op : G → E → F} {g : G}
    (hh : Differentiable ℝ (h g)) (hl : Differentiable ℝ l) (hop : Differentiable ℝ (op g)) :
    Differentiable ℝ (hardConstrainedOp h l op g) :=
  hh.add (hl.smul hop)

end HardConstrainedOp

noncomputable section

/-! ### 2. Classical `C²` Poisson Cutoff Strict Positivity -/

section PoissonPositivity

/-- At an interior local minimum `x` of a `C²` scalar function `u : EuclideanSpace ℝ (Fin d) → ℝ`,
every diagonal second coordinate partial derivative `∂_i (∂_i u) x` is nonnegative. -/
theorem partialDeriv_self_nonneg_of_isLocalMin {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hmin : IsLocalMin u x) (i : Fin d) :
    0 ≤ PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i u) x := by
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have h2 : PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i u) x =
      fderiv ℝ (fderiv ℝ u) x e e := by
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_def,
      fderiv_clm_apply hu' (differentiableAt_const e)]
    simp [e]
  rw [h2]
  exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    (((hu.of_le (by norm_num)).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt_one)
    hmin e

/-- **Strict interior positivity for classical `C²` Poisson cutoffs.**
Let `Ω ⊆ EuclideanSpace ℝ (Fin d)` be an open bounded set, and let
`u : EuclideanSpace ℝ (Fin d) → ℝ` be continuous on `closure Ω`, `C²` on `Ω`, zero on
`frontier Ω`, and satisfy `0 < -Δ u x` for all `x ∈ Ω`. Then `0 < u x` for all `x ∈ Ω`. -/
theorem pos_on_of_neg_laplacian_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_bdy : ∀ x ∈ frontier Ω, u x = 0)
    (hu_lap : ∀ x ∈ Ω, 0 < -Δ u x) :
    ∀ x ∈ Ω, 0 < u x := by
  intro x hx
  by_contra hle
  push Not at hle
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hK.exists_isMinOn ⟨x, subset_closure hx⟩ hu_cont
  have hex_int_min : ∃ x₁ ∈ Ω, IsMinOn u (closure Ω) x₁ := by
    by_cases hx₀_in : x₀ ∈ Ω
    · exact ⟨x₀, hx₀_in, hx₀_min⟩
    · have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, by rwa [hΩ_open.interior_eq]⟩
      have hx₀_zero : u x₀ = 0 := hu_bdy x₀ hx₀_fr
      have hx_ge : 0 ≤ u x := by
        have hmin_x : u x₀ ≤ u x := hx₀_min (subset_closure hx)
        linarith
      have hx_eq : u x = u x₀ := by linarith
      refine ⟨x, hx, fun y hy ↦ ?_⟩
      change u x ≤ u y
      rw [hx_eq]
      exact hx₀_min hy
  obtain ⟨x₁, hx₁_in, hx₁_min⟩ := hex_int_min
  have hnhds : Ω ∈ 𝓝 x₁ := hΩ_open.mem_nhds hx₁_in
  have hx₁_loc : IsLocalMin u x₁ := (hx₁_min.of_subset subset_closure).isLocalMin hnhds
  have hu_at : ContDiffAt ℝ 2 u x₁ := hu_cd.contDiffAt hnhds
  have hΔ_nonneg : 0 ≤ Δ u x₁ := by
    rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu_at]
    exact Finset.sum_nonneg fun i _ ↦ partialDeriv_self_nonneg_of_isLocalMin hu_at hx₁_loc i
  have hΔ_neg : 0 < -Δ u x₁ := hu_lap x₁ hx₁_in
  linarith

/-- **Sharpness of strict source positivity `0 < -Δ u`**: on any nonempty domain `Ω`, the zero
function `u = 0` is smooth, vanishes on `frontier Ω`, and satisfies `0 ≤ -Δ u x` everywhere on `Ω`,
yet fails strict interior positivity `∀ x ∈ Ω, 0 < u x`. -/
theorem not_forall_pos_of_zero_cutoff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty) :
    (∀ x ∈ Ω, 0 ≤ -Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) ∧
      ¬ ∀ x ∈ Ω, 0 < (0 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  refine ⟨fun x _ ↦ ?_, fun hpos ↦ ?_⟩
  · change 0 ≤ -Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x
    rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt contDiffAt_const]
    have hp : ∀ i : Fin d,
        PaperLib.Analysis.PDE.partialDeriv i (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 :=
      fun i ↦ funext (PaperLib.Analysis.PDE.partialDeriv_const i 0)
    simp [hp]
  · obtain ⟨x₀, hx₀⟩ := hΩ_ne
    exact (lt_irrefl (0 : ℝ)) (hpos x₀ hx₀)

end PoissonPositivity

/-! ### 3. Normalized Cutoff (`normalizedCutoff`) and Interior `= 1` Attainment -/

section NormalizedCutoff

/-- Supremum-normalized cutoff function `l(x) = u(x) / sup_{y ∈ closure Ω} u(y)` associated with
a domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` and an unnormalized cutoff `u`. -/
def normalizedCutoff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x / sSup (u '' closure Ω)

/-- Function-level unfolding identity for `normalizedCutoff`. -/
theorem normalizedCutoff_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    normalizedCutoff Ω u = fun x ↦ u x / sSup (u '' closure Ω) := rfl

/-- Pointwise evaluation formula `normalizedCutoff Ω u x = u x / sSup (u '' closure Ω)`. -/
@[simp, grind =]
theorem normalizedCutoff_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedCutoff Ω u x = u x / sSup (u '' closure Ω) := rfl

/-- `normalizedCutoff Ω u` preserves `ContinuousOn` on any set `s`. -/
theorem continuousOn_normalizedCutoff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hu : ContinuousOn u s) :
    ContinuousOn (normalizedCutoff Ω u) s := by
  rw [normalizedCutoff_def]
  exact hu.div_const _

/-- `normalizedCutoff Ω u` preserves `ContDiffOn ℝ k` regularity on any set `s`. -/
theorem contDiffOn_normalizedCutoff {d : ℕ} {k : WithTop ℕ∞}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hu : ContDiffOn ℝ k u s) :
    ContDiffOn ℝ k (normalizedCutoff Ω u) s := by
  rw [normalizedCutoff_def]
  exact hu.div_const _

/-- `normalizedCutoff Ω u` preserves `DifferentiableOn ℝ` on any set `s`. -/
theorem differentiableOn_normalizedCutoff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hu : DifferentiableOn ℝ u s) :
    DifferentiableOn ℝ (normalizedCutoff Ω u) s := by
  let L : ℝ →L[ℝ] ℝ := (sSup (u '' closure Ω))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hEq : normalizedCutoff Ω u = fun x ↦ L (u x) := by
    funext x
    simp [L, normalizedCutoff_apply, div_eq_inv_mul]
  rw [hEq]
  exact L.differentiable.comp_differentiableOn hu

/-- **Strict positivity of the supremum denominator**: if `Ω` is nonempty and bounded, `u` is
continuous on `closure Ω`, and `0 < u x` on `Ω`, then `0 < sSup (u '' closure Ω)` (so division in
`normalizedCutoff Ω u` never hits the totalized `/ 0 = 0` value). -/
theorem sSup_image_closure_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    0 < sSup (u '' closure Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hbdd : BddAbove (u '' closure Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn hu_cont).bddAbove
  exact (hu_pos x₀ hx₀).trans_le (le_csSup hbdd (mem_image_of_mem u (subset_closure hx₀)))

/-- **Interior bounds for `normalizedCutoff`**: if `Ω` is bounded, `u` is continuous on
`closure Ω`, and `0 < u x` for all `x ∈ Ω`, then `0 < normalizedCutoff Ω u x` and
`normalizedCutoff Ω u x ≤ 1` for every `x ∈ Ω`. -/
theorem normalizedCutoff_pos_and_le_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    ∀ x ∈ Ω, 0 < normalizedCutoff Ω u x ∧ normalizedCutoff Ω u x ≤ 1 := by
  intro x hx
  have hM_pos : 0 < sSup (u '' closure Ω) :=
    sSup_image_closure_pos ⟨x, hx⟩ hΩ_bdd hu_cont hu_pos
  have hbdd : BddAbove (u '' closure Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn hu_cont).bddAbove
  have hx_le : u x ≤ sSup (u '' closure Ω) :=
    le_csSup hbdd (mem_image_of_mem u (subset_closure hx))
  rw [normalizedCutoff_apply]
  exact ⟨div_pos (hu_pos x hx) hM_pos, (div_le_one hM_pos).mpr hx_le⟩

/-- **Global closure bounds `[0, 1]` for `normalizedCutoff`**: on an open bounded domain `Ω`, if
`u` is continuous on `closure Ω`, vanishes on `frontier Ω`, and satisfies `0 < u` on `Ω`, then
`0 ≤ normalizedCutoff Ω u x` and `normalizedCutoff Ω u x ≤ 1` for all `x ∈ closure Ω`. -/
theorem normalizedCutoff_nonneg_and_le_one_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_bdy : ∀ x ∈ frontier Ω, u x = 0)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    ∀ x ∈ closure Ω, 0 ≤ normalizedCutoff Ω u x ∧ normalizedCutoff Ω u x ≤ 1 := by
  intro x hx
  by_cases hx_in : x ∈ Ω
  · obtain ⟨hpos, hle⟩ := normalizedCutoff_pos_and_le_one hΩ_bdd hu_cont hu_pos x hx_in
    exact ⟨hpos.le, hle⟩
  · have hx_fr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
    rw [normalizedCutoff_apply, hu_bdy x hx_fr, zero_div]
    exact ⟨le_rfl, zero_le_one⟩

/-- **Zero trace of `normalizedCutoff` on `frontier Ω`**: if `u` vanishes on `frontier Ω`, then
`normalizedCutoff Ω u` vanishes on `frontier Ω`. -/
theorem normalizedCutoff_eq_zero_of_mem_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdy : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ x ∈ frontier Ω, normalizedCutoff Ω u x = 0 := by
  intro x hx
  rw [normalizedCutoff_apply, hu_bdy x hx, zero_div]

/-- **Interior `= 1` attainment for `normalizedCutoff`**: if `Ω` is nonempty, open, and bounded,
`u` is continuous on `closure Ω`, `u = 0` on `frontier Ω`, and `0 < u` on `Ω`, then there exists an
interior maximizer `x ∈ Ω` at which `normalizedCutoff Ω u x = 1`. -/
theorem exists_normalizedCutoff_eq_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdy : ∀ x ∈ frontier Ω, u x = 0) (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    ∃ x ∈ Ω, normalizedCutoff Ω u x = 1 := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨xMax, hx_cl, hx_max⟩ := hK.exists_isMaxOn hΩ_ne.closure hu_cont
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hx_pos : 0 < u xMax := (hu_pos x₀ hx₀).trans_le (hx_max (subset_closure hx₀))
  have hx_in : xMax ∈ Ω := by
    by_contra hx_not
    have hx_fr : xMax ∈ frontier Ω := ⟨hx_cl, by rwa [hΩ_open.interior_eq]⟩
    linarith [hu_bdy xMax hx_fr]
  have hbdd : BddAbove (u '' closure Ω) := (hK.image_of_continuousOn hu_cont).bddAbove
  have hsSup_eq : sSup (u '' closure Ω) = u xMax := by
    refine le_antisymm (csSup_le ⟨u xMax, mem_image_of_mem u hx_cl⟩ ?_)
      (le_csSup hbdd (mem_image_of_mem u hx_cl))
    rintro _ ⟨y, hy, rfl⟩
    exact hx_max hy
  refine ⟨xMax, hx_in, ?_⟩
  rw [normalizedCutoff_apply, hsSup_eq, div_self hx_pos.ne']

/-- Because `normalizedCutoff Ω u` attains `1` at an interior point of `Ω`, the strict upper bound
`∀ x ∈ Ω, normalizedCutoff Ω u x < 1` never holds under the Poisson cutoff hypotheses. -/
theorem not_forall_normalizedCutoff_lt_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdy : ∀ x ∈ frontier Ω, u x = 0) (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    ¬ ∀ x ∈ Ω, normalizedCutoff Ω u x < 1 := by
  obtain ⟨xMax, hx_in, hx_eq⟩ :=
    exists_normalizedCutoff_eq_one hΩ_open hΩ_ne hΩ_bdd hu_cont hu_bdy hu_pos
  intro hlt
  exact (hlt xMax hx_in).ne hx_eq

/-- **Normalized `C²` Poisson cutoff interior bounds**: for any open bounded domain `Ω` and `C²`
Dirichlet solution `u` with `0 < -Δ u` on `Ω`, `0 < normalizedCutoff Ω u x` and
`normalizedCutoff Ω u x ≤ 1` for all `x ∈ Ω`. -/
theorem normalizedCutoff_pos_and_le_one_of_neg_laplacian_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_bdy : ∀ x ∈ frontier Ω, u x = 0)
    (hu_lap : ∀ x ∈ Ω, 0 < -Δ u x) :
    ∀ x ∈ Ω, 0 < normalizedCutoff Ω u x ∧ normalizedCutoff Ω u x ≤ 1 :=
  normalizedCutoff_pos_and_le_one hΩ_bdd hu_cont
    (pos_on_of_neg_laplacian_pos hΩ_open hΩ_bdd hu_cont hu_cd hu_bdy hu_lap)

/-- **Normalized `C²` Poisson cutoff interior `= 1` attainment**: for any nonempty open bounded
domain `Ω` and `C²` Dirichlet solution `u` with `0 < -Δ u` on `Ω`, there exists `x ∈ Ω` with
`normalizedCutoff Ω u x = 1`. -/
theorem exists_normalizedCutoff_eq_one_of_neg_laplacian_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_bdy : ∀ x ∈ frontier Ω, u x = 0) (hu_lap : ∀ x ∈ Ω, 0 < -Δ u x) :
    ∃ x ∈ Ω, normalizedCutoff Ω u x = 1 :=
  exists_normalizedCutoff_eq_one hΩ_open hΩ_ne hΩ_bdd hu_cont hu_bdy
    (pos_on_of_neg_laplacian_pos hΩ_open hΩ_bdd hu_cont hu_cd hu_bdy hu_lap)

/-- Exact Dirichlet boundary enforcement on `frontier Ω` when lifting an operator `op` with
`normalizedCutoff Ω u` for any cutoff `u` vanishing on `frontier Ω`. -/
theorem hardConstrainedOp_normalizedCutoff_eq_of_frontier {d : ℕ} {F G : Type*}
    [AddCommMonoid F] [Module ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {h : G → EuclideanSpace ℝ (Fin d) → F} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (op : G → EuclideanSpace ℝ (Fin d) → F) {g : G}
    {g_val : EuclideanSpace ℝ (Fin d) → F}
    (hh : ∀ x ∈ frontier Ω, h g x = g_val x) (hu_bdy : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ x ∈ frontier Ω, hardConstrainedOp h (normalizedCutoff Ω u) op g x = g_val x :=
  hardConstrainedOp_eq_of_frontier op hh (normalizedCutoff_eq_zero_of_mem_frontier hu_bdy)

end NormalizedCutoff

/-! ### 4. Concrete 2D Polynomial Poisson Cutoff Witness on `(-1, 1)²` -/

section UnitSquareWitness

/-- The open reference square `(-1, 1)² = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 ∧ |x 1| < 1}`.
-/
def symmUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 ∧ |x 1| < 1}

/-- Set-level unfolding identity for `symmUnitSquare`. -/
theorem symmUnitSquare_def :
    symmUnitSquare = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 ∧ |x 1| < 1} := rfl

@[simp, grind =]
theorem mem_symmUnitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ symmUnitSquare ↔ |x 0| < 1 ∧ |x 1| < 1 := Iff.rfl

private def negOneVec : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun _ ↦ -1

private def posOneVec : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun _ ↦ 1

private lemma symmUnitSquare_eq_interior_box :
    symmUnitSquare = interior (PaperLib.Analysis.PDE.euclideanBox negOneVec posOneVec) := by
  rw [PaperLib.Analysis.PDE.interior_euclideanBox]
  ext x
  simp only [mem_symmUnitSquare_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, abs_lt]
  rfl

private lemma closedUnitSquare_eq_box :
    {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} =
      PaperLib.Analysis.PDE.euclideanBox negOneVec posOneVec := by
  ext x
  simp only [PaperLib.Analysis.PDE.mem_euclideanBox_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
    abs_le]
  rfl

/-- `symmUnitSquare` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_symmUnitSquare : IsOpen symmUnitSquare := by
  rw [symmUnitSquare_eq_interior_box]
  exact isOpen_interior

/-- The origin `0` belongs to `symmUnitSquare`. -/
theorem mem_symmUnitSquare_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ symmUnitSquare := by
  simp [mem_symmUnitSquare_iff]

/-- `symmUnitSquare` is nonempty. -/
theorem nonempty_symmUnitSquare : symmUnitSquare.Nonempty :=
  ⟨0, mem_symmUnitSquare_zero⟩

/-- `symmUnitSquare` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_symmUnitSquare : Bornology.IsBounded symmUnitSquare := by
  rw [symmUnitSquare_eq_interior_box]
  exact (PaperLib.Analysis.PDE.isCompact_euclideanBox
    negOneVec posOneVec).isBounded.subset interior_subset

/-- The closure of `symmUnitSquare` is the closed square `{x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}`. -/
theorem closure_symmUnitSquare :
    closure symmUnitSquare = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  rw [symmUnitSquare_eq_interior_box, closedUnitSquare_eq_box]
  refine PaperLib.Analysis.PDE.closure_interior_euclideanBox fun i ↦ ?_
  change (-1 : ℝ) < 1
  norm_num

/-- Biquadratic Poisson bubble function `u(x) = (1 - x₀²) * (1 - x₁²)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareBubble (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2)

/-- Function-level unfolding identity for `unitSquareBubble`. -/
theorem unitSquareBubble_def :
    unitSquareBubble = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2) :=
  rfl

@[simp, grind =]
theorem unitSquareBubble_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareBubble x = (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2) := rfl

/-- `unitSquareBubble` is smooth (`ContDiff ℝ k` for every `k : WithTop ℕ∞`) on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_unitSquareBubble {k : WithTop ℕ∞} : ContDiff ℝ k unitSquareBubble := by
  have hc0 : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_const.sub (hc0.pow 2)).mul (contDiff_const.sub (hc1.pow 2))

private lemma differentiableAt_coord_fin2 (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt

private lemma differentiableAt_one_sub_coord_sq (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y j) ^ 2) x := by
  have h : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y j) ^ 2) :=
    contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2)
  exact h.contDiffAt.differentiableAt one_ne_zero

private lemma partialDeriv_coord_fin2 (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x =
      if i = j then 1 else 0 := by
  have h : PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x =
      (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single i 1) :=
    PaperLib.Analysis.PDE.partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) i x
  rw [h]
  change Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j = if i = j then 1 else 0
  simp [Pi.single_apply, eq_comm]

private lemma partialDeriv_one_sub_coord_sq (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y j) ^ 2) x =
      if i = j then -2 * x j else 0 := by
  have hcd := differentiableAt_coord_fin2 j x
  have hsq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2) = fun y ↦ y j * y j := by
    funext y; ring
  have hcd_sq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2) x := by
    rw [hsq]; exact hcd.mul hcd
  rw [PaperLib.Analysis.PDE.partialDeriv_sub i (differentiableAt_const 1) hcd_sq,
    PaperLib.Analysis.PDE.partialDeriv_const, hsq,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul i hcd hcd,
    partialDeriv_coord_fin2 i j x]
  split_ifs <;> ring

/-- Explicit Laplacian formula for `unitSquareBubble`:
`Δ unitSquareBubble x = -2 * ((1 - (x 0) ^ 2) + (1 - (x 1) ^ 2))`. -/
theorem laplacian_unitSquareBubble (x : EuclideanSpace ℝ (Fin 2)) :
    Δ unitSquareBubble x = -2 * ((1 - (x 0) ^ 2) + (1 - (x 1) ^ 2)) := by
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
    (contDiff_unitSquareBubble (k := 2)).contDiffAt, Fin.sum_univ_two]
  have hd0_fn : PaperLib.Analysis.PDE.partialDeriv 0 unitSquareBubble =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 * y 0) * (1 - (y 1) ^ 2) := by
    funext y
    rw [unitSquareBubble_def,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul 0 (differentiableAt_one_sub_coord_sq 0 y)
        (differentiableAt_one_sub_coord_sq 1 y),
      partialDeriv_one_sub_coord_sq 0 0 y, partialDeriv_one_sub_coord_sq 0 1 y]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01]
  have hd1_fn : PaperLib.Analysis.PDE.partialDeriv 1 unitSquareBubble =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - (y 0) ^ 2) * (-2 * y 1) := by
    funext y
    rw [unitSquareBubble_def,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul 1 (differentiableAt_one_sub_coord_sq 0 y)
        (differentiableAt_one_sub_coord_sq 1 y),
      partialDeriv_one_sub_coord_sq 1 0 y, partialDeriv_one_sub_coord_sq 1 1 y]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10]
  have hlin0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0) x :=
    (differentiableAt_const (-2)).mul (differentiableAt_coord_fin2 0 x)
  have hlin1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 1) x :=
    (differentiableAt_const (-2)).mul (differentiableAt_coord_fin2 1 x)
  have hd00 : PaperLib.Analysis.PDE.partialDeriv 0
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0) x = -2 := by
    have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0) = fun z ↦ (-2 : ℝ) • z 0 := rfl
    rw [hsmul, PaperLib.Analysis.PDE.partialDeriv_const_smul 0 (-2)
      (differentiableAt_coord_fin2 0 x),
      partialDeriv_coord_fin2 0 0 x]
    simp
  have hd11 : PaperLib.Analysis.PDE.partialDeriv 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 1) x = -2 := by
    have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 1) = fun z ↦ (-2 : ℝ) • z 1 := rfl
    rw [hsmul, PaperLib.Analysis.PDE.partialDeriv_const_smul 1 (-2)
      (differentiableAt_coord_fin2 1 x),
      partialDeriv_coord_fin2 1 1 x]
    simp
  rw [hd0_fn, hd1_fn,
    PaperLib.Analysis.PDE.partialDeriv_fun_mul 0 hlin0 (differentiableAt_one_sub_coord_sq 1 x),
    PaperLib.Analysis.PDE.partialDeriv_fun_mul 1 (differentiableAt_one_sub_coord_sq 0 x) hlin1,
    hd00, hd11, partialDeriv_one_sub_coord_sq 0 1 x, partialDeriv_one_sub_coord_sq 1 0 x]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, h10, ↓reduceIte]
  ring

/-- Explicit Poisson right-hand side for `unitSquareBubble`:
`-Δ unitSquareBubble x = 2 * ((1 - (x 0) ^ 2) + (1 - (x 1) ^ 2))`. -/
theorem neg_laplacian_unitSquareBubble (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ unitSquareBubble x = 2 * ((1 - (x 0) ^ 2) + (1 - (x 1) ^ 2)) := by
  rw [laplacian_unitSquareBubble]
  ring

/-- `-Δ unitSquareBubble x` is strictly positive at every point `x ∈ symmUnitSquare`. -/
theorem neg_laplacian_unitSquareBubble_pos :
    ∀ x ∈ symmUnitSquare, 0 < -Δ unitSquareBubble x := by
  intro x hx
  rw [mem_symmUnitSquare_iff] at hx
  have h0 : (x 0) ^ 2 < 1 := by nlinarith [abs_lt.mp hx.1]
  have h1 : (x 1) ^ 2 < 1 := by nlinarith [abs_lt.mp hx.2]
  rw [neg_laplacian_unitSquareBubble]
  linarith

/-- `unitSquareBubble` vanishes identically on `frontier symmUnitSquare`. -/
theorem unitSquareBubble_eq_zero_of_mem_frontier :
    ∀ x ∈ frontier symmUnitSquare, unitSquareBubble x = 0 := by
  intro x ⟨hx_cl, hx_not_int⟩
  rw [closure_symmUnitSquare, Set.mem_ofPred_eq] at hx_cl
  rw [isOpen_symmUnitSquare.interior_eq, mem_symmUnitSquare_iff, not_and_or] at hx_not_int
  rw [unitSquareBubble_apply]
  rcases hx_not_int with h0 | h1
  · have habs : |x 0| = 1 := le_antisymm hx_cl.1 (not_lt.mp h0)
    have hsq : (x 0) ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    rw [hsq, sub_self, zero_mul]
  · have habs : |x 1| = 1 := le_antisymm hx_cl.2 (not_lt.mp h1)
    have hsq : (x 1) ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    rw [hsq, sub_self, mul_zero]

/-- `unitSquareBubble` is strictly positive on `symmUnitSquare`, instantiating
`pos_on_of_neg_laplacian_pos` on the concrete 2D square domain. -/
theorem unitSquareBubble_pos_on_symmUnitSquare :
    ∀ x ∈ symmUnitSquare, 0 < unitSquareBubble x :=
  pos_on_of_neg_laplacian_pos isOpen_symmUnitSquare isBounded_symmUnitSquare
    (contDiff_unitSquareBubble (k := 0)).continuous.continuousOn
    (contDiff_unitSquareBubble (k := 2)).contDiffOn
    unitSquareBubble_eq_zero_of_mem_frontier
    neg_laplacian_unitSquareBubble_pos

/-- The supremum `sSup (unitSquareBubble '' closure symmUnitSquare)` equals `1`. -/
theorem sSup_unitSquareBubble_closure :
    sSup (unitSquareBubble '' closure symmUnitSquare) = 1 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure symmUnitSquare :=
    subset_closure mem_symmUnitSquare_zero
  have h0_val : unitSquareBubble 0 = 1 := by simp [unitSquareBubble_apply]
  have hK : IsCompact (closure symmUnitSquare) := isBounded_symmUnitSquare.isCompact_closure
  have hbdd : BddAbove (unitSquareBubble '' closure symmUnitSquare) :=
    (hK.image_of_continuousOn
      (contDiff_unitSquareBubble (k := 0)).continuous.continuousOn).bddAbove
  refine le_antisymm (csSup_le ⟨1, ⟨0, h0_mem, h0_val⟩⟩ ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [closure_symmUnitSquare, Set.mem_ofPred_eq] at hx
    have hsq0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx.1]
    have hsq1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx.2]
    have h0_nn : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
    have h1_nn : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    rw [unitSquareBubble_apply]
    nlinarith
  · rw [← h0_val]
    exact le_csSup hbdd (mem_image_of_mem unitSquareBubble h0_mem)

/-- Because `sSup (unitSquareBubble '' closure symmUnitSquare) = 1`, `normalizedCutoff` of
`unitSquareBubble` on `symmUnitSquare` coincides identically with `unitSquareBubble`. -/
theorem normalizedCutoff_unitSquareBubble_eq :
    normalizedCutoff symmUnitSquare unitSquareBubble = unitSquareBubble := by
  funext x
  rw [normalizedCutoff_apply, sSup_unitSquareBubble_closure, div_one]

/-- `normalizedCutoff symmUnitSquare unitSquareBubble` attains the interior maximum value `1` at
`0 ∈ symmUnitSquare`. -/
theorem normalizedCutoff_unitSquareBubble_zero :
    normalizedCutoff symmUnitSquare unitSquareBubble 0 = 1 := by
  rw [normalizedCutoff_unitSquareBubble_eq, unitSquareBubble_apply]
  simp

/-- Any hard-constrained operator lifted by `normalizedCutoff symmUnitSquare unitSquareBubble`
satisfies the exact Dirichlet boundary condition `g_val` on `frontier symmUnitSquare`. -/
theorem hardConstrainedOp_unitSquareBubble_eq_of_frontier {F G : Type*}
    [AddCommMonoid F] [Module ℝ F]
    {h : G → EuclideanSpace ℝ (Fin 2) → F} (op : G → EuclideanSpace ℝ (Fin 2) → F)
    {g : G} {g_val : EuclideanSpace ℝ (Fin 2) → F}
    (hh : ∀ x ∈ frontier symmUnitSquare, h g x = g_val x) :
    ∀ x ∈ frontier symmUnitSquare,
      hardConstrainedOp h (normalizedCutoff symmUnitSquare unitSquareBubble) op g x = g_val x :=
  hardConstrainedOp_normalizedCutoff_eq_of_frontier op hh unitSquareBubble_eq_zero_of_mem_frontier

end UnitSquareWitness

end

end DeepOperator
