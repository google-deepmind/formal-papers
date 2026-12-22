/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.LinearHigherSchauder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Fourth-Order Global Linear Schauder Regularity (`C^{3,α} → C^{4,α}`) and Bijectivity

This module completes the linear Schauder regularity hierarchy for uniformly elliptic
principal-part linear operators `L_E u = -∑_{i,j} a_{ij} ∂_{ij} u` on a bounded uniformly convex
`C⁵` domain `Ω ⊆ ℝ^{m+1}`:

1. **Section 1**: Full `S₃` symmetry of third Fréchet derivatives, the differentiated PDE identity
   for directional derivatives `q = Du(·)(S.X ·)`, and the linear `LocalCkHolder 1 α` estimate for
   `L_E q` when `u₃ ∈ C^{3,α}`, `a_{ij} ∈ C^{2,α}`, and `L_E u₃ ∈ C^{2,α}`.
2. **Section 2**: Global `C^{2,α} → C^{4,α}` regularity (`exists_c4alpha_of_c2alpha_zero`),
   inhomogeneous-boundary upgrades (`exists_c3alpha_of_c2alpha`, `exists_c4alpha_of_c2alpha`),
   and `C^{4,α} → C^{2,α}` Dirichlet bijectivity (`bijective_principalNonDivZeroCLM4`,
   `existsUnique_principalNonDivCLM4_dirichlet`).
-/

public section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  exists_c3alpha_of_c2alpha_zero exists_directionalDeriv_c2alpha_of_c2alpha_zero
  exists_domainCkHolder_of_shift_derivs)
namespace TauCeti.PDE

open Metric Set Filter Topology
open scoped NNReal

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Third-derivative symmetry and differentiated principal-part PDE -/

section DifferentiatedPDE

/-- Symmetry of the third Fréchet derivative in its first two arguments. -/
theorem fderiv_fderiv_fderiv_swap_fst_snd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {W : Set E} (hW : IsOpen W) (hu : ContDiffOn ℝ 3 u W)
    {x : E} (hx : x ∈ W) (v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w z = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x w v z := by
  have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) W :=
    hu.fderiv_of_isOpen (m := 2) hW (by norm_num)
  have hsymm := ContDiffAt.isSymmSndFDerivAt (hu1.contDiffAt (hW.mem_nhds hx)) (by norm_num)
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x w v := hsymm.eq v w
  exact congrArg (fun T : E →L[ℝ] F ↦ T z) heq

/-- Symmetry of the third Fréchet derivative in its last two arguments. -/
theorem fderiv_fderiv_fderiv_swap_snd_trd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {W : Set E} (hW : IsOpen W) (hu : ContDiffOn ℝ 3 u W)
    {x : E} (hx : x ∈ W) (v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w z = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v z w := by
  have hu2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) W :=
    (hu.fderiv_of_isOpen (m := 2) hW (by norm_num)).fderiv_of_isOpen (m := 1) hW (by norm_num)
  have hD2_diff : HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) x :=
    ((hu2.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  let ev₁ : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F z).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) w)
  let ev₂ : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) z)
  have hev : (fun y ↦ ev₁ (fderiv ℝ (fderiv ℝ u) y)) =ᶠ[𝓝 x]
      (fun y ↦ ev₂ (fderiv ℝ (fderiv ℝ u) y)) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    have hsymm := ContDiffAt.isSymmSndFDerivAt (hu.contDiffAt (hW.mem_nhds hy)) (by norm_num)
    exact hsymm.eq w z
  have hd1 : HasFDerivAt (fun y ↦ ev₁ (fderiv ℝ (fderiv ℝ u) y))
      (ev₁.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) x :=
    ev₁.hasFDerivAt.comp x hD2_diff
  have hd2 : HasFDerivAt (fun y ↦ ev₂ (fderiv ℝ (fderiv ℝ u) y))
      (ev₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) x :=
    ev₂.hasFDerivAt.comp x hD2_diff
  have hfdeq : fderiv ℝ (fun y ↦ ev₁ (fderiv ℝ (fderiv ℝ u) y)) x =
      fderiv ℝ (fun y ↦ ev₂ (fderiv ℝ (fderiv ℝ u) y)) x := hev.fderiv_eq
  rw [hd1.fderiv, hd2.fderiv] at hfdeq
  exact congrArg (fun T : E →L[ℝ] F ↦ T v) hfdeq

/-- Cyclic permutation symmetry of the third Fréchet derivative:
`D³u(x)(v)(w)(z) = D³u(x)(z)(v)(w)`. -/
theorem fderiv_fderiv_fderiv_cycle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {W : Set E} (hW : IsOpen W) (hu : ContDiffOn ℝ 3 u W)
    {x : E} (hx : x ∈ W) (v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w z = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x z v w := by
  calc fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w z
      = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v z w :=
        fderiv_fderiv_fderiv_swap_snd_trd hW hu hx v w z
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x z v w :=
        fderiv_fderiv_fderiv_swap_fst_snd hW hu hx v z w

/-- **Differentiated principal-part PDE identity**: if `u ∈ C³(Ω)`, `X ∈ C²(Ω)`, `a_{ij} ∈ C¹(Ω)`,
`f ∈ C¹(Ω)`, and `-∑_{i,j} a_{ij} ∂_{ij} u = f` on open `Ω`, then the directional derivative
`q(x) = Du(x)(X x)` solves the differentiated linear PDE with all third derivatives of `u`
eliminated by symmetry. -/
theorem differentiated_principal_pde_eq {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω)
    {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {X : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hX : ContDiffOn ℝ 2 X Ω)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ a y i j) Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hpde : ∀ y ∈ Ω, -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a y i j * fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f y)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ fderiv ℝ u y (X y);
    -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a x i j * fderiv ℝ (fderiv ℝ q) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ f x (X x) +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        fderiv ℝ (fun y ↦ a y i j) x (X x) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a x i j * (
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (fderiv ℝ X x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
          (fderiv ℝ X x (EuclideanSpace.single i 1)) +
        fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
  intro q
  have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω :=
    hu.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hu2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hX1 : ContDiffOn ℝ 1 (fderiv ℝ X) Ω :=
    hX.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hq_cd : ContDiffOn ℝ 2 q Ω := hu1.clm_apply hX
  have hq1_cd : ContDiffOn ℝ 1 (fderiv ℝ q) Ω :=
    hq_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hD1u_x : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2u_x : HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) x :=
    ((hu2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hX_x : HasFDerivAt X (fderiv ℝ X x) x :=
    ((hX.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hDX_x : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) x :=
    ((hX1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hDq_x : HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) x) x :=
    ((hq1_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  -- Step 1: Compute `D²q(x)(e_i)(e_j)` via product rule on `y ↦ Dq(y)(e_j)`.
  have hD2q : ∀ i j : Fin (m + 1),
      fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (fderiv ℝ X x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
          (fderiv ℝ X x (EuclideanSpace.single i 1)) +
        fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun i j ↦ by
    let ei : Euc m := EuclideanSpace.single i 1
    let ej : Euc m := EuclideanSpace.single j 1
    let evjR : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
    let evjL : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) ej
    let evjE : (Euc m →L[ℝ] Euc m) →L[ℝ] Euc m := ContinuousLinearMap.apply ℝ (Euc m) ej
    have hev : (fun y ↦ evjR (fderiv ℝ q y)) =ᶠ[𝓝 x]
        (fun y ↦ evjL (fderiv ℝ (fderiv ℝ u) y) (X y) +
          fderiv ℝ u y (evjE (fderiv ℝ X y))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hu1_y : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) y :=
        ((hu1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have hX_y : HasFDerivAt X (fderiv ℝ X y) y :=
        ((hX.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have hq_y := hu1_y.clm_apply hX_y
      change fderiv ℝ q y ej = fderiv ℝ (fderiv ℝ u) y ej (X y) + fderiv ℝ u y (fderiv ℝ X y ej)
      rw [hq_y.fderiv]
      simp [add_comm]
    have hd_lhs : HasFDerivAt (fun y ↦ evjR (fderiv ℝ q y))
        (evjR.comp (fderiv ℝ (fderiv ℝ q) x)) x := evjR.hasFDerivAt.comp x hDq_x
    have hd_t1 : HasFDerivAt (fun y ↦ evjL (fderiv ℝ (fderiv ℝ u) y) (X y))
        ((evjL (fderiv ℝ (fderiv ℝ u) x)).comp (fderiv ℝ X x) +
          (evjL.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)).flip (X x)) x :=
      (evjL.hasFDerivAt.comp x hD2u_x).clm_apply hX_x
    have hd_t2 : HasFDerivAt (fun y ↦ fderiv ℝ u y (evjE (fderiv ℝ X y)))
        ((fderiv ℝ u x).comp (evjE.comp (fderiv ℝ (fderiv ℝ X) x)) +
          (fderiv ℝ (fderiv ℝ u) x).flip (evjE (fderiv ℝ X x))) x :=
      hD1u_x.clm_apply (evjE.hasFDerivAt.comp x hDX_x)
    have hfdeq := hev.fderiv_eq (𝕜 := ℝ)
    rw [hd_lhs.fderiv, (hd_t1.fun_add hd_t2).fderiv] at hfdeq
    have hval := congrArg (fun T : Euc m →L[ℝ] ℝ ↦ T ei) hfdeq
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, evjR, evjL, evjE] at hval
    rw [hval, fderiv_fderiv_fderiv_cycle hΩ hu hx ei ej (X x)]
    ring
  -- Step 2: Differentiate `hpde` at `x` in direction `X x`.
  have hDf : fderiv ℝ f x (X x) =
      -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (fderiv ℝ (fun y ↦ a y i j) x (X x) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        a x i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    have hterm : ∀ i j : Fin (m + 1),
        HasFDerivAt (fun y ↦ a y i j * fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (a x i j • (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
            (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i 1))).comp
              (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) +
            (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
              fderiv ℝ (fun y ↦ a y i j) x) x := fun i j ↦ by
      let ev : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i 1))
      have ha_x : HasFDerivAt (fun y ↦ a y i j) (fderiv ℝ (fun y ↦ a y i j) x) x :=
        (((ha i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      exact ha_x.mul (ev.hasFDerivAt.comp x hD2u_x)
    have hsum : HasFDerivAt
        (fun y ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a y i j * fderiv ℝ (fderiv ℝ u) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (-∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (a x i j • (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
            (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i 1))).comp
              (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) +
            (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
              fderiv ℝ (fun y ↦ a y i j) x)) x :=
      (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).neg
    have hf_x : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hev : (fun y ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a y i j * fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 x] f := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hpde y hy
    have hfeq := hev.fderiv_eq (𝕜 := ℝ)
    rw [hsum.fderiv, hf_x.fderiv] at hfeq
    have hval := congrArg (fun T : Euc m →L[ℝ] ℝ ↦ T (X x)) hfeq.symm
    rw [hval]
    simp only [_root_.neg_apply, _root_.sum_apply,
      _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  -- Step 3: Substitute `hD2q` and `hDf` and simplify algebraically.
  have h1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a x i j * fderiv ℝ (fderiv ℝ q) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a x i j * (
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (fderiv ℝ X x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
          (fderiv ℝ X x (EuclideanSpace.single i 1)) +
        fderiv ℝ u x (fderiv ℝ (fderiv ℝ X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hD2q i j]
    ring
  have h2 : fderiv ℝ f x (X x) =
      -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        fderiv ℝ (fun y ↦ a y i j) x (X x) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [hDf]
    have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (fderiv ℝ (fun y ↦ a y i j) x (X x) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        a x i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          fderiv ℝ (fun y ↦ a y i j) x (X x) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    rw [hsplit]
    ring
  linarith

/-- Linear `LocalCkHolder 1 α` estimate for `L_E q` where `q = Du₃(·)(S.X ·)`,
`u₃ ∈ C^{3,α}(closure Ω)`, `E` is principal-part with `a_{ij} ∈ C^{2,α}(Ω)`, and
`f = L_E u₃ ∈ C^{2,α}(Ω)`. -/
theorem exists_c1alpha_nonDivOpCLM_directionalDeriv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) (M_a : ℝ≥0) :
    ∃ C_diff : ℝ≥0,
      ∀ (E : EllipticCoeffs m α Ω),
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u₃ : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (q : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (B_f K_f : ℝ≥0),
          (∀ x ∈ Ω, q.toAmbientFun x = fderiv ℝ u₃.toAmbientFun x (S.X x)) →
          (∀ x ∈ Ω, -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a x i j * fderiv ℝ (fderiv ℝ u₃.toAmbientFun) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) →
          LocalCkHolder 2 α B_f K_f f Ω →
          LocalCkHolder 1 α (C_diff * (‖u₃‖₊ + B_f + K_f)) (C_diff * (‖u₃‖₊ + B_f + K_f))
            (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E q).toAmbientFun Ω := by
  -- Extract uniform `LocalCkHolder 1 α` bounds for `S.X`, `DX`, `D²X` on `Ω ⊆ ball 0 R`.
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_ball (0 : Euc m)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΩ_sub_ball : Ω ⊆ ball (0 : Euc m) R :=
    hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hX_cd : ContDiffOn ℝ 2 S.X (ball (0 : Euc m) (2 * R)) :=
    (S.contDiff_X.of_le (by norm_num)).contDiffOn
  have hDX_cd : ContDiffOn ℝ 2 (fderiv ℝ S.X) (ball (0 : Euc m) (2 * R)) :=
    ((S.contDiff_X.fderiv_right (m := 3) (by norm_num)).of_le (by norm_num)).contDiffOn
  have hD2X_cd : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ S.X)) (ball (0 : Euc m) (2 * R)) :=
    ((S.contDiff_X.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).contDiffOn
  have hcb_sub : closedBall (0 : Euc m) R ⊆ ball (0 : Euc m) (2 * R) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨BX, KX, hX_ball⟩ := LocalCkHolder.exists_of_contDiffOn_closedBall (α := α)
    isOpen_ball hcb_sub hα1 hX_cd
  obtain ⟨BDX, KDX, hDX_ball⟩ := LocalCkHolder.exists_of_contDiffOn_closedBall (α := α)
    isOpen_ball hcb_sub hα1 hDX_cd
  obtain ⟨BD2X, KD2X, hD2X_ball⟩ := LocalCkHolder.exists_of_contDiffOn_closedBall (α := α)
    isOpen_ball hcb_sub hα1 hD2X_cd
  have hX_loc : LocalCkHolder 1 α BX KX S.X Ω := hX_ball.mono hΩ_sub_ball le_rfl le_rfl
  have hDX_loc : LocalCkHolder 1 α BDX KDX (fderiv ℝ S.X) Ω :=
    hDX_ball.mono hΩ_sub_ball le_rfl le_rfl
  have hD2X_loc : LocalCkHolder 1 α BD2X KD2X (fderiv ℝ (fderiv ℝ S.X)) Ω :=
    hD2X_ball.mono hΩ_sub_ball le_rfl le_rfl
  -- Precompute the unit-scaled `LocalCkHolder 1 α` constant `C_diff`.
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let p_df : ℝ≥0 × ℝ≥0 := bilinBound D 1 1 1 1 BX KX
  let p_daX : ℝ≥0 × ℝ≥0 := bilinBound D 1 1 M_a M_a BX KX
  let p_t2 : ℝ≥0 × ℝ≥0 := bilinBound D 1 1 p_daX.1 p_daX.2 1 1
  let p_t3a : ℝ≥0 × ℝ≥0 := bilinBound D 1 1 1 1 BDX KDX
  let p_t3c : ℝ≥0 × ℝ≥0 := bilinBound D 1 1 1 D BD2X KD2X
  let p_t3sum : ℝ≥0 × ℝ≥0 := (p_t3a.1 + p_t3a.1 + p_t3c.1, p_t3a.2 + p_t3a.2 + p_t3c.2)
  let p_t3 : ℝ≥0 × ℝ≥0 := bilinBound D 1 1 M_a (M_a * D) p_t3sum.1 p_t3sum.2
  let M_dim : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0)
  let B_unit : ℝ≥0 := p_df.1 + M_dim * p_t2.1 + M_dim * p_t3.1
  let K_unit : ℝ≥0 := p_df.2 + M_dim * p_t2.2 + M_dim * p_t3.2
  let C_diff : ℝ≥0 := max B_unit K_unit
  refine ⟨C_diff, fun E hb0 hc0 ha_reg u₃ q f B_f K_f hq_eq hf_pde hf_loc ↦ ?_⟩
  let N : ℝ≥0 := ‖u₃‖₊ + B_f + K_f
  have hLq_eq : EqOn (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E q).toAmbientFun
      (fun x ↦ fderiv ℝ f x (S.X x) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          fderiv ℝ (fun y ↦ E.a y i j) x (S.X x) *
            fderiv ℝ (fderiv ℝ u₃.toAmbientFun) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), E.a x i j * (
          fderiv ℝ (fderiv ℝ u₃.toAmbientFun) x (EuclideanSpace.single i 1)
            (fderiv ℝ S.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ u₃.toAmbientFun) x (EuclideanSpace.single j 1)
            (fderiv ℝ S.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ u₃.toAmbientFun x (fderiv ℝ (fderiv ℝ S.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω := by
    intro x hx
    have hL_x : (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E q).toAmbientFun x =
        -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x i j * fderiv ℝ (fderiv ℝ q.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1 E q hx, hb0 x hx, hc0 x hx]
      simp
    have hq_ev : q.toAmbientFun =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ u₃.toAmbientFun y (S.X y)) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hq_eq y hy
    have hD2q_eq : fderiv ℝ (fderiv ℝ q.toAmbientFun) x =
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u₃.toAmbientFun y (S.X y))) x :=
      hq_ev.fderiv.fderiv_eq
    rw [hL_x, hD2q_eq]
    exact differentiated_principal_pde_eq hΩ.isOpen u₃.contDiffOn
      (S.contDiff_X.of_le (by norm_num)).contDiffOn
      (fun i j ↦ (ha_reg i j).contDiffOn.of_le (by norm_num))
      (hf_loc.contDiffOn.of_le (by norm_num)) hf_pde hx
  -- Unit-scaling split on `N = ‖u₃‖₊ + B_f + K_f`.
  rcases eq_or_ne N 0 with hN0 | hN_ne
  · have hu3_zero : ‖u₃‖₊ = 0 := le_antisymm
      ((le_self_add.trans le_self_add).trans_eq hN0) zero_le
    have hBf_zero : B_f = 0 := le_antisymm
      ((le_add_self.trans le_self_add).trans_eq hN0) zero_le
    have hu3_eq0 : u₃ = 0 := norm_eq_zero.1 (by rw [← coe_nnNorm, hu3_zero, NNReal.coe_zero])
    have hzero_on : EqOn (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E q).toAmbientFun
        (fun _ ↦ (0 : ℝ)) Ω := fun x hx ↦ by
      have hf0 : ∀ y ∈ Ω, f y = 0 := fun y hy ↦ by
        have h := hf_loc.norm_le 0 (Nat.zero_le _) y hy
        rw [norm_iteratedFDeriv_zero, hBf_zero, NNReal.coe_zero] at h
        exact norm_le_zero_iff.1 h
      have hf_ev : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        exact hf0 y hy
      have hu_ev : u₃.toAmbientFun =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        rw [u₃.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
          hu3_eq0, DomainCkHolderSpace.coe_zero]
        rfl
      rw [hLq_eq hx]
      dsimp only
      rw [hf_ev.fderiv_eq, hu_ev.fderiv_eq, hu_ev.fderiv.fderiv_eq]
      simp
    have hconst := (LocalCkHolder.const 1 α (0 : ℝ) Ω).congr hΩ.isOpen hzero_on
    change LocalCkHolder 1 α (C_diff * N) (C_diff * N) _ Ω
    rw [hN0, mul_zero]
    simpa only [nnNorm_zero] using hconst
  · have hN_pos : (0 : ℝ) < (N : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hN_ne)
    let invN : ℝ := (N : ℝ)⁻¹
    have hnn_invN : ‖invN‖₊ = N⁻¹ := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le),
        NNReal.coe_inv]
    have hle1 : ∀ X : ℝ≥0, X ≤ N → ‖invN‖₊ * X ≤ 1 := fun X hX ↦ by
      rw [hnn_invN]
      exact (mul_le_mul_of_nonneg_left hX zero_le).trans (by rw [inv_mul_cancel₀ hN_ne])
    let u' : Euc m → ℝ := fun x ↦ invN • u₃.toAmbientFun x
    let f' : Euc m → ℝ := fun x ↦ invN • f x
    have hu'_loc : LocalCkHolder 3 α 1 1 u' Ω :=
      ((LocalCkHolder.of_domainCkHolder u₃).const_smul hΩ.isOpen invN).mono Subset.rfl
        (hle1 ‖u₃‖₊ (le_self_add.trans le_self_add)) (hle1 ‖u₃‖₊ (le_self_add.trans le_self_add))
    have hf'_loc : LocalCkHolder 2 α 1 1 f' Ω :=
      (hf_loc.const_smul hΩ.isOpen invN).mono Subset.rfl
        (hle1 B_f (le_add_self.trans le_self_add)) (hle1 K_f le_add_self)
    -- Bilinear evaluation CLM `id : (Euc m →L[ℝ] ℝ) →L[ℝ] Euc m →L[ℝ] ℝ` has norm `≤ 1`.
    let evalCLM : (Euc m →L[ℝ] ℝ) →L[ℝ] Euc m →L[ℝ] ℝ :=
      ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
    have heval : ‖evalCLM‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by simp [evalCLM]
    -- Term 1: `Df'(·)(S.X ·) ∈ LocalCkHolder 1 α p_df.1 p_df.2`.
    have hT1 : LocalCkHolder 1 α p_df.1 p_df.2 (fun x ↦ fderiv ℝ f' x (S.X x)) Ω :=
      LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hα1 evalCLM heval
        (hf'_loc.toFDeriv hΩ.isOpen) hX_loc
    -- Common `LocalCkHolder 1 α` pieces for `Du'` and `D²u'`.
    have hD1u' : LocalCkHolder 1 α 1 D (fderiv ℝ u') Ω := by
      simpa only [one_mul] using
        (hu'_loc.toFDeriv hΩ.isOpen).of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1
    have hD2u' : LocalCkHolder 1 α 1 1 (fderiv ℝ (fderiv ℝ u')) Ω :=
      (hu'_loc.toFDeriv hΩ.isOpen).toFDeriv hΩ.isOpen
    have hD2u'_e : ∀ i : Fin (m + 1), LocalCkHolder 1 α 1 1
        (fun x ↦ fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single i 1)) Ω := fun i ↦ by
      let evi : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) :=
        ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i 1)
      have hevi : ‖evi‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
          simpa [evi, PiLp.norm_single] using T.le_opNorm (EuclideanSpace.single i 1)
      exact (hD2u'.comp_clm hΩ.isOpen evi).mono Subset.rfl
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hevi zero_le)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hevi zero_le)
    have hD2u'_ij : ∀ i j : Fin (m + 1), LocalCkHolder 1 α 1 1
        (fun x ↦ fderiv ℝ (fderiv ℝ u') x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦ by
      let evj : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
      have hevj : ‖evj‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
          simpa [evj, PiLp.norm_single] using T.le_opNorm (EuclideanSpace.single j 1)
      exact ((hD2u'_e i).comp_clm hΩ.isOpen evj).mono Subset.rfl
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hevj zero_le)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hevj zero_le)
    have hDX_e : ∀ j : Fin (m + 1), LocalCkHolder 1 α BDX KDX
        (fun x ↦ fderiv ℝ S.X x (EuclideanSpace.single j 1)) Ω := fun j ↦ by
      let evj : (Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
        ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j 1)
      have hevj : ‖evj‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
          simpa [evj, PiLp.norm_single] using T.le_opNorm (EuclideanSpace.single j 1)
      exact (hDX_loc.comp_clm hΩ.isOpen evj).mono Subset.rfl
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hevj zero_le)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hevj zero_le)
    have hD2X_ij : ∀ i j : Fin (m + 1), LocalCkHolder 1 α BD2X KD2X
        (fun x ↦ fderiv ℝ (fderiv ℝ S.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦ by
      let ev : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
        (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j 1)).comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (EuclideanSpace.single i 1))
      have hev : ‖ev‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
          calc ‖T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
              ≤ ‖T (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                (T _).le_opNorm _
            _ ≤ (‖T‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
            _ = 1 * ‖T‖ := by simp [PiLp.norm_single]
      exact (hD2X_loc.comp_clm hΩ.isOpen ev).mono Subset.rfl
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hev zero_le)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hev zero_le)
    -- Term 2: `∑_{i,j} Da_{ij}(·)(S.X ·) * D²u'(·)(e_i, e_j)`.
    have hT2 : LocalCkHolder 1 α (M_dim * p_t2.1) (M_dim * p_t2.2)
        (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          fderiv ℝ (fun y ↦ E.a y i j) x (S.X x) *
            fderiv ℝ (fderiv ℝ u') x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
      have hterm : ∀ i j : Fin (m + 1), LocalCkHolder 1 α p_t2.1 p_t2.2
          (fun x ↦ fderiv ℝ (fun y ↦ E.a y i j) x (S.X x) *
            fderiv ℝ (fderiv ℝ u') x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦
        LocalCkHolder.mul hΩ.isOpen hΩ.convex hΩ.isBounded hα1
          (LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hα1 evalCLM heval
            ((ha_reg i j).toFDeriv hΩ.isOpen) hX_loc)
          (hD2u'_ij i j)
      have hsum := LocalCkHolder.sum Finset.univ hΩ.isOpen fun i _ ↦
        LocalCkHolder.sum Finset.univ hΩ.isOpen fun j _ ↦ hterm i j
      refine hsum.mono Subset.rfl ?_ ?_ <;>
        exact le_of_eq (by simp [M_dim, Finset.sum_const, nsmul_eq_mul, mul_assoc])
    -- Term 3: `∑_{i,j} a_{ij} * (D²u'(e_i, DX e_j) + D²u'(e_j, DX e_i) + Du'(D²X e_i e_j))`.
    have hT3 : LocalCkHolder 1 α (M_dim * p_t3.1) (M_dim * p_t3.2)
        (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), E.a x i j * (
          fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single i 1)
            (fderiv ℝ S.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single j 1)
            (fderiv ℝ S.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ u' x (fderiv ℝ (fderiv ℝ S.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω := by
      have hterm : ∀ i j : Fin (m + 1), LocalCkHolder 1 α p_t3.1 p_t3.2
          (fun x ↦ E.a x i j * (
            fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single i 1)
              (fderiv ℝ S.X x (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single j 1)
              (fderiv ℝ S.X x (EuclideanSpace.single i 1)) +
            fderiv ℝ u' x (fderiv ℝ (fderiv ℝ S.X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω := fun i j ↦ by
        have ha1 : LocalCkHolder 1 α M_a (M_a * D) (fun x ↦ E.a x i j) Ω :=
          (ha_reg i j).of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1
        have hs1 : LocalCkHolder 1 α p_t3a.1 p_t3a.2
            (fun x ↦ fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single i 1)
              (fderiv ℝ S.X x (EuclideanSpace.single j 1))) Ω :=
          LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hα1 evalCLM heval
            (hD2u'_e i) (hDX_e j)
        have hs2 : LocalCkHolder 1 α p_t3a.1 p_t3a.2
            (fun x ↦ fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single j 1)
              (fderiv ℝ S.X x (EuclideanSpace.single i 1))) Ω :=
          LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hα1 evalCLM heval
            (hD2u'_e j) (hDX_e i)
        have hs3 : LocalCkHolder 1 α p_t3c.1 p_t3c.2
            (fun x ↦ fderiv ℝ u' x (fderiv ℝ (fderiv ℝ S.X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) Ω :=
          LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hα1 evalCLM heval
            hD1u' (hD2X_ij i j)
        exact LocalCkHolder.mul hΩ.isOpen hΩ.convex hΩ.isBounded hα1 ha1
          ((hs1.add hΩ.isOpen hs2).add hΩ.isOpen hs3)
      have hsum := LocalCkHolder.sum Finset.univ hΩ.isOpen fun i _ ↦
        LocalCkHolder.sum Finset.univ hΩ.isOpen fun j _ ↦ hterm i j
      refine hsum.mono Subset.rfl ?_ ?_ <;>
        exact le_of_eq (by simp [M_dim, Finset.sum_const, nsmul_eq_mul, mul_assoc])
    -- Combine the three terms and rescale back by `N`.
    have hunit : LocalCkHolder 1 α C_diff C_diff
        (fun x ↦ fderiv ℝ f' x (S.X x) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            fderiv ℝ (fun y ↦ E.a y i j) x (S.X x) *
              fderiv ℝ (fderiv ℝ u') x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), E.a x i j * (
            fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single i 1)
              (fderiv ℝ S.X x (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ u') x (EuclideanSpace.single j 1)
              (fderiv ℝ S.X x (EuclideanSpace.single i 1)) +
            fderiv ℝ u' x (fderiv ℝ (fderiv ℝ S.X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω :=
      ((hT1.add hΩ.isOpen hT2).sub hΩ.isOpen hT3).mono Subset.rfl (le_max_left _ _)
        (le_max_right _ _)
    have hscaled := hunit.const_smul hΩ.isOpen (N : ℝ)
    have hnnN : ‖(N : ℝ)‖₊ = N := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg N.coe_nonneg]
    rw [hnnN, mul_comm N C_diff] at hscaled
    refine hscaled.congr hΩ.isOpen fun x hx ↦ ?_
    rw [hLq_eq hx]
    have hf_d : DifferentiableAt ℝ f x :=
      ((hf_loc.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt
        one_ne_zero
    have hu_d : DifferentiableAt ℝ u₃.toAmbientFun x :=
      ((u₃.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt
        one_ne_zero
    have hDu_d : DifferentiableAt ℝ (fderiv ℝ u₃.toAmbientFun) x :=
      ((u₃.contDiffOn.fderiv_of_isOpen (m := 2) hΩ.isOpen (by norm_num)).contDiffAt
        (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
    have hDf' : fderiv ℝ f' x = invN • fderiv ℝ f x := fderiv_const_smul hf_d invN
    have hDu' : fderiv ℝ u' x = invN • fderiv ℝ u₃.toAmbientFun x := fderiv_const_smul hu_d invN
    have hDu'_ev : fderiv ℝ u' =ᶠ[𝓝 x] (fun y ↦ invN • fderiv ℝ u₃.toAmbientFun y) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      have hu_dy : DifferentiableAt ℝ u₃.toAmbientFun y :=
        ((u₃.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt
          one_ne_zero
      exact fderiv_const_smul hu_dy invN
    have hD2u' : fderiv ℝ (fderiv ℝ u') x = invN • fderiv ℝ (fderiv ℝ u₃.toAmbientFun) x := by
      rw [hDu'_ev.fderiv_eq]
      exact fderiv_const_smul hDu_d invN
    rw [hDf', hDu', hD2u']
    simp only [_root_.smul_apply, smul_eq_mul, invN, mul_add, mul_sub, Finset.mul_sum]
    have hmul_cancel : ∀ r : ℝ, (N : ℝ) * ((N : ℝ)⁻¹ * r) = r := fun r ↦
      mul_inv_cancel_left₀ hN_pos.ne' r
    congr 1
    · congr 1
      · exact (hmul_cancel _).symm
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hN_pos.ne']
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hN_pos.ne']

end DifferentiatedPDE

/-! ## Section 2: Global `C^{4,α}` regularity, inhomogeneous upgrades, and bijectivity -/

section FourthOrderSchauder

/-- General density transfer: `LocalCkHolder k α B K g.toAmbientFun Ω` implies
`‖g‖ ≤ (k + 1) * B + K` in `DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ`. -/
theorem norm_domainCkHolder_le_of_localCkHolder {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α B K : ℝ≥0}
    (g : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ)
    (hg : LocalCkHolder k α B K g.toAmbientFun Ω) :
    ‖g‖ ≤ ((k + 1 : ℕ) : ℝ) * (B : ℝ) + (K : ℝ) := by
  let U : TopologicalSpace.Opens (Euc m) := ⟨Ω, hΩ_open⟩
  have hdense : Dense {z : closure (U : Set (Euc m)) | z.val ∈ (U : Set (Euc m))} :=
    dense_open_in_closure (U : Set (Euc m))
  have hi_le : ∀ i : Fin (k + 1), ‖g.iteratedFDeriv i‖ ≤ (B : ℝ) := fun i ↦ by
    refine BoundedContinuousFunction.norm_le (NNReal.coe_nonneg B) |>.2 fun z ↦ ?_
    let S₀ : Set (closure (U : Set (Euc m))) := {w | ‖g.iteratedFDeriv i w‖ ≤ (B : ℝ)}
    have hcl : IsClosed S₀ :=
      isClosed_le (g.iteratedFDeriv i).continuous.norm continuous_const
    have hsub : {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ⊆ S₀ := by
      intro w hw
      change ‖g.iteratedFDeriv i w‖ ≤ (B : ℝ)
      have hw' : w = ⟨w.val, subset_closure hw⟩ := rfl
      rw [hw', ← DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq g i hw]
      exact hg.norm_le i.val (Nat.le_of_lt_succ i.isLt) w.val hw
    have hmem : z ∈ closure {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} := by
      rw [hdense.closure_eq]; exact mem_univ z
    exact closure_minimal hsub hcl hmem
  have hhol_cl : HolderWith K α (g.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) := by
    refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    let S_cl : Set (closure (U : Set (Euc m)) × closure (U : Set (Euc m))) :=
      {p | dist (g.iteratedFDerivHolder p.1) (g.iteratedFDerivHolder p.2) ≤
        (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)}
    have hS_closed : IsClosed S_cl :=
      isClosed_le
        ((g.iteratedFDerivHolder.continuous.comp continuous_fst).dist
          (g.iteratedFDerivHolder.continuous.comp continuous_snd))
        (continuous_const.mul
          ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr α.coe_nonneg))
    have hS_sub :
        ({w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ×ˢ
          {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))}) ⊆ S_cl := by
      intro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
      change dist (g.iteratedFDerivHolder w₁) (g.iteratedFDerivHolder w₂) ≤
        (K : ℝ) * dist w₁ w₂ ^ (α : ℝ)
      have heq1 : g.iteratedFDerivHolder w₁ = iteratedFDeriv ℝ k g.toAmbientFun w₁.val := by
        have h1 : g.iteratedFDerivHolder w₁ = g.iteratedFDeriv (Fin.last k) w₁ := by
          rw [← g.toBoundedContinuousFunction_iteratedFDerivHolder,
            HolderSpace.toBoundedContinuousFunction_apply]
        have hw1' : w₁ = ⟨w₁.val, subset_closure hw₁⟩ := rfl
        rw [h1, hw1']
        exact (DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq g (Fin.last k) hw₁).symm
      have heq2 : g.iteratedFDerivHolder w₂ = iteratedFDeriv ℝ k g.toAmbientFun w₂.val := by
        have h2 : g.iteratedFDerivHolder w₂ = g.iteratedFDeriv (Fin.last k) w₂ := by
          rw [← g.toBoundedContinuousFunction_iteratedFDerivHolder,
            HolderSpace.toBoundedContinuousFunction_apply]
        have hw2' : w₂ = ⟨w₂.val, subset_closure hw₂⟩ := rfl
        rw [h2, hw2']
        exact (DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq g (Fin.last k) hw₂).symm
      rw [heq1, heq2, Subtype.dist_eq]
      exact hg.holder.dist_le hw₁ hw₂
    have hprod_dense :
        Dense ({w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ×ˢ
          {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))}) := hdense.prod hdense
    have hmem : (x, y) ∈
        closure ({w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ×ˢ
          {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))}) := by
      rw [hprod_dense.closure_eq]; exact mem_univ (x, y)
    have hres : (x, y) ∈ S_cl := closure_minimal hS_sub hS_closed hmem
    exact hres
  have hH_le : (nnHolderNorm α (g.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) : ℝ) ≤
      (K : ℝ) := by
    exact_mod_cast hhol_cl.nnholderNorm_le
  rw [g.norm_eq]
  have hsum_le : ∑ i : Fin (k + 1), ‖g.iteratedFDeriv i‖ ≤ ((k + 1 : ℕ) : ℝ) * (B : ℝ) := by
    calc ∑ i : Fin (k + 1), ‖g.iteratedFDeriv i‖
        ≤ ∑ _i : Fin (k + 1), (B : ℝ) := Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = ((k + 1 : ℕ) : ℝ) * (B : ℝ) := by simp
  linarith

/-- Helper: two elements of `DomainCkHolderSpace` that agree on `Ω` agree on `closure Ω`. -/
private lemma eq_on_closure_of_eq_on_open {m k₁ k₂ : ℕ} {α : ℝ≥0} {Ω : Set (Euc m)}
    (hΩ_open : IsOpen Ω)
    (u : DomainCkHolderSpace k₁ α ⟨Ω, hΩ_open⟩ ℝ)
    (v : DomainCkHolderSpace k₂ α ⟨Ω, hΩ_open⟩ ℝ)
    (h : ∀ x (hx : x ∈ Ω), u ⟨x, subset_closure hx⟩ = v ⟨x, subset_closure hx⟩) :
    ∀ x (hx : x ∈ closure Ω), u ⟨x, hx⟩ = v ⟨x, hx⟩ := by
  have hdense : Dense {z : closure Ω | z.val ∈ Ω} := dense_open_in_closure Ω
  have hu_cont : Continuous (fun z : closure Ω ↦ u z) :=
    (continuousOn_iff_continuous_domRestrict.1 u.continuousOn_closure).congr fun z ↦ by
      rw [domRestrict_apply, u.toAmbientFun_of_mem z.property, DomainCkHolderSpace.toFun_eq_coe]
  have hv_cont : Continuous (fun z : closure Ω ↦ v z) :=
    (continuousOn_iff_continuous_domRestrict.1 v.continuousOn_closure).congr fun z ↦ by
      rw [domRestrict_apply, v.toAmbientFun_of_mem z.property, DomainCkHolderSpace.toFun_eq_coe]
  have hcl : IsClosed {z : closure Ω | u z = v z} := isClosed_eq hu_cont hv_cont
  have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | u z = v z} := fun z hz ↦ by
    change u z = v z
    have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
    rw [hz']
    exact h z.val hz
  intro x hx
  have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
    rw [hdense.closure_eq]; exact mem_univ _
  exact closure_minimal hsub hcl hmem

/-- **Global `C^{2,α} → C^{4,α}` Schauder regularity (zero boundary values)**:
every zero-boundary `C^{2,α}` solution of principal-part `L_E u = f` with `a_{ij} ∈ C^{2,α}` and
`f ∈ C^{2,α}` belongs to `zeroBoundarySubmodule 4 α` with a uniform linear a priori bound. -/
theorem exists_c4alpha_of_c2alpha_zero {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M M_a : ℝ≥0) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (B_f K_f : ℝ≥0),
          LocalCkHolder 2 α B_f K_f
            (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u).toAmbientFun Ω →
          ∃ u₄ : DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
            (∀ x (hx : x ∈ closure Ω), u₄.val ⟨x, hx⟩ = u.val ⟨x, hx⟩) ∧
            ‖u₄.val‖ ≤ C₄ * ((B_f : ℝ) + (K_f : ℝ)) := by
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let M_a1 : ℝ≥0 := max M_a (M_a * D)
  obtain ⟨C₃, hC₃_pos, hC3⟩ :=
    exists_c3alpha_of_c2alpha_zero hΩ hα hα1 (Lam := Lam) hlam M M_a1
  obtain ⟨ι, hfin, S, C_patch, hC_patch_pos, hpatch⟩ :=
    exists_domainCkHolder_of_shift_derivs (k := 2) (by norm_num) le_rfl hΩ hα hα1.le hlam M_a
  choose C_dir hC_dir_pos hDir using fun idx : ι ↦
    exists_directionalDeriv_c2alpha_of_c2alpha_zero hΩ hα hα1 (Lam := Lam) hlam M M_a1 (S idx)
  choose C_diff hDiff using fun idx : ι ↦
    exists_c1alpha_nonDivOpCLM_directionalDeriv hΩ hα hα1.le (S idx) M_a
  let C_diff_max : ℝ≥0 := Finset.univ.sup C_diff
  let C_u3 : ℝ := C₃ * (1 + (D : ℝ))
  let C_q : ℝ := 2 * C₃ * (C_diff_max : ℝ) * (C_u3 + 1)
  let C_q_nn : ℝ≥0 := C_q.toNNReal
  let C₄ : ℝ := C_patch * (2 * C_u3 + 2 * (C_q_nn : ℝ) + 1) + 1
  refine ⟨C₄, by positivity, fun E hElam hELam hEM hb0 hc0 ha_reg u B_f K_f hf ↦ ?_⟩
  let f := nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u
  have ha1 : ∀ i j, LocalCkHolder 1 α M_a1 M_a1 (fun x ↦ E.a x i j) Ω := fun i j ↦
    ((ha_reg i j).of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le).mono Subset.rfl
      (le_max_left _ _) (le_max_right _ _)
  have hf1 : LocalCkHolder 1 α B_f (B_f * D) f.toAmbientFun Ω :=
    hf.of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le
  obtain ⟨u₃, hu3_eq, hu3_norm0⟩ := hC3 E hElam hELam hEM hb0 hc0 ha1 u B_f (B_f * D) hf1
  have hu3_norm : ‖u₃.val‖ ≤ C_u3 * ((B_f : ℝ) + (K_f : ℝ)) := by
    refine hu3_norm0.trans ?_
    dsimp only [C_u3]; push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃_pos.le
    nlinarith [NNReal.coe_nonneg B_f, NNReal.coe_nonneg K_f, NNReal.coe_nonneg D]
  have hu3_amb : ∀ x ∈ Ω, u₃.val.toAmbientFun x = u.val.toAmbientFun x := fun x hx ↦ by
    rw [u₃.val.toAmbientFun_of_mem (subset_closure hx), u.val.toAmbientFun_of_mem
        (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
      hu3_eq x (subset_closure hx)]
  have hu3_ev : ∀ x ∈ Ω, u₃.val.toAmbientFun =ᶠ[𝓝 x] u.val.toAmbientFun := fun x hx ↦ by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact hu3_amb y hy
  have hf_pde3 : ∀ x ∈ Ω, -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      E.a x i j * fderiv ℝ (fderiv ℝ u₃.val.toAmbientFun) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f.toAmbientFun x := by
    intro x hx
    rw [(hu3_ev x hx).fderiv.fderiv_eq, f.toAmbientFun_of_mem (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe]
    dsimp only [f]
    rw [nonDivZeroCLM_apply, nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E u.val hx,
      hb0 x hx, hc0 x hx]
    simp
  -- Upgrade every shift derivative `x ↦ Du₃(x)((S idx).X x)` to `LocalCkHolder 3 α`.
  have hdir : ∀ idx : ι, LocalCkHolder 3 α (C_q_nn * (B_f + K_f)) (C_q_nn * (B_f + K_f))
      (fun x ↦ fderiv ℝ u₃.val.toAmbientFun x ((S idx).X x)) Ω := fun idx ↦ by
    obtain ⟨q, _, hq_eq⟩ := hDir idx E hElam hELam hEM hb0 hc0 ha1 u B_f (B_f * D) hf1
    have hq_amb : ∀ x ∈ Ω, q.val.toAmbientFun x = fderiv ℝ u₃.val.toAmbientFun x ((S idx).X x) := by
      intro x hx
      rw [q.val.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        hq_eq x hx, (hu3_ev x hx).fderiv_eq]
    have hLq0 := hDiff idx E hb0 hc0 ha_reg u₃.val q.val f.toAmbientFun B_f K_f hq_amb hf_pde3 hf
    have hCdiff_le : C_diff idx ≤ C_diff_max := Finset.le_sup (Finset.mem_univ idx)
    have hLq : LocalCkHolder 1 α
        (C_diff_max * (‖u₃.val‖₊ + B_f + K_f)) (C_diff_max * (‖u₃.val‖₊ + B_f + K_f))
        (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E q).toAmbientFun Ω := by
      simpa only [nonDivZeroCLM_apply] using hLq0.mono Subset.rfl
        (mul_le_mul_of_nonneg_right hCdiff_le zero_le)
        (mul_le_mul_of_nonneg_right hCdiff_le zero_le)
    obtain ⟨q₃, hq3_eq, hq3_norm⟩ := hC3 E hElam hELam hEM hb0 hc0 ha1 q _ _ hLq
    have hq3_bound : ‖q₃.val‖ ≤ (C_q_nn : ℝ) * ((B_f : ℝ) + (K_f : ℝ)) := by
      have h1 : ‖q₃.val‖ ≤ C_q * ((B_f : ℝ) + (K_f : ℝ)) := by
        refine hq3_norm.trans ?_
        dsimp only [C_q]; push_cast
        have hmul_nn : 0 ≤ 2 * C₃ * (C_diff_max : ℝ) := by positivity
        nlinarith [hu3_norm, hmul_nn]
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C_q)
        (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))
    have hq3_nn : ‖q₃.val‖₊ ≤ C_q_nn * (B_f + K_f) := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; push_cast; exact hq3_bound
    refine ((LocalCkHolder.of_domainCkHolder q₃.val).mono Subset.rfl hq3_nn hq3_nn).congr
      hΩ.isOpen fun x hx ↦ ?_
    rw [q₃.val.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
      hq3_eq x (subset_closure hx), ← DomainCkHolderSpace.toFun_eq_coe,
      ← q.val.toAmbientFun_of_mem (subset_closure hx), hq_amb x hx]
  -- Apply `exists_domainCkHolder_of_shift_derivs` at `k = 2`.
  have hpde_pos : ∀ x ∈ Ω, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      E.a x i j * fderiv ℝ (fderiv ℝ u₃.val.toAmbientFun) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = -(f.toAmbientFun x) := by
    intro x hx
    linarith [hf_pde3 x hx]
  obtain ⟨v, hv_eq, hv_norm⟩ := hpatch
    (fun x hx ξ ↦ (mul_le_mul_of_nonneg_right hElam (sq_nonneg _)).trans
      (E.elliptic_lower x (subset_closure hx) ξ))
    ha_reg (LocalCkHolder.of_domainCkHolder u₃.val) hf.neg hpde_pos hdir
  have hv_cl : ∀ x (hx : x ∈ closure Ω), v ⟨x, hx⟩ = u.val ⟨x, hx⟩ :=
    eq_on_closure_of_eq_on_open hΩ.isOpen v u.val fun x hx ↦ by
      rw [hv_eq x hx, hu3_amb x hx, u.val.toAmbientFun_of_mem (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe]
  have hv_zero : v ∈ DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro x hx
    rw [hv_cl x (frontier_subset_closure hx)]
    exact (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) x hx
  refine ⟨⟨v, hv_zero⟩, hv_cl, hv_norm.trans ?_⟩
  dsimp only [C₄]; push_cast
  have hBK : 0 ≤ (B_f : ℝ) + (K_f : ℝ) := add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  nlinarith [hu3_norm, hC_patch_pos, NNReal.coe_nonneg C_q_nn]

/-- Auxiliary `LocalCkHolder 2 α` bound for the principal-part operator `u ↦ -∑ a_{ij} ∂_{ij} u`
acting on `DomainCkHolderSpace 4 α`. -/
private lemma exists_localC2Alpha_principalNonDiv4 {m : ℕ}
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) (M_a : ℝ≥0) :
    ∃ C_op : ℝ≥0,
      ∀ (E : EllipticCoeffs m α Ω),
        (∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          LocalCkHolder 2 α (C_op * ‖u‖₊) (C_op * ‖u‖₊)
            (fun x ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let p_mul : ℝ≥0 × ℝ≥0 := bilinBound D 1 2 M_a M_a 1 1
  let M_dim : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0)
  let C_op : ℝ≥0 := max (M_dim * p_mul.1) (M_dim * p_mul.2)
  refine ⟨C_op, fun E ha_reg u ↦ ?_⟩
  rcases eq_or_ne ‖u‖₊ 0 with hN0 | hN_ne
  · have hu0 : u = 0 := norm_eq_zero.1 (by rw [← coe_nnNorm, hN0, NNReal.coe_zero])
    have hzero : EqOn (fun x ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fun _ ↦ (0 : ℝ)) Ω := by
      intro x hx
      have hev : u.toAmbientFun =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        rw [u.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
          hu0, DomainCkHolderSpace.coe_zero]
        rfl
      dsimp only
      rw [hev.fderiv.fderiv_eq]
      simp
    have hconst := (LocalCkHolder.const 2 α (0 : ℝ) Ω).congr hΩ.isOpen hzero
    rw [hN0, mul_zero]
    simpa only [nnNorm_zero] using hconst
  · have hN_pos : (0 : ℝ) < (‖u‖₊ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hN_ne)
    let invN : ℝ := (‖u‖₊ : ℝ)⁻¹
    have hnn_invN : ‖invN‖₊ = ‖u‖₊⁻¹ := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le),
        NNReal.coe_inv]
    let u' : Euc m → ℝ := fun x ↦ invN • u.toAmbientFun x
    have hu' : LocalCkHolder 4 α 1 1 u' Ω := by
      have h := (LocalCkHolder.of_domainCkHolder u).const_smul hΩ.isOpen invN
      rw [hnn_invN, inv_mul_cancel₀ hN_ne] at h
      exact h
    have hD2u' : LocalCkHolder 2 α 1 1 (fderiv ℝ (fderiv ℝ u')) Ω :=
      (hu'.toFDeriv hΩ.isOpen).toFDeriv hΩ.isOpen
    have hterm : ∀ i j : Fin (m + 1), LocalCkHolder 2 α p_mul.1 p_mul.2
        (fun x ↦ E.a x i j * fderiv ℝ (fderiv ℝ u') x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦ by
      let ev : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i 1))
      have hev : ‖ev‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
          calc ‖T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
              ≤ ‖T (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                (T _).le_opNorm _
            _ ≤ (‖T‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
            _ = 1 * ‖T‖ := by simp [PiLp.norm_single]
      have hD2_ij : LocalCkHolder 2 α 1 1
          (fun x ↦ fderiv ℝ (fderiv ℝ u') x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω :=
        (hD2u'.comp_clm hΩ.isOpen ev).mono Subset.rfl
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hev zero_le)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hev zero_le)
      exact LocalCkHolder.mul hΩ.isOpen hΩ.convex hΩ.isBounded hα1 (ha_reg i j) hD2_ij
    have hsum := (LocalCkHolder.sum Finset.univ hΩ.isOpen fun i _ ↦
      LocalCkHolder.sum Finset.univ hΩ.isOpen fun j _ ↦ hterm i j).neg
    have hunit : LocalCkHolder 2 α C_op C_op
        (fun x ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x i j * fderiv ℝ (fderiv ℝ u') x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
      refine hsum.mono Subset.rfl ?_ ?_
      · exact (le_of_eq (by simp [M_dim, Finset.sum_const, nsmul_eq_mul, mul_assoc])).trans
          (le_max_left _ _)
      · exact (le_of_eq (by simp [M_dim, Finset.sum_const, nsmul_eq_mul, mul_assoc])).trans
          (le_max_right _ _)
    have hscaled := hunit.const_smul hΩ.isOpen (‖u‖₊ : ℝ)
    have hnnN : ‖(‖u‖₊ : ℝ)‖₊ = ‖u‖₊ := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg ‖u‖₊.coe_nonneg]
    rw [hnnN, mul_comm ‖u‖₊ C_op] at hscaled
    refine hscaled.congr hΩ.isOpen fun x hx ↦ ?_
    have hDu_d : DifferentiableAt ℝ (fderiv ℝ u.toAmbientFun) x :=
      ((u.contDiffOn.fderiv_of_isOpen (m := 3) hΩ.isOpen (by norm_num)).contDiffAt
        (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
    have hDu'_ev : fderiv ℝ u' =ᶠ[𝓝 x] (fun y ↦ invN • fderiv ℝ u.toAmbientFun y) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      have hu_dy : DifferentiableAt ℝ u.toAmbientFun y :=
        ((u.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt
          one_ne_zero
      exact fderiv_const_smul hu_dy invN
    have hD2u'_eq : fderiv ℝ (fderiv ℝ u') x = invN • fderiv ℝ (fderiv ℝ u.toAmbientFun) x := by
      rw [hDu'_ev.fderiv_eq]
      exact fderiv_const_smul hDu_d invN
    rw [hD2u'_eq]
    simp only [_root_.smul_apply, smul_eq_mul, invN, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hN_pos.ne']

/-- Existence of the bounded principal-part operator `C^{4,α} →L[ℝ] C^{2,α}`. -/
private theorem exists_principalNonDivCLM4 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) :
    ∃ L : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
        DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∀ (u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
        (hx : x ∈ Ω),
        L u ⟨x, subset_closure hx⟩ =
          -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  obtain ⟨C_op, hCop_all⟩ := exists_localC2Alpha_principalNonDiv4 hΩ hα1 M_a
  have hCop := hCop_all E ha_reg
  let raw : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := fun u ↦
    DomainCkHolderSpace.ofContDiffOn hΩ.convex
      (fun x ↦ -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (hCop u).contDiffOn (fun r hr ↦ ⟨_, (hCop u).norm_le r hr⟩) hα (hCop u).holder
  have hraw_mem : ∀ (u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) {x} (hx : x ∈ Ω),
      raw u ⟨x, subset_closure hx⟩ =
        -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun u x hx ↦
    DomainCkHolderSpace.ofContDiffOn_apply_of_mem hΩ.convex _ _ _ hα _ hx
  refine ⟨LinearMap.mkContinuous
    { toFun := raw
      map_add' := fun u v ↦ by
        refine DomainCkHolderSpace.ext_on_open fun x hx ↦ ?_
        simp only [DomainCkHolderSpace.toFun_eq_coe]
        rw [DomainCkHolderSpace.coe_add, Pi.add_apply, hraw_mem (u + v) hx, hraw_mem u hx,
          hraw_mem v hx]
        have hD1_ev : fderiv ℝ (u + v).toAmbientFun =ᶠ[𝓝 x]
            (fun y ↦ fderiv ℝ u.toAmbientFun y + fderiv ℝ v.toAmbientFun y) := by
          filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
          have hu_y : DifferentiableAt ℝ u.toAmbientFun y :=
            ((u.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt
              one_ne_zero
          have hv_y : DifferentiableAt ℝ v.toAmbientFun y :=
            ((v.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt
              one_ne_zero
          have hev_y : (u + v).toAmbientFun =ᶠ[𝓝 y]
              (fun z ↦ u.toAmbientFun z + v.toAmbientFun z) := by
            filter_upwards [hΩ.isOpen.mem_nhds hy] with z hz
            rw [(u + v).toAmbientFun_of_mem (subset_closure hz),
              u.toAmbientFun_of_mem (subset_closure hz), v.toAmbientFun_of_mem (subset_closure hz),
              DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
              DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.coe_add, Pi.add_apply]
          rw [hev_y.fderiv_eq]
          exact fderiv_fun_add hu_y hv_y
        have hDu_x : DifferentiableAt ℝ (fderiv ℝ u.toAmbientFun) x :=
          ((u.contDiffOn.fderiv_of_isOpen (m := 3) hΩ.isOpen (by norm_num)).contDiffAt
            (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
        have hDv_x : DifferentiableAt ℝ (fderiv ℝ v.toAmbientFun) x :=
          ((v.contDiffOn.fderiv_of_isOpen (m := 3) hΩ.isOpen (by norm_num)).contDiffAt
            (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
        rw [hD1_ev.fderiv_eq, fderiv_fun_add hDu_x hDv_x]
        simp only [_root_.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun c u ↦ by
        refine DomainCkHolderSpace.ext_on_open fun x hx ↦ ?_
        simp only [DomainCkHolderSpace.toFun_eq_coe]
        rw [RingHom.id_apply, DomainCkHolderSpace.coe_smul, Pi.smul_apply, hraw_mem (c • u) hx,
          hraw_mem u hx]
        have hD1_ev : fderiv ℝ (c • u).toAmbientFun =ᶠ[𝓝 x]
            (fun y ↦ c • fderiv ℝ u.toAmbientFun y) := by
          filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
          have hu_y : DifferentiableAt ℝ u.toAmbientFun y :=
            ((u.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt
              one_ne_zero
          have hev_y : (c • u).toAmbientFun =ᶠ[𝓝 y] (fun z ↦ c • u.toAmbientFun z) := by
            filter_upwards [hΩ.isOpen.mem_nhds hy] with z hz
            rw [(c • u).toAmbientFun_of_mem (subset_closure hz),
              u.toAmbientFun_of_mem (subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
              DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.coe_smul, Pi.smul_apply]
          rw [hev_y.fderiv_eq]
          exact fderiv_const_smul hu_y c
        have hDu_x : DifferentiableAt ℝ (fderiv ℝ u.toAmbientFun) x :=
          ((u.contDiffOn.fderiv_of_isOpen (m := 3) hΩ.isOpen (by norm_num)).contDiffAt
            (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
        rw [hD1_ev.fderiv_eq, fderiv_fun_const_smul hDu_x c]
        simp only [_root_.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    (4 * (C_op : ℝ)) fun u ↦ by
      have hloc : LocalCkHolder 2 α (C_op * ‖u‖₊) (C_op * ‖u‖₊) (raw u).toAmbientFun Ω :=
        (hCop u).congr hΩ.isOpen fun x hx ↦ by
          rw [(raw u).toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
            hraw_mem u hx]
      have hle := norm_domainCkHolder_le_of_localCkHolder hΩ.isOpen (raw u) hloc
      push_cast at hle
      change ‖raw u‖ ≤ 4 * (C_op : ℝ) * ‖u‖
      linarith,
    fun u x hx ↦ hraw_mem u hx⟩

/-- The principal-part second-order operator `u ↦ -∑_{i,j} a_{ij} ∂_{ij} u` as a bounded linear
map `DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ] DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ`
when `a_{ij} ∈ LocalCkHolder 2 α M_a M_a`. -/
noncomputable def principalNonDivCLM4 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) :
    DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
  (exists_principalNonDivCLM4 hΩ hα hα1 E ha_reg).choose

/-- Pointwise evaluation of `principalNonDivCLM4` on `Ω`. -/
theorem principalNonDivCLM4_apply_mem {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω)
    (u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ Ω) :
    principalNonDivCLM4 hΩ hα hα1 E ha_reg u ⟨x, subset_closure hx⟩ =
      -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  (exists_principalNonDivCLM4 hΩ hα hα1 E ha_reg).choose_spec u hx

private theorem exists_principalNonDivZeroCLM4 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) :
    ∃ L : DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
        DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∀ u, L u = principalNonDivCLM4 hΩ hα hα1 E ha_reg u.val :=
  ⟨(principalNonDivCLM4 hΩ hα hα1 E ha_reg).comp
    (DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ).subtypeL, fun _ ↦ rfl⟩

/-- Restriction of `principalNonDivCLM4` to the closed zero-boundary subspace
`zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ`. -/
noncomputable def principalNonDivZeroCLM4 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) :
    DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
  (exists_principalNonDivZeroCLM4 hΩ hα hα1 E ha_reg).choose

theorem principalNonDivZeroCLM4_apply {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω)
    (u : DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    principalNonDivZeroCLM4 hΩ hα hα1 E ha_reg u =
      principalNonDivCLM4 hΩ hα hα1 E ha_reg u.val :=
  (exists_principalNonDivZeroCLM4 hΩ hα hα1 E ha_reg).choose_spec u

/-- **Global `C^{4,α} → C^{2,α}` Dirichlet bijectivity** for uniformly elliptic principal-part
linear operators with `C^{2,α}` coefficients on a bounded uniformly convex `C⁵` domain. -/
theorem bijective_principalNonDivZeroCLM4 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (hb0 : ∀ x ∈ Ω, E.b x = 0) (hc0 : ∀ x ∈ Ω, E.c x = 0)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) :
    Function.Bijective (principalNonDivZeroCLM4 hΩ hα hα1.le E ha_reg) := by
  have hbij2 := bijective_nonDivZeroCLM hΩ hα hα1 E
  constructor
  · -- Injectivity: reduce to `bijective_nonDivZeroCLM.1` via `inclusionOrderL 2 4`.
    intro u₁ u₂ heq
    let incl24 : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
        DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
      (DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hα1.le).comp
        (DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hα1.le)
    have hincl24 : ∀ (v : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) (z : closure Ω),
        incl24 v z = v z := fun v z ↦ by
      simp only [incl24, ContinuousLinearMap.comp_apply, DomainCkHolderSpace.inclusionOrderL_apply]
    let w₁ : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
      ⟨incl24 u₁.val, by
        rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
        intro x hx
        rw [hincl24]
        exact (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u₁.property) x hx⟩
    let w₂ : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
      ⟨incl24 u₂.val, by
        rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
        intro x hx
        rw [hincl24]
        exact (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u₂.property) x hx⟩
    have hw_eq : nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E w₁ =
        nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E w₂ := by
      refine DomainCkHolderSpace.ext_on_open fun x hx ↦ ?_
      simp only [DomainCkHolderSpace.toFun_eq_coe]
      rw [nonDivZeroCLM_apply, nonDivZeroCLM_apply,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E w₁.val hx,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E w₂.val hx,
        hb0 x hx, hc0 x hx]
      have hev1 : w₁.val.toAmbientFun =ᶠ[𝓝 x] u₁.val.toAmbientFun := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        rw [w₁.val.toAmbientFun_of_mem (subset_closure hy),
          u₁.val.toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact hincl24 u₁.val ⟨y, subset_closure hy⟩
      have hev2 : w₂.val.toAmbientFun =ᶠ[𝓝 x] u₂.val.toAmbientFun := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        rw [w₂.val.toAmbientFun_of_mem (subset_closure hy),
          u₂.val.toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact hincl24 u₂.val ⟨y, subset_closure hy⟩
      rw [hev1.fderiv.fderiv_eq, hev2.fderiv.fderiv_eq]
      simp only [map_zero, zero_mul, add_zero, sub_zero]
      have hval := congrArg (fun g : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ ↦
        g ⟨x, subset_closure hx⟩) heq
      rw [principalNonDivZeroCLM4_apply, principalNonDivZeroCLM4_apply,
        principalNonDivCLM4_apply_mem hΩ hα hα1.le E ha_reg u₁.val hx,
        principalNonDivCLM4_apply_mem hΩ hα hα1.le E ha_reg u₂.val hx] at hval
      exact hval
    have h12 : w₁ = w₂ := hbij2.1 hw_eq
    apply Subtype.ext
    refine DomainCkHolderSpace.ext fun z ↦ ?_
    have hz := congrArg (fun w : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ ↦
      w.val z) h12
    simpa only [w₁, w₂, hincl24] using hz
  · -- Surjectivity: solve in `C^{2,α}` and lift to `C^{4,α}` via `exists_c4alpha_of_c2alpha_zero`.
    intro f
    let incl02 : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
        DomainCkHolderSpace 0 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
      (DomainCkHolderSpace.inclusionOrderL (k := 0) hΩ.isBounded hΩ.convex hα1.le).comp
        (DomainCkHolderSpace.inclusionOrderL (k := 1) hΩ.isBounded hΩ.convex hα1.le)
    have hincl02 : ∀ (g : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) (z : closure Ω),
        incl02 g z = g z := fun g z ↦ by
      simp only [incl02, ContinuousLinearMap.comp_apply, DomainCkHolderSpace.inclusionOrderL_apply]
    obtain ⟨u₂, hu₂⟩ := hbij2.2 (incl02 f)
    obtain ⟨C₄, _, hC4⟩ := exists_c4alpha_of_c2alpha_zero hΩ hα hα1 E.lam_pos (Lam := E.Lam) E.M M_a
    have hf_loc : LocalCkHolder 2 α ‖f‖₊ ‖f‖₊
        (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u₂).toAmbientFun Ω := by
      rw [hu₂]
      refine (LocalCkHolder.of_domainCkHolder f).congr hΩ.isOpen fun x hx ↦ ?_
      rw [(incl02 f).toAmbientFun_of_mem (subset_closure hx),
        f.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        DomainCkHolderSpace.toFun_eq_coe]
      exact hincl02 f ⟨x, subset_closure hx⟩
    obtain ⟨u₄, hu4_eq, _⟩ := hC4 E le_rfl le_rfl le_rfl hb0 hc0 ha_reg u₂ ‖f‖₊ ‖f‖₊ hf_loc
    refine ⟨u₄, DomainCkHolderSpace.ext_on_open fun x hx ↦ ?_⟩
    simp only [DomainCkHolderSpace.toFun_eq_coe]
    rw [principalNonDivZeroCLM4_apply, principalNonDivCLM4_apply_mem hΩ hα hα1.le E ha_reg u₄.val
        hx]
    have hev : u₄.val.toAmbientFun =ᶠ[𝓝 x] u₂.val.toAmbientFun := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [u₄.val.toAmbientFun_of_mem (subset_closure hy),
        u₂.val.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
        DomainCkHolderSpace.toFun_eq_coe, hu4_eq y (subset_closure hy)]
    rw [hev.fderiv.fderiv_eq]
    have hval := congrArg (fun g : DomainCkHolderSpace 0 α ⟨Ω, hΩ.isOpen⟩ ℝ ↦
      g ⟨x, subset_closure hx⟩) hu₂
    rw [nonDivZeroCLM_apply, nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E u₂.val hx,
      hb0 x hx, hc0 x hx, hincl02] at hval
    simpa only [map_zero, zero_mul, add_zero, sub_zero] using hval

/-- **Inhomogeneous global `C^{2,α} → C^{4,α}` regularity**: any `C^{2,α}` solution of
principal-part `L_E u = f` (`a_{ij} ∈ C^{2,α}`, `f ∈ C^{2,α}`) agreeing on `frontier Ω` with
`φ ∈ C^{4,α}` belongs to `DomainCkHolderSpace 4 α` with a uniform linear bound in
`(B_f, K_f, ‖φ‖)`. -/
theorem exists_c4alpha_of_c2alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M M_a : ℝ≥0) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (φ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) (B_f K_f : ℝ≥0),
          (∀ x (hx : x ∈ frontier Ω),
            u ⟨x, frontier_subset_closure hx⟩ = φ ⟨x, frontier_subset_closure hx⟩) →
          LocalCkHolder 2 α B_f K_f
            (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u).toAmbientFun Ω →
          ∃ u₄ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
            (∀ x (hx : x ∈ closure Ω), u₄ ⟨x, hx⟩ = u ⟨x, hx⟩) ∧
            ‖u₄‖ ≤ C₄ * ((B_f : ℝ) + (K_f : ℝ) + ‖φ‖) := by
  obtain ⟨C₀, hC₀_pos, hC4⟩ :=
    exists_c4alpha_of_c2alpha_zero hΩ hα hα1 (Lam := Lam) hlam M M_a
  obtain ⟨C_op, hCop⟩ := exists_localC2Alpha_principalNonDiv4 hΩ hα1.le M_a
  let C₄ : ℝ := C₀ * (2 * (C_op : ℝ) + 1) + 1
  refine ⟨C₄, by positivity, fun E hElam hELam hEM hb0 hc0 ha_reg u φ B_f K_f hbdry hf ↦ ?_⟩
  let incl24 : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    (DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hα1.le).comp
      (DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hα1.le)
  have hincl24 : ∀ (v : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) (z : closure Ω),
      incl24 v z = v z := fun v z ↦ by
    simp only [incl24, ContinuousLinearMap.comp_apply, DomainCkHolderSpace.inclusionOrderL_apply]
  let φ₂ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl24 φ
  have hw_mem : u - φ₂ ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro x hx
    have hsub : (u - φ₂) ⟨x, frontier_subset_closure hx⟩ =
        u ⟨x, frontier_subset_closure hx⟩ - φ₂ ⟨x, frontier_subset_closure hx⟩ := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ φ₂, DomainCkHolderSpace.coe_add,
        DomainCkHolderSpace.coe_smul]
      simp [sub_eq_add_neg]
    rw [hsub, hincl24, hbdry x hx, sub_self]
  let w : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := ⟨u - φ₂, hw_mem⟩
  have hLφ : LocalCkHolder 2 α (C_op * ‖φ‖₊) (C_op * ‖φ‖₊)
      (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E φ₂).toAmbientFun Ω := by
    refine (hCop E ha_reg φ).congr hΩ.isOpen fun x hx ↦ ?_
    rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe,
      nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E φ₂ hx, hb0 x hx, hc0 x hx]
    have hev : φ₂.toAmbientFun =ᶠ[𝓝 x] φ.toAmbientFun := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [φ₂.toAmbientFun_of_mem (subset_closure hy), φ.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact hincl24 φ ⟨y, subset_closure hy⟩
    rw [hev.fderiv.fderiv_eq]
    simp
  have hLw : LocalCkHolder 2 α (B_f + C_op * ‖φ‖₊) (K_f + C_op * ‖φ‖₊)
      (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E w).toAmbientFun Ω := by
    refine (hf.sub hΩ.isOpen hLφ).congr hΩ.isOpen fun x hx ↦ ?_
    rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
      DomainCkHolderSpace.toFun_eq_coe, nonDivZeroCLM_apply]
    change (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E (u - φ₂)) ⟨x, subset_closure hx⟩ = _
    rw [map_sub, sub_eq_add_neg, ← neg_one_smul ℝ (nonDivOpCLM _ _ _ _ E φ₂),
      DomainCkHolderSpace.coe_add, DomainCkHolderSpace.coe_smul]
    simp [sub_eq_add_neg]
  obtain ⟨w₄, hw4_eq, hw4_norm⟩ := hC4 E hElam hELam hEM hb0 hc0 ha_reg w _ _ hLw
  refine ⟨w₄.val + φ, fun x hx ↦ ?_, ?_⟩
  · rw [DomainCkHolderSpace.coe_add, Pi.add_apply, hw4_eq x hx]
    change (u - φ₂) ⟨x, hx⟩ + φ ⟨x, hx⟩ = u ⟨x, hx⟩
    have hsub : (u - φ₂) ⟨x, hx⟩ = u ⟨x, hx⟩ - φ₂ ⟨x, hx⟩ := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ φ₂, DomainCkHolderSpace.coe_add,
        DomainCkHolderSpace.coe_smul]
      simp [sub_eq_add_neg]
    rw [hsub, hincl24, sub_add_cancel]
  · calc ‖w₄.val + φ‖ ≤ ‖w₄.val‖ + ‖φ‖ := norm_add_le _ _
      _ ≤ C₀ * (((B_f + C_op * ‖φ‖₊ : ℝ≥0) : ℝ) + ((K_f + C_op * ‖φ‖₊ : ℝ≥0) : ℝ)) + ‖φ‖ := by
          linarith [hw4_norm]
      _ ≤ C₄ * ((B_f : ℝ) + (K_f : ℝ) + ‖φ‖) := by
          dsimp only [C₄]; push_cast
          have h1 : 0 ≤ C₀ * (2 * (C_op : ℝ)) * ((B_f : ℝ) + (K_f : ℝ)) := by positivity
          have h2 : 0 ≤ C₀ * ‖φ‖ := by positivity
          linarith [NNReal.coe_nonneg B_f, NNReal.coe_nonneg K_f]

/-- **Global `C^{4,α}` inhomogeneous Dirichlet existence and uniqueness**:
for every uniformly elliptic principal-part operator `E` with `C^{2,α}` coefficients,
`f ∈ C^{2,α}(closure Ω)`, and `φ ∈ C^{4,α}(closure Ω)`, there exists a unique
`u ∈ C^{4,α}(closure Ω)` solving `principalNonDivCLM4 E u = f` and agreeing with `φ` on
`frontier Ω`. -/
theorem existsUnique_principalNonDivCLM4_dirichlet {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {M_a : ℝ≥0} (E : EllipticCoeffs m α Ω)
    (hb0 : ∀ x ∈ Ω, E.b x = 0) (hc0 : ∀ x ∈ Ω, E.c x = 0)
    (ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω)
    (f : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
    (φ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    ∃! u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      principalNonDivCLM4 hΩ hα hα1.le E ha_reg u = f ∧
      ∀ x (hx : x ∈ frontier Ω),
        u ⟨x, frontier_subset_closure hx⟩ = φ ⟨x, frontier_subset_closure hx⟩ := by
  have hbij := bijective_principalNonDivZeroCLM4 hΩ hα hα1 E hb0 hc0 ha_reg
  obtain ⟨w, hw⟩ := hbij.2 (f - principalNonDivCLM4 hΩ hα hα1.le E ha_reg φ)
  refine ⟨w.val + φ, ⟨?_, ?_⟩, fun u ⟨hu_eq, hu_bdry⟩ ↦ ?_⟩
  · rw [map_add, ← principalNonDivZeroCLM4_apply, hw, sub_add_cancel]
  · intro x hx
    have hw0 := (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 w.property) x hx
    simp only [DomainCkHolderSpace.coe_add, Pi.add_apply, hw0, zero_add]
  · have hmem : u - φ ∈ DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
      rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
      intro x hx
      have hsub : (u - φ) ⟨x, frontier_subset_closure hx⟩ =
          u ⟨x, frontier_subset_closure hx⟩ - φ ⟨x, frontier_subset_closure hx⟩ := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ φ, DomainCkHolderSpace.coe_add,
          DomainCkHolderSpace.coe_smul]
        simp [sub_eq_add_neg]
      rw [hsub, hu_bdry x hx, sub_self]
    have heq_w :
        (⟨u - φ, hmem⟩ : DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) = w := by
      apply hbij.1
      rw [hw, principalNonDivZeroCLM4_apply, map_sub, hu_eq]
    exact eq_add_of_sub_eq (congrArg Subtype.val heq_w)

end FourthOrderSchauder

end TauCeti.PDE

end
