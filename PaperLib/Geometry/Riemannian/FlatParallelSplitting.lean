/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.Multilinear.SectionalPolarization

/-!
# Flat Parallel Subbundles and Global Parallel Unit Gradients

Foundations (under standard Lean axioms) for smooth parallel tangent subbundles $D \subseteq TM$ on
smooth Riemannian
manifolds $(M, g)$, flatness from vanishing null-Jacobi curvature, and global parallel unit gradient
functions on simply connected manifolds:

1. **Parallel subbundles and flatness from null-Jacobi**: `TauCeti.Manifold.IsParallelSubbundle`,
   its rank, covariant-derivative, curvature-invariance, and Ricci-kernel API, and
   `TauCeti.Manifold.curvatureTensor_eq_zero_of_isParallelSubbundle_of_nullJacobi`, upgrading
   $\langle R(v, w)w, v \rangle = 0$ ($v \in D_x$, $w \in T_x M$) to $R(u, w)v = 0$ on $D$.
2. **Global parallel unit gradient functions**:
   `TauCeti.Manifold.exists_hessian_eq_zero_of_isParallelSubbundle_flat`, building local parallel
   frames via Frobenius integrability, gluing a global parallel unit section on a simply connected
   manifold, and integrating its closed metric-dual 1-form to $\varphi : M \to \mathbb{R}$ with
   $\nabla\varphi \in D$, $\|\nabla\varphi\| = 1$, and $\mathrm{Hess}\,\varphi \equiv 0$.
3. **Domain-authentic Euclidean witnesses**: horizontal coordinate line field
   (`TauCeti.Manifold.isParallelSubbundle_horizLineSubbundle`) vs smooth rotating unit line field
   (`TauCeti.Manifold.not_isParallelSubbundle_rotLineSubbundle`) on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.Manifold.IsParallelSubbundle`, `TauCeti.Manifold.isParallelSubbundle_def`,
  `TauCeti.Manifold.isParallelSubbundle_iff`, `TauCeti.Manifold.IsParallelSubbundle.finrank_eq`,
  `TauCeti.Manifold.IsParallelSubbundle.covariantDerivative_mem`,
  `TauCeti.Manifold.IsParallelSubbundle.curvatureTensor_mem`,
  `TauCeti.Manifold.IsParallelSubbundle.ricciTensor_eq_zero_of_flat`: parallel tangent subbundles
  and their Levi-Civita / curvature / Ricci properties.
- `TauCeti.Manifold.curvatureTensor_eq_zero_of_isParallelSubbundle_of_nullJacobi`: null-Jacobi
  flatness criterion on parallel subbundles.
- `TauCeti.Manifold.exists_hessian_eq_zero_of_isParallelSubbundle_flat`: global unit-gradient
  vanishing-Hessian function along a flat parallel subbundle on a simply connected manifold.
- `TauCeti.Manifold.horizLineSubbundle`, `TauCeti.Manifold.isParallelSubbundle_horizLineSubbundle`,
  `TauCeti.Manifold.rotLineSubbundle`, `TauCeti.Manifold.not_isParallelSubbundle_rotLineSubbundle`:
  positive and negative Euclidean rank-1 subbundle witnesses.

## References

* Valter Borges, *Rigidity of bach-flat gradient schouten solitons*, arXiv:2103.12796 (2021)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Parallel subbundles and flatness from null-Jacobi -/

section ParallelSubbundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A **smooth parallel subbundle** of rank `m` on a smooth Riemannian manifold `(M, g)` is a
family of tangent subspaces `D x ≤ TangentSpace I x` locally spanned by a smooth orthonormal frame
`V : Fin m → Π y : M, TangentSpace I y` whose Levi-Civita covariant derivatives remain in `D`. -/
@[expose]
def IsParallelSubbundle (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (m : ℕ) : Prop :=
  ∀ x : M, ∃ (U : Set M) (V : Fin m → Π y : M, TangentSpace I y),
    IsOpen U ∧ x ∈ U ∧ (∀ i, CMDiff ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle I M)) ∧
      ∀ y ∈ U, Orthonormal ℝ (fun i ↦ V i y) ∧
        Submodule.span ℝ (Set.range (fun i ↦ V i y)) = D y ∧
        ∀ (i : Fin m) (w : TangentSpace I y), leviCivitaConnection I M (V i) y w ∈ D y

/-- Definitional unfolding of `TauCeti.Manifold.IsParallelSubbundle`. -/
theorem isParallelSubbundle_def {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} :
    IsParallelSubbundle I D m =
      ∀ x : M, ∃ (U : Set M) (V : Fin m → Π y : M, TangentSpace I y),
        IsOpen U ∧ x ∈ U ∧ (∀ i, CMDiff ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle I M)) ∧
          ∀ y ∈ U, Orthonormal ℝ (fun i ↦ V i y) ∧
            Submodule.span ℝ (Set.range (fun i ↦ V i y)) = D y ∧
            ∀ (i : Fin m) (w : TangentSpace I y), leviCivitaConnection I M (V i) y w ∈ D y := rfl

/-- Logical characterization of `TauCeti.Manifold.IsParallelSubbundle`. -/
@[simp, grind =]
theorem isParallelSubbundle_iff {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} :
    IsParallelSubbundle I D m ↔
      ∀ x : M, ∃ (U : Set M) (V : Fin m → Π y : M, TangentSpace I y),
        IsOpen U ∧ x ∈ U ∧ (∀ i, CMDiff ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle I M)) ∧
          ∀ y ∈ U, Orthonormal ℝ (fun i ↦ V i y) ∧
            Submodule.span ℝ (Set.range (fun i ↦ V i y)) = D y ∧
            ∀ (i : Fin m) (w : TangentSpace I y), leviCivitaConnection I M (V i) y w ∈ D y :=
  Iff.rfl

/-- Every fiber of a rank-`m` parallel subbundle has dimension `m`. -/
theorem IsParallelSubbundle.finrank_eq {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ}
    (hD : IsParallelSubbundle I D m) (x : M) : Module.finrank ℝ (D x) = m := by
  obtain ⟨U, V, -, hxU, -, hU⟩ := hD x
  obtain ⟨horth, hspan, -⟩ := hU x hxU
  rw [← hspan, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- Any vector field differentiable at `x` and taking values in `D` near `x` has its Levi-Civita
covariant derivative at `x` lying in `D x`. -/
theorem IsParallelSubbundle.covariantDerivative_mem {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {m : ℕ} (hD : IsParallelSubbundle I D m) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hXD : ∀ᶠ y in 𝓝 x, X y ∈ D y) (w : TangentSpace I x) :
    leviCivitaConnection I M X x w ∈ D x := by
  obtain ⟨U, V, hU_open, hxU, hV_sm, hU⟩ := hD x
  let a : Fin m → M → ℝ := fun i y ↦ inner ℝ (V i y) (X y)
  have hVd (i : Fin m) : MDiffAt (fun y ↦ (⟨y, V i y⟩ : TangentBundle I M)) x :=
    (hV_sm i).mdifferentiableAt (by simp)
  have ha_diff (i : Fin m) : MDiffAt (a i) x := by
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact mdifferentiableAt_inner (hVd i) hX
  have hterm_diff (i : Fin m) : MDiffAt (T% (a i • V i)) x := (ha_diff i).smul_section (hVd i)
  have hsum_diff : MDiffAt (T% (∑ i : Fin m, a i • V i)) x := by
    simpa only [Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) fun i _ ↦ hterm_diff i
  have hev : X =ᶠ[𝓝 x] ∑ i : Fin m, a i • V i := by
    filter_upwards [hU_open.mem_nhds hxU, hXD] with y hyU hyD
    obtain ⟨horth, hspan, -⟩ := hU y hyU
    have hmem : X y ∈ Submodule.span ℝ (Set.range (fun i ↦ V i y)) := hspan.symm ▸ hyD
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hci : ∀ i : Fin m, a i y = c i := fun i ↦ by
      simp only [a, ← hc, inner_sum, inner_smul_right]
      have hite : ∀ j : Fin m, ⟪V i y, V j y⟫_ℝ = if i = j then 1 else 0 := fun j ↦ by
        by_cases hij : i = j; · subst hij; simp [horth.1 i]
        · simp [hij, horth.2 hij]
      simp [hite]
    change X y = (∑ i : Fin m, a i • V i) y
    rw [Finset.sum_apply y Finset.univ fun i ↦ a i • V i, ← hc]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • V i y) (hci i).symm
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [hcov.congr_of_eventuallyEq hX hsum_diff Filter.univ_mem hev]
  have hval := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L w)
    (hcov.sum (s := Finset.univ) (τ := fun i ↦ a i • V i)
      (fun i _ ↦ hterm_diff i) (mem_univ x))
  simp only [FunLike.coe_sum, Finset.sum_apply] at hval
  rw [hval]
  refine Submodule.sum_mem (D x) fun i _ ↦ ?_
  have hlw := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L w)
    (hcov.leibniz (hVd i) (ha_diff i))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hlw
  rw [hlw]
  obtain ⟨-, hspan, hpar⟩ := hU x hxU
  exact Submodule.add_mem (D x) (Submodule.smul_mem (D x) _ (hpar i w))
    (Submodule.smul_mem (D x) _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩))

/-- The Riemann curvature operator of a parallel subbundle preserves `D`: if `v ∈ D x`, then
`R(u, w)v ∈ D x` for all `u, w ∈ T_x M`. -/
theorem IsParallelSubbundle.curvatureTensor_mem [T2Space M]
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    (x : M) (u w : TangentSpace I x) {v : TangentSpace I x} (hv : v ∈ D x) :
    (leviCivitaConnection I M).curvatureTensor x u w v ∈ D x := by
  obtain ⟨U, V, hU_open, hxU, hV_sm, hU⟩ := hD x
  rw [← (hU x hxU).2.1, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem (D x) fun i _ ↦ Submodule.smul_mem (D x) _ ?_
  obtain ⟨X, hX_sm, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY_sm, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  rw [← hXx, ← hYx, curvatureTensor_apply _ _ hX_sm hY_sm (hV_sm i), curvatureOperator_apply]
  have hVi_sm' : CMDiff (∞ + 1) fun y ↦ (⟨y, V i y⟩ : TangentBundle I M) := by simpa using hV_sm i
  have hYVi_sm := (leviCivitaConnection I M).contMDiff_apply hY_sm hVi_sm'
  have hXVi_sm := (leviCivitaConnection I M).contMDiff_apply hX_sm hVi_sm'
  have hYVi_mem : ∀ᶠ y in 𝓝 x, leviCivitaConnection I M (V i) y (Y y) ∈ D y :=
    Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ (hU y hy).2.2 i (Y y)
  have hXVi_mem : ∀ᶠ y in 𝓝 x, leviCivitaConnection I M (V i) y (X y) ∈ D y :=
    Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ (hU y hy).2.2 i (X y)
  exact Submodule.sub_mem (D x) (Submodule.sub_mem (D x)
    (hD.covariantDerivative_mem (hYVi_sm.mdifferentiableAt (by simp)) hYVi_mem (X x))
    (hD.covariantDerivative_mem (hXVi_sm.mdifferentiableAt (by simp)) hXVi_mem (Y x)))
    ((hU x hxU).2.2 i (mlieBracket I X Y x))

/-- Any flat parallel subbundle lies in the kernel of the Ricci tensor: if `v ∈ D x`, then
`Ric_x(v, w) = 0` and `Ric_x(w, v) = 0` for every `w ∈ T_x M`. -/
theorem IsParallelSubbundle.ricciTensor_eq_zero_of_flat [T2Space M]
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    (hflat : ∀ (x : M) (u w v : TangentSpace I x), v ∈ D x →
      (leviCivitaConnection I M).curvatureTensor x u w v = 0)
    (x : M) {v : TangentSpace I x} (hv : v ∈ D x) (w : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v w = 0 ∧
      (leviCivitaConnection I M).ricciTensor x w v = 0 := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ := hD.finrank_eq x
  set cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hvw2 : cov.ricciTensor x w v = 0 := by
    rw [cov.ricciTensor_eq_sum_inner x b w v]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hflat x (b i) w v hv, inner_zero_right]
  refine ⟨?_, hvw2⟩
  rw [IsMetricCompatible.ricciTensor_comm cov (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) x v w]
  exact hvw2

/-- **Flatness of a parallel subbundle from vanishing null-Jacobi curvature**:
if `D ⊆ TM` is a parallel subbundle and `⟪R(v, w)w, v⟫ = 0` for all `v ∈ D x` and `w ∈ T_x M`,
then `R(u, w)v = 0` for all `u, w ∈ T_x M` and `v ∈ D x`. -/
theorem curvatureTensor_eq_zero_of_isParallelSubbundle_of_nullJacobi [T2Space M]
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    (hnull : ∀ (x : M) (v : TangentSpace I x), v ∈ D x → ∀ w : TangentSpace I x,
      ⟪(leviCivitaConnection I M).curvatureTensor x v w w, v⟫_ℝ = 0)
    (x : M) (u w v : TangentSpace I x) (hv : v ∈ D x) :
    (leviCivitaConnection I M).curvatureTensor x u w v = 0 := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set cov := leviCivitaConnection I M
  have hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov :=
    isMetricCompatible_leviCivitaConnection I
  have ht : cov.torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have hlast_orth : ∀ (a b z n : TangentSpace I x),
      z ∈ D x → n ∈ (D x)ᗮ → cov.riemannCurvatureTensor x a b z n = 0 := fun a b z n hz hn ↦ by
    rw [riemannCurvatureTensor_apply, real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp hn _ (hD.curvatureTensor_mem x a b hz)
  have hfirst_orth : ∀ (z n a b : TangentSpace I x),
      z ∈ D x → n ∈ (D x)ᗮ → cov.riemannCurvatureTensor x z n a b = 0 :=
    fun z n a b hz hn ↦ by
      rw [IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht x z n a b]
      exact hlast_orth a b z n hz hn
  have hfirst_orth' : ∀ (n z a b : TangentSpace I x),
      n ∈ (D x)ᗮ → z ∈ D x → cov.riemannCurvatureTensor x n z a b = 0 :=
    fun n z a b hn hz ↦ by
      rw [cov.riemannCurvatureTensor_antisymm_first x n z a b, hfirst_orth z n a b hz hn, neg_zero]
  -- Step 2: `(Dᗮ, Dᗮ, D, D)` vanishes by the first Bianchi identity.
  have horth_orth : ∀ (n₁ n₂ z₁ z₂ : TangentSpace I x),
      n₁ ∈ (D x)ᗮ → n₂ ∈ (D x)ᗮ → z₁ ∈ D x → z₂ ∈ D x →
      cov.riemannCurvatureTensor x n₁ n₂ z₁ z₂ = 0 := by
    intro n₁ n₂ z₁ z₂ hn₁ hn₂ hz₁ _
    have hbi := cov.riemannCurvatureTensor_cyclic_eq_zero ht x n₁ n₂ z₁ z₂
    rw [hfirst_orth' n₂ z₁ n₁ z₂ hn₂ hz₁, hfirst_orth z₁ n₁ n₂ z₂ hz₁ hn₁] at hbi
    linarith
  -- Step 3: restriction of `Rm` to `D x` vanishes by curvature polarization from `hnull`.
  have hDD : ∀ (z₁ z₂ z₃ z₄ : TangentSpace I x),
      z₁ ∈ D x → z₂ ∈ D x → z₃ ∈ D x → z₄ ∈ D x →
      cov.riemannCurvatureTensor x z₁ z₂ z₃ z₄ = 0 := by
    let ι : D x →ₗ[ℝ] TangentSpace I x := (D x).subtype
    let R₄ := cov.riemannCurvatureTensor x
    let TD : D x →ₗ[ℝ] D x →ₗ[ℝ] D x →ₗ[ℝ] D x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun a b ↦ LinearMap.mk₂ ℝ
          (fun c d ↦ R₄ (ι a) (ι b) (ι c) (ι d))
          (fun c₁ c₂ d ↦ by simp [R₄, map_add]) (fun r c d ↦ by simp [R₄, map_smul])
          (fun c d₁ d₂ ↦ by simp [R₄, map_add]) (fun r c d ↦ by simp [R₄, map_smul]))
        (fun a₁ a₂ b ↦ by ext c d; simp [R₄, map_add])
        (fun r a b ↦ by ext c d; simp [R₄, map_smul])
        (fun a b₁ b₂ ↦ by ext c d; simp [R₄, map_add])
        (fun r a b ↦ by ext c d; simp [R₄, map_smul])
    have hTD0 : TD = 0 := by
      ext a b c d
      have h24 := LinearMap.twentyFour_nsmul_apply_eq_of_cyclic_eq_zero TD
        (fun a b c d ↦ cov.riemannCurvatureTensor_antisymm_first x a.val b.val c.val d.val)
        (fun a b c d ↦ IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov
          x a.val b.val c.val d.val)
        (fun a b c d ↦ cov.riemannCurvatureTensor_cyclic_eq_zero ht x a.val b.val c.val d.val)
        a b c d
      have hQ : ∀ p q : D x, TD p q q p = 0 := fun p q ↦ by
        change cov.riemannCurvatureTensor x p.val q.val q.val p.val = 0
        rw [riemannCurvatureTensor_apply]
        exact hnull x p.val p.property q.val
      simp only [hQ, sub_self, add_zero, nsmul_eq_mul, Nat.cast_ofNat] at h24
      change TD a b c d = 0
      linarith
    intro z₁ z₂ z₃ z₄ hz₁ hz₂ hz₃ hz₄
    exact congrArg (fun T ↦ T ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ⟨z₃, hz₃⟩ ⟨z₄, hz₄⟩) hTD0
  -- Step 4: decompose `u` and `w` orthogonally into `D x ⊕ (D x)ᗮ`.
  have hinner_D : ∀ z ∈ D x, cov.riemannCurvatureTensor x u w v z = 0 := by
    intro z hz
    set u₁ := (D x).starProjection u
    set u₂ := u - u₁
    set w₁ := (D x).starProjection w
    set w₂ := w - w₁
    have hu₁ : u₁ ∈ D x := Submodule.starProjection_apply_mem (D x) u
    have hu₂ : u₂ ∈ (D x)ᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have hw₁ : w₁ ∈ D x := Submodule.starProjection_apply_mem (D x) w
    have hw₂ : w₂ ∈ (D x)ᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hu_eq : u = u₁ + u₂ := (add_sub_cancel u₁ u).symm
    have hw_eq : w = w₁ + w₂ := (add_sub_cancel w₁ w).symm
    rw [hu_eq, hw_eq]
    simp only [map_add, LinearMap.add_apply]
    rw [hDD u₁ w₁ v z hu₁ hw₁ hv hz, hfirst_orth u₁ w₂ v z hu₁ hw₂,
      hfirst_orth' u₂ w₁ v z hu₂ hw₁, horth_orth u₂ w₂ v z hu₂ hw₂ hv hz]
    ring
  have hRv : cov.curvatureTensor x u w v ∈ D x := hD.curvatureTensor_mem x u w hv
  have hsq : ⟪cov.curvatureTensor x u w v, cov.curvatureTensor x u w v⟫_ℝ = 0 := by
    rw [← riemannCurvatureTensor_apply]
    exact hinner_D (cov.curvatureTensor x u w v) hRv
  exact inner_self_eq_zero.mp hsq

end ParallelSubbundle

/-! ### 2. Global parallel unit gradient function on simply connected manifolds -/

section GlobalParallelGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A smooth section of `D` on an open subset `U` whose Levi-Civita covariant derivative vanishes
on `U`. -/
private structure IsParallelSectionOn
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (S : Π y : M, TangentSpace I y) (U : Set M) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)) U
  mem_subbundle : ∀ y ∈ U, S y ∈ D y
  covariantDerivative_eq_zero :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    ∀ y ∈ U, leviCivitaConnection I M S y = 0

private theorem IsParallelSectionOn.mono {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S : Π y : M, TangentSpace I y} {U U' : Set M}
    (hS : IsParallelSectionOn I D S U) (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsParallelSectionOn I D S U' :=
  ⟨hU', hS.contMDiffOn.mono hsub, fun y hy ↦ hS.mem_subbundle y (hsub hy),
    fun y hy ↦ hS.covariantDerivative_eq_zero y (hsub hy)⟩

private theorem IsParallelSectionOn.add {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S₁ S₂ : Π y : M, TangentSpace I y} {U₁ U₂ : Set M}
    (hS₁ : IsParallelSectionOn I D S₁ U₁) (hS₂ : IsParallelSectionOn I D S₂ U₂) :
    IsParallelSectionOn I D (S₁ + S₂) (U₁ ∩ U₂) := by
  refine ⟨hS₁.isOpen.inter hS₂.isOpen,
    (hS₁.contMDiffOn.mono inter_subset_left).add_section
      (hS₂.contMDiffOn.mono inter_subset_right),
    fun y hy ↦ (D y).add_mem (hS₁.mem_subbundle y hy.1) (hS₂.mem_subbundle y hy.2),
    fun y hy ↦ ?_⟩
  have hd₁ : MDiffAt (fun z ↦ (⟨z, S₁ z⟩ : TangentBundle I M)) y :=
    ((hS₁.contMDiffOn y hy.1).contMDiffAt (hS₁.isOpen.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hd₂ : MDiffAt (fun z ↦ (⟨z, S₂ z⟩ : TangentBundle I M)) y :=
    ((hS₂.contMDiffOn y hy.2).contMDiffAt (hS₂.isOpen.mem_nhds hy.2)).mdifferentiableAt (by simp)
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hd₁ hd₂,
    hS₁.covariantDerivative_eq_zero y hy.1, hS₂.covariantDerivative_eq_zero y hy.2, add_zero]

private theorem IsParallelSectionOn.sub {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S₁ S₂ : Π y : M, TangentSpace I y} {U₁ U₂ : Set M}
    (hS₁ : IsParallelSectionOn I D S₁ U₁) (hS₂ : IsParallelSectionOn I D S₂ U₂) :
    IsParallelSectionOn I D (S₁ - S₂) (U₁ ∩ U₂) := by
  refine ⟨hS₁.isOpen.inter hS₂.isOpen,
    (hS₁.contMDiffOn.mono inter_subset_left).sub_section
      (hS₂.contMDiffOn.mono inter_subset_right),
    fun y hy ↦ (D y).sub_mem (hS₁.mem_subbundle y hy.1) (hS₂.mem_subbundle y hy.2), fun y hy ↦ ?_⟩
  have hd₁ := ((hS₁.contMDiffOn y hy.1).contMDiffAt
    (hS₁.isOpen.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hd₂ := ((hS₂.contMDiffOn y hy.2).contMDiffAt
    (hS₂.isOpen.mem_nhds hy.2)).mdifferentiableAt (by simp)
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.sub hd₁ hd₂,
    hS₁.covariantDerivative_eq_zero y hy.1, hS₂.covariantDerivative_eq_zero y hy.2, sub_zero]

private theorem IsParallelSectionOn.const_smul {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S : Π y : M, TangentSpace I y} {U : Set M}
    (hS : IsParallelSectionOn I D S U) (r : ℝ) :
    IsParallelSectionOn I D (r • S) U := by
  refine ⟨hS.isOpen, (contMDiffOn_const (c := r)).smul_section hS.contMDiffOn,
    fun y hy ↦ (D y).smul_mem r (hS.mem_subbundle y hy), fun y hy ↦ ?_⟩
  have hd := ((hS.contMDiffOn y hy).contMDiffAt (hS.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const r hd,
    hS.covariantDerivative_eq_zero y hy, smul_zero]

private theorem IsParallelSectionOn.linearCombination {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {m : ℕ} {E_f : Fin m → Π y : M, TangentSpace I y} {U : Set M} (hU : IsOpen U)
    (hE : ∀ k, IsParallelSectionOn I D (E_f k) U) (c : Fin m → ℝ) :
    IsParallelSectionOn I D (fun y ↦ ∑ k : Fin m, c k • E_f k y) U := by
  have hsm : ContMDiffOn I I.tangent ∞
      (fun y ↦ (⟨y, ∑ k : Fin m, c k • E_f k y⟩ : TangentBundle I M)) U := by
    have hterm : ∀ k : Fin m, ContMDiffOn I I.tangent ∞
        (fun y ↦ (⟨y, c k • E_f k y⟩ : TangentBundle I M)) U :=
      fun k ↦ ((hE k).const_smul (c k)).contMDiffOn
    simpa only [Finset.sum_apply] using ContMDiffOn.sum_section (s := Finset.univ) fun k _ ↦ hterm k
  refine ⟨hU, hsm, fun y hy ↦ Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ ((hE k).mem_subbundle y hy), fun y hy ↦ ?_⟩
  have htd : ∀ k : Fin m, MDiffAt (T% (c k • E_f k)) y := fun k ↦
    ((((hE k).const_smul (c k)).contMDiffOn y hy).contMDiffAt
      (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcongr : (fun z ↦ ∑ k : Fin m, c k • E_f k z) = ∑ k : Fin m, c k • E_f k :=
    funext fun z ↦ (Finset.sum_apply z Finset.univ fun k ↦ c k • E_f k).symm
  rw [hcongr, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.sum (s := Finset.univ)
    (τ := fun k ↦ c k • E_f k) (fun k _ ↦ htd k) (mem_univ y)]
  exact Finset.sum_eq_zero fun k _ ↦ ((hE k).const_smul (c k)).covariantDerivative_eq_zero y hy

/-- The inner product of two local parallel sections has vanishing manifold differential. -/
private theorem IsParallelSectionOn.mfderiv_inner_eq_zero
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S₁ S₂ : Π y : M, TangentSpace I y} {U : Set M}
    (hS₁ : IsParallelSectionOn I D S₁ U) (hS₂ : IsParallelSectionOn I D S₂ U) :
    MDifferentiableOn I 𝓘(ℝ) (fun y ↦ ⟪S₁ y, S₂ y⟫_ℝ) U ∧
      ∀ y ∈ U, mfderiv I 𝓘(ℝ) (fun z ↦ ⟪S₁ z, S₂ z⟫_ℝ) y = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcont : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ ⟪S₁ y, S₂ y⟫_ℝ) U :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hS₁.contMDiffOn hS₂.contMDiffOn
  refine ⟨hcont.mdifferentiableOn (by simp), fun y hy ↦ ?_⟩
  ext w
  have hd₁ := ((hS₁.contMDiffOn y hy).contMDiffAt (hS₁.isOpen.mem_nhds hy)).mdifferentiableAt
    (by simp)
  have hd₂ := ((hS₂.contMDiffOn y hy).contMDiffAt (hS₂.isOpen.mem_nhds hy)).mdifferentiableAt
    (by simp)
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E w) hd₁ hd₂
  dsimp only at hm
  rw [FiberBundle.extend_apply_self, hS₁.covariantDerivative_eq_zero y hy,
    hS₂.covariantDerivative_eq_zero y hy] at hm
  simp only [zero_apply, inner_zero_left, inner_zero_right, add_zero,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at hm ⊢
  exact hm

/-- Two local parallel sections of `D` agree on an open subset of their overlap. -/
private theorem IsParallelSectionOn.isOpen_setOf_eq {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S₁ S₂ : Π y : M, TangentSpace I y} {U₁ U₂ : Set M}
    (hS₁ : IsParallelSectionOn I D S₁ U₁) (hS₂ : IsParallelSectionOn I D S₂ U₂) :
    IsOpen {y | y ∈ U₁ ∧ y ∈ U₂ ∧ S₁ y = S₂ y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hy₁, hy₂, hyeq⟩
  have hsub := hS₁.sub hS₂
  obtain ⟨hdiff, hzero⟩ := hsub.mfderiv_inner_eq_zero hsub
  filter_upwards [hdiff.eventuallyEq_const_of_mfderiv_eq_zero hsub.isOpen hzero ⟨hy₁, hy₂⟩,
    hsub.isOpen.mem_nhds ⟨hy₁, hy₂⟩] with z hz hzU
  have hzy : ⟪(S₁ - S₂) z, (S₁ - S₂) z⟫_ℝ = 0 := by simpa [Pi.sub_apply, hyeq] using hz
  exact ⟨hzU.1, hzU.2, sub_eq_zero.mp (inner_self_eq_zero.mp hzy)⟩

/-- **Local flat parallel frame existence**: near any point `x₀ : M`, a flat parallel subbundle
`D` admits a smooth local orthonormal frame on an open connected neighborhood `U₀` of `x₀` whose
Levi-Civita covariant derivatives vanish identically on `U₀`. -/
private theorem exists_local_parallel_orthonormal_frame [I.Boundaryless] [T2Space M]
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ}
    (hD : IsParallelSubbundle I D m)
    (hflat : ∀ (x : M) (u w v : TangentSpace I x), v ∈ D x →
      (leviCivitaConnection I M).curvatureTensor x u w v = 0)
    (x₀ : M) :
    ∃ (U₀ : Set M) (E_frame : Fin m → Π y : M, TangentSpace I y),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ (∀ k, IsParallelSectionOn I D (E_frame k) U₀) ∧
        ∀ y ∈ U₀, Orthonormal ℝ (fun k ↦ E_frame k y) ∧
          Submodule.span ℝ (Set.range (fun k ↦ E_frame k y)) = D y := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, V, hU_open, hx₀U, hV_sm, hU⟩ := hD x₀
  set φc := extChartAt I x₀
  set z₀ : E := φc x₀
  let htarget_open : IsOpen φc.target := isOpen_extChartAt_target x₀
  set W : Set E := φc.target ∩ φc.symm ⁻¹' U
  have hW_open : IsOpen W :=
    continuousOn_extChartAt_symm x₀ |>.isOpen_inter_preimage htarget_open hU_open
  have hz₀W : z₀ ∈ W := ⟨mem_extChartAt_target x₀, by simp [z₀, φc, hx₀U]⟩
  let ω_conn : Fin m → Fin m → Π y : M, TangentSpace I y →L[ℝ] ℝ := fun j i y ↦
    (innerSL ℝ (V i y)).comp (leviCivitaConnection I M (V j) y)
  have hV_exp : ∀ y ∈ U, ∀ (j : Fin m) (w : TangentSpace I y),
      leviCivitaConnection I M (V j) y w = ∑ i : Fin m, ω_conn j i y w • V i y := by
    intro y hyU j w
    obtain ⟨horth, hspan, hpar⟩ := hU y hyU
    have hmem : leviCivitaConnection I M (V j) y w ∈
        Submodule.span ℝ (Set.range (fun i ↦ V i y)) := hspan.symm ▸ hpar j w
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hite : ∀ k : Fin m, ⟪V i y, V k y⟫_ℝ = if i = k then 1 else 0 := fun k ↦ by
      by_cases hik : i = k; · subst hik; simp [horth.1 i]
      · simp [hik, horth.2 hik]
    simp [ω_conn, ← hc, hite]
  set tr := trivializationAt E (TangentSpace I) x₀
  let Ω : Fin m → Fin m → E → (E →L[ℝ] ℝ) := fun j i z ↦
    (ω_conn j i (φc.symm z)).comp (tr.symmL ℝ (φc.symm z))
  have hΩ_smooth : ∀ j i : Fin m, ContDiffOn ℝ ∞ (Ω j i) φc.target := by
    intro j i
    have hVj' : CMDiff (∞ + 1) fun y ↦ (⟨y, V j y⟩ : TangentBundle I M) := by simpa using hV_sm j
    have hcovV : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (leviCivitaConnection I M (V j) y)) :=
      contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hVj'.contMDiffOn)
    refine contDiffOn_clm_apply.mpr fun u ↦ ?_
    have hEu := TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := tr) (n := ∞) u
    have hcov_u := (hcovV.contMDiffOn.mono (subset_univ _)).clm_bundle_apply hEu
    have hinner_u := ContMDiffOn.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) ((hV_sm i).contMDiffOn.mono (subset_univ _))
      hcov_u
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (fun z ↦ ⟪V i (φc.symm z), leviCivitaConnection I M (V j) (φc.symm z)
          (tr.symm (φc.symm z) u)⟫_ℝ) φc.target :=
      hinner_u.comp (contMDiffOn_extChartAt_symm x₀) fun z hz ↦ by
        simpa [tr, φc] using φc.map_target hz
    refine hcomp.contDiffOn.congr fun z hz ↦ ?_
    have hzb : φc.symm z ∈ tr.baseSet := by simpa [tr, φc] using φc.map_target hz
    simp only [Ω, ω_conn, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Bundle.Trivialization.symmL_apply _ hzb]
  let eLift : ULift.{0} ℝ ≃L[ℝ] ℝ := (LinearIsometryEquiv.ulift ℝ ℝ).toContinuousLinearEquiv
  let F_field : E × (Fin m → ULift ℝ) → (E →L[ℝ] (Fin m → ULift ℝ)) := fun p ↦
    ContinuousLinearMap.pi fun i ↦
      eLift.symm.toContinuousLinearMap.comp (- ∑ j : Fin m, (eLift (p.2 j)) • Ω j i p.1)
  have hF_apply : ∀ (z : E) (c : Fin m → ULift ℝ) (u : E) (i : Fin m),
      eLift (F_field (z, c) u i) = - ∑ j : Fin m, eLift (c j) * Ω j i z u :=
    fun z c u i ↦ by simp [F_field, eLift]
  have hF_smooth : ContDiffOn ℝ ∞ F_field (W ×ˢ univ) := by
    refine contDiffOn_clm_apply.mpr fun u ↦ contDiffOn_pi.mpr fun i ↦ ?_
    have hscalar : ContDiffOn ℝ ∞
        (fun p : E × (Fin m → ULift ℝ) ↦ - ∑ j : Fin m, eLift (p.2 j) * Ω j i p.1 u)
        (W ×ˢ univ) := ContDiffOn.neg <| ContDiffOn.sum fun j _ ↦
      ((eLift.contDiff.comp
        ((contDiff_apply ℝ (fun _ : Fin m ↦ ULift ℝ) j).comp contDiff_snd)).contDiffOn).mul
      ((((hΩ_smooth j i).mono inter_subset_left).comp contDiffOn_fst
        fun p (hp : p ∈ W ×ˢ univ) ↦ hp.1).clm_apply contDiffOn_const)
    exact (eLift.symm.contDiff.contDiffOn.comp hscalar (mapsTo_univ _ _)).congr
      fun p _ ↦ by ext; simp [F_field, eLift]
  have hcov_formula : ∀ {c : E → (Fin m → ULift ℝ)} {z : E}, z ∈ W → DifferentiableAt ℝ c z →
      ∀ u : E,
        leviCivitaConnection I M (fun y ↦ ∑ i : Fin m, eLift (c (φc y) i) • V i y)
          (φc.symm z) (tr.symm (φc.symm z) u) =
          ∑ i : Fin m,
            (eLift (fderiv ℝ c z u i) - eLift (F_field (z, c z) u i)) • V i (φc.symm z) := by
    intro c z hzW hc_diff u
    set y := φc.symm z
    have hy_src : y ∈ φc.source := φc.map_target hzW.1
    have hyU : y ∈ U := hzW.2
    have hφy : φc y = z := φc.right_inv hzW.1
    have hyb : y ∈ tr.baseSet := by simpa [tr, φc] using hy_src
    have hc_down_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun z' ↦ eLift (c z' i)) z := fun i ↦
      eLift.differentiableAt.comp z ((differentiableAt_pi.mp hc_diff) i)
    have hci_diff : ∀ i : Fin m, MDiffAt (fun y' ↦ eLift (c (φc y') i)) y := fun i ↦
      (show DifferentiableAt ℝ (fun z' ↦ eLift (c z' i)) (φc y) by rw [hφy]; exact hc_down_diff i)
        |>.mdifferentiableAt.comp y (mdifferentiableAt_extChartAt (by simpa [φc] using hy_src))
    have hVd : ∀ i : Fin m, MDiffAt (fun y' ↦ (⟨y', V i y'⟩ : TangentBundle I M)) y :=
      fun i ↦ (hV_sm i).mdifferentiableAt (by simp)
    have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
    have hcongr : (fun y' ↦ ∑ i : Fin m, eLift (c (φc y') i) • V i y') =
        (∑ i : Fin m, (fun y' ↦ eLift (c (φc y') i)) • V i) :=
      funext fun y' ↦
        (Finset.sum_apply y' Finset.univ fun i ↦ (fun y'' ↦ eLift (c (φc y'') i)) • V i).symm
    rw [hcongr]
    have hval := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L (tr.symm y u)) <|
      hcov.sum (s := Finset.univ)
        (τ := fun i ↦ (fun y' ↦ eLift (c (φc y') i)) • V i)
        (fun i _ ↦ (hci_diff i).smul_section (hVd i)) (mem_univ y)
    simp only [FunLike.coe_sum, Finset.sum_apply] at hval
    rw [hval]
    have hleib : ∀ j : Fin m,
        leviCivitaConnection I M ((fun y' ↦ eLift (c (φc y') j)) • V j) y (tr.symm y u) =
          eLift (fderiv ℝ c z u j) • V j y +
            ∑ i : Fin m, (eLift (c z j) * Ω j i z u) • V i y := by
      intro j
      have hl := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L (tr.symm y u))
        (hcov.leibniz (hVd j) (hci_diff j))
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hl
      rw [hl, hφy, hV_exp y hyU j (tr.symm y u), Finset.smul_sum]
      have hdf : mvfderiv I (fun y' ↦ eLift (c (φc y') j)) y (tr.symm y u) =
          eLift (fderiv ℝ c z u j) := by
        have hloc : ((fun y' ↦ eLift (c (φc y') j)) ∘ φc.symm) =ᶠ[𝓝 (φc y)]
            (fun z' ↦ eLift (c z' j)) := by
          rw [hφy]
          filter_upwards [htarget_open.mem_nhds hzW.1] with z' hz' using by simp [φc.right_inv hz']
        have hcd := DifferentiableAt.congr_of_eventuallyEq
          (by rw [hφy]; exact hc_down_diff j) hloc
        have htr_u : mfderiv I 𝓘(ℝ, E) φc y (tr.symm y u) = u := by
          rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [φc] using hy_src),
            ← tr.symmL_apply (R := ℝ) hyb u]
          exact tr.continuousLinearMapAt_symmL hyb u
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
          TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy_src hcd]
        refine ((ContinuousLinearMap.comp_apply _ _ _).trans (congrArg _ htr_u)).trans ?_
        rw [hloc.fderiv_eq, hφy]
        have hfd_down : HasFDerivAt (fun z' ↦ eLift (c z' j))
            (eLift.toContinuousLinearMap.comp
              ((ContinuousLinearMap.proj j).comp (fderiv ℝ c z))) z :=
          eLift.hasFDerivAt.comp z
            ((differentiableAt_pi.mp hc_diff j).hasFDerivAt.congr_fderiv
              (by rw [fderiv_pi (differentiableAt_pi.mp hc_diff)]; rfl))
        rw [hfd_down.fderiv]
        rfl
      rw [hdf, add_comm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_smul]
      simp only [Ω, ContinuousLinearMap.comp_apply, Bundle.Trivialization.symmL_apply _ hyb, y]
    simp_rw [hleib]
    rw [Finset.sum_add_distrib,
      Finset.sum_comm (f := fun j i ↦ (eLift (c z j) * Ω j i z u) • V i y),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hF_apply, sub_neg_eq_add, add_smul, Finset.sum_smul]
  have hint_W : ∀ z ∈ W, ∀ c₀ : Fin m → ULift ℝ, IsFrobeniusIntegrableAt F_field (z, c₀) := by
    intro z hzW c₀
    rw [isFrobeniusIntegrableAt_iff]
    intro u w
    set y := φc.symm z
    have hy_src : y ∈ φc.source := φc.map_target hzW.1
    have hyU : y ∈ U := hzW.2
    have hφy : φc y = z := φc.right_inv hzW.1
    have hyb : y ∈ tr.baseSet := by simpa [tr, φc] using hy_src
    obtain ⟨_, hspan_y, -⟩ := hU y hyU
    let L₀ : E →L[ℝ] (Fin m → ULift ℝ) := F_field (z, c₀)
    let c_test : E → (Fin m → ULift ℝ) := fun z' ↦ c₀ + L₀ (z' - z)
    have hc_smooth : ContDiff ℝ ∞ c_test :=
      contDiff_const.add (L₀.contDiff.comp (contDiff_id.sub contDiff_const))
    have hcz : c_test z = c₀ := by simp [c_test]
    have hDc : ∀ z' : E, HasFDerivAt c_test L₀ z' := fun z' ↦ by
      refine hasFDerivAt_pi.mpr fun j ↦ ?_
      change HasFDerivAt (fun x ↦ c₀ j + ((ContinuousLinearMap.proj j).comp L₀) (x - z))
        ((ContinuousLinearMap.proj j).comp L₀) z'
      exact (((ContinuousLinearMap.proj j).comp L₀).hasFDerivAt.comp z'
        ((hasFDerivAt_id z').sub_const z)).const_add (c₀ j)
    have hF_diff : DifferentiableAt ℝ F_field (z, c₀) :=
      ((hF_smooth.contDiffAt ((hW_open.prod isOpen_univ).mem_nhds ⟨hzW, trivial⟩)).differentiableAt
        (by simp))
    have hchain : ∀ a b : E,
        fderiv ℝ F_field (z, c₀) (a, F_field (z, c₀) a) b =
          fderiv ℝ (fun z' ↦ F_field (z', c_test z') b) z a := fun a b ↦ by
      have hFz : HasFDerivAt F_field (fderiv ℝ F_field (z, c₀)) (z, c_test z) := by
        rw [hcz]; exact hF_diff.hasFDerivAt
      have hcomp := (hFz.comp z ((hasFDerivAt_id z).prodMk (hDc z))).clm_apply
        (hasFDerivAt_const b z)
      simpa [L₀] using (DFunLike.congr_fun hcomp.fderiv a).symm
    rw [hchain u w, hchain w u]
    refine funext fun i ↦ eLift.injective ?_
    have hd_b : ∀ b : E, DifferentiableAt ℝ (fun z' ↦ F_field (z', c_test z') b) z := fun b ↦
      (((hF_smooth.comp (contDiffOn_id.prodMk hc_smooth.contDiffOn)
        fun z' hz' ↦ ⟨hz', trivial⟩).clm_apply contDiffOn_const).contDiffAt
          (hW_open.mem_nhds hzW)).differentiableAt (by simp)
    rw [fderiv_pi (differentiableAt_pi.mp (hd_b w)), fderiv_pi (differentiableAt_pi.mp (hd_b u))]
    simp only [ContinuousLinearMap.pi_apply]
    have hdown_deriv : ∀ b a : E,
        eLift (fderiv ℝ (fun z' ↦ F_field (z', c_test z') b i) z a) =
          fderiv ℝ (fun z' ↦ eLift (F_field (z', c_test z') b i)) z a := fun b a ↦
      (DFunLike.congr_fun (eLift.hasFDerivAt.comp z
        (differentiableAt_pi.mp (hd_b b) i).hasFDerivAt).fderiv a).symm
    rw [hdown_deriv w u, hdown_deriv u w]
    let X_test : Π y' : M, TangentSpace I y' := fun y' ↦
      ∑ k : Fin m, eLift (c_test (φc y') k) • V k y'
    have hX_on : ContMDiffOn I I.tangent ∞
        (fun y' ↦ (⟨y', X_test y'⟩ : TangentBundle I M)) φc.source := by
      have hsum_on : ∀ k : Fin m, ContMDiffOn I I.tangent ∞
          (fun y' ↦ (⟨y', eLift (c_test (φc y') k) • V k y'⟩ : TangentBundle I M)) φc.source := by
        intro k
        have hc_k : ContDiffOn ℝ ∞ (fun z' ↦ eLift (c_test z' k)) univ :=
          (eLift.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin m ↦ ULift ℝ) k).comp
            hc_smooth)).contDiffOn
        have hsc : ContMDiffOn I 𝓘(ℝ) ∞ (fun y' ↦ eLift (c_test (φc y') k)) φc.source :=
          hc_k.contMDiffOn.comp ((contMDiffOn_extChartAt (I := I) (x := x₀)).mono
            fun y' hy' ↦ by simpa [φc] using hy') (mapsTo_univ _ _)
        exact hsc.smul_section ((hV_sm k).contMDiffOn)
      simpa only [X_test, Finset.sum_apply] using
        ContMDiffOn.sum_section (s := Finset.univ) fun k _ ↦ hsum_on k
    have hEu : ∀ a : E, CMDiff[tr.baseSet] ∞ (T% (fun y' ↦ tr.symm y' a)) :=
      fun a ↦ TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := tr) (n := ∞) a
    have hbase_eq : tr.baseSet = φc.source := by ext y'; simp [tr, φc]
    have hX_memD : X_test y ∈ D y := by
      rw [← hspan_y]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hR0 : (leviCivitaConnection I M).curvatureTensor y (tr.symm y u) (tr.symm y w)
        (X_test y) = 0 := hflat y _ _ _ hX_memD
    have hR_op := (leviCivitaConnection I M).curvatureTensor_apply_of_contMDiffOn y tr.open_baseSet
      hyb (hEu u) (hEu w) (hbase_eq ▸ hX_on)
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    rw [hR_op, curvatureOperator_apply, mlieBracket_symm_trivializationAt x₀ hy_src u w,
      map_zero, sub_zero] at hR0
    have hcovX_zero : leviCivitaConnection I M X_test y = 0 := by
      have hcov_basis : ∀ a : E, leviCivitaConnection I M X_test y (tr.symm y a) = 0 := fun a ↦ by
        have hf := hcov_formula hzW (hDc z).differentiableAt a
        rw [(hDc z).fderiv, hcz] at hf
        simpa [X_test, L₀] using hf
      ext v
      have hv_eq : v = tr.symm y (tr.continuousLinearMapAt ℝ y v) := by
        rw [← tr.symmL_apply (R := ℝ) hyb, tr.symmL_continuousLinearMapAt (R := ℝ) hyb]
      rw [hv_eq, hcov_basis]; rfl
    have hinner_deriv : ∀ a b : E,
        ⟪leviCivitaConnection I M (fun y' ↦ leviCivitaConnection I M X_test y' (tr.symm y' b))
          y (tr.symm y a), V i y⟫_ℝ =
          fderiv ℝ (fun z' ↦ eLift (L₀ b i) - eLift (F_field (z', c_test z') b i)) z a := by
      intro a b
      let Yb : Π y' : M, TangentSpace I y' :=
        fun y' ↦ leviCivitaConnection I M X_test y' (tr.symm y' b)
      have hcov_on := contMDiffCovariantDerivativeOn_of_isOpen (n := (⊤ : ℕ∞))
        (leviCivitaConnection I M) tr.open_baseSet
      have hX_on' : CMDiff[tr.baseSet] (∞ + 1) (T% X_test) := by simpa [hbase_eq] using hX_on
      have hYb_on : CMDiff[tr.baseSet] ∞ (T% Yb) :=
        ContMDiffOn.clm_bundle_apply (hcov_on.contMDiff hX_on') (hEu b)
      have hYb_d := ((hYb_on y hyb).contMDiffAt
        (tr.open_baseSet.mem_nhds hyb)).mdifferentiableAt (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y' : M ↦ TangentSpace I y') :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (fun y' ↦ tr.symm y' a) hYb_d ((hV_sm i).mdifferentiableAt (by simp))
      dsimp only at hm
      have hYb_y : Yb y = 0 := by simp [Yb, hcovX_zero]
      rw [hYb_y, inner_zero_left, add_zero] at hm
      rw [← hm]
      let g_man : M → ℝ := fun y' ↦ ⟪Yb y', V i y'⟫_ℝ
      let g_euc : E → ℝ := fun z' ↦ eLift (L₀ b i) - eLift (F_field (z', c_test z') b i)
      have hloc_g : (g_man ∘ φc.symm) =ᶠ[𝓝 (φc y)] g_euc := by
        rw [hφy]
        filter_upwards [hW_open.mem_nhds hzW] with z' hz'
        simp only [Function.comp_apply, g_man, g_euc, Yb]
        have hf' := hcov_formula hz' (hDc z').differentiableAt b
        rw [(hDc z').fderiv] at hf'
        rw [hf', sum_inner]
        obtain ⟨horth', -, -⟩ := hU (φc.symm z') hz'.2
        have hite : ∀ k : Fin m, ⟪V k (φc.symm z'), V i (φc.symm z')⟫_ℝ =
            if k = i then 1 else 0 := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [horth'.1 k]
          · simp [hki, horth'.2 hki]
        simp [inner_smul_left, hite]
      have hg_diff : DifferentiableAt ℝ (g_man ∘ φc.symm) (φc y) := by
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hloc_g
        rw [hφy]
        have h1 : ContDiffOn ℝ ∞ g_euc W :=
          contDiffOn_const.sub ((eLift.contDiff.comp
            (contDiff_apply ℝ (fun _ : Fin m ↦ ULift ℝ) i)).contDiffOn.comp
              ((hF_smooth.comp (contDiffOn_id.prodMk hc_smooth.contDiffOn)
                fun z' hz' ↦ ⟨hz', trivial⟩).clm_apply contDiffOn_const) (mapsTo_univ _ _))
        exact (h1.contDiffAt (hW_open.mem_nhds hzW)).differentiableAt (by simp)
      have htr_a : mfderiv I 𝓘(ℝ, E) φc y (tr.symm y a) = a := by
        rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [φc] using hy_src),
          ← tr.symmL_apply (R := ℝ) hyb a]
        exact tr.continuousLinearMapAt_symmL hyb a
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy_src hg_diff]
      refine ((ContinuousLinearMap.comp_apply _ _ _).trans (congrArg _ htr_a)).trans ?_
      rw [hloc_g.fderiv_eq, hφy]
      rfl
    have hR_inner := congrArg (fun v ↦ ⟪v, V i y⟫_ℝ) hR0
    simp only [inner_sub_left, inner_zero_left] at hR_inner
    rw [hinner_deriv u w, hinner_deriv w u, fderiv_const_sub, fderiv_const_sub] at hR_inner
    simp only [neg_apply] at hR_inner
    linarith
  -- Solve the Frobenius system for each basis vector `e_std k : Fin m → ULift ℝ` near `z₀`.
  let e_std : Fin m → (Fin m → ULift.{0} ℝ) := fun k i ↦ ULift.up (if i = k then 1 else 0)
  have hsol_k : ∀ k : Fin m, ∃ (W_k : Set E) (c_k : E → (Fin m → ULift.{0} ℝ)),
      IsOpen W_k ∧ z₀ ∈ W_k ∧ W_k ⊆ W ∧ ContDiffOn ℝ ∞ c_k W_k ∧ c_k z₀ = e_std k ∧
        ∀ z ∈ W_k, HasFDerivAt c_k (F_field (z, c_k z)) z := by
    intro k
    have hint_k : ∀ᶠ p in 𝓝 (z₀, e_std k), IsFrobeniusIntegrableAt F_field p :=
      Filter.eventually_of_mem ((hW_open.prod isOpen_univ).mem_nhds ⟨hz₀W, trivial⟩)
        fun p hp ↦ hint_W p.1 hp.1 p.2
    obtain ⟨u_fam, U_fam, hU_fam, hp₀_fam, hu_sm, hu₀, -, husol⟩ :=
      exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt
        (E := E) (F := Fin m → ULift ℝ) (n := (⊤ : ℕ∞)) (hF_smooth.of_le (by simp))
        ((hW_open.prod isOpen_univ).mem_nhds ⟨hz₀W, trivial⟩) hint_k
    let W_k : Set E := W ∩ (fun z ↦ (z, e_std k)) ⁻¹' U_fam
    have hWk_open : IsOpen W_k :=
      hW_open.inter (hU_fam.preimage (continuous_id.prodMk continuous_const))
    have hu_sm' : ContDiffOn ℝ ∞ u_fam U_fam :=
      (show (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ by simp) ▸ hu_sm
    exact ⟨W_k, fun z ↦ u_fam (z, e_std k), hWk_open, ⟨hz₀W, hp₀_fam⟩, inter_subset_left,
      hu_sm'.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦ hz.2,
      hu₀, fun z hz ↦ husol (z, e_std k) hz.2⟩
  choose W_k c_k hWk_open hz₀Wk hWkW hck_sm hck₀ hck_sol using hsol_k
  let W_all : Set E := W ∩ ⋂ k : Fin m, W_k k
  have hWall_open : IsOpen W_all := hW_open.inter (isOpen_iInter_of_finite hWk_open)
  have hz₀Wall : z₀ ∈ W_all := ⟨hz₀W, mem_iInter.mpr hz₀Wk⟩
  let U₁ : Set M := φc.source ∩ φc ⁻¹' W_all
  have hU₁_open : IsOpen U₁ :=
    continuousOn_extChartAt x₀ |>.isOpen_inter_preimage (isOpen_extChartAt_source x₀) hWall_open
  have hx₀U₁ : x₀ ∈ U₁ := ⟨mem_extChartAt_source x₀, hz₀Wall⟩
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let U₀ : Set M := connectedComponentIn U₁ x₀
  have hU₀_open : IsOpen U₀ := hU₁_open.connectedComponentIn
  have hx₀U₀ : x₀ ∈ U₀ := mem_connectedComponentIn hx₀U₁
  have hU₀_sub : U₀ ⊆ U₁ := connectedComponentIn_subset U₁ x₀
  let E_frame : Fin m → Π y : M, TangentSpace I y := fun k y ↦
    ∑ i : Fin m, eLift (c_k k (φc y) i) • V i y
  have hE_par : ∀ k : Fin m, IsParallelSectionOn I D (E_frame k) U₀ := by
    intro k
    have hE_sm : ContMDiffOn I I.tangent ∞
        (fun y ↦ (⟨y, E_frame k y⟩ : TangentBundle I M)) U₀ := by
      have hterm : ∀ i : Fin m, ContMDiffOn I I.tangent ∞
          (fun y ↦ (⟨y, eLift (c_k k (φc y) i) • V i y⟩ : TangentBundle I M)) U₀ := fun i ↦ by
        have hc_i : ContDiffOn ℝ ∞ (fun z ↦ eLift (c_k k z i)) W_all :=
          ((eLift.contDiff.comp
            (contDiff_apply ℝ (fun _ : Fin m ↦ ULift ℝ) i)).contDiffOn.comp
              ((hck_sm k).mono fun z (hz : z ∈ W_all) ↦ (mem_iInter.mp hz.2) k)
              (mapsTo_univ _ _))
        have hcomp_i : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ eLift (c_k k (φc y) i)) U₀ :=
          hc_i.contMDiffOn.comp ((contMDiffOn_extChartAt (I := I) (x := x₀)).mono
            fun y hy ↦ by simpa [φc] using (hU₀_sub hy).1) fun y hy ↦ (hU₀_sub hy).2
        exact hcomp_i.smul_section ((hV_sm i).contMDiffOn)
      simpa only [E_frame, Finset.sum_apply] using
        ContMDiffOn.sum_section (s := Finset.univ) fun i _ ↦ hterm i
    refine ⟨hU₀_open, hE_sm, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hyU : y ∈ U := by
        have hsymm : φc.symm (φc y) = y := φc.left_inv (hU₀_sub hy).1
        simpa [hsymm] using ((hU₀_sub hy).2).1.2
      rw [← (hU y hyU).2.1]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hy₁ := hU₀_sub hy
      have hzW : φc y ∈ W := hy₁.2.1
      have hzWk : φc y ∈ W_k k := (mem_iInter.mp hy₁.2.2) k
      have hsymm : φc.symm (φc y) = y := φc.left_inv hy₁.1
      have hyb : y ∈ tr.baseSet := by simpa [tr, φc] using hy₁.1
      have hbasis_zero : ∀ u : E, leviCivitaConnection I M (E_frame k) y (tr.symm y u) = 0 :=
        fun u ↦ by
          have hf := hcov_formula hzW (hck_sol k (φc y) hzWk).differentiableAt u
          rw [(hck_sol k (φc y) hzWk).fderiv, hsymm] at hf
          simpa [E_frame] using hf
      ext w
      have hw : w = tr.symm y (tr.continuousLinearMapAt ℝ y w) := by
        rw [← tr.symmL_apply (R := ℝ) hyb, tr.symmL_continuousLinearMapAt (R := ℝ) hyb]
      rw [hw, hbasis_zero]; rfl
  refine ⟨U₀, E_frame, hU₀_open, hx₀U₀, hE_par, fun y hy ↦ ?_⟩
  -- On connected `U₀`, `⟪E_frame j, E_frame k⟫` is constant and equals `⟪V j x₀, V k x₀⟫ = δ_{jk}`.
  have hEx₀ : ∀ k : Fin m, E_frame k x₀ = V k x₀ := fun k ↦ by
    have heval : ∀ i : Fin m, eLift (e_std k i) = if i = k then 1 else 0 := fun _ ↦ rfl
    simp only [E_frame, z₀, hck₀ k, heval, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hinner_const : ∀ j k : Fin m, ⟪E_frame j y, E_frame k y⟫_ℝ = ⟪V j x₀, V k x₀⟫_ℝ := by
    intro j k
    obtain ⟨hdiff, hzero⟩ := (hE_par j).mfderiv_inner_eq_zero (hE_par k)
    have hloc_const : IsLocallyConstant (fun z : U₀ ↦ ⟪E_frame j z.val, E_frame k z.val⟫_ℝ) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨z, hz⟩
      exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (hdiff.eventuallyEq_const_of_mfderiv_eq_zero hU₀_open hzero hz)
    have : PreconnectedSpace U₀ := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    simpa [hEx₀] using hloc_const.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x₀, hx₀U₀⟩
  obtain ⟨horth₀, -, -⟩ := hU x₀ hx₀U
  have horth_y : Orthonormal ℝ (fun k ↦ E_frame k y) := by
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · have h1 := hinner_const k k
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth₀.1 k, one_pow] at h1
      nlinarith [norm_nonneg (E_frame k y)]
    · dsimp only [Pairwise, Function.onFun]
      rw [hinner_const j k]
      exact horth₀.2 hjk
  refine ⟨horth_y, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (hE_par k).mem_subbundle y hy
  · rw [finrank_span_eq_card horth_y.linearIndependent, Fintype.card_fin, hD.finrank_eq y]

/-- Étale covering space of germs of local parallel sections of `D`. -/
private structure ParallelSectionSpace (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Type _ where
  proj : M
  val : TangentSpace I proj
  mem : val ∈ D proj

private def parallelGraph (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (S : Π y : M, TangentSpace I y) (U : Set M) :
    Set (ParallelSectionSpace I D) :=
  {e | e.proj ∈ U ∧ e.val = S e.proj}

private instance instTopologicalSpaceParallelSectionSpace
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    TopologicalSpace (ParallelSectionSpace I D) :=
  TopologicalSpace.generateFrom
    {G | ∃ (S : Π y : M, TangentSpace I y) (U : Set M),
      IsParallelSectionOn I D S U ∧ G = parallelGraph D S U}

private theorem isOpen_parallelGraph {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S : Π y : M, TangentSpace I y} {U : Set M} (hS : IsParallelSectionOn I D S U) :
    IsOpen (parallelGraph D S U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨S, U, hS, rfl⟩

private def parallelSectionMap {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (S : Π y : M, TangentSpace I y) (U : Set M) (hSD : ∀ y ∈ U, S y ∈ D y) (y : M) :
    ParallelSectionSpace I D := by
  classical
  exact ⟨y, if y ∈ U then S y else 0, by split_ifs with hy; exacts [hSD y hy, (D y).zero_mem]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] private theorem parallelSectionMap_proj {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (S : Π y : M, TangentSpace I y) (U : Set M) (hSD : ∀ y ∈ U, S y ∈ D y) (y : M) :
    (parallelSectionMap S U hSD y).proj = y := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem parallelSectionMap_val_of_mem {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S : Π y : M, TangentSpace I y} {U : Set M} {hSD : ∀ y ∈ U, S y ∈ D y} {y : M} (hy : y ∈ U) :
    (parallelSectionMap S U hSD y).val = S y := by
  dsimp only [parallelSectionMap]; exact ite_eq_left hy

private theorem continuousOn_parallelSection {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S : Π y : M, TangentSpace I y} {U : Set M} (hS : IsParallelSectionOn I D S U) :
    ContinuousOn (parallelSectionMap S U hS.mem_subbundle) U := by
  intro y hy
  refine ContinuousAt.continuousWithinAt (TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr ?_)
  rintro _ ⟨S', U', hS', rfl⟩ ⟨hyU', hval⟩
  dsimp only [parallelSectionMap_proj] at hyU' hval
  rw [parallelSectionMap_val_of_mem hy] at hval
  filter_upwards [(hS.isOpen_setOf_eq hS').mem_nhds ⟨hy, hyU', hval⟩] with z hz
  refine ⟨hz.2.1, ?_⟩
  dsimp only [parallelSectionMap_proj]; rw [parallelSectionMap_val_of_mem hz.1]; exact hz.2.2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem parallelSectionSpace_ext {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {e₁ e₂ : ParallelSectionSpace I D} (hp : e₁.proj = e₂.proj) (hv : HEq e₁.val e₂.val) :
    e₁ = e₂ := by
  cases e₁; cases e₂; dsimp at hp hv; subst hp; cases hv; rfl

/-- On a manifold carrying a flat parallel subbundle `D`, the projection
`ParallelSectionSpace.proj : ParallelSectionSpace I D → M` is a covering map. -/
private theorem isCoveringMap_parallelProj [I.Boundaryless] [T2Space M]
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    (hflat : ∀ (x : M) (u w v : TangentSpace I x), v ∈ D x →
      (leviCivitaConnection I M).curvatureTensor x u w v = 0) :
    IsCoveringMap (ParallelSectionSpace.proj (I := I) (D := D)) := by
  choose U₀ E_frame hU₀_open hx₀U₀ hE_par hU₀_orth using
    exists_local_parallel_orthonormal_frame hD hflat
  have : Nonempty (M → ParallelSectionSpace I D) := ⟨fun x ↦ ⟨x, 0, (D x).zero_mem⟩⟩
  let coeff (i : WithDiscreteTopology (Fin m → ℝ)) : Fin m → ℝ := WithTopology.ofTopology i
  let sec (x : M) (c : Fin m → ℝ) : Π y : M, TangentSpace I y :=
    fun y ↦ ∑ k : Fin m, c k • E_frame x k y
  have hsec_par : ∀ (x : M) (c : Fin m → ℝ), IsParallelSectionOn I D (sec x c) (U₀ x) :=
    fun x c ↦ IsParallelSectionOn.linearCombination (hU₀_open x) (hE_par x) c
  let sheet (x : M) (i : WithDiscreteTopology (Fin m → ℝ)) : Set (ParallelSectionSpace I D) :=
    parallelGraph D (sec x (coeff i)) (U₀ x)
  refine IsCoveringMap.mk _ _ (fun x ↦ (hU₀_open x).trivializationDiscrete (sheet x) (U₀ x)
    (fun i W hWU ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩) (fun i ↦ ?_)
    (fun i y hy ↦ ?_) (fun i j hij ↦ ?_) (fun e he ↦ ?_)) hx₀U₀
  · convert isOpen_parallelGraph ((hsec_par x (coeff i)).mono hW hWU) using 1
    ext e; exact ⟨fun ⟨heW, _, hval⟩ ↦ ⟨heW, hval⟩, fun ⟨heW, hval⟩ ↦ ⟨heW, hWU heW, hval⟩⟩
  · convert (continuousOn_parallelSection (hsec_par x (coeff i))).isOpen_inter_preimage
      (hU₀_open x) hW using 1
    ext y; refine ⟨fun hy ↦ ⟨hWU hy, hy, hWU hy, ?_⟩, ?_⟩
    · dsimp only [parallelSectionMap_proj]; exact parallelSectionMap_val_of_mem (hWU hy)
    · rintro ⟨_, hyW, -⟩; exact hyW
  · rintro e₁ ⟨_, hv₁⟩ e₂ ⟨_, hv₂⟩ (hproj : e₁.proj = e₂.proj)
    refine parallelSectionSpace_ext hproj ?_
    rw [hv₁, hv₂]; cases e₁; cases e₂; dsimp at hproj ⊢; subst hproj; rfl
  · exact ⟨⟨y, sec x (coeff i) y, (hsec_par x (coeff i)).mem_subbundle y hy⟩, ⟨hy, rfl⟩, rfl⟩
  · refine disjoint_left.mpr ?_
    rintro e ⟨hyU, hv₁⟩ ⟨_, hv₂⟩
    have heq : sec x (coeff i) e.proj = sec x (coeff j) e.proj := hv₁.symm.trans hv₂
    obtain ⟨horth, -⟩ := hU₀_orth x e.proj hyU
    have hfun : coeff i = coeff j := by
      ext k
      have hk := congrArg (fun z ↦ ⟪E_frame x k e.proj, z⟫_ℝ) heq
      simp only [sec, inner_sum, inner_smul_right] at hk
      have hite : ∀ l : Fin m,
          ⟪E_frame x k e.proj, E_frame x l e.proj⟫_ℝ = if k = l then 1 else 0 := fun l ↦ by
        by_cases hkl : k = l; · subst hkl; simp [horth.1 k]
        · simp [hkl, horth.2 hkl]
      simpa [hite] using hk
    exact hij (WithTopology.ofTopology_injective _ hfun)
  · obtain ⟨_, hspan⟩ := hU₀_orth x e.proj he
    have hmem : e.val ∈ Submodule.span ℝ (Set.range (fun k ↦ E_frame x k e.proj)) :=
      hspan.symm ▸ e.mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact mem_iUnion.mpr ⟨WithTopology.toTopology _ c,
      ⟨he, by simpa [sec, coeff, WithTopology.ofTopology_toTopology] using hc.symm⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem parallelSectionSpace_cast_val {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {e : ParallelSectionSpace I D} {y : M} (hp : e.proj = y) :
    (hp ▸ e.val : TangentSpace I y) ∈ D y := by
  cases e; dsimp at hp; subst hp; assumption

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem parallelSectionSpace_cast_heq {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {e : ParallelSectionSpace I D} {y : M} {v : TangentSpace I y}
    (hp : e.proj = y) (hval : HEq e.val v) : (hp ▸ e.val : TangentSpace I y) = v := by
  cases e; dsimp at hp hval; subst hp; cases hval; rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem parallelSectionSpace_mem_parallelGraph {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {S : Π y : M, TangentSpace I y} {U : Set M} {e : ParallelSectionSpace I D} {y : M}
    (hp : e.proj = y) (hy : y ∈ U) (hS : (hp ▸ e.val : TangentSpace I y) = S y) :
    e ∈ parallelGraph D S U := by
  cases e; dsimp at hp hS; subst hp; exact ⟨hy, hS⟩

/-- **Global parallel unit gradient function on a simply connected manifold**:
if `(M, g)` is a connected, simply connected, boundaryless, Hausdorff smooth Riemannian manifold
carrying a flat parallel subbundle `D ⊆ TM` of rank `m ≥ 1`, then there exists a smooth function
`φ : M → ℝ` whose gradient lies everywhere in `D`, has unit norm everywhere, and has identically
vanishing Hessian. -/
theorem exists_hessian_eq_zero_of_isParallelSubbundle_flat
    [I.Boundaryless] [T2Space M] [ConnectedSpace M] [SimplyConnectedSpace M]
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    (hm : 1 ≤ m) (hflat : ∀ (x : M) (u w v : TangentSpace I x), v ∈ D x →
      (leviCivitaConnection I M).curvatureTensor x u w v = 0) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ x : M, mgradient I φ x ∈ D x) ∧
      (∀ x : M, ‖mgradient I φ x‖ = 1) ∧
      ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0 := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨U_base, V_base, -, hx₀_base, -, hU_base⟩ := hD x₀
  obtain ⟨horth_base, hspan_base, -⟩ := hU_base x₀ hx₀_base
  let i₀ : Fin m := ⟨0, hm⟩
  let v₀ : TangentSpace I x₀ := V_base i₀ x₀
  have hv₀_mem : v₀ ∈ D x₀ := by rw [← hspan_base]; exact Submodule.subset_span ⟨i₀, rfl⟩
  have hv₀_norm : ‖v₀‖ = 1 := horth_base.1 i₀
  have hp := isCoveringMap_parallelProj hD hflat
  obtain ⟨s, ⟨hs_base, hs_proj⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id M) x₀ ⟨x₀, v₀, hv₀_mem⟩ rfl
  have hproj_eq : ∀ y : M, (s y).proj = y := fun y ↦ congrFun hs_proj y
  let X : Π y : M, TangentSpace I y := fun y ↦ hproj_eq y ▸ (s y).val
  have hX_mem : ∀ y : M, X y ∈ D y := fun y ↦ parallelSectionSpace_cast_val (hproj_eq y)
  have hXx₀ : X x₀ = v₀ := parallelSectionSpace_cast_heq (hproj_eq x₀) (by rw [hs_base])
  have hX_local : ∀ x : M, ∃ (S : Π y : M, TangentSpace I y) (U : Set M),
      x ∈ U ∧ IsParallelSectionOn I D S U ∧ X =ᶠ[𝓝 x] S := by
    intro x
    obtain ⟨U₀, E_frame, hU₀_open, hxU₀, hE_par, hU₀_orth⟩ :=
      exists_local_parallel_orthonormal_frame hD hflat x
    have hmem_x : X x ∈ Submodule.span ℝ (Set.range (fun k ↦ E_frame k x)) :=
      (hU₀_orth x hxU₀).2.symm ▸ hX_mem x
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_x
    obtain ⟨c, hc⟩ := hmem_x
    let S : Π y : M, TangentSpace I y := fun y ↦ ∑ k : Fin m, c k • E_frame k y
    have hS_par := IsParallelSectionOn.linearCombination hU₀_open hE_par c
    have hsx_mem : s x ∈ parallelGraph D S U₀ :=
      parallelSectionSpace_mem_parallelGraph (hproj_eq x) hxU₀ hc.symm
    refine ⟨S, U₀, hxU₀, hS_par, ?_⟩
    filter_upwards [s.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_parallelGraph hS_par).mem_nhds hsx_mem)] with y hy
    exact parallelSectionSpace_cast_heq (hproj_eq y) (by rw [hy.2, hproj_eq y])
  have hX_sm : CMDiff ∞ fun y ↦ (⟨y, X y⟩ : TangentBundle I M) := fun x ↦ by
    obtain ⟨S, U, hxU, hS_par, hev⟩ := hX_local x
    exact ((hS_par.contMDiffOn x hxU).contMDiffAt
      (hS_par.isOpen.mem_nhds hxU)).congr_of_eventuallyEq
        (hev.mono fun y hy ↦ TotalSpace.ext rfl (heq_of_eq hy))
  have hX_par : ∀ x : M, leviCivitaConnection I M X x = 0 := fun x ↦ by
    obtain ⟨S, U, hxU, hS_par, hev⟩ := hX_local x
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hX_sm x).mdifferentiableAt (by simp))
      (((hS_par.contMDiffOn x hxU).contMDiffAt
        (hS_par.isOpen.mem_nhds hxU)).mdifferentiableAt (by simp)) univ_mem hev]
    exact hS_par.covariantDerivative_eq_zero x hxU
  have hX_par_univ : IsParallelSectionOn I D X univ :=
    ⟨isOpen_univ, hX_sm.contMDiffOn, fun y _ ↦ hX_mem y, fun y _ ↦ hX_par y⟩
  have hX_norm : ∀ x : M, ‖X x‖ = 1 := fun x ↦ by
    obtain ⟨hdiff, hzero⟩ := hX_par_univ.mfderiv_inner_eq_zero hX_par_univ
    have hloc_const : IsLocallyConstant (fun y : M ↦ ⟪X y, X y⟫_ℝ) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun y ↦ hdiff.eventuallyEq_const_of_mfderiv_eq_zero isOpen_univ hzero (mem_univ y)
    have hsq := hloc_const.apply_eq_of_preconnectedSpace x x₀
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hXx₀, hv₀_norm, one_pow] at hsq
    nlinarith [norm_nonneg (X x)]
  let α_lin : ∀ y : M, TangentSpace I y →L[ℝ] ℝ := fun y ↦ innerSL ℝ (X y)
  let α : RoughForm I M ℝ 1 := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (α_lin y)
  have hα_lin_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α_lin y)) := by
    have hRiem : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) := inferInstance
    obtain ⟨g, hg, heq⟩ := hRiem.exists_contMDiff
    have hd := hg.clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
      (E₂ := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) hX_sm
    have hdual (z : M) (v : TangentSpace I z) : g z v = innerSL ℝ v :=
      ContinuousLinearMap.ext fun w ↦ (heq z v w).symm
    simpa only [α_lin, hdual] using hd
  have hα_sm : IsSmoothForm I (⊤ : ℕ∞) α := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact isSmoothForm_ofSubsingleton_iff.mpr
      (hα_lin_sm.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ∞))
  have hα_closed : mextDeriv α = 0 := by
    ext y v
    have hzero_y : mextDeriv α y = 0 := by
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      have ht : (leviCivitaConnection I M).torsion y = 0 := by
        rw [torsion_leviCivitaConnection_eq_zero I]; rfl
      rw [(leviCivitaConnection I M).mextDeriv_ofSubsingleton_eq_zero_iff ht
        ((hα_lin_sm y).mdifferentiableAt (by simp))]
      intro u w
      have hXd := (hX_sm y).mdifferentiableAt (by simp)
      rw [(isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hXd u,
        (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hXd w, hX_par y]
      simp
    simp [hzero_y]
  obtain ⟨ψ, hψ_sm, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace
    (r := (⊤ : ℕ∞)) le_top hα_sm hα_closed
  rw [RoughForm.eq_ofFunction ψ] at hψ_sm hdψ
  set φ : M → ℝ := fun y ↦ ψ y 0
  have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact isSmoothForm_ofFunction_iff.mp hψ_sm
  have hgrad_eq : mgradient I φ = X := by
    ext1 x
    refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
    have hd_x := congrArg (fun a : RoughForm I M ℝ 1 ↦ a x ![v]) hdψ
    rw [mextDeriv_ofFunction_apply] at hd_x
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    simpa [α, α_lin, ContinuousAlternatingMap.ofSubsingleton_apply_apply] using hd_x.symm
  refine ⟨φ, hφ_sm, fun x ↦ hgrad_eq ▸ hX_mem x, fun x ↦ hgrad_eq ▸ hX_norm x, fun x u v ↦ ?_⟩
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad_eq, hX_par x,
    zero_apply, inner_zero_left]

end GlobalParallelGradient

/-! ### 3. Domain-authentic Euclidean witnesses -/

section EuclideanWitnesses

/-- The horizontal coordinate line bundle `ℝ ∙ e₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def horizLineSubbundle (x : EuclideanSpace ℝ (Fin 2)) : Submodule ℝ (TangentSpace (𝓡 2) x) :=
  ℝ ∙ (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single 0 1)

/-- Positive witness: the horizontal coordinate line bundle on `EuclideanSpace ℝ (Fin 2)` is a
smooth parallel subbundle of rank `1`. -/
theorem isParallelSubbundle_horizLineSubbundle :
    IsParallelSubbundle (𝓡 2) horizLineSubbundle 1 := by
  intro x
  let V : Fin 1 → Π y : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) y :=
    fun _ y ↦ (tangentSpaceCastModel (𝓡 2) y).symm (EuclideanSpace.single 0 1)
  have hV_sm : ∀ i : Fin 1, CMDiff ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle (𝓡 2) _) := fun _ ↦
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  refine ⟨univ, V, isOpen_univ, mem_univ x, hV_sm, fun y _ ↦ ⟨?_, ?_, fun i w ↦ ?_⟩⟩
  · refine ⟨fun i ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    have hsq : ⟪V i y, V i y⟫_ℝ = 1 := by
      change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1
      simp
    rw [real_inner_self_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (V i y)]
  · rw [Set.range_const]; rfl
  · let u : EuclideanSpace ℝ (Fin 2) := tangentSpaceCastModel (𝓡 2) y w
    have hw : w = (tangentSpaceCastModel (𝓡 2) y).symm u := by simp [u]
    have hV_const : V i = fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 1 := rfl
    have hcov := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 2))
      (V := V i) (x := y) (by rw [hV_const]; exact differentiableAt_const _) u
    rw [hV_const, fderiv_const_apply] at hcov
    rw [show leviCivitaConnection (𝓡 2) _ (V i) y w = 0 by
      rw [hw]; exact (tangentSpaceCastModel (𝓡 2) y).map_eq_zero_iff.mp hcov]
    exact (horizLineSubbundle y).zero_mem

/-- Smooth unit vector field `x ↦ (cos x₀, sin x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rotUnitSection (x : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) x :=
  (tangentSpaceCastModel (𝓡 2) x).symm
    (Real.cos (x.ofLp 0) • EuclideanSpace.single 0 1 +
      Real.sin (x.ofLp 0) • EuclideanSpace.single 1 1)

/-- The smooth rank-`1` rotating line subbundle `ℝ ∙ (cos x₀, sin x₀)` on `ℝ²`. -/
def rotLineSubbundle (x : EuclideanSpace ℝ (Fin 2)) : Submodule ℝ (TangentSpace (𝓡 2) x) :=
  ℝ ∙ rotUnitSection x

/-- `rotUnitSection` is globally `C^∞` and has unit norm at every point of `ℝ²`. -/
theorem contMDiff_and_norm_rotUnitSection :
    (CMDiff ∞ fun x ↦ (⟨x, rotUnitSection x⟩ : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖rotUnitSection x‖ = 1 := by
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hsm : ContDiff ℝ ∞ rotUnitSection :=
    ((Real.contDiff_cos.comp l0.contDiff).smul contDiff_const).add
      ((Real.contDiff_sin.comp l0.contDiff).smul contDiff_const)
  refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr hsm, fun x ↦ ?_⟩
  have hsq : ⟪rotUnitSection x, rotUnitSection x⟫_ℝ = 1 := by
    change ⟪Real.cos (x.ofLp 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin (x.ofLp 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      Real.cos (x.ofLp 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin (x.ofLp 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  rw [real_inner_self_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (rotUnitSection x)]

/-- Negative witness: although `rotLineSubbundle` is globally spanned by the smooth unit section
`rotUnitSection`, it is **not** a parallel subbundle under the Levi-Civita connection of `ℝ²`. -/
theorem not_isParallelSubbundle_rotLineSubbundle :
    ¬ IsParallelSubbundle (𝓡 2) rotLineSubbundle 1 := by
  intro hpar
  obtain ⟨hsm, -⟩ := contMDiff_and_norm_rotUnitSection
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hmem : leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) rotUnitSection 0
      ((tangentSpaceCastModel (𝓡 2) 0).symm e₀) ∈ rotLineSubbundle 0 :=
    hpar.covariantDerivative_mem ((hsm 0).mdifferentiableAt (by simp))
      (Eventually.of_forall fun _ ↦ Submodule.mem_span_singleton_self _) _
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.ofLp 0))
      ((-Real.sin (l0 0)) • l0) 0 := (Real.hasDerivAt_cos (l0 0)).comp_hasFDerivAt 0 l0.hasFDerivAt
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x.ofLp 0))
      ((Real.cos (l0 0)) • l0) 0 := (Real.hasDerivAt_sin (l0 0)).comp_hasFDerivAt 0 l0.hasFDerivAt
  have hrot_fd : HasFDerivAt (rotUnitSection : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (((-Real.sin (l0 0)) • l0).smulRight e₀ + ((Real.cos (l0 0)) • l0).smulRight e₁) 0 :=
    (hcos.smul_const e₀).add (hsin.smul_const e₁)
  have hcov := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 2))
    (V := rotUnitSection) (x := 0) hrot_fd.differentiableAt e₀
  rw [hrot_fd.fderiv] at hcov
  rw [rotLineSubbundle, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hr_cast := congrArg (tangentSpaceCastModel (𝓡 2) 0) hr
  rw [map_smul, hcov] at hr_cast
  have hr1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hr_cast
  simp [rotUnitSection, l0, e₀, e₁] at hr1

end EuclideanWitnesses

end TauCeti.Manifold
