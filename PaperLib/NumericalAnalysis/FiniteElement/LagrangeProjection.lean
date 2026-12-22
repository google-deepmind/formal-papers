module

public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeSpace.Simplicial
public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeSpace.Triangulations

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# High-Order $L^2$-Projection Error Estimates for Conforming Simplicial Spaces

Develops the Hilbert orthogonal projection API for `SimplicialTriangulation.lagrangeL2Proj`,
a quantitative Bramble–Hilbert polynomial approximation estimate on bounded convex open domains
`FiniteElement.exists_convex_poly_approx_smooth`, and optimal $O(h^{s+1})$ $L^2(\Omega)$
orthogonal projection error bounds on conforming simplicial Lagrange spaces under standard Lean
axioms.

## References

* Arushi Arushi, Naresh Kumar, *A High-Order Conformal FEM for Multidimensional Nonlinear
  Collisional Breakage Equations: Analysis and Computation*, arXiv:2604.10613 (2026) (source
  licensed under CC BY 4.0).
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

namespace FiniteElement

/-! ### 1. Orthogonal Projection API for `SimplicialTriangulation.lagrangeL2Proj` -/

section OrthogonalProjectionAPI

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- `T.lagrangeL2Proj hΩ r u` belongs to `T.lagrangeL2Submodule hΩ r`. -/
public theorem SimplicialTriangulation.lagrangeL2Proj_mem (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    T.lagrangeL2Proj hΩ r u ∈ T.lagrangeL2Submodule hΩ r := by
  rw [SimplicialTriangulation.lagrangeL2Proj_def]
  exact (T.lagrangeL2Submodule hΩ r).starProjection_apply_mem u

/-- Residual `u - T.lagrangeL2Proj hΩ r u` is $L^2$-orthogonal to `T.lagrangeL2Submodule hΩ r`. -/
public theorem SimplicialTriangulation.inner_sub_lagrangeL2Proj_eq_zero
    (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw : w ∈ T.lagrangeL2Submodule hΩ r) :
    inner ℝ (u - T.lagrangeL2Proj hΩ r u) w = 0 := by
  rw [SimplicialTriangulation.lagrangeL2Proj_def]
  exact (T.lagrangeL2Submodule hΩ r).starProjection_inner_eq_zero u w hw

/-- `T.lagrangeL2Proj hΩ r` fixes every element of `T.lagrangeL2Submodule hΩ r`. -/
@[simp]
public theorem SimplicialTriangulation.lagrangeL2Proj_of_mem (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw : w ∈ T.lagrangeL2Submodule hΩ r) :
    T.lagrangeL2Proj hΩ r w = w := by
  rw [SimplicialTriangulation.lagrangeL2Proj_def]
  exact (T.lagrangeL2Submodule hΩ r).starProjection_eq_self_iff.mpr hw

/-- Idempotence of `T.lagrangeL2Proj hΩ r`. -/
@[simp]
public theorem SimplicialTriangulation.lagrangeL2Proj_idem (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    T.lagrangeL2Proj hΩ r (T.lagrangeL2Proj hΩ r u) = T.lagrangeL2Proj hΩ r u :=
  T.lagrangeL2Proj_of_mem hΩ r (T.lagrangeL2Proj_mem hΩ r u)

/-- Contraction bound `‖T.lagrangeL2Proj hΩ r u‖ ≤ ‖u‖`. -/
public theorem SimplicialTriangulation.norm_lagrangeL2Proj_le (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖T.lagrangeL2Proj hΩ r u‖ ≤ ‖u‖ := by
  rw [SimplicialTriangulation.lagrangeL2Proj_def]
  exact (T.lagrangeL2Submodule hΩ r).norm_starProjection_apply_le u

end OrthogonalProjectionAPI

/-! ### 2. Smooth Polynomial Approximation on Bounded Convex Open Sets -/

section ConvexBrambleHilbert

private theorem multilinear_diag_mem_totalDegreePolySubmodule {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ x)) ∈ totalDegreePolySubmodule d m := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp : (fun x : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ x)) =
      ∑ idx : Fin m → Fin d, (A (fun j ↦ e (idx j))) •
        monomialFun (fun i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card) := by
    ext x
    have hx : (fun _ : Fin m ↦ x) = fun _ : Fin m ↦ ∑ i : Fin d, x i • e i := by
      funext _; exact (e.sum_repr x).symm
    have hsum := A.toMultilinearMap.map_sum (fun (_ : Fin m) (i : Fin d) ↦ x i • e i)
    rw [hx]; change A.toMultilinearMap (fun _ : Fin m ↦ ∑ i : Fin d, x i • e i) = _; rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMultilinearMap.coe_coe]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [A.map_smul_univ, mul_comm, monomialFun_def]; congr 1
    calc ∏ j : Fin m, x (idx j)
        = ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ idx j = i), x (idx j) :=
          (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∏ i : Fin d, (x i) ^ (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
              Finset.prod_const]
  rw [hexp]
  refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _
    (monomialFun_mem_totalDegreePolySubmodule ?_)
  have hcard : ∑ i : Fin d, (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card = m := by
    simpa [Fintype.card_fin] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := idx))
  omega

private theorem iteratedFDeriv_comp_perm_of_contDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℕ} (hf : ContDiffOn ℝ m f U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ b y * f y
  have hg_cd : ContDiff ℝ m g := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ Metric.ball x R
    · exact (b.contDiff.contDiffAt (n := m)).mul (hf.contDiffAt (hU.mem_nhds (hball hy)))
    · have hopen : IsOpen (Metric.closedBall x (R / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hym : y ∈ (Metric.closedBall x (R / 2))ᶜ := fun hc ↦
        hy (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hc).trans_lt (by linarith)))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hym] with z hz
      have hbz : b z = 0 := Function.notMem_support.mp
        (by rw [b.support_eq]; exact fun hz' ↦ hz (Metric.ball_subset_closedBall hz'))
      simp [g, hbz]
  have hev : f =ᶠ[nhds x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by positivity : 0 < R / 4))] with y hy
    simp [g, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg_cd (v ∘ σ) x,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg_cd v x]
  exact congrFun ((σ.ofFn_comp_perm v).iteratedFDerivAlong_eq hg_cd (by simp)) x

private theorem iteratedFDeriv_homog_poly {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (hAsymm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin d)),
      A (v ∘ σ) = A v) :
    (∀ x, iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = A) ∧
    (∀ x, iteratedFDeriv ℝ (m + 1) (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = 0) := by
  have hdiag_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ y)) :=
    contDiff_of_mem_totalDegreePolySubmodule (multilinear_diag_mem_totalDegreePolySubmodule A)
  have hm : ∀ x, iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = A := by
    intro x; ext v
    rw [show (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) =
        (m.factorial : ℝ)⁻¹ • (fun y ↦ A (fun _ ↦ y)) from rfl,
      iteratedFDeriv_const_smul_apply ((hdiag_cd.of_le (by simp)).contDiffAt),
      smul_apply, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
    have hsum : ∑ σ : Equiv.Perm (Fin m), A (fun i ↦ v (σ i)) = (m.factorial : ℝ) * A v := by
      have hconst : ∀ σ : Equiv.Perm (Fin m), A (fun i ↦ v (σ i)) = A v := fun σ ↦ hAsymm σ v
      simp [hconst, Fintype.card_perm, Fintype.card_fin]
    rw [hsum, smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  refine ⟨hm, fun x ↦ ?_⟩
  have hfun : iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) =
      Function.const _ A := funext hm
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun, fderiv_const]
  exact map_zero _

private theorem iteratedFDeriv_eq_zero_of_mem_totalDegreePolySubmodule {d : ℕ} :
    ∀ {m : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}, q ∈ totalDegreePolySubmodule d m →
      ∀ x, iteratedFDeriv ℝ (m + 1) q x = 0 := by
  have hmon : ∀ {r : ℕ} {α : Fin d → ℕ}, (∑ i : Fin d, α i) ≤ r →
      ∀ x, iteratedFDeriv ℝ (r + 1) (monomialFun α) x = 0 := by
    intro r; induction r with
    | zero =>
      intro α hα x
      have hα0 : ∀ i, α i = 0 := fun i ↦ Nat.le_zero.mp
        ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)).trans hα)
      rw [show monomialFun α = fun _ ↦ (1 : ℝ) by ext y; simp [monomialFun_def, hα0],
        iteratedFDeriv_succ_const]; rfl
    | succ r ih =>
      intro α hα x
      let term : Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        fun j y ↦ ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j)
      have hfderiv_eq : fderiv ℝ (monomialFun α) = fun y ↦ ∑ j : Fin d, term j y := by
        ext y v
        have hhas : HasFDerivAt (monomialFun α) (∑ j : Fin d, term j y) y := by
          have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
            (g := fun j (z : EuclideanSpace ℝ (Fin d)) ↦ (z j) ^ (α j))
            (g' := fun j ↦ ((α j : ℝ) * (y j) ^ (α j - 1)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j))
            fun j _ ↦ (hasDerivAt_pow (α j) (y j)).comp_hasFDerivAt y
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt
          have hderiv : (∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, (y k) ^ (α k)) •
              (((α j : ℝ) * (y j) ^ (α j - 1)) •
                (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j))) =
              ∑ j : Fin d, term j y := Finset.sum_congr rfl fun j _ ↦ by
            ext w; simp only [term, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            have her : ∏ k ∈ Finset.univ.erase j, (y k) ^ (Function.update α j (α j - 1) k) =
                ∏ k ∈ Finset.univ.erase j, (y k) ^ (α k) := Finset.prod_congr rfl fun k hk ↦
              by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            rw [monomialFun_def, ← Finset.mul_prod_erase Finset.univ
                (fun k ↦ (y k) ^ (Function.update α j (α j - 1) k)) (Finset.mem_univ j),
              Function.update_self, her]; ring
          rw [show monomialFun α = fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (z j) ^ (α j)
              from by ext z; rw [monomialFun_def], ← hderiv]
          exact hprod
        rw [hhas.fderiv]
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq]
      have hterm_cd : ∀ j ∈ (Finset.univ : Finset (Fin d)), ContDiffAt ℝ (r + 1) (term j) x :=
        fun j _ ↦ (((contDiff_const.mul (contDiff_monomialFun _)).smul
          contDiff_const).of_le (by simp)).contDiffAt
      have hsum_zero : iteratedFDeriv ℝ (r + 1) (fun y ↦ ∑ j : Fin d, term j y) x = 0 := by
        rw [show (fun y ↦ ∑ j : Fin d, term j y) = ∑ j : Fin d, term j by ext y v; simp,
          iteratedFDeriv_sum_apply hterm_cd]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : α j = 0
        · rw [show term j = fun _ ↦ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) by
            ext y v; simp [term, hj], iteratedFDeriv_succ_const]; rfl
        · have hdeg : (∑ i : Fin d, Function.update α j (α j - 1) i) ≤ r := by
            have her : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j - 1) i =
                ∑ i ∈ Finset.univ.erase j, α i := Finset.sum_congr rfl fun i hi ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            have hsum_eq : ∑ i : Fin d, Function.update α j (α j - 1) i + 1 = ∑ i : Fin d, α i := by
              rw [← Finset.add_sum_erase Finset.univ (Function.update α j (α j - 1))
                  (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j),
                Function.update_self, her]; omega
            omega
          have hL : term j = (((ContinuousLinearMap.id ℝ ℝ).smulRight
              ((α j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j)) ∘
              monomialFun (Function.update α j (α j - 1))) := by
            ext y v; simp only [term, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
          rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _
            ((contDiff_monomialFun _).of_le (by simp)).contDiffAt le_rfl, ih hdeg x]
          ext v; simp
      rw [hsum_zero]; exact map_zero _
  intro m q hq; rw [totalDegreePolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩ x; exact hmon hα x
  · intro x; change iteratedFDeriv ℝ (m + 1) (fun _ ↦ (0 : ℝ)) x = 0
    rw [iteratedFDeriv_succ_const]; rfl
  · intro p₁ p₂ hp₁ hp₂ ih₁ ih₂ x; rw [← totalDegreePolySubmodule_def] at hp₁ hp₂
    rw [iteratedFDeriv_add_apply
      ((contDiff_of_mem_totalDegreePolySubmodule hp₁).of_le (by simp)).contDiffAt
      ((contDiff_of_mem_totalDegreePolySubmodule hp₂).of_le (by simp)).contDiffAt,
      ih₁ x, ih₂ x, add_zero]
  · intro c p₁ hp₁ ih₁ x; rw [← totalDegreePolySubmodule_def] at hp₁
    rw [iteratedFDeriv_const_smul_apply
      ((contDiff_of_mem_totalDegreePolySubmodule hp₁).of_le (by simp)).contDiffAt,
      ih₁ x, smul_zero]

/-- Smooth Bramble–Hilbert / Poincaré–Wirtinger polynomial approximation on any nonempty bounded
convex open domain `U ⊆ EuclideanSpace ℝ (Fin d)`, tracking exact powers `C_pw(U)^(m - k)`. -/
public theorem exists_convex_poly_approx_smooth {d : ℕ} :
    ∀ (m : ℕ) (U : Opens (EuclideanSpace ℝ (Fin d))),
      (U : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
      Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) →
      Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiffOn ℝ m f U →
        (∀ i ≤ m, MemLp (iteratedFDeriv ℝ i f) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) →
        ∃ q : totalDegreePolySubmodule d (m - 1),
          ∀ k ≤ m,
            lpNorm (iteratedFDeriv ℝ k (fun x ↦ f x - q.val x)) 2
                (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
                Metric.diam (U : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
                volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) ^ (m - k) *
              lpNorm (iteratedFDeriv ℝ m f) 2
                (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
  | 0, _, _, _, _, _, _, _ => ⟨0, fun k hk ↦ by obtain rfl := Nat.le_zero.mp hk; simp⟩
  | m + 1, U, hUne, hUb, hUc, f, hf, hmem => by
    let Cpw : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      Metric.diam (U : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
      volume.real (U : Set (EuclideanSpace ℝ (Fin d)))
    have hCpw_nn : 0 ≤ Cpw := by positivity
    have hU_open : IsOpen (U : Set (EuclideanSpace ℝ (Fin d))) := U.isOpen
    have hU_pos : volume (U : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      (hU_open.measure_pos volume hUne).ne'
    have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
    let Af : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ :=
      ⨍ x in (U : Set _), iteratedFDeriv ℝ m f x ∂volume
    have hf_m : ContDiffOn ℝ m f U := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hAf_int : Integrable (iteratedFDeriv ℝ m f) (volume.restrict (U : Set _)) :=
      (hmem m (Nat.le_succ m)).integrable one_le_two
    have hAf_symm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin d)),
        Af (v ∘ σ) = Af v := fun σ v ↦ by
      simp only [Af, setAverage_eq, smul_apply, ContinuousMultilinearMap.integral_apply hAf_int]
      congr 1; exact setIntegral_congr_fun hU_open.measurableSet fun x hx ↦
        iteratedFDeriv_comp_perm_of_contDiffOn hU_open hf_m hx σ v
    let qm_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (m.factorial : ℝ)⁻¹ * Af (fun _ ↦ y)
    have hqm_mem : qm_fun ∈ totalDegreePolySubmodule d m :=
      Submodule.smul_mem _ _ (multilinear_diag_mem_totalDegreePolySubmodule Af)
    have hqm_cd : ContDiff ℝ (⊤ : ℕ∞) qm_fun := contDiff_of_mem_totalDegreePolySubmodule hqm_mem
    obtain ⟨hqm_dm, _⟩ := iteratedFDeriv_homog_poly Af hAf_symm
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - qm_fun x
    have hg_cd_m : ContDiffOn ℝ m g U := hf_m.sub (hqm_cd.of_le (by simp)).contDiffOn
    have hg_mem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i g) 2 (volume.restrict (U : Set _)) :=
      fun i hi ↦ by
        have hqm_i : MemLp (iteratedFDeriv ℝ i qm_fun) 2 (volume.restrict (U : Set _)) :=
          ContinuousOn.memLp_restrict_of_subset_isCompact
            (hqm_cd.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
            hUb.isCompact_closure hU_open.measurableSet subset_closure 2
        have hae : iteratedFDeriv ℝ i g =ᵐ[volume.restrict (U : Set _)]
            (fun x ↦ iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i qm_fun x) := by
          filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
          exact iteratedFDeriv_sub_apply
            ((hf_m.of_le (by exact_mod_cast hi)).contDiffAt (hU_open.mem_nhds hx))
            ((hqm_cd.of_le (by simp)).contDiffAt)
        exact ((hmem i (hi.trans (Nat.le_succ m))).sub hqm_i).ae_eq hae.symm
    have hDm_cd1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) U := fun x hx ↦
      ((hf.contDiffAt (hU_open.mem_nhds hx)).iteratedFDeriv_right
        (by norm_cast; omega)).contDiffWithinAt
    have hPW := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := volume) hUc
      hUb hDm_cd1 subset_rfl hU_pos one_le_two (by norm_num)
    rw [finrank_euclideanSpace_fin] at hPW
    have hg_dm_ae : iteratedFDeriv ℝ m g =ᵐ[volume.restrict (U : Set _)]
        (fun x ↦ iteratedFDeriv ℝ m f x - Af) := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
      rw [show iteratedFDeriv ℝ m g x = iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m qm_fun x from
        iteratedFDeriv_sub_apply (hf_m.contDiffAt (hU_open.mem_nhds hx))
          (hqm_cd.of_le (by simp)).contDiffAt, hqm_dm x]
    have hPW_norm : eLpNorm (fderiv ℝ (iteratedFDeriv ℝ m f)) 2 (volume.restrict (U : Set _)) =
        eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (U : Set _)) :=
      eLpNorm_congr_norm_ae ((hDm_cd1.continuousOn_fderiv_of_isOpen hU_open le_rfl
          ).aestronglyMeasurable hU_open.measurableSet)
        ((ContinuousOn.continuousOn_iteratedFDeriv hf hU_open le_rfl).aestronglyMeasurable
          hU_open.measurableSet) (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_iteratedFDeriv)
    have hgm_lp : lpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (U : Set _)) ≤
        Cpw * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (U : Set _)) := by
      have he : eLpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (U : Set _)) ≤
          ENNReal.ofReal Cpw *
            eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (U : Set _)) := by
        rw [eLpNorm_congr_ae hg_dm_ae, ← hPW_norm]; exact hPW
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmem (m + 1) le_rfl).eLpNorm_ne_top) he
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpw_nn] at htr
    obtain ⟨qlow, hqlow⟩ := exists_convex_poly_approx_smooth m U hUne hUb hUc g hg_cd_m hg_mem
    let q : totalDegreePolySubmodule d m := ⟨fun x ↦ qm_fun x + qlow.val x,
      Submodule.add_mem _ hqm_mem (totalDegreePolySubmodule_mono (Nat.sub_le m 1) qlow.property)⟩
    refine ⟨q, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q.val := contDiff_of_mem_totalDegreePolySubmodule q.property
      have hae : iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x) =ᵐ[volume.restrict (U : Set _)]
          iteratedFDeriv ℝ (m + 1) f := by
        filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
        rw [show iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x) x =
            iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) q.val x from
          iteratedFDeriv_sub_apply (hf.contDiffAt (hU_open.mem_nhds hx))
            (hq_cd.of_le (by simp)).contDiffAt,
          iteratedFDeriv_eq_zero_of_mem_totalDegreePolySubmodule q.property x, sub_zero]
      simp only [lpNorm, eLpNorm_congr_ae hae, Nat.sub_self, pow_zero, one_mul, le_rfl]
    · rw [show (fun x ↦ f x - q.val x) = (fun x ↦ g x - qlow.val x) by ext x; simp [q, g]; ring]
      calc lpNorm (iteratedFDeriv ℝ k (fun x ↦ g x - qlow.val x)) 2 (volume.restrict (U : Set _))
          ≤ Cpw ^ (m - k) * lpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (U : Set _)) :=
            hqlow k (Nat.le_of_lt_succ hlt)
        _ ≤ Cpw ^ (m - k) *
              (Cpw * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (U : Set _))) :=
            mul_le_mul_of_nonneg_left hgm_lp (pow_nonneg hCpw_nn _)
        _ = Cpw ^ (m + 1 - k) *
              lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (U : Set _)) := by
            rw [← mul_assoc, ← pow_succ, show m - k + 1 = m + 1 - k by omega]

end ConvexBrambleHilbert

end FiniteElement

public section

namespace FiniteElement

/-! ### 3. Simplicial Geometry, Inverse Inequalities, and Patch Error Estimates -/

section SimplicialErrorAux

private lemma lpNorm_mono_set {d : ℕ} {s t : Set (EuclideanSpace ℝ (Fin d))} (hst : s ⊆ t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict t)) :
    lpNorm g 2 (volume.restrict s) ≤ lpNorm g 2 (volume.restrict t) :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl))

private lemma eLpNorm_sq_eq_lintegral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {s : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : AEStronglyMeasurable g (volume.restrict s)) :
    (eLpNorm g 2 (volume.restrict s)) ^ (2 : ℝ) =
      ∫⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]; norm_num

private lemma lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [MeasureTheory.lintegral_add_left' (hf i (Finset.mem_insert_self _ _)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measureReal_ball_eq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball c r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  simpa [Measure.real, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d)] using
    congrArg ENNReal.toReal (MeasureTheory.Measure.addHaar_ball_of_pos (μ := volume) c hr)

private lemma measureReal_ball_pos {d : ℕ} :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
    Metric.isBounded_ball.measure_lt_top.ne

private lemma nonempty_of_simplicialTriangulation {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : SimplicialTriangulation d Ω) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨S, hS⟩ := T.nonempty_cells
  have hp : S.points 0 ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [T.cover]; exact Set.mem_biUnion hS (S.point_mem_closedInterior 0)
  rw [hemp, closure_empty] at hp; exact hp

private lemma interior_closedInterior_subset {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩc : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (T : SimplicialTriangulation d Ω) {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hS : S ∈ T.cells) :
    interior S.closedInterior ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hsub : S.closedInterior ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [T.cover]; exact Set.subset_biUnion_of_mem hS
  have hint : (interior (Ω : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
    rw [Ω.isOpen.interior_eq]; exact nonempty_of_simplicialTriangulation T
  exact (interior_mono hsub).trans_eq
    (by rw [hΩc.interior_closure_eq_interior_of_nonempty_interior hint, Ω.isOpen.interior_eq])

private lemma volume_closedInterior_diff_interior_eq_zero {d : ℕ} (hd : 0 < d)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume (S.closedInterior \ interior S.closedInterior) = 0 := by
  have hsub : S.closedInterior \ interior S.closedInterior ⊆
      ⋃ i : Fin (d + 1), {x | simplexBaryCoord S i x = 0} := fun x ⟨hx_cl, hx_int⟩ ↦ by
    rw [mem_closedInterior_iff_simplexBaryCoord_nonneg] at hx_cl
    rw [mem_interior_closedInterior_iff_simplexBaryCoord_pos hd] at hx_int
    push Not at hx_int; obtain ⟨i, hi⟩ := hx_int
    exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hx_cl i)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x | simplexBaryCoord S i x = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change simplexBaryCoord S i (c • (p₁ -ᵥ p₂) +ᵥ p₃) = 0
        simp only [← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_vadd, map_smul,
          AffineMap.linear_apply_vsub]
        change c • (simplexBaryCoord S i p₁ -ᵥ simplexBaryCoord S i p₂) +ᵥ
          simplexBaryCoord S i p₃ = 0
        rw [show simplexBaryCoord S i p₁ = 0 from hp₁, show simplexBaryCoord S i p₂ = 0 from hp₂,
          show simplexBaryCoord S i p₃ = 0 from hp₃]; simp }
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hval : simplexBaryCoord S i (S.points i) = 0 := by
      change S.points i ∈ H; rw [htop]; trivial
    simp at hval
  exact MeasureTheory.Measure.addHaar_affineSubspace volume H hH_ne

private lemma measure_restrict_eq_biUnion_interior {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩc : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (T : SimplicialTriangulation d Ω) :
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      volume.restrict (⋃ S ∈ T.cells, interior S.closedInterior) := by
  refine MeasureTheory.Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
  · have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        (⋃ S ∈ T.cells, interior S.closedInterior) ⊆
        ⋃ S ∈ T.cells, (S.closedInterior \ interior S.closedInterior) := by
      intro x ⟨hxΩ, hxint⟩
      obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.mp (T.cover ▸ subset_closure hxΩ)
      exact Set.mem_biUnion hS ⟨hxS, fun h ↦ hxint (Set.mem_biUnion hS h)⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff T.cells.countable_toSet).mpr
      fun S _ ↦ volume_closedInterior_diff_interior_eq_zero hd S)
  · have hemp : (⋃ S ∈ T.cells, interior S.closedInterior) \
        (Ω : Set (EuclideanSpace ℝ (Fin d))) = ∅ :=
      Set.sdiff_eq_empty.mpr (Set.iUnion₂_subset fun S hS ↦ interior_closedInterior_subset hΩc T hS)
    rw [hemp, measure_empty]

private def refSimplex (d : ℕ) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d where
  points := Fin.snoc (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) 0
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last d)]
    let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
      Fin.snoc (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) 0
    have heq : (fun i : {x : Fin (d + 1) // x ≠ Fin.last d} ↦ v i -ᵥ v (Fin.last d)) ∘
        (finSuccAboveEquiv (Fin.last d)) = ⇑(EuclideanSpace.basisFun (Fin d) ℝ) := by
      ext j k; simp [v, finSuccAboveEquiv_apply, Fin.succAbove_last]
    rw [← linearIndependent_equiv (finSuccAboveEquiv (Fin.last d)), heq]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent

private lemma centroid_mem_interior_refSimplex {d : ℕ} (hd : 0 < d) :
    (refSimplex d).centroid ∈ interior (refSimplex d).closedInterior := by
  rw [mem_interior_closedInterior_iff_simplexBaryCoord_pos hd]; intro i
  rw [(refSimplex d).centroid_eq_affineCombination,
    simplexBaryCoord_affineCombination (refSimplex d)
      (Finset.sum_centroidWeights_eq_one_of_nonempty _ _ Finset.univ_nonempty) i,
    Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
  positivity

private def simplexAffineEquiv {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv.trans
    (S.refAffineEquiv finrank_euclideanSpace_fin)

private lemma simplexAffineEquiv_points {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexAffineEquiv S ((refSimplex d).points i) = S.points i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [simplexAffineEquiv, refSimplex, S.refAffineEquiv_zero]
  · have heq : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ((refSimplex d).points (Fin.castSucc j)) =
        Pi.single j (1 : ℝ) := by
      ext k; simp [refSimplex, PiLp.single_apply, Pi.single_apply]
    simp only [simplexAffineEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, heq]
    exact S.refAffineEquiv_single finrank_euclideanSpace_fin j

private lemma simplexAffineEquiv_image_closedInterior {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexAffineEquiv S '' (refSimplex d).closedInterior = S.closedInterior := by
  rw [← (refSimplex d).convexHull_eq_closedInterior, ← S.convexHull_eq_closedInterior]
  change ⇑(simplexAffineEquiv S).toAffineMap '' convexHull ℝ (Set.range (refSimplex d).points) = _
  rw [AffineMap.image_convexHull]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_range, AffineEquiv.coe_toAffineMap]
  exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (simplexAffineEquiv_points S i).symm⟩,
    by rintro ⟨i, rfl⟩; exact ⟨(refSimplex d).points i, ⟨i, rfl⟩, simplexAffineEquiv_points S i⟩⟩

private lemma comp_affineEquiv_mem_totalDegreePolySubmodule {d r : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d r) :
    (fun u ↦ p (A u)) ∈ totalDegreePolySubmodule d r := by
  rw [totalDegreePolySubmodule_eq_polyFunSubmodule] at hp ⊢
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv
  obtain ⟨q, hq, hpq⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hp
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e)).mpr ⟨q, hq, fun u ↦ hpq (A u)⟩

private lemma totalDegreePolySubmodule_eq_zero_of_eqOn_open {d r : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUne : U.Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d r)
    (hzero : ∀ x ∈ U, p x = 0) : p = 0 := by
  rw [totalDegreePolySubmodule_eq_polyFunSubmodule] at hp
  obtain ⟨q, _, hq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hp_an : AnalyticOnNhd ℝ p Set.univ := by
    rw [show p = fun x ↦ MvPolynomial.eval (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) x) q from
      funext hq]
    exact AnalyticOnNhd.eval_linearMap (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap q
  obtain ⟨x₀, hx₀⟩ := hUne
  exact hp_an.eq_of_eventuallyEq analyticOnNhd_const
    (Filter.eventually_of_mem (hU.mem_nhds hx₀) hzero)

private lemma eq_of_ae_eq_totalDegreePolySubmodule {d r : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUne : U.Nonempty)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d r)
    (hq : q ∈ totalDegreePolySubmodule d r) (hae : p =ᵐ[volume.restrict U] q) : p = q := by
  have hzero : ∀ x ∈ U, (p - q) x = 0 := fun x hx ↦ by
    by_contra hne
    have hW_pos : 0 < volume (U ∩ {y | (p - q) y ≠ 0}) :=
      (hU.inter (isOpen_ne.preimage (contDiff_of_mem_totalDegreePolySubmodule
        (Submodule.sub_mem _ hp hq)).continuous)).measure_pos volume ⟨x, hx, hne⟩
    have hdiff : (fun y ↦ (p - q) y) =ᵐ[volume.restrict U] 0 := hae.mono fun y hy ↦ by simp [hy]
    exact hW_pos.ne' (measure_mono_null (fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, not_forall]; exact ⟨hy.1, hy.2⟩)
      (ae_iff.mp ((ae_restrict_iff' hU.measurableSet).mp hdiff)))
  exact sub_eq_zero.mp (totalDegreePolySubmodule_eq_zero_of_eqOn_open hU hUne
    (Submodule.sub_mem _ hp hq) hzero)

private lemma memLp_poly_on_compact {d r : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (p : totalDegreePolySubmodule d r) : MemLp p.val 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact
    (contDiff_of_mem_totalDegreePolySubmodule p.property).continuous.continuousOn
    hKc hKc.measurableSet subset_rfl 2

private def polyToLpOn {d r : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : ∀ p : totalDegreePolySubmodule d r, MemLp p.val 2 (volume.restrict s)) :
    totalDegreePolySubmodule d r →ₗ[ℝ] Lp ℝ 2 (volume.restrict s) :=
  let f := fun p : totalDegreePolySubmodule d r ↦ (hs p).toLp p.val
  { toFun := f
    map_add' := fun p₁ p₂ ↦ Lp.ext <| by
      filter_upwards [(hs (p₁ + p₂)).coeFn_toLp, (hs p₁).coeFn_toLp,
        (hs p₂).coeFn_toLp, Lp.coeFn_add (f p₁) (f p₂)] with x h12 h1 h2 hadd
      rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
    map_smul' := fun c p ↦ Lp.ext <| by
      filter_upwards [(hs (c • p)).coeFn_toLp, (hs p).coeFn_toLp,
        Lp.coeFn_smul c (f p)] with x hcp hp hsmul
      rw [hcp, RingHom.id_apply, hsmul, Pi.smul_apply, hp]; rfl }

private lemma norm_sub_toLp_eq {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    ‖hf.toLp f - hg.toLp g‖ = lpNorm (fun x ↦ f x - g x) 2 (volume.restrict s) := by
  rw [Lp.norm_def, lpNorm]; congr 1; refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2]

private lemma exists_refSimplex_sup_le_lpNorm {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∃ C_ref > 0, ∀ (p : totalDegreePolySubmodule d r),
      ∀ u ∈ (refSimplex d).closedInterior,
        |p.val u| ≤ C_ref * lpNorm p.val 2 (volume.restrict (refSimplex d).closedInterior) := by
  let K_hat : Set (EuclideanSpace ℝ (Fin d)) := (refSimplex d).closedInterior
  have hKc : IsCompact K_hat := (refSimplex d).isCompact_closedInterior
  have _ : CompactSpace K_hat := isCompact_iff_compactSpace.mp hKc
  let T₀ := polyToLpOn (d := d) (r := r) (memLp_poly_on_compact hKc)
  have hT₀_inj : Function.Injective T₀ := fun q₁ q₂ h ↦ by
    have h1 : (T₀ q₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K_hat] q₁.val :=
      (memLp_poly_on_compact hKc q₁).coeFn_toLp
    rw [h] at h1
    exact Subtype.ext (eq_of_ae_eq_totalDegreePolySubmodule isOpen_interior
      ⟨(refSimplex d).centroid, centroid_mem_interior_refSimplex hd⟩ q₁.property q₂.property
      (ae_restrict_of_ae_restrict_of_subset interior_subset
        (h1.symm.trans (memLp_poly_on_compact hKc q₂).coeFn_toLp)))
  let ιVal : totalDegreePolySubmodule d r →ₗ[ℝ] C(K_hat, ℝ) :=
    { toFun := fun q ↦ ⟨fun x ↦ q.val x.val,
        (contDiff_of_mem_totalDegreePolySubmodule q.property).continuous.comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let eVal : totalDegreePolySubmodule d r ≃ₗ[ℝ] LinearMap.range T₀ :=
    LinearEquiv.ofInjective T₀ hT₀_inj
  have _ : FiniteDimensional ℝ (LinearMap.range T₀) := LinearMap.finiteDimensional_range T₀
  let L : LinearMap.range T₀ →L[ℝ] C(K_hat, ℝ) :=
    (ιVal.comp eVal.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, fun q u hu ↦ ?_⟩
  have hnorm_T : ‖T₀ q‖ = lpNorm q.val 2 (volume.restrict K_hat) := by
    rw [Lp.norm_def, lpNorm]; congr 1
    exact eLpNorm_congr_ae (memLp_poly_on_compact hKc q).coeFn_toLp
  calc |q.val u| = ‖ιVal q ⟨u, hu⟩‖ := by simp [ιVal, Real.norm_eq_abs]
    _ ≤ ‖ιVal q‖ := ContinuousMap.norm_coe_le_norm _ _
    _ = ‖L (eVal q)‖ := by simp [L, eVal]
    _ ≤ ‖L‖ * ‖T₀ q‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * ‖T₀ q‖ := by gcongr; linarith
    _ = (‖L‖ + 1) * lpNorm q.val 2 (volume.restrict K_hat) := by rw [hnorm_T]

private lemma lintegral_image_affineEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in A '' K, g x ∂volume =
      ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| * ∫⁻ v in K, g (A v) ∂volume := by
  let Ac := A.toContinuousAffineEquiv.toContinuousAffineMap
  rw [show (A : EuclideanSpace ℝ (Fin d) → _) = Ac from rfl,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK
      (fun _ _ ↦ Ac.hasFDerivWithinAt) A.injective.injOn g]
  change ∫⁻ v in K, ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| * g (A v) ∂volume = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl

private lemma exists_simplex_sup_le_lpNorm {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∃ C_inv > 0, ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      (p : totalDegreePolySubmodule d r), ∀ y ∈ S.closedInterior,
        |p.val y| ≤ C_inv * (Real.sqrt (volume.real (interior S.closedInterior)))⁻¹ *
          lpNorm p.val 2 (volume.restrict (interior S.closedInterior)) := by
  obtain ⟨C_ref, _, href⟩ := exists_refSimplex_sup_le_lpNorm hd r
  let K_hat := (refSimplex d).closedInterior
  have hK_pos : 0 < volume.real K_hat := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume ⟨(refSimplex d).centroid,
      centroid_mem_interior_refSimplex hd⟩).trans_le (measure_mono interior_subset)).ne'
    (refSimplex d).isCompact_closedInterior.measure_lt_top.ne
  refine ⟨C_ref * Real.sqrt (volume.real K_hat), by positivity, fun S p y hy ↦ ?_⟩
  let A := simplexAffineEquiv S
  have himg : A '' K_hat = S.closedInterior := simplexAffineEquiv_image_closedInterior S
  obtain ⟨u, hu, rfl⟩ := himg ▸ hy
  let q : totalDegreePolySubmodule d r :=
    ⟨fun v ↦ p.val (A v), comp_affineEquiv_mem_totalDegreePolySubmodule A p.property⟩
  have hdet_pos : 0 < |LinearMap.det A.linear.toLinearMap| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' A.linear).ne_zero
  have hdiff : S.closedInterior =ᵐ[volume] interior S.closedInterior :=
    MeasureTheory.ae_eq_set.mpr ⟨volume_closedInterior_diff_interior_eq_zero hd S,
      by rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]⟩
  have hvol_real : volume.real (interior S.closedInterior) =
      |LinearMap.det A.linear.toLinearMap| * volume.real K_hat := by
    have hv := lintegral_image_affineEquiv A (refSimplex d).isCompact_closedInterior.measurableSet 1
    dsimp only [K_hat] at himg
    simp only [setLIntegral_one, Pi.one_apply, himg] at hv
    rw [show volume.real (interior S.closedInterior) = volume.real S.closedInterior by
        simp [Measure.real, measure_congr hdiff],
      Measure.real, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le, Measure.real]
  have hp_eq : lpNorm p.val 2 (volume.restrict (interior S.closedInterior)) =
      Real.sqrt |LinearMap.det A.linear.toLinearMap| * lpNorm q.val 2 (volume.restrict K_hat) := by
    have he_p : eLpNorm p.val 2 (volume.restrict (interior S.closedInterior)) =
        (∫⁻ x in S.closedInterior, ‖p.val x‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
      rw [← MeasureTheory.Measure.restrict_congr_set hdiff]
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        (contDiff_of_mem_totalDegreePolySubmodule p.property).continuous.aestronglyMeasurable
    have he_q : eLpNorm q.val 2 (volume.restrict K_hat) =
        (∫⁻ v in K_hat, ‖q.val v‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        (contDiff_of_mem_totalDegreePolySubmodule q.property).continuous.aestronglyMeasurable
    have hl_eq := lintegral_image_affineEquiv A
      (refSimplex d).isCompact_closedInterior.measurableSet (fun x ↦ ‖p.val x‖ₑ ^ (2 : ℝ))
    rw [himg] at hl_eq
    rw [lpNorm, lpNorm, he_p, he_q, hl_eq,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hdet_pos.le,
      Real.sqrt_eq_rpow]
  have hsqrt_rel : Real.sqrt (volume.real K_hat) *
      (Real.sqrt (volume.real (interior S.closedInterior)))⁻¹ =
      (Real.sqrt |LinearMap.det A.linear.toLinearMap|)⁻¹ := by
    rw [hvol_real, Real.sqrt_mul hdet_pos.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hK_pos).ne', (Real.sqrt_pos.mpr hdet_pos).ne']
  calc |p.val (A u)| = |q.val u| := rfl
    _ ≤ C_ref * lpNorm q.val 2 (volume.restrict K_hat) := href q u hu
    _ = C_ref * ((Real.sqrt |LinearMap.det A.linear.toLinearMap|)⁻¹ *
          lpNorm p.val 2 (volume.restrict (interior S.closedInterior))) := by
        rw [hp_eq, ← mul_assoc (Real.sqrt _)⁻¹,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hdet_pos).ne', one_mul]
    _ = (C_ref * Real.sqrt (volume.real K_hat)) *
          (Real.sqrt (volume.real (interior S.closedInterior)))⁻¹ *
          lpNorm p.val 2 (volume.restrict (interior S.closedInterior)) := by
        rw [← hsqrt_rel]; ring

private lemma abs_simplexLagrangeFun_le {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℕ} (hr : 1 ≤ r)
    (α : MvPolynomial.PrincipalLattice d r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ S.closedInterior) :
    |simplexLagrangeFun S hr α x| ≤ (r : ℝ) ^ r := by
  have hb : ∀ i : Fin (d + 1), 0 ≤ simplexBaryCoord S i x ∧ simplexBaryCoord S i x ≤ 1 :=
    fun i ↦ ⟨(mem_closedInterior_iff_simplexBaryCoord_nonneg S x).mp hx i,
      sum_simplexBaryCoord S x ▸ Finset.single_le_sum
        (fun j _ ↦ (mem_closedInterior_iff_simplexBaryCoord_nonneg S x).mp hx j)
        (Finset.mem_univ i)⟩
  rw [simplexLagrangeFun_apply, Finset.abs_prod]
  calc ∏ i : Fin (d + 1), |∏ m ∈ Finset.range (principalBaryTuple α i),
        ((principalBaryTuple α i : ℝ) - (m : ℝ))⁻¹ * ((r : ℝ) * simplexBaryCoord S i x - (m : ℝ))|
      = ∏ i : Fin (d + 1), ∏ m ∈ Finset.range (principalBaryTuple α i),
          |((principalBaryTuple α i : ℝ) - (m : ℝ))⁻¹ *
            ((r : ℝ) * simplexBaryCoord S i x - (m : ℝ))| :=
        Finset.prod_congr rfl fun i _ ↦ Finset.abs_prod _ _
    _ ≤ ∏ i : Fin (d + 1), ∏ _m ∈ Finset.range (principalBaryTuple α i), (r : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m hm ↦ ?_
        have hm_lt : m < principalBaryTuple α i := Finset.mem_range.mp hm
        have hα_le : principalBaryTuple α i ≤ r :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
            (sum_principalBaryTuple α)
        have hden : (1 : ℝ) ≤ (principalBaryTuple α i : ℝ) - (m : ℝ) := by
          have : (m : ℝ) + 1 ≤ (principalBaryTuple α i : ℝ) := by exact_mod_cast hm_lt
          linarith
        have hinv : |((principalBaryTuple α i : ℝ) - (m : ℝ))⁻¹| ≤ 1 := by
          rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ hden
        have hnum : |(r : ℝ) * simplexBaryCoord S i x - (m : ℝ)| ≤ (r : ℝ) := by
          have hm_le : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hm_lt.le.trans hα_le
          exact abs_le.mpr ⟨by nlinarith [(hb i).1], by nlinarith [(hb i).2]⟩
        rw [abs_mul]; simpa using mul_le_mul hinv hnum (abs_nonneg _) zero_le_one
    _ = (r : ℝ) ^ r := by
        simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
          sum_principalBaryTuple]

private lemma lpNorm_le_sqrt_measureReal_mul_of_forall {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hs_fin : volume s ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g (volume.restrict s))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ s, |g x| ≤ M) :
    lpNorm g 2 (volume.restrict s) ≤ Real.sqrt (volume.real s) * M := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have htr : lpNorm g 2 (volume.restrict s) ≤
      lpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ M) 2 (volume.restrict s) :=
    ENNReal.toReal_mono (memLp_const M).eLpNorm_ne_top <| eLpNorm_mono_ae hg <| by
      filter_upwards [ae_restrict_mem hs] with x hx
      simpa [Real.norm_eq_abs, abs_of_nonneg hM] using hbd x hx
  have hconst_lp : lpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ M) 2 (volume.restrict s) =
      Real.sqrt (volume.real s) * M := by
    rw [lpNorm, eLpNorm_const' M (by norm_num) ENNReal.ofNat_ne_top,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM, Measure.restrict_apply_univ,
      ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
      ← ENNReal.toReal_rpow, Measure.real, Real.sqrt_eq_rpow]
    ring
  exact htr.trans_eq hconst_lp

private lemma memLp_poly_interior {d r : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (w : totalDegreePolySubmodule d r) :
    MemLp w.val 2 (volume.restrict (interior S.closedInterior)) :=
  (memLp_poly_on_compact S.isCompact_closedInterior w).mono_measure
    (Measure.restrict_mono interior_subset le_rfl)

private lemma exists_localL2PolyProj {d r : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩc : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (T : SimplicialTriangulation d Ω) {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hS : S ∈ T.cells) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_mem : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ q : totalDegreePolySubmodule d r, ∀ p : totalDegreePolySubmodule d r,
      lpNorm (fun x ↦ q.val x - p.val x) 2 (volume.restrict (interior S.closedInterior)) ≤
        2 * lpNorm (fun x ↦ f x - p.val x) 2 (volume.restrict (interior S.closedInterior)) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := interior S.closedInterior
  let I := polyToLpOn (d := d) (r := r) (memLp_poly_interior S)
  let P := LinearMap.range I
  have _ : FiniteDimensional ℝ P := LinearMap.finiteDimensional_range I
  have _ : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have hfK_mem : MemLp f 2 (volume.restrict K) :=
    hf_mem.mono_measure (Measure.restrict_mono (interior_closedInterior_subset hΩc T hS) le_rfl)
  let fK : Lp ℝ 2 (volume.restrict K) := hfK_mem.toLp f
  obtain ⟨q, hq_eq⟩ := LinearMap.mem_range.mp (P.starProjection_apply_mem fK)
  refine ⟨q, fun p ↦ ?_⟩
  have hmin : ‖fK - I q‖ ≤ ‖fK - I p‖ := by
    rw [hq_eq, Submodule.starProjection_minimal (U := P) fK]
    exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ (⟨I p, ⟨p, rfl⟩⟩ : P)
  have htri : ‖I q - I p‖ ≤ 2 * ‖fK - I p‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (I q) fK (I p)
    rw [norm_sub_rev (I q) fK] at h1; linarith
  have hL : ‖I q - I p‖ = lpNorm (fun x ↦ q.val x - p.val x) 2 (volume.restrict K) :=
    norm_sub_toLp_eq (memLp_poly_interior S q) (memLp_poly_interior S p)
  have hR' : ‖fK - I p‖ = lpNorm (fun x ↦ f x - p.val x) 2 (volume.restrict K) :=
    norm_sub_toLp_eq hfK_mem (memLp_poly_interior S p)
  rwa [hL, hR'] at htri

private lemma c_reg_le_gamma2 {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω) {γ₁ γ₂ c_reg : ℝ}
    (hreg : T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg)
    {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hS : S ∈ T.cells)
    {c_S : EuclideanSpace ℝ (Fin d)}
    (hball : Metric.ball c_S (c_reg * T.meshSize) ⊆ interior S.closedInterior) :
    c_reg ≤ γ₂ := by
  rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff] at hreg
  rcases hreg with ⟨_, _, hcreg, hdiam, _⟩
  have hh_pos : 0 < T.meshSize := T.meshSize_pos hd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := c_reg * T.meshSize / 2
  have ht_pos : 0 < t := by positivity
  have hp1 : c_S + t • e₀ ∈ S.closedInterior := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg ht_pos.le]; dsimp [t]; linarith [mul_pos hcreg hh_pos]
  have hp2 : c_S - t • e₀ ∈ S.closedInterior := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg ht_pos.le]; dsimp [t]; linarith [mul_pos hcreg hh_pos]
  have hdist : dist (c_S + t • e₀) (c_S - t • e₀) = c_reg * T.meshSize := by
    rw [dist_eq_norm, show (c_S + t • e₀) - (c_S - t • e₀) = (2 * t) • e₀ by module,
      norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]; dsimp [t]; ring
  simp_rw [T.elemDiam_apply] at hdiam
  exact (mul_le_mul_iff_left₀ hh_pos).mp (hdist ▸
    (Metric.dist_le_diam_of_mem S.isCompact_closedInterior.isBounded hp1 hp2).trans (hdiam S hS).2)

private lemma overlap_count_le {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω) {γ₁ γ₂ c_reg : ℝ}
    (hreg : T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg)
    (cCenter : {S // S ∈ T.cells} → EuclideanSpace ℝ (Fin d))
    (hcCenter : ∀ S : {S // S ∈ T.cells},
      Metric.ball (cCenter S) (c_reg * T.meshSize) ⊆ interior S.val.closedInterior)
    (x : EuclideanSpace ℝ (Fin d)) (F : Finset {S // S ∈ T.cells})
    (hF : ∀ S ∈ F, x ∈ Metric.ball (cCenter S) (3 * γ₂ * T.meshSize)) :
    (F.card : ℝ) ≤ ((3 * γ₂ + c_reg) / c_reg) ^ d := by
  rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff] at hreg
  rcases hreg with ⟨hγ₁, hγ₁₂, hcreg, _, _⟩
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  have hh_pos : 0 < T.meshSize := T.meshSize_pos hd
  let B : {S // S ∈ T.cells} → Set (EuclideanSpace ℝ (Fin d)) :=
    fun S ↦ Metric.ball (cCenter S) (c_reg * T.meshSize)
  have hdisj : (F : Set {S // S ∈ T.cells}).PairwiseDisjoint B := fun S₁ _ S₂ _ hne ↦
    (T.pairwise_disjoint_interior S₁.property S₂.property fun h ↦ hne (Subtype.ext h)).mono
      (hcCenter S₁) (hcCenter S₂)
  have hsub : (⋃ S ∈ F, B S) ⊆ Metric.ball x ((3 * γ₂ + c_reg) * T.meshSize) := fun y hy ↦ by
    obtain ⟨S, hSF, hyB⟩ := Set.mem_iUnion₂.mp hy
    have hxB := Metric.mem_ball.mp (hF S hSF); rw [Metric.mem_ball] at hyB ⊢
    linarith [dist_triangle y (cCenter S) x, dist_comm (cCenter S) x]
  have hle_enn : (F.card : ℝ≥0∞) * ENNReal.ofReal ((c_reg * T.meshSize) ^ d) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ENNReal.ofReal (((3 * γ₂ + c_reg) * T.meshSize) ^ d) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := calc
    _ = ∑ S ∈ F, volume (B S) := by
        simp [B, MeasureTheory.Measure.addHaar_ball_of_pos (μ := volume) _ (mul_pos hcreg hh_pos),
          Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = volume (⋃ S ∈ F, B S) :=
        (MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ volume (Metric.ball x ((3 * γ₂ + c_reg) * T.meshSize)) := measure_mono hsub
    _ = _ := by
        simpa [finrank_euclideanSpace_fin] using MeasureTheory.Measure.addHaar_ball_of_pos
          (μ := volume) x (mul_pos (add_pos (mul_pos (by norm_num) hγ₂) hcreg) hh_pos)
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Metric.isBounded_ball.measure_lt_top (μ := volume)).ne) hle_enn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (c_reg * T.meshSize) ^ d),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((3 * γ₂ + c_reg) * T.meshSize) ^ d)] at htr
  have htr' := le_of_mul_le_mul_right htr measureReal_ball_pos
  rw [← le_div_iff₀ (pow_pos (mul_pos hcreg hh_pos) d)] at htr'
  refine htr'.trans_eq ?_; rw [← div_pow]; congr 1; field_simp [hh_pos.ne']

private lemma cell_nodal_error_bound {d r s : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hs : s ≤ r)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {T : SimplicialTriangulation d Ω}
    {γ₁ γ₂ c_reg C_inv : ℝ} (hreg : T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg)
    (hCinv : 0 < C_inv)
    (hsimp_inv : ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      (p : totalDegreePolySubmodule d r), ∀ y ∈ S.closedInterior,
        |p.val y| ≤ C_inv * (Real.sqrt (volume.real (interior S.closedInterior)))⁻¹ *
          lpNorm p.val 2 (volume.restrict (interior S.closedInterior)))
    (cCenter : {S // S ∈ T.cells} → EuclideanSpace ℝ (Fin d))
    (hcCenter : ∀ S : {S // S ∈ T.cells},
      Metric.ball (cCenter S) (c_reg * T.meshSize) ⊆ interior S.val.closedInterior)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ (s + 1) f Ω)
    (hmem : ∀ i ≤ s + 1, MemLp (iteratedFDeriv ℝ i f) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hf_mem0 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (qCell : {S // S ∈ T.cells} → totalDegreePolySubmodule d r)
    (hqCell : ∀ (S : {S // S ∈ T.cells}) (p : totalDegreePolySubmodule d r),
      lpNorm (fun x ↦ (qCell S).val x -
          p.val x) 2 (volume.restrict (interior S.val.closedInterior)) ≤
        2 * lpNorm (fun x ↦ f x - p.val x) 2 (volume.restrict (interior S.val.closedInterior)))
    (g_f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_f : ∀ S : {S // S ∈ T.cells}, ∀ z ∈ S.val.closedInterior,
      ∃ S_z : {S // S ∈ T.cells}, z ∈ S_z.val.closedInterior ∧ g_f z = (qCell S_z).val z)
    (v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ))
    (hv_mem : MemLp (Function.extend Subtype.val v 0) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_eq : ∀ S : {S // S ∈ T.cells}, ∀ x ∈ interior S.val.closedInterior,
      ∀ hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      v ⟨x, subset_closure hxΩ⟩ =
        ∑ α : MvPolynomial.PrincipalLattice d r,
          g_f (S.val.principalNode α) * simplexLagrangeFun S.val hr α x)
    (S : {S // S ∈ T.cells}) :
    let C1 := (6 * γ₂) ^ (d + 1) / c_reg ^ d
    let K_lat := (Fintype.card (MvPolynomial.PrincipalLattice d r) : ℝ) * (r : ℝ) ^ r
    let C_loc := 1 + 2 * K_lat * C_inv * Real.sqrt ((γ₂ / c_reg) ^ d)
    let U_S := (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
      Metric.ball (cCenter S) (3 * γ₂ * T.meshSize)
    lpNorm (fun x ↦ f x - Function.extend Subtype.val v 0 x) 2
        (volume.restrict (interior S.val.closedInterior)) ≤
      C_loc * C1 ^ (s + 1) * T.meshSize ^ (s + 1) *
        lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) := by
  intro C1 K_lat C_loc U_S
  have hreg' := hreg; rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff] at hreg'
  rcases hreg' with ⟨hγ₁, hγ₁₂, hcreg, hdiam, _⟩
  simp_rw [T.elemDiam_apply] at hdiam
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  have hh_pos : 0 < T.meshSize := T.meshSize_pos hd
  have hγ2h_pos : 0 < γ₂ * T.meshSize := mul_pos hγ₂ hh_pos
  have hcreg_le : c_reg ≤ γ₂ := c_reg_le_gamma2 hd T hreg S.property (hcCenter S)
  have hc_mem_cl : cCenter S ∈ S.val.closedInterior :=
    interior_subset (hcCenter S (Metric.mem_ball_self (mul_pos hcreg hh_pos)))
  let patch : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_S, Ω.isOpen.inter Metric.isOpen_ball⟩
  have hU_ne : (patch : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨cCenter S, interior_closedInterior_subset hΩc T S.property
      (hcCenter S (Metric.mem_ball_self (mul_pos hcreg hh_pos))),
      Metric.mem_ball_self (by positivity)⟩
  have hU_bdd : Bornology.IsBounded (patch : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isBounded_ball.subset Set.inter_subset_right
  have hU_sub_Ω : (patch : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := Set.inter_subset_left
  have hU_diam : Metric.diam (patch : Set (EuclideanSpace ℝ (Fin d))) ≤ 6 * γ₂ * T.meshSize :=
    Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
      have hx' := Metric.mem_ball.mp hx.2; have hy' := Metric.mem_ball.mp hy.2
      linarith [dist_triangle x (cCenter S) y, dist_comm (cCenter S) y]
  have hvol_cell : ∀ S' : {S // S ∈ T.cells},
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c_reg * T.meshSize) ^ d ≤
        volume.real (interior S'.val.closedInterior) := fun S' ↦ by
    have h1 := MeasureTheory.measureReal_mono (hcCenter S')
      ((S'.val.isCompact_closedInterior.isBounded.subset
        interior_subset).measure_lt_top (μ := volume)).ne
    rw [measureReal_ball_eq _ (mul_pos hcreg hh_pos)] at h1; linarith
  have hS_sub_U : interior S.val.closedInterior ⊆ U_S := fun y hy ↦
    ⟨interior_closedInterior_subset hΩc T S.property hy, Metric.mem_ball.mpr <| by
      linarith [(Metric.dist_le_diam_of_mem S.val.isCompact_closedInterior.isBounded
        (interior_subset hy) hc_mem_cl).trans (hdiam S.val S.property).2]⟩
  have hU_vol_lb : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      (c_reg * T.meshSize) ^ d ≤ volume.real U_S := (hvol_cell S).trans
    (MeasureTheory.measureReal_mono hS_sub_U (hU_bdd.measure_lt_top (μ := volume)).ne)
  have hCpw_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      Metric.diam U_S ^ (d + 1) / volume.real U_S ≤ C1 * T.meshSize := by
    have hden_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (c_reg * T.meshSize) ^ d := mul_pos measureReal_ball_pos (pow_pos (mul_pos hcreg hh_pos) d)
    calc _ ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            (6 * γ₂ * T.meshSize) ^ (d + 1) /
            (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
              (c_reg * T.meshSize) ^ d) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ Metric.diam_nonneg hU_diam _) measureReal_nonneg) hden_pos hU_vol_lb
      _ = C1 * T.meshSize := by
          dsimp [C1]; rw [mul_pow, mul_pow, pow_succ]
          field_simp [measureReal_ball_pos.ne', hcreg.ne', hh_pos.ne']; ring
  obtain ⟨p0, hp0⟩ := exists_convex_poly_approx_smooth (s + 1) patch hU_ne hU_bdd
    (hΩc.inter (convex_ball _ _)) f (hf.mono hU_sub_Ω)
    fun i hi ↦ (hmem i hi).mono_measure (Measure.restrict_mono hU_sub_Ω le_rfl)
  let pS : totalDegreePolySubmodule d r := ⟨p0.val, totalDegreePolySubmodule_mono hs p0.property⟩
  have hpS_lp : lpNorm (fun x ↦ f x - pS.val x) 2 (volume.restrict U_S) ≤
      (C1 * T.meshSize) ^ (s + 1) *
        lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) := by
    have hp0_0 := hp0 0 (Nat.zero_le _); rw [Nat.sub_zero] at hp0_0
    have heq0 : lpNorm (iteratedFDeriv ℝ 0 (fun x ↦ f x - p0.val x)) 2 (volume.restrict U_S) =
        lpNorm (fun x ↦ f x - pS.val x) 2 (volume.restrict U_S) := by
      simp only [lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae
        ((ContinuousOn.continuousOn_iteratedFDeriv ((hf.mono hU_sub_Ω).sub
          ((contDiff_of_mem_totalDegreePolySubmodule pS.property).contDiffOn.of_le (by simp)))
          patch.isOpen (by simp)).aestronglyMeasurable patch.isOpen.measurableSet)
        (((hf.mono hU_sub_Ω).continuousOn.sub
          (contDiff_of_mem_totalDegreePolySubmodule pS.property).continuous.continuousOn
          ).aestronglyMeasurable patch.isOpen.measurableSet)
        (Filter.Eventually.of_forall fun _ ↦ norm_iteratedFDeriv_zero)
    rw [show (patch : Set (EuclideanSpace ℝ (Fin d))) = U_S from rfl, heq0] at hp0_0
    exact hp0_0.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hCpw_le _) ENNReal.toReal_nonneg)
  have hU_fp : MemLp (fun x ↦ f x - pS.val x) 2 (volume.restrict U_S) :=
    (hf_mem0.mono_measure (Measure.restrict_mono hU_sub_Ω le_rfl)).sub
      ((memLp_poly_on_compact hΩ.isCompact_closure pS).mono_measure
        (Measure.restrict_mono (hU_sub_Ω.trans subset_closure) le_rfl))
  have hterm1 : lpNorm (fun x ↦ f x -
      pS.val x) 2 (volume.restrict (interior S.val.closedInterior)) ≤
      (C1 * T.meshSize) ^ (s + 1) *
        lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) :=
    (lpNorm_mono_set hS_sub_U hU_fp).trans hpS_lp
  let invBall : ℝ := (Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    (c_reg * T.meshSize) ^ d))⁻¹
  have hnode_bd : ∀ α : MvPolynomial.PrincipalLattice d r,
      |g_f (S.val.principalNode α) - pS.val (S.val.principalNode α)| ≤
        2 * C_inv * invBall * (C1 * T.meshSize) ^ (s + 1) *
          lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) := fun α ↦ by
    let z := S.val.principalNode α
    obtain ⟨S_z, hz_Sz, hgz⟩ := hg_f S z (S.val.principalNode_mem_closedInterior α)
    rw [show g_f z - pS.val z = (qCell S_z - pS).val z by rw [hgz]; rfl]
    have hSz_sub_U : interior S_z.val.closedInterior ⊆ U_S := fun y hy ↦ by
      refine ⟨interior_closedInterior_subset hΩc T S_z.property hy, Metric.mem_ball.mpr ?_⟩
      have hd1 := (Metric.dist_le_diam_of_mem S_z.val.isCompact_closedInterior.isBounded
        (interior_subset hy) hz_Sz).trans (hdiam S_z.val S_z.property).2
      have hd2 := (Metric.dist_le_diam_of_mem S.val.isCompact_closedInterior.isBounded
        (S.val.principalNode_mem_closedInterior α) hc_mem_cl).trans (hdiam S.val S.property).2
      linarith [dist_triangle y z (cCenter S)]
    have hsqrt_inv : (Real.sqrt (volume.real (interior S_z.val.closedInterior)))⁻¹ ≤ invBall :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos measureReal_ball_pos
        (pow_pos (mul_pos hcreg hh_pos) d))) (Real.sqrt_le_sqrt (hvol_cell S_z))
    have h23 := (hqCell S_z pS).trans (mul_le_mul_of_nonneg_left
      ((lpNorm_mono_set hSz_sub_U hU_fp).trans hpS_lp) zero_le_two)
    have hlp_nn : 0 ≤ lpNorm (fun x ↦ (qCell S_z).val x - pS.val x) 2
        (volume.restrict (interior S_z.val.closedInterior)) := ENNReal.toReal_nonneg
    calc |(qCell S_z - pS).val z|
        ≤ C_inv * (Real.sqrt (volume.real (interior S_z.val.closedInterior)))⁻¹ *
            lpNorm (fun x ↦ (qCell S_z).val x - pS.val x) 2
              (volume.restrict (interior S_z.val.closedInterior)) :=
          hsimp_inv S_z.val (qCell S_z - pS) z hz_Sz
      _ ≤ C_inv * invBall * (2 * ((C1 * T.meshSize) ^ (s + 1) *
            lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S))) := by
          have hCinv_nn : 0 ≤ C_inv := hCinv.le; gcongr
      _ = _ := by ring
  let M_S : ℝ := 2 * K_lat * C_inv * invBall * (C1 * T.meshSize) ^ (s + 1) *
    lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S)
  have hpt_bd : ∀ x ∈ interior S.val.closedInterior,
      |pS.val x - Function.extend Subtype.val v 0 x| ≤ M_S := fun x hx ↦ by
    have hxΩ := interior_closedInterior_subset hΩc T S.property hx
    rw [Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hxΩ⟩,
      hv_eq S x hx hxΩ, eq_sum_simplexLagrangeFun S.val hr pS.property x, ← Finset.sum_sub_distrib]
    have hlp_nn : 0 ≤ lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) :=
      ENNReal.toReal_nonneg
    calc |∑ α, (pS.val (S.val.principalNode α) * simplexLagrangeFun S.val hr α x -
          g_f (S.val.principalNode α) * simplexLagrangeFun S.val hr α x)|
        ≤ ∑ α, |pS.val (S.val.principalNode α) - g_f (S.val.principalNode α)| *
            |simplexLagrangeFun S.val hr α x| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun α _ ↦ by rw [← sub_mul, abs_mul])
      _ ≤ ∑ _α : MvPolynomial.PrincipalLattice d r, (2 * C_inv * invBall *
            (C1 * T.meshSize) ^ (s + 1) *
              lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S)) * (r : ℝ) ^ r := by
          refine Finset.sum_le_sum fun α _ ↦ ?_; rw [abs_sub_comm]
          exact mul_le_mul (hnode_bd α)
            (abs_simplexLagrangeFun_le S.val hr α (interior_subset hx)) (abs_nonneg _)
                (by positivity)
      _ = M_S := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M_S, K_lat]; ring
  have hvol_S_ub : volume.real (interior S.val.closedInterior) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (γ₂ * T.meshSize) ^ d := by
    have h1' := MeasureTheory.measureReal_mono (fun y hy ↦ Metric.mem_closedBall.mpr
      ((Metric.dist_le_diam_of_mem S.val.isCompact_closedInterior.isBounded
        (interior_subset hy) hc_mem_cl).trans (hdiam S.val S.property).2))
      (Metric.isBounded_closedBall.measure_lt_top (μ := volume)).ne
    have h2' : volume.real (Metric.closedBall (cCenter S) (γ₂ * T.meshSize)) =
        (γ₂ * T.meshSize) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      simpa [finrank_euclideanSpace_fin] using MeasureTheory.Measure.addHaar_real_closedBall
        (μ := volume) (cCenter S) hγ2h_pos.le
    linarith
  have hsqrt_ratio : Real.sqrt (volume.real (interior S.val.closedInterior)) * invBall ≤
      Real.sqrt ((γ₂ / c_reg) ^ d) := calc
    _ ≤ Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (γ₂ * T.meshSize) ^ d) * invBall := by gcongr
    _ = Real.sqrt ((γ₂ / c_reg) ^ d) := by
        dsimp [invBall]; rw [← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
        congr 1; rw [mul_pow, mul_pow, div_pow]
        field_simp [measureReal_ball_pos.ne', hcreg.ne', hh_pos.ne']
  have hterm2 : lpNorm (fun x ↦ pS.val x - Function.extend Subtype.val v 0 x) 2
      (volume.restrict (interior S.val.closedInterior)) ≤
      (2 * K_lat * C_inv * Real.sqrt ((γ₂ / c_reg) ^ d)) * (C1 * T.meshSize) ^ (s + 1) *
        lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ pS.val x - Function.extend Subtype.val v 0 x)
        (volume.restrict (interior S.val.closedInterior)) :=
      ((memLp_poly_interior S.val pS).sub (hv_mem.mono_measure (Measure.restrict_mono
        (interior_closedInterior_subset hΩc T S.property) le_rfl))).aestronglyMeasurable
    have hlp_nn : 0 ≤ lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) :=
      ENNReal.toReal_nonneg
    calc _ ≤ Real.sqrt (volume.real (interior S.val.closedInterior)) * M_S :=
          lpNorm_le_sqrt_measureReal_mul_of_forall isOpen_interior.measurableSet
            ((S.val.isCompact_closedInterior.isBounded.subset
              interior_subset).measure_lt_top (μ := volume)).ne hmeas (by positivity) hpt_bd
      _ = 2 * K_lat * C_inv * (Real.sqrt (volume.real (interior S.val.closedInterior)) * invBall) *
            (C1 * T.meshSize) ^ (s + 1) *
            lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) := by dsimp [M_S]; ring
      _ ≤ _ := by gcongr
  have hfp_mem_S : MemLp (fun x ↦ f x -
      pS.val x) 2 (volume.restrict (interior S.val.closedInterior)) :=
    (hf_mem0.mono_measure (Measure.restrict_mono (interior_closedInterior_subset hΩc T S.property)
      le_rfl)).sub (memLp_poly_interior S.val pS)
  rw [show (fun x ↦ f x - Function.extend Subtype.val v 0 x) =
      (fun x ↦ f x - pS.val x) +
          (fun x ↦ pS.val x - Function.extend Subtype.val v 0 x) by ext x; simp]
  calc lpNorm _ 2 (volume.restrict (interior S.val.closedInterior))
      ≤ lpNorm (fun x ↦ f x - pS.val x) 2 (volume.restrict (interior S.val.closedInterior)) +
          lpNorm (fun x ↦ pS.val x - Function.extend Subtype.val v 0 x) 2
            (volume.restrict (interior S.val.closedInterior)) := lpNorm_add_le hfp_mem_S one_le_two
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = C_loc * C1 ^ (s + 1) * T.meshSize ^ (s + 1) *
          lpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict U_S) := by
        dsimp [C_loc]; rw [mul_pow]; ring

private lemma exists_lagrangeNodalInterp_smooth_error_le {d : ℕ} (hd : 0 < d)
    {γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (T : SimplicialTriangulation d Ω),
        T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiffOn ℝ (s + 1) f Ω →
          (∀ i ≤ s + 1, MemLp (iteratedFDeriv ℝ i f) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
          ∃ v ∈ T.lagrangeSubmodule r,
            lpNorm (fun x ↦ f x - Function.extend Subtype.val v 0 x) 2
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
              C * T.meshSize ^ (s + 1) *
                lpNorm (iteratedFDeriv ℝ (s + 1) f) 2
                  (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  obtain ⟨C_inv, hCinv, hsimp_inv⟩ := exists_simplex_sup_le_lpNorm hd r
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  let C1 : ℝ := (6 * γ₂) ^ (d + 1) / c_reg ^ d
  let K_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d r) : ℝ) * (r : ℝ) ^ r
  let C_loc : ℝ := 1 + 2 * K_lat * C_inv * Real.sqrt ((γ₂ / c_reg) ^ d)
  let K_ov : ℝ := ((3 * γ₂ + c_reg) / c_reg) ^ d
  let C : ℝ := C_loc * C1 ^ (s + 1) * Real.sqrt K_ov
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Ω hΩ hΩc T hreg f hf hmem ↦ ?_⟩
  have hreg' := hreg; rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff] at hreg'
  have hf_mem0 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hmem 0 (Nat.zero_le _)).congr_norm
      (hf.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      (Filter.Eventually.of_forall fun _ ↦ norm_iteratedFDeriv_zero)
  choose cCenter hcCenter using fun S : {S // S ∈ T.cells} ↦ hreg'.2.2.2.2 S.val S.property
  choose qCell hqCell using fun S : {S // S ∈ T.cells} ↦
    exists_localL2PolyProj (r := r) hΩc T S.property hf_mem0
  let g_f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if hz : ∃ S : {S // S ∈ T.cells}, z ∈ S.val.closedInterior then (qCell hz.choose).val z else 0
  have hg_f : ∀ S : {S // S ∈ T.cells}, ∀ z ∈ S.val.closedInterior,
      ∃ S_z : {S // S ∈ T.cells}, z ∈ S_z.val.closedInterior ∧ g_f z = (qCell S_z).val z :=
    fun S z hz ↦ by
      have hex : ∃ S' : {S // S ∈ T.cells}, z ∈ S'.val.closedInterior := ⟨S, hz⟩
      exact ⟨hex.choose, hex.choose_spec, by dsimp only [g_f]; exact dite_eq_left hex⟩
  let v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) := T.lagrangeNodalInterp hr g_f
  refine ⟨v, T.lagrangeNodalInterp_mem hr g_f, ?_⟩
  have hv_mem : MemLp (Function.extend Subtype.val v 0) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (continuousClosureToL2 Ω hΩ v)).ae_eq (continuousClosureToL2_ae_eq Ω hΩ v)
  let patch : {S // S ∈ T.cells} → Opens (EuclideanSpace ℝ (Fin d)) := fun S ↦
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
      Metric.ball (cCenter S) (3 * γ₂ * T.meshSize), Ω.isOpen.inter Metric.isOpen_ball⟩
  have hpatch_sub : ∀ S : {S // S ∈ T.cells},
      (patch S : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun _ ↦ Set.inter_subset_left
  let err : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - Function.extend Subtype.val v 0 x
  have herr_mem : MemLp err 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hf_mem0.sub hv_mem
  have hderiv_mem : MemLp (iteratedFDeriv ℝ (s + 1) f) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hmem (s + 1) le_rfl
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ‖iteratedFDeriv ℝ (s + 1) f x‖ₑ ^ (2 : ℝ)
  let cStep : ℝ := C_loc * C1 ^ (s + 1) * T.meshSize ^ (s + 1)
  have hcStep_nn : 0 ≤ cStep := by
    have := T.meshSize_pos hd; dsimp [cStep, C_loc, K_lat, C1]; positivity
  have hcell_lint : ∀ S : {S // S ∈ T.cells},
      ∫⁻ x in interior S.val.closedInterior, ‖err x‖ₑ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (cStep ^ 2) * ∫⁻ x in (patch S : Set _), F x ∂volume := fun S ↦ by
    have herr_S : MemLp err 2 (volume.restrict (interior S.val.closedInterior)) :=
      herr_mem.mono_measure
        (Measure.restrict_mono (interior_closedInterior_subset hΩc T S.property) le_rfl)
    have hF_S : MemLp (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict (patch S : Set _)) :=
      hderiv_mem.mono_measure (Measure.restrict_mono (hpatch_sub S) le_rfl)
    have hbd_enn : eLpNorm err 2 (volume.restrict (interior S.val.closedInterior)) ≤
        ENNReal.ofReal cStep *
          eLpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict (patch S : Set _)) := by
      rw [← ENNReal.ofReal_toReal herr_S.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal hF_S.eLpNorm_ne_top, ← ENNReal.ofReal_mul hcStep_nn]
      exact ENNReal.ofReal_le_ofReal (cell_nodal_error_bound hd hr hs hΩ hΩc hreg hCinv
        hsimp_inv cCenter hcCenter hf hmem hf_mem0 qCell hqCell g_f hg_f v hv_mem
        (fun S' x hx _ ↦ T.lagrangeNodalInterp_apply_of_mem hr g_f S'.property
            (interior_subset hx)) S)
    have hpow2 := ENNReal.rpow_le_rpow hbd_enn (by norm_num : (0 : ℝ) ≤ 2)
    rwa [eLpNorm_sq_eq_lintegral herr_S.aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      eLpNorm_sq_eq_lintegral hF_S.aestronglyMeasurable,
      ENNReal.ofReal_rpow_of_nonneg hcStep_nn (by norm_num), Real.rpow_two] at hpow2
  have hsum_cells : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖err x‖ₑ ^ (2 : ℝ) ∂volume =
      ∑ S ∈ T.cells.attach, ∫⁻ x in interior S.val.closedInterior, ‖err x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [measure_restrict_eq_biUnion_interior hd hΩc T,
      MeasureTheory.lintegral_biUnion_finset T.pairwise_disjoint_interior
        fun _ _ ↦ isOpen_interior.measurableSet]
    exact (Finset.sum_attach T.cells fun S ↦
      ∫⁻ x in interior S.closedInterior, ‖err x‖ₑ ^ (2 : ℝ) ∂volume).symm
  have hF_meas : AEMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hderiv_mem.aestronglyMeasurable.eNorm).pow_const 2
  have hsum_patches : ∑ S ∈ T.cells.attach, ∫⁻ x in (patch S : Set _), F x ∂volume ≤
      ENNReal.ofReal K_ov * ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x ∂volume := by
    have hrew : ∀ S : {S // S ∈ T.cells}, ∫⁻ x in (patch S : Set _), F x ∂volume =
        ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (patch S : Set (EuclideanSpace ℝ (Fin d))).indicator F x ∂volume := fun S ↦ by
      rw [← MeasureTheory.lintegral_indicator (patch S).isOpen.measurableSet,
        ← MeasureTheory.lintegral_indicator Ω.isOpen.measurableSet, Set.indicator_indicator,
        Set.inter_eq_right.mpr (hpatch_sub S)]
    simp_rw [hrew]
    rw [← lintegral_finset_sum_ae _ fun S _ ↦ hF_meas.indicator (patch S).isOpen.measurableSet]
    calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ S ∈ T.cells.attach, (patch S : Set _).indicator F x ∂volume
        ≤ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal K_ov * F x ∂volume := by
          refine MeasureTheory.lintegral_mono fun x ↦ ?_
          let Fx := T.cells.attach.filter (fun S ↦ x ∈ (patch S : Set _))
          have hsum_ind : ∑ S ∈ T.cells.attach,
              (patch S : Set (EuclideanSpace ℝ (Fin d))).indicator F x =
              (Fx.card : ℝ≥0∞) * F x := by
            simp only [Set.indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul, Fx]
          rw [hsum_ind, ← ENNReal.ofReal_natCast]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (overlap_count_le hd T hreg cCenter hcCenter x Fx
              fun S hS ↦ (Finset.mem_filter.mp hS).2.2)) bot_le
      _ = ENNReal.ofReal K_ov * ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x ∂volume :=
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  let Ctot : ℝ := C * T.meshSize ^ (s + 1)
  have hCtot_nn : 0 ≤ Ctot := mul_nonneg hC_pos.le (pow_nonneg (T.meshSize_pos hd).le _)
  have hΩ_sq : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖err x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (Ctot ^ 2) * ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x ∂volume := calc
    _ = ∑ S ∈ T.cells.attach,
          ∫⁻ x in interior S.val.closedInterior, ‖err x‖ₑ ^ (2 : ℝ) ∂volume := hsum_cells
    _ ≤ ∑ S ∈ T.cells.attach,
          ENNReal.ofReal (cStep ^ 2) * ∫⁻ x in (patch S : Set _), F x ∂volume :=
        Finset.sum_le_sum fun S _ ↦ hcell_lint S
    _ = ENNReal.ofReal (cStep ^ 2) *
          ∑ S ∈ T.cells.attach, ∫⁻ x in (patch S : Set _), F x ∂volume :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (cStep ^ 2) *
          (ENNReal.ofReal K_ov * ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x ∂volume) :=
        mul_le_mul_of_nonneg_left hsum_patches bot_le
    _ = ENNReal.ofReal (Ctot ^ 2) * ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x ∂volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg cStep)]
        congr 2; dsimp [Ctot, C, cStep]; simp only [mul_pow]
        rw [Real.sq_sqrt (by dsimp [K_ov]; positivity)]; ring
  rw [← eLpNorm_sq_eq_lintegral herr_mem.aestronglyMeasurable,
    show (∫⁻ x in (Ω : Set _), F x ∂volume) =
      (eLpNorm (iteratedFDeriv ℝ (s + 1) f) 2 (volume.restrict (Ω : Set _))) ^ (2 : ℝ) from
      (eLpNorm_sq_eq_lintegral hderiv_mem.aestronglyMeasurable).symm] at hΩ_sq
  have hpow_half := ENNReal.rpow_le_rpow hΩ_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg Ctot) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hCtot_nn] at hpow_half
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hderiv_mem.eLpNorm_ne_top) hpow_half
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCtot_nn] at htr
  simpa only [lpNorm, err, Ctot, mul_assoc] using htr

end SimplicialErrorAux

/-! ### 4. General $H^{s+1}(\Omega)$ Error Theorems, Corollaries, and Non-Vacuity Witness -/

section ProjectionErrorTheorems

/-- Optimal $O(h^{s+1})$ $L^2(\Omega)$-projection error estimate in terms of the $H^{s+1}(\Omega)$
seminorm for conforming degree-`r` simplicial Lagrange spaces on bounded convex open domains. -/
theorem SimplicialTriangulation.exists_lagrangeL2Proj_error_le {d : ℕ} (hd : 0 < d)
    {γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (T : SimplicialTriangulation d Ω),
        T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
        ∀ u : TauCeti.Wkp volume Ω 2 (s + 1),
          ‖TauCeti.Wkp.value (s + 1) u -
            T.lagrangeL2Proj hΩ r (TauCeti.Wkp.value (s + 1) u)‖ ≤
            C * T.meshSize ^ (s + 1) * sobolevSeminorm Ω (s + 1) (s + 1) le_rfl u := by
  obtain ⟨C, hC, hsmooth⟩ := exists_lagrangeNodalInterp_smooth_error_le hd hγ₁ hγ₁₂ hcreg r s hr hs
  refine ⟨C, hC, fun Ω hΩ hΩc T hreg u ↦ ?_⟩
  obtain ⟨vseq, fseq, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := Ω) (p := 2) (by norm_num) (s + 1) u
  have hstep : ∀ j : ℕ, ‖TauCeti.Wkp.value (s + 1) (vseq j) -
        T.lagrangeL2Proj hΩ r (TauCeti.Wkp.value (s + 1) (vseq j))‖ ≤
        C * T.meshSize ^ (s + 1) * sobolevSeminorm Ω (s + 1) (s + 1) le_rfl (vseq j) := fun j ↦ by
    have hfj : ContDiffOn ℝ (s + 1) (fseq j) Ω := (hf j).of_le (by simp)
    have hmemj : ∀ i ≤ s + 1, MemLp (iteratedFDeriv ℝ i (fseq j)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i hi ↦
      TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn (s + 1) (vseq j) hfj (hvf j) i hi
    obtain ⟨w, hw_mem, hw_bd⟩ := hsmooth Ω hΩ hΩc T hreg (fseq j) hfj hmemj
    have hval_eq : ‖TauCeti.Wkp.value (s + 1) (vseq j) - continuousClosureToL2 Ω hΩ w‖ =
        lpNorm (fun x ↦ fseq j x - Function.extend Subtype.val w 0 x) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [Lp.norm_def, lpNorm]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (s + 1) (vseq j))
          (continuousClosureToL2 Ω hΩ w), hvf j, continuousClosureToL2_ae_eq Ω hΩ w]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    calc ‖TauCeti.Wkp.value (s + 1) (vseq j) -
            T.lagrangeL2Proj hΩ r (TauCeti.Wkp.value (s + 1) (vseq j))‖
        ≤ ‖TauCeti.Wkp.value (s + 1) (vseq j) - continuousClosureToL2 Ω hΩ w‖ :=
          T.norm_sub_lagrangeL2Proj_le hΩ r (TauCeti.Wkp.value (s + 1) (vseq j))
            ((T.mem_lagrangeL2Submodule_iff hΩ).mpr ⟨w, hw_mem, rfl⟩)
      _ = lpNorm (fun x ↦ fseq j x - Function.extend Subtype.val w 0 x) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hval_eq
      _ ≤ C * T.meshSize ^ (s + 1) *
            lpNorm (iteratedFDeriv ℝ (s + 1) (fseq j)) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hw_bd
      _ = C * T.meshSize ^ (s + 1) * sobolevSeminorm Ω (s + 1) (s + 1) le_rfl (vseq j) := by
          rw [sobolevSeminorm_of_contDiffOn Ω (s + 1) (s + 1) le_rfl (vseq j) hfj (hvf j)]
  let errMap : TauCeti.Wkp volume Ω 2 (s + 1) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (ContinuousLinearMap.id ℝ _ - T.lagrangeL2Proj hΩ r).comp (TauCeti.Wkp.valueL (s + 1))
  have herr_eq : ∀ w : TauCeti.Wkp volume Ω 2 (s + 1),
      TauCeti.Wkp.value (s + 1) w - T.lagrangeL2Proj hΩ r (TauCeti.Wkp.value (s + 1) w) =
        errMap w := fun w ↦ by
    rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      TauCeti.Wkp.valueL_apply]
  exact le_of_tendsto_of_tendsto
    (by simp_rw [herr_eq]; exact (errMap.continuous.norm.tendsto u).comp hvlim)
    (tendsto_const_nhds.mul
      (((continuous_sobolevSeminorm Ω (s + 1) (s + 1) le_rfl).tendsto u).comp hvlim))
    (Filter.Eventually.of_forall hstep)

/-- Full $H^{s+1}(\Omega)$-norm $L^2(\Omega)$-projection error estimate. -/
theorem SimplicialTriangulation.exists_lagrangeL2Proj_norm_error_le {d : ℕ} (hd : 0 < d)
    {γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (T : SimplicialTriangulation d Ω),
        T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
        ∀ u : TauCeti.Wkp volume Ω 2 (s + 1),
          ‖TauCeti.Wkp.value (s + 1) u -
            T.lagrangeL2Proj hΩ r (TauCeti.Wkp.value (s + 1) u)‖ ≤
            C * T.meshSize ^ (s + 1) * ‖u‖ := by
  obtain ⟨C, hC, hbd⟩ :=
    SimplicialTriangulation.exists_lagrangeL2Proj_error_le hd hγ₁ hγ₁₂ hcreg r s hr hs
  exact ⟨C, hC, fun Ω hΩ hΩc T hreg u ↦ (hbd Ω hΩ hΩc T hreg u).trans (mul_le_mul_of_nonneg_left
    (sobolevSeminorm_le_norm Ω (s + 1) (s + 1) le_rfl u)
    (mul_nonneg hC.le (pow_nonneg (T.meshSize_pos hd).le _)))⟩

/-- Explicit $O(N^{-(s+1)})$ $L^2$-projection error estimate for `uniformIntervalTriangulation`. -/
theorem exists_uniformIntervalTriangulation_lagrangeL2Proj_error_le
    {a b : Fin 1 → ℝ} (hab : a 0 < b 0) (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume (openBox a b) 2 (s + 1)),
      ‖TauCeti.Wkp.value (s + 1) u -
        (uniformIntervalTriangulation hab hN).lagrangeL2Proj
          (isBounded_openBox a b) r (TauCeti.Wkp.value (s + 1) u)‖ ≤
        C * ((N : ℝ)⁻¹) ^ (s + 1) *
          sobolevSeminorm (openBox a b) (s + 1) (s + 1) le_rfl u := by
  obtain ⟨C₀, hC₀, hbd⟩ := SimplicialTriangulation.exists_lagrangeL2Proj_error_le
    (d := 1) one_pos (γ₁ := 1) (γ₂ := 1) (c_reg := 1 / 2) one_pos le_rfl (by norm_num) r s hr hs
  have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
  refine ⟨C₀ * (b 0 - a 0) ^ (s + 1), by positivity, fun {N} hN u ↦ ?_⟩
  obtain ⟨hmesh, hreg⟩ := isQuasiUniformShapeRegular_uniformIntervalTriangulation hab hN
  have h1 := hbd (openBox a b) (isBounded_openBox a b) (convex_openBox a b)
    (uniformIntervalTriangulation hab hN) hreg u
  rw [hmesh, div_eq_mul_inv, mul_pow] at h1; simpa only [mul_assoc] using h1

/-- Explicit $O(h^{s+1})$ $L^2$-projection error estimate for `uniformRectangleTriangulation`. -/
theorem exists_uniformRectangleTriangulation_lagrangeL2Proj_error_le
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume (openBox a b) 2 (s + 1)),
      ‖TauCeti.Wkp.value (s + 1) u -
        (uniformRectangleTriangulation hab hN).lagrangeL2Proj
          (isBounded_openBox a b) r (TauCeti.Wkp.value (s + 1) u)‖ ≤
        C * (uniformRectangleTriangulation hab hN).meshSize ^ (s + 1) *
          sobolevSeminorm (openBox a b) (s + 1) (s + 1) le_rfl u := by
  obtain ⟨γ₁, γ₂, c_reg, hreg⟩ := isQuasiUniformShapeRegular_uniformRectangleTriangulation hab
  have hreg1 := hreg (le_refl 1)
  rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff] at hreg1
  obtain ⟨C, hC, hbd⟩ := SimplicialTriangulation.exists_lagrangeL2Proj_error_le
    (d := 2) (by decide) hreg1.1 hreg1.2.1 hreg1.2.2.1 r s hr hs
  exact ⟨C, hC, fun {N} hN u ↦ hbd (openBox a b) (isBounded_openBox a b) (convex_openBox a b)
    (uniformRectangleTriangulation hab hN) (hreg hN) u⟩

/-- Non-vacuity witness on `(0, 1)^2` with $r = 1$, $s = 1$, $N = 2$, and $u(x) = x_0^2$,
showing both the $L^2$ projection error and the $H^2$ seminorm are strictly positive. -/
theorem exists_lagrangeL2Proj_error_witness :
    ∃ u : TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 2,
      0 < ‖TauCeti.Wkp.value 2 u -
        (uniformRectangleTriangulation (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
          (fun _ ↦ zero_lt_one) (N := 2) (by decide)).lagrangeL2Proj
          (isBounded_openBox 0 1) 1 (TauCeti.Wkp.value 2 u)‖ ∧
      0 < sobolevSeminorm (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 2 le_rfl u := by
  let Q₀ := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
  let T := uniformRectangleTriangulation (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
    (fun _ ↦ zero_lt_one) (N := 2) (by decide)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2
  have hf_mem_poly : f ∈ totalDegreePolySubmodule 2 2 := by
    rw [show f = monomialFun ![2, 0] from by ext x; simp [f, monomialFun_def, Fin.prod_univ_two]]
    exact monomialFun_mem_totalDegreePolySubmodule (by decide)
  let q : coordPolySubmodule (fun _ : Fin 2 ↦ 2) :=
    ⟨f, totalDegreePolySubmodule_le_coordPolySubmodule (p := fun _ ↦ 2) (fun _ ↦ le_rfl)
      hf_mem_poly⟩
  let u := polyToWkp Q₀ (isBounded_openBox 0 1) 2 q
  have herr_pos : 0 < ‖TauCeti.Wkp.value 2 u -
      T.lagrangeL2Proj (isBounded_openBox 0 1) 1 (TauCeti.Wkp.value 2 u)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hmem_L2 : TauCeti.Wkp.value 2 u ∈ T.lagrangeL2Submodule (isBounded_openBox 0 1) 1 :=
      (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm ▸
        T.lagrangeL2Proj_mem (isBounded_openBox 0 1) 1 (TauCeti.Wkp.value 2 u)
    obtain ⟨v, hv_sub, hv_eq⟩ := (T.mem_lagrangeL2Submodule_iff (isBounded_openBox 0 1)).mp hmem_L2
    rw [SimplicialTriangulation.mem_lagrangeSubmodule_iff] at hv_sub
    have hae : ∀ᵐ x ∂volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin 2))),
        Function.extend Subtype.val v 0 x = f x := by
      filter_upwards [continuousClosureToL2_ae_eq Q₀ (isBounded_openBox 0 1) v,
        value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) 2 q] with x h1 h2
      rw [← h1, hv_eq]; exact h2
    obtain ⟨S, hS⟩ := T.nonempty_cells
    obtain ⟨_, _, _, hreg⟩ := isQuasiUniformShapeRegular_uniformRectangleTriangulation
      (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) fun _ ↦ zero_lt_one
    have hreg2 := hreg (by decide : 1 ≤ 2)
    rw [SimplicialTriangulation.isQuasiUniformShapeRegular_iff] at hreg2
    obtain ⟨c_S, hball⟩ := hreg2.2.2.2.2 S hS
    have hS_int_ne : (interior S.closedInterior).Nonempty :=
      ⟨c_S, hball (Metric.mem_ball_self (mul_pos hreg2.2.2.1 (T.meshSize_pos (by decide))))⟩
    have hS_int_sub : interior S.closedInterior ⊆ (Q₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
      interior_closedInterior_subset (convex_openBox 0 1) T hS
    obtain ⟨p, hp_mem, hvp⟩ := hv_sub S hS
    have hae_int : p =ᵐ[volume.restrict (interior S.closedInterior)] f := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_int_sub hae,
        ae_restrict_mem isOpen_interior.measurableSet] with x hx_eq hx_int
      have hxQ := hS_int_sub hx_int
      calc p x = v ⟨x, subset_closure hxQ⟩ :=
            (hvp ⟨x, subset_closure hxQ⟩ (interior_subset hx_int)).symm
        _ = Function.extend Subtype.val v 0 x :=
            (Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hxQ⟩).symm
        _ = f x := hx_eq
    have hp_eq_f : p = f := eq_of_ae_eq_totalDegreePolySubmodule isOpen_interior hS_int_ne
      (totalDegreePolySubmodule_mono (by decide : 1 ≤ 2) hp_mem) hf_mem_poly hae_int
    have hsecond_diff : ∀ q' ∈ totalDegreePolySubmodule 2 1,
        ∀ x : EuclideanSpace ℝ (Fin 2), q' 0 - 2 * q' x + q' (2 • x) = 0 := by
      intro q' hq' x; rw [totalDegreePolySubmodule_def] at hq'
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ih₁ ih₂ ↦ by simp; linarith)
        (fun c _ _ ih₁ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ih₁) hq'
      rintro _ ⟨α, hα, rfl⟩
      have hcase : (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by
        rw [Fin.sum_univ_two] at hα; omega
      rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [monomialFun_def, Fin.prod_univ_two, h0, h1, PiLp.smul_apply]; ring
    have hcontra := hsecond_diff p hp_mem (EuclideanSpace.single 0 (1 : ℝ))
    rw [hp_eq_f] at hcontra; simp [f] at hcontra; norm_num at hcontra
  refine ⟨u, herr_pos, ?_⟩
  obtain ⟨C, hC, hbd⟩ := exists_uniformRectangleTriangulation_lagrangeL2Proj_error_le
    (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one) 1 1 le_rfl le_rfl
  have hle := hbd (N := 2) (by decide) u
  have hpos_C : 0 < C * T.meshSize ^ 2 := mul_pos hC (pow_pos (T.meshSize_pos (by decide)) 2)
  exact lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ by
    rw [h0, mul_zero] at hle; linarith)

end ProjectionErrorTheorems

end FiniteElement

end
