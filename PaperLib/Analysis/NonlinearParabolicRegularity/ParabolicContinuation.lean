module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ScalarTraceHolder
public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuation.Witnesses
public import Mathlib.Analysis.Matrix.Normed
import PaperLib.Analysis.NonlinearParabolicRegularity.CollarRegularity
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InteriorRegularity
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ScalarTraceRegularity
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpatialBootstrap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonlinear Parabolic Regularity, Maximal Continuation, and Global IBVP Existence

Nonlinear parabolic regularity and continuation theory on smooth bounded domains in
`EuclideanSpace ℝ (Fin n)`:
* `lsu_quasilinear_boundary_regularity` and
  `gerhardtLunardi_maximal_parabolic_continuation` (proved under standard Lean axioms)
  together with their global gluing and IBVP existence consequences
  (`global_iteratedFDeriv_bound_of_collar_and_interior`,
  `global_iteratedFDeriv_bound_of_collar_and_interior_convex`,
  `global_iteratedFDeriv_bound_of_collar_and_interior_scalarTrace`,
  `exists_global_smooth_parabolic_ibvp`, `exists_global_smooth_parabolic_ibvp_convex`,
  `exists_global_smooth_parabolic_ibvp_scalarTrace`,
  `exists_global_smooth_parabolic_ibvp_linear_time`,
  `exists_global_smooth_parabolic_ibvp_linear_time_convex`,
  `exists_global_smooth_parabolic_ibvp_linear_time_scalarTrace`);
* the proved Evans–Krylov and Tian–Wang scalar-trace interior regularity theorems
  (`evansKrylov_nonlinear_interior_regularity`, `scalarTrace_nonlinear_interior_regularity`) and
  their corollaries (`evansKrylov_convex_interior_regularity`,
  `quasilinear_interior_regularity`).

Re-exports the de-bundled predicate layer (`PaperLib.Analysis.PDE.ParabolicContinuation.Defs`),
the scalar-trace structure predicate (`EvansKrylov.ScalarTraceHolder`), and the positive
witnesses, Hessian concavity/convexity separation witnesses, linear-in-time shift transfer, and
two-dimensional sharpness counterexamples (`ParabolicContinuation.Witnesses`).

## Main declarations

* Predicates (`PaperLib.Analysis.PDE.ParabolicContinuation.Defs`,
  `EvansKrylov.ScalarTraceHolder`): `quasilinearParabolicOp`,
  `matrixPartialDeriv_quasilinearParabolicOp`, `IsHessianConcaveOn`, `IsHessianConvexOn`,
  `isHessianConcaveOn_quasilinear`, `IsParabolicSolutionOn`, `IsParabolicIBVPSolutionOn`,
  `HasParabolicJetIn`, `IsUniformlyParabolicAlongOn`, `HasParabolicC11BoundOn`,
  `HasParabolicC21BoundOn`, `HasMaximalParabolicContinuation`, `HasScalarTraceStructureOn`,
  `HasScalarTraceStructure`.
* Witnesses, shift & counterexamples (`ParabolicContinuation.Witnesses`): `paraboloidProfile`,
  `abs_exp_neg_sub_le_two_mul_rpow`, `memParabolicHolderC2Beta_paraboloid_global_fin2`,
  `exists_iteratedFDeriv_bound_paraboloid_global_fin2`, paraboloid IBVP/interior/continuation
  witnesses, `exists_isHessianConcaveOn_and_not_isHessianConcaveOn`,
  `exists_isHessianConvexOn_and_not_isHessianConvexOn`,
  `exists_global_smooth_parabolic_ibvp_linear_time_of_shifted`,
  `not_quasilinear_collar_conclusion_outside_collar_fin2`, `oscillatorySingularWave`,
  `singularReactionOp`, `not_interior_holder_bound_singularReactionOp_fin2`, and continuation
  sharpness counterexamples.
* Proved interior regularity & corollaries:
  `evansKrylov_nonlinear_interior_regularity`, `evansKrylov_convex_interior_regularity`,
  `quasilinear_interior_regularity`, `scalarTrace_nonlinear_interior_regularity`.
* Proved boundary/continuation theorems & global consequences:
  `lsu_quasilinear_boundary_regularity`, `gerhardtLunardi_maximal_parabolic_continuation`,
  `global_iteratedFDeriv_bound_of_collar_and_interior`,
  `global_iteratedFDeriv_bound_of_collar_and_interior_convex`,
  `global_iteratedFDeriv_bound_of_collar_and_interior_scalarTrace`,
  `exists_global_smooth_parabolic_ibvp`, `exists_global_smooth_parabolic_ibvp_convex`,
  `exists_global_smooth_parabolic_ibvp_scalarTrace`,
  `exists_global_smooth_parabolic_ibvp_linear_time`,
  `exists_global_smooth_parabolic_ibvp_linear_time_convex`,
  `exists_global_smooth_parabolic_ibvp_linear_time_scalarTrace`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.PDE
open scoped ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}

/-! ### Boundary/continuation theorems and Evans–Krylov interior regularity -/
section BoundaryContinuationAndInterior
/-- **Ladyzhenskaya–Solonnikov–Ural'ceva quasilinear boundary-collar regularity** (LSU 1968,
Ch. V–VI): horizon-independent parabolic `C^{2,β}` and all-order `iteratedFDeriv` bounds on
`(U'_collar ∩ closure Q) × [0, T]` for smooth compatible quasilinear collar solutions on a smooth
bounded domain `Q ⊂ ℝⁿ` (`0 < n`) with `closure U'_collar ∩ closure Q ⊆ U_collar`. -/
theorem lsu_quasilinear_boundary_regularity
    {Q U_collar U'_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar)
    (hsub : closure U'_collar ∩ closure Q ⊆ U_collar)
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁) :
    (∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T > 0, ∀ u,
      (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      IsParabolicIBVPSolutionOn (U_collar ∩ Q) (U_collar ∩ closure Q) (U_collar ∩ frontier Q)
        (quasilinearParabolicOp (fun x _t z p ↦ a x z p) (fun x _t z p ↦ b_ql x z p))
        (fun x _t ↦ g x) u₀ T u →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      HasParabolicC11BoundOn ((U_collar ∩ closure Q) ×ˢ Icc 0 T) M₁ u →
      MemParabolicHolderC2Beta β C₂ ((U'_collar ∩ closure Q) ×ˢ Icc 0 T) u) ∧
    ∀ m, ∃ C_m ≥ 0, ∀ T > 0, ∀ u,
      (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      IsParabolicIBVPSolutionOn (U_collar ∩ Q) (U_collar ∩ closure Q) (U_collar ∩ frontier Q)
        (quasilinearParabolicOp (fun x _t z p ↦ a x z p) (fun x _t z p ↦ b_ql x z p))
        (fun x _t ↦ g x) u₀ T u →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      HasParabolicC11BoundOn ((U_collar ∩ closure Q) ×ˢ Icc 0 T) M₁ u →
      ∀ z ∈ (U'_collar ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  have ha_ent : ∀ i j, ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2 i j) := fun i j ↦
    (LinearMap.toContinuousLinearMap (⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).contDiff.comp ha_sm
  obtain ⟨⟨β, C₂, hβ0, hβ1, hC₂, hc2b⟩, hit⟩ := lsu_quasilinear_boundary_regularity_proof
    hn hQ hU hsub ha_ent ha_symm hb_sm hg_sm hu₀_sm hcompat hlam hLam hM₁
  refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u hsm ⟨hpde, hic, hbc⟩ hpar hc11 ↦
    hc2b T hT u hsm (fun x hx t ht ↦ by rw [qlOp_apply]; exact hpde (x, t) ⟨hx, ht⟩)
      hic hbc hpar (fun x hx t ht ↦ hc11 (x, t) ⟨hx, ht⟩)⟩, fun m ↦ ?_⟩
  obtain ⟨C_m, hCm, hm⟩ := hit m
  exact ⟨C_m, hCm, fun T hT u hsm ⟨hpde, hic, hbc⟩ hpar hc11 z hz ↦
    hm T hT u hsm (fun x hx t ht ↦ by rw [qlOp_apply]; exact hpde (x, t) ⟨hx, ht⟩)
      hic hbc hpar (fun x hx t ht ↦ hc11 (x, t) ⟨hx, ht⟩) z hz⟩

/-- **Evans–Krylov / Krylov–Safonov / Schauder interior parabolic regularity** (Evans 1982,
Krylov 1982, Lieberman 1996, Ch. XIV): positive-time interior and initial-interior parabolic
`C^{2,β}` and all-order `iteratedFDeriv` bounds on compact `K ⊆ U` for smooth Hessian-concave
fully nonlinear uniformly parabolic operators with 2-jet in compact `K_jet ⊆ Ω_jet`. -/
theorem evansKrylov_nonlinear_interior_regularity
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      Ω_jet) (hF_conc : IsHessianConcaveOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    (∀ t₀ T ε, t₀ < T → 0 < ε → t₀ + ε ≤ T →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) ∧
    (∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) := by
  rcases evansKrylov_nonlinear_interior_regularity_core hn hU hK hKU hΩ hΩ_conv hK_jet hK_sub
    hF_sm hF_conc hlam hLam hM₂ with ⟨hpos, hinit⟩
  refine ⟨fun t₀ T ε ht₀T hε htε ↦ ?_, fun u₀ hu₀ T_star hTs ↦ ?_⟩
  · rcases hpos t₀ T ε ht₀T hε htε with ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hm⟩
    exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun u hsm hjet hpde hpar hc2 ↦
        hhold u ⟨hsm, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩⟩,
      fun m ↦ let ⟨C_m, hCm, hbd⟩ := hm m
        ⟨C_m, hCm, fun u hsm hjet hpde hpar hc2 z hz ↦
          hbd u ⟨hsm, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩ z hz⟩⟩
  · rcases hinit u₀ hu₀ T_star hTs with ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hm⟩
    exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u hsm hic hjet hpde hpar hc2 ↦
        hhold T hT u ⟨hsm, hic, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩⟩,
      fun m ↦ let ⟨C_m, hCm, hbd⟩ := hm m
        ⟨C_m, hCm, fun T hT u hsm hic hjet hpde hpar hc2 z hz ↦
          hbd T hT u ⟨hsm, hic, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩ z hz⟩⟩

/-- **Gerhardt–Lunardi short-time existence and maximal continuation alternative** (Lunardi 1995,
Ch. 8; Gerhardt 2006, Ch. 2): short-time smooth existence and maximal continuation on
`closure Q × [0, T_max)` for autonomous smooth nonlinear parabolic IBVPs with smooth compatible
uniformly elliptic initial data. -/
theorem gerhardtLunardi_maximal_parabolic_continuation
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x))) :
    HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet}
      (fun x _t z p r ↦ F x z p r) (fun x _t ↦ g x) u₀ :=
  gerhardtLunardi_maximal_parabolic_continuation_proof hn hQ hΩ hF_sm hU_init hcl_init
    hg_sm hu₀_sm hcompat hjet_init hlam hLam hpar_init

end BoundaryContinuationAndInterior

/-! ### Interior and global gluing / IBVP corollaries -/
section Corollaries

/-! #### Evans–Krylov interior corollaries -/
section InteriorCorollaries
variable {U K : Set (EuclideanSpace ℝ (Fin n))}
  {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
    Matrix (Fin n) (Fin n) ℝ)} {lam₀ Lam₀ M₂ : ℝ}

/-- Convex-in-Hessian counterpart of `evansKrylov_nonlinear_interior_regularity`, obtained by
reflecting `u ↦ -u` and `F_neg(x, t, z, p, R) = -F(x, t, -z, -p, -R)`. -/
theorem evansKrylov_convex_interior_regularity
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      Ω_jet) (hF_conv : IsHessianConvexOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    (∀ t₀ T ε, t₀ < T → 0 < ε → t₀ + ε ≤ T →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) ∧
    (∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) := by
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ →
      _ := fun q ↦ (q.1, q.2.1, -q.2.2.1, -q.2.2.2.1, -q.2.2.2.2)
  have hΦ_sm : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.neg.prodMk (contDiff_snd.snd.snd.fst.neg.prodMk
      contDiff_snd.snd.snd.snd.neg)))
  have hnc : ∀ (s : ℝ) (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ),
      (1 - s) • (-R₁) + s • (-R₂) = -((1 - s) • R₁ + s • R₂) := fun s R₁ R₂ ↦ by
    simp only [smul_neg, neg_add_rev]; abel
  let F_neg : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ := fun x t z p R ↦ -F x t (-z) (-p) (-R)
  have hΩ_neg_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Φ ⁻¹' Ω_jet → (x, t, z, p, R₂) ∈ Φ ⁻¹' Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Φ ⁻¹' Ω_jet :=
    fun x t z p R₁ R₂ h1 h2 hmem1 hmem2 θ hθ ↦ by
      have hseg := hΩ_conv x t (-z) (-p) (-R₁) (-R₂) h1.neg h2.neg hmem1 hmem2 θ hθ
      change (x, t, -z, -p, -((1 - θ) • R₁ + θ • R₂)) ∈ Ω_jet
      rwa [← hnc θ R₁ R₂]
  have hF_neg_conc : IsHessianConcaveOn (Φ ⁻¹' Ω_jet) F_neg :=
    fun x t z p R₁ R₂ h1 h2 hs θ hθ ↦ by
      have hc := hF_conv x t (-z) (-p) (-R₁) (-R₂) h1.neg h2.neg
        (fun s hs' ↦ by rw [hnc s R₁ R₂]; exact hs s hs') θ hθ
      dsimp only [F_neg]; rw [← hnc θ R₁ R₂]; linarith
  have hderiv_neg : ∀ (g : ℝ → ℝ) (t : ℝ), deriv (fun s ↦ -g s) t = -deriv g t :=
    fun g t ↦ congr_fun (deriv.neg' (f := g)) t
  have hgrad_neg : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      gradient (fun y ↦ -f y) x = -gradient f x := fun _ _ ↦ TauCeti.gradient_neg
  have hhess_neg : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      hessianMatrix (fun y ↦ -f y) x = -hessianMatrix f x := hessianMatrix_neg
  have hneg_norm : ∀ (m : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) z,
      ‖iteratedFDeriv ℝ m (uncurry (fun x t ↦ -u x t)) z‖ = ‖iteratedFDeriv ℝ m (uncurry u) z‖ :=
    fun m u z ↦ by
      change ‖iteratedFDeriv ℝ m (-(uncurry u)) z‖ = _; rw [iteratedFDeriv_neg_apply, norm_neg]
  have hjet_neg : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) x t,
      (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet →
      (x, t, -u x t, gradient (fun y ↦ -u y t) x, hessianMatrix (fun y ↦ -u y t) x) ∈
        Φ '' K_jet := fun u x t h ↦
    ⟨_, h, by simp only [Φ, hgrad_neg, hhess_neg]⟩
  have hpde_neg : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) x t,
      deriv (u x) t = F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x) →
      deriv (fun s ↦ -u x s) t =
        F_neg x t (-u x t) (gradient (fun y ↦ -u y t) x) (hessianMatrix (fun y ↦ -u y t) x) :=
    fun u x t h ↦ by
      rw [hderiv_neg, h, hgrad_neg, hhess_neg]; simp [F_neg]
  have hnp : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) x t,
      matrixPartialDeriv (F_neg x t (-u x t) (gradient (fun y ↦ -u y t) x))
          (hessianMatrix (fun y ↦ -u y t) x) =
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) := fun u x t ↦ by
    rw [hgrad_neg, hhess_neg]; dsimp only [F_neg]; simp only [neg_neg]
    simpa [neg_neg] using matrixPartialDeriv_neg_comp_neg
      (F x t (u x t) (gradient (fun y ↦ u y t) x)) (-hessianMatrix (fun y ↦ u y t) x)
  have hc2_neg : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) x t,
      |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
        (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂ →
      |-u x t| + ‖gradient (fun y ↦ -u y t) x‖ + |deriv (fun s ↦ -u x s) t| +
        (∑ i, ∑ j, |hessianMatrix (fun y ↦ -u y t) x i j|) ≤ M₂ := fun u x t h ↦ by
    rw [hgrad_neg, hhess_neg, hderiv_neg, abs_neg, norm_neg, abs_neg]
    simpa [Matrix.neg_apply, abs_neg] using h
  have hEK := evansKrylov_nonlinear_interior_regularity hn hU hK hKU
    (hΩ.preimage hΦ_sm.continuous) hΩ_neg_conv (hK_jet.image hΦ_sm.continuous)
    (by rintro _ ⟨q, hq, rfl⟩; simpa [Φ] using hK_sub hq)
    ((hF_sm.comp hΦ_sm.contDiffOn (fun _ hq ↦ hq)).neg) hF_neg_conc hlam hLam hM₂
  refine ⟨fun t₀ T ε ht₀T hε htε ↦ ?_, fun u₀ hu₀ T_star hTs ↦ ?_⟩
  · rcases hEK.1 t₀ T ε ht₀T hε htε with ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hm⟩
    exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun u hsm hjet hpde hpar hc2 ↦
        memParabolicHolderC2Beta_neg (hhold (fun x t ↦ -u x t) (fun z hz ↦ (hsm z hz).neg)
          (fun z hz ↦ hjet_neg u z.1 z.2 (hjet z hz))
          (fun z hz ↦ hpde_neg u z.1 z.2 (hpde z hz))
          (fun z hz ↦ by dsimp only; rw [hnp]; exact hpar z hz)
          (fun z hz ↦ hc2_neg u z.1 z.2 (hc2 z hz)))⟩,
      fun m ↦ let ⟨C_m, hCm, hbd⟩ := hm m
        ⟨C_m, hCm, fun u hsm hjet hpde hpar hc2 z hz ↦ by
          rw [← hneg_norm m u z]
          exact hbd (fun x t ↦ -u x t) (fun z hz ↦ (hsm z hz).neg)
            (fun z hz ↦ hjet_neg u z.1 z.2 (hjet z hz))
            (fun z hz ↦ hpde_neg u z.1 z.2 (hpde z hz))
            (fun z hz ↦ by dsimp only; rw [hnp]; exact hpar z hz)
            (fun z hz ↦ hc2_neg u z.1 z.2 (hc2 z hz)) z hz⟩⟩
  · rcases hEK.2 (-u₀) (fun x hx ↦ (hu₀ x hx).neg) T_star hTs with
      ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hm⟩
    exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u hsm hic hjet hpde hpar hc2 ↦
        memParabolicHolderC2Beta_neg (hhold T hT (fun x t ↦ -u x t) (fun z hz ↦ (hsm z hz).neg)
          (fun x hx ↦ by simp [hic x hx])
          (fun z hz ↦ hjet_neg u z.1 z.2 (hjet z hz))
          (fun z hz ↦ hpde_neg u z.1 z.2 (hpde z hz))
          (fun z hz ↦ by dsimp only; rw [hnp]; exact hpar z hz)
          (fun z hz ↦ hc2_neg u z.1 z.2 (hc2 z hz)))⟩,
      fun m ↦ let ⟨C_m, hCm, hbd⟩ := hm m
        ⟨C_m, hCm, fun T hT u hsm hic hjet hpde hpar hc2 z hz ↦ by
          rw [← hneg_norm m u z]
          exact hbd T hT (fun x t ↦ -u x t) (fun z hz ↦ (hsm z hz).neg)
            (fun x hx ↦ by simp [hic x hx])
            (fun z hz ↦ hjet_neg u z.1 z.2 (hjet z hz))
            (fun z hz ↦ hpde_neg u z.1 z.2 (hpde z hz))
            (fun z hz ↦ by dsimp only; rw [hnp]; exact hpar z hz)
            (fun z hz ↦ hc2_neg u z.1 z.2 (hc2 z hz)) z hz⟩⟩

/-- Quasilinear specialization of `evansKrylov_nonlinear_interior_regularity`: every smooth
quasilinear parabolic operator is affine (hence concave) in `R`, yielding interior and
initial-interior `C^{2,β}` and all-order `iteratedFDeriv` bounds. -/
theorem quasilinear_interior_regularity
    {a : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ × _ ↦ a q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    let F_ql : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ :=
      fun x t z p R ↦ (∑ i, ∑ j, a x t z p i j * R i j) + b_ql x t z p
    (∀ t₀ T ε, t₀ < T → 0 < ε → t₀ + ε ≤ T →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F_ql u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F_ql lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F_ql u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F_ql lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) ∧
    (∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F_ql u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F_ql lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F_ql u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F_ql lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) := by
  intro F_ql
  have hproj : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1)) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd.fst))
  let ev (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact evansKrylov_nonlinear_interior_regularity hn hU hK hKU hΩ hΩ_conv hK_jet hK_sub
    (ContDiff.contDiffOn ((ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((ev i j).contDiff.comp (ha_sm.comp hproj)).mul
        ((ev i j).contDiff.comp contDiff_snd.snd.snd.snd)).add (hb_sm.comp hproj)))
    (isHessianConcaveOn_quasilinear a b_ql) hlam hLam hM₂

/-- **Tian–Wang concavity-free interior parabolic regularity** (Tian–Wang 2015, Krylov–Safonov
1980, Gilbarg–Trudinger Theorem 6.2): positive-time interior and initial-interior parabolic
`C^{2,β}` and all-order `iteratedFDeriv` bounds on compact `K ⊆ U` for smooth scalar-trace fully
nonlinear uniformly parabolic operators (`HasScalarTraceStructureOn Ω_jet F`) with 2-jet in compact
`K_jet ⊆ Ω_jet`, requiring neither Hessian concavity nor Hessian convexity. -/
theorem scalarTrace_nonlinear_interior_regularity
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      Ω_jet) (hF_st : HasScalarTraceStructureOn Ω_jet F)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    (∀ t₀ T ε, t₀ < T → 0 < ε → t₀ + ε ≤ T →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ u,
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        HasParabolicJetIn (U ×ˢ Ioc t₀ T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc t₀ T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Ioc t₀ T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Ioc t₀ T) M₂ u →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) ∧
    (∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        HasParabolicJetIn (U ×ˢ Icc 0 T) K_jet u →
        IsParabolicSolutionOn (U ×ˢ Ioc 0 T) F u →
        IsUniformlyParabolicAlongOn (U ×ˢ Icc 0 T) F lam₀ Lam₀ u →
        HasParabolicC21BoundOn (U ×ˢ Icc 0 T) M₂ u →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) := by
  rcases scalarTrace_nonlinear_interior_regularity_core hn hU hK hKU hΩ hK_jet hK_sub hF_sm hF_st
    hlam hLam hM₂ with ⟨hpos, hinit⟩
  refine ⟨fun t₀ T ε ht₀T hε htε ↦ ?_, fun u₀ hu₀ T_star hTs ↦ ?_⟩
  · rcases hpos t₀ T ε ht₀T hε htε with ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hm⟩
    exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun u hsm hjet hpde hpar hc2 ↦
        hhold u ⟨hsm, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩⟩,
      fun m ↦ let ⟨C_m, hCm, hbd⟩ := hm m
        ⟨C_m, hCm, fun u hsm hjet hpde hpar hc2 z hz ↦
          hbd u ⟨hsm, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩ z hz⟩⟩
  · rcases hinit u₀ hu₀ T_star hTs with ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hm⟩
    exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u hsm hic hjet hpde hpar hc2 ↦
        hhold T hT u ⟨hsm, hic, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
          fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩⟩,
      fun m ↦ let ⟨C_m, hCm, hbd⟩ := hm m
        ⟨C_m, hCm, fun T hT u hsm hic hjet hpde hpar hc2 z hz ↦
          hbd T hT u ⟨hsm, hic, fun x hx t ht ↦ hjet (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hpde (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hpar (x, t) ⟨hx, ht⟩,
            fun x hx t ht ↦ hc2 (x, t) ⟨hx, ht⟩⟩ z hz⟩⟩

end InteriorCorollaries

/-! #### Global gluing and IBVP existence corollaries -/
section GlobalCorollaries
variable {Q U_init U_collar U'_collar : Set (EuclideanSpace ℝ (Fin n))}
  {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
    Matrix (Fin n) (Fin n) ℝ)}
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
  {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T_star lam₀ Lam₀ M₂ lam_init Lam_init : ℝ}

private lemma contDiff_jet5To4 (n : ℕ) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ ↦ (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)) :=
  contDiff_fst.prodMk (contDiff_snd.snd.fst.prodMk
    (contDiff_snd.snd.snd.fst.prodMk contDiff_snd.snd.snd.snd))

private lemma continuous_insertTime (n : ℕ) :
    Continuous (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ) ↦ (p.2.1, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) :=
  continuous_snd.fst.prodMk (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk
    (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd)))

private lemma global_iteratedFDeriv_bound_of_interior_bounds
    {Q U_collar U'_collar : Set (EuclideanSpace ℝ (Fin n))}
    {K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T_star lam₀ Lam₀ M₂ : ℝ} (m : ℕ)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hCol : ∃ C_col ≥ 0, ∀ T > 0, ∀ u,
      (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      IsParabolicIBVPSolutionOn (U_collar ∩ Q) (U_collar ∩ closure Q) (U_collar ∩ frontier Q)
        (quasilinearParabolicOp (fun x _t z p ↦ a x z p) (fun x _t z p ↦ b_ql x z p))
        (fun x _t ↦ g x) u₀ T u →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      HasParabolicC11BoundOn ((U_collar ∩ closure Q) ×ˢ Icc 0 T) M₂ u →
      ∀ z ∈ (U'_collar ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_col)
    (hInt : ∃ C_int ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
      (∀ z ∈ Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ Q, u x 0 = u₀ x) →
      HasParabolicJetIn (Q ×ˢ Icc 0 T)
        ((fun p : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
            Matrix (Fin n) (Fin n) ℝ) ↦ (p.2.1, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) ''
          (Icc 0 T_star ×ˢ K_jet)) u →
      IsParabolicSolutionOn (Q ×ˢ Ioc 0 T) (fun x _t z p r ↦ F x z p r) u →
      IsUniformlyParabolicAlongOn (Q ×ˢ Icc 0 T) (fun x _t z p r ↦ F x z p r) lam₀ Lam₀ u →
      HasParabolicC21BoundOn (Q ×ˢ Icc 0 T) M₂ u →
      ∀ z ∈ (closure Q \ U'_collar) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_int) :
    ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
      (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      (∀ x ∈ Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
        (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∀ z ∈ closure Q ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  rcases hCol with ⟨C_col, hC_col_nn, hC_col⟩
  rcases hInt with ⟨C_int, _, hC_int⟩
  refine ⟨max C_col C_int, le_trans hC_col_nn (le_max_left _ _),
    fun T hT u hu_sm hu_pde hu_ic hu_bc hu_jet hu_par_a hu_par_F hu_c2 z hz ↦ ?_⟩
  by_cases hzU' : z.1 ∈ U'_collar
  · exact (hC_col T hT.1 u (fun w hw ↦ hu_sm w ⟨hw.1.2, hw.2⟩)
      ⟨fun w hw ↦ (hu_pde w.1 hw.1.2 w.2 hw.2).trans (hF_collar w.1 hw.1 _ _ _),
       fun x hx ↦ hu_ic x hx.2, fun x hx t ht ↦ hu_bc x hx.2 t ht⟩
      hu_par_a
      (fun w hw ↦ by
        have hnn : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u y w.2) w.1 i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [hu_c2 w.1 hw.1.2 w.2 hw.2])
      z ⟨⟨hzU', hz.1⟩, hz.2⟩).trans (le_max_left _ _)
  · exact (hC_int T hT u (fun w hw ↦ hu_sm w ⟨subset_closure hw.1, hw.2⟩)
      (fun x hx ↦ hu_ic x (subset_closure hx))
      (fun w hw ↦ ⟨(w.2, (w.1, u w.1 w.2, gradient (fun y ↦ u y w.2) w.1,
        hessianMatrix (fun y ↦ u y w.2) w.1)),
        ⟨⟨hw.2.1, hw.2.2.trans hT.2⟩, hu_jet w.1 (subset_closure hw.1) w.2 hw.2⟩, rfl⟩)
      (fun w hw ↦ hu_pde w.1 hw.1 w.2 hw.2)
      (fun w hw ↦ hu_par_F w.1 hw.1 w.2 hw.2)
      (fun w hw ↦ hu_c2 w.1 (subset_closure hw.1) w.2 hw.2)
      z ⟨⟨hz.1, hzU'⟩, hz.2⟩).trans (le_max_right _ _)

private lemma exists_global_smooth_parabolic_ibvp_of_gluing
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmax : HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet}
      (fun x _t z p r ↦ F x z p r) (fun x _t ↦ g x) u₀)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K_jet lam₀ Lam₀ M₂,
      IsCompact K_jet ∧ K_jet ⊆ Ω_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ u, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂)
    (hglue : ∀ {K_jet} {T_star lam₀ Lam₀ M₂ : ℝ},
      IsCompact K_jet → K_jet ⊆ Ω_jet → 0 < T_star → 0 < lam₀ → lam₀ ≤ Lam₀ → 0 ≤ M₂ →
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ closure Q ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x := by
  rcases hmax with ⟨T_max, u, _, hu_sm, hu_jet, hu_pde, hu_ic, hu_bc, halt⟩
  have hT_top : T_max = ⊤ := halt fun T_star hTs hTs_eq ↦ by
    rcases hapriori T_star hTs with
      ⟨K_jet, lam₀, Lam₀, M₂, hK_comp, hK_sub, hlam, hLam, hM₂, hap⟩
    have hlt : ∀ {T s : ℝ}, T < T_star → s ∈ Icc 0 T → ENNReal.ofReal s < T_max :=
      fun hT_lt hs ↦ hTs_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hTs).mpr (hs.2.trans_lt hT_lt)
    have h_on_T := fun (T : ℝ) (hT0 : 0 < T) (hT_lt : T < T_star) ↦
      hap T ⟨hT0, hT_lt.le⟩ u (fun z hz ↦ hu_sm z.1 hz.1 z.2 hz.2.1 (hlt hT_lt hz.2))
        (fun x hx t ht ↦ hu_jet x hx t ht.1 (hlt hT_lt ht))
        (fun x hx t ht ↦ hu_pde x hx t ht.1 (hlt hT_lt ⟨ht.1.le, ht.2⟩)) hu_ic
        (fun x hx t ht ↦ hu_bc x hx t ht.1 (hlt hT_lt ht))
    refine ⟨⟨_ '' (Icc 0 T_star ×ˢ K_jet),
        (isCompact_Icc.prod hK_comp).image (continuous_insertTime n),
        by rintro _ ⟨⟨_, q⟩, ⟨_, hq⟩, rfl⟩; exact hK_sub hq, fun z hz ↦
        ⟨(z.2, (z.1, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
          hessianMatrix (fun y ↦ u y z.2) z.1)), ⟨⟨hz.2.1, hz.2.2.le⟩,
          (h_on_T ((z.2 + T_star) / 2) (by linarith [hz.2.1]) (by linarith [hz.2.2])).1 z.1 hz.1
            z.2 ⟨hz.2.1, by linarith [hz.2.2]⟩⟩, rfl⟩⟩,
      ⟨lam₀, Lam₀, hlam, hLam, fun z hz ↦
        (h_on_T ((z.2 + T_star) / 2) (by linarith [hz.2.1]) (by linarith [hz.2.2])).2.2.1 z.1 hz.1
          z.2 ⟨hz.2.1, by linarith [hz.2.2]⟩⟩, fun m _ ↦ ?_⟩
    rcases hglue hK_comp hK_sub hTs hlam hLam hM₂ m with ⟨C_m, hCm_nn, hCm⟩
    refine ⟨C_m, hCm_nn, fun x hx t ht ↦ ?_⟩
    have hT0 : 0 < (t + T_star) / 2 := by linarith [ht.1]
    have hT_lt : (t + T_star) / 2 < T_star := by linarith [ht.2]
    rcases h_on_T ((t + T_star) / 2) hT0 hT_lt with ⟨hjetT, hpar_a, hpar_F, hc2⟩
    exact hCm ((t + T_star) / 2) ⟨hT0, hT_lt.le⟩ u
      (fun z hz ↦ hu_sm z.1 hz.1 z.2 hz.2.1 (hlt hT_lt hz.2))
      (fun y hy s hs ↦ hu_pde y hy s hs.1 (hlt hT_lt ⟨hs.1.le, hs.2⟩)) hu_ic
      (fun y hy s hs ↦ hu_bc y hy s hs.1 (hlt hT_lt hs)) hjetT hpar_a
      (fun y hy s hs ↦ hpar_F y (subset_closure hy) s hs) hc2 (x, t) ⟨hx, ht.1, by linarith [ht.2]⟩
  exact ⟨u, fun x hx t ht ↦ hu_sm x hx t ht (hT_top ▸ ENNReal.ofReal_lt_top),
    fun x hx t ht ↦ hu_jet x hx t ht (hT_top ▸ ENNReal.ofReal_lt_top),
    fun x hx t ht ↦ hu_pde x hx t ht (hT_top ▸ ENNReal.ofReal_lt_top), hu_ic,
    fun x hx t ht ↦ hu_bc x hx t ht (hT_top ▸ ENNReal.ofReal_lt_top)⟩

private lemma exists_global_smooth_parabolic_ibvp_linear_time_of_autonomous
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω₀_jet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    {U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K₀_jet lam₀ Lam₀ M₂,
      IsCompact K₀_jet ∧ K₀_jet ⊆ Ω₀_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ v, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω₀_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F₀ x (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x) - c) →
        (∀ x ∈ closure Q, v x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ K₀_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a₀ x (gradient (fun y ↦ v y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F₀ x (gradient (fun y ↦ v y t) x))
            (hessianMatrix (fun y ↦ v y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |v x t| + ‖gradient (fun y ↦ v y t) x‖ +
          |deriv (v x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ v y t) x i j|) ≤ M₂)
    (hshift_ibvp : (∀ T_star : ℝ, 0 < T_star → ∃ K_jet lam₀ Lam₀ M₂,
        IsCompact K_jet ∧
        K_jet ⊆ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
          Matrix (Fin n) (Fin n) ℝ ↦ (q.1, q.2.2.1, q.2.2.2)) ⁻¹' Ω₀_jet ∧
        0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
        ∀ T ∈ Ioc 0 T_star, ∀ u, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
          (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
            (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈
              (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
                Matrix (Fin n) (Fin n) ℝ ↦ (q.1, q.2.2.1, q.2.2.2)) ⁻¹' Ω₀_jet) →
          (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
            F₀ x (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x) - c) →
          (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
          (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
            (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
            IsUniformlyParabolicMatrix lam₀ Lam₀ (a₀ x (gradient (fun y ↦ u y t) x))) ∧
          (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (fun r ↦ F₀ x (gradient (fun y ↦ u y t) x) r - c)
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
            |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry v) (x, t)) ∧
        (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
          (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
              Matrix (Fin n) (Fin n) ℝ ↦ (q.1, q.2.2.1, q.2.2.2)) ⁻¹' Ω₀_jet) ∧
        (∀ x ∈ Q, ∀ t, 0 < t → deriv (v x) t =
          F₀ x (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x) - c) ∧
        (∀ x ∈ closure Q, v x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → v x t = g x) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω₀_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t →
        deriv (u x) t = F₀ x (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x + c * t := by
  have hmp_sub : ∀ x p R, matrixPartialDeriv (fun r ↦ F₀ x p r - c) R =
      matrixPartialDeriv (F₀ x p) R := fun _ _ _ ↦ by simp [sub_eq_add_neg]
  have hins₀ : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ) ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) :=
    continuous_snd.fst.prodMk (continuous_fst.prodMk
      (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd))
  rcases hshift_ibvp fun T_star hTs ↦ by
      rcases hapriori T_star hTs with
        ⟨K₀_jet, lam₀, Lam₀, M₂, hK₀_comp, hK₀_sub, hlam, hLam, hM₂, hap⟩
      refine ⟨_ '' (Icc (-M₂) M₂ ×ˢ K₀_jet), lam₀, Lam₀, M₂,
        (isCompact_Icc.prod hK₀_comp).image hins₀,
        by rintro _ ⟨⟨_, q⟩, ⟨_, hq⟩, rfl⟩; exact hK₀_sub hq, hlam, hLam, hM₂,
        fun T hT v hv_sm hv_jet hv_pde hv_ic hv_bc ↦ ?_⟩
      rcases hap T hT v hv_sm hv_jet hv_pde hv_ic hv_bc with ⟨hK₀, hpa, hpF, hc2⟩
      refine ⟨fun x hx t ht ↦ ⟨(v x t, (x, gradient (fun y ↦ v y t) x,
          hessianMatrix (fun y ↦ v y t) x)), ⟨abs_le.mp ?_, hK₀ x hx t ht⟩, rfl⟩,
        hpa, fun x hx t ht ↦ by rw [hmp_sub]; exact hpF x hx t ht, hc2⟩
      have hnn : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y ↦ v y t) x i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [hc2 x hx t ht, norm_nonneg (gradient (fun y ↦ v y t) x),
        abs_nonneg (deriv (v x) t)] with ⟨v, hv_sm, hv_jet, hv_pde, hv_ic, hv_bc⟩
  exact exists_global_smooth_parabolic_ibvp_linear_time_of_shifted c hv_sm hv_jet hv_pde hv_ic hv_bc

/-- Collar-and-interior global all-order derivative gluing: combining
`lsu_quasilinear_boundary_regularity` on `(U_collar, U'_collar)` (`frontier Q ⊆ U'_collar`) with
`evansKrylov_nonlinear_interior_regularity` on `closure Q \ U'_collar ⊆ Q`. -/
theorem global_iteratedFDeriv_bound_of_collar_and_interior
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar) (hU' : IsOpen U'_collar)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, z, p, R₁) ∈ Ω_jet → (x, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_comp : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_conc : IsHessianConcaveOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet} (fun x _t z p r ↦ F x z p r))
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) (hu₀_col : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hu₀_Q : ∀ x ∈ Q, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hTs : 0 < T_star) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (m : ℕ) :
    ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
      (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      (∀ x ∈ Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
        (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∀ z ∈ closure Q ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  have hπ_sm := contDiff_jet5To4 n
  exact global_iteratedFDeriv_bound_of_interior_bounds m hF_collar
    ((lsu_quasilinear_boundary_regularity hn hQ hU hsub_col ha_sm ha_symm hb_sm hg_sm
      hu₀_col hcompat_collar hlam hLam hM₂).2 m)
    (((evansKrylov_nonlinear_interior_regularity hn hQ.isOpen (hQ.isCompact_closure.diff hU')
      (fun x ⟨hcl, hnot⟩ ↦ by_contra fun hQ' ↦ hnot (hcov ⟨hcl, by rwa [hQ.isOpen.interior_eq]⟩))
      (hΩ.preimage hπ_sm.continuous)
      (fun x _ z p R₁ R₂ h1 h2 hm1 hm2 θ hθ ↦ hΩ_conv x z p R₁ R₂ h1 h2 hm1 hm2 θ hθ)
      ((isCompact_Icc.prod hK_comp).image (continuous_insertTime n))
      (by rintro _ ⟨⟨_, q⟩, ⟨_, hq⟩, rfl⟩; exact hK_sub hq)
      (hF_sm.comp hπ_sm.contDiffOn (fun _ hq ↦ hq)) hF_conc hlam hLam hM₂).2
      u₀ hu₀_Q T_star hTs).2 m)

/-- Convex-in-Hessian counterpart of `global_iteratedFDeriv_bound_of_collar_and_interior`,
combining `lsu_quasilinear_boundary_regularity` on `(U_collar, U'_collar)`
(`frontier Q ⊆ U'_collar`) with `evansKrylov_convex_interior_regularity` on
`closure Q \ U'_collar ⊆ Q`. -/
theorem global_iteratedFDeriv_bound_of_collar_and_interior_convex
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar) (hU' : IsOpen U'_collar)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, z, p, R₁) ∈ Ω_jet → (x, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_comp : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_conv : IsHessianConvexOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet} (fun x _t z p r ↦ F x z p r))
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) (hu₀_col : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hu₀_Q : ∀ x ∈ Q, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hTs : 0 < T_star) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (m : ℕ) :
    ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
      (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      (∀ x ∈ Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
        (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∀ z ∈ closure Q ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  have hπ_sm := contDiff_jet5To4 n
  exact global_iteratedFDeriv_bound_of_interior_bounds m hF_collar
    ((lsu_quasilinear_boundary_regularity hn hQ hU hsub_col ha_sm ha_symm hb_sm hg_sm
      hu₀_col hcompat_collar hlam hLam hM₂).2 m)
    (((evansKrylov_convex_interior_regularity hn hQ.isOpen (hQ.isCompact_closure.diff hU')
      (fun x ⟨hcl, hnot⟩ ↦ by_contra fun hQ' ↦ hnot (hcov ⟨hcl, by rwa [hQ.isOpen.interior_eq]⟩))
      (hΩ.preimage hπ_sm.continuous)
      (fun x _ z p R₁ R₂ h1 h2 hm1 hm2 θ hθ ↦ hΩ_conv x z p R₁ R₂ h1 h2 hm1 hm2 θ hθ)
      ((isCompact_Icc.prod hK_comp).image (continuous_insertTime n))
      (by rintro _ ⟨⟨_, q⟩, ⟨_, hq⟩, rfl⟩; exact hK_sub hq)
      (hF_sm.comp hπ_sm.contDiffOn (fun _ hq ↦ hq)) hF_conv hlam hLam hM₂).2
      u₀ hu₀_Q T_star hTs).2 m)

/-- Global smooth nonlinear parabolic IBVP existence on `closure Q × [0, ∞)` from finite-horizon
a priori compact-jet, uniform-parabolicity, and `C^{2;1}` bounds. -/
theorem exists_global_smooth_parabolic_ibvp
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, z, p, R₁) ∈ Ω_jet → (x, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_conc : IsHessianConcaveOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet} (fun x _t z p r ↦ F x z p r))
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_init : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam_init : 0 < lam_init) (hLam_init : lam_init ≤ Lam_init)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_init Lam_init
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hU : IsOpen U_collar) (hU' : IsOpen U'_collar) (hU_sub : U_collar ⊆ U_init)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K_jet lam₀ Lam₀ M₂,
      IsCompact K_jet ∧ K_jet ⊆ Ω_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ u, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x :=
  exists_global_smooth_parabolic_ibvp_of_gluing
    (gerhardtLunardi_maximal_parabolic_continuation hn hQ hΩ hF_sm hU_init hcl_init
      hg_sm hu₀_sm hcompat_init hjet_init hlam_init hLam_init hpar_init)
    hapriori
    (fun hK_comp hK_sub hTs hlam hLam hM₂ m ↦
      global_iteratedFDeriv_bound_of_collar_and_interior hn hQ hU hU' hsub_col hcov hΩ
        hΩ_conv hK_comp hK_sub hF_sm hF_conc ha_sm ha_symm hb_sm (fun x hx ↦ hg_sm x (hU_sub hx))
        (fun x hx ↦ hu₀_sm x (hU_sub hx)) (fun x hx ↦ hu₀_sm x (hcl_init (subset_closure hx)))
        hcompat_collar hF_collar hTs hlam hLam hM₂ m)

/-- Convex-in-Hessian counterpart of `exists_global_smooth_parabolic_ibvp`: global smooth
nonlinear parabolic IBVP existence on `closure Q × [0, ∞)` from finite-horizon a priori
compact-jet, uniform-parabolicity, and `C^{2;1}` bounds. -/
theorem exists_global_smooth_parabolic_ibvp_convex
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, z, p, R₁) ∈ Ω_jet → (x, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_conv : IsHessianConvexOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet} (fun x _t z p r ↦ F x z p r))
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_init : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam_init : 0 < lam_init) (hLam_init : lam_init ≤ Lam_init)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_init Lam_init
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hU : IsOpen U_collar) (hU' : IsOpen U'_collar) (hU_sub : U_collar ⊆ U_init)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K_jet lam₀ Lam₀ M₂,
      IsCompact K_jet ∧ K_jet ⊆ Ω_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ u, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x :=
  exists_global_smooth_parabolic_ibvp_of_gluing
    (gerhardtLunardi_maximal_parabolic_continuation hn hQ hΩ hF_sm hU_init hcl_init
      hg_sm hu₀_sm hcompat_init hjet_init hlam_init hLam_init hpar_init)
    hapriori
    (fun hK_comp hK_sub hTs hlam hLam hM₂ m ↦
      global_iteratedFDeriv_bound_of_collar_and_interior_convex hn hQ hU hU' hsub_col hcov hΩ
        hΩ_conv hK_comp hK_sub hF_sm hF_conv ha_sm ha_symm hb_sm (fun x hx ↦ hg_sm x (hU_sub hx))
        (fun x hx ↦ hu₀_sm x (hU_sub hx)) (fun x hx ↦ hu₀_sm x (hcl_init (subset_closure hx)))
        hcompat_collar hF_collar hTs hlam hLam hM₂ m)

private lemma contDiff_jet4To3 (n : ℕ) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ ↦ (q.1, q.2.2.1, q.2.2.2)) :=
  contDiff_fst.prodMk (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd)

private lemma contDiff_jet3xp (n : ℕ) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      (q.1, q.2.2)) :=
  contDiff_fst.prodMk contDiff_snd.snd

/-- Global smooth nonlinear parabolic IBVP existence with linear-in-time Dirichlet data
`u(x, t) = g(x) + c * t` for a `z`-independent operator `∂_t u = F₀(x, ∇ u, D² u)`. -/
theorem exists_global_smooth_parabolic_ibvp_linear_time
    {Ω₀_jet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ₀ : IsOpen Ω₀_jet)
    (hΩ₀_conv : ∀ x p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, p, R₁) ∈ Ω₀_jet → (x, p, R₂) ∈ Ω₀_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω₀_jet)
    (hF₀_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ ↦ F₀ q.1 q.2.1 q.2.2) Ω₀_jet)
    (hF₀_conc : IsHessianConcaveOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω₀_jet} (fun x _t _z p r ↦ F₀ x p r))
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_init : SatisfiesNonlinearParabolicCompatibility Q U_init
      (fun x _z p r ↦ F₀ x p r - c) g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω₀_jet)
    (hlam_init : 0 < lam_init) (hLam_init : lam_init ≤ Lam_init)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_init Lam_init
      (matrixPartialDeriv (F₀ x (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hU : IsOpen U_collar) (hU' : IsOpen U'_collar) (hU_sub : U_collar ⊆ U_init)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (ha₀_sm : ContDiff ℝ ∞ (fun q : _ × _ ↦ a₀ q.1 q.2)) (ha₀_symm : ∀ x p, (a₀ x p).IsSymm)
    (hb₀_sm : ContDiff ℝ ∞ (fun q : _ × _ ↦ b₀ q.1 q.2))
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x _z p r ↦ (∑ i, ∑ j, a₀ x p i j * r i j) + (b₀ x p - c)) g u₀)
    (hF₀_collar : ∀ x ∈ U_collar ∩ Q, ∀ p r,
      F₀ x p r = (∑ i, ∑ j, a₀ x p i j * r i j) + b₀ x p)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K₀_jet lam₀ Lam₀ M₂,
      IsCompact K₀_jet ∧ K₀_jet ⊆ Ω₀_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ v, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω₀_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F₀ x (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x) - c) →
        (∀ x ∈ closure Q, v x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ K₀_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a₀ x (gradient (fun y ↦ v y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F₀ x (gradient (fun y ↦ v y t) x))
            (hessianMatrix (fun y ↦ v y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |v x t| + ‖gradient (fun y ↦ v y t) x‖ +
          |deriv (v x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ v y t) x i j|) ≤ M₂) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω₀_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t →
        deriv (u x) t = F₀ x (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x + c * t := by
  have hπ₀_sm := contDiff_jet4To3 n
  have hproj_xp := contDiff_jet3xp n
  exact exists_global_smooth_parabolic_ibvp_linear_time_of_autonomous c hapriori
    (exists_global_smooth_parabolic_ibvp (F := fun x _z p r ↦ F₀ x p r - c)
      (a := fun x _z p ↦ a₀ x p) (b_ql := fun x _z p ↦ b₀ x p - c)
      hn hQ (hΩ₀.preimage hπ₀_sm.continuous)
      (fun x _ p R₁ R₂ h1 h2 hm1 hm2 θ hθ ↦ hΩ₀_conv x p R₁ R₂ h1 h2 hm1 hm2 θ hθ)
      ((hF₀_sm.comp hπ₀_sm.contDiffOn (fun _ hq ↦ hq)).sub contDiffOn_const)
      (fun x t z p R₁ R₂ h1 h2 hseg θ hθ ↦ by
        linarith [hF₀_conc x t z p R₁ R₂ h1 h2 hseg θ hθ])
      hU_init hcl_init hg_sm hu₀_sm hcompat_init hjet_init hlam_init hLam_init
      (fun x hx ↦ by simpa [sub_eq_add_neg] using hpar_init x hx)
      hU hU' hU_sub hsub_col hcov (ha₀_sm.comp hproj_xp) (fun x _ p ↦ ha₀_symm x p)
      ((hb₀_sm.comp hproj_xp).sub contDiff_const) hcompat_collar
      (fun x hx _ p r ↦ by rw [hF₀_collar x hx p r]; ring))

/-- Convex-in-Hessian counterpart of `exists_global_smooth_parabolic_ibvp_linear_time`: global
smooth nonlinear parabolic IBVP existence with linear-in-time Dirichlet data
`u(x, t) = g(x) + c * t` for a `z`-independent operator `∂_t u = F₀(x, ∇ u, D² u)`. -/
theorem exists_global_smooth_parabolic_ibvp_linear_time_convex
    {Ω₀_jet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ₀ : IsOpen Ω₀_jet)
    (hΩ₀_conv : ∀ x p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, p, R₁) ∈ Ω₀_jet → (x, p, R₂) ∈ Ω₀_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω₀_jet)
    (hF₀_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ ↦ F₀ q.1 q.2.1 q.2.2) Ω₀_jet)
    (hF₀_conv : IsHessianConvexOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω₀_jet} (fun x _t _z p r ↦ F₀ x p r))
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_init : SatisfiesNonlinearParabolicCompatibility Q U_init
      (fun x _z p r ↦ F₀ x p r - c) g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω₀_jet)
    (hlam_init : 0 < lam_init) (hLam_init : lam_init ≤ Lam_init)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_init Lam_init
      (matrixPartialDeriv (F₀ x (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hU : IsOpen U_collar) (hU' : IsOpen U'_collar) (hU_sub : U_collar ⊆ U_init)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (ha₀_sm : ContDiff ℝ ∞ (fun q : _ × _ ↦ a₀ q.1 q.2)) (ha₀_symm : ∀ x p, (a₀ x p).IsSymm)
    (hb₀_sm : ContDiff ℝ ∞ (fun q : _ × _ ↦ b₀ q.1 q.2))
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x _z p r ↦ (∑ i, ∑ j, a₀ x p i j * r i j) + (b₀ x p - c)) g u₀)
    (hF₀_collar : ∀ x ∈ U_collar ∩ Q, ∀ p r,
      F₀ x p r = (∑ i, ∑ j, a₀ x p i j * r i j) + b₀ x p)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K₀_jet lam₀ Lam₀ M₂,
      IsCompact K₀_jet ∧ K₀_jet ⊆ Ω₀_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ v, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω₀_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F₀ x (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x) - c) →
        (∀ x ∈ closure Q, v x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ K₀_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a₀ x (gradient (fun y ↦ v y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F₀ x (gradient (fun y ↦ v y t) x))
            (hessianMatrix (fun y ↦ v y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |v x t| + ‖gradient (fun y ↦ v y t) x‖ +
          |deriv (v x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ v y t) x i j|) ≤ M₂) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω₀_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t →
        deriv (u x) t = F₀ x (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x + c * t := by
  have hπ₀_sm := contDiff_jet4To3 n; have hproj_xp := contDiff_jet3xp n
  exact exists_global_smooth_parabolic_ibvp_linear_time_of_autonomous c hapriori
    (exists_global_smooth_parabolic_ibvp_convex (F := fun x _z p r ↦ F₀ x p r - c)
      (a := fun x _z p ↦ a₀ x p) (b_ql := fun x _z p ↦ b₀ x p - c) hn hQ
      (hΩ₀.preimage hπ₀_sm.continuous)
      (fun x _ p R₁ R₂ h1 h2 hm1 hm2 θ hθ ↦ hΩ₀_conv x p R₁ R₂ h1 h2 hm1 hm2 θ hθ)
      ((hF₀_sm.comp hπ₀_sm.contDiffOn (fun _ hq ↦ hq)).sub contDiffOn_const)
      (fun x t z p R₁ R₂ h1 h2 hseg θ hθ ↦ by
        linarith [hF₀_conv x t z p R₁ R₂ h1 h2 hseg θ hθ])
      hU_init hcl_init hg_sm hu₀_sm hcompat_init hjet_init hlam_init hLam_init
      (fun x hx ↦ by simpa [sub_eq_add_neg] using hpar_init x hx) hU hU' hU_sub hsub_col hcov
      (ha₀_sm.comp hproj_xp) (fun x _ p ↦ ha₀_symm x p) ((hb₀_sm.comp hproj_xp).sub contDiff_const)
      hcompat_collar (fun x hx _ p r ↦ by rw [hF₀_collar x hx p r]; ring))

/-- Scalar-trace counterpart of `global_iteratedFDeriv_bound_of_collar_and_interior`, combining
`lsu_quasilinear_boundary_regularity` on `(U_collar, U'_collar)` (`frontier Q ⊆ U'_collar`) with
`scalarTrace_nonlinear_interior_regularity` on `closure Q \ U'_collar ⊆ Q` without Hessian
concavity or convexity. -/
theorem global_iteratedFDeriv_bound_of_collar_and_interior_scalarTrace
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar) (hU' : IsOpen U'_collar)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (hΩ : IsOpen Ω_jet) (hK_comp : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_st : HasScalarTraceStructureOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet} (fun x _t z p r ↦ F x z p r))
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) (hu₀_col : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hu₀_Q : ∀ x ∈ Q, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hTs : 0 < T_star) (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (m : ℕ) :
    ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
      (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
        IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
      (∀ x ∈ Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
        (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∀ z ∈ closure Q ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  have hπ_sm := contDiff_jet5To4 n
  exact global_iteratedFDeriv_bound_of_interior_bounds m hF_collar
    ((lsu_quasilinear_boundary_regularity hn hQ hU hsub_col ha_sm ha_symm hb_sm hg_sm
      hu₀_col hcompat_collar hlam hLam hM₂).2 m)
    (((scalarTrace_nonlinear_interior_regularity hn hQ.isOpen (hQ.isCompact_closure.diff hU')
      (fun x ⟨hcl, hnot⟩ ↦ by_contra fun hQ' ↦ hnot (hcov ⟨hcl, by rwa [hQ.isOpen.interior_eq]⟩))
      (hΩ.preimage hπ_sm.continuous)
      ((isCompact_Icc.prod hK_comp).image (continuous_insertTime n))
      (by rintro _ ⟨⟨_, q⟩, ⟨_, hq⟩, rfl⟩; exact hK_sub hq)
      (hF_sm.comp hπ_sm.contDiffOn (fun _ hq ↦ hq)) hF_st hlam hLam hM₂).2
      u₀ hu₀_Q T_star hTs).2 m)

/-- Scalar-trace counterpart of `exists_global_smooth_parabolic_ibvp`: global smooth nonlinear
parabolic IBVP existence on `closure Q × [0, ∞)` from finite-horizon a priori compact-jet,
uniform-parabolicity, and `C^{2;1}` bounds without Hessian concavity or convexity. -/
theorem exists_global_smooth_parabolic_ibvp_scalarTrace
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_st : HasScalarTraceStructureOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet} (fun x _t z p r ↦ F x z p r))
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_init : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam_init : 0 < lam_init) (hLam_init : lam_init ≤ Lam_init)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_init Lam_init
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hU : IsOpen U_collar) (hU' : IsOpen U'_collar) (hU_sub : U_collar ⊆ U_init)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (ha_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ a q.1 q.2.1 q.2.2))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : _ × _ × _ ↦ b_ql q.1 q.2.1 q.2.2))
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hF_collar : ∀ x ∈ U_collar ∩ Q, ∀ z p r,
      F x z p r = (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K_jet lam₀ Lam₀ M₂,
      IsCompact K_jet ∧ K_jet ⊆ Ω_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ u, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ closure Q, u x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → deriv (u x) t =
        F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x :=
  exists_global_smooth_parabolic_ibvp_of_gluing
    (gerhardtLunardi_maximal_parabolic_continuation hn hQ hΩ hF_sm hU_init hcl_init
      hg_sm hu₀_sm hcompat_init hjet_init hlam_init hLam_init hpar_init)
    hapriori
    (fun hK_comp hK_sub hTs hlam hLam hM₂ m ↦
      global_iteratedFDeriv_bound_of_collar_and_interior_scalarTrace hn hQ hU hU' hsub_col hcov hΩ
        hK_comp hK_sub hF_sm hF_st ha_sm ha_symm hb_sm (fun x hx ↦ hg_sm x (hU_sub hx))
        (fun x hx ↦ hu₀_sm x (hU_sub hx)) (fun x hx ↦ hu₀_sm x (hcl_init (subset_closure hx)))
        hcompat_collar hF_collar hTs hlam hLam hM₂ m)

/-- Scalar-trace counterpart of `exists_global_smooth_parabolic_ibvp_linear_time`: global smooth
nonlinear parabolic IBVP existence with linear-in-time Dirichlet data
`u(x, t) = g(x) + c * t` for a `z`-independent operator `∂_t u = F₀(x, ∇ u, D² u)`. -/
theorem exists_global_smooth_parabolic_ibvp_linear_time_scalarTrace
    {Ω₀_jet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ₀ : IsOpen Ω₀_jet)
    (hF₀_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ ↦ F₀ q.1 q.2.1 q.2.2) Ω₀_jet)
    (hF₀_st : HasScalarTraceStructureOn {q : _ × _ × _ × _ × _ |
      (q.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω₀_jet} (fun x _t _z p r ↦ F₀ x p r))
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat_init : SatisfiesNonlinearParabolicCompatibility Q U_init
      (fun x _z p r ↦ F₀ x p r - c) g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω₀_jet)
    (hlam_init : 0 < lam_init) (hLam_init : lam_init ≤ Lam_init)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam_init Lam_init
      (matrixPartialDeriv (F₀ x (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hU : IsOpen U_collar) (hU' : IsOpen U'_collar) (hU_sub : U_collar ⊆ U_init)
    (hsub_col : closure U'_collar ∩ closure Q ⊆ U_collar) (hcov : frontier Q ⊆ U'_collar)
    (ha₀_sm : ContDiff ℝ ∞ (fun q : _ × _ ↦ a₀ q.1 q.2)) (ha₀_symm : ∀ x p, (a₀ x p).IsSymm)
    (hb₀_sm : ContDiff ℝ ∞ (fun q : _ × _ ↦ b₀ q.1 q.2))
    (hcompat_collar : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x _z p r ↦ (∑ i, ∑ j, a₀ x p i j * r i j) + (b₀ x p - c)) g u₀)
    (hF₀_collar : ∀ x ∈ U_collar ∩ Q, ∀ p r,
      F₀ x p r = (∑ i, ∑ j, a₀ x p i j * r i j) + b₀ x p)
    (hapriori : ∀ T_star : ℝ, 0 < T_star → ∃ K₀_jet lam₀ Lam₀ M₂,
      IsCompact K₀_jet ∧ K₀_jet ⊆ Ω₀_jet ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Ioc 0 T_star, ∀ v, (∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω₀_jet) →
        (∀ x ∈ Q, ∀ t ∈ Ioc 0 T, deriv (v x) t =
          F₀ x (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x) - c) →
        (∀ x ∈ closure Q, v x 0 = u₀ x) → (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 T, v x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T,
          (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ K₀_jet) ∧
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a₀ x (gradient (fun y ↦ v y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F₀ x (gradient (fun y ↦ v y t) x))
            (hessianMatrix (fun y ↦ v y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, |v x t| + ‖gradient (fun y ↦ v y t) x‖ +
          |deriv (v x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ v y t) x i j|) ≤ M₂) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω₀_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t →
        deriv (u x) t = F₀ x (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧ ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x + c * t :=
  let hπ₀_sm := contDiff_jet4To3 n; let hproj_xp := contDiff_jet3xp n
  exists_global_smooth_parabolic_ibvp_linear_time_of_autonomous c hapriori
    (exists_global_smooth_parabolic_ibvp_scalarTrace (F := fun x _z p r ↦ F₀ x p r - c)
      (a := fun x _z p ↦ a₀ x p) (b_ql := fun x _z p ↦ b₀ x p - c) hn hQ
      (hΩ₀.preimage hπ₀_sm.continuous)
      ((hF₀_sm.comp hπ₀_sm.contDiffOn (fun _ hq ↦ hq)).sub contDiffOn_const) (hF₀_st.sub_const c)
      hU_init hcl_init hg_sm hu₀_sm hcompat_init hjet_init hlam_init hLam_init
      (fun x hx ↦ by simpa [sub_eq_add_neg] using hpar_init x hx) hU hU' hU_sub hsub_col hcov
      (ha₀_sm.comp hproj_xp) (fun x _ p ↦ ha₀_symm x p) ((hb₀_sm.comp hproj_xp).sub contDiff_const)
      hcompat_collar (fun x hx _ p r ↦ by rw [hF₀_collar x hx p r]; ring))

end GlobalCorollaries

end Corollaries

end TauCeti.PDE
end
