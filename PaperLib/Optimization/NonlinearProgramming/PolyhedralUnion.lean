module

public import PaperLib.Optimization.NonlinearProgramming.CRCQ
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Constant-Rank KKT Necessity and Polyhedral-Union Quadratic Attainment

This module establishes two foundational results in smooth nonlinear programming and nonconvex
quadratic optimization:

1. **LICQ implies CRCQ & Janin's Constant-Rank Theorem (1984)**:
   - `NonlinearProgram.HasLICQ.hasConstantRank` (and `hasConstantRank_of_contDiffAt`): LICQ with
     continuous constraint derivatives implies `HasConstantRank` (CRCQ).
   - `NonlinearProgram.exists_feasible_curve_of_hasConstantRank`: on any real Banach space, at a
     feasible point `x` with $C^1$ constraints and `HasConstantRank P x`, every linearized
     feasible direction `d ∈ P.linearizedFeasibleCone x` is tangent to a curve remaining in
     `P.feasibleSet` for small `t ≥ 0`.
   - `NonlinearProgram.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasConstantRank`,
     `fderiv_obj_nonneg_of_isLocalMinOn_contDiffAt_hasConstantRank`,
     `mem_frechetNormalCone_feasibleSet_iff_of_hasConstantRank`,
     `exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasConstantRank`, and
     `isVariationalInequalitySol_iff_exists_kkt_of_hasConstantRank`: Abadie tangent-cone equality,
     first-order KKT necessity, Fréchet normal-cone polar characterization, and convex VI KKT
     equivalence under CRCQ without MFCQ.
2. **Eaves's Feasible-Ray Theorem (1971) & Finite-Union Frank–Wolfe Attainment**:
   - `bddBelow_quad_ray_iff`: algebraic characterization of boundedness below of a quadratic along
     a half-ray `x + t • d` (`t ≥ 0`).
   - `bddBelow_quad_iff_forall_ray_of_isConvexPolyhedron`: Eaves's theorem that a possibly
     indefinite quadratic `q(x) = B x x + ℓ x + c₀` is bounded below on a convex polyhedron `P` iff
     it is bounded below along every feasible ray in `P`.
   - `bddBelow_quad_biUnion_iff_forall_ray`, `exists_isMinOn_quad_of_biUnion_isConvexPolyhedron`,
     `quad_biUnion_isConvexPolyhedron_tfae`, `exists_isMinOn_quad_of_iUnion_isConvexPolyhedron`,
     and `exists_isMinOn_qpObj_of_biUnion_halfspacePolyhedron`: global quadratic attainment and
     three-way `List.TFAE` equivalence over finite unions of convex polyhedra.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses**:
   - `exists_hasConstantRank_not_hasMFCQ_kkt_fin2`: opposite active inequalities `y 0 ≥ 0` and
     `-y 0 ≥ 0` at `0` where LICQ and MFCQ fail, CRCQ holds, Janin's KKT theorem applies, and KKT
     multipliers form an unbounded ray.
   - `exists_nonconvex_polyhedral_union_indefinite_quad_min_fin2`: nonconvex two-ray polyhedral
     union `(ℝ≥0 × {0}) ∪ ({0} × ℝ≥0)` where an indefinite quadratic is unbounded below on the
     convex hull yet bounded below and globally attained on the union.
   - `exists_polyhedron_ray_unbounded_quad_fin2`: sharpness witness on `ℝ≥0²` bounded below along
     both extreme coordinate rays yet unbounded below along an interior feasible ray.

## Main declarations

- `NonlinearProgram.HasLICQ.hasConstantRank`,
  `NonlinearProgram.HasLICQ.hasConstantRank_of_contDiffAt`.
- `NonlinearProgram.exists_feasible_curve_of_hasConstantRank`,
  `NonlinearProgram.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasConstantRank`,
  `NonlinearProgram.fderiv_obj_nonneg_of_isLocalMinOn_contDiffAt_hasConstantRank`,
  `NonlinearProgram.mem_frechetNormalCone_feasibleSet_iff_of_hasConstantRank`,
  `NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasConstantRank`,
  `NonlinearProgram.isVariationalInequalitySol_iff_exists_kkt_of_hasConstantRank`.
- `Optimization.bddBelow_quad_ray_iff`,
  `Optimization.bddBelow_quad_iff_forall_ray_of_isConvexPolyhedron`,
  `Optimization.bddBelow_quad_biUnion_iff_forall_ray`,
  `Optimization.exists_isMinOn_quad_of_biUnion_isConvexPolyhedron`,
  `Optimization.quad_biUnion_isConvexPolyhedron_tfae`,
  `Optimization.exists_isMinOn_quad_of_iUnion_isConvexPolyhedron`,
  `Optimization.exists_isMinOn_qpObj_of_biUnion_halfspacePolyhedron`.
- `Optimization.exists_hasConstantRank_not_hasMFCQ_kkt_fin2`,
  `Optimization.exists_nonconvex_polyhedral_union_indefinite_quad_min_fin2`,
  `Optimization.exists_polyhedron_ray_unbounded_quad_fin2`.

## References

* Louis Shuo Wang, *Introduction to Mathematical Programming with Equilibrium Constraints
  (MPECs) and Bilevel Optimization*, arXiv:2605.00386 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Optimization

/-! ### 1. LICQ Implies CRCQ and Janin's Constant-Rank Theorem (1984) -/

namespace NonlinearProgram

section LICQToCRCQ
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Finite ιEq] [Finite ιIneq]

/-- **LICQ implies CRCQ**: if `P.HasLICQ x` holds and all constraint Fréchet derivatives are
continuous at `x`, then `PaperLib.Optimization.NonlinearProgram.HasConstantRank P x` holds. -/
theorem HasLICQ.hasConstantRank {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hlicq : P.HasLICQ x) (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) :
    PaperLib.Optimization.NonlinearProgram.HasConstantRank P x := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let Ψ : E → ιEq ⊕ A → StrongDual ℝ E := fun y ↦
    Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y) (fun j : A ↦ fderiv ℝ (P.ineqCon j.val) y)
  have hΨ_cont : ContinuousAt Ψ x := continuousAt_pi.2 fun k ↦
    match k with | Sum.inl i => hEqDeriv i | Sum.inr j => hIneqDeriv j.val
  have hΨx : LinearIndependent ℝ (Ψ x) := (P.hasLICQ_iff x).1 hlicq
  rw [PaperLib.Optimization.NonlinearProgram.hasConstantRank_iff]
  refine ⟨{y : E | LinearIndependent ℝ (Ψ y)}, hΨ_cont.eventually hΨx.eventually,
    fun K I hI y hy ↦ ?_⟩
  cases nonempty_fintype (K ⊕ I)
  let e : K ⊕ I → ιEq ⊕ A :=
      Sum.map Subtype.val fun j ↦ ⟨j.val, P.mem_activeSet_iff.1 (hI j.property)⟩
  have hinj : Function.Injective e :=
    Subtype.val_injective.sumMap fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
  have hcomp (z : E) : Sum.elim (fun i : K ↦ fderiv ℝ (P.eqCon i.val) z)
      (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) z) = Ψ z ∘ e := by funext k; cases k <;> rfl
  rw [hcomp y, hcomp x, finrank_span_eq_card (hy.comp e hinj),
    finrank_span_eq_card (hΨx.comp e hinj)]

/-- $C^1$ specialization of `HasLICQ.hasConstantRank`: if `P.HasLICQ x` holds and all constraints
are $C^1$ at `x`, then `PaperLib.Optimization.NonlinearProgram.HasConstantRank P x` holds. -/
theorem HasLICQ.hasConstantRank_of_contDiffAt {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hlicq : P.HasLICQ x) (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) :
    PaperLib.Optimization.NonlinearProgram.HasConstantRank P x :=
  hlicq.hasConstantRank (fun i ↦ (hEq i).continuousAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).continuousAt_fderiv one_ne_zero)

end LICQToCRCQ

section JaninCurveAndAbadie

private lemma linearIndependent_iff_range_pi_eq_top_pu {E κ : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite κ] (f : κ → StrongDual ℝ E) :
    LinearIndependent ℝ f ↔ (ContinuousLinearMap.pi f).range = ⊤ := by
  classical
  cases nonempty_fintype κ
  refine ⟨fun hf ↦ by_contra fun hne ↦ ?_,
    fun htop ↦ Fintype.linearIndependent_iff.2 fun c hc k ↦ ?_⟩
  · obtain ⟨Λ, hΛ0, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top (ContinuousLinearMap.pi f).range (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, rfl⟩ := (LinearEquiv.piRing ℝ ℝ κ ℝ).symm.surjective Λ
    have hc_sum : ∑ k : κ, c k • f k = 0 := by
      ext v; simpa [FunLike.coe_sum, Finset.sum_apply, mul_comm] using
        (LinearMap.mem_ker.1 (hker ⟨v, rfl⟩))
    exact hΛ0 (by simp [show c = 0 from funext ((Fintype.linearIndependent_iff.1 hf) c hc_sum)])
  · obtain ⟨v, hv⟩ : (Pi.single k (1 : ℝ) : κ → ℝ) ∈ (ContinuousLinearMap.pi f).range := by
      rw [htop]; trivial
    have hval : (∑ j : κ, c j • f j) v = c k := calc
      (∑ j : κ, c j • f j) v = ∑ j : κ, c j * f j v := by simp
      _ = ∑ j : κ, c j * (Pi.single k (1 : ℝ) : κ → ℝ) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [show f j v = _ from congr_fun hv j]
      _ = c k := by simp [Pi.single_apply]
    linarith [show (∑ j : κ, c j • f j) v = 0 by rw [hc]; rfl]

private lemma exists_null_curve_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {x d : E} (hΦ_x : Φ x = 0) (hΦ_c1 : ContDiffAt ℝ 1 Φ x)
    (hΦ_range : (fderiv ℝ Φ x).range = ⊤) (hDF_d : fderiv ℝ Φ x d = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Φ (γ t) = 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let DF := fderiv ℝ Φ x
  have hΦ_strict : HasStrictFDerivAt Φ DF x := hΦ_c1.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨Pker, hPker⟩ := DF.ker_closedComplemented_of_finiteDimensional_range
  let L : E ≃L[ℝ] F × DF.ker := DF.equivProdOfSurjectiveOfIsCompl Pker hΦ_range
    (LinearMap.range_eq_of_proj hPker) (LinearMap.isCompl_of_proj hPker)
  let prodFun : E → F × DF.ker := fun u ↦ (Φ u, Pker (u - x))
  have hProd : HasStrictFDerivAt prodFun (L : E →L[ℝ] F × DF.ker) x :=
    hΦ_strict.prodMk (Pker.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x))
  let inv := hProd.localInverse prodFun L x
  let line : ℝ → F × DF.ker := fun t ↦ prodFun x + t • L d
  let γ : ℝ → E := fun t ↦ inv (line t)
  have hline0 : line 0 = prodFun x := by simp [line]
  have hγ0 : γ 0 = x := by
    change inv (line 0) = x; rw [hline0]; exact hProd.localInverse_apply_image
  have hline_deriv : HasDerivAt line (L d) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (L d); rw [one_smul] at h1
    exact h1.const_add (prodFun x)
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hinv : HasFDerivAt inv (L.symm : F × DF.ker →L[ℝ] E) (line 0) := by
      rw [hline0]; exact hProd.to_localInverse.hasFDerivAt
    simpa [γ, Function.comp_def, L.symm_apply_apply d] using hinv.comp_hasDerivAt 0 hline_deriv
  refine ⟨γ, hγ0, hγ_deriv, ?_⟩
  have htend : Tendsto line (𝓝 (0 : ℝ)) (𝓝 (prodFun x)) := by
    simpa [hline0] using hline_deriv.continuousAt.tendsto
  filter_upwards [htend.eventually hProd.eventually_right_inverse] with t ht
  have hfst : Φ (γ t) = Φ x + t • (L d).1 := congr_arg Prod.fst ht
  rwa [hΦ_x, show (L d).1 = DF d from rfl, hDF_d, smul_zero, add_zero] at hfst

/-- **Janin's Feasible Tangent Curve Theorem under CRCQ (Banach spaces)**: at a feasible point `x`
where all equality and inequality constraints are $C^1$ and
`PaperLib.Optimization.NonlinearProgram.HasConstantRank P x` holds, every linearized feasible
direction `d ∈ P.linearizedFeasibleCone x` is tangent at `0` to a curve `γ : ℝ → E` with
`γ 0 = x` and `γ t ∈ P.feasibleSet` for all sufficiently small `t ≥ 0`. -/
theorem exists_feasible_curve_of_hasConstantRank
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x d : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P x)
    (hd : d ∈ P.linearizedFeasibleCone x) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ P.feasibleSet := by
  classical
  cases nonempty_fintype ιEq; cases nonempty_fintype ιIneq
  obtain ⟨hxEq, hxIneq⟩ := (P.isFeasible_iff x).1 hx
  obtain ⟨hdEq, hdIneq⟩ := P.mem_linearizedFeasibleCone_iff.1 hd
  let I₀ : Set ιIneq := {j : ιIneq | j ∈ P.activeSet x ∧ fderiv ℝ (P.ineqCon j) x d = 0}
  have hI₀_sub : I₀ ⊆ P.activeSet x := fun _ hj ↦ hj.1
  let gCon : ιEq ⊕ I₀ → E → ℝ := Sum.elim P.eqCon (fun j : I₀ ↦ P.ineqCon j.val)
  let F : E → ιEq ⊕ I₀ → StrongDual ℝ E := fun y ↦
    Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y) (fun j : I₀ ↦ fderiv ℝ (P.ineqCon j.val) y)
  have hF_eq (y : E) (k : ιEq ⊕ I₀) : F y k = fderiv ℝ (gCon k) y := by cases k <;> rfl
  have hgCon_x (k : ιEq ⊕ I₀) : gCon k x = 0 := by
    cases k with | inl i => exact hxEq i | inr j => exact P.mem_activeSet_iff.1 j.property.1
  have hgCon_c1 (k : ιEq ⊕ I₀) : ContDiffAt ℝ 1 (gCon k) x := by
    cases k with | inl i => exact hEq i | inr j => exact hIneq j.val
  have hgCon_d (k : ιEq ⊕ I₀) : F x k d = 0 := by
    cases k with | inl i => exact hdEq i | inr j => exact j.property.2
  obtain ⟨B, hB_li, hB_span⟩ :=
    PaperLib.Optimization.exists_linearIndependent_subfamily_span_eq ℝ (F x)
  let Φ : E → (B → ℝ) := fun y b ↦ gCon b.val y
  have hΦ_x : Φ x = 0 := funext fun b ↦ hgCon_x b.val
  have hΦ_c1 : ContDiffAt ℝ 1 Φ x := contDiffAt_pi.2 fun b ↦ hgCon_c1 b.val
  have hΦ_fderiv (y : E) (hdiff : ∀ b : B, DifferentiableAt ℝ (gCon b.val) y) :
      fderiv ℝ Φ y = ContinuousLinearMap.pi (fun b : B ↦ F y b.val) :=
    (hasFDerivAt_pi.2 fun b ↦ by rw [hF_eq]; exact (hdiff b).hasFDerivAt).fderiv
  have hΦ_fderiv_x : fderiv ℝ Φ x = ContinuousLinearMap.pi (fun b : B ↦ F x b.val) :=
    hΦ_fderiv x fun b ↦ (hgCon_c1 b.val).differentiableAt one_ne_zero
  have hΦ_range : (fderiv ℝ Φ x).range = ⊤ :=
    hΦ_fderiv_x ▸ (linearIndependent_iff_range_pi_eq_top_pu _).1 hB_li
  have hΦ_ker : (fderiv ℝ Φ x).ker.ClosedComplemented :=
    (fderiv ℝ Φ x).ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨U, hU, hrank⟩ :=
    (PaperLib.Optimization.NonlinearProgram.hasRelaxedConstantRank_iff P x).1
      hcrcq.hasRelaxedConstantRank
  have hB_cont : ContinuousAt (fun y : E ↦ fun b : B ↦ F y b.val) x := continuousAt_pi.2 fun b ↦
    ((hgCon_c1 b.val).continuousAt_fderiv one_ne_zero).congr
      (Eventually.of_forall fun y ↦ (hF_eq y b.val).symm)
  have hev_diff : ∀ᶠ y in 𝓝 x, ∀ b : B, DifferentiableAt ℝ (gCon b.val) y :=
    Filter.eventually_all.2 fun b ↦
      ((hgCon_c1 b.val).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hker_le (k : ιEq ⊕ I₀) : ∀ᶠ y in 𝓝 x, (fderiv ℝ Φ y).ker ≤ (fderiv ℝ (gCon k) y).ker := by
    filter_upwards [hU, hB_cont.eventually hB_li.eventually, hev_diff] with y hyU hli_y hdiff_y
    let SB := Submodule.span ℝ (Set.range fun b : B ↦ F y b.val)
    let SF := Submodule.span ℝ (Set.range (F y))
    have hle : SB ≤ SF := Submodule.span_mono (by rintro _ ⟨b, rfl⟩; exact ⟨b.val, rfl⟩)
    have : Module.Finite ℝ SF := Module.Finite.span_of_finite ℝ (Set.finite_range (F y))
    have hspan_eq : SB = SF := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hli_y, hrank I₀ hI₀_sub y hyU, ← hB_span,
        finrank_span_eq_card hB_li])
    intro v hv
    rw [hΦ_fderiv y hdiff_y, LinearMap.mem_ker] at hv
    let ev : StrongDual ℝ E →ₗ[ℝ] ℝ :=
      { toFun := fun ψ ↦ ψ v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hSB_ker : SB ≤ LinearMap.ker ev :=
      Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact congr_fun hv b)
    have hFk : F y k ∈ LinearMap.ker ev := hSB_ker (hspan_eq.symm ▸ Submodule.subset_span ⟨k, rfl⟩)
    rw [LinearMap.mem_ker]; change fderiv ℝ (gCon k) y v = 0; rwa [← hF_eq y k]
  have hzero_all : ∀ᶠ y in 𝓝 x, ∀ k : ιEq ⊕ I₀, Φ y = 0 → gCon k y = 0 :=
    Filter.eventually_all.2 fun k ↦ by
      obtain ⟨hk_factor, -, h_eq_k⟩ := hΦ_c1.exists_eventuallyEq_comp_of_ker_fderiv_le
        (hgCon_c1 k) one_ne_zero hΦ_range hΦ_ker (hker_le k)
      have hk0 : hk_factor 0 = 0 := by
        have hself := h_eq_k.self_of_nhds
        rw [Function.comp_apply, hΦ_x, hgCon_x k] at hself; exact hself.symm
      filter_upwards [h_eq_k] with y hy hΦy
      rw [hy, Function.comp_apply, hΦy, hk0]
  have hDF_d : fderiv ℝ Φ x d = 0 := by rw [hΦ_fderiv_x]; ext b; exact hgCon_d b.val
  obtain ⟨γ, hγ0, hγ_deriv, hΦγ⟩ := exists_null_curve_of_surjective hΦ_x hΦ_c1 hΦ_range hDF_d
  have hγ_cont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [hγ0] using hγ_deriv.continuousAt.tendsto
  have hgCon_γ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ k : ιEq ⊕ I₀, gCon k (γ t) = 0 := by
    filter_upwards [hγ_cont.eventually hzero_all, hΦγ] with t hz hΦt k using hz k hΦt
  have hineq_ev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ j : ιIneq, 0 ≤ P.ineqCon j (γ t) :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hjAct : j ∈ P.activeSet x
      · by_cases hj0 : fderiv ℝ (P.ineqCon j) x d = 0
        · exact nhdsWithin_le_nhds (hgCon_γ.mono fun t ht ↦
            le_of_eq (ht (Sum.inr ⟨j, hjAct, hj0⟩)).symm)
        · have hj_pos : 0 < fderiv ℝ (P.ineqCon j) x d :=
            lt_of_le_of_ne (hdIneq j hjAct) (Ne.symm hj0)
          have hcomp : HasDerivAt (P.ineqCon j ∘ γ) (fderiv ℝ (P.ineqCon j) x d) 0 :=
            (by rw [hγ0]; exact ((hIneq j).differentiableAt one_ne_zero).hasFDerivAt :
              HasFDerivAt (P.ineqCon j) _ (γ 0)).comp_hasDerivAt 0 hγ_deriv
          have hslope : Tendsto (fun t : ℝ ↦ (P.ineqCon j (γ t) - P.ineqCon j x) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (P.ineqCon j) x d)) :=
            ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
              (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr'
              (Eventually.of_forall fun _ ↦ by simp [slope_def_field, hγ0])
          have hpos_Ioi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < P.ineqCon j (γ t) := by
            filter_upwards [hslope.eventually (Ioi_mem_nhds hj_pos),
              self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
            have hmul := mul_pos ht ht0
            rwa [div_mul_cancel₀ _ ht0.ne', P.mem_activeSet_iff.1 hjAct, sub_zero] at hmul
          rw [eventually_nhdsWithin_iff] at hpos_Ioi ⊢
          filter_upwards [hpos_Ioi] with t ht ht0
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hlt
          · rw [hγ0]; exact hxIneq j
          · exact (ht hlt).le
      · have hc : Tendsto (fun t ↦ P.ineqCon j (γ t)) (𝓝 (0 : ℝ)) (𝓝 (P.ineqCon j x)) :=
          (hIneq j).continuousAt.tendsto.comp hγ_cont
        exact nhdsWithin_le_nhds
          ((hc.eventually (Ioi_mem_nhds (hx.ineqCon_pos_of_not_mem_activeSet hjAct))).mono
            fun _ h ↦ h.le)
  refine ⟨γ, hγ0, hγ_deriv, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hgCon_γ, hineq_ev] with t htEq htIneq
  exact P.mem_feasibleSet_iff.2 ((P.isFeasible_iff _).2 ⟨fun i ↦ htEq (Sum.inl i), htIneq⟩)

/-- **Janin's Constant-Rank Abadie Theorem (1984)**: on a finite-dimensional real normed space `E`,
at a feasible point `x` where all constraints are $C^1$ and
`PaperLib.Optimization.NonlinearProgram.HasConstantRank P x` holds, the Bouligand tangent cone
equals the linearized feasible cone:
`tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x`. -/
theorem tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasConstantRank
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P x) :
    tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Subset.antisymm
    (P.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hx
      (fun i ↦ (hEq i).differentiableAt one_ne_zero)
      (fun j ↦ (hIneq j).differentiableAt one_ne_zero)) fun d hd ↦ ?_
  obtain ⟨γ, hγ0, hγ_deriv, hfeas⟩ :=
    P.exists_feasible_curve_of_hasConstantRank hx hEq hIneq hcrcq hd
  have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [hγ0] using hγ_deriv.continuousAt.tendsto
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.1 hγ_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr'
      (Eventually.of_forall fun _ ↦ by simp [slope_def_module, hγ0])
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ))
    (fun t ↦ (⟨(max 0 t)⁻¹, inv_nonneg.2 (le_max_left 0 t)⟩ : ℝ≥0)) (fun t ↦ γ t - x) ?_ ?_ ?_
  · have hsub : Tendsto (fun t : ℝ ↦ γ t - x) (𝓝[>] (0 : ℝ)) (𝓝 (x - x)) :=
      (hcont.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    rwa [sub_self] at hsub
  · filter_upwards [hfeas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)] with t ht
    simpa [add_sub_cancel] using ht
  · refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
    change t⁻¹ • (γ t - x) = (max 0 t)⁻¹ • (γ t - x); rw [max_eq_right ht.le]

end JaninCurveAndAbadie

section JaninKKTAndVI

private lemma exists_multipliers_of_forall_linearized_nonneg_pu
    {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (ψ : StrongDual ℝ E)
    (hψ : ∀ v ∈ P.linearizedFeasibleCone x, 0 ≤ ψ v) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = ψ := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let a : A → Module.Dual ℝ E := fun j ↦ -(fderiv ℝ (P.ineqCon j.val) x).toLinearMap
  let b : ιEq → Module.Dual ℝ E := fun i ↦ -(fderiv ℝ (P.eqCon i) x).toLinearMap
  let c : Module.Dual ℝ E := -ψ.toLinearMap
  have hfarkas :
      ∀ d : E, (∀ j : A, a j d ≤ 0) → (∀ i : ιEq, b i d = 0) → c d ≤ 0 := by
    intro d hdA hdEq
    have hd_mem : d ∈ P.linearizedFeasibleCone x := P.mem_linearizedFeasibleCone_iff.2
      ⟨fun i ↦ neg_eq_zero.1 (hdEq i),
        fun j hj ↦ neg_nonpos.1 (hdA ⟨j, P.mem_activeSet_iff.1 hj⟩)⟩
    exact neg_nonpos.2 (hψ d hd_mem)
  obtain ⟨lamA, hlamA_nn, μ, hcsum⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq a b c).1 hfarkas
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, lamA j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0),
        lam j • fderiv ℝ (P.ineqCon j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.1 hj).2⟩ : A))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
      (fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2])
  refine ⟨μ, lam, fun j ↦ by dsimp only [lam]; split_ifs with h; exacts [hlamA_nn _, le_rfl],
    fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
  rw [hsum_lam]
  ext v
  have hv := LinearMap.congr_fun hcsum v
  simp only [a, b, c, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, ← neg_add, neg_inj] at hv
  simpa [add_comm] using hv

/-- First-order necessary optimality condition on `P.linearizedFeasibleCone x` under CRCQ:
at a local minimizer `x` on `P.feasibleSet` with differentiable objective, $C^1$ constraints, and
`PaperLib.Optimization.NonlinearProgram.HasConstantRank P x`, `0 ≤ fderiv ℝ P.obj x v` holds for
every `v ∈ P.linearizedFeasibleCone x`. -/
theorem fderiv_obj_nonneg_of_isLocalMinOn_contDiffAt_hasConstantRank
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P x)
    {v : E} (hv : v ∈ P.linearizedFeasibleCone x) :
    0 ≤ fderiv ℝ P.obj x v := by
  have hnorm := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    (P.mem_feasibleSet_iff.2 hx) hmin hObj.hasFDerivAt
  have hv_tan : v ∈ tangentConeAt ℝ≥0 P.feasibleSet x := by
    rwa [P.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasConstantRank
      hx hEq hIneq hcrcq]
  simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    hnorm hv_tan

/-- **Janin's Karush–Kuhn–Tucker First-Order Necessity Theorem under CRCQ (1984)**: on a
finite-dimensional real normed space `E`, a local minimizer `x` on `P.feasibleSet` with
differentiable objective, $C^1$ constraints, and
`PaperLib.Optimization.NonlinearProgram.HasConstantRank P x` admits KKT multipliers `(μ, lam)`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasConstantRank
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  obtain ⟨μ, lam, hnn, hcomp, hsplit⟩ := P.exists_multipliers_of_forall_linearized_nonneg_pu
    (fderiv ℝ P.obj x) fun _ hv ↦
      P.fderiv_obj_nonneg_of_isLocalMinOn_contDiffAt_hasConstantRank hx hmin hObj hEq hIneq hcrcq hv
  exact ⟨μ, lam, (P.isKKTPoint_iff x μ lam).2 ⟨hx, hnn, hcomp, by rw [sub_sub, hsplit, sub_self]⟩⟩

/-- **Fréchet normal cone representation under CRCQ**: on a finite-dimensional real normed space
`E`, at a feasible point `x` with $C^1$ constraints and
`PaperLib.Optimization.NonlinearProgram.HasConstantRank P x`, a dual functional
`w : StrongDual ℝ E` belongs to `VariationalAnalysis.frechetNormalCone P.feasibleSet x` iff
`w = -(∑ i, μ i • fderiv (eqCon i) x + ∑ j, lam j • fderiv (ineqCon j) x)` for complementary
nonnegative multipliers `(μ, lam)`. -/
theorem mem_frechetNormalCone_feasibleSet_iff_of_hasConstantRank
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P x) (w : StrongDual ℝ E) :
    w ∈ VariationalAnalysis.frechetNormalCone P.feasibleSet x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
        w = -((∑ i, μ i • fderiv ℝ (P.eqCon i) x) +
          (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)) := by
  classical
  constructor
  · intro hw
    obtain ⟨μ, lam, hnn, hcomp, hsplit⟩ := P.exists_multipliers_of_forall_linearized_nonneg_pu (-w)
      fun v hv ↦ by
        have hv_tan : v ∈ tangentConeAt ℝ≥0 P.feasibleSet x := by
          rwa [P.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasConstantRank
            hx hEq hIneq hcrcq]
        simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
          hw hv_tan
    exact ⟨μ, lam, hnn, hcomp, by rw [hsplit, neg_neg]⟩
  · rintro ⟨μ, lam, hlam_nn, hcomp, rfl⟩
    obtain ⟨hxEq, hxIneq⟩ := (P.isFeasible_iff x).1 hx
    refine VariationalAnalysis.mem_frechetNormalCone_iff.2
      ⟨P.mem_feasibleSet_iff.2 hx, fun ε hε ↦ ?_⟩
    let M : ℝ := (∑ i : ιEq, |μ i|) + (∑ j : ιIneq, lam j) + 1
    have hM_pos : 0 < M := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (μ i)
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hlam_nn j
      linarith
    have hεM : 0 < ε / M := div_pos hε hM_pos
    have hEq_o := Filter.eventually_all.2 fun i ↦
      (((hEq i).differentiableAt one_ne_zero).hasFDerivAt.isLittleO).bound hεM
    have hIneq_o := Filter.eventually_all.2 fun j ↦
      (((hIneq j).differentiableAt one_ne_zero).hasFDerivAt.isLittleO).bound hεM
    filter_upwards [nhdsWithin_le_nhds hEq_o, nhdsWithin_le_nhds hIneq_o,
      self_mem_nhdsWithin (s := P.feasibleSet)] with y hyEq hyIneq hyFeas
    obtain ⟨hyFeasEq, hyFeasIneq⟩ := (P.isFeasible_iff y).1 (P.mem_feasibleSet_iff.1 hyFeas)
    have h1 : -∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x (y - x) ≤
        (∑ i : ιEq, |μ i|) * ((ε / M) * ‖y - x‖) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hyEq i
      rw [hyFeasEq i, hxEq i, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at hi
      calc -(μ i * fderiv ℝ (P.eqCon i) x (y - x))
          ≤ |μ i| * |fderiv ℝ (P.eqCon i) x (y - x)| := by
            simpa [abs_neg, abs_mul] using le_abs_self (-(μ i * fderiv ℝ (P.eqCon i) x (y - x)))
        _ ≤ |μ i| * ((ε / M) * ‖y - x‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    have h2 : -∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x (y - x) ≤
        (∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ P.activeSet x
      · have hj' := hyIneq j
        rw [P.mem_activeSet_iff.1 hj, sub_zero, Real.norm_eq_abs] at hj'
        have hneg : -fderiv ℝ (P.ineqCon j) x (y - x) ≤ (ε / M) * ‖y - x‖ := by
          linarith [(le_abs_self _).trans hj', hyFeasIneq j]
        calc -(lam j * fderiv ℝ (P.ineqCon j) x (y - x))
            = lam j * (-fderiv ℝ (P.ineqCon j) x (y - x)) := by ring
          _ ≤ lam j * ((ε / M) * ‖y - x‖) := mul_le_mul_of_nonneg_left hneg (hlam_nn j)
      · rw [(mul_eq_zero.1 (hcomp j)).resolve_right (by rwa [← P.mem_activeSet_iff])]; simp
    have hval : (-((∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x) +
        (∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x))) (y - x) =
        (-∑ i : ιEq, μ i * fderiv ℝ (P.eqCon i) x (y - x)) +
        (-∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x (y - x)) := by simp [add_comm]
    rw [hval]
    have hcoeff : ((∑ i : ιEq, |μ i|) + ∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖) ≤
        ε * ‖y - x‖ := calc
      ((∑ i : ιEq, |μ i|) + ∑ j : ιIneq, lam j) * ((ε / M) * ‖y - x‖)
          ≤ M * ((ε / M) * ‖y - x‖) :=
            mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
              (mul_nonneg hεM.le (norm_nonneg _))
      _ = ε * ‖y - x‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']
    linarith

/-- **Variational inequality KKT equivalence under CRCQ on convex feasible sets**: on a
finite-dimensional real inner product space `E`, when `P.feasibleSet` is convex, `x` is feasible,
all constraints are $C^1$ at `x`, and `PaperLib.Optimization.NonlinearProgram.HasConstantRank P x`
holds, `x` solves `VI(P.feasibleSet, G)` iff there exist complementary nonnegative multipliers
`(μ, lam)` representing `G x`. -/
theorem isVariationalInequalitySol_iff_exists_kkt_of_hasConstantRank
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {G : E → E} {x : E}
    (hconv : Convex ℝ P.feasibleSet) (hx : P.IsFeasible x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x)
    (hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P x) :
    GameTheory.IsVariationalInequalitySol P.feasibleSet G x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
        G x = (∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hx_mem : x ∈ P.feasibleSet := P.mem_feasibleSet_iff.2 hx
  have hvi_iff_nc : GameTheory.IsVariationalInequalitySol P.feasibleSet G x ↔
      -(InnerProductSpace.toDual ℝ E (G x)) ∈
        VariationalAnalysis.frechetNormalCone P.feasibleSet x := by
    rw [GameTheory.isVariationalInequalitySol_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hx_mem]
    exact ⟨fun ⟨_, h⟩ y hy ↦ by
        simpa [InnerProductSpace.toDual_apply_apply] using neg_nonpos.2 (h y hy),
      fun h ↦ ⟨hx_mem, fun y hy ↦ by
        simpa [InnerProductSpace.toDual_apply_apply] using neg_nonpos.1 (h y hy)⟩⟩
  rw [hvi_iff_nc, P.mem_frechetNormalCone_feasibleSet_iff_of_hasConstantRank hx hEq hIneq hcrcq]
  refine exists_congr fun μ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x)) =
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) := by
    simp [map_add, map_sum, map_smul]
  rw [neg_inj, ← hmap]; exact (InnerProductSpace.toDual ℝ E).injective.eq_iff

end JaninKKTAndVI

end NonlinearProgram

/-! ### 2. Eaves's Feasible-Ray Theorem (1971) and Finite-Union Frank–Wolfe Attainment -/

section FeasibleRayAlgebra

/-- **Algebraic characterization of quadratic boundedness along a half-ray**: on any real vector
space `V`, for bilinear `B`, linear `ℓ`, constant `c₀`, and `x, d : V`, the half-ray image
`(fun t : ℝ ↦ B (x + t • d) (x + t • d) + ℓ (x + t • d) + c₀) '' Set.Ici (0 : ℝ)` is bounded below
iff either `0 < B d d`, or `B d d = 0` and `0 ≤ B x d + B d x + ℓ d`. -/
theorem bddBelow_quad_ray_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) (x d : V) :
    BddBelow ((fun t : ℝ ↦ B (x + t • d) (x + t • d) + ℓ (x + t • d) + c₀) '' Set.Ici (0 : ℝ)) ↔
      0 < B d d ∨ (B d d = 0 ∧ 0 ≤ B x d + B d x + ℓ d) := by
  let a₀ : ℝ := B x x + ℓ x + c₀
  let a₁ : ℝ := B x d + B d x + ℓ d
  let a₂ : ℝ := B d d
  have hexpand (t : ℝ) :
      B (x + t • d) (x + t • d) + ℓ (x + t • d) + c₀ = a₀ + t * a₁ + t ^ 2 * a₂ := by
    simp only [a₀, a₁, a₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]; ring
  constructor
  · rintro ⟨M, hM⟩
    have hle (t : ℝ) (ht : 0 ≤ t) : M ≤ a₀ + t * a₁ + t ^ 2 * a₂ := by
      have hm := hM ⟨t, ht, rfl⟩; dsimp only at hm; rwa [hexpand] at hm
    have ha₂_nn : 0 ≤ a₂ := by
      by_contra ha₂_neg; push Not at ha₂_neg
      let δ : ℝ := -a₂
      have hδ_pos : 0 < δ := neg_pos.2 ha₂_neg
      let t : ℝ := max 1 ((|a₁| + |a₀ - M| + 1) / δ)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_nn : 0 ≤ t := zero_le_one.trans ht1
      have hdiv_le : |a₁| + |a₀ - M| + 1 ≤ δ * t := by
        have hm := mul_le_mul_of_nonneg_left (le_max_right 1 ((|a₁| + |a₀ - M| + 1) / δ)) hδ_pos.le
        rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hm
      have hmul_t : (|a₁| + |a₀ - M| + 1) * t ≤ δ * t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hdiv_le ht_nn, show δ * t * t = δ * t ^ 2 by ring]
      have hlt : a₀ + t * a₁ + t ^ 2 * a₂ < M := by
        have : t ^ 2 * a₂ = -(δ * t ^ 2) := by dsimp [δ]; ring
        nlinarith [le_abs_self a₁, le_abs_self (a₀ - M), abs_nonneg (a₀ - M)]
      linarith [hle t ht_nn]
    rcases eq_or_lt_of_le ha₂_nn with ha₂_zero | ha₂_pos
    · right; refine ⟨ha₂_zero.symm, ?_⟩
      by_contra ha₁_neg; push Not at ha₁_neg
      let t : ℝ := max 0 ((a₀ - M + 1) / (-a₁))
      have h1 := hle t (le_max_left _ _)
      rw [← ha₂_zero, mul_zero, add_zero] at h1
      by_cases hnum : 0 ≤ a₀ - M + 1
      · have ht_eq : t = (a₀ - M + 1) / (-a₁) :=
          max_eq_right (div_nonneg hnum (neg_pos.2 ha₁_neg).le)
        have hprod : t * a₁ = -(a₀ - M + 1) := by
          rw [ht_eq, div_neg, neg_mul, div_mul_cancel₀ _ ha₁_neg.ne]
        linarith
      · have h0 := hle 0 le_rfl; rw [← ha₂_zero] at h0; linarith
    · exact Or.inl ha₂_pos
  · rintro (ha₂_pos | ⟨ha₂_zero, ha₁_nn⟩)
    · refine ⟨a₀ - a₁ ^ 2 / (4 * a₂), ?_⟩
      rintro _ ⟨t, -, rfl⟩; dsimp only; rw [hexpand]
      have h4 : (0 : ℝ) < 4 * a₂ := by positivity
      have hid : (4 * a₂) * ((a₀ + t * a₁ + t ^ 2 * a₂) - (a₀ - a₁ ^ 2 / (4 * a₂))) =
          (2 * a₂ * t + a₁) ^ 2 := by
        have hdiv : (4 * a₂) * (a₁ ^ 2 / (4 * a₂)) = a₁ ^ 2 := mul_div_cancel₀ _ h4.ne'
        linarith [show (2 * a₂ * t + a₁) ^ 2 = (4 * a₂) * (t * a₁ + t ^ 2 * a₂) + a₁ ^ 2 by ring]
      nlinarith [sq_nonneg (2 * a₂ * t + a₁)]
    · refine ⟨a₀, ?_⟩
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩; dsimp only
      rw [hexpand, show a₂ = 0 from ha₂_zero, mul_zero, add_zero]
      linarith [mul_nonneg ht ha₁_nn]

end FeasibleRayAlgebra

section EavesAndPolyhedralUnion

private lemma continuous_bilinear_of_finiteDimensional_pu
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Continuous (fun p : V × V ↦ B p.1 p.2) := by
  let b := Module.finBasis ℝ V
  have heq : (fun p : V × V ↦ B p.1 p.2) =
      fun p : V × V ↦ ∑ i, ∑ j, (b.repr p.1 i * b.repr p.2 j) * B (b i) (b j) := by
    ext ⟨u, v⟩; conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  have hcoord (i : Fin (Module.finrank ℝ V)) : Continuous (fun v : V ↦ b.repr v i) :=
    (b.coord i).continuous_of_finiteDimensional
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (((hcoord i).comp continuous_fst).mul ((hcoord j).comp continuous_snd)).mul continuous_const

private lemma exists_recession_unit_of_unbounded_quad
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) {n : ℕ} (g : Fin n → (V →ᴬ[ℝ] ℝ))
    {P : Set V} (hP_eq : P = {y | ∀ i, g i y ≤ 0})
    (hnot_bdd : ¬ BddBelow ((fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x) '' P)) :
    ∃ (x'' : ℕ → V) (d : V), (∀ k, x'' k ∈ P) ∧
      (∀ k, c₀ + ℓ (x'' k) + (1 / 2 : ℝ) * B (x'' k) (x'' k) < -(k : ℝ)) ∧
      ‖d‖ = 1 ∧ d ≠ 0 ∧ (∀ i, (g i).contLinear d ≤ 0) ∧
      (∀ y ∈ P, ∀ t : ℝ, 0 ≤ t → y + t • d ∈ P) ∧ B d d ≤ 0 := by
  let q : V → ℝ := fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x
  have hB_cont := continuous_bilinear_of_finiteDimensional_pu B
  have hℓ_cont := ℓ.continuous_of_finiteDimensional
  have hq_cont : Continuous q := (continuous_const.add hℓ_cont).add
    (continuous_const.mul (hB_cont.comp (continuous_id.prodMk continuous_id)))
  have hex_seq (k : ℕ) : ∃ x ∈ P, q x < -(k : ℝ) := by
    by_contra hno; push Not at hno
    exact hnot_bdd ⟨-(k : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact hno x hx⟩
  choose x hxP hxq using hex_seq
  have hx_atTop : Tendsto (fun k ↦ ‖x k‖) atTop atTop := tendsto_atTop.mpr fun R ↦ by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : V) (max R 0)).image hq_cont).bddBelow
    obtain ⟨N, hN⟩ := exists_nat_gt (-M)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hmem : x k ∈ Metric.closedBall (0 : V) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le.trans (le_max_left R 0)
    linarith [hM ⟨x k, hmem, rfl⟩, hxq k, show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_atTop.eventually_gt_atTop 0)
  let x' : ℕ → V := fun k ↦ x (k + N₀)
  have hx'_pos (k : ℕ) : 0 < ‖x' k‖ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  let u : ℕ → V := fun k ↦ ‖x' k‖⁻¹ • x' k
  have hu_sph (k : ℕ) : u k ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hx'_pos k).ne']
  obtain ⟨d, hd_sph, φ, hφ_mono, hu_conv⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hu_sph
  have hd_norm : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd_sph
  let x'' : ℕ → V := fun k ↦ x' (φ k)
  let u'' : ℕ → V := fun k ↦ u (φ k)
  have hx''_mem (k : ℕ) : x'' k ∈ P := hxP (φ k + N₀)
  have hx''_pos (k : ℕ) : 0 < ‖x'' k‖ := hx'_pos (φ k)
  have hx''_atTop : Tendsto (fun k ↦ ‖x'' k‖) atTop atTop :=
    (hx_atTop.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop
  have hx''_qlt (k : ℕ) : q (x'' k) < -(k : ℝ) := by
    have hk_le : (k : ℝ) ≤ (φ k + N₀ : ℕ) :=
      Nat.cast_le.mpr ((hφ_mono.id_le k).trans (Nat.le_add_right _ _))
    linarith [hxq (φ k + N₀)]
  have hx''_eq (k : ℕ) : x'' k = ‖x'' k‖ • u'' k := by
    dsimp [x'', u'', u]; rw [smul_inv_smul₀ (hx''_pos k).ne']
  have hd_rec_lin (i : Fin n) : (g i).contLinear d ≤ 0 := by
    have hle (k : ℕ) : (g i).contLinear (u'' k) + g i 0 / ‖x'' k‖ ≤ 0 := by
      have hgx : g i (x'' k) ≤ 0 := by have hx0 := hx''_mem k; rw [hP_eq] at hx0; exact hx0 i
      have hsub := (g i).contLinear_apply_vsub (x'' k) 0
      rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at hsub
      conv_lhs at hsub => rw [hx''_eq k, map_smul, smul_eq_mul]
      have hpos := hx''_pos k
      refine nonpos_of_mul_nonpos_right ?_ hpos
      rw [mul_add, mul_div_cancel₀ _ hpos.ne']; linarith
    have htend : Tendsto (fun k ↦ (g i).contLinear (u'' k) + g i 0 / ‖x'' k‖) atTop
        (𝓝 ((g i).contLinear d + 0)) :=
      (((g i).contLinear.continuous.tendsto d).comp hu_conv).add
        (tendsto_const_nhds.div_atTop hx''_atTop)
    rw [add_zero] at htend; exact le_of_tendsto htend (Eventually.of_forall hle)
  have hd_rec (y : V) (hy : y ∈ P) (t : ℝ) (ht : 0 ≤ t) : y + t • d ∈ P := by
    rw [hP_eq] at hy ⊢; intro i
    have hsub := (g i).contLinear_apply_vsub (y + t • d) y
    rw [vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul, vsub_eq_sub] at hsub
    linarith [hy i, mul_nonpos_of_nonneg_of_nonpos ht (hd_rec_lin i)]
  have hBdd_nonpos : B d d ≤ 0 := by
    have hdiv_rhs : Tendsto (fun k ↦ c₀ / ‖x'' k‖ ^ 2 + ℓ (u'' k) / ‖x'' k‖ +
        (1 / 2 : ℝ) * B (u'' k) (u'' k)) atTop (𝓝 (0 + 0 + (1 / 2 : ℝ) * B d d)) :=
      ((tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hx''_atTop)).add
        (((hℓ_cont.tendsto d).comp hu_conv).div_atTop hx''_atTop)).add
        (tendsto_const_nhds.mul ((hB_cont.tendsto (d, d)).comp (hu_conv.prodMk_nhds hu_conv)))
    have hle_zero (k : ℕ) :
        c₀ / ‖x'' k‖ ^ 2 + ℓ (u'' k) / ‖x'' k‖ + (1 / 2 : ℝ) * B (u'' k) (u'' k) ≤ 0 := by
      have hpos := hx''_pos k
      have hx_lhs : q (x'' k) =
          c₀ + ‖x'' k‖ * ℓ (u'' k) + (1 / 2 : ℝ) * ‖x'' k‖ ^ 2 * B (u'' k) (u'' k) := by
        dsimp [q]; conv_lhs => rw [hx''_eq k]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      have hdiv_eq : q (x'' k) / ‖x'' k‖ ^ 2 =
          c₀ / ‖x'' k‖ ^ 2 + ℓ (u'' k) / ‖x'' k‖ + (1 / 2 : ℝ) * B (u'' k) (u'' k) := by
        rw [hx_lhs]; field_simp [hpos.ne']
      rw [← hdiv_eq]
      exact div_nonpos_of_nonpos_of_nonneg
        ((hx''_qlt k).le.trans (neg_nonpos.2 (Nat.cast_nonneg k))) (sq_nonneg _)
    linarith [le_of_tendsto hdiv_rhs (Eventually.of_forall hle_zero)]
  exact ⟨x'', d, hx''_mem, hx''_qlt, hd_norm, fun h0 ↦ by simp [h0] at hd_norm,
    hd_rec_lin, hd_rec, hBdd_nonpos⟩

private lemma exists_unbounded_facet_of_neg_contLinear
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {q : V → ℝ} {n : ℕ} {g : Fin n → (V →ᴬ[ℝ] ℝ)} {P : Set V}
    (hP : TauCeti.IsConvexPolyhedron P) (hP_eq : P = {y | ∀ i, g i y ≤ 0})
    {x'' : ℕ → V} {d : V} (hx''_mem : ∀ k, x'' k ∈ P) (hx''_qlt : ∀ k, q (x'' k) < -(k : ℝ))
    (hd_rec_lin : ∀ i, (g i).contLinear d ≤ 0)
    (hd_rec : ∀ y ∈ P, ∀ t : ℝ, 0 ≤ t → y + t • d ∈ P)
    (hq_sub : ∀ k (t : ℝ), 0 ≤ t → q (x'' k - t • d) ≤ q (x'' k))
    (hneg_lin : ∃ i : Fin n, (g i).contLinear d < 0) :
    ∃ F : Set V, F ⊆ P ∧ TauCeti.IsConvexPolyhedron F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction < Module.finrank ℝ (affineSpan ℝ P).direction ∧
      ¬ BddBelow (q '' F) := by
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (g i).contLinear d < 0
  have hI_ne : I.Nonempty :=
    let ⟨i, hi⟩ := hneg_lin; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ratio (k : ℕ) (i : Fin n) : ℝ := g i (x'' k) / (g i).contLinear d
  have hratio_nn (k : ℕ) {i : Fin n} (hi : i ∈ I) : 0 ≤ ratio k i :=
    div_nonneg_of_nonpos (by have hx0 := hx''_mem k; rw [hP_eq] at hx0; exact hx0 i)
      (Finset.mem_filter.mp hi).2.le
  let t_seq (k : ℕ) : ℝ := I.inf' hI_ne (ratio k)
  have ht_spec (k : ℕ) : ∃ i ∈ I, ratio k i = t_seq k := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hI_ne (ratio k); exact ⟨i, hi, hmin.symm⟩
  choose idx hidx_mem hidx_eq using ht_spec
  let z : ℕ → V := fun k ↦ x'' k - t_seq k • d
  have hz_mem (k : ℕ) : z k ∈ P := by
    rw [hP_eq]; intro i
    have hsub := (g i).contLinear_apply_vsub (x'' k - t_seq k • d) (x'' k)
    rw [vsub_eq_sub, sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, vsub_eq_sub] at hsub
    have hgx : g i (x'' k) ≤ 0 := by have hx0 := hx''_mem k; rw [hP_eq] at hx0; exact hx0 i
    by_cases hi : i ∈ I
    · have hi_lt : (g i).contLinear d < 0 := (Finset.mem_filter.mp hi).2
      have hmul := mul_le_mul_of_nonpos_right (Finset.inf'_le (ratio k) hi) hi_lt.le
      rw [show ratio k i * (g i).contLinear d = g i (x'' k) from div_mul_cancel₀ _ hi_lt.ne] at hmul
      linarith
    · have hi_eq : (g i).contLinear d = 0 := le_antisymm (hd_rec_lin i) (not_lt.mp fun hlt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      rw [hi_eq, mul_zero, neg_zero] at hsub; linarith
  have hz_act (k : ℕ) : g (idx k) (z k) = 0 := by
    have hi_lt : (g (idx k)).contLinear d < 0 := (Finset.mem_filter.mp (hidx_mem k)).2
    have hsub := (g (idx k)).contLinear_apply_vsub (z k) (x'' k)
    have hz_sub : z k -ᵥ x'' k = (-t_seq k) • d := by
      change x'' k - t_seq k • d - x'' k = (-t_seq k) • d; rw [sub_sub_cancel_left, neg_smul]
    rw [hz_sub, map_smul, smul_eq_mul, ← hidx_eq k, vsub_eq_sub, neg_mul,
      show ratio k (idx k) * (g (idx k)).contLinear d = g (idx k) (x'' k) from
        div_mul_cancel₀ _ hi_lt.ne] at hsub
    linarith
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  have : Infinite {k : ℕ // idx k = i₀} := hi₀_inf
  obtain ⟨k₀⟩ := Nonempty.intro (Classical.arbitrary {k : ℕ // idx k = i₀})
  have hi₀_mem : i₀ ∈ I := by rw [← k₀.property]; exact hidx_mem k₀.val
  have hi₀_lt : (g i₀).contLinear d < 0 := (Finset.mem_filter.mp hi₀_mem).2
  let F : Set V := P ∩ {y : V | g i₀ y = 0}
  have hF_poly : TauCeti.IsConvexPolyhedron F := by
    have hF_eq : F = P ∩ {y : V | -g i₀ y ≤ 0} := by
      ext y; refine and_congr_right fun hyP ↦ ?_
      have hgy : g i₀ y ≤ 0 := by rw [hP_eq] at hyP; exact hyP i₀
      simp only [Set.mem_ofPred_eq, neg_nonpos]; exact ⟨fun h ↦ h.ge, le_antisymm hgy⟩
    rw [hF_eq]; exact hP.inter (TauCeti.isConvexPolyhedron_setOf_le (-g i₀))
  have hz_F (k : ℕ) (hk : idx k = i₀) : z k ∈ F := ⟨hz_mem k, hk ▸ hz_act k⟩
  have hF_ne : F.Nonempty := ⟨z k₀.val, hz_F k₀.val k₀.property⟩
  have hF_lt :
      Module.finrank ℝ (affineSpan ℝ F).direction <
        Module.finrank ℝ (affineSpan ℝ P).direction := by
    refine (g i₀).toAffineMap.finrank_direction_inter_zero_lt hF_ne
      ⟨z k₀.val + d, by simpa [one_smul] using hd_rec (z k₀.val) (hz_mem k₀.val) 1 zero_le_one, ?_⟩
    have hsub := (g i₀).contLinear_apply_vsub (z k₀.val + d) (z k₀.val)
    rw [vsub_eq_sub, add_sub_cancel_left, vsub_eq_sub] at hsub
    have hact : g i₀ (z k₀.val) = 0 := (hz_F k₀.val k₀.property).2
    have hval : (g i₀).toAffineMap (z k₀.val + d) = (g i₀).contLinear d := by
      change g i₀ (z k₀.val + d) = _; linarith
    rw [hval]; exact hi₀_lt.ne
  refine ⟨F, Set.inter_subset_left, hF_poly, hF_lt, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (-M)
  obtain ⟨k, hk_eq, hk_gt⟩ := (Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hi₀_inf)) N
  have hMz : M ≤ q (z k) := hM ⟨z k, hz_F k hk_eq, rfl⟩
  have hqz : q (z k) ≤ q (x'' k) := hq_sub k (t_seq k) (hidx_eq k ▸ hratio_nn k (hidx_mem k))
  linarith [hx''_qlt k, show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk_gt.le]

private lemma bddBelow_quad_symm_of_forall_ray_aux
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBsymm : ∀ u v, B u v = B v u)
    (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) :
    ∀ (m : ℕ) (P : Set V),
      TauCeti.IsConvexPolyhedron P →
      Module.finrank ℝ (affineSpan ℝ P).direction ≤ m →
      (∀ x ∈ P, ∀ d : V, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P) →
        BddBelow ((fun t : ℝ ↦ c₀ + ℓ (x + t • d) + (1 / 2 : ℝ) * B (x + t • d) (x + t • d)) ''
          Set.Ici (0 : ℝ))) →
      BddBelow ((fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x) '' P) := by
  let q : V → ℝ := fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x
  have hq_ray (xv dv : V) (t : ℝ) :
      q (xv + t • dv) = q xv + t * (ℓ dv + B xv dv) + (1 / 2 : ℝ) * t ^ 2 * B dv dv := by
    simp only [q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBsymm dv xv]; ring
  let Bhalf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • B
  have hfun_eq (y dv : V) :
      (fun t : ℝ ↦ c₀ + ℓ (y + t • dv) + (1 / 2 : ℝ) * B (y + t • dv) (y + t • dv)) =
      (fun t : ℝ ↦ Bhalf (y + t • dv) (y + t • dv) + ℓ (y + t • dv) + c₀) :=
    funext fun t ↦ by simp only [Bhalf, LinearMap.smul_apply, smul_eq_mul]; ring
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hP hdim hray
    by_contra hnot_bdd
    obtain ⟨n, g, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
    obtain ⟨x'', d, hx''_mem, hx''_qlt, hd_norm, hd_ne, hd_rec_lin, hd_rec, hBdd_nonpos⟩ :=
      exists_recession_unit_of_unbounded_quad B ℓ c₀ g hP_eq hnot_bdd
    have hray_d (y : V) (hy : y ∈ P) :
        0 < Bhalf d d ∨ (Bhalf d d = 0 ∧ 0 ≤ Bhalf y d + Bhalf d y + ℓ d) := by
      have hb := hray y hy d (hd_rec y hy); rw [hfun_eq y d] at hb
      exact (bddBelow_quad_ray_iff Bhalf ℓ c₀ y d).1 hb
    have hBdd_zero : B d d = 0 := by
      rcases hray_d (x'' 0) (hx''_mem 0) with hpos | ⟨hzero, -⟩
      · simp only [Bhalf, LinearMap.smul_apply, smul_eq_mul] at hpos; linarith
      · simp only [Bhalf, LinearMap.smul_apply, smul_eq_mul] at hzero; linarith
    have hlin_nonneg (y : V) (hy : y ∈ P) : 0 ≤ ℓ d + B y d := by
      rcases hray_d y hy with hpos | ⟨-, hlin⟩
      · simp only [Bhalf, LinearMap.smul_apply, smul_eq_mul, hBdd_zero] at hpos; linarith
      · simp only [Bhalf, LinearMap.smul_apply, smul_eq_mul, hBsymm d y] at hlin; linarith
    by_cases hneg_lin : ∃ i : Fin n, (g i).contLinear d < 0
    · obtain ⟨F, hF_sub, hF_poly, hF_lt, hF_not_bdd⟩ :=
        exists_unbounded_facet_of_neg_contLinear (q := q) hP hP_eq hx''_mem hx''_qlt hd_rec_lin
          hd_rec (fun k t ht ↦ by
            rw [sub_eq_add_neg, ← neg_smul, hq_ray, hBdd_zero, mul_zero, add_zero]
            nlinarith [hlin_nonneg (x'' k) (hx''_mem k)]) hneg_lin
      exact hF_not_bdd (ih _ (hF_lt.trans_le hdim) F hF_poly le_rfl
        fun y hy dv hdv ↦ hray y (hF_sub hy) dv fun t ht ↦ hF_sub (hdv t ht))
    · push Not at hneg_lin
      have hd_lin_zero (i : Fin n) : (g i).contLinear d = 0 :=
        le_antisymm (hd_rec_lin i) (hneg_lin i)
      have hd_line (y : V) (hy : y ∈ P) (t : ℝ) : y + t • d ∈ P := by
        rw [hP_eq] at hy ⊢; intro i
        have hsub := (g i).contLinear_apply_vsub (y + t • d) y
        rw [vsub_eq_sub, add_sub_cancel_left, map_smul, hd_lin_zero i, smul_zero,
          vsub_eq_sub] at hsub
        linarith [hy i]
      have hlin_zero (y : V) (hy : y ∈ P) : ℓ d + B y d = 0 := by
        refine le_antisymm ?_ (hlin_nonneg y hy)
        have hb := hray y hy (-d) fun t _ ↦ by simpa [smul_neg, ← neg_smul] using hd_line y hy (-t)
        rw [hfun_eq y (-d)] at hb
        rcases (bddBelow_quad_ray_iff Bhalf ℓ c₀ y (-d)).1 hb with hpos | ⟨-, hlin⟩
        · simp only [Bhalf, map_neg, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
            neg_neg, hBdd_zero] at hpos; linarith
        · simp only [Bhalf, map_neg, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
            hBsymm d y] at hlin; linarith
      have hq_inv (y : V) (hy : y ∈ P) (t : ℝ) : q (y + t • d) = q y := by
        rw [hq_ray, hlin_zero y hy, hBdd_zero]; ring
      obtain ⟨ψ, _, hψ_d⟩ := exists_dual_vector ℝ d (norm_ne_zero_iff.mpr hd_ne)
      have hψ_d1 : ψ d = 1 := by simpa [hd_norm] using hψ_d
      let F : Set V := P ∩ {y : V | ψ y = 0}
      have hF_poly : TauCeti.IsConvexPolyhedron F := by
        have hF_eq : F = P ∩ ({y : V | ψ.toContinuousAffineMap y ≤ 0} ∩
            {y : V | (-ψ).toContinuousAffineMap y ≤ 0}) := by
          ext y; simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact and_congr_right fun _ ↦ by
            change ψ y = 0 ↔ ψ y ≤ 0 ∧ -ψ y ≤ 0; rw [neg_nonpos, le_antisymm_iff]
        rw [hF_eq]
        exact hP.inter ((TauCeti.isConvexPolyhedron_setOf_le ψ.toContinuousAffineMap).inter
          (TauCeti.isConvexPolyhedron_setOf_le (-ψ).toContinuousAffineMap))
      have hproj (y : V) (hy : y ∈ P) : y + (-ψ y) • d ∈ F :=
        ⟨hd_line y hy (-ψ y), by
          change ψ (y + (-ψ y) • d) = 0; rw [map_add, map_smul, smul_eq_mul, hψ_d1, mul_one,
            add_neg_cancel]⟩
      have hF_ne : F.Nonempty := ⟨x'' 0 + (-ψ (x'' 0)) • d, hproj (x'' 0) (hx''_mem 0)⟩
      have hF_dim : Module.finrank ℝ (affineSpan ℝ F).direction < m := by
        have hwitness : ∃ p ∈ P, ψ.toLinearMap.toAffineMap p ≠ 0 := by
          obtain ⟨y₀, hy₀⟩ := hF_ne
          refine ⟨y₀ + d, by simpa [one_smul] using hd_line y₀ hy₀.1 1, ?_⟩
          change ψ (y₀ + d) ≠ 0; rw [map_add, hy₀.2, zero_add, hψ_d1]; exact one_ne_zero
        exact (ψ.toLinearMap.toAffineMap.finrank_direction_inter_zero_lt hF_ne hwitness).trans_le
          hdim
      obtain ⟨M, hM⟩ := ih _ hF_dim F hF_poly le_rfl
        (fun y hy dv hdv ↦ hray y hy.1 dv fun t ht ↦ (hdv t ht).1)
      obtain ⟨N, hN⟩ := exists_nat_gt (-M)
      have hMy : M ≤ q (x'' N + (-ψ (x'' N)) • d) :=
        hM ⟨x'' N + (-ψ (x'' N)) • d, hproj (x'' N) (hx''_mem N), rfl⟩
      rw [hq_inv (x'' N) (hx''_mem N) (-ψ (x'' N))] at hMy
      have hqxN : q (x'' N) < -(N : ℝ) := hx''_qlt N
      linarith

/-- **Eaves's Feasible-Ray Theorem (1971)**: on a finite-dimensional real normed space `V`, a
quadratic objective `q(x) = B x x + ℓ x + c₀` (with no symmetry or positive semidefiniteness
assumption on `B`) is bounded below on a convex polyhedron `P` (`TauCeti.IsConvexPolyhedron P`) iff
it is bounded below on `Set.Ici (0 : ℝ)` along every feasible ray `t ↦ x + t • d` in `P`. -/
theorem bddBelow_quad_iff_forall_ray_of_isConvexPolyhedron
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP : TauCeti.IsConvexPolyhedron P)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) :
    BddBelow ((fun x ↦ B x x + ℓ x + c₀) '' P) ↔
      ∀ x ∈ P, ∀ d : V, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P) →
        BddBelow ((fun t : ℝ ↦ B (x + t • d) (x + t • d) + ℓ (x + t • d) + c₀) ''
          Set.Ici (0 : ℝ)) := by
  constructor
  · intro hbdd x _ d hray
    refine hbdd.mono ?_; rintro _ ⟨t, ht : 0 ≤ t, rfl⟩; exact ⟨x + t • d, hray t ht, rfl⟩
  · intro hray
    let B_s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun v ↦ B u v + B v u
            map_add' := fun v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply]; ring
            map_smul' := fun r v ↦ by
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; ring
        map_smul' := fun r u ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
    have hB_s_symm (u v : V) : B_s u v = B_s v u := add_comm (B u v) (B v u)
    have hq_eq (z : V) : B z z + ℓ z + c₀ = c₀ + ℓ z + (1 / 2 : ℝ) * B_s z z := by
      change B z z + ℓ z + c₀ = c₀ + ℓ z + (1 / 2 : ℝ) * (B z z + B z z); ring
    simp_rw [hq_eq] at hray ⊢
    exact bddBelow_quad_symm_of_forall_ray_aux B_s hB_s_symm ℓ c₀
      (Module.finrank ℝ (affineSpan ℝ P).direction) P hP le_rfl hray

private lemma bddBelow_biUnion_real {α : Type*} (s : Finset α) (f : α → Set ℝ) :
    BddBelow (⋃ i ∈ s, f i) ↔ ∀ i ∈ s, BddBelow (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bddBelow_empty]
  | insert a t _ ih => simp [bddBelow_union, ih]

/-- **Feasible-ray characterization of quadratic boundedness on a finite union of convex
polyhedra**: holds unconditionally (even when the union is empty). -/
theorem bddBelow_quad_biUnion_iff_forall_ray
    {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Finset α) (P : α → Set V)
    (hpoly : ∀ i ∈ s, TauCeti.IsConvexPolyhedron (P i))
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) :
    BddBelow ((fun x ↦ B x x + ℓ x + c₀) '' (⋃ i ∈ s, P i)) ↔
      ∀ i ∈ s, ∀ x ∈ P i, ∀ d : V, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P i) →
        BddBelow ((fun t : ℝ ↦ B (x + t • d) (x + t • d) + ℓ (x + t • d) + c₀) ''
          Set.Ici (0 : ℝ)) := by
  rw [Set.image_iUnion₂, bddBelow_biUnion_real]
  exact forall₂_congr fun i hi ↦
    bddBelow_quad_iff_forall_ray_of_isConvexPolyhedron (hpoly i hi) B ℓ c₀

/-- **Frank–Wolfe Quadratic Attainment on Finite Unions of Convex Polyhedra**: if a quadratic
objective `q(x) = B x x + ℓ x + c₀` is bounded below on a nonempty finite union `⋃ i ∈ s, P i` of
convex polyhedra in a finite-dimensional real normed space `V`, then `q` attains its global minimum
on `⋃ i ∈ s, P i`. -/
theorem exists_isMinOn_quad_of_biUnion_isConvexPolyhedron
    {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Finset α) (P : α → Set V)
    (hpoly : ∀ i ∈ s, TauCeti.IsConvexPolyhedron (P i))
    (hne : (⋃ i ∈ s, P i).Nonempty)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ)
    (hbdd : BddBelow ((fun x ↦ B x x + ℓ x + c₀) '' (⋃ i ∈ s, P i))) :
    ∃ x ∈ ⋃ i ∈ s, P i, IsMinOn (fun x ↦ B x x + ℓ x + c₀) (⋃ i ∈ s, P i) x := by
  classical
  let q : V → ℝ := fun x ↦ B x x + ℓ x + c₀
  let s' : Finset α := s.filter fun i ↦ (P i).Nonempty
  have hs'_ne : s'.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨i₀, hi₀, hx₀_mem⟩ := Set.mem_iUnion₂.mp hx₀
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, ⟨x₀, hx₀_mem⟩⟩⟩
  have hex_piece (i : {i // i ∈ s'}) : ∃ x ∈ P i.val, IsMinOn q (P i.val) x := by
    obtain ⟨hi_s, hi_ne⟩ := Finset.mem_filter.mp i.property
    exact exists_isMinOn_quad_of_isConvexPolyhedron (hpoly i.val hi_s) hi_ne B ℓ c₀
      (hbdd.mono (Set.image_mono (Set.subset_biUnion_of_mem hi_s)))
  choose xOpt hxOpt_mem hxOpt_min using hex_piece
  obtain ⟨iStar, -, hiStar_min⟩ :=
    Finset.exists_min_image s'.attach (fun i ↦ q (xOpt i)) (Finset.attach_nonempty_iff.mpr hs'_ne)
  refine ⟨xOpt iStar, Set.mem_biUnion (Finset.mem_filter.mp iStar.property).1 (hxOpt_mem iStar),
    fun y hy ↦ ?_⟩
  obtain ⟨j, hj_s, hy_Pj⟩ := Set.mem_iUnion₂.mp hy
  have hj_s' : j ∈ s' := Finset.mem_filter.mpr ⟨hj_s, ⟨y, hy_Pj⟩⟩
  exact (hiStar_min ⟨j, hj_s'⟩ (Finset.mem_attach _ _)).trans (hxOpt_min ⟨j, hj_s'⟩ hy_Pj)

/-- **Three-way `List.TFAE` for Quadratic Optimization on Finite Unions of Convex Polyhedra**:
on a nonempty finite union `⋃ i ∈ s, P i` of convex polyhedra in a finite-dimensional real normed
space `V`, global minimum attainment, boundedness below on the union, and Eaves's feasible-ray
boundedness on each piece `P i` are equivalent. -/
theorem quad_biUnion_isConvexPolyhedron_tfae
    {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Finset α) (P : α → Set V)
    (hpoly : ∀ i ∈ s, TauCeti.IsConvexPolyhedron (P i))
    (hne : (⋃ i ∈ s, P i).Nonempty)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) :
    List.TFAE
      [∃ x ∈ ⋃ i ∈ s, P i, IsMinOn (fun x ↦ B x x + ℓ x + c₀) (⋃ i ∈ s, P i) x,
       BddBelow ((fun x ↦ B x x + ℓ x + c₀) '' (⋃ i ∈ s, P i)),
       ∀ i ∈ s, ∀ x ∈ P i, ∀ d : V, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P i) →
         BddBelow ((fun t : ℝ ↦ B (x + t • d) (x + t • d) + ℓ (x + t • d) + c₀) ''
           Set.Ici (0 : ℝ))] := by
  tfae_have 1 → 2 := by
    rintro ⟨x₀, -, hmin⟩; exact ⟨B x₀ x₀ + ℓ x₀ + c₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  tfae_have 2 ↔ 3 := bddBelow_quad_biUnion_iff_forall_ray s P hpoly B ℓ c₀
  tfae_have 2 → 1 := exists_isMinOn_quad_of_biUnion_isConvexPolyhedron s P hpoly hne B ℓ c₀
  tfae_finish

/-- Indexed-union (`[Finite α]`, `⋃ i : α, P i`) form of quadratic attainment on finite unions of
convex polyhedra. -/
theorem exists_isMinOn_quad_of_iUnion_isConvexPolyhedron
    {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite α]
    (P : α → Set V) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    (hne : (⋃ i, P i).Nonempty)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ)
    (hbdd : BddBelow ((fun x ↦ B x x + ℓ x + c₀) '' (⋃ i, P i))) :
    ∃ x ∈ ⋃ i, P i, IsMinOn (fun x ↦ B x x + ℓ x + c₀) (⋃ i, P i) x := by
  classical
  cases nonempty_fintype α
  have heq : (⋃ i : α, P i) = ⋃ i ∈ (Finset.univ : Finset α), P i := by simp
  rw [heq] at hne hbdd ⊢
  exact exists_isMinOn_quad_of_biUnion_isConvexPolyhedron Finset.univ P (fun i _ ↦ hpoly i)
    hne B ℓ c₀ hbdd

/-- Matrix `Optimization.qpObj` specialization of finite-union Frank–Wolfe attainment over a finite
union `⋃ i ∈ s, (A i).halfspacePolyhedron (b i)` of matrix half-space polyhedra. -/
theorem exists_isMinOn_qpObj_of_biUnion_halfspacePolyhedron
    {ι α : Type*} [Fintype ι] {κ : α → Type*} [∀ i, Finite (κ i)]
    (s : Finset α) (H : Matrix ι ι ℝ) (g : ι → ℝ)
    (A : ∀ i, Matrix (κ i) ι ℝ) (b : ∀ i, κ i → ℝ)
    (hne : (⋃ i ∈ s, (A i).halfspacePolyhedron (b i)).Nonempty)
    (hbdd : BddBelow (qpObj H g '' (⋃ i ∈ s, (A i).halfspacePolyhedron (b i)))) :
    ∃ p ∈ ⋃ i ∈ s, (A i).halfspacePolyhedron (b i),
      IsMinOn (qpObj H g) (⋃ i ∈ s, (A i).halfspacePolyhedron (b i)) p := by
  let B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ v))
          map_add' := fun v₁ v₂ ↦ by rw [mulVec_add, dotProduct_add, mul_add]
          map_smul' := fun r v ↦ by
            rw [mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, add_dotProduct,
          LinearMap.add_apply]; ring
      map_smul' := fun r u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_dotProduct, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]; ring }
  let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ g ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ dotProduct_add g u₁ u₂
      map_smul' := fun r u ↦ by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply] }
  have hq : (fun p : ι → ℝ ↦ B p p + ℓ p + 0) = qpObj H g := by ext p; simp [B, ℓ, qpObj_def]; ring
  rw [← hq] at hbdd ⊢
  exact exists_isMinOn_quad_of_biUnion_isConvexPolyhedron s
    (fun i ↦ (A i).halfspacePolyhedron (b i))
    (fun i _ ↦ isConvexPolyhedron_halfspacePolyhedron (A i) (b i)) hne B ℓ 0 hbdd

end EavesAndPolyhedralUnion

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private noncomputable def indefBilinFin2 : R2 →ₗ[ℝ] R2 →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦
      { toFun := fun v ↦ u 0 * v 0 - 2 * u 0 * v 1 - 2 * u 1 * v 0 + u 1 * v 1
        map_add' := fun v₁ v₂ ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    map_add' := fun u₁ u₂ ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, LinearMap.add_apply]; ring
    map_smul' := fun r u ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
        LinearMap.smul_apply, RingHom.id_apply]; ring }

private noncomputable def linTermFin2 : R2 →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦ -2 * u 0 - 4 * u 1
    map_add' := fun u₁ u₂ ↦ by simp only [PiLp.add_apply]; ring
    map_smul' := fun r u ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- **CRCQ-without-MFCQ KKT witness on `EuclideanSpace ℝ (Fin 2)`**: for
$\min \{y_0 + y_1^2 \mid y_0 \ge 0,\ -y_0 \ge 0\}$ at `x = 0`, `x` is a global minimizer on
`P.feasibleSet`, both `HasLICQ` and `HasMFCQ` fail at `x`, yet `HasConstantRank` holds at `x`,
Janin's theorem yields KKT multipliers at `x`, and the KKT multiplier set contains an unbounded
ray. -/
theorem exists_hasConstantRank_not_hasMFCQ_kkt_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      IsMinOn P.obj P.feasibleSet x ∧
      ¬ P.HasLICQ x ∧ ¬ P.HasMFCQ x ∧
      PaperLib.Optimization.NonlinearProgram.HasConstantRank P x ∧
      (∃ (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ), P.IsKKTPoint x μ lam) ∧
      ∀ R : ℝ, ∃ (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ), P.IsKKTPoint x μ lam ∧ R ≤ ‖lam‖ := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0 + y 1 ^ 2, fun i ↦ Fin.elim0 i, fun j y ↦ if j = 0 then y 0 else -y 0⟩
  have hfeas : P.IsFeasible 0 :=
    (P.isFeasible_iff 0).2 ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hmin : IsMinOn P.obj P.feasibleSet 0 := fun y hy ↦ by
    obtain ⟨-, hyIneq⟩ := (P.isFeasible_iff y).1 (P.mem_feasibleSet_iff.1 hy)
    have h0 : 0 ≤ y 0 := by simpa [P] using hyIneq 0
    have h1 : 0 ≤ -y 0 := by simpa [P] using hyIneq 1
    have hy0 : y 0 = 0 := by linarith
    change (0 : R2) 0 + (0 : R2) 1 ^ 2 ≤ y 0 + y 1 ^ 2; rw [hy0]; simp [sq_nonneg]
  have hderiv0 (y : R2) : fderiv ℝ (P.ineqCon 0) y = proj2 0 := (proj2 0).hasFDerivAt.fderiv
  have hderiv1 (y : R2) : fderiv ℝ (P.ineqCon 1) y = -proj2 0 := (proj2 0).hasFDerivAt.neg.fderiv
  have hderiv (j : Fin 2) (y : R2) :
      fderiv ℝ (P.ineqCon j) y = if j = 0 then proj2 0 else -proj2 0 := by
    fin_cases j; exacts [hderiv0 y, hderiv1 y]
  have hnot_mfcq : ¬ P.HasMFCQ 0 := by
    rw [P.hasMFCQ_iff]; rintro ⟨-, d, -, hdIneq⟩
    have hp0 := hdIneq 0 (P.mem_activeSet_iff.2 (by simp [P]))
    have hp1 := hdIneq 1 (P.mem_activeSet_iff.2 (by simp [P]))
    rw [hderiv0 0] at hp0; rw [hderiv1 0] at hp1
    change 0 < d 0 at hp0; change 0 < -(d 0) at hp1; linarith
  have hnot_licq : ¬ P.HasLICQ 0 := fun hlicq ↦ hnot_mfcq hlicq.hasMFCQ
  have hcrcq : PaperLib.Optimization.NonlinearProgram.HasConstantRank P 0 := by
    rw [PaperLib.Optimization.NonlinearProgram.hasConstantRank_iff]
    refine ⟨Set.univ, Filter.univ_mem, fun K I _ y _ ↦ ?_⟩
    have hfun : Sum.elim (fun i : K ↦ fderiv ℝ (P.eqCon i.val) y)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y) =
        Sum.elim (fun i : K ↦ fderiv ℝ (P.eqCon i.val) 0)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) 0) := by
      funext k
      cases k with | inl i => exact Fin.elim0 i.val | inr j => simp only [Sum.elim_inr, hderiv]
    rw [hfun]
  have hObj_diff : DifferentiableAt ℝ P.obj 0 :=
    (proj2 0).differentiableAt.add ((proj2 1).differentiableAt.pow 2)
  have hIneq_c1 (j : Fin 2) : ContDiffAt ℝ 1 (P.ineqCon j) 0 := by
    fin_cases j; exacts [(proj2 0).contDiff.contDiffAt, (proj2 0).contDiff.neg.contDiffAt]
  have hkkt_ex : ∃ (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ), P.IsKKTPoint 0 μ lam :=
    P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasConstantRank hfeas hmin.isLocalMinOn
      hObj_diff (fun i ↦ Fin.elim0 i) hIneq_c1 hcrcq
  have hfderiv_obj : fderiv ℝ P.obj 0 = proj2 0 := by
    have hsq : HasFDerivAt (fun y : R2 ↦ y 1 ^ 2) ((2 • (proj2 1 0) ^ (2 - 1)) • proj2 1) 0 :=
      ((proj2 1).hasFDerivAt (x := 0)).pow 2
    simpa using (((proj2 0).hasFDerivAt (x := 0)).fun_add hsq).fderiv
  refine ⟨P, 0, hmin, hnot_licq, hnot_mfcq, hcrcq, hkkt_ex, fun R ↦ ?_⟩
  let t : ℝ := max 0 R
  have ht_nn : 0 ≤ t := le_max_left 0 R
  let lam : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 + t else t
  have hkkt_t : P.IsKKTPoint 0 Fin.elim0 lam := by
    rw [P.isKKTPoint_iff]
    refine ⟨hfeas, fun j ↦ by fin_cases j <;> dsimp [lam] <;> linarith,
      fun j ↦ by fin_cases j <;> simp [P], ?_⟩
    rw [hfderiv_obj]; ext v; simp [Fin.sum_univ_two, hderiv0, hderiv1, lam]; ring
  refine ⟨Fin.elim0, lam, hkkt_t, ?_⟩
  calc R ≤ t := le_max_right 0 R
    _ ≤ |1 + t| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = ‖lam 0‖ := by simp [lam, Real.norm_eq_abs]
    _ ≤ ‖lam‖ := norm_le_pi_norm lam 0

/-- **Nonconvex polyhedral-union quadratic attainment witness on `EuclideanSpace ℝ (Fin 2)`**:
on the union `U = P 0 ∪ P 1` of the two coordinate rays `ℝ≥0 × {0}` and `{0} × ℝ≥0`, each `P i` is
a convex polyhedron, `U` is nonconvex, and the quadratic `q(x) = B x x + ℓ x` with indefinite `B`
is unbounded below on `convexHull ℝ U` yet bounded below on `U` and attains its global minimum at
`xStar = (0, 2) ∈ U`. -/
theorem exists_nonconvex_polyhedral_union_indefinite_quad_min_fin2 :
    ∃ (P : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧
      ¬ Convex ℝ (⋃ i : Fin 2, P i) ∧
      (∃ u, 0 < B u u) ∧ (∃ v, B v v < 0) ∧
      ¬ BddBelow ((fun x ↦ B x x + ℓ x + 0) '' convexHull ℝ (⋃ i : Fin 2, P i)) ∧
      BddBelow ((fun x ↦ B x x + ℓ x + 0) '' (⋃ i : Fin 2, P i)) ∧
      xStar ∈ ⋃ i : Fin 2, P i ∧
      IsMinOn (fun x ↦ B x x + ℓ x + 0) (⋃ i : Fin 2, P i) xStar := by
  let P : Fin 2 → Set R2 := fun i ↦
    if i = 0 then {x : R2 | 0 ≤ x 0 ∧ x 1 = 0} else {x : R2 | x 0 = 0 ∧ 0 ≤ x 1}
  have hpoly (i : Fin 2) : TauCeti.IsConvexPolyhedron (P i) := by
    fin_cases i
    · change TauCeti.IsConvexPolyhedron (P 0)
      have heq : P 0 = ({x : R2 | (-(proj2 0)).toContinuousAffineMap x ≤ 0} ∩
          ({x : R2 | (proj2 1).toContinuousAffineMap x ≤ 0} ∩
            {x : R2 | (-(proj2 1)).toContinuousAffineMap x ≤ 0})) := by
        ext x; dsimp only [P]; simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]
        change (0 ≤ x 0 ∧ x 1 = 0) ↔ (-x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -x 1 ≤ 0)
        rw [neg_nonpos, neg_nonpos, le_antisymm_iff]
      rw [heq]; exact (TauCeti.isConvexPolyhedron_setOf_le _).inter
        ((TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _))
    · change TauCeti.IsConvexPolyhedron (P 1)
      have heq : P 1 = ({x : R2 | (proj2 0).toContinuousAffineMap x ≤ 0} ∩
          ({x : R2 | (-(proj2 0)).toContinuousAffineMap x ≤ 0} ∩
            {x : R2 | (-(proj2 1)).toContinuousAffineMap x ≤ 0})) := by
        ext x; dsimp only [P]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        change (x 0 = 0 ∧ 0 ≤ x 1) ↔ (x 0 ≤ 0 ∧ -x 0 ≤ 0 ∧ -x 1 ≤ 0)
        rw [neg_nonpos, neg_nonpos, le_antisymm_iff, and_assoc]
      rw [heq]; exact (TauCeti.isConvexPolyhedron_setOf_le _).inter
        ((TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _))
  have he0_mem : e0 ∈ ⋃ i : Fin 2, P i := Set.mem_iUnion.mpr ⟨0, by simp [P, e0]⟩
  have he1_mem : e1 ∈ ⋃ i : Fin 2, P i := Set.mem_iUnion.mpr ⟨1, by simp [P, e1]⟩
  have hnot_conv : ¬ Convex ℝ (⋃ i : Fin 2, P i) := fun hconv ↦ by
    have hmid := hconv he0_mem he1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmid
    fin_cases i
    · have h1 : ((1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1) 1 = 0 := hi.2; simp [e0, e1] at h1
    · have h0 : ((1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1) 0 = 0 := hi.1; simp [e0, e1] at h0
  let B := indefBilinFin2
  let ℓ := linTermFin2
  have hB_pos : ∃ u : R2, 0 < B u u := ⟨e0, by simp [B, indefBilinFin2, e0]⟩
  have hB_neg : ∃ v : R2, B v v < 0 := ⟨e0 + e1, by simp [B, indefBilinFin2, e0, e1]; norm_num⟩
  have hnot_bdd_hull :
      ¬ BddBelow ((fun x ↦ B x x + ℓ x + 0) '' convexHull ℝ (⋃ i : Fin 2, P i)) := by
    rintro ⟨M, hM⟩
    let t : ℝ := max 1 (-M + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_nn : 0 ≤ t := zero_le_one.trans ht1
    have hmem_hull : t • (e0 + e1) ∈ convexHull ℝ (⋃ i : Fin 2, P i) := by
      have h2e0 : (2 * t) • e0 ∈ ⋃ i : Fin 2, P i :=
        Set.mem_iUnion.mpr ⟨0, by simp [P, e0]; linarith⟩
      have h2e1 : (2 * t) • e1 ∈ ⋃ i : Fin 2, P i :=
        Set.mem_iUnion.mpr ⟨1, by simp [P, e1]; linarith⟩
      have hcomb := (convex_convexHull ℝ (⋃ i : Fin 2, P i))
        (subset_convexHull ℝ _ h2e0) (subset_convexHull ℝ _ h2e1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) • ((2 * t) • e0) + (1 / 2 : ℝ) • ((2 * t) • e1) = t • (e0 + e1) := by
        rw [smul_smul, smul_smul, smul_add]; congr 1 <;> congr 1 <;> ring
      rwa [heq] at hcomb
    have hle := hM ⟨t • (e0 + e1), hmem_hull, rfl⟩
    dsimp only at hle
    have hval : B (t • (e0 + e1)) (t • (e0 + e1)) + ℓ (t • (e0 + e1)) + 0 =
        -2 * t ^ 2 - 6 * t := by simp [B, indefBilinFin2, ℓ, linTermFin2, e0, e1]; ring
    rw [hval] at hle
    have htM : -M + 1 ≤ t := le_max_right 1 (-M + 1)
    nlinarith
  let xStar : R2 := (2 : ℝ) • e1
  have hxStar_mem : xStar ∈ ⋃ i : Fin 2, P i := Set.mem_iUnion.mpr ⟨1, by simp [P, xStar, e1]⟩
  have hxStar_val : B xStar xStar + ℓ xStar + 0 = -4 := by
    simp [B, indefBilinFin2, ℓ, linTermFin2, xStar, e1]; norm_num
  have hmin : IsMinOn (fun x ↦ B x x + ℓ x + 0) (⋃ i : Fin 2, P i) xStar := fun y hy ↦ by
    change B xStar xStar + ℓ xStar + 0 ≤ B y y + ℓ y + 0; rw [hxStar_val]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    fin_cases i
    · obtain ⟨_, hy1⟩ := hi
      have hval : B y y + ℓ y + 0 = (y 0 - 1) ^ 2 - 1 := by
        simp [B, indefBilinFin2, ℓ, linTermFin2, hy1]; ring
      rw [hval]; nlinarith [sq_nonneg (y 0 - 1)]
    · obtain ⟨hy0, _⟩ := hi
      have hval : B y y + ℓ y + 0 = (y 1 - 2) ^ 2 - 4 := by
        simp [B, indefBilinFin2, ℓ, linTermFin2, hy0]; ring
      rw [hval]; nlinarith [sq_nonneg (y 1 - 2)]
  have hbdd_union : BddBelow ((fun x ↦ B x x + ℓ x + 0) '' (⋃ i : Fin 2, P i)) :=
    ⟨-4, by rintro _ ⟨y, hy, rfl⟩; simpa [hxStar_val] using hmin hy⟩
  exact ⟨P, B, ℓ, xStar, hpoly, hnot_conv, hB_pos, hB_neg, hnot_bdd_hull, hbdd_union, hxStar_mem,
    hmin⟩

/-- **Sharpness of Eaves's feasible-ray quantifier on `EuclideanSpace ℝ (Fin 2)`**: on the
nonnegative quadrant `P = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}`, the indefinite quadratic `B x x` is bounded
below along both extreme coordinate rays `t • e0` and `t • e1` (`t ≥ 0`), yet is unbounded below
along the interior feasible ray `t • (e0 + e1)` (`t ≥ 0`) and hence unbounded below on `P`. -/
theorem exists_polyhedron_ray_unbounded_quad_fin2 :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2)))
      (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (d₀ d₁ dInt : EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsConvexPolyhedron P ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ P ∧
      (∀ t : ℝ, 0 ≤ t → t • d₀ ∈ P) ∧
      (∀ t : ℝ, 0 ≤ t → t • d₁ ∈ P) ∧
      (∀ t : ℝ, 0 ≤ t → t • dInt ∈ P) ∧
      BddBelow ((fun t : ℝ ↦ B (t • d₀) (t • d₀)) '' Set.Ici (0 : ℝ)) ∧
      BddBelow ((fun t : ℝ ↦ B (t • d₁) (t • d₁)) '' Set.Ici (0 : ℝ)) ∧
      ¬ BddBelow ((fun t : ℝ ↦ B (t • dInt) (t • dInt)) '' Set.Ici (0 : ℝ)) ∧
      ¬ BddBelow ((fun x ↦ B x x) '' P) := by
  let P : Set R2 := {x : R2 | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hpoly : TauCeti.IsConvexPolyhedron P := by
    have heq : P = {x : R2 | (-(proj2 0)).toContinuousAffineMap x ≤ 0} ∩
        {x : R2 | (-(proj2 1)).toContinuousAffineMap x ≤ 0} := by
      ext x; simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq]
      change (0 ≤ x 0 ∧ 0 ≤ x 1) ↔ (-x 0 ≤ 0 ∧ -x 1 ≤ 0); rw [neg_nonpos, neg_nonpos]
    rw [heq]
    exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)
  let B := indefBilinFin2
  have h0P : (0 : R2) ∈ P := ⟨le_rfl, le_rfl⟩
  have hd0 : ∀ t : ℝ, 0 ≤ t → t • e0 ∈ P := fun t ht ↦ by simp [P, e0, ht]
  have hd1 : ∀ t : ℝ, 0 ≤ t → t • e1 ∈ P := fun t ht ↦ by simp [P, e1, ht]
  have hdInt : ∀ t : ℝ, 0 ≤ t → t • (e0 + e1) ∈ P := fun t ht ↦ by simp [P, e0, e1, ht]
  have hbdd0 : BddBelow ((fun t : ℝ ↦ B (t • e0) (t • e0)) '' Set.Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨t, -, rfl⟩; dsimp only
    have hval : B (t • e0) (t • e0) = t ^ 2 := by simp [B, indefBilinFin2, e0]; ring
    rw [hval]; exact sq_nonneg t
  have hbdd1 : BddBelow ((fun t : ℝ ↦ B (t • e1) (t • e1)) '' Set.Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨t, -, rfl⟩; dsimp only
    have hval : B (t • e1) (t • e1) = t ^ 2 := by simp [B, indefBilinFin2, e1]; ring
    rw [hval]; exact sq_nonneg t
  have hnot_int : ¬ BddBelow ((fun t : ℝ ↦ B (t • (e0 + e1)) (t • (e0 + e1))) ''
      Set.Ici (0 : ℝ)) := by
    have heq : (fun t : ℝ ↦ B (t • (e0 + e1)) (t • (e0 + e1))) = fun t : ℝ ↦
        B (0 + t • (e0 + e1)) (0 + t • (e0 + e1)) +
          (0 : R2 →ₗ[ℝ] ℝ) (0 + t • (e0 + e1)) + 0 := by ext t; simp
    rw [heq, bddBelow_quad_ray_iff]
    have hval : B (e0 + e1) (e0 + e1) = -2 := by simp [B, indefBilinFin2, e0, e1]; norm_num
    rw [hval]; norm_num
  have hnot_P : ¬ BddBelow ((fun x ↦ B x x) '' P) := fun hbdd ↦
    hnot_int (hbdd.mono (by rintro _ ⟨t, ht : 0 ≤ t, rfl⟩; exact ⟨t • (e0 + e1), hdInt t ht, rfl⟩))
  exact ⟨P, B, e0, e1, e0 + e1, hpoly, h0P, hd0, hd1, hdInt, hbdd0, hbdd1, hnot_int, hnot_P⟩

end Witnesses

end Optimization
