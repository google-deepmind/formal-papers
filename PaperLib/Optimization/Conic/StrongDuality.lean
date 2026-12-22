module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import PaperLib.LinearAlgebra.Matrix.CompletelyPositive

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.Caratheodory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Conic Strong Duality and Matrix Cone Duality

Let `V` and `W` be finite-dimensional real inner-product spaces and `K ⊆ V` be a closed convex cone.
Its dual cone is `PaperLib.ConicOptimization.dualCone K = {y : V | ∀ x ∈ K, 0 ≤ ⟪y, x⟫_ℝ}`. For a
linear map `A : V →ₗ[ℝ] W`, right-hand side `b : W`, and cost vector `c : V`, the primal and dual
linear conic programs are:

* **Primal**: minimize `⟪c, x⟫_ℝ` subject to `x ∈ K` and `A x = b`;
* **Dual**: maximize `⟪b, y⟫_ℝ` subject to `c - A.adjoint y ∈ dualCone K`.

Under standard Lean axioms, this module proves:
1. **Bipolar theorem** (`PaperLib.ConicOptimization.dualCone_dualCone`): for every closed convex
   cone `K ⊆ V`, `dualCone (dualCone K) = K`.
2. **Conic strong duality under Slater's condition**
   (`PaperLib.ConicOptimization.strong_duality_of_primal_slater`,
   `PaperLib.ConicOptimization.strong_duality_of_dual_slater`): when the primal is feasible and
   bounded below, primal strict feasibility (`∃ x₀ ∈ interior K, A x₀ = b`) implies dual attainment
   and zero duality gap, while dual strict feasibility (`∃ y₀, c - A.adjoint y₀ ∈ interior K*`)
   implies primal attainment and zero duality gap.
3. **Symmetric matrix cone dualities** (`PaperLib.ConicOptimization.SymmMat`): self-duality of the
   positive semidefinite cone `(𝕊_+^n)* = 𝕊_+^n`, closedness of `CP_n` via Carathéodory's theorem,
   and mutual duality `(CP_n)* = COP_n` and `(COP_n)* = CP_n` under the trace inner product.

## Main definitions

- `PaperLib.ConicOptimization.IsClosedConvexCone`: predicate for closed convex cones containing `0`.
- `PaperLib.ConicOptimization.dualCone`: inner-product dual cone `K*`.
- `PaperLib.ConicOptimization.primalFeasible`, `PaperLib.ConicOptimization.dualFeasible`,
  `PaperLib.ConicOptimization.primalVal`, `PaperLib.ConicOptimization.dualVal`: primal and dual
  feasible sets and optimal values.
- `PaperLib.ConicOptimization.SymmMat`: finite-dimensional real inner-product space of symmetric
  `n × n` matrices with `⟪X, Y⟫_ℝ = (X * Y).trace`, together with cones `psdCone`, `cpCone`, and
  `copCone`.

## Main results

- `PaperLib.ConicOptimization.weak_duality`: `⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ` for feasible `(x, y)`.
- `PaperLib.ConicOptimization.dualCone_dualCone`: bipolar theorem `(K*)* = K`.
- `PaperLib.ConicOptimization.strong_duality_of_primal_slater`: primal Slater strong duality and
  dual attainment.
- `PaperLib.ConicOptimization.strong_duality_of_dual_slater`: dual Slater strong duality and
  primal attainment.
- `PaperLib.ConicOptimization.dualCone_psdCone`, `PaperLib.ConicOptimization.isClosed_cpCone`,
  `PaperLib.ConicOptimization.dualCone_cpCone`, `PaperLib.ConicOptimization.dualCone_copCone`:
  closedness and exact dual-cone identities for `𝕊_+^n`, `CP_n`, and `COP_n`.

## References

* R. J. Duffin, *Infinite programs*, in Linear Inequalities and Related Systems, Ann. of Math.
  Stud. 38, Princeton Univ. Press, 1956, 157–170.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge Univ. Press, 2004, Sections 5.2
  and 5.9.
* A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003,
  Chapter 2.
-/

public section

namespace Matrix

/-- A real square matrix `A : Matrix ι ι ℝ` is **copositive** if `v ⬝ᵥ (A *ᵥ v) ≥ 0` for every
entrywise nonnegative vector `v : ι → ℝ`. -/
@[expose] def _root_.PaperLib.ConicOptimization.IsCopositive {ι : Type*} [Fintype ι] (A : Matrix ι
  ι ℝ) : Prop :=
  ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ v ⬝ᵥ (A *ᵥ v)

end Matrix

namespace PaperLib.ConicOptimization

open Matrix
open scoped RealInnerProductSpace

section GeneralConicDuality

variable {V W : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A subset `K ⊆ V` is a *closed convex cone* if it is closed, convex, contains `0`, and is closed
under nonnegative scalar multiplication. -/
structure IsClosedConvexCone (K : Set V) : Prop where
  /-- Closedness of `K`. -/
  isClosed : IsClosed K
  /-- Convexity of `K` over `ℝ`. -/
  convex : Convex ℝ K
  /-- Zero belongs to `K`. -/
  zero_mem : (0 : V) ∈ K
  /-- Closure under nonnegative real scaling. -/
  smul_mem : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : V}, x ∈ K → t • x ∈ K

/-- The *dual cone* `K* = {y : V | ∀ x ∈ K, 0 ≤ ⟪y, x⟫}`. -/
@[expose] def dualCone (K : Set V) : Set V :=
  {y : V | ∀ x ∈ K, 0 ≤ ⟪y, x⟫}

theorem mem_dualCone {K : Set V} {y : V} :
    y ∈ dualCone K ↔ ∀ x ∈ K, 0 ≤ ⟪y, x⟫ :=
  Iff.rfl

theorem isClosedConvexCone_dualCone (K : Set V) : IsClosedConvexCone (dualCone K) where
  isClosed := by
    have heq : dualCone K = ⋂ x ∈ K, {y : V | 0 ≤ ⟪y, x⟫} := by
      ext y; simp [dualCone]
    rw [heq]
    exact isClosed_biInter fun x _ ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  convex y₁ hy₁ y₂ hy₂ a b ha hb _ x hx := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    exact add_nonneg (mul_nonneg ha (hy₁ x hx)) (mul_nonneg hb (hy₂ x hx))
  zero_mem x _ := by simp
  smul_mem ht y hy x hx := by
    rw [inner_smul_left]
    simp only [conj_trivial]
    exact mul_nonneg ht (hy x hx)

/-- **Bipolar theorem for closed convex cones**: `(K*)* = K` in any finite-dimensional real
inner-product space. -/
theorem dualCone_dualCone [FiniteDimensional ℝ V] {K : Set V} (hK : IsClosedConvexCone K) :
    dualCone (dualCone K) = K := by
  ext x₀
  refine ⟨fun hx₀ ↦ ?_, fun hx₀ y hy ↦ by rw [real_inner_comm]; exact hy x₀ hx₀⟩
  by_contra hnot
  obtain ⟨f, u, hfx₀, hfu⟩ := geometric_hahn_banach_point_closed hK.convex hK.isClosed hnot
  let y : V := (InnerProductSpace.toDual ℝ V).symm f
  have hfy : ∀ z : V, f z = ⟪y, z⟫ := fun z ↦ by
    simp [y, InnerProductSpace.toDual_symm_apply]
  have hu_neg : u < 0 := by simpa [hfy] using hfu 0 hK.zero_mem
  have hy_dual : y ∈ dualCone K := by
    intro x hx
    by_contra hneg
    push Not at hneg
    set t : ℝ := (|u| + 1) / (-⟪y, x⟫)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have h1 := hfu (t • x) (hK.smul_mem ht_pos.le hx)
    rw [hfy, inner_smul_right] at h1
    have hmul : t * ⟪y, x⟫ = -(|u| + 1) := by
      dsimp [t]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    linarith [le_abs_self (-u), abs_neg u]
  have hx₀_nonneg : 0 ≤ ⟪y, x₀⟫ := by
    rw [real_inner_comm]
    exact hx₀ y hy_dual
  rw [hfy] at hfx₀
  linarith

/-- Primal feasible set `{x ∈ K | A x = b}`. -/
@[expose] def primalFeasible (K : Set V) (A : V →ₗ[ℝ] W) (b : W) : Set V :=
  {x : V | x ∈ K ∧ A x = b}

/-- Dual feasible set `{y : W | c - A* y ∈ K*}`. -/
@[expose] def dualFeasible [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (K : Set V) (A : V →ₗ[ℝ] W) (c : V) : Set W :=
  {y : W | c - A.adjoint y ∈ dualCone K}

/-- Primal optimal value `inf {⟪c, x⟫ | x ∈ K, A x = b}`. -/
@[expose] noncomputable def primalVal (K : Set V) (A : V →ₗ[ℝ] W) (b : W) (c : V) : ℝ :=
  sInf ((fun x : V ↦ ⟪c, x⟫) '' primalFeasible K A b)

/-- Dual optimal value `sup {⟪b, y⟫ | c - A* y ∈ K*}`. -/
@[expose] noncomputable def dualVal [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (K : Set V) (A : V →ₗ[ℝ] W) (b : W) (c : V) : ℝ :=
  sSup ((fun y : W ↦ ⟪b, y⟫) '' dualFeasible K A c)

/-- **Conic weak duality**: for every primal-feasible `x` and dual-feasible `y`,
`⟪b, y⟫ ≤ ⟪c, x⟫`. -/
theorem weak_duality [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {K : Set V} {A : V →ₗ[ℝ] W} {b : W} {c : V} {x : V} {y : W}
    (hx : x ∈ primalFeasible K A b) (hy : y ∈ dualFeasible K A c) :
    ⟪b, y⟫ ≤ ⟪c, x⟫ := by
  have hnn : 0 ≤ ⟪c - A.adjoint y, x⟫ := hy x hx.1
  rw [inner_sub_left, LinearMap.adjoint_inner_left, hx.2, real_inner_comm b y] at hnn
  linarith

/-- **Conic strong duality under primal Slater's condition**: if the primal problem is feasible
with bounded-below objective and strictly feasible (`∃ x₀ ∈ interior K, A x₀ = b`), then the dual
supremum is attained at some `y* ∈ dualFeasible K A c` with `⟪b, y*⟫ = primalVal K A b c` and
`primalVal K A b c = dualVal K A b c`. -/
theorem strong_duality_of_primal_slater [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {K : Set V} (hK : IsClosedConvexCone K) {A : V →ₗ[ℝ] W} {b : W} {c : V}
    (hbdd : BddBelow ((fun x : V ↦ ⟪c, x⟫) '' primalFeasible K A b))
    {x₀ : V} (hx₀_int : x₀ ∈ interior K) (hx₀_eq : A x₀ = b) :
    (∃ y : W, y ∈ dualFeasible K A c ∧ ⟪b, y⟫ = primalVal K A b c) ∧
      primalVal K A b c = dualVal K A b c := by
  set R : Submodule ℝ W := LinearMap.range A
  have hb_mem : b ∈ R := ⟨x₀, hx₀_eq⟩
  let bR : R := ⟨b, hb_mem⟩
  let AR : V →L[ℝ] R := A.rangeRestrict.toContinuousLinearMap
  have hAR_surj : LinearMap.range (AR : V →ₗ[ℝ] R) = ⊤ :=
    LinearMap.range_eq_top.mpr A.surjective_rangeRestrict
  obtain ⟨BR, hBR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective AR hAR_surj
  have hAR_BR : ∀ z : R, AR (BR z) = z := fun z ↦
    ContinuousLinearMap.ext_iff.mp hBR z
  set pstar : ℝ := primalVal K A b c
  have hx₀_feas : x₀ ∈ primalFeasible K A b := ⟨interior_subset hx₀_int, hx₀_eq⟩
  let C : Set (ℝ × R) :=
    {q : ℝ × R | ∃ x ∈ interior K, ⟪c, x⟫ < q.1 ∧ AR x - bR = q.2}
  have hC_conv : Convex ℝ C := by
    rintro ⟨t₁, w₁⟩ ⟨x₁, hx₁, ht₁, hw₁⟩ ⟨t₂, w₂⟩ ⟨x₂, hx₂, ht₂, hw₂⟩ α β hα hβ hab
    dsimp only at ht₁ hw₁ ht₂ hw₂
    refine ⟨α • x₁ + β • x₂, hK.convex.interior hx₁ hx₂ hα hβ hab, ?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      change α * ⟪c, x₁⟫ + β * ⟪c, x₂⟫ < α * t₁ + β * t₂
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [zero_add] at hab; subst hab; simpa using ht₂
      · have : α * ⟪c, x₁⟫ < α * t₁ := mul_lt_mul_of_pos_left ht₁ hα_pos
        have : β * ⟪c, x₂⟫ ≤ β * t₂ := mul_le_mul_of_nonneg_left ht₂.le hβ
        linarith
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul]
      rw [← hw₁, ← hw₂]
      calc α • AR x₁ + β • AR x₂ - bR
          = α • AR x₁ + β • AR x₂ - (α + β) • bR := by rw [hab, one_smul]
        _ = α • (AR x₁ - bR) + β • (AR x₂ - bR) := by
            rw [add_smul, smul_sub, smul_sub]; abel
  have hC_open : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t₁, w₁⟩ ⟨x₁, hx₁, ht₁, hw₁⟩
    dsimp only at ht₁ hw₁
    let φ : ℝ × R → V := fun q ↦ x₁ + BR (q.2 - w₁)
    have hφ_cont : Continuous φ :=
      continuous_const.add (BR.continuous.comp (continuous_snd.sub continuous_const))
    have hφ_at : φ (t₁, w₁) = x₁ := by simp [φ]
    let U : Set (ℝ × R) :=
      φ ⁻¹' (interior K) ∩ {q : ℝ × R | ⟪c, φ q⟫ < q.1}
    have hU_open : IsOpen U :=
      (isOpen_interior.preimage hφ_cont).inter
        (isOpen_lt (continuous_const.inner hφ_cont) continuous_fst)
    have hmem_U : (t₁, w₁) ∈ U := ⟨by simpa [hφ_at] using hx₁, by simpa [hφ_at] using ht₁⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hmem_U) ?_
    rintro ⟨t₂, w₂⟩ ⟨hK₂, hlt₂⟩
    refine ⟨φ (t₂, w₂), hK₂, hlt₂, ?_⟩
    simp only [φ, map_add, hAR_BR]
    rw [← hw₁]
    abel
  have hp_notMem : (pstar, (0 : R)) ∉ C := by
    rintro ⟨x, hx_int, hlt, hzero⟩
    have hAx : A x = b := by
      have : AR x = bR := sub_eq_zero.mp hzero
      exact congrArg Subtype.val this
    have hle : pstar ≤ ⟪c, x⟫ := csInf_le hbdd ⟨x, ⟨interior_subset hx_int, hAx⟩, rfl⟩
    linarith
  obtain ⟨f, hf_sep⟩ := geometric_hahn_banach_point_open hC_conv hC_open hp_notMem
  set lam : ℝ := f (1, 0)
  let fR : StrongDual ℝ R := f.comp (ContinuousLinearMap.inr ℝ ℝ R)
  let yR : R := (InnerProductSpace.toDual ℝ R).symm (-fR)
  have hf_decomp : ∀ (t : ℝ) (w : R), f (t, w) = lam * t - ⟪yR, w⟫ := fun t w ↦ by
    have hsplit : (t, w) = t • ((1 : ℝ), (0 : R)) + (0, w) := by ext <;> simp
    have hyR_eq : -⟪yR, w⟫ = f (0, w) := by
      have : ⟪yR, w⟫ = -f (0, w) := by simp [yR, fR]
      linarith
    rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm t lam, ← hyR_eq]
    ring
  have hARx₀ : AR x₀ - bR = 0 := Subtype.ext (by simp [AR, bR, hx₀_eq])
  have hlam_pos : 0 < lam := by
    have hc1 : (⟪c, x₀⟫ + 1, (0 : R)) ∈ C := ⟨x₀, hx₀_int, by linarith, hARx₀⟩
    have hsep1 := hf_sep _ hc1
    rw [hf_decomp, hf_decomp, inner_zero_right, sub_zero, sub_zero] at hsep1
    have hp_le : pstar ≤ ⟪c, x₀⟫ := csInf_le hbdd ⟨x₀, hx₀_feas, rfl⟩
    by_contra hnp
    have hle0 : lam ≤ 0 := not_lt.mp hnp
    have : lam * (⟪c, x₀⟫ + 1) ≤ lam * pstar :=
      mul_le_mul_of_nonpos_left (by linarith) hle0
    linarith
  let y : W := lam⁻¹ • (yR : W)
  have hineq_int : ∀ x ∈ interior K, pstar ≤ ⟪c - A.adjoint y, x⟫ + ⟪b, y⟫ := by
    intro x hx
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmem : (⟪c, x⟫ + δ, AR x - bR) ∈ C := ⟨x, hx, by linarith, rfl⟩
    have hsep := hf_sep _ hmem
    rw [hf_decomp, hf_decomp, inner_zero_right, sub_zero] at hsep
    have hinner_coe : ⟪(yR : W), A x - b⟫ = ⟪yR, AR x - bR⟫ := rfl
    have hy_inner : ⟪y, A x - b⟫ = lam⁻¹ * ⟪yR, AR x - bR⟫ := by
      rw [← hinner_coe]
      simp [y, inner_smul_left]
    have hdiv : pstar < (⟪c, x⟫ + δ) - lam⁻¹ * ⟪yR, AR x - bR⟫ := by
      have hmul := mul_lt_mul_of_pos_left hsep (inv_pos.mpr hlam_pos)
      field_simp [hlam_pos.ne'] at hmul ⊢
      linarith
    have hident : ⟪c, x⟫ - ⟪y, A x - b⟫ = ⟪c - A.adjoint y, x⟫ + ⟪b, y⟫ := by
      rw [inner_sub_right, inner_sub_left, LinearMap.adjoint_inner_left, real_inner_comm b y]
      ring
    linarith
  have hcl_eq : closure (interior K) = K :=
    (hK.convex.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀_int⟩).trans
      hK.isClosed.closure_eq
  have hineq_K : ∀ x ∈ K, pstar ≤ ⟪c - A.adjoint y, x⟫ + ⟪b, y⟫ := by
    have hclosed_S : IsClosed {x : V | pstar ≤ ⟪c - A.adjoint y, x⟫ + ⟪b, y⟫} :=
      isClosed_le continuous_const ((continuous_const.inner continuous_id).add continuous_const)
    intro x hx
    rw [← hcl_eq] at hx
    exact closure_minimal (fun z hz ↦ hineq_int z hz) hclosed_S hx
  have hp_le_by : pstar ≤ ⟪b, y⟫ := by
    simpa using hineq_K 0 hK.zero_mem
  have hy_feas : y ∈ dualFeasible K A c := by
    intro x hx
    by_contra hneg
    push Not at hneg
    set M : ℝ := (|pstar - ⟪b, y⟫| + 1) / (-⟪c - A.adjoint y, x⟫)
    have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
    have h1 := hineq_K (M • x) (hK.smul_mem hM_pos.le hx)
    rw [inner_smul_right] at h1
    have hmul : M * ⟪c - A.adjoint y, x⟫ = -(|pstar - ⟪b, y⟫| + 1) := by
      dsimp [M]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    linarith [le_abs_self (-(pstar - ⟪b, y⟫)), abs_neg (pstar - ⟪b, y⟫)]
  have hby_le_p : ⟪b, y⟫ ≤ pstar := by
    refine le_csInf ⟨⟪c, x₀⟫, ⟨x₀, hx₀_feas, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact weak_duality hx hy_feas
  have hy_eq : ⟪b, y⟫ = pstar := le_antisymm hby_le_p hp_le_by
  refine ⟨⟨y, hy_feas, hy_eq⟩, ?_⟩
  have hdual_bdd : BddAbove ((fun y' : W ↦ ⟪b, y'⟫) '' dualFeasible K A c) := by
    refine ⟨⟪c, x₀⟫, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact weak_duality hx₀_feas hy'
  refine le_antisymm ?_ ?_
  · rw [← hy_eq]
    exact le_csSup hdual_bdd ⟨y, hy_feas, rfl⟩
  · refine csSup_le ⟨⟪b, y⟫, ⟨y, hy_feas, rfl⟩⟩ ?_
    rintro _ ⟨y', hy', rfl⟩
    refine le_csInf ⟨⟪c, x₀⟫, ⟨x₀, hx₀_feas, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact weak_duality hx hy'

/-- **Conic strong duality under dual Slater's condition**: if the primal problem is feasible and
the dual problem is strictly feasible (`∃ y₀ : W, c - A.adjoint y₀ ∈ interior (dualCone K)`), then
the primal infimum is attained at some `x* ∈ primalFeasible K A b` with
`⟪c, x*⟫ = primalVal K A b c` and `primalVal K A b c = dualVal K A b c`. -/
theorem strong_duality_of_dual_slater [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {K : Set V} (hK : IsClosedConvexCone K) {A : V →ₗ[ℝ] W} {b : W} {c : V}
    (hfeas : (primalFeasible K A b).Nonempty)
    {y₀ : W} (hy₀_int : c - A.adjoint y₀ ∈ interior (dualCone K)) :
    (∃ x : V, x ∈ primalFeasible K A b ∧ ⟪c, x⟫ = primalVal K A b c) ∧
      primalVal K A b c = dualVal K A b c := by
  obtain ⟨x_feas, hx_feas⟩ := hfeas
  -- Apply primal Slater strong duality to the reformulated dual program on WithLp 2 (W × V).
  let K' : Set (WithLp 2 (W × V)) := {p : WithLp 2 (W × V) | p.snd ∈ dualCone K}
  have hK' : IsClosedConvexCone K' := {
    isClosed := (isClosedConvexCone_dualCone K).isClosed.preimage
      (@WithLp.continuous_snd 2 W V _ _)
    convex := fun p₁ hp₁ p₂ hp₂ α β hα hβ hab ↦
      (isClosedConvexCone_dualCone K).convex hp₁ hp₂ hα hβ hab
    zero_mem := (isClosedConvexCone_dualCone K).zero_mem
    smul_mem := fun ht _ hp ↦ (isClosedConvexCone_dualCone K).smul_mem ht hp
  }
  let L : WithLp 2 (W × V) →ₗ[ℝ] V :=
    { toFun := fun p ↦ A.adjoint p.fst + p.snd
      map_add' := fun p q ↦ by simp [map_add]; abel
      map_smul' := fun r p ↦ by simp [map_smul, smul_add] }
  let c' : WithLp 2 (W × V) := WithLp.toLp 2 (-b, (0 : V))
  let p₀ : WithLp 2 (W × V) := WithLp.toLp 2 (y₀, c - A.adjoint y₀)
  have hp₀_eq : L p₀ = c := by
    change A.adjoint y₀ + (c - A.adjoint y₀) = c
    abel
  have hp₀_int : p₀ ∈ interior K' := by
    have hopen : IsOpen {p : WithLp 2 (W × V) | p.snd ∈ interior (dualCone K)} :=
      isOpen_interior.preimage (@WithLp.continuous_snd 2 W V _ _)
    have hsub : {p : WithLp 2 (W × V) | p.snd ∈ interior (dualCone K)} ⊆ K' :=
      fun _ hp ↦ interior_subset (s := dualCone K) hp
    exact interior_maximal hsub hopen hy₀_int
  have hbdd' : BddBelow ((fun p : WithLp 2 (W × V) ↦ ⟪c', p⟫) '' primalFeasible K' L c) := by
    refine ⟨-⟪c, x_feas⟫, ?_⟩
    rintro _ ⟨p, ⟨hpK', hpL⟩, rfl⟩
    have hp2 : p.snd = c - A.adjoint p.fst := eq_sub_of_add_eq' hpL
    have hy_feas : p.fst ∈ dualFeasible K A c := by dsimp [dualFeasible]; rwa [← hp2]
    have hw := weak_duality hx_feas hy_feas
    have hinner : ⟪c', p⟫ = -⟪b, p.fst⟫ := by
      rw [WithLp.prod_inner_apply]
      simp [c']
    linarith
  obtain ⟨⟨z, hz_feas, hz_val⟩, _⟩ :=
    strong_duality_of_primal_slater hK' hbdd' hp₀_int hp₀_eq
  -- Unpack z ∈ dualFeasible K' L c', i.e., c' - L.adjoint z ∈ dualCone K'.
  have hz_mem : ∀ p : WithLp 2 (W × V), p.snd ∈ dualCone K → 0 ≤ ⟪c', p⟫ - ⟪z, L p⟫ := by
    intro p hp
    have h1 := hz_feas p hp
    rwa [inner_sub_left, LinearMap.adjoint_inner_left] at h1
  let x_star : V := -z
  have hAx_star : A x_star = b := by
    have hall : ∀ w : W, 0 ≤ ⟪A x_star - b, w⟫ := by
      intro w
      have h := hz_mem (WithLp.toLp 2 (w, 0)) (isClosedConvexCone_dualCone K).zero_mem
      have h1 : ⟪c', WithLp.toLp 2 (w, (0 : V))⟫ = -⟪b, w⟫ := by
        rw [WithLp.prod_inner_apply]; simp [c']
      have h2 : ⟪z, L (WithLp.toLp 2 (w, 0))⟫ = -⟪A x_star, w⟫ := by
        have hLw : L (WithLp.toLp 2 (w, 0)) = A.adjoint w := by
          change A.adjoint w + 0 = A.adjoint w
          simp
        rw [hLw, LinearMap.adjoint_inner_right]
        simp [x_star]
      rw [inner_sub_left]
      linarith
    have hself := hall (-(A x_star - b))
    rw [inner_neg_right] at hself
    have hnorm0 : ⟪A x_star - b, A x_star - b⟫ = 0 :=
      le_antisymm (by linarith) real_inner_self_nonneg
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
  have hx_star_K : x_star ∈ K := by
    rw [← dualCone_dualCone hK]
    intro s hs
    have h := hz_mem (WithLp.toLp 2 (0, s)) hs
    have h1 : ⟪c', WithLp.toLp 2 ((0 : W), s)⟫ = 0 := by
      rw [WithLp.prod_inner_apply]; simp [c']
    have h2 : L (WithLp.toLp 2 (0, s)) = s := by
      change A.adjoint 0 + s = s
      simp
    rw [h1, h2] at h
    have : ⟪x_star, s⟫ = -⟪z, s⟫ := by simp [x_star]
    linarith
  have hx_star_feas : x_star ∈ primalFeasible K A b := ⟨hx_star_K, hAx_star⟩
  have hy₀_feas : y₀ ∈ dualFeasible K A c := interior_subset (s := dualCone K) hy₀_int
  have hbdd_prim : BddBelow ((fun x : V ↦ ⟪c, x⟫) '' primalFeasible K A b) := by
    refine ⟨⟪b, y₀⟫, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact weak_duality hx hy₀_feas
  have hbdd_dual : BddAbove ((fun y : W ↦ ⟪b, y⟫) '' dualFeasible K A c) := by
    refine ⟨⟪c, x_feas⟫, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact weak_duality hx_feas hy
  have hp'_ge : -dualVal K A b c ≤ primalVal K' L c c' := by
    refine le_csInf ⟨⟪c', p₀⟫, ⟨p₀, ⟨interior_subset hp₀_int, hp₀_eq⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, ⟨hpK', hpL⟩, rfl⟩
    have hp2 : p.snd = c - A.adjoint p.fst := eq_sub_of_add_eq' hpL
    have hy_feas : p.fst ∈ dualFeasible K A c := by dsimp [dualFeasible]; rwa [← hp2]
    have hle_sup : ⟪b, p.fst⟫ ≤ dualVal K A b c := le_csSup hbdd_dual ⟨p.fst, hy_feas, rfl⟩
    have hinner : ⟪c', p⟫ = -⟪b, p.fst⟫ := by
      rw [WithLp.prod_inner_apply]; simp [c']
    linarith
  have hcx_le_d : ⟪c, x_star⟫ ≤ dualVal K A b c := by
    have hcz : ⟪c, z⟫ = -⟪c, x_star⟫ := by simp [x_star]
    linarith [hz_val, hp'_ge]
  have hp_le_cx : primalVal K A b c ≤ ⟪c, x_star⟫ :=
    csInf_le hbdd_prim ⟨x_star, hx_star_feas, rfl⟩
  have hd_le_p : dualVal K A b c ≤ primalVal K A b c := by
    refine csSup_le ⟨⟪b, y₀⟫, ⟨y₀, hy₀_feas, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    refine le_csInf ⟨⟪c, x_feas⟫, ⟨x_feas, hx_feas, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact weak_duality hx hy
  exact ⟨⟨x_star, hx_star_feas, by linarith⟩, by linarith⟩

end GeneralConicDuality

/-! ### Symmetric Matrix Space `SymmMat n` and Cone Dualities (`𝕊_+^n`, `CP_n`, `COP_n`) -/

section MatrixCones

/-- Real symmetric `n × n` matrices `{X : Matrix (Fin n) (Fin n) ℝ // X.IsSymm}`, equipped with
the Frobenius / trace inner product `⟪X, Y⟫ = (X.1 * Y.1).trace = ∑ i, ∑ j, X.1 i j * Y.1 i j`. -/
@[expose] def SymmMat (n : ℕ) : Type :=
  {X : Matrix (Fin n) (Fin n) ℝ // X.IsSymm}

namespace SymmMat

variable {n : ℕ}

@[ext]
theorem ext {X Y : SymmMat n} (h : X.val = Y.val) : X = Y :=
  Subtype.ext h

instance instAddCommGroup : AddCommGroup (SymmMat n) where
  add X Y := ⟨X.val + Y.val, X.property.add Y.property⟩
  zero := ⟨0, Matrix.isSymm_zero⟩
  neg X := ⟨-X.val, X.property.neg⟩
  sub X Y := ⟨X.val - Y.val, X.property.sub Y.property⟩
  nsmul k X := ⟨k • X.val, by
    ext i j
    rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.IsSymm.ext_iff.mp X.property j i]⟩
  zsmul k X := ⟨k • X.val, by
    ext i j
    rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.IsSymm.ext_iff.mp X.property j i]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

instance instModule : Module ℝ (SymmMat n) where
  smul c X := ⟨c • X.val, X.property.smul c⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

@[simp] theorem coe_zero : (0 : SymmMat n).val = 0 := rfl

@[simp] theorem coe_add (X Y : SymmMat n) : (X + Y).val = X.val + Y.val := rfl

@[simp] theorem coe_sub (X Y : SymmMat n) : (X - Y).val = X.val - Y.val := rfl

@[simp] theorem coe_neg (X : SymmMat n) : (-X).val = -X.val := rfl

@[simp] theorem coe_smul (c : ℝ) (X : SymmMat n) : (c • X).val = c • X.val := rfl

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → SymmMat n) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Linear injection embedding `SymmMat n` into `EuclideanSpace ℝ (Fin n × Fin n)` so that the
induced Euclidean inner product equals `∑ i, ∑ j, X i j * Y i j = (X * Y).trace`. -/
@[expose] noncomputable def toEuclid (n : ℕ)
  : SymmMat n →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun X := WithLp.toLp 2 (fun p : Fin n × Fin n ↦ X.val p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toEuclid_injective (n : ℕ) : Function.Injective (toEuclid n) := by
  intro X Y h
  ext i j
  exact congrFun (congrArg (WithLp.ofLp) h) (i, j)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SymmMat n) :=
  NormedAddCommGroup.induced (SymmMat n) (EuclideanSpace ℝ (Fin n × Fin n))
    (toEuclid n) (toEuclid_injective n)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (SymmMat n) :=
  InnerProductSpace.induced (𝕜 := ℝ) (toEuclid n)

instance instFiniteDimensional : FiniteDimensional ℝ (SymmMat n) :=
  FiniteDimensional.of_injective (toEuclid n) (toEuclid_injective n)

theorem inner_eq_sum (X Y : SymmMat n) :
    ⟪X, Y⟫ = ∑ i : Fin n, ∑ j : Fin n, X.val i j * Y.val i j := by
  rw [inner_induced_eq X Y (toEuclid n), PiLp.inner_apply, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change Y.val i j * X.val i j = X.val i j * Y.val i j
  ring

theorem inner_eq_trace_mul (X Y : SymmMat n) :
    ⟪X, Y⟫ = (X.val * Y.val).trace := by
  rw [inner_eq_sum]
  dsimp [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hY : Y.val j i = Y.val i j := congrFun (congrFun Y.property i) j
  rw [hY]

/-- Rank-one symmetric outer product `v vᵀ` in `SymmMat n`. -/
@[expose] def outerSelf (v : Fin n → ℝ) : SymmMat n :=
  ⟨Matrix.vecMulVec v v, by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]⟩

theorem inner_outerSelf (X : SymmMat n) (v : Fin n → ℝ) :
    ⟪X, outerSelf v⟫ = v ⬝ᵥ (X.val *ᵥ v) := by
  rw [inner_eq_sum]
  simp only [outerSelf, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem continuous_entry (i j : Fin n) : Continuous (fun X : SymmMat n ↦ X.val i j) := by
  have hcont : Continuous (toEuclid n) := by
    rw [continuous_iff_le_induced]
    exact le_rfl
  exact (PiLp.continuous_apply 2 _ (i, j)).comp hcont

/-- The positive semidefinite cone `𝕊_+^n` in `SymmMat n`. -/
@[expose] def psdCone (n : ℕ) : Set (SymmMat n) :=
  {Z : SymmMat n | Z.val.PosSemidef}

/-- The completely positive cone `CP_n` in `SymmMat n`. -/
@[expose] def cpCone (n : ℕ) : Set (SymmMat n) :=
  {Z : SymmMat n | Z.val.IsCompletelyPositiveMatrix}

/-- The copositive cone `COP_n` in `SymmMat n`. -/
@[expose] def copCone (n : ℕ) : Set (SymmMat n) :=
  {X : SymmMat n | (_root_.PaperLib.ConicOptimization.IsCopositive X.val)}

theorem mem_psdCone_iff {X : SymmMat n} :
    X ∈ psdCone n ↔ ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (X.val *ᵥ v) :=
  ⟨fun h v ↦ by simpa using h.dotProduct_mulVec_nonneg v,
    fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.property fun v ↦ by simpa using h v⟩

/-- **`(CP_n)* = COP_n`**: the dual cone of `cpCone n` is `copCone n`. -/
theorem dualCone_cpCone (n : ℕ) : dualCone (cpCone n) = copCone n := by
  ext X
  constructor
  · intro h v hv
    rw [← inner_outerSelf]
    exact h (outerSelf v) (Matrix.isCompletelyPositiveMatrix_vecMulVec_self hv)
  · intro hcop Z hZ
    obtain ⟨m, z, hz, hZ_eq⟩ := Matrix.isCompletelyPositiveMatrix_iff_sum_vecMulVec.mp hZ
    have hZ_symm : Z = ∑ k : Fin m, outerSelf (z k) := by
      ext i j
      rw [hZ_eq, coe_sum]
      simp [outerSelf, Matrix.sum_apply]
    rw [hZ_symm, inner_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [inner_outerSelf]
    exact hcop (z k) (hz k)

/-- **Closedness of `CP_n`** (via Carathéodory's theorem on the compact set of unit nonnegative
rank-one outer products). -/
theorem isClosed_cpCone (n : ℕ) : IsClosed (cpCone n) := by
  have hcont_sum : ∀ {α : Type} [TopologicalSpace α] (f : Fin n → α → ℝ),
      (∀ i, Continuous (f i)) → Continuous (fun x : α ↦ ∑ i : Fin n, f i x) := by
    intro α _ f hf
    have hall : ∀ s : Finset (Fin n), Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a).add ih
    exact hall Finset.univ
  let S_vec : Set (Fin n → ℝ) := {u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin n, u i ^ 2 = 1}
  have hS_closed : IsClosed S_vec := by
    have heq : S_vec = (⋂ i : Fin n, {u : Fin n → ℝ | 0 ≤ u i}) ∩
        {u : Fin n → ℝ | ∑ i : Fin n, u i ^ 2 = 1} := by
      ext u; simp [S_vec]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (hcont_sum (fun i (u : Fin n → ℝ) ↦ u i ^ 2) fun i ↦ (continuous_apply i).pow 2)
        continuous_const)
  have hS_bdd : Bornology.IsBounded S_vec := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u ⟨hu0, husq⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hu0 i)]
    have hle : u i ^ 2 ≤ 1 := by
      rw [← husq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
    nlinarith [hu0 i]
  have hS_compact : IsCompact S_vec := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have houter_cont : Continuous (outerSelf (n := n)) := by
    have hpi : Continuous (fun (u : Fin n → ℝ) (p : Fin n × Fin n) ↦ u p.1 * u p.2) :=
      continuous_pi fun p ↦ (continuous_apply p.1).mul (continuous_apply p.2)
    rw [continuous_induced_rng]
    exact (@PiLp.continuous_toLp 2 (Fin n × Fin n) (fun _ ↦ ℝ) _).comp hpi
  let H : Set (SymmMat n) := convexHull ℝ (outerSelf '' S_vec)
  have hH_compact : IsCompact H := (hS_compact.image houter_cont).convexHull
  have htr_outer : ∀ u ∈ S_vec, (outerSelf u).val.trace = 1 := fun u ⟨_, husq⟩ ↦ by
    simp [outerSelf, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, ← sq, husq]
  -- Characterize cpCone n: Z ∈ cpCone n ↔ Z = 0 ∨ (0 < Z.1.trace ∧ (Z.1.trace)⁻¹ • Z ∈ H).
  have hcp_iff : ∀ Z : SymmMat n, Z ∈ cpCone n ↔
      Z = 0 ∨ (0 < Z.val.trace ∧ (Z.val.trace)⁻¹ • Z ∈ H) := by
    intro Z
    constructor
    · intro hZ
      by_cases hZ0 : Z = 0
      · exact .inl hZ0
      · right
        obtain ⟨m, z, hz, hZ_eq⟩ := Matrix.isCompletelyPositiveMatrix_iff_sum_vecMulVec.mp hZ
        let nrmSq : Fin m → ℝ := fun k ↦ ∑ i : Fin n, (z k i) ^ 2
        have htr_Z : Z.val.trace = ∑ k : Fin m, nrmSq k := by
          simp only [hZ_eq, Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.vecMulVec_apply,
            ← sq, nrmSq]
          exact Finset.sum_comm
        have htr_pos : 0 < Z.val.trace := by
          refine lt_of_le_of_ne ?_ fun h0 ↦ hZ0 ?_
          · rw [htr_Z]; exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
          · have hsum0 : ∑ k : Fin m, ∑ i : Fin n, (z k i) ^ 2 = 0 := htr_Z.symm.trans h0.symm
            have hall0 : ∀ k i, z k i = 0 := fun k i ↦ by
              have hk0 : ∑ j : Fin n, (z k j) ^ 2 = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k (Finset.mem_univ k)
              have hi0 : (z k i) ^ 2 = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk0 i
                  (Finset.mem_univ i)
              exact sq_eq_zero_iff.mp hi0
            ext i j
            simp [hZ_eq, Matrix.sum_apply, Matrix.vecMulVec_apply, hall0]
        refine ⟨htr_pos, ?_⟩
        classical
        let supp : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < nrmSq k
        have hsupp_ne : supp.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : Z.val.trace = 0 := by
            rw [htr_Z]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hk_not : ¬ (0 < nrmSq k) := fun hp ↦
              Finset.notMem_empty k (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
            exact le_antisymm (not_lt.mp hk_not) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          exact htr_pos.ne' h0
        let w : Fin m → ℝ := fun k ↦ nrmSq k / Z.val.trace
        let pt : Fin m → SymmMat n := fun k ↦
          outerSelf (fun i ↦ z k i / Real.sqrt (nrmSq k))
        have hw_nn : ∀ k ∈ supp, 0 ≤ w k := fun k hk ↦
          div_nonneg (Finset.mem_filter.mp hk).2.le htr_pos.le
        have hw_sum : ∑ k ∈ supp, w k = 1 := by
          have hsub : ∑ k ∈ supp, nrmSq k = ∑ k : Fin m, nrmSq k := by
            refine Finset.sum_subset (Finset.subset_univ supp) fun k _ hk ↦ ?_
            have hnp : ¬ (0 < nrmSq k) := fun hp ↦
              hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
            exact le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          dsimp [w]
          rw [← Finset.sum_div, hsub, ← htr_Z, div_self htr_pos.ne']
        have hpt_mem : ∀ k ∈ supp, pt k ∈ outerSelf '' S_vec := fun k hk ↦ by
          have hk_pos : 0 < nrmSq k := (Finset.mem_filter.mp hk).2
          refine ⟨fun i ↦ z k i / Real.sqrt (nrmSq k), ⟨fun i ↦ div_nonneg (hz k i)
            (Real.sqrt_nonneg _), ?_⟩, rfl⟩
          have hsq : ∀ i : Fin n, (z k i / Real.sqrt (nrmSq k)) ^ 2 = (z k i) ^ 2 / nrmSq k :=
            fun i ↦ by rw [div_pow, Real.sq_sqrt hk_pos.le]
          simp_rw [hsq, ← Finset.sum_div]
          exact div_self hk_pos.ne'
        have hcomb : supp.centerMass w pt ∈ H :=
          (convex_convexHull ℝ _).centerMass_mem hw_nn (by linarith)
            fun k hk ↦ subset_convexHull ℝ _ (hpt_mem k hk)
        have hcm_eq : supp.centerMass w pt = (Z.val.trace)⁻¹ • Z := by
          dsimp [Finset.centerMass]
          rw [hw_sum, inv_one, one_smul]
          have hsum_eq : ∑ k ∈ supp, w k • pt k =
              ∑ k ∈ supp, (Z.val.trace)⁻¹ • outerSelf (z k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_pos : 0 < nrmSq k := (Finset.mem_filter.mp hk).2
            ext a b
            change w k * (pt k).val a b = (Z.val.trace)⁻¹ * (z k a * z k b)
            dsimp only [w, pt, outerSelf, Matrix.vecMulVec_apply]
            have hsq : Real.sqrt (nrmSq k) * Real.sqrt (nrmSq k) = nrmSq k :=
              Real.mul_self_sqrt hk_pos.le
            calc nrmSq k / Z.val.trace *
                  (z k a / Real.sqrt (nrmSq k) * (z k b / Real.sqrt (nrmSq k)))
                = (nrmSq k / (Real.sqrt (nrmSq k) * Real.sqrt (nrmSq k))) *
                  ((Z.val.trace)⁻¹ * (z k a * z k b)) := by ring
              _ = (Z.val.trace)⁻¹ * (z k a * z k b) := by rw [hsq, div_self hk_pos.ne', one_mul]
          have hfull : ∑ k : Fin m, (Z.val.trace)⁻¹ • outerSelf (z k) =
              ∑ k ∈ supp, (Z.val.trace)⁻¹ • outerSelf (z k) := by
            refine (Finset.sum_subset (Finset.subset_univ supp) fun k _ hk ↦ ?_).symm
            have hnp : ¬ (0 < nrmSq k) := fun hp ↦
              hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
            have hk0 : nrmSq k = 0 :=
              le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            have hz0 : ∀ a, z k a = 0 := fun a ↦ sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk0 a
                (Finset.mem_univ a))
            ext a b
            change (Z.val.trace)⁻¹ * (z k a * z k b) = 0
            simp [hz0]
          rw [hsum_eq, ← hfull]
          ext i j
          have hcoe_sum : ∀ s : Finset (Fin m), ∀ f : Fin m → SymmMat n,
              (∑ k ∈ s, f k).val i j = ∑ k ∈ s, (f k).val i j := fun s f ↦ by
            classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact congrArg₂ (· + ·) rfl ih
          rw [hcoe_sum]
          change (∑ k : Fin m, (Z.val.trace)⁻¹ * (z k i * z k j)) = (Z.val.trace)⁻¹ * Z.val i j
          simp [hZ_eq, Matrix.vecMulVec_apply, Finset.mul_sum]
        rwa [← hcm_eq]
    · rintro (rfl | ⟨htr_pos, hmemH⟩)
      · exact Matrix.isCompletelyPositiveMatrix_zero
      · have hH_sub : H ⊆ cpCone n :=
          convexHull_min (by
            rintro _ ⟨u, ⟨hu0, _⟩, rfl⟩
            exact Matrix.isCompletelyPositiveMatrix_vecMulVec_self hu0)
            (fun X₁ h₁ X₂ h₂ a b ha hb _ ↦ by
              change (a • X₁.val + b • X₂.val).IsCompletelyPositiveMatrix
              exact (h₁.smul ha).add (h₂.smul hb))
        have hscaled : (Z.val.trace)⁻¹ • Z ∈ cpCone n := hH_sub hmemH
        have hback : (Z.val.trace • ((Z.val.trace)⁻¹ • Z.val)).IsCompletelyPositiveMatrix :=
          hscaled.smul htr_pos.le
        rwa [smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul] at hback
  -- Express cpCone n as the image of [0, ∞) × H under (t, Y) ↦ t • Y via sequential compactness!
  rw [← isSeqClosed_iff_isClosed]
  intro seq Z hmem hlim
  have htr_cont : Continuous (fun X : SymmMat n ↦ X.val.trace) :=
    hcont_sum _ fun i ↦ continuous_entry i i
  have htr_lim : Filter.Tendsto (fun m ↦ (seq m).val.trace) Filter.atTop (nhds Z.val.trace) :=
    (htr_cont.tendsto Z).comp hlim
  by_cases hZ0 : Z = 0
  · rw [hZ0]; exact Matrix.isCompletelyPositiveMatrix_zero
  · -- Pick u₀ ∈ H if H nonempty; handle n = 0 separately.
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exfalso; apply hZ0; ext i; exact Fin.elim0 i
    · classical
      let u₀ : Fin n → ℝ := Pi.single ⟨0, hn_pos⟩ 1
      have hu₀_S : u₀ ∈ S_vec := by
        refine ⟨fun i ↦ by simp [u₀, Pi.single_apply]; split_ifs <;> norm_num, ?_⟩
        rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
        · simp [u₀]
        · intro b _ hb; simp [u₀, Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      let Y₀ : SymmMat n := outerSelf u₀
      have hY₀_H : Y₀ ∈ H := subset_convexHull ℝ _ ⟨u₀, hu₀_S, rfl⟩
      let yseq : ℕ → SymmMat n := fun m ↦
        if seq m = 0 then Y₀ else ((seq m).val.trace)⁻¹ • seq m
      have hyseq_H : ∀ m, yseq m ∈ H := fun m ↦ by
        dsimp [yseq]
        split_ifs with hm0
        · exact hY₀_H
        · exact ((hcp_iff (seq m)).mp (hmem m)).resolve_left hm0 |>.2
      obtain ⟨Y_lim, hY_H, φ, hφ_mono, hφ_lim⟩ := hH_compact.tendsto_subseq hyseq_H
      have hprod_eq : ∀ m, ((seq (φ m)).val.trace) • yseq (φ m) = seq (φ m) := fun m ↦ by
        dsimp [yseq]
        split_ifs with hm0
        · rw [hm0]; simp
        · have htr_p := ((hcp_iff (seq (φ m))).mp (hmem (φ m))).resolve_left hm0 |>.1
          rw [smul_smul, mul_inv_cancel₀ htr_p.ne', one_smul]
      have hprod_lim1 : Filter.Tendsto (fun m ↦ ((seq (φ m)).val.trace) • yseq (φ m)) Filter.atTop
          (nhds (Z.val.trace • Y_lim)) :=
        (htr_lim.comp hφ_mono.tendsto_atTop).smul hφ_lim
      have hprod_lim2 : Filter.Tendsto (fun m ↦ ((seq (φ m)).val.trace) • yseq (φ m)) Filter.atTop
          (nhds Z) := by
        simp_rw [hprod_eq]
        exact hlim.comp hφ_mono.tendsto_atTop
      have hZ_eq_Y : Z = Z.val.trace • Y_lim := tendsto_nhds_unique hprod_lim2 hprod_lim1
      have htr_nn : 0 ≤ Z.val.trace :=
        ge_of_tendsto htr_lim <| Filter.Eventually.of_forall fun m ↦ by
          rcases (hcp_iff (seq m)).mp (hmem m) with hm0 | ⟨hp, _⟩
          · rw [hm0]; simp
          · exact hp.le
      have hH_sub : H ⊆ cpCone n :=
        convexHull_min (by
          rintro _ ⟨u, ⟨hu0, _⟩, rfl⟩
          exact Matrix.isCompletelyPositiveMatrix_vecMulVec_self hu0)
          (fun X₁ h₁ X₂ h₂ a b ha hb _ ↦ by
            change (a • X₁.val + b • X₂.val).IsCompletelyPositiveMatrix
            exact (h₁.smul ha).add (h₂.smul hb))
      rw [hZ_eq_Y]
      change (Z.val.trace • Y_lim.val).IsCompletelyPositiveMatrix
      exact (hH_sub hY_H).smul htr_nn

theorem isClosedConvexCone_cpCone (n : ℕ) : IsClosedConvexCone (cpCone n) where
  isClosed := isClosed_cpCone n
  convex X₁ h₁ X₂ h₂ a b ha hb _ := by
    change (a • X₁.val + b • X₂.val).IsCompletelyPositiveMatrix
    exact (h₁.smul ha).add (h₂.smul hb)
  zero_mem := Matrix.isCompletelyPositiveMatrix_zero
  smul_mem ht X hx := by
    change ( _ • X.val).IsCompletelyPositiveMatrix
    exact hx.smul ht

/-- **`(COP_n)* = CP_n`**: the dual cone of `copCone n` is `cpCone n`. -/
theorem dualCone_copCone (n : ℕ) : dualCone (copCone n) = cpCone n := by
  rw [← dualCone_cpCone n]
  exact dualCone_dualCone (isClosedConvexCone_cpCone n)

/-- **`(𝕊_+^n)* = 𝕊_+^n`**: self-duality of the positive semidefinite cone in `SymmMat n`. -/
theorem dualCone_psdCone (n : ℕ) : dualCone (psdCone n) = psdCone n := by
  let S : Set (SymmMat n) := Set.range (outerSelf (n := n))
  have hdual_S : dualCone S = psdCone n := by
    ext X
    rw [mem_psdCone_iff]
    constructor
    · intro h v
      rw [← inner_outerSelf]
      exact h (outerSelf v) ⟨v, rfl⟩
    · rintro h _ ⟨v, rfl⟩
      rw [inner_outerSelf]
      exact h v
  have hpsd_closed : IsClosedConvexCone (psdCone n) := by
    rw [← hdual_S]
    exact isClosedConvexCone_dualCone S
  have hS_sub : S ⊆ psdCone n := by
    rintro _ ⟨v, rfl⟩
    rw [mem_psdCone_iff]
    intro x
    have hq : x ⬝ᵥ ((outerSelf v).val *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
      simp only [outerSelf, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq]
    exact sq_nonneg _
  have hsub1 : dualCone (psdCone n) ⊆ psdCone n := by
    intro Y hY
    rw [← hdual_S]
    exact fun X hX ↦ hY X (hS_sub hX)
  have hsub2 : psdCone n ⊆ dualCone (psdCone n) := by
    intro Y hY X hX
    rw [inner_eq_trace_mul]
    have hY_herm : Y.val.IsHermitian := hY.isHermitian
    have hspec : Y.val = (hY_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal hY_herm.eigenvalues *
        (hY_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hY_herm.spectral_theorem
    set Q : Matrix (Fin n) (Fin n) ℝ := hY_herm.eigenvectorUnitary.val
    set μ : Fin n → ℝ := hY_herm.eigenvalues
    have htr : (Y.val * X.val).trace = ∑ i : Fin n, μ i * (Qᵀ * X.val * Q) i i := by
      calc (Y.val * X.val).trace
          = (Q * (Matrix.diagonal μ * (Qᵀ * X.val))).trace := by
              rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (Matrix.diagonal μ * (Qᵀ * X.val) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal μ * (Qᵀ * X.val * Q)).trace := by rw [Matrix.mul_assoc]
        _ = ∑ i : Fin n, μ i * (Qᵀ * X.val * Q) i i := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
                ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [htr]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hY.eigenvalues_nonneg i) ?_
    have hq : (Qᵀ * X.val * Q) i i = (fun j ↦ Q j i) ⬝ᵥ (X.val *ᵥ fun j ↦ Q j i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hq]
    simpa using hX.dotProduct_mulVec_nonneg (fun j ↦ Q j i)
  exact Set.Subset.antisymm hsub1 hsub2

theorem isClosedConvexCone_psdCone (n : ℕ) : IsClosedConvexCone (psdCone n) := by
  rw [← dualCone_psdCone n]
  exact isClosedConvexCone_dualCone (psdCone n)

theorem isClosedConvexCone_copCone (n : ℕ) : IsClosedConvexCone (copCone n) := by
  rw [← dualCone_cpCone n]
  exact isClosedConvexCone_dualCone (cpCone n)

end SymmMat

/-! ### Private Non-Vacuity Witness -/

example : primalVal (SymmMat.cpCone 2) (0 : SymmMat 2 →ₗ[ℝ] ℝ) (0 : ℝ)
    (⟨1, Matrix.isSymm_one⟩ : SymmMat 2) = 0 := by
  let c1 : SymmMat 2 := ⟨1, Matrix.isSymm_one⟩
  have h0 : (0 : SymmMat 2) ∈ primalFeasible (SymmMat.cpCone 2) (0 : SymmMat 2 →ₗ[ℝ] ℝ) 0 :=
    ⟨Matrix.isCompletelyPositiveMatrix_zero, rfl⟩
  change primalVal (SymmMat.cpCone 2) (0 : SymmMat 2 →ₗ[ℝ] ℝ) (0 : ℝ) c1 = 0
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨0, h0, by simp⟩
    rintro _ ⟨Z, ⟨hZ, _⟩, rfl⟩
    dsimp only
    rw [SymmMat.inner_eq_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa [c1] using hZ.nonneg i i
    · simp [c1, hij]
  · refine le_csInf ⟨0, ⟨0, h0, by simp⟩⟩ ?_
    rintro _ ⟨Z, ⟨hZ, _⟩, rfl⟩
    dsimp only
    rw [SymmMat.inner_eq_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa [c1] using hZ.nonneg i i
    · simp [c1, hij]

end MatrixCones

end PaperLib.ConicOptimization
