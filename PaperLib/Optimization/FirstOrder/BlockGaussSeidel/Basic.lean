module

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Constrained Two-Block Nonlinear Gauss–Seidel Methods

Sequential coercivity on subsets, Weierstrass global minimum attainment on proper normed spaces,
constrained two-block nonlinear Gauss–Seidel (alternating minimization) iterations, and the
Grippo–Sciandrone blockwise global optimality and first-order variational stationarity theorems:

1. **Sequential coercivity on subsets** (`PaperLib.Optimization.IsSeqCoerciveOn`): equivalence
   with boundedness of real sublevel sets
   (`PaperLib.Optimization.isSeqCoerciveOn_iff_isBounded_sublevel`) and extended-real norm
   coercivity (`PaperLib.Optimization.isSeqCoerciveOn_iff_isNormCoerciveOn`), domain and pointwise
   dominance calculus, product coercivity criteria with one bounded factor
   (`PaperLib.Optimization.isSeqCoerciveOn_prod_of_isBounded_right`,
   `PaperLib.Optimization.isSeqCoerciveOn_prod_of_isBounded_left`), sublevel compactness
   (`PaperLib.Optimization.IsSeqCoerciveOn.isCompact_sublevel`), and Weierstrass global attainment
   (`PaperLib.Optimization.IsSeqCoerciveOn.exists_isMinOn`) on proper normed spaces.
2. **Constrained two-block nonlinear Gauss–Seidel iteration**
   (`PaperLib.Optimization.IsTwoBlockGSSeq`, `PaperLib.Optimization.twoBlockGSStep`,
   `PaperLib.Optimization.twoBlockGSSeq`): all-time feasibility, restriction congruence
   (`PaperLib.Optimization.IsTwoBlockGSSeq.congr_on`), classical recursive sequence construction
   (`PaperLib.Optimization.isTwoBlockGSSeq_twoBlockGSSeq`,
   `PaperLib.Optimization.exists_isTwoBlockGSSeq_of_isSeqCoerciveOn`), half-step and full-step
   monotone descent (`PaperLib.Optimization.IsTwoBlockGSSeq.apply_succ_le_mid`,
   `PaperLib.Optimization.IsTwoBlockGSSeq.apply_mid_le`,
   `PaperLib.Optimization.IsTwoBlockGSSeq.antitone_obj`), and cluster-point existence
   (`PaperLib.Optimization.IsTwoBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn`).
3. **Grippo–Sciandrone blockwise optimality and first-order stationarity**: blockwise global
   minimization and full objective convergence at cluster points on arbitrary first-countable
   topological spaces without convexity or subproblem uniqueness
   (`PaperLib.Optimization.IsTwoBlockGSSeq.isMinOn_blocks_of_mapClusterPt`), joint variational
   inequality stationarity on products of closed convex sets under Fréchet differentiability or `C¹`
   smoothness (`PaperLib.Optimization.fderiv_nonneg_of_isMinOn_blocks`,
   `PaperLib.Optimization.IsTwoBlockGSSeq.fderiv_nonneg_of_mapClusterPt`,
   `PaperLib.Optimization.IsTwoBlockGSSeq.fderiv_nonneg_of_contDiff_mapClusterPt`), and
   Hilbert-space normal-cone and projected-gradient criticality on `WithLp 2 (E₁ × E₂)`
   (`PaperLib.Optimization.IsTwoBlockGSSeq.neg_gradient_mem_normalCone_of_mapClusterPt`,
   `PaperLib.Optimization.IsTwoBlockGSSeq.neg_gradient_mem_normalCone_of_contDiff_mapClusterPt`).

## Main declarations

- `PaperLib.Optimization.IsSeqCoerciveOn`, `PaperLib.Optimization.isSeqCoerciveOn_def`,
  `PaperLib.Optimization.isSeqCoerciveOn_iff`,
  `PaperLib.Optimization.isSeqCoerciveOn_iff_isBounded_sublevel`,
  `PaperLib.Optimization.isSeqCoerciveOn_iff_isNormCoerciveOn`,
  `PaperLib.Optimization.IsSeqCoerciveOn.of_isBounded`,
  `PaperLib.Optimization.IsSeqCoerciveOn.mono_set`,
  `PaperLib.Optimization.IsSeqCoerciveOn.mono_fun`,
  `PaperLib.Optimization.IsSeqCoerciveOn.congr_on`,
  `PaperLib.Optimization.isSeqCoerciveOn_prod_of_isBounded_right`,
  `PaperLib.Optimization.isSeqCoerciveOn_prod_of_isBounded_left`,
  `PaperLib.Optimization.IsSeqCoerciveOn.isCompact_sublevel`,
  `PaperLib.Optimization.IsSeqCoerciveOn.exists_isMinOn`.
- `PaperLib.Optimization.IsTwoBlockGSSeq`, `PaperLib.Optimization.isTwoBlockGSSeq_def`,
  `PaperLib.Optimization.isTwoBlockGSSeq_iff`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.congr_on`,
  `PaperLib.Optimization.isTwoBlockGSSeq_congr_on`, `PaperLib.Optimization.twoBlockGSStep`,
  `PaperLib.Optimization.twoBlockGSStep_def`, `PaperLib.Optimization.twoBlockGSSeq`,
  `PaperLib.Optimization.twoBlockGSSeq_def`, `PaperLib.Optimization.twoBlockGSSeq_zero`,
  `PaperLib.Optimization.twoBlockGSSeq_succ`, `PaperLib.Optimization.isTwoBlockGSSeq_twoBlockGSSeq`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.mem`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.apply_succ_le_mid`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.apply_mid_le`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.apply_succ_le`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.antitone_obj`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.apply_le_init`,
  `PaperLib.Optimization.exists_isTwoBlockGSSeq_of_isSeqCoerciveOn`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn`.
- `PaperLib.Optimization.IsTwoBlockGSSeq.isMinOn_blocks_of_mapClusterPt`,
  `PaperLib.Optimization.fderiv_nonneg_of_isMinOn_blocks`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.fderiv_nonneg_of_mapClusterPt`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.fderiv_nonneg_of_contDiff_mapClusterPt`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.neg_gradient_mem_normalCone_of_mapClusterPt`,
  `PaperLib.Optimization.IsTwoBlockGSSeq.neg_gradient_mem_normalCone_of_contDiff_mapClusterPt`.

## References

- L. Grippo and M. Sciandrone, *On the convergence of the block nonlinear Gauss–Seidel method
  under convex constraints*, Oper. Res. Lett. **26** (2000), no. 3, 127–136,
  DOI `10.1016/s0167-6377(99)00074-7`.
- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  J. Optim. Theory Appl. **109** (2001), no. 3, 475–494, DOI `10.1023/a:1017501703105`.
- M. J. D. Powell, *On search directions for minimization algorithms*, Math. Program. **4** (1973),
  193–201, DOI `10.1007/bf01584660`.
- D. P. Bertsekas, *Nonlinear Programming*, 2nd ed., Athena Scientific, 1999.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  DOI `10.1007/978-0-387-40065-5`.
- S. J. Wright, *Coordinate descent algorithms*, Math. Program. **151** (2015), 3–34,
  DOI `10.1007/s10107-015-0892-3`.
* Germana Landi, Giovanni V. Spinelli, Fabiana Zama, Delia Chillura Martino, Pellegrino Conte,
  et al., *An automatic L1-based regularization method for the analysis of FFC dispersion
  profiles with quadrupolar peaks*, arXiv:2208.04413 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set
open _root_.Optimization (normalCone projectedGradient criticality_tfae)
open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Sequential coercivity on subsets and Weierstrass attainment -/

section SeqCoerciveSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A real-valued function `g : E → ℝ` on a seminormed group `E` is sequentially coercive on a
subset `X ⊆ E` if `g (x k) → +∞` along every sequence `x : ℕ → E` in `X` satisfying `‖x k‖ → +∞`. -/
@[expose] def IsSeqCoerciveOn (g : E → ℝ) (X : Set E) : Prop :=
  ∀ x : ℕ → E, (∀ k, x k ∈ X) →
    Tendsto (fun k ↦ ‖x k‖) atTop atTop → Tendsto (fun k ↦ g (x k)) atTop atTop

/-- Definitional unfolding of `PaperLib.Optimization.IsSeqCoerciveOn`. -/
theorem isSeqCoerciveOn_def (g : E → ℝ) (X : Set E) :
    IsSeqCoerciveOn g X ↔
      ∀ x : ℕ → E, (∀ k, x k ∈ X) →
        Tendsto (fun k ↦ ‖x k‖) atTop atTop → Tendsto (fun k ↦ g (x k)) atTop atTop :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsSeqCoerciveOn` via norm-divergent sequences in
`X`. -/
@[grind =]
theorem isSeqCoerciveOn_iff {g : E → ℝ} {X : Set E} :
    IsSeqCoerciveOn g X ↔
      ∀ x : ℕ → E, (∀ k, x k ∈ X) →
        Tendsto (fun k ↦ ‖x k‖) atTop atTop → Tendsto (fun k ↦ g (x k)) atTop atTop :=
  Iff.rfl

/-- A function `g : E → ℝ` is sequentially coercive on `X` if and only if every constrained real
sublevel set `{x ∈ X | g x ≤ c}` (`c : ℝ`) is bounded in `E`. -/
theorem isSeqCoerciveOn_iff_isBounded_sublevel {g : E → ℝ} {X : Set E} :
    IsSeqCoerciveOn g X ↔ ∀ c : ℝ, IsBounded {x ∈ X | g x ≤ c} := by
  refine ⟨fun hg c ↦ ?_, fun hbdd x hx hnorm ↦ tendsto_atTop.mpr fun c ↦ ?_⟩
  · by_contra hunbdd
    rw [isBounded_iff_forall_norm_le] at hunbdd
    push Not at hunbdd
    choose x hx hgt using fun k : ℕ ↦ hunbdd k
    have hnorm : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hgt k).le) tendsto_natCast_atTop_atTop
    have hlim := hg x (fun k ↦ (hx k).1) hnorm
    obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop c).exists
    exact not_lt_of_ge (hx k).2 hk
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hbdd c)
    filter_upwards [hnorm.eventually_gt_atTop M] with k hk
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt hk (hM (x k) ⟨hx k, hlt.le⟩)

/-- Sequential coercivity of `g : E → ℝ` on `X` is equivalent to `TauCeti.IsNormCoerciveOn` of its
extended-real coercion `fun x ↦ (g x : EReal)` on `X`. -/
theorem isSeqCoerciveOn_iff_isNormCoerciveOn {g : E → ℝ} {X : Set E} :
    IsSeqCoerciveOn g X ↔ TauCeti.IsNormCoerciveOn (fun x ↦ (g x : EReal)) X := by
  rw [isSeqCoerciveOn_iff_isBounded_sublevel, TauCeti.isNormCoerciveOn_iff]
  exact forall_congr' fun c ↦ by simp only [EReal.coe_le_coe_iff]

/-- Every real-valued function is sequentially coercive on any bounded subset `X ⊆ E`. -/
theorem IsSeqCoerciveOn.of_isBounded {g : E → ℝ} {X : Set E} (hX : IsBounded X) :
    IsSeqCoerciveOn g X :=
  isSeqCoerciveOn_iff_isBounded_sublevel.mpr fun _ ↦ hX.subset fun _ hx ↦ hx.1

/-- Sequential coercivity on subsets is antitone with respect to set inclusion. -/
theorem IsSeqCoerciveOn.mono_set {g : E → ℝ} {X Y : Set E} (hg : IsSeqCoerciveOn g X)
    (hYX : Y ⊆ X) : IsSeqCoerciveOn g Y :=
  fun x hx hnorm ↦ hg x (fun k ↦ hYX (hx k)) hnorm

/-- Pointwise dominance on `X` preserves sequential coercivity on `X`. -/
theorem IsSeqCoerciveOn.mono_fun {f g : E → ℝ} {X : Set E} (hle : ∀ x ∈ X, f x ≤ g x)
    (hf : IsSeqCoerciveOn f X) : IsSeqCoerciveOn g X :=
  fun x hx hnorm ↦ tendsto_atTop_mono (fun k ↦ hle (x k) (hx k)) (hf x hx hnorm)

/-- Sequential coercivity on `X` depends only on the restriction of the function to `X`. -/
theorem IsSeqCoerciveOn.congr_on {f g : E → ℝ} {X : Set E} (hf : IsSeqCoerciveOn f X)
    (heq : EqOn f g X) : IsSeqCoerciveOn g X :=
  hf.mono_fun fun _ hx ↦ (heq hx).le

end SeqCoerciveSeminormed

section SeqCoerciveProd

/-- Product sequential coercivity criterion with a bounded second factor: if `X₂` is bounded and
`φ ‖x₁‖ ≤ g (x₁, x₂)` on `X₁ ×ˢ X₂` with `φ(r) → +∞` as `r → +∞`, then `g` is sequentially
coercive on `X₁ ×ˢ X₂`. -/
theorem isSeqCoerciveOn_prod_of_isBounded_right {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {g : E₁ × E₂ → ℝ} {X₁ : Set E₁} {X₂ : Set E₂} (hX₂ : IsBounded X₂)
    {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    (hle : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, φ ‖x₁‖ ≤ g (x₁, x₂)) :
    IsSeqCoerciveOn g (X₁ ×ˢ X₂) := by
  intro x hx hnorm
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hX₂
  have hnorm₁ : Tendsto (fun k ↦ ‖(x k).1‖) atTop atTop := by
    refine tendsto_atTop.mpr fun R ↦ ?_
    filter_upwards [hnorm.eventually_ge_atTop (max R (M + 1))] with k hk
    rw [Prod.norm_def] at hk
    have hx₂M : ‖(x k).2‖ ≤ M := hM (x k).2 (hx k).2
    rcases le_max_iff.mp hk with h₁ | h₂
    · exact (le_max_left R (M + 1)).trans h₁
    · linarith [le_max_right R (M + 1)]
  exact tendsto_atTop_mono (fun k ↦ hle (x k).1 (hx k).1 (x k).2 (hx k).2) (hφ.comp hnorm₁)

/-- Product sequential coercivity criterion with a bounded first factor: if `X₁` is bounded and
`φ ‖x₂‖ ≤ g (x₁, x₂)` on `X₁ ×ˢ X₂` with `φ(r) → +∞` as `r → +∞`, then `g` is sequentially
coercive on `X₁ ×ˢ X₂`. -/
theorem isSeqCoerciveOn_prod_of_isBounded_left {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {g : E₁ × E₂ → ℝ} {X₁ : Set E₁} {X₂ : Set E₂} (hX₁ : IsBounded X₁)
    {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    (hle : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, φ ‖x₂‖ ≤ g (x₁, x₂)) :
    IsSeqCoerciveOn g (X₁ ×ˢ X₂) := by
  have hswap := isSeqCoerciveOn_prod_of_isBounded_right (g := fun q : E₂ × E₁ ↦ g q.swap)
    hX₁ hφ (fun x₂ hx₂ x₁ hx₁ ↦ hle x₁ hx₁ x₂ hx₂)
  intro x hx hnorm
  refine hswap (fun k ↦ (x k).swap) (fun k ↦ ⟨(hx k).2, (hx k).1⟩) ?_
  convert hnorm using 1
  ext k
  simp only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]

end SeqCoerciveProd

section SeqCoerciveProper

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- On a proper normed group `E`, if `X ⊆ E` is closed and `g : E → ℝ` is continuous and
sequentially coercive on `X`, then every constrained sublevel set `{x ∈ X | g x ≤ c}` is compact. -/
theorem IsSeqCoerciveOn.isCompact_sublevel {g : E → ℝ} {X : Set E}
    (hg : IsSeqCoerciveOn g X) (hX : IsClosed X) (hcont : ContinuousOn g X) (c : ℝ) :
    IsCompact {x ∈ X | g x ≤ c} := by
  have hcl : IsClosed {x ∈ X | g x ≤ c} := by
    have heq : {x ∈ X | g x ≤ c} = X ∩ g ⁻¹' Iic c := rfl
    rw [heq]
    exact hcont.preimage_isClosed_of_isClosed hX isClosed_Iic
  exact Metric.isCompact_of_isClosed_isBounded hcl (isSeqCoerciveOn_iff_isBounded_sublevel.mp hg c)

/-- **Weierstrass Global Attainment Theorem**: on a proper normed group `E`, if `X ⊆ E` is closed
and nonempty and `g : E → ℝ` is continuous and sequentially coercive on `X`, then `g` attains a
global minimum on `X`. -/
theorem IsSeqCoerciveOn.exists_isMinOn {g : E → ℝ} {X : Set E}
    (hg : IsSeqCoerciveOn g X) (hX : IsClosed X) (hne : X.Nonempty) (hcont : ContinuousOn g X) :
    ∃ x₀ ∈ X, IsMinOn g X x₀ := by
  obtain ⟨x₁, hx₁⟩ := hne
  set L : Set E := {x ∈ X | g x ≤ g x₁}
  have hL_ne : L.Nonempty := ⟨x₁, hx₁, le_rfl⟩
  have hL_comp : IsCompact L := hg.isCompact_sublevel hX hcont (g x₁)
  obtain ⟨x₀, hx₀L, hminL⟩ := hL_comp.exists_isMinOn hL_ne (hcont.mono fun _ hx ↦ hx.1)
  refine ⟨x₀, hx₀L.1, isMinOn_iff.mpr fun x hx ↦ ?_⟩
  rcases le_or_gt (g x) (g x₁) with hle | hgt
  · exact isMinOn_iff.mp hminL x ⟨hx, hle⟩
  · exact (isMinOn_iff.mp hminL x₁ ⟨hx₁, le_rfl⟩).trans hgt.le

end SeqCoerciveProper

/-! ### Constrained two-block nonlinear Gauss–Seidel iteration and monotone descent -/

section TwoBlockGSBasic

variable {α₁ α₂ : Type*}

/-- Predicate characterizing a constrained two-block nonlinear Gauss–Seidel (alternating
minimization) sequence `x : ℕ → α₁ × α₂` for `g : α₁ × α₂ → ℝ` over `X₁ ×ˢ X₂`: `x 0 ∈ X₁ ×ˢ X₂`,
`(x (k + 1)).1 ∈ X₁` globally minimizes `z₁ ↦ g (z₁, (x k).2)` on `X₁`, and `(x (k + 1)).2 ∈ X₂`
globally minimizes `z₂ ↦ g ((x (k + 1)).1, z₂)` on `X₂`. -/
@[expose] def IsTwoBlockGSSeq (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (x : ℕ → α₁ × α₂) : Prop :=
  x 0 ∈ X₁ ×ˢ X₂ ∧
    ∀ k : ℕ, (x (k + 1)).1 ∈ X₁ ∧ IsMinOn (fun z₁ ↦ g (z₁, (x k).2)) X₁ (x (k + 1)).1 ∧
      (x (k + 1)).2 ∈ X₂ ∧ IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂)) X₂ (x (k + 1)).2

/-- Definitional unfolding of `PaperLib.Optimization.IsTwoBlockGSSeq`. -/
theorem isTwoBlockGSSeq_def (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (x : ℕ → α₁ × α₂) :
    IsTwoBlockGSSeq g X₁ X₂ x ↔
      x 0 ∈ X₁ ×ˢ X₂ ∧
        ∀ k : ℕ, (x (k + 1)).1 ∈ X₁ ∧ IsMinOn (fun z₁ ↦ g (z₁, (x k).2)) X₁ (x (k + 1)).1 ∧
          (x (k + 1)).2 ∈ X₂ ∧ IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂)) X₂ (x (k + 1)).2 :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsTwoBlockGSSeq`. -/
@[grind =]
theorem isTwoBlockGSSeq_iff {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} :
    IsTwoBlockGSSeq g X₁ X₂ x ↔
      x 0 ∈ X₁ ×ˢ X₂ ∧
        ∀ k : ℕ, (x (k + 1)).1 ∈ X₁ ∧ IsMinOn (fun z₁ ↦ g (z₁, (x k).2)) X₁ (x (k + 1)).1 ∧
          (x (k + 1)).2 ∈ X₂ ∧ IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂)) X₂ (x (k + 1)).2 :=
  Iff.rfl

/-- Every iterate of a constrained two-block nonlinear Gauss–Seidel sequence belongs to
`X₁ ×ˢ X₂`. -/
theorem IsTwoBlockGSSeq.mem {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g X₁ X₂ x) (k : ℕ) :
    x k ∈ X₁ ×ˢ X₂ := by
  cases k with
  | zero => exact hx.1
  | succ k => exact ⟨(hx.2 k).1, (hx.2 k).2.2.1⟩

/-- `PaperLib.Optimization.IsTwoBlockGSSeq` is invariant under functions agreeing on `X₁ ×ˢ X₂`. -/
theorem IsTwoBlockGSSeq.congr_on {g₁ g₂ : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g₁ X₁ X₂ x) (heq : EqOn g₁ g₂ (X₁ ×ˢ X₂)) :
    IsTwoBlockGSSeq g₂ X₁ X₂ x := by
  refine ⟨hx.1, fun k ↦ ?_⟩
  obtain ⟨h1, hmin1, h2, hmin2⟩ := hx.2 k
  have hk2 : (x k).2 ∈ X₂ := (hx.mem k).2
  refine ⟨h1, isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_, h2, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_⟩
  · change g₂ ((x (k + 1)).1, (x k).2) ≤ g₂ (z₁, (x k).2)
    rw [← heq (show ((x (k + 1)).1, (x k).2) ∈ X₁ ×ˢ X₂ from ⟨h1, hk2⟩),
      ← heq (show (z₁, (x k).2) ∈ X₁ ×ˢ X₂ from ⟨hz₁, hk2⟩)]
    exact isMinOn_iff.mp hmin1 z₁ hz₁
  · change g₂ ((x (k + 1)).1, (x (k + 1)).2) ≤ g₂ ((x (k + 1)).1, z₂)
    rw [← heq (show ((x (k + 1)).1, (x (k + 1)).2) ∈ X₁ ×ˢ X₂ from ⟨h1, h2⟩),
      ← heq (show ((x (k + 1)).1, z₂) ∈ X₁ ×ˢ X₂ from ⟨h1, hz₂⟩)]
    exact isMinOn_iff.mp hmin2 z₂ hz₂

/-- Equivalence form of congruence of `PaperLib.Optimization.IsTwoBlockGSSeq` under `Set.EqOn` on
`X₁ ×ˢ X₂`. -/
theorem isTwoBlockGSSeq_congr_on {g₁ g₂ : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (heq : EqOn g₁ g₂ (X₁ ×ˢ X₂)) :
    IsTwoBlockGSSeq g₁ X₁ X₂ x ↔ IsTwoBlockGSSeq g₂ X₁ X₂ x :=
  ⟨fun h ↦ h.congr_on heq, fun h ↦ h.congr_on heq.symm⟩

/-- Single-step classical update operator for constrained two-block nonlinear Gauss–Seidel:
sequentially chooses a minimizer `z₁ ∈ X₁` of `z ↦ g (z, p.2)` (falling back to `p.1` if none
exists) followed by a minimizer `z₂ ∈ X₂` of `z ↦ g (z₁, z)` (falling back to `p.2` if none
exists). -/
@[expose] noncomputable def twoBlockGSStep (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (p : α₁ × α₂) : α₁ × α₂ :=
  let z₁ :=
    @dite α₁ (∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p.2)) X₁ z₁) (Classical.propDecidable _)
      (fun h₁ ↦ h₁.choose) (fun _ ↦ p.1)
  let z₂ :=
    @dite α₂ (∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (z₁, z)) X₂ z₂) (Classical.propDecidable _)
      (fun h₂ ↦ h₂.choose) (fun _ ↦ p.2)
  (z₁, z₂)

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockGSStep`. -/
theorem twoBlockGSStep_def (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂) (p : α₁ × α₂) :
    twoBlockGSStep g X₁ X₂ p =
      let z₁ :=
        @dite α₁ (∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p.2)) X₁ z₁) (Classical.propDecidable _)
          (fun h₁ ↦ h₁.choose) (fun _ ↦ p.1)
      let z₂ :=
        @dite α₂ (∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (z₁, z)) X₂ z₂) (Classical.propDecidable _)
          (fun h₂ ↦ h₂.choose) (fun _ ↦ p.2)
      (z₁, z₂) :=
  rfl

/-- Classical sequence constructor for constrained two-block nonlinear Gauss–Seidel starting from
`x₀ : α₁ × α₂`, iterating `PaperLib.Optimization.twoBlockGSStep`. -/
@[expose] noncomputable def twoBlockGSSeq (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (x₀ : α₁ × α₂) : ℕ → α₁ × α₂
  | 0 => x₀
  | k + 1 => twoBlockGSStep g X₁ X₂ (twoBlockGSSeq g X₁ X₂ x₀ k)

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockGSSeq` at `0` and `k + 1`. -/
theorem twoBlockGSSeq_def (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂) (x₀ : α₁ × α₂) :
    twoBlockGSSeq g X₁ X₂ x₀ =
      Nat.rec x₀ (fun _ p ↦ twoBlockGSStep g X₁ X₂ p) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (twoBlockGSStep g X₁ X₂) ih

/-- Initial iterate of `PaperLib.Optimization.twoBlockGSSeq`. -/
@[simp, grind =]
theorem twoBlockGSSeq_zero (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂) (x₀ : α₁ × α₂) :
    twoBlockGSSeq g X₁ X₂ x₀ 0 = x₀ :=
  rfl

/-- Successor recurrence of `PaperLib.Optimization.twoBlockGSSeq`. -/
@[simp, grind =]
theorem twoBlockGSSeq_succ (g : α₁ × α₂ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂) (x₀ : α₁ × α₂)
    (k : ℕ) :
    twoBlockGSSeq g X₁ X₂ x₀ (k + 1) =
      twoBlockGSStep g X₁ X₂ (twoBlockGSSeq g X₁ X₂ x₀ k) :=
  rfl

/-- Whenever every slice subproblem over `X₁` and `X₂` admits a minimizer and `x₀ ∈ X₁ ×ˢ X₂`,
`PaperLib.Optimization.twoBlockGSSeq g X₁ X₂ x₀` is a valid constrained two-block nonlinear
Gauss–Seidel sequence. -/
theorem isTwoBlockGSSeq_twoBlockGSSeq {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x₀ : α₁ × α₂} (hx₀ : x₀ ∈ X₁ ×ˢ X₂)
    (hmin₁ : ∀ x₂ ∈ X₂, ∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, x₂)) X₁ z₁)
    (hmin₂ : ∀ x₁ ∈ X₁, ∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (x₁, z)) X₂ z₂) :
    IsTwoBlockGSSeq g X₁ X₂ (twoBlockGSSeq g X₁ X₂ x₀) := by
  have hstep : ∀ p ∈ X₁ ×ˢ X₂,
      let q := twoBlockGSStep g X₁ X₂ p
      q.1 ∈ X₁ ∧ IsMinOn (fun z₁ ↦ g (z₁, p.2)) X₁ q.1 ∧
        q.2 ∈ X₂ ∧ IsMinOn (fun z₂ ↦ g (q.1, z₂)) X₂ q.2 := by
    intro p hp
    have hex₁ := hmin₁ p.2 hp.2
    set z₁ := @dite α₁ (∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p.2)) X₁ z₁)
      (Classical.propDecidable _) (fun h₁ ↦ h₁.choose) (fun _ ↦ p.1)
    have hz₁_eq : z₁ = hex₁.choose := dite_eq_left hex₁
    have hz₁ : z₁ ∈ X₁ ∧ IsMinOn (fun z ↦ g (z, p.2)) X₁ z₁ := hz₁_eq ▸ hex₁.choose_spec
    have hex₂ := hmin₂ z₁ hz₁.1
    set z₂ := @dite α₂ (∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (z₁, z)) X₂ z₂)
      (Classical.propDecidable _) (fun h₂ ↦ h₂.choose) (fun _ ↦ p.2)
    have hz₂_eq : z₂ = hex₂.choose := dite_eq_left hex₂
    have hz₂ : z₂ ∈ X₂ ∧ IsMinOn (fun z ↦ g (z₁, z)) X₂ z₂ := hz₂_eq ▸ hex₂.choose_spec
    exact ⟨hz₁.1, hz₁.2, hz₂.1, hz₂.2⟩
  have hmem : ∀ k, twoBlockGSSeq g X₁ X₂ x₀ k ∈ X₁ ×ˢ X₂ := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      obtain ⟨h1, -, h2, -⟩ := hstep _ ih
      exact ⟨h1, h2⟩
  exact ⟨hx₀, fun k ↦ hstep _ (hmem k)⟩

/-- Second half-step descent inequality: `g (x (k + 1)) ≤ g ((x (k + 1)).1, (x k).2)`. -/
theorem IsTwoBlockGSSeq.apply_succ_le_mid {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g X₁ X₂ x) (k : ℕ) :
    g (x (k + 1)) ≤ g ((x (k + 1)).1, (x k).2) :=
  isMinOn_iff.mp (hx.2 k).2.2.2 (x k).2 (hx.mem k).2

/-- First half-step descent inequality: `g ((x (k + 1)).1, (x k).2) ≤ g (x k)`. -/
theorem IsTwoBlockGSSeq.apply_mid_le {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g X₁ X₂ x) (k : ℕ) :
    g ((x (k + 1)).1, (x k).2) ≤ g (x k) :=
  isMinOn_iff.mp (hx.2 k).2.1 (x k).1 (hx.mem k).1

/-- Full-step monotone descent inequality: `g (x (k + 1)) ≤ g (x k)`. -/
theorem IsTwoBlockGSSeq.apply_succ_le {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g X₁ X₂ x) (k : ℕ) :
    g (x (k + 1)) ≤ g (x k) :=
  (hx.apply_succ_le_mid k).trans (hx.apply_mid_le k)

/-- The objective sequence `fun k ↦ g (x k)` along any constrained two-block nonlinear Gauss–Seidel
sequence is antitone (nonincreasing). -/
theorem IsTwoBlockGSSeq.antitone_obj {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g X₁ X₂ x) :
    Antitone (fun k ↦ g (x k)) :=
  antitone_nat_of_succ_le hx.apply_succ_le

/-- Every objective value along a constrained two-block nonlinear Gauss–Seidel sequence is bounded
above by the initial value `g (x 0)`. -/
theorem IsTwoBlockGSSeq.apply_le_init {g : α₁ × α₂ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {x : ℕ → α₁ × α₂} (hx : IsTwoBlockGSSeq g X₁ X₂ x) (k : ℕ) :
    g (x k) ≤ g (x 0) :=
  hx.antitone_obj (Nat.zero_le k)

end TwoBlockGSBasic

section TwoBlockGSProper

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [ProperSpace E₁]
  [NormedAddCommGroup E₂] [ProperSpace E₂]

/-- On proper normed groups `E₁, E₂`, if `X₁, X₂` are closed and `g` is continuous and sequentially
coercive on `X₁ ×ˢ X₂`, then every initial point `x₀ ∈ X₁ ×ˢ X₂` generates a constrained two-block
nonlinear Gauss–Seidel sequence via `PaperLib.Optimization.twoBlockGSSeq`. -/
theorem exists_isTwoBlockGSSeq_of_isSeqCoerciveOn {g : E₁ × E₂ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂)) (hcoerc : IsSeqCoerciveOn g (X₁ ×ˢ X₂))
    {x₀ : E₁ × E₂} (hx₀ : x₀ ∈ X₁ ×ˢ X₂) :
    IsTwoBlockGSSeq g X₁ X₂ (twoBlockGSSeq g X₁ X₂ x₀) := by
  refine isTwoBlockGSSeq_twoBlockGSSeq hx₀ (fun x₂ hx₂ ↦ ?_) (fun x₁ hx₁ ↦ ?_)
  · have hcoerc₁ : IsSeqCoerciveOn (fun z₁ ↦ g (z₁, x₂)) X₁ := by
      intro z hz hnorm
      refine hcoerc (fun k ↦ (z k, x₂)) (fun k ↦ ⟨hz k, hx₂⟩) ?_
      exact tendsto_atTop_mono (fun k ↦ le_max_left ‖z k‖ ‖x₂‖) hnorm
    have hcont₁ : ContinuousOn (fun z₁ ↦ g (z₁, x₂)) X₁ :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun z₁ hz₁ ↦ ⟨hz₁, hx₂⟩
    exact hcoerc₁.exists_isMinOn hX₁ ⟨x₀.1, hx₀.1⟩ hcont₁
  · have hcoerc₂ : IsSeqCoerciveOn (fun z₂ ↦ g (x₁, z₂)) X₂ := by
      intro z hz hnorm
      refine hcoerc (fun k ↦ (x₁, z k)) (fun k ↦ ⟨hx₁, hz k⟩) ?_
      exact tendsto_atTop_mono (fun k ↦ le_max_right ‖x₁‖ ‖z k‖) hnorm
    have hcont₂ : ContinuousOn (fun z₂ ↦ g (x₁, z₂)) X₂ :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun z₂ hz₂ ↦ ⟨hx₁, hz₂⟩
    exact hcoerc₂.exists_isMinOn hX₂ ⟨x₀.2, hx₀.2⟩ hcont₂

/-- On proper normed groups `E₁, E₂`, if `X₁, X₂` are closed and `g` is continuous and sequentially
coercive on `X₁ ×ˢ X₂`, then every constrained two-block nonlinear Gauss–Seidel sequence admits at
least one cluster point `xBar ∈ X₁ ×ˢ X₂`. -/
theorem IsTwoBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn {g : E₁ × E₂ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {x : ℕ → E₁ × E₂}
    (hx : IsTwoBlockGSSeq g X₁ X₂ x) (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂)) (hcoerc : IsSeqCoerciveOn g (X₁ ×ˢ X₂)) :
    ∃ xBar ∈ X₁ ×ˢ X₂, MapClusterPt xBar atTop x := by
  have hcomp : IsCompact {z ∈ X₁ ×ˢ X₂ | g z ≤ g (x 0)} :=
    hcoerc.isCompact_sublevel (hX₁.prod hX₂) hcont (g (x 0))
  have hmem : ∀ k, x k ∈ {z ∈ X₁ ×ˢ X₂ | g z ≤ g (x 0)} :=
    fun k ↦ ⟨hx.mem k, hx.apply_le_init k⟩
  obtain ⟨xBar, hxBarL, ns, hns, hlim⟩ := hcomp.tendsto_subseq hmem
  exact ⟨xBar, hxBarL.1, MapClusterPt.of_comp hns.tendsto_atTop hlim.mapClusterPt⟩

end TwoBlockGSProper

/-! ### Grippo–Sciandrone blockwise optimality and first-order stationarity -/

section GrippoSciandroneTopological

variable {α₁ α₂ : Type*} [TopologicalSpace α₁] [TopologicalSpace α₂]
  [FirstCountableTopology α₁] [FirstCountableTopology α₂]

/-- **Grippo–Sciandrone Two-Block Blockwise Global Minimization Theorem**: on first-countable
topological spaces `α₁, α₂` with closed constraint sets `X₁ ⊆ α₁` and `X₂ ⊆ α₂`, if `g` is
continuous on `X₁ ×ˢ X₂` and `xBar` is a cluster point of a constrained two-block nonlinear
Gauss–Seidel sequence `x`, then `xBar ∈ X₁ ×ˢ X₂`, the full objective sequence `g (x k)` converges
to `g xBar`, `xBar.1` globally minimizes `z₁ ↦ g (z₁, xBar.2)` on `X₁`, and `xBar.2` globally
minimizes `z₂ ↦ g (xBar.1, z₂)` on `X₂`. -/
theorem IsTwoBlockGSSeq.isMinOn_blocks_of_mapClusterPt {g : α₁ × α₂ → ℝ}
    {X₁ : Set α₁} {X₂ : Set α₂} {x : ℕ → α₁ × α₂} {xBar : α₁ × α₂}
    (hx : IsTwoBlockGSSeq g X₁ X₂ x) (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂)) (hcluster : MapClusterPt xBar atTop x) :
    xBar ∈ X₁ ×ˢ X₂ ∧
      Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g xBar)) ∧
      IsMinOn (fun z₁ ↦ g (z₁, xBar.2)) X₁ xBar.1 ∧
      IsMinOn (fun z₂ ↦ g (xBar.1, z₂)) X₂ xBar.2 := by
  obtain ⟨ns, hns, hlim⟩ := hcluster.tendsto_subseq
  have hxBar : xBar ∈ X₁ ×ˢ X₂ :=
    (hX₁.prod hX₂).mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hx.mem (ns j))
  have hg_sub : Tendsto (fun j ↦ g (x (ns j))) atTop (𝓝 (g xBar)) :=
    (hcont xBar hxBar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun j ↦ hx.mem (ns j)⟩)
  have hg_ge : ∀ k, g xBar ≤ g (x k) := fun k ↦
    le_of_tendsto hg_sub <| eventually_atTop.mpr ⟨k, fun j hj ↦
      hx.antitone_obj (hj.trans (hns.id_le j))⟩
  have hg_full : Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g xBar)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (hg_ge k),
      fun b hb ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := (hg_sub.eventually (Iio_mem_nhds hb)).exists
    exact eventually_atTop.mpr ⟨ns j₀, fun k hk ↦ (hx.antitone_obj hk).trans_lt hj₀⟩
  have hg_sub_succ : Tendsto (fun j ↦ g (x (ns (j + 1)))) atTop (𝓝 (g xBar)) :=
    hg_sub.comp (tendsto_add_atTop_nat 1)
  refine ⟨hxBar, hg_full, isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_⟩
  · have hineq : ∀ j, g (x (ns (j + 1))) ≤ g (z₁, (x (ns j)).2) := fun j ↦
      (hx.antitone_obj (Nat.succ_le_of_lt (hns (lt_add_one j)))).trans
        ((hx.apply_succ_le_mid (ns j)).trans (isMinOn_iff.mp (hx.2 (ns j)).2.1 z₁ hz₁))
    have hpair : Tendsto (fun j ↦ (z₁, (x (ns j)).2)) atTop
        (𝓝[X₁ ×ˢ X₂] (z₁, xBar.2)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.prodMk_nhds hlim.snd_nhds,
          Eventually.of_forall fun j ↦ ⟨hz₁, (hx.mem (ns j)).2⟩⟩
    exact le_of_tendsto_of_tendsto hg_sub_succ
      ((hcont (z₁, xBar.2) ⟨hz₁, hxBar.2⟩).tendsto.comp hpair) (Eventually.of_forall hineq)
  · have hineq : ∀ j, g (x (ns (j + 1))) ≤ g ((x (ns (j + 1))).1, z₂) := fun j ↦ by
      have hpos : 0 < ns (j + 1) :=
        (Nat.zero_le (ns 0)).trans_lt (hns (Nat.zero_lt_succ j))
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]
      exact isMinOn_iff.mp (hx.2 m).2.2.2 z₂ hz₂
    have hlim_succ : Tendsto (fun j ↦ x (ns (j + 1))) atTop (𝓝 xBar) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hpair : Tendsto (fun j ↦ ((x (ns (j + 1))).1, z₂)) atTop
        (𝓝[X₁ ×ˢ X₂] (xBar.1, z₂)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hlim_succ.fst_nhds.prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun j ↦ ⟨(hx.mem (ns (j + 1))).1, hz₂⟩⟩
    exact le_of_tendsto_of_tendsto hg_sub_succ
      ((hcont (xBar.1, z₂) ⟨hxBar.1, hz₂⟩).tendsto.comp hpair) (Eventually.of_forall hineq)

end GrippoSciandroneTopological

section GrippoSciandroneNormed

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Coordinatewise global optimality of `xBar ∈ X₁ ×ˢ X₂` on convex sets `X₁, X₂` implies joint
first-order variational stationarity `0 ≤ fderiv ℝ g xBar (z - xBar)` whenever `g` is Fréchet
differentiable at `xBar`. -/
theorem fderiv_nonneg_of_isMinOn_blocks {g : E₁ × E₂ → ℝ} {X₁ : Set E₁} {X₂ : Set E₂}
    {xBar : E₁ × E₂} (hxBar : xBar ∈ X₁ ×ˢ X₂) (hX₁_conv : Convex ℝ X₁)
    (hX₂_conv : Convex ℝ X₂) (hmin₁ : IsMinOn (fun z₁ ↦ g (z₁, xBar.2)) X₁ xBar.1)
    (hmin₂ : IsMinOn (fun z₂ ↦ g (xBar.1, z₂)) X₂ xBar.2) (hdiff : DifferentiableAt ℝ g xBar) :
    ∀ z ∈ X₁ ×ˢ X₂, 0 ≤ fderiv ℝ g xBar (z - xBar) := by
  intro z hz
  have hf₁ : HasFDerivAt (fun z₁ : E₁ ↦ g (z₁, xBar.2))
      ((fderiv ℝ g xBar).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) xBar.1 := by
    have hinj : HasFDerivAt (fun z₁ : E₁ ↦ (z₁, xBar.2))
        (ContinuousLinearMap.inl ℝ E₁ E₂) xBar.1 :=
      (hasFDerivAt_id xBar.1).prodMk (hasFDerivAt_const xBar.2 xBar.1)
    exact hdiff.hasFDerivAt.comp xBar.1 hinj
  have hf₂ : HasFDerivAt (fun z₂ : E₂ ↦ g (xBar.1, z₂))
      ((fderiv ℝ g xBar).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) xBar.2 := by
    have hinj : HasFDerivAt (fun z₂ : E₂ ↦ (xBar.1, z₂))
        (ContinuousLinearMap.inr ℝ E₁ E₂) xBar.2 :=
      (hasFDerivAt_const xBar.1 xBar.2).prodMk (hasFDerivAt_id xBar.2)
    exact hdiff.hasFDerivAt.comp xBar.2 hinj
  have htan₁ : z.1 - xBar.1 ∈ posTangentConeAt X₁ xBar.1 :=
    sub_mem_posTangentConeAt_of_segment_subset (hX₁_conv.segment_subset hxBar.1 hz.1)
  have htan₂ : z.2 - xBar.2 ∈ posTangentConeAt X₂ xBar.2 :=
    sub_mem_posTangentConeAt_of_segment_subset (hX₂_conv.segment_subset hxBar.2 hz.2)
  have hge₁ : 0 ≤ fderiv ℝ g xBar (z.1 - xBar.1, 0) :=
    hmin₁.isLocalMinOn.hasFDerivWithinAt_nonneg hf₁.hasFDerivWithinAt htan₁
  have hge₂ : 0 ≤ fderiv ℝ g xBar (0, z.2 - xBar.2) :=
    hmin₂.isLocalMinOn.hasFDerivWithinAt_nonneg hf₂.hasFDerivWithinAt htan₂
  have hsplit : z - xBar = (z.1 - xBar.1, 0) + (0, z.2 - xBar.2) := by
    ext <;> simp
  rw [hsplit, map_add]
  exact add_nonneg hge₁ hge₂

/-- **Grippo–Sciandrone First-Order Stationarity Theorem**: on real normed spaces `E₁, E₂` with
closed convex constraint sets `X₁ ⊆ E₁` and `X₂ ⊆ E₂`, if `g` is continuous on `X₁ ×ˢ X₂` and
Fréchet differentiable at a cluster point `xBar` of a constrained two-block nonlinear Gauss–Seidel
sequence `x`, then `xBar ∈ X₁ ×ˢ X₂` and `0 ≤ fderiv ℝ g xBar (z - xBar)` for all
`z ∈ X₁ ×ˢ X₂`. -/
theorem IsTwoBlockGSSeq.fderiv_nonneg_of_mapClusterPt {g : E₁ × E₂ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {x : ℕ → E₁ × E₂} {xBar : E₁ × E₂}
    (hx : IsTwoBlockGSSeq g X₁ X₂ x) (hX₁_cl : IsClosed X₁) (hX₁_conv : Convex ℝ X₁)
    (hX₂_cl : IsClosed X₂) (hX₂_conv : Convex ℝ X₂) (hcont : ContinuousOn g (X₁ ×ˢ X₂))
    (hcluster : MapClusterPt xBar atTop x) (hdiff : DifferentiableAt ℝ g xBar) :
    xBar ∈ X₁ ×ˢ X₂ ∧ ∀ z ∈ X₁ ×ˢ X₂, 0 ≤ fderiv ℝ g xBar (z - xBar) := by
  obtain ⟨hxBar, -, hmin₁, hmin₂⟩ :=
    hx.isMinOn_blocks_of_mapClusterPt hX₁_cl hX₂_cl hcont hcluster
  exact ⟨hxBar, fderiv_nonneg_of_isMinOn_blocks hxBar hX₁_conv hX₂_conv hmin₁ hmin₂ hdiff⟩

/-- `C¹` specialization of the Grippo–Sciandrone first-order stationarity theorem: when
`ContDiff ℝ 1 g`, every cluster point `xBar` of a constrained two-block nonlinear Gauss–Seidel
sequence on closed convex sets `X₁, X₂` satisfies `xBar ∈ X₁ ×ˢ X₂` and
`0 ≤ fderiv ℝ g xBar (z - xBar)` for all `z ∈ X₁ ×ˢ X₂`. -/
theorem IsTwoBlockGSSeq.fderiv_nonneg_of_contDiff_mapClusterPt {g : E₁ × E₂ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {x : ℕ → E₁ × E₂} {xBar : E₁ × E₂}
    (hx : IsTwoBlockGSSeq g X₁ X₂ x) (hX₁_cl : IsClosed X₁) (hX₁_conv : Convex ℝ X₁)
    (hX₂_cl : IsClosed X₂) (hX₂_conv : Convex ℝ X₂) (hg : ContDiff ℝ 1 g)
    (hcluster : MapClusterPt xBar atTop x) :
    xBar ∈ X₁ ×ˢ X₂ ∧ ∀ z ∈ X₁ ×ˢ X₂, 0 ≤ fderiv ℝ g xBar (z - xBar) :=
  hx.fderiv_nonneg_of_mapClusterPt hX₁_cl hX₁_conv hX₂_cl hX₂_conv hg.continuous.continuousOn
    hcluster (hg.differentiable one_ne_zero xBar)

end GrippoSciandroneNormed

/-! ### Hilbert-space normal-cone and projected-gradient criticality bridge -/

section GrippoSciandroneHilbert

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Hilbert-Space Grippo–Sciandrone Normal-Cone and Projected-Gradient Criticality**: on complete
real inner product spaces `E₁, E₂` equipped with the `L²` Hilbert direct sum `WithLp 2 (E₁ × E₂)`,
if `X₁, X₂` are closed convex, `g` is continuous on `X₁ ×ˢ X₂`, and `xBar` is a cluster point of a
constrained two-block nonlinear Gauss–Seidel sequence at which `g` is Fréchet differentiable, then
`-gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar)` belongs to `_root_.Optimization.normalCone` of
`WithLp.toLp 2 '' (X₁ ×ˢ X₂)` at `WithLp.toLp 2 xBar` and `_root_.Optimization.projectedGradient`
vanishes there. -/
theorem IsTwoBlockGSSeq.neg_gradient_mem_normalCone_of_mapClusterPt {g : E₁ × E₂ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {x : ℕ → E₁ × E₂} {xBar : E₁ × E₂}
    (hx : IsTwoBlockGSSeq g X₁ X₂ x) (hX₁_cl : IsClosed X₁) (hX₁_conv : Convex ℝ X₁)
    (hX₂_cl : IsClosed X₂) (hX₂_conv : Convex ℝ X₂) (hcont : ContinuousOn g (X₁ ×ˢ X₂))
    (hcluster : MapClusterPt xBar atTop x) (hdiff : DifferentiableAt ℝ g xBar) :
    -gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar) ∈
        normalCone (WithLp.toLp 2 '' (X₁ ×ˢ X₂)) (WithLp.toLp 2 xBar) ∧
      projectedGradient (WithLp.toLp 2 '' (X₁ ×ˢ X₂))
        (gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar)) (WithLp.toLp 2 xBar) = 0 := by
  obtain ⟨hxBar, hvi_prod⟩ :=
    hx.fderiv_nonneg_of_mapClusterPt hX₁_cl hX₁_conv hX₂_cl hX₂_conv hcont hcluster hdiff
  let e : WithLp 2 (E₁ × E₂) ≃L[ℝ] E₁ × E₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  set Ω : Set (WithLp 2 (E₁ × E₂)) := WithLp.toLp 2 '' (X₁ ×ˢ X₂)
  set wBar : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 xBar
  have hΩ_eq_preimage : Ω = WithLp.ofLp ⁻¹' (X₁ ×ˢ X₂) := by
    ext w
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hw ↦ ⟨WithLp.ofLp w, hw, rfl⟩⟩
  have hΩ_cl : IsClosed Ω := by
    rw [hΩ_eq_preimage]
    exact (hX₁_cl.prod hX₂_cl).preimage e.continuous
  have hΩ_conv : Convex ℝ Ω :=
    (hX₁_conv.prod hX₂_conv).linear_image e.symm.toLinearMap
  have hwBar : wBar ∈ Ω := ⟨xBar, hxBar, rfl⟩
  have hfderiv_lp : HasFDerivAt (g ∘ WithLp.ofLp)
      ((fderiv ℝ g xBar).comp e.toContinuousLinearMap) wBar :=
    hdiff.hasFDerivAt.comp wBar e.toContinuousLinearMap.hasFDerivAt
  have hvi : ∀ y ∈ Ω, 0 ≤ ⟪gradient (g ∘ WithLp.ofLp) wBar, y - wBar⟫_ℝ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [inner_gradient_left, hfderiv_lp.fderiv]
    exact hvi_prod z hz
  have htfae := criticality_tfae hΩ_cl hΩ_conv hwBar (gradient (g ∘ WithLp.ofLp) wBar)
  exact ⟨(htfae.out 2 3).mp hvi, (htfae.out 2 4).mp hvi⟩

/-- `C¹` specialization of Hilbert-space normal-cone and projected-gradient criticality for cluster
points of constrained two-block nonlinear Gauss–Seidel sequences. -/
theorem IsTwoBlockGSSeq.neg_gradient_mem_normalCone_of_contDiff_mapClusterPt {g : E₁ × E₂ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {x : ℕ → E₁ × E₂} {xBar : E₁ × E₂}
    (hx : IsTwoBlockGSSeq g X₁ X₂ x) (hX₁_cl : IsClosed X₁) (hX₁_conv : Convex ℝ X₁)
    (hX₂_cl : IsClosed X₂) (hX₂_conv : Convex ℝ X₂) (hg : ContDiff ℝ 1 g)
    (hcluster : MapClusterPt xBar atTop x) :
    -gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar) ∈
        normalCone (WithLp.toLp 2 '' (X₁ ×ˢ X₂)) (WithLp.toLp 2 xBar) ∧
      projectedGradient (WithLp.toLp 2 '' (X₁ ×ˢ X₂))
        (gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar)) (WithLp.toLp 2 xBar) = 0 :=
  hx.neg_gradient_mem_normalCone_of_mapClusterPt hX₁_cl hX₁_conv hX₂_cl hX₂_conv
    hg.continuous.continuousOn hcluster (hg.differentiable one_ne_zero xBar)

end GrippoSciandroneHilbert

/-! ### Concrete coupled convergence and sharpness witnesses -/

section Witnesses

/-- **Positive coupled convergence witness** on `Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1` for
`g(x₁, x₂) = (x₁ + x₂ - 3 / 2) ^ 2 + x₁ ^ 2`: `g` is `C¹` and sequentially coercive on
`[0, ∞) × [0, 1]`, the non-constant trajectory `(0, 0) → (3/4, 3/4) → (3/8, 1) → (1/4, 1) → ⋯`
is a constrained two-block nonlinear Gauss–Seidel sequence with strict initial descent converging
to the active-boundary minimizer `(1/4, 1)` where `fderiv ℝ g (1/4, 1) ≠ 0`, and both variational
and Hilbert-space normal-cone / projected-gradient criticality hold at `(1/4, 1)`. -/
private theorem coupled_smooth_twoBlockGS_witness :
    let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2 - 3 / 2) ^ 2 + p.1 ^ 2
    let X₁ : Set ℝ := Ici 0
    let X₂ : Set ℝ := Icc 0 1
    let x : ℕ → ℝ × ℝ := fun
      | 0 => (0, 0)
      | 1 => (3 / 4, 3 / 4)
      | 2 => (3 / 8, 1)
      | _ + 3 => (1 / 4, 1)
    let xBar : ℝ × ℝ := (1 / 4, 1)
    ContDiff ℝ 1 g ∧
      IsSeqCoerciveOn g (X₁ ×ˢ X₂) ∧
      IsTwoBlockGSSeq g X₁ X₂ x ∧
      g (x 3) < g (x 2) ∧ g (x 2) < g (x 1) ∧ g (x 1) < g (x 0) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      fderiv ℝ g xBar ≠ 0 ∧
      (∀ z ∈ X₁ ×ˢ X₂, 0 ≤ fderiv ℝ g xBar (z - xBar)) ∧
      -gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar) ∈
        normalCone (WithLp.toLp 2 '' (X₁ ×ˢ X₂)) (WithLp.toLp 2 xBar) ∧
      projectedGradient (WithLp.toLp 2 '' (X₁ ×ˢ X₂))
        (gradient (g ∘ WithLp.ofLp) (WithLp.toLp 2 xBar)) (WithLp.toLp 2 xBar) = 0 ∧
      IsMinOn g (X₁ ×ˢ X₂) xBar := by
  intro g X₁ X₂ x xBar
  have hg_smooth : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 + p.2 - 3 / 2) ^ 2 + p.1 ^ 2)
    exact ((contDiff_fst.add contDiff_snd).sub contDiff_const).pow 2 |>.add (contDiff_fst.pow 2)
  have hcoerc : IsSeqCoerciveOn g (X₁ ×ˢ X₂) := by
    refine isSeqCoerciveOn_prod_of_isBounded_right (Metric.isBounded_Icc (0 : ℝ) 1)
      (φ := fun r : ℝ ↦ r ^ 2) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) fun x₁ _ x₂ _ ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x₁ + x₂ - 3 / 2)]
  have hgs : IsTwoBlockGSSeq g X₁ X₂ x := by
    refine ⟨⟨le_rfl, le_rfl, zero_le_one⟩, fun k ↦ ?_⟩
    rcases k with _ | _ | _ | k
    · refine ⟨by norm_num [X₁, x], isMinOn_iff.mpr fun z₁ _ ↦ ?_,
        ⟨by norm_num [x], by norm_num [x]⟩, isMinOn_iff.mpr fun z₂ _ ↦ ?_⟩
      · dsimp only [g, x]; nlinarith [sq_nonneg (z₁ - 3 / 4)]
      · dsimp only [g, x]; nlinarith [sq_nonneg (z₂ - 3 / 4)]
    · refine ⟨by norm_num [X₁, x], isMinOn_iff.mpr fun z₁ _ ↦ ?_,
        ⟨by norm_num [x], by norm_num [x]⟩, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_⟩
      · dsimp only [g, x]; nlinarith [sq_nonneg (z₁ - 3 / 8)]
      · dsimp only [g, x]; nlinarith [hz₂.2]
    · refine ⟨by norm_num [X₁, x], isMinOn_iff.mpr fun z₁ _ ↦ ?_,
        ⟨by norm_num [x], by norm_num [x]⟩, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_⟩
      · dsimp only [g, x]; nlinarith [sq_nonneg (z₁ - 1 / 4)]
      · dsimp only [g, x]; nlinarith [hz₂.2]
    · refine ⟨by norm_num [X₁, x], isMinOn_iff.mpr fun z₁ _ ↦ ?_,
        ⟨by norm_num [x], by norm_num [x]⟩, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_⟩
      · dsimp only [g, x]; nlinarith [sq_nonneg (z₁ - 1 / 4)]
      · dsimp only [g, x]; nlinarith [hz₂.2]
  have hdesc : g (x 3) < g (x 2) ∧ g (x 2) < g (x 1) ∧ g (x 1) < g (x 0) := by
    dsimp only [g, x]
    norm_num
  have hlim : Tendsto x atTop (𝓝 xBar) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  have hcluster : MapClusterPt xBar atTop x := hlim.mapClusterPt
  have hfderiv_ne : fderiv ℝ g xBar ≠ 0 := by
    have hslice : HasFDerivAt (fun t : ℝ ↦ g (1 / 4, t))
        ((fderiv ℝ g xBar).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 := by
      have hinj : HasFDerivAt (fun t : ℝ ↦ ((1 / 4 : ℝ), t))
          (ContinuousLinearMap.inr ℝ ℝ ℝ) 1 :=
        (hasFDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).prodMk (hasFDerivAt_id (1 : ℝ))
      exact (hg_smooth.differentiable one_ne_zero xBar).hasFDerivAt.comp 1 hinj
    have hderiv_quad : HasDerivAt (fun t : ℝ ↦ g (1 / 4, t)) (-1 / 2) 1 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 / 4 + t - 3 / 2) 1 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_add (1 / 4 : ℝ)).sub_const (3 / 2 : ℝ)
      have hmul : HasDerivAt
          (fun t : ℝ ↦ (1 / 4 + t - 3 / 2) * (1 / 4 + t - 3 / 2) + (1 / 4 : ℝ) ^ 2)
          (1 * (1 / 4 + 1 - 3 / 2) + (1 / 4 + 1 - 3 / 2) * 1) 1 :=
        (hlin.mul hlin).add_const ((1 / 4 : ℝ) ^ 2)
      have heq_fn : (fun t : ℝ ↦ g (1 / 4, t)) =
          fun t : ℝ ↦ (1 / 4 + t - 3 / 2) * (1 / 4 + t - 3 / 2) + (1 / 4 : ℝ) ^ 2 := by
        funext t; dsimp only [g]; ring
      rw [heq_fn]
      convert hmul using 1
      norm_num
    intro hzero
    have heval : (0 : ℝ) = -1 / 2 := by
      simpa [hzero] using hslice.hasDerivAt.unique hderiv_quad
    norm_num at heval
  have hstat := hgs.fderiv_nonneg_of_contDiff_mapClusterPt isClosed_Ici (convex_Ici 0)
    isClosed_Icc (convex_Icc 0 1) hg_smooth hcluster
  have hhilb := hgs.neg_gradient_mem_normalCone_of_contDiff_mapClusterPt isClosed_Ici
    (convex_Ici 0) isClosed_Icc (convex_Icc 0 1) hg_smooth hcluster
  have hmin_global : IsMinOn g (X₁ ×ˢ X₂) xBar := by
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    dsimp only [g, xBar]
    nlinarith [sq_nonneg (z.1 + z.2 - 5 / 4), sq_nonneg (z.1 - 1 / 4), hz.2.2]
  exact ⟨hg_smooth, hcoerc, hgs, hdesc.1, hdesc.2.1, hdesc.2.2, hlim, hfderiv_ne, hstat.2,
    hhilb.1, hhilb.2, hmin_global⟩

/-- **Nonsmooth differentiability sharpness witness**: on `Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1`
with the continuous convex nonsmooth objective `g(x₁, x₂) = |x₁ - x₂| - (x₁ + x₂) / 2`, the
constant sequence `fun _ ↦ (0, 0)` satisfies `IsTwoBlockGSSeq`, yet `g (t, t) = -t < g (0, 0)` for
every `t ∈ Set.Ioc 0 1` and `(0, 0)` is not even a local minimizer of `g` on `[0, 1] × [0, 1]`,
demonstrating sharpness of Fréchet differentiability in
`IsTwoBlockGSSeq.fderiv_nonneg_of_mapClusterPt`. -/
private theorem nonsmooth_twoBlockGS_sharpness_witness :
    let g : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2| - (p.1 + p.2) / 2
    let X₁ : Set ℝ := Icc 0 1
    let X₂ : Set ℝ := Icc 0 1
    Continuous g ∧
      IsTwoBlockGSSeq g X₁ X₂ (fun _ ↦ ((0 : ℝ), (0 : ℝ))) ∧
      MapClusterPt ((0 : ℝ), (0 : ℝ)) atTop (fun _ : ℕ ↦ ((0 : ℝ), (0 : ℝ))) ∧
      g (0, 0) = 0 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, (t, t) ∈ X₁ ×ˢ X₂ ∧ g (t, t) = -t ∧ g (t, t) < g (0, 0)) ∧
      ¬ IsLocalMinOn g (X₁ ×ˢ X₂) (0, 0) := by
  intro g X₁ X₂
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hgs : IsTwoBlockGSSeq g X₁ X₂ (fun _ ↦ ((0 : ℝ), (0 : ℝ))) := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun _ ↦ ?_⟩
    refine ⟨⟨le_rfl, zero_le_one⟩, isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_,
      ⟨le_rfl, zero_le_one⟩, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_⟩
    · dsimp only [g]
      rw [sub_self, sub_zero, abs_zero, abs_of_nonneg hz₁.1]
      linarith [hz₁.1]
    · dsimp only [g]
      rw [sub_self, zero_sub, abs_zero, abs_neg, abs_of_nonneg hz₂.1]
      linarith [hz₂.1]
  have hcluster : MapClusterPt ((0 : ℝ), (0 : ℝ)) atTop (fun _ : ℕ ↦ ((0 : ℝ), (0 : ℝ))) :=
    tendsto_const_nhds.mapClusterPt
  have hg0 : g (0, 0) = 0 := by dsimp only [g]; norm_num
  have hdiag : ∀ t ∈ Ioc (0 : ℝ) 1,
      (t, t) ∈ X₁ ×ˢ X₂ ∧ g (t, t) = -t ∧ g (t, t) < g (0, 0) := by
    intro t ht
    have hmem : (t, t) ∈ X₁ ×ˢ X₂ := ⟨⟨ht.1.le, ht.2⟩, ⟨ht.1.le, ht.2⟩⟩
    have hval : g (t, t) = -t := by dsimp only [g]; rw [sub_self, abs_zero]; ring
    exact ⟨hmem, hval, by linarith [ht.1]⟩
  have hnot_loc : ¬ IsLocalMinOn g (X₁ ×ˢ X₂) (0, 0) := by
    intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ε, hε, hball⟩ := hloc
    set t : ℝ := min (ε / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
    have ht_le : t ≤ 1 := min_le_right _ _
    have ht_lt_ε : dist (t, t) (0, 0) < ε := by
      rw [Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero, abs_of_pos ht_pos, max_self]
      exact (min_le_left (ε / 2) 1).trans_lt (half_lt_self hε)
    obtain ⟨hmem, _, hlt⟩ := hdiag t ⟨ht_pos, ht_le⟩
    exact not_le_of_gt hlt (hball ht_lt_ε hmem)
  exact ⟨hcont, hgs, hcluster, hg0, hdiag, hnot_loc⟩

/-- **Non-coercive cluster-point sharpness witness**: on `Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)` with
the smooth quadratic `g(x₁, x₂) = (x₁ - x₂) ^ 2 - (x₁ + x₂)`, the trajectory
`x k = (k, k + 1 / 2)` satisfies `IsTwoBlockGSSeq`, yet `¬ IsSeqCoerciveOn g (Ici 0 ×ˢ Ici 0)` and
`x` has no cluster points in `ℝ × ℝ`, demonstrating sharpness of sequential coercivity in
`IsTwoBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn`. -/
private theorem noncoercive_twoBlockGS_sharpness_witness :
    let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2 - (p.1 + p.2)
    let X₁ : Set ℝ := Ici 0
    let X₂ : Set ℝ := Ici 0
    let x : ℕ → ℝ × ℝ := fun k ↦ ((k : ℝ), (k : ℝ) + 1 / 2)
    ContDiff ℝ 1 g ∧
      IsTwoBlockGSSeq g X₁ X₂ x ∧
      ¬ IsSeqCoerciveOn g (X₁ ×ˢ X₂) ∧
      ∀ xBar : ℝ × ℝ, ¬ MapClusterPt xBar atTop x := by
  intro g X₁ X₂ x
  have hg_smooth : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 - (p.1 + p.2))
    exact (contDiff_fst.sub contDiff_snd).pow 2 |>.sub (contDiff_fst.add contDiff_snd)
  have hgs : IsTwoBlockGSSeq g X₁ X₂ x := by
    refine ⟨⟨by norm_num [X₁, x], by norm_num [X₂, x]⟩, fun k ↦ ?_⟩
    refine ⟨mem_Ici.mpr (by dsimp only [x]; push_cast; positivity),
      isMinOn_iff.mpr fun z₁ _ ↦ ?_,
      mem_Ici.mpr (by dsimp only [x]; push_cast; positivity),
      isMinOn_iff.mpr fun z₂ _ ↦ ?_⟩
    · dsimp only [g, x]; push_cast; nlinarith [sq_nonneg (z₁ - ((k : ℝ) + 1))]
    · dsimp only [g, x]; push_cast; nlinarith [sq_nonneg (z₂ - ((k : ℝ) + 3 / 2))]
  have hnorm_tendsto : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    rw [Prod.norm_def, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact le_max_left _ _
  have hnot_coerc : ¬ IsSeqCoerciveOn g (X₁ ×ˢ X₂) := by
    intro hcoerc
    have hlim := hcoerc x hgs.mem hnorm_tendsto
    obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop 0).exists
    have hle : g (x k) ≤ 0 := by
      dsimp only [g, x]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact not_lt_of_ge hle hk
  have hno_cluster : ∀ xBar : ℝ × ℝ, ¬ MapClusterPt xBar atTop x := by
    intro xBar hcl
    obtain ⟨ns, hns, hlim⟩ := hcl.tendsto_subseq
    have hnorm_sub : Tendsto (fun j ↦ ‖x (ns j)‖) atTop (𝓝 ‖xBar‖) := hlim.norm
    have hnorm_top : Tendsto (fun j ↦ ‖x (ns j)‖) atTop atTop :=
      hnorm_tendsto.comp hns.tendsto_atTop
    obtain ⟨j, hj⟩ :=
      ((hnorm_sub.eventually (Iio_mem_nhds (lt_add_one ‖xBar‖))).and
        (hnorm_top.eventually_gt_atTop (‖xBar‖ + 1))).exists
    exact not_lt_of_ge hj.2.le hj.1
  exact ⟨hg_smooth, hgs, hnot_coerc, hno_cluster⟩

end Witnesses

end PaperLib.Optimization
