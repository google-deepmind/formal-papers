module

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Robinson's Normal Map, Uniform $P$-Operators, and Quasi-Nash Equilibria

This module develops Robinson's normal map reformulation of Stampacchia variational inequalities,
vector norm coercivity, uniform $P$-matrices and uniform (block) $P$-functions with Facchinei–Pang
unique solvability, and cost-minimization Nash and quasi-Nash equilibria:

1. **Robinson's normal map and product projections**: for a nonempty complete convex set `K` in a
   real inner product space `H` and an operator `F : H → H`, `GameTheory.normalMap` is defined by
   `x - P_K x + F (P_K x)`. We establish its continuity on `H` when `F` is continuous on `K`,
   positive-scaling invariance of `viSolSet`, the Facchinei–Pang equivalence
   `mem_viSolSet_iff_exists_normalMap_eq_zero`, and coordinatewise splitting of `hilbertProjection`
   on `piLpStrategySet` (`hilbertProjection_piLpStrategySet_apply`).
2. **Vector norm coercivity**: `GameTheory.IsVecNormCoerciveOn` and `GameTheory.IsVecNormCoercive`
   capture `‖Φ x‖ → ∞` as `‖x‖ → ∞`, bridged directly to `TauCeti.IsNormCoerciveOn` and
   `Bornology.cobounded`. We prove nonzero scaling invariance, coercivity of the normal map on
   compact convex sets (`IsCompact.isVecNormCoercive_normalMap`), and global attainment of minimum
   norm on finite-dimensional real normed spaces (`IsVecNormCoercive.exists_isMinOn_norm`).
3. **Uniform $P$-matrices, uniform $P$-functions, and uniform block $P$-functions**: row-mixed
   matrices (`rowMixedMatrix`), uniform $P$-matrix families (`IsUniformPMatrixOn`), uniform
   $P$-functions on `EuclideanSpace ℝ κ` (`IsUniformPFunctionOn`), and uniform block $P$-functions
   on `PiLp 2 E` (`IsUniformBlockPFunctionOn`), culminating in Facchinei–Pang uniqueness
   (`subsingleton_viSolSet_of_isUniformBlockPFunctionOn`) and finite-dimensional unique existence
   on closed convex product sets (`existsUnique_viSolSet_of_isUniformBlockPFunctionOn`).
4. **Cost-minimization Nash and quasi-Nash equilibria**: `IsCostNashEquilibriumOn` (bridged to
   `IsNashEquilibriumOn` via payoff negation), the cost pseudogradient `costPseudoGradient`,
   `IsQuasiNashEquilibriumOn`, the first-order implication from cost Nash to quasi-Nash equilibria
   under convexity and unilateral differentiability, and their full equivalence for convex costs.
5. **Nontrivial separation witnesses**: positive and negative witnesses on `[Nontrivial]` spaces
   for `IsVecNormCoerciveOn`, `IsUniformPMatrixOn`, `IsUniformPFunctionOn`,
   `IsUniformBlockPFunctionOn`, `IsCostNashEquilibriumOn`, and `IsQuasiNashEquilibriumOn`.

## Main declarations

- `GameTheory.normalMap`, `GameTheory.normalMap_def`, `GameTheory.normalMap_apply`,
  `GameTheory.normalMap_univ`, `GameTheory.normalMap_eq_of_mem`,
  `GameTheory.continuous_normalMap_of_continuousOn`, `GameTheory.viSolSet_smul_eq`,
  `GameTheory.mem_viSolSet_iff_exists_normalMap_eq_zero`,
  `GameTheory.hilbertProjection_piLpStrategySet_apply`: Robinson's normal map, Facchinei–Pang VI
  equivalence, and product Hilbert projection.
- `GameTheory.IsVecNormCoerciveOn`, `GameTheory.IsVecNormCoercive`,
  `GameTheory.isVecNormCoerciveOn_iff_tauCeti`,
  `GameTheory.isVecNormCoercive_iff_tendsto_cobounded`, `GameTheory.IsVecNormCoercive.smul`,
  `GameTheory.IsCompact.isVecNormCoercive_normalMap`,
  `GameTheory.IsVecNormCoercive.exists_isMinOn_norm`: vector norm coercivity, TauCeti/cobounded
  bridges, normal-map coercivity on compact sets, and global norm-minimum attainment.
- `GameTheory.rowMixedMatrix`, `GameTheory.IsUniformPMatrixOn`, `GameTheory.IsUniformPFunctionOn`,
  `GameTheory.IsUniformBlockPFunctionOn`,
  `GameTheory.isUniformPFunctionOn_iff_isUniformBlockPFunctionOn`,
  `GameTheory.subsingleton_viSolSet_of_isUniformBlockPFunctionOn`,
  `GameTheory.existsUnique_viSolSet_of_isUniformBlockPFunctionOn`: uniform $P$-matrices, uniform
  (block) $P$-functions, and Facchinei–Pang unique VI solvability on product sets.
- `GameTheory.IsCostNashEquilibriumOn`,
  `GameTheory.isCostNashEquilibriumOn_iff_isNashEquilibriumOn_neg`, `GameTheory.costPseudoGradient`,
  `GameTheory.IsQuasiNashEquilibriumOn`,
  `GameTheory.isQuasiNashEquilibriumOn_iff_forall_inner_nonneg`,
  `GameTheory.IsCostNashEquilibriumOn.isQuasiNashEquilibriumOn`,
  `GameTheory.isCostNashEquilibriumOn_iff_isQuasiNashEquilibriumOn_of_convexOn`: cost-minimization
  Nash and quasi-Nash equilibria and convex-game equivalence.
- `GameTheory.exists_nontrivial_isVecNormCoerciveOn`,
  `GameTheory.exists_nontrivial_not_isVecNormCoerciveOn`,
  `GameTheory.exists_nontrivial_isUniformPMatrixOn`,
  `GameTheory.exists_nontrivial_not_isUniformPMatrixOn`,
  `GameTheory.exists_nontrivial_isUniformPFunctionOn`,
  `GameTheory.exists_nontrivial_not_isUniformPFunctionOn`,
  `GameTheory.exists_nontrivial_isUniformBlockPFunctionOn`,
  `GameTheory.exists_nontrivial_not_isUniformBlockPFunctionOn`,
  `GameTheory.exists_nontrivial_isCostNashEquilibriumOn`,
  `GameTheory.exists_nontrivial_not_isCostNashEquilibriumOn`,
  `GameTheory.exists_nontrivial_isQuasiNashEquilibriumOn`,
  `GameTheory.exists_nontrivial_not_isQuasiNashEquilibriumOn`: nontrivial positive and negative
  separation witnesses.

## References

* Oliver Kolossoski, Luís Felipe Bueno, Gabriel Haeser, *A Jacobi-type Newton method for Nash
  equilibrium problems with descent guarantees*, arXiv:2209.11571 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped Matrix

namespace GameTheory

/-! ### Robinson's Normal Map and Product Projections -/

section NormalMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Robinson's normal map `x ↦ x - P_K x + F (P_K x)` associated with a nonempty complete convex
subset `K` of a real inner product space `H` and an operator `F : H → H`. -/
noncomputable def normalMap (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (x : H) : H :=
  x - hilbertProjection K hne hcomp hconv x + F (hilbertProjection K hne hcomp hconv x)

/-- Definitional equality for `GameTheory.normalMap`. -/
theorem normalMap_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (x : H) :
    normalMap K hne hcomp hconv F x =
      x - hilbertProjection K hne hcomp hconv x + F (hilbertProjection K hne hcomp hconv x) := rfl

@[simp, grind =]
theorem normalMap_apply (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (x : H) :
    normalMap K hne hcomp hconv F x =
      x - hilbertProjection K hne hcomp hconv x + F (hilbertProjection K hne hcomp hconv x) := rfl

/-- On any point `x ∈ K`, Robinson's normal map evaluates to `F x`. -/
theorem normalMap_eq_of_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) {x : H} (hx : x ∈ K) :
    normalMap K hne hcomp hconv F x = F x := by
  simp only [normalMap_apply, hilbertProjection_eq_self hne hcomp hconv hx, sub_self, zero_add]

/-- On the whole space `Set.univ`, Robinson's normal map coincides with `F`. -/
theorem normalMap_univ [CompleteSpace H] (F : H → H) (x : H) :
    normalMap (Set.univ : Set H) Set.univ_nonempty isComplete_univ convex_univ F x = F x :=
  normalMap_eq_of_mem Set.univ_nonempty isComplete_univ convex_univ F (Set.mem_univ x)

/-- If `F` is continuous on `K`, then `normalMap K hne hcomp hconv F` is continuous on `H`. -/
theorem continuous_normalMap_of_continuousOn {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} (hF : ContinuousOn F K) :
    Continuous (normalMap K hne hcomp hconv F) := by
  have hP := continuous_hilbertProjection K hne hcomp hconv
  exact (continuous_id.sub hP).add
    (hF.comp_continuous hP (hilbertProjection_mem K hne hcomp hconv))

/-- Positive scalar multiplication of the operator preserves `viSolSet K F`. -/
theorem viSolSet_smul_eq (K : Set H) (F : H → H) {t : ℝ} (ht : 0 < t) :
    viSolSet K (fun x ↦ t • F x) = viSolSet K F := by
  ext x
  simp only [mem_viSolSet_iff, isVariationalInequalitySol_iff, real_inner_smul_left]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_nonneg_iff_of_pos_left ht

/-- **Facchinei–Pang Proposition 1.5.9**: `x` solves `VI(K, F)` on a nonempty complete convex set
`K` if and only if `x = P_K v` for some zero `v` of `normalMap K hne hcomp hconv F`. -/
theorem mem_viSolSet_iff_exists_normalMap_eq_zero {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {x : H} :
    x ∈ viSolSet K F ↔
      ∃ v : H, hilbertProjection K hne hcomp hconv v = x ∧
        normalMap K hne hcomp hconv F v = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨v, hvx, hv0⟩ ↦ ?_⟩
  · have hfix : hilbertProjection K hne hcomp hconv (x - F x) = x := by
      simpa only [one_smul] using
        (isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv one_pos).mp hx
    exact ⟨x - F x, hfix, by rw [normalMap_apply, hfix]; abel⟩
  · rw [normalMap_apply, hvx] at hv0
    have hv_eq : v = x - F x := sub_eq_zero.mp (by rw [← hv0]; abel)
    rw [mem_viSolSet_iff, isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv
      one_pos]
    simpa only [one_smul, ← hv_eq] using hvx

end NormalMap

section ProductProjection

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- On a finite $\ell^2$ product of nonempty closed convex sets `piLpStrategySet K`, the Hilbert
metric projection splits coordinatewise as the individual projections onto each factor `K i`. -/
theorem hilbertProjection_piLpStrategySet_apply {K : ∀ i, Set (E i)}
    (hne : ∀ i, (K i).Nonempty) (hclosed : ∀ i, IsClosed (K i)) (hconv : ∀ i, Convex ℝ (K i))
    (x : PiLp 2 E) (i : ι) :
    hilbertProjection (piLpStrategySet K) (nonempty_piLpStrategySet hne)
      (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv) x i =
      hilbertProjection (K i) (hne i) (hclosed i).isComplete (hconv i) (x i) := by
  let p : PiLp 2 E := WithLp.toLp 2 fun j ↦
    hilbertProjection (K j) (hne j) (hclosed j).isComplete (hconv j) (x j)
  have hp_eq : p = hilbertProjection (piLpStrategySet K) (nonempty_piLpStrategySet hne)
      (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv) x := by
    rw [eq_hilbertProjection_iff]
    refine ⟨fun j ↦ hilbertProjection_mem (K j) (hne j) (hclosed j).isComplete (hconv j) (x j),
      fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun j _ ↦
      inner_hilbertProjection_le_zero (hne j) (hclosed j).isComplete (hconv j) (x j) (hy j)
  exact congrArg (fun z : PiLp 2 E ↦ z i) hp_eq.symm

end ProductProjection

/-! ### Vector Norm Coercivity -/

section VectorNormCoercivity

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A map `Φ : E → F` between seminormed additive groups is vector-norm coercive on `K : Set E`
if `‖Φ x‖` grows arbitrarily large whenever `x ∈ K` has sufficiently large norm. -/
def IsVecNormCoerciveOn (K : Set E) (Φ : E → F) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R ≤ ‖x‖ → M ≤ ‖Φ x‖

/-- Definitional equality for `GameTheory.IsVecNormCoerciveOn`. -/
theorem isVecNormCoerciveOn_def (K : Set E) (Φ : E → F) :
    IsVecNormCoerciveOn K Φ = (∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R ≤ ‖x‖ → M ≤ ‖Φ x‖) := rfl

@[simp, grind =]
theorem isVecNormCoerciveOn_iff {K : Set E} {Φ : E → F} :
    IsVecNormCoerciveOn K Φ ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ K, R ≤ ‖x‖ → M ≤ ‖Φ x‖ := Iff.rfl

/-- A map `Φ : E → F` between seminormed additive groups is globally vector-norm coercive if it is
vector-norm coercive on `Set.univ`. -/
def IsVecNormCoercive (Φ : E → F) : Prop :=
  IsVecNormCoerciveOn Set.univ Φ

/-- Definitional equality for `GameTheory.IsVecNormCoercive`. -/
theorem isVecNormCoercive_def (Φ : E → F) :
    IsVecNormCoercive Φ = IsVecNormCoerciveOn Set.univ Φ := rfl

@[simp, grind =]
theorem isVecNormCoercive_iff {Φ : E → F} :
    IsVecNormCoercive Φ ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ ‖Φ x‖ := by
  simp only [isVecNormCoercive_def, isVecNormCoerciveOn_iff, Set.mem_univ, forall_const]

/-- Global vector-norm coercivity coincides with vector-norm coercivity on `Set.univ`. -/
theorem isVecNormCoercive_iff_isVecNormCoerciveOn_univ {Φ : E → F} :
    IsVecNormCoercive Φ ↔ IsVecNormCoerciveOn Set.univ Φ := Iff.rfl

/-- Vector-norm coercivity on `K` is equivalent to choosing a positive radius `R > 0`. -/
theorem isVecNormCoerciveOn_iff_pos_radius {K : Set E} {Φ : E → F} :
    IsVecNormCoerciveOn K Φ ↔ ∀ M : ℝ, ∃ R > 0, ∀ x ∈ K, R ≤ ‖x‖ → M ≤ ‖Φ x‖ := by
  refine ⟨fun h M ↦ ?_, fun h M ↦ let ⟨R, _, hR⟩ := h M; ⟨R, hR⟩⟩
  obtain ⟨R, hR⟩ := h M
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1),
    fun x hx hle ↦ hR x hx ((le_max_left R 1).trans hle)⟩

/-- Global vector-norm coercivity is equivalent to choosing a positive radius `R > 0`. -/
theorem isVecNormCoercive_iff_pos_radius {Φ : E → F} :
    IsVecNormCoercive Φ ↔ ∀ M : ℝ, ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → M ≤ ‖Φ x‖ := by
  rw [isVecNormCoercive_iff_isVecNormCoerciveOn_univ, isVecNormCoerciveOn_iff_pos_radius]
  simp only [Set.mem_univ, forall_const]

/-- Bridge to `TauCeti.IsNormCoerciveOn`: `Φ : E → F` is vector-norm coercive on `K` if and only if
`x ↦ (‖Φ x‖ : EReal)` is `TauCeti.IsNormCoerciveOn` on `K`. -/
theorem isVecNormCoerciveOn_iff_tauCeti {K : Set E} {Φ : E → F} :
    IsVecNormCoerciveOn K Φ ↔ TauCeti.IsNormCoerciveOn (fun x ↦ (‖Φ x‖ : EReal)) K := by
  rw [isVecNormCoerciveOn_iff, TauCeti.isNormCoerciveOn_iff]
  refine ⟨fun h t ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨R, hR⟩ := h (t + 1)
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hM : t + 1 ≤ ‖Φ x‖ := hR x hx.1 hgt.le
    have hle : ‖Φ x‖ ≤ t := EReal.coe_le_coe_iff.mp hx.2
    linarith
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (h M)
    refine ⟨R + 1, fun x hx hnorm ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have := hR x ⟨hx, EReal.coe_le_coe_iff.mpr hlt.le⟩
    linarith

/-- Global vector-norm coercivity is equivalent to `‖Φ x‖ → +∞` along the cobounded filter. -/
theorem isVecNormCoercive_iff_tendsto_cobounded {Φ : E → F} :
    IsVecNormCoercive Φ ↔ Tendsto (fun x ↦ (‖Φ x‖ : EReal)) (cobounded E) (𝓝 (⊤ : EReal)) := by
  rw [isVecNormCoercive_iff_isVecNormCoerciveOn_univ, isVecNormCoerciveOn_iff_tauCeti,
    TauCeti.isNormCoerciveOn_univ, TauCeti.isNormCoercive_iff_tendsto_cobounded]

/-- Scaling a globally vector-norm coercive map by a nonzero scalar preserves coercivity. -/
theorem IsVecNormCoercive.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    {Φ : E → F} (hΦ : IsVecNormCoercive Φ) {t : 𝕜} (ht : t ≠ 0) :
    IsVecNormCoercive (fun x ↦ t • Φ x) := by
  rw [isVecNormCoercive_iff] at hΦ ⊢
  intro M
  have htnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht
  obtain ⟨R, hR⟩ := hΦ (M / ‖t‖)
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [norm_smul]
  exact (div_le_iff₀' htnorm).mp (hR x hx)

end VectorNormCoercivity

section NormalMapCoercivityAndAttainment

/-- For any nonempty compact convex subset `K` of a real inner product space `H` and any operator
`F : H → H` continuous on `K`, `normalMap K ... F` is globally vector-norm coercive. -/
theorem IsCompact.isVecNormCoercive_normalMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} (hcomp : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {F : H → H} (hF : ContinuousOn F K) :
    IsVecNormCoercive (normalMap K hne hcomp.isComplete hconv F) := by
  obtain ⟨C₁, hC₁⟩ := hcomp.isBounded.subset_closedBall 0
  obtain ⟨C₂, hC₂⟩ := (hcomp.image_of_continuousOn hF).isBounded.subset_closedBall 0
  rw [isVecNormCoercive_iff]
  intro M
  refine ⟨M + C₁ + C₂, fun x hx ↦ ?_⟩
  set p := hilbertProjection K hne hcomp.isComplete hconv x
  have hp_mem : p ∈ K := hilbertProjection_mem K hne hcomp.isComplete hconv x
  have hp_norm : ‖p‖ ≤ C₁ := by simpa only [mem_closedBall_zero_iff] using hC₁ hp_mem
  have hFp_norm : ‖F p‖ ≤ C₂ := by
    simpa only [mem_closedBall_zero_iff] using hC₂ ⟨p, hp_mem, rfl⟩
  have htri : ‖x‖ ≤ ‖normalMap K hne hcomp.isComplete hconv F x‖ + ‖p - F p‖ := by
    have heq : x = normalMap K hne hcomp.isComplete hconv F x + (p - F p) := by
      rw [normalMap_apply]; abel
    calc ‖x‖ = ‖normalMap K hne hcomp.isComplete hconv F x + (p - F p)‖ := by rw [← heq]
      _ ≤ ‖normalMap K hne hcomp.isComplete hconv F x‖ + ‖p - F p‖ := norm_add_le _ _
  have hsub : ‖p - F p‖ ≤ C₁ + C₂ := (norm_sub_le p (F p)).trans (add_le_add hp_norm hFp_norm)
  linarith

/-- On a finite-dimensional real normed space `E`, every continuous globally vector-norm coercive
map `Φ : E → F` attains a global minimum of `‖Φ x‖`. -/
theorem IsVecNormCoercive.exists_isMinOn_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [SeminormedAddCommGroup F] {Φ : E → F}
    (hΦ : IsVecNormCoercive Φ) (hcont : Continuous Φ) :
    ∃ x : E, IsMinOn (fun y ↦ ‖Φ y‖) Set.univ x := by
  obtain ⟨R, hR_pos, hR⟩ := isVecNormCoercive_iff_pos_radius.mp hΦ (‖Φ 0‖ + 1)
  obtain ⟨x, _, hx_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR_pos.le⟩ hcont.norm.continuousOn
  refine ⟨x, isMinOn_iff.mpr fun y _ ↦ ?_⟩
  by_cases hy : ‖y‖ ≤ R
  · exact isMinOn_iff.mp hx_min y (mem_closedBall_zero_iff.mpr hy)
  · push Not at hy
    have h0 : ‖Φ x‖ ≤ ‖Φ 0‖ := isMinOn_iff.mp hx_min 0 (mem_closedBall_self hR_pos.le)
    have hy_ge : ‖Φ 0‖ + 1 ≤ ‖Φ y‖ := hR y hy.le
    linarith

end NormalMapCoercivityAndAttainment

/-! ### Uniform $P$-Matrices, Uniform $P$-Functions, and Uniform Block $P$-Functions -/

section UniformPOperators

/-- Given `A : E → Matrix ι ι ℝ` and evaluation points `xs : ι → E`, the row-mixed matrix has
`i`-th row equal to the `i`-th row of `A (xs i)`. -/
def rowMixedMatrix {E ι : Type*} (A : E → Matrix ι ι ℝ) (xs : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A (xs i) i j

/-- Definitional equality for `GameTheory.rowMixedMatrix`. -/
theorem rowMixedMatrix_def {E ι : Type*} (A : E → Matrix ι ι ℝ) (xs : ι → E) :
    rowMixedMatrix A xs = Matrix.of fun i j ↦ A (xs i) i j := rfl

@[simp, grind =]
theorem rowMixedMatrix_apply {E ι : Type*} (A : E → Matrix ι ι ℝ) (xs : ι → E) (i j : ι) :
    rowMixedMatrix A xs i j = A (xs i) i j := rfl

@[simp]
theorem rowMixedMatrix_const {E ι : Type*} (M : Matrix ι ι ℝ) (xs : ι → E) :
    rowMixedMatrix (fun _ : E ↦ M) xs = M := by ext i j; rfl

/-- A matrix-valued map `A : E → Matrix ι ι ℝ` is a uniform $P$-matrix family on `K : Set E` if
there exist `η > 0` and `C > 0` such that for every `w : EuclideanSpace ℝ ι` and every tuple
`xs : ι → E` in `K`, there exist positive weights `d : ι → ℝ` with `0 < d i ≤ C` satisfying
`η * ‖w‖ ^ 2 ≤ ∑ i, w i * (d i * (rowMixedMatrix A xs *ᵥ WithLp.ofLp w) i)`. -/
def IsUniformPMatrixOn {E ι : Type*} [Fintype ι] (K : Set E) (A : E → Matrix ι ι ℝ) : Prop :=
  ∃ η > 0, ∃ C > 0, ∀ (w : EuclideanSpace ℝ ι) (xs : ι → E), (∀ i, xs i ∈ K) →
    ∃ d : ι → ℝ, (∀ i, 0 < d i ∧ d i ≤ C) ∧
      η * ‖w‖ ^ 2 ≤ ∑ i, w i * (d i * (rowMixedMatrix A xs *ᵥ WithLp.ofLp w) i)

/-- Definitional equality for `GameTheory.IsUniformPMatrixOn`. -/
theorem isUniformPMatrixOn_def {E ι : Type*} [Fintype ι] (K : Set E) (A : E → Matrix ι ι ℝ) :
    IsUniformPMatrixOn K A =
      (∃ η > 0, ∃ C > 0, ∀ (w : EuclideanSpace ℝ ι) (xs : ι → E), (∀ i, xs i ∈ K) →
        ∃ d : ι → ℝ, (∀ i, 0 < d i ∧ d i ≤ C) ∧
          η * ‖w‖ ^ 2 ≤ ∑ i, w i * (d i * (rowMixedMatrix A xs *ᵥ WithLp.ofLp w) i)) := rfl

@[simp, grind =]
theorem isUniformPMatrixOn_iff {E ι : Type*} [Fintype ι] {K : Set E} {A : E → Matrix ι ι ℝ} :
    IsUniformPMatrixOn K A ↔
      ∃ η > 0, ∃ C > 0, ∀ (w : EuclideanSpace ℝ ι) (xs : ι → E), (∀ i, xs i ∈ K) →
        ∃ d : ι → ℝ, (∀ i, 0 < d i ∧ d i ≤ C) ∧
          η * ‖w‖ ^ 2 ≤ ∑ i, w i * (d i * (rowMixedMatrix A xs *ᵥ WithLp.ofLp w) i) := Iff.rfl

/-- Uniform $P$-matrix families are hereditary under taking subsets of the domain. -/
theorem IsUniformPMatrixOn.mono {E ι : Type*} [Fintype ι] {K₁ K₂ : Set E}
    {A : E → Matrix ι ι ℝ} (hA : IsUniformPMatrixOn K₂ A) (hK : K₁ ⊆ K₂) :
    IsUniformPMatrixOn K₁ A :=
  let ⟨η, hη, C, hC, h⟩ := hA; ⟨η, hη, C, hC, fun w xs hxs ↦ h w xs fun i ↦ hK (hxs i)⟩

/-- An operator `F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ` is a uniform $P$-function on `K` if
there exists `μ > 0` such that for all distinct `x, y ∈ K`, some coordinate `j : κ` satisfies
`μ * ‖x - y‖ ^ 2 ≤ (F x j - F y j) * (x j - y j)`. -/
def IsUniformPFunctionOn {κ : Type*} [Fintype κ] (K : Set (EuclideanSpace ℝ κ))
    (F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) : Prop :=
  ∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ j : κ, μ * ‖x - y‖ ^ 2 ≤ (F x j - F y j) * (x j - y j)

/-- Definitional equality for `GameTheory.IsUniformPFunctionOn`. -/
theorem isUniformPFunctionOn_def {κ : Type*} [Fintype κ] (K : Set (EuclideanSpace ℝ κ))
    (F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) :
    IsUniformPFunctionOn K F =
      (∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ∃ j : κ, μ * ‖x - y‖ ^ 2 ≤ (F x j - F y j) * (x j - y j)) := rfl

@[simp, grind =]
theorem isUniformPFunctionOn_iff {κ : Type*} [Fintype κ] {K : Set (EuclideanSpace ℝ κ)}
    {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} :
    IsUniformPFunctionOn K F ↔
      ∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ∃ j : κ, μ * ‖x - y‖ ^ 2 ≤ (F x j - F y j) * (x j - y j) := Iff.rfl

/-- On a nonempty finite index set `κ`, the distinctness guard `x ≠ y` in `IsUniformPFunctionOn`
can be dropped. -/
theorem isUniformPFunctionOn_iff_of_nonempty {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : Set (EuclideanSpace ℝ κ)} {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} :
    IsUniformPFunctionOn K F ↔
      ∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, ∃ j : κ, μ * ‖x - y‖ ^ 2 ≤ (F x j - F y j) * (x j - y j) := by
  refine ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, fun x hx y hy ↦ ?_⟩,
    fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, fun x hx y hy _ ↦ h x hx y hy⟩⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨Classical.arbitrary κ, by simp⟩
  · exact h x hx y hy hxy

/-- Positive scalar multiplication preserves `IsUniformPFunctionOn`. -/
theorem IsUniformPFunctionOn.smul {κ : Type*} [Fintype κ] {K : Set (EuclideanSpace ℝ κ)}
    {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} (hF : IsUniformPFunctionOn K F)
    {t : ℝ} (ht : 0 < t) : IsUniformPFunctionOn K (fun x ↦ t • F x) := by
  obtain ⟨μ, hμ, h⟩ := hF
  refine ⟨t * μ, mul_pos ht hμ, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨j, hj⟩ := h x hx y hy hxy
  refine ⟨j, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show (t * F x j - t * F y j) * (x j - y j) = t * ((F x j - F y j) * (x j - y j)) by ring,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hj ht.le

/-- An operator `F : PiLp 2 E → PiLp 2 E` is a uniform block $P$-function on `K` if there exists
`μ > 0` such that for all distinct `x, y ∈ K`, some block `i : ι` satisfies
`μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x i - F y i) (x i - y i)`. -/
def IsUniformBlockPFunctionOn {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (K : Set (PiLp 2 E)) (F : PiLp 2 E → PiLp 2 E) : Prop :=
  ∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
    ∃ i : ι, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x i - F y i) (x i - y i)

/-- Definitional equality for `GameTheory.IsUniformBlockPFunctionOn`. -/
theorem isUniformBlockPFunctionOn_def {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (K : Set (PiLp 2 E)) (F : PiLp 2 E → PiLp 2 E) :
    IsUniformBlockPFunctionOn K F =
      (∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ∃ i : ι, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x i - F y i) (x i - y i)) := rfl

@[simp, grind =]
theorem isUniformBlockPFunctionOn_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {K : Set (PiLp 2 E)} {F : PiLp 2 E → PiLp 2 E} :
    IsUniformBlockPFunctionOn K F ↔
      ∃ μ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ∃ i : ι, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x i - F y i) (x i - y i) := Iff.rfl

/-- Positive scalar multiplication preserves `IsUniformBlockPFunctionOn`. -/
theorem IsUniformBlockPFunctionOn.smul {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {K : Set (PiLp 2 E)} {F : PiLp 2 E → PiLp 2 E} (hF : IsUniformBlockPFunctionOn K F)
    {t : ℝ} (ht : 0 < t) : IsUniformBlockPFunctionOn K (fun x ↦ t • F x) := by
  obtain ⟨μ, hμ, h⟩ := hF
  refine ⟨t * μ, mul_pos ht hμ, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨i, hi⟩ := h x hx y hy hxy
  refine ⟨i, ?_⟩
  simp only [PiLp.smul_apply, ← smul_sub, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi ht.le

/-- On `EuclideanSpace ℝ κ`, `IsUniformPFunctionOn` coincides with `IsUniformBlockPFunctionOn`. -/
theorem isUniformPFunctionOn_iff_isUniformBlockPFunctionOn {κ : Type*} [Fintype κ]
    {K : Set (EuclideanSpace ℝ κ)} {F : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} :
    IsUniformPFunctionOn K F ↔ IsUniformBlockPFunctionOn K F := by
  simp only [isUniformPFunctionOn_iff, isUniformBlockPFunctionOn_iff, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- **Facchinei–Pang Proposition 3.5.10 (uniqueness)**: on a product set `piLpStrategySet K`, a
uniform block $P$-function has at most one variational inequality solution. -/
theorem subsingleton_viSolSet_of_isUniformBlockPFunctionOn {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E}
    (hP : IsUniformBlockPFunctionOn (piLpStrategySet K) F) :
    (viSolSet (piLpStrategySet K) F).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨μ, hμ, hblock⟩ := hP
  obtain ⟨i, hi⟩ := hblock x hx.mem y hy.mem hxy
  have hx_i := (isVariationalInequalitySol_piLpStrategySet_iff.mp hx i).2 (y i) (hy.mem i)
  have hy_i := (isVariationalInequalitySol_piLpStrategySet_iff.mp hy i).2 (x i) (hx.mem i)
  rw [show y i - x i = -(x i - y i) by abel, inner_neg_right] at hx_i
  rw [inner_sub_left] at hi
  have hpos : 0 < μ * ‖x - y‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))
  linarith

/-- **Facchinei–Pang Proposition 3.5.10 (unique existence)**: on finite-dimensional real inner
product spaces `E i`, if every `K i` is nonempty, closed, and convex, and `F` is continuous on
`piLpStrategySet K` and is a uniform block $P$-function on `piLpStrategySet K`, then
`VI(piLpStrategySet K, F)` admits a unique solution. -/
theorem existsUnique_viSolSet_of_isUniformBlockPFunctionOn {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E}
    (hne : ∀ i, (K i).Nonempty) (hclosed : ∀ i, IsClosed (K i)) (hconv : ∀ i, Convex ℝ (K i))
    (hcont : ContinuousOn F (piLpStrategySet K))
    (hP : IsUniformBlockPFunctionOn (piLpStrategySet K) F) :
    ∃! x, x ∈ viSolSet (piLpStrategySet K) F := by
  obtain ⟨μ, hμ, hblock⟩ := hP
  let x₀ : PiLp 2 E := WithLp.toLp 2 fun i ↦ (hne i).some
  have hx₀ : x₀ ∈ piLpStrategySet K := fun i ↦ (hne i).some_mem
  let r : ℝ := ‖F x₀‖ / μ + 1
  have hr_pos : 0 < r := by positivity
  let K_r : ∀ i, Set (E i) := fun i ↦ K i ∩ closedBall (x₀ i) r
  have hKr_sub : piLpStrategySet K_r ⊆ piLpStrategySet K := fun _ hx i ↦ (hx i).1
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_piLpStrategySet (S := K_r) fun i ↦ ⟨x₀ i, hx₀ i, mem_closedBall_self hr_pos.le⟩)
    (isCompact_piLpStrategySet fun i ↦ (isCompact_closedBall (x₀ i) r).inter_left (hclosed i))
    (convex_piLpStrategySet fun i ↦ (hconv i).inter (convex_closedBall (x₀ i) r))
    (hcont.mono hKr_sub)
  have hnorm_lt : ‖xStar - x₀‖ < r := by
    by_cases heq : xStar = x₀
    · simpa only [heq, sub_self, norm_zero] using hr_pos
    · obtain ⟨i, hi⟩ := hblock xStar (hKr_sub hxStar.mem) x₀ hx₀ heq
      have hvi_i := (isVariationalInequalitySol_piLpStrategySet_iff.mp hxStar i).2
        (x₀ i) ⟨hx₀ i, mem_closedBall_self hr_pos.le⟩
      rw [show x₀ i - xStar i = -(xStar i - x₀ i) by abel, inner_neg_right] at hvi_i
      rw [inner_sub_left] at hi
      have hcs₁ : inner ℝ (-F x₀ i) (xStar i - x₀ i) ≤ ‖F x₀ i‖ * ‖xStar i - x₀ i‖ := by
        simpa only [norm_neg] using real_inner_le_norm (-F x₀ i) (xStar i - x₀ i)
      have hcs : inner ℝ (-F x₀ i) (xStar i - x₀ i) ≤ ‖F x₀‖ * ‖xStar - x₀‖ :=
        hcs₁.trans (mul_le_mul (PiLp.norm_apply_le (F x₀) i) (PiLp.norm_apply_le (xStar - x₀) i)
          (norm_nonneg _) (norm_nonneg _))
      rw [inner_neg_left] at hcs
      have hsq : μ * ‖xStar - x₀‖ * ‖xStar - x₀‖ ≤ ‖F x₀‖ * ‖xStar - x₀‖ := by
        simpa only [sq, mul_assoc] using (show μ * ‖xStar - x₀‖ ^ 2 ≤ ‖F x₀‖ * ‖xStar - x₀‖ by
          linarith)
      have hdiv_le : ‖xStar - x₀‖ ≤ ‖F x₀‖ / μ :=
        (le_div_iff₀' hμ).mpr (le_of_mul_le_mul_right hsq (norm_sub_pos_iff.mpr heq))
      linarith
  have hxStar_vi : xStar ∈ viSolSet (piLpStrategySet K) F := by
    rw [mem_viSolSet_iff, isVariationalInequalitySol_piLpStrategySet_iff]
    intro i
    refine ⟨(hxStar.mem i).1, fun y hy ↦ ?_⟩
    have hball_lt : dist (xStar i) (x₀ i) < r := by
      rw [dist_eq_norm]; exact (PiLp.norm_apply_le (xStar - x₀) i).trans_lt hnorm_lt
    let δ : ℝ := r - dist (xStar i) (x₀ i)
    have hδ : 0 < δ := sub_pos.mpr hball_lt
    let t : ℝ := min 1 (δ / (‖y - xStar i‖ + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    let z : E i := (1 - t) • xStar i + t • y
    have hz_sub : z - xStar i = t • (y - xStar i) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hz_ball : z ∈ closedBall (x₀ i) r := by
      rw [mem_closedBall]
      have hfrac : (δ / (‖y - xStar i‖ + 1)) * ‖y - xStar i‖ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (y - xStar i)]
      calc dist z (x₀ i) ≤ dist z (xStar i) + dist (xStar i) (x₀ i) := dist_triangle _ _ _
        _ = t * ‖y - xStar i‖ + dist (xStar i) (x₀ i) := by
            rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ (δ / (‖y - xStar i‖ + 1)) * ‖y - xStar i‖ + dist (xStar i) (x₀ i) := by
            gcongr; exact min_le_right _ _
        _ ≤ r := by linarith
    have hz_K : z ∈ K i := hconv i (hxStar.mem i).1 hy (sub_nonneg.mpr (min_le_left _ _))
      ht_pos.le (sub_add_cancel 1 t)
    have hvi_z := (isVariationalInequalitySol_piLpStrategySet_iff.mp hxStar i).2 z ⟨hz_K, hz_ball⟩
    rw [hz_sub, real_inner_smul_right] at hvi_z
    exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi_z
  exact ⟨xStar, hxStar_vi, fun y hy ↦
    subsingleton_viSolSet_of_isUniformBlockPFunctionOn ⟨μ, hμ, hblock⟩ hy hxStar_vi⟩

end UniformPOperators

/-! ### Cost-Minimization Nash and Quasi-Nash Equilibria -/

section CostAndQuasiNash

variable {ι : Type*} {E : ι → Type*}

/-- A strategy profile `x : ∀ j, E j` is a cost-minimization Nash equilibrium on feasible sets
`S : ∀ i, Set (E i)` for cost functions `f : ι → (∀ j, E j) → ℝ` if `x i ∈ S i` for every `i` and
no unilateral deviation `y ∈ S i` strictly reduces player `i`'s cost. -/
def IsCostNashEquilibriumOn [DecidableEq ι] (S : ∀ i, Set (E i)) (f : ι → (∀ j, E j) → ℝ)
    (x : ∀ j, E j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i (y : E i), y ∈ S i → f i x ≤ f i (Function.update x i y)

/-- Definitional equality for `GameTheory.IsCostNashEquilibriumOn`. -/
theorem isCostNashEquilibriumOn_def [DecidableEq ι] (S : ∀ i, Set (E i)) (f : ι → (∀ j, E j) → ℝ)
    (x : ∀ j, E j) :
    IsCostNashEquilibriumOn S f x =
      ((∀ i, x i ∈ S i) ∧ ∀ i (y : E i), y ∈ S i → f i x ≤ f i (Function.update x i y)) := rfl

@[simp, grind =]
theorem isCostNashEquilibriumOn_iff [DecidableEq ι] {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} :
    IsCostNashEquilibriumOn S f x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i (y : E i), y ∈ S i → f i x ≤ f i (Function.update x i y) := Iff.rfl

/-- Cost-minimization Nash equilibria for costs `f` coincide with utility-maximization Nash
equilibria (`GameTheory.IsNashEquilibriumOn`) for negated payoffs `fun i y ↦ -f i y`. -/
theorem isCostNashEquilibriumOn_iff_isNashEquilibriumOn_neg [DecidableEq ι] {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} :
    IsCostNashEquilibriumOn S f x ↔ IsNashEquilibriumOn S (fun i y ↦ -f i y) x := by
  simp only [isCostNashEquilibriumOn_iff, isNashEquilibriumOn_iff, neg_le_neg_iff]

section CostPseudoGradient

variable [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- The cost pseudogradient operator on `PiLp 2 E`, mapping a strategy profile `x` to the tuple of
partial Riesz gradients `gradient (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)) (x i)`. -/
noncomputable def costPseudoGradient (f : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦ gradient (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)) (x i)

/-- Definitional equality for `GameTheory.costPseudoGradient`. -/
theorem costPseudoGradient_def (f : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) :
    costPseudoGradient f x =
      WithLp.toLp 2 fun i ↦
        gradient (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)) (x i) := rfl

@[simp, grind =]
theorem costPseudoGradient_apply (f : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) (i : ι) :
    costPseudoGradient f x i =
      gradient (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)) (x i) := rfl

end CostPseudoGradient

section QuasiNash

variable [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- A profile `x : PiLp 2 E` is a quasi-Nash equilibrium (first-order Nash stationary point) on `S`
for cost functions `f` if `x` solves `VI(piLpStrategySet S, costPseudoGradient f)`. -/
def IsQuasiNashEquilibriumOn (S : ∀ i, Set (E i)) (f : ι → (∀ j, E j) → ℝ)
    (x : PiLp 2 E) : Prop :=
  IsVariationalInequalitySol (piLpStrategySet S) (costPseudoGradient f) x

/-- Definitional equality for `GameTheory.IsQuasiNashEquilibriumOn`. -/
theorem isQuasiNashEquilibriumOn_def (S : ∀ i, Set (E i)) (f : ι → (∀ j, E j) → ℝ)
    (x : PiLp 2 E) :
    IsQuasiNashEquilibriumOn S f x =
      IsVariationalInequalitySol (piLpStrategySet S) (costPseudoGradient f) x := rfl

@[simp, grind =]
theorem isQuasiNashEquilibriumOn_iff {S : ∀ i, Set (E i)} {f : ι → (∀ j, E j) → ℝ}
    {x : PiLp 2 E} :
    IsQuasiNashEquilibriumOn S f x ↔
      IsVariationalInequalitySol (piLpStrategySet S) (costPseudoGradient f) x := Iff.rfl

/-- Componentwise first-order variational characterization of
`GameTheory.IsQuasiNashEquilibriumOn`. -/
theorem isQuasiNashEquilibriumOn_iff_forall_inner_nonneg {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : PiLp 2 E} :
    IsQuasiNashEquilibriumOn S f x ↔
      ∀ i, x i ∈ S i ∧ ∀ y ∈ S i,
        0 ≤ inner ℝ (gradient (fun w ↦ f i (Function.update (WithLp.ofLp x) i w)) (x i))
          (y - x i) := by
  rw [isQuasiNashEquilibriumOn_iff, isVariationalInequalitySol_piLpStrategySet_iff]
  simp only [costPseudoGradient_apply]

/-- Necessary first-order optimality: on convex strategy sets `S i`, every cost-minimization Nash
equilibrium at which unilateral cost sections are Fréchet differentiable is a quasi-Nash
equilibrium. -/
theorem IsCostNashEquilibriumOn.isQuasiNashEquilibriumOn {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : PiLp 2 E}
    (hconv : ∀ i, Convex ℝ (S i))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)) (x i))
    (hnash : IsCostNashEquilibriumOn S f (WithLp.ofLp x)) :
    IsQuasiNashEquilibriumOn S f x := by
  rw [isQuasiNashEquilibriumOn_iff_forall_inner_nonneg]
  intro i
  refine ⟨hnash.1 i, fun y hy ↦ ?_⟩
  let g : E i → ℝ := fun w ↦ f i (Function.update (WithLp.ofLp x) i w)
  have hline_deriv :
      HasDerivAt (fun t : ℝ ↦ g (x i + t • (y - x i)))
        (inner ℝ (gradient g (x i)) (y - x i)) 0 := by
    have hseg : HasDerivAt (fun t : ℝ ↦ x i + t • (y - x i)) (y - x i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x i)).const_add (x i)
    have hg0 : HasFDerivAt g (fderiv ℝ g (x i)) (x i + (0 : ℝ) • (y - x i)) := by
      simpa only [zero_smul, add_zero] using (hdiff i).hasFDerivAt
    simpa only [Function.comp_def, inner_gradient_left] using
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg0 hseg
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    hline_deriv.hasDerivWithinAt) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : x i + t • (y - x i) ∈ S i := by
    rw [show x i + t • (y - x i) = (1 - t) • x i + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
    exact hconv i (hnash.1 i) hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [slope_def_field, zero_smul, add_zero, sub_zero]
  have hmin : g (x i) ≤ g (x i + t • (y - x i)) := by
    dsimp only [g]; rw [Function.update_eq_self]
    exact hnash.2 i (x i + t • (y - x i)) hmem
  exact div_nonneg (sub_nonneg.mpr hmin) ht.1.le

/-- Equivalence of cost-minimization Nash equilibria and quasi-Nash equilibria for smooth convex
games: when every unilateral cost section is convex on `S i` and differentiable at `x i`, a profile
`x` is a cost-minimization Nash equilibrium if and only if it is a quasi-Nash equilibrium. -/
theorem isCostNashEquilibriumOn_iff_isQuasiNashEquilibriumOn_of_convexOn {S : ∀ i, Set (E i)}
    {f : ι → (∀ j, E j) → ℝ} {x : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ f i (Function.update (WithLp.ofLp x) i y)) (x i)) :
    IsCostNashEquilibriumOn S f (WithLp.ofLp x) ↔ IsQuasiNashEquilibriumOn S f x := by
  rw [isCostNashEquilibriumOn_iff, isQuasiNashEquilibriumOn_iff_forall_inner_nonneg]
  refine ⟨fun ⟨hx, hmin⟩ i ↦ ⟨hx i, fun y hy ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i y hy ↦ ?_⟩⟩
  · have hmin' : IsMinOn (fun w ↦ f i (Function.update (WithLp.ofLp x) i w)) (S i) (x i) :=
      isMinOn_iff.mpr fun w hw ↦ by rw [Function.update_eq_self]; exact hmin i w hw
    exact ((isMinOn_iff_isVariationalInequalitySol_of_convexOn (hconv i) (hx i)
      (hdiff i).hasGradientAt).mp hmin').inner_nonneg hy
  · have hvi : IsVariationalInequalitySol (S i)
        (fun w ↦ gradient (fun z ↦ f i (Function.update (WithLp.ofLp x) i z)) w) (x i) :=
      ⟨(h i).1, (h i).2⟩
    have hmin' := isMinOn_iff.mp ((isMinOn_iff_isVariationalInequalitySol_of_convexOn (hconv i)
      (h i).1 (hdiff i).hasGradientAt).mpr hvi) y hy
    simpa only [Function.update_eq_self] using hmin'

end QuasiNash

end CostAndQuasiNash

/-! ### Nontrivial Separation Witnesses -/

section NontrivialWitnesses

/-- Positive witness for `IsVecNormCoerciveOn`: `id` on `ℝ` is vector-norm coercive on `univ`. -/
theorem exists_nontrivial_isVecNormCoerciveOn :
    ∃ (K : Set ℝ) (Φ : ℝ → ℝ), IsVecNormCoerciveOn K Φ :=
  ⟨Set.univ, id, fun M ↦ ⟨M, fun _ _ hx ↦ hx⟩⟩

/-- Negative witness for `IsVecNormCoerciveOn`: the zero map on `ℝ` is not coercive on `univ`. -/
theorem exists_nontrivial_not_isVecNormCoerciveOn :
    ∃ (K : Set ℝ) (Φ : ℝ → ℝ), ¬ IsVecNormCoerciveOn K Φ := by
  refine ⟨Set.univ, fun _ ↦ (0 : ℝ), fun h ↦ ?_⟩
  obtain ⟨R, hR⟩ := h 1
  have h1 := hR (max R 0) (Set.mem_univ _) (by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right R 0)]; exact le_max_left R 0)
  norm_num at h1

/-- Positive witness for `IsUniformPMatrixOn`: the constant `2 × 2` identity matrix family. -/
theorem exists_nontrivial_isUniformPMatrixOn :
    ∃ (K : Set ℝ) (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ), IsUniformPMatrixOn K A := by
  refine ⟨Set.univ, fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), 1, zero_lt_one, 1, zero_lt_one,
    fun w _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  rw [one_mul, rowMixedMatrix_const, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [one_mul, Real.norm_eq_abs, sq_abs, sq])

/-- Negative witness for `IsUniformPMatrixOn`: the constant `2 × 2` zero matrix family. -/
theorem exists_nontrivial_not_isUniformPMatrixOn :
    ∃ (K : Set ℝ) (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ), ¬ IsUniformPMatrixOn K A := by
  refine ⟨Set.univ, fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ), fun ⟨η, hη, _, _, h⟩ ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  obtain ⟨d, _, hle⟩ := h w (fun _ ↦ 0) (fun _ ↦ Set.mem_univ _)
  have hw : ‖w‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [w]
  have hzero : (∑ i : Fin 2, w i * (d i *
      (rowMixedMatrix (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ 0) *ᵥ WithLp.ofLp w) i)) = 0 := by
    simp only [rowMixedMatrix_const, Matrix.zero_mulVec, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  rw [hw, mul_one, hzero] at hle; linarith

/-- Positive witness for `IsUniformPFunctionOn`: `id` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isUniformPFunctionOn :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsUniformPFunctionOn K F := by
  refine ⟨Set.univ, id, 1 / 2, by norm_num, fun x _ y _ _ ↦ ?_⟩
  have hsum : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  by_cases h0 : (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ (x 0 - y 0) ^ 2
  · exact ⟨0, by simpa only [id_eq, sq] using h0⟩
  · exact ⟨1, by simp only [id_eq]; nlinarith⟩

/-- Negative witness for `IsUniformPFunctionOn`: the constant zero map on `ℝ²`. -/
theorem exists_nontrivial_not_isUniformPFunctionOn :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ¬ IsUniformPFunctionOn K F := by
  refine ⟨Set.univ, fun _ ↦ 0, fun ⟨μ, hμ, h⟩ ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [x] at this
  obtain ⟨_, hj⟩ := h x (Set.mem_univ _) 0 (Set.mem_univ _) hx0
  simp only [PiLp.zero_apply, sub_zero, zero_mul] at hj
  linarith [mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hx0))]

/-- Positive witness for `IsUniformBlockPFunctionOn`: `id` on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem exists_nontrivial_isUniformBlockPFunctionOn :
    ∃ (K : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
      (F : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      IsUniformBlockPFunctionOn K F :=
  let ⟨K, F, hF⟩ := exists_nontrivial_isUniformPFunctionOn
  ⟨K, F, isUniformPFunctionOn_iff_isUniformBlockPFunctionOn.mp hF⟩

/-- Negative witness for `IsUniformBlockPFunctionOn`: zero map on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem exists_nontrivial_not_isUniformBlockPFunctionOn :
    ∃ (K : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
      (F : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      ¬ IsUniformBlockPFunctionOn K F :=
  let ⟨K, F, hF⟩ := exists_nontrivial_not_isUniformPFunctionOn
  ⟨K, F, mt isUniformPFunctionOn_iff_isUniformBlockPFunctionOn.mpr hF⟩

/-- Positive witness for `IsCostNashEquilibriumOn`: `0` in `f i x = (x i) ^ 2` on `univ`. -/
theorem exists_nontrivial_isCostNashEquilibriumOn :
    ∃ (S : ∀ _ : Fin 2, Set ℝ) (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      IsCostNashEquilibriumOn S f x := by
  refine ⟨fun _ ↦ Set.univ, fun i x ↦ (x i) ^ 2, fun _ ↦ 0,
    fun _ ↦ Set.mem_univ _, fun i y _ ↦ ?_⟩
  simp only [Function.update_self, zero_pow two_ne_zero]; exact sq_nonneg y

/-- Negative witness for `IsCostNashEquilibriumOn`: `(1, 1)` in `f i x = (x i) ^ 2` on `univ`. -/
theorem exists_nontrivial_not_isCostNashEquilibriumOn :
    ∃ (S : ∀ _ : Fin 2, Set ℝ) (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      ¬ IsCostNashEquilibriumOn S f x := by
  refine ⟨fun _ ↦ Set.univ, fun i x ↦ (x i) ^ 2, fun _ ↦ 1, fun h ↦ ?_⟩
  have h1 := h.2 0 0 (Set.mem_univ _); simp only [Function.update_self] at h1; norm_num at h1

private lemma gradient_sq_eq (x : ℝ) : gradient (fun y : ℝ ↦ y ^ 2) x = 2 * x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 x
  exact hd.hasGradientAt.gradient

/-- Positive witness for `IsQuasiNashEquilibriumOn`: `0` in `f i x = (x i) ^ 2` on `univ`. -/
theorem exists_nontrivial_isQuasiNashEquilibriumOn :
    ∃ (S : ∀ _ : Fin 2, Set ℝ) (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      IsQuasiNashEquilibriumOn S f x := by
  refine ⟨fun _ ↦ Set.univ, fun i x ↦ (x i) ^ 2, 0, ?_⟩
  rw [isQuasiNashEquilibriumOn_iff_forall_inner_nonneg]
  intro i
  refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
  have hfun : (fun w : ℝ ↦
      (Function.update (WithLp.ofLp (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ))) i w i) ^ 2) =
      (fun w : ℝ ↦ w ^ 2) := by ext w; simp only [Function.update_self]
  rw [hfun, PiLp.zero_apply, gradient_sq_eq]
  simp only [mul_zero, inner_zero_left, le_refl]

/-- Negative witness for `IsQuasiNashEquilibriumOn`: `(1, 1)` in `f i x = (x i) ^ 2` on `univ`. -/
theorem exists_nontrivial_not_isQuasiNashEquilibriumOn :
    ∃ (S : ∀ _ : Fin 2, Set ℝ) (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      ¬ IsQuasiNashEquilibriumOn S f x := by
  refine ⟨fun _ ↦ Set.univ, fun i x ↦ (x i) ^ 2, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ ?_⟩
  rw [isQuasiNashEquilibriumOn_iff_forall_inner_nonneg] at h
  have h0 := (h 0).2 0 (Set.mem_univ _)
  have hfun : (fun w : ℝ ↦ (Function.update (WithLp.ofLp (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))))
      0 w 0) ^ 2) = (fun w : ℝ ↦ w ^ 2) := by ext w; simp only [Function.update_self]
  rw [hfun, PiLp.toLp_apply, gradient_sq_eq] at h0
  simp only [RCLike.inner_apply, conj_trivial] at h0; linarith

end NontrivialWitnesses

end GameTheory
