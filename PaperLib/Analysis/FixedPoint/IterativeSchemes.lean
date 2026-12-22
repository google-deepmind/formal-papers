module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Picard, Mann, Ishikawa, and Hybrid Picard--Krasnoselskii Iterations

This module develops fixed-point iterative schemes on real vector and normed spaces, their bridges
to Krasnoselskii averaged operators, convex-set and fixed-point invariance, special-case reductions,
affine-operator step identities, Lipschitz contraction bounds, and rate comparisons:

- **Iterative schemes**: Picard (`picardIter`), Mann (`mannIter`, factored onto
  `krasnoselskiiMann`), Ishikawa (`ishikawaMid`, `ishikawaIter`), and Hybrid Picard--Krasnoselskii
  (`hybridPicardKrasnoselskiiMid`, `hybridPicardKrasnoselskiiIter`) iterations with
  `@[simp, grind =]` evaluation equations.
- **Krasnoselskii averaging bridges & invariants**: step representations via `krasnoselskiiAvg`,
  convex-set invariance (`Convex ℝ C`, `Set.MapsTo T C C`, weights in $[0, 1]$), and fixed-point
  invariance (`Function.IsFixedPt T u₀`).
- **Special-case reductions & affine identities**: reduction of Mann to Krasnoselskii, Picard, and
  constant sequences; reduction of Ishikawa ($\beta_n \equiv 0$) to Mann, Krasnoselskii, and
  Picard; reduction of Hybrid Picard--Krasnoselskii at $\lambda = 0$ to Picard and at $\lambda = 1$
  to two-step Picard $T^{[2n]} u_0$; and closed-form identities on affine operators.
- **Contraction bounds, convergence, and examples**: per-step and geometric error bounds under
  `LipschitzOnWith q T C`, convergence for $q < 1$, strict rate dominance
  `hybrid_contraction_factor_lt` of the hybrid contraction factor
  $q (1 - \lambda (1 - q))$ over Picard, Mann, and Ishikawa for $q, \lambda \in (0, 1)$, and
  nonlinear and affine contraction examples on real intervals.

## Main declarations

- `picardIter`, `picardIter_def`, `picardIter_apply`, `picardIter_zero`, `picardIter_succ`,
  `picardIter_one`, `picardIter_add`
- `mannIter`, `mannIter_eq_krasnoselskiiMann`, `mannIter_zero`, `mannIter_succ`, `mannIter_def`,
  `mannIter_apply`, `mannIter_one`
- `ishikawaIter`, `ishikawaMid`, `ishikawaMid_def`, `ishikawaMid_apply`, `ishikawaIter_zero`,
  `ishikawaIter_succ`, `ishikawaIter_succ_eq_mid`, `ishikawaIter_def`, `ishikawaIter_apply`
- `hybridPicardKrasnoselskiiIter`, `hybridPicardKrasnoselskiiMid`,
  `hybridPicardKrasnoselskiiMid_def`, `hybridPicardKrasnoselskiiMid_apply`,
  `hybridPicardKrasnoselskiiIter_zero`, `hybridPicardKrasnoselskiiIter_succ`,
  `hybridPicardKrasnoselskiiIter_succ_eq_mid`, `hybridPicardKrasnoselskiiIter_def`,
  `hybridPicardKrasnoselskiiIter_apply`
- `mannIter_succ_eq_krasnoselskiiAvg`, `ishikawaMid_eq_krasnoselskiiAvg`,
  `ishikawaIter_succ_eq_krasnoselskiiAvg`, `hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg`,
  `hybridPicardKrasnoselskiiIter_succ_eq_krasnoselskiiAvg`,
  `hybridPicardKrasnoselskiiIter_eq_iterate`
- `picardIter_mem`, `mannIter_mem`, `ishikawaIter_mem`, `ishikawaMid_mem`,
  `hybridPicardKrasnoselskiiIter_mem`, `hybridPicardKrasnoselskiiMid_mem`
- `picardIter_eq_of_isFixedPt`, `mannIter_eq_of_isFixedPt`, `ishikawaIter_eq_of_isFixedPt`,
  `ishikawaMid_eq_of_isFixedPt`, `hybridPicardKrasnoselskiiIter_eq_of_isFixedPt`,
  `hybridPicardKrasnoselskiiMid_eq_of_isFixedPt`
- `mannIter_const_eq_krasnoselskiiAvg`, `mannIter_one_eq_picardIter`,
  `mannIter_zero_param_eq_const`, `ishikawaIter_zero_right_eq_mannIter`,
  `ishikawaMid_zero_right_eq_mannIter`, `ishikawaIter_const_zero_eq_krasnoselskiiAvg`,
  `ishikawaIter_one_zero_eq_picardIter`, `hybridPicardKrasnoselskiiIter_zero_eq_picardIter`,
  `hybridPicardKrasnoselskiiIter_one_eq_twoStepPicard`,
  `hybridPicardKrasnoselskiiIter_one_eq_picardIter_two_mul`
- `mannIter_succ_sub_self`, `ishikawaIter_succ_affine`,
  `hybridPicardKrasnoselskiiIter_succ_affine`
- `norm_krasnoselskiiAvg_sub_fixedPt_le`, `norm_picardIter_succ_sub_le`, `norm_picardIter_sub_le`,
  `tendsto_picardIter_of_lipschitzOnWith`, `norm_mannIter_succ_sub_le`,
  `norm_mannIter_const_sub_le`, `tendsto_mannIter_const_of_lipschitzOnWith`,
  `norm_ishikawaMid_sub_le`, `norm_ishikawaIter_succ_sub_le`,
  `norm_hybridPicardKrasnoselskiiIter_succ_sub_le`, `norm_hybridPicardKrasnoselskiiIter_sub_le`,
  `tendsto_hybridPicardKrasnoselskiiIter_of_lipschitzOnWith`, `hybrid_contraction_factor_lt`,
  `pow_hybrid_contraction_factor_lt`
- `mapsTo_quadContraction_Icc`, `lipschitzOnWith_quadContraction_Icc`,
  `fixedPoint_mem_fixedPointsOn_quadContraction_Icc`, `not_affine_quadContraction_Icc`,
  `tendsto_hybridPicardKrasnoselskiiIter_quadContraction_Icc`, `affineContraction_affine`,
  `mapsTo_affineContraction_Icc`, `lipschitzOnWith_affineContraction_Icc`,
  `fixedPoint_mem_fixedPointsOn_affineContraction_Icc`,
  `hybridPicardKrasnoselskiiIter_affineContraction_sub_one`,
  `tendsto_hybridPicardKrasnoselskiiIter_affineContraction_Icc`

## References

* Jonas Berx, *Convergence acceleration for the BLUES function method*, arXiv:2207.08632 (2022)
  (source licensed under CC BY 4.0).
-/

public section

section PicardScheme

variable {E : Type*}

/-- The Picard iteration sequence $u_n = T^n(u_0)$ of $T : E \to E$ starting from $u_0 \in E$. -/
@[expose]
def picardIter (T : E → E) (u₀ : E) (n : ℕ) : E := T^[n] u₀

/-- Definitional equality for `picardIter` as a sequence. -/
theorem picardIter_def (T : E → E) (u₀ : E) : picardIter T u₀ = fun n ↦ T^[n] u₀ := rfl

/-- Pointwise evaluation formula for `picardIter`. -/
theorem picardIter_apply (T : E → E) (u₀ : E) (n : ℕ) : picardIter T u₀ n = T^[n] u₀ := rfl

/-- Base step $u_0 = u_0$ of Picard iteration. -/
@[simp, grind =]
theorem picardIter_zero (T : E → E) (u₀ : E) : picardIter T u₀ 0 = u₀ := rfl

/-- Recursive step $u_{n+1} = T(u_n)$ of Picard iteration. -/
@[simp, grind =]
theorem picardIter_succ (T : E → E) (u₀ : E) (n : ℕ) :
    picardIter T u₀ (n + 1) = T (picardIter T u₀ n) :=
  Function.iterate_succ_apply' T n u₀

/-- First step $u_1 = T(u_0)$ of Picard iteration. -/
theorem picardIter_one (T : E → E) (u₀ : E) : picardIter T u₀ 1 = T u₀ := rfl

/-- Semigroup composition law for Picard iterates: $u_{m + n}$ equals the $m$-th Picard iterate
starting from $u_n$. -/
theorem picardIter_add (T : E → E) (u₀ : E) (m n : ℕ) :
    picardIter T u₀ (m + n) = picardIter T (picardIter T u₀ n) m :=
  Function.iterate_add_apply T m n u₀

/-- A $T$-invariant set $C$ is invariant under Picard iteration for any starting point
$u_0 \in C$. -/
theorem picardIter_mem {C : Set E} {T : E → E} (hT : Set.MapsTo T C C)
    {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) : picardIter T u₀ n ∈ C :=
  hT.iterate n hu₀

/-- Every fixed point of $T$ is stationary under Picard iteration. -/
theorem picardIter_eq_of_isFixedPt {T : E → E} {u₀ : E} (hu₀ : Function.IsFixedPt T u₀) (n : ℕ) :
    picardIter T u₀ n = u₀ :=
  (hu₀.iterate n).eq

end PicardScheme

section VectorSchemes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Mann iteration sequence generated by $T : E \to E$, weight sequence
$\alpha : \mathbb{N} \to \mathbb{R}$, and initial point $u_0 \in E$, defined by
$u_{n+1} = (1 - \alpha_n) u_n + \alpha_n T(u_n)$ (an argument-reordered alias of
`krasnoselskiiMann`). -/
@[expose]
def mannIter (α : ℕ → ℝ) (T : E → E) (u₀ : E) : ℕ → E :=
  krasnoselskiiMann T α u₀

/-- `mannIter` coincides with `krasnoselskiiMann` up to argument order. -/
theorem mannIter_eq_krasnoselskiiMann (α : ℕ → ℝ) (T : E → E) (u₀ : E) :
    mannIter α T u₀ = krasnoselskiiMann T α u₀ :=
  rfl

/-- Base step $u_0 = u_0$ of Mann iteration. -/
@[simp, grind =]
theorem mannIter_zero (α : ℕ → ℝ) (T : E → E) (u₀ : E) : mannIter α T u₀ 0 = u₀ := rfl

/-- Recursive step $u_{n+1} = (1 - \alpha_n) u_n + \alpha_n T(u_n)$ of Mann iteration. -/
@[simp, grind =]
theorem mannIter_succ (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter α T u₀ (n + 1) = (1 - α n) • mannIter α T u₀ n + α n • T (mannIter α T u₀ n) :=
  rfl

/-- Definitional recursor representation of `mannIter`. -/
theorem mannIter_def (α : ℕ → ℝ) (T : E → E) (u₀ : E) :
    mannIter α T u₀ = Nat.rec u₀ (fun n u ↦ (1 - α n) • u + α n • T u) := by
  ext n
  induction n with
  | zero => rfl
  | succ k ih => rw [mannIter_succ, ih]

/-- Pointwise recursor evaluation of `mannIter`. -/
theorem mannIter_apply (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter α T u₀ n = Nat.rec u₀ (fun k u ↦ (1 - α k) • u + α k • T u) n :=
  congrFun (mannIter_def α T u₀) n

/-- First step $u_1 = (1 - \alpha_0) u_0 + \alpha_0 T(u_0)$ of Mann iteration. -/
theorem mannIter_one (α : ℕ → ℝ) (T : E → E) (u₀ : E) :
    mannIter α T u₀ 1 = (1 - α 0) • u₀ + α 0 • T u₀ :=
  rfl

/-- The Ishikawa iteration sequence generated by $T : E \to E$, weight sequences
$\alpha, \beta : \mathbb{N} \to \mathbb{R}$, and initial point $u_0 \in E$, defined by
$v_n = (1 - \beta_n) u_n + \beta_n T(u_n)$ and $u_{n+1} = (1 - \alpha_n) u_n + \alpha_n T(v_n)$. -/
@[expose]
def ishikawaIter (α β : ℕ → ℝ) (T : E → E) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 =>
    (1 - α n) • ishikawaIter α β T u₀ n +
      α n • T ((1 - β n) • ishikawaIter α β T u₀ n + β n • T (ishikawaIter α β T u₀ n))

/-- The intermediate predictor sequence $v_n = (1 - \beta_n) u_n + \beta_n T(u_n)$ of the
Ishikawa iteration. -/
@[expose]
def ishikawaMid (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) : E :=
  (1 - β n) • ishikawaIter α β T u₀ n + β n • T (ishikawaIter α β T u₀ n)

/-- Definitional equality for the Ishikawa intermediate predictor sequence `ishikawaMid`. -/
theorem ishikawaMid_def (α β : ℕ → ℝ) (T : E → E) (u₀ : E) :
    ishikawaMid α β T u₀ = fun n ↦
      (1 - β n) • ishikawaIter α β T u₀ n + β n • T (ishikawaIter α β T u₀ n) :=
  rfl

/-- Pointwise evaluation formula $v_n = (1 - \beta_n) u_n + \beta_n T(u_n)$ for `ishikawaMid`. -/
@[simp, grind =]
theorem ishikawaMid_apply (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaMid α β T u₀ n =
      (1 - β n) • ishikawaIter α β T u₀ n + β n • T (ishikawaIter α β T u₀ n) :=
  rfl

/-- Base step $u_0 = u_0$ of Ishikawa iteration. -/
@[simp, grind =]
theorem ishikawaIter_zero (α β : ℕ → ℝ) (T : E → E) (u₀ : E) : ishikawaIter α β T u₀ 0 = u₀ :=
  rfl

/-- Recursive step of Ishikawa iteration expanded in terms of $u_n$. -/
@[simp, grind =]
theorem ishikawaIter_succ (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter α β T u₀ (n + 1) =
      (1 - α n) • ishikawaIter α β T u₀ n +
        α n • T ((1 - β n) • ishikawaIter α β T u₀ n + β n • T (ishikawaIter α β T u₀ n)) :=
  rfl

/-- Recursive step $u_{n+1} = (1 - \alpha_n) u_n + \alpha_n T(v_n)$ of Ishikawa iteration in
terms of the intermediate predictor `ishikawaMid`. -/
theorem ishikawaIter_succ_eq_mid (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter α β T u₀ (n + 1) =
      (1 - α n) • ishikawaIter α β T u₀ n + α n • T (ishikawaMid α β T u₀ n) :=
  rfl

/-- Definitional recursor representation of `ishikawaIter`. -/
theorem ishikawaIter_def (α β : ℕ → ℝ) (T : E → E) (u₀ : E) :
    ishikawaIter α β T u₀ =
      Nat.rec u₀ (fun n u ↦ (1 - α n) • u + α n • T ((1 - β n) • u + β n • T u)) := by
  ext n
  induction n with
  | zero => rfl
  | succ k ih => rw [ishikawaIter_succ, ih]

/-- Pointwise recursor evaluation of `ishikawaIter`. -/
theorem ishikawaIter_apply (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter α β T u₀ n =
      Nat.rec u₀ (fun k u ↦ (1 - α k) • u + α k • T ((1 - β k) • u + β k • T u)) n :=
  congrFun (ishikawaIter_def α β T u₀) n

/-- The Hybrid Picard--Krasnoselskii iteration sequence generated by $T : E \to E$, parameter
$\lambda \in \mathbb{R}$, and initial point $u_0 \in E$, defined by
$v_n = (1 - \lambda) u_n + \lambda T(u_n)$ and $u_{n+1} = T(v_n)$. -/
@[expose]
def hybridPicardKrasnoselskiiIter (lam : ℝ) (T : E → E) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 =>
    T ((1 - lam) • hybridPicardKrasnoselskiiIter lam T u₀ n +
      lam • T (hybridPicardKrasnoselskiiIter lam T u₀ n))

/-- The intermediate Krasnoselskii predictor sequence $v_n = (1 - \lambda) u_n + \lambda T(u_n)$
of the Hybrid Picard--Krasnoselskii iteration. -/
@[expose]
def hybridPicardKrasnoselskiiMid (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) : E :=
  (1 - lam) • hybridPicardKrasnoselskiiIter lam T u₀ n +
    lam • T (hybridPicardKrasnoselskiiIter lam T u₀ n)

/-- Definitional equality for `hybridPicardKrasnoselskiiMid`. -/
theorem hybridPicardKrasnoselskiiMid_def (lam : ℝ) (T : E → E) (u₀ : E) :
    hybridPicardKrasnoselskiiMid lam T u₀ = fun n ↦
      (1 - lam) • hybridPicardKrasnoselskiiIter lam T u₀ n +
        lam • T (hybridPicardKrasnoselskiiIter lam T u₀ n) :=
  rfl

/-- Pointwise evaluation formula $v_n = (1 - \lambda) u_n + \lambda T(u_n)$ for
`hybridPicardKrasnoselskiiMid`. -/
@[simp, grind =]
theorem hybridPicardKrasnoselskiiMid_apply (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiMid lam T u₀ n =
      (1 - lam) • hybridPicardKrasnoselskiiIter lam T u₀ n +
        lam • T (hybridPicardKrasnoselskiiIter lam T u₀ n) :=
  rfl

/-- Base step $u_0 = u_0$ of Hybrid Picard--Krasnoselskii iteration. -/
@[simp, grind =]
theorem hybridPicardKrasnoselskiiIter_zero (lam : ℝ) (T : E → E) (u₀ : E) :
    hybridPicardKrasnoselskiiIter lam T u₀ 0 = u₀ :=
  rfl

/-- Recursive step of Hybrid Picard--Krasnoselskii iteration expanded in terms of $u_n$. -/
@[simp, grind =]
theorem hybridPicardKrasnoselskiiIter_succ (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ (n + 1) =
      T ((1 - lam) • hybridPicardKrasnoselskiiIter lam T u₀ n +
        lam • T (hybridPicardKrasnoselskiiIter lam T u₀ n)) :=
  rfl

/-- Recursive step $u_{n+1} = T(v_n)$ of Hybrid Picard--Krasnoselskii iteration in terms of the
intermediate predictor `hybridPicardKrasnoselskiiMid`. -/
theorem hybridPicardKrasnoselskiiIter_succ_eq_mid (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ (n + 1) =
      T (hybridPicardKrasnoselskiiMid lam T u₀ n) :=
  rfl

section BridgesAndInvariants

/-- Each Mann step $u_{n+1}$ is the Krasnoselskii average $T_{\alpha_n}(u_n)$. -/
theorem mannIter_succ_eq_krasnoselskiiAvg (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter α T u₀ (n + 1) = krasnoselskiiAvg (α n) T (mannIter α T u₀ n) := by
  rw [mannIter_succ, krasnoselskiiAvg_apply]

/-- The Ishikawa intermediate predictor $v_n$ is the Krasnoselskii average $T_{\beta_n}(u_n)$. -/
theorem ishikawaMid_eq_krasnoselskiiAvg (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaMid α β T u₀ n = krasnoselskiiAvg (β n) T (ishikawaIter α β T u₀ n) := by
  rw [ishikawaMid_apply, krasnoselskiiAvg_apply]

/-- Each Ishikawa step $u_{n+1}$ is the Krasnoselskii average
$(T \circ T_{\beta_n})_{\alpha_n}(u_n)$. -/
theorem ishikawaIter_succ_eq_krasnoselskiiAvg (α β : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter α β T u₀ (n + 1) =
      krasnoselskiiAvg (α n) (T ∘ krasnoselskiiAvg (β n) T) (ishikawaIter α β T u₀ n) := by
  rw [ishikawaIter_succ, krasnoselskiiAvg_apply, Function.comp_apply, krasnoselskiiAvg_apply]

/-- The Hybrid Picard--Krasnoselskii intermediate predictor $v_n$ is the Krasnoselskii average
$T_\lambda(u_n)$. -/
theorem hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg (lam : ℝ) (T : E → E) (u₀ : E)
    (n : ℕ) :
    hybridPicardKrasnoselskiiMid lam T u₀ n =
      krasnoselskiiAvg lam T (hybridPicardKrasnoselskiiIter lam T u₀ n) := by
  rw [hybridPicardKrasnoselskiiMid_apply, krasnoselskiiAvg_apply]

/-- Each Hybrid Picard--Krasnoselskii step satisfies $u_{n+1} = (T \circ T_\lambda)(u_n)$. -/
theorem hybridPicardKrasnoselskiiIter_succ_eq_krasnoselskiiAvg (lam : ℝ) (T : E → E) (u₀ : E)
    (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ (n + 1) =
      (T ∘ krasnoselskiiAvg lam T) (hybridPicardKrasnoselskiiIter lam T u₀ n) := by
  rw [hybridPicardKrasnoselskiiIter_succ, Function.comp_apply, krasnoselskiiAvg_apply]

/-- The Hybrid Picard--Krasnoselskii iteration equals the Picard iteration of the composed map
$T \circ T_\lambda$. -/
theorem hybridPicardKrasnoselskiiIter_eq_iterate (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ n = (T ∘ krasnoselskiiAvg lam T)^[n] u₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [hybridPicardKrasnoselskiiIter_succ_eq_krasnoselskiiAvg, Function.iterate_succ_apply', ih]

/-- Definitional iterate representation of `hybridPicardKrasnoselskiiIter`. -/
theorem hybridPicardKrasnoselskiiIter_def (lam : ℝ) (T : E → E) (u₀ : E) :
    hybridPicardKrasnoselskiiIter lam T u₀ = fun n ↦ (T ∘ krasnoselskiiAvg lam T)^[n] u₀ := by
  ext n
  exact hybridPicardKrasnoselskiiIter_eq_iterate lam T u₀ n

/-- Pointwise iterate evaluation of `hybridPicardKrasnoselskiiIter`. -/
theorem hybridPicardKrasnoselskiiIter_apply (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ n = (T ∘ krasnoselskiiAvg lam T)^[n] u₀ :=
  hybridPicardKrasnoselskiiIter_eq_iterate lam T u₀ n

/-- A convex $T$-invariant set $C$ is invariant under Mann iteration when $\alpha_n \in [0, 1]$
and $u_0 \in C$. -/
theorem mannIter_mem {C : Set E} (hC : Convex ℝ C) {T : E → E} (hT : Set.MapsTo T C C)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    mannIter α T u₀ n ∈ C := by
  induction n with
  | zero => exact hu₀
  | succ k ih =>
    rw [mannIter_succ_eq_krasnoselskiiAvg]
    exact mapsTo_krasnoselskiiAvg hC hT (hα k) ih

/-- A convex $T$-invariant set $C$ is invariant under Ishikawa iteration when
$\alpha_n, \beta_n \in [0, 1]$ and $u_0 \in C$. -/
theorem ishikawaIter_mem {C : Set E} (hC : Convex ℝ C) {T : E → E} (hT : Set.MapsTo T C C)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ishikawaIter α β T u₀ n ∈ C := by
  induction n with
  | zero => exact hu₀
  | succ k ih =>
    rw [ishikawaIter_succ_eq_krasnoselskiiAvg]
    exact mapsTo_krasnoselskiiAvg hC (hT.comp (mapsTo_krasnoselskiiAvg hC hT (hβ k))) (hα k) ih

/-- The Ishikawa intermediate predictor $v_n$ remains in a convex $T$-invariant set $C$ when
$\alpha_n, \beta_n \in [0, 1]$ and $u_0 \in C$. -/
theorem ishikawaMid_mem {C : Set E} (hC : Convex ℝ C) {T : E → E} (hT : Set.MapsTo T C C)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ishikawaMid α β T u₀ n ∈ C := by
  rw [ishikawaMid_eq_krasnoselskiiAvg]
  exact mapsTo_krasnoselskiiAvg hC hT (hβ n) (ishikawaIter_mem hC hT hα hβ hu₀ n)

/-- A convex $T$-invariant set $C$ is invariant under Hybrid Picard--Krasnoselskii iteration when
$\lambda \in [0, 1]$ and $u_0 \in C$. -/
theorem hybridPicardKrasnoselskiiIter_mem {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ n ∈ C := by
  rw [hybridPicardKrasnoselskiiIter_eq_iterate]
  exact (hT.comp (mapsTo_krasnoselskiiAvg hC hT hlam)).iterate n hu₀

/-- The Hybrid Picard--Krasnoselskii intermediate predictor $v_n$ remains in a convex
$T$-invariant set $C$ when $\lambda \in [0, 1]$ and $u_0 \in C$. -/
theorem hybridPicardKrasnoselskiiMid_mem {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    hybridPicardKrasnoselskiiMid lam T u₀ n ∈ C := by
  rw [hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg]
  exact mapsTo_krasnoselskiiAvg hC hT hlam
    (hybridPicardKrasnoselskiiIter_mem hC hT hlam hu₀ n)

/-- Every fixed point of $T$ is stationary under Mann iteration for arbitrary scalar weights. -/
theorem mannIter_eq_of_isFixedPt (α : ℕ → ℝ) {T : E → E} {u₀ : E}
    (hu₀ : Function.IsFixedPt T u₀) (n : ℕ) : mannIter α T u₀ n = u₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [mannIter_succ_eq_krasnoselskiiAvg, ih]
    exact (isFixedPt_krasnoselskiiAvg_of_isFixedPt hu₀ (α k)).eq

/-- Every fixed point of $T$ is stationary under Ishikawa iteration for arbitrary scalar
weights. -/
theorem ishikawaIter_eq_of_isFixedPt (α β : ℕ → ℝ) {T : E → E} {u₀ : E}
    (hu₀ : Function.IsFixedPt T u₀) (n : ℕ) : ishikawaIter α β T u₀ n = u₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ishikawaIter_succ_eq_krasnoselskiiAvg, ih]
    have hcomp : Function.IsFixedPt (T ∘ krasnoselskiiAvg (β k) T) u₀ := by
      simp only [Function.IsFixedPt, Function.comp_apply,
        (isFixedPt_krasnoselskiiAvg_of_isFixedPt hu₀ (β k)).eq, hu₀.eq]
    exact (isFixedPt_krasnoselskiiAvg_of_isFixedPt hcomp (α k)).eq

/-- Every fixed point of $T$ is stationary for the Ishikawa intermediate predictor `ishikawaMid`. -/
theorem ishikawaMid_eq_of_isFixedPt (α β : ℕ → ℝ) {T : E → E} {u₀ : E}
    (hu₀ : Function.IsFixedPt T u₀) (n : ℕ) : ishikawaMid α β T u₀ n = u₀ := by
  rw [ishikawaMid_eq_krasnoselskiiAvg, ishikawaIter_eq_of_isFixedPt α β hu₀ n]
  exact (isFixedPt_krasnoselskiiAvg_of_isFixedPt hu₀ (β n)).eq

/-- Every fixed point of $T$ is stationary under Hybrid Picard--Krasnoselskii iteration for
arbitrary $\lambda \in \mathbb{R}$. -/
theorem hybridPicardKrasnoselskiiIter_eq_of_isFixedPt (lam : ℝ) {T : E → E} {u₀ : E}
    (hu₀ : Function.IsFixedPt T u₀) (n : ℕ) : hybridPicardKrasnoselskiiIter lam T u₀ n = u₀ := by
  rw [hybridPicardKrasnoselskiiIter_eq_iterate]
  have hcomp : Function.IsFixedPt (T ∘ krasnoselskiiAvg lam T) u₀ := by
    simp only [Function.IsFixedPt, Function.comp_apply,
      (isFixedPt_krasnoselskiiAvg_of_isFixedPt hu₀ lam).eq, hu₀.eq]
  exact (hcomp.iterate n).eq

/-- Every fixed point of $T$ is stationary for the Hybrid Picard--Krasnoselskii intermediate
predictor `hybridPicardKrasnoselskiiMid`. -/
theorem hybridPicardKrasnoselskiiMid_eq_of_isFixedPt (lam : ℝ) {T : E → E} {u₀ : E}
    (hu₀ : Function.IsFixedPt T u₀) (n : ℕ) : hybridPicardKrasnoselskiiMid lam T u₀ n = u₀ := by
  rw [hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg,
    hybridPicardKrasnoselskiiIter_eq_of_isFixedPt lam hu₀ n]
  exact (isFixedPt_krasnoselskiiAvg_of_isFixedPt hu₀ lam).eq

end BridgesAndInvariants

end VectorSchemes

section ReductionsAndAffine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Mann iteration with constant weight $\alpha_n \equiv a$ coincides with Krasnoselskii
averaging iteration $T_a^n(u_0)$. -/
theorem mannIter_const_eq_krasnoselskiiAvg (a : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter (fun _ ↦ a) T u₀ n = (krasnoselskiiAvg a T)^[n] u₀ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [mannIter_succ_eq_krasnoselskiiAvg, Function.iterate_succ_apply', ih]

/-- Mann iteration with $\alpha_n \equiv 1$ reduces to Picard iteration. -/
theorem mannIter_one_eq_picardIter (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter (fun _ ↦ 1) T u₀ n = picardIter T u₀ n := by
  rw [mannIter_const_eq_krasnoselskiiAvg, krasnoselskiiAvg_one, picardIter_apply]

/-- Mann iteration with $\alpha_n \equiv 0$ stays constant at $u_0$. -/
theorem mannIter_zero_param_eq_const (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter (fun _ ↦ 0) T u₀ n = u₀ := by
  rw [mannIter_const_eq_krasnoselskiiAvg, krasnoselskiiAvg_zero, Function.iterate_id, id_eq]

/-- Ishikawa iteration with $\beta_n \equiv 0$ reduces to Mann iteration. -/
theorem ishikawaIter_zero_right_eq_mannIter (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter α (fun _ ↦ 0) T u₀ n = mannIter α T u₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ishikawaIter_succ_eq_krasnoselskiiAvg, krasnoselskiiAvg_zero, Function.comp_id, ih,
      mannIter_succ_eq_krasnoselskiiAvg]

/-- The Ishikawa intermediate predictor with $\beta_n \equiv 0$ coincides with the Mann iterate
$u_n$. -/
theorem ishikawaMid_zero_right_eq_mannIter (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaMid α (fun _ ↦ 0) T u₀ n = mannIter α T u₀ n := by
  rw [ishikawaMid_eq_krasnoselskiiAvg, krasnoselskiiAvg_zero, id_eq,
    ishikawaIter_zero_right_eq_mannIter]

/-- Ishikawa iteration with $\alpha_n \equiv a$ and $\beta_n \equiv 0$ reduces to Krasnoselskii
iteration $T_a^n(u_0)$. -/
theorem ishikawaIter_const_zero_eq_krasnoselskiiAvg (a : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter (fun _ ↦ a) (fun _ ↦ 0) T u₀ n = (krasnoselskiiAvg a T)^[n] u₀ := by
  rw [ishikawaIter_zero_right_eq_mannIter, mannIter_const_eq_krasnoselskiiAvg]

/-- Ishikawa iteration with $\alpha_n \equiv 1$ and $\beta_n \equiv 0$ reduces to Picard
iteration. -/
theorem ishikawaIter_one_zero_eq_picardIter (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter (fun _ ↦ 1) (fun _ ↦ 0) T u₀ n = picardIter T u₀ n := by
  rw [ishikawaIter_zero_right_eq_mannIter, mannIter_one_eq_picardIter]

/-- Hybrid Picard--Krasnoselskii iteration at $\lambda = 0$ reduces to Picard iteration. -/
theorem hybridPicardKrasnoselskiiIter_zero_eq_picardIter (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter 0 T u₀ n = picardIter T u₀ n := by
  rw [hybridPicardKrasnoselskiiIter_eq_iterate, krasnoselskiiAvg_zero, Function.comp_id,
    picardIter_apply]

/-- Hybrid Picard--Krasnoselskii iteration at $\lambda = 1$ reduces to two-step Picard
iteration $T^{[2n]}(u_0)$. -/
theorem hybridPicardKrasnoselskiiIter_one_eq_twoStepPicard (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter 1 T u₀ n = T^[2 * n] u₀ := by
  rw [hybridPicardKrasnoselskiiIter_eq_iterate, krasnoselskiiAvg_one]
  change (T^[2])^[n] u₀ = T^[2 * n] u₀
  rw [← Function.iterate_mul]

/-- Hybrid Picard--Krasnoselskii iteration at $\lambda = 1$ equals `picardIter T u₀ (2 * n)`. -/
theorem hybridPicardKrasnoselskiiIter_one_eq_picardIter_two_mul (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter 1 T u₀ n = picardIter T u₀ (2 * n) :=
  hybridPicardKrasnoselskiiIter_one_eq_twoStepPicard T u₀ n

/-- Step difference identity $u_{n+1} - u_n = \alpha_n (T(u_n) - u_n)$ for Mann iteration. -/
theorem mannIter_succ_sub_self (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter α T u₀ (n + 1) - mannIter α T u₀ n =
      α n • (T (mannIter α T u₀ n) - mannIter α T u₀ n) := by
  rw [mannIter_succ_eq_krasnoselskiiAvg, krasnoselskiiAvg_sub_self]

/-- Explicit step identity for Ishikawa iteration applied to an affine operator $T$:
$u_{n+1} = u_n + \alpha_n (T(u_n) - u_n) + (\alpha_n \beta_n) (T(T(u_n)) - T(u_n))$. -/
theorem ishikawaIter_succ_affine {T : E → E}
    (hT : ∀ x y (t : ℝ), T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y)
    (α β : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    ishikawaIter α β T u₀ (n + 1) =
      ishikawaIter α β T u₀ n +
        α n • (T (ishikawaIter α β T u₀ n) - ishikawaIter α β T u₀ n) +
        (α n * β n) •
          (T (T (ishikawaIter α β T u₀ n)) - T (ishikawaIter α β T u₀ n)) := by
  rw [ishikawaIter_succ, hT, mul_smul]
  module

/-- Explicit step identity for Hybrid Picard--Krasnoselskii iteration applied to an affine
operator $T$: $u_{n+1} = (1 - \lambda) T(u_n) + \lambda T(T(u_n))$. -/
theorem hybridPicardKrasnoselskiiIter_succ_affine {T : E → E}
    (hT : ∀ x y (t : ℝ), T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y)
    (lam : ℝ) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam T u₀ (n + 1) =
      (1 - lam) • T (hybridPicardKrasnoselskiiIter lam T u₀ n) +
        lam • T (T (hybridPicardKrasnoselskiiIter lam T u₀ n)) := by
  rw [hybridPicardKrasnoselskiiIter_succ, hT]

end ReductionsAndAffine

section PicardContraction

open NNReal

variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_sub_le_pow_of_step (u : ℕ → E) (p : E) {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ k, ‖u (k + 1) - p‖ ≤ r * ‖u k - p‖) (n : ℕ) :
    ‖u n - p‖ ≤ r ^ n * ‖u 0 - p‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc ‖u (k + 1) - p‖
        ≤ r * ‖u k - p‖ := hstep k
      _ ≤ r * (r ^ k * ‖u 0 - p‖) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (k + 1) * ‖u 0 - p‖ := by ring

private lemma tendsto_of_norm_sub_le_pow (u : ℕ → E) (p : E) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hle : ∀ n, ‖u n - p‖ ≤ r ^ n * ‖u 0 - p‖) :
    Filter.Tendsto u Filter.atTop (nhds p) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ r ^ n * ‖u 0 - p‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖u 0 - p‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ norm_nonneg _) hle)

/-- Single-step error bound for Picard iteration on a $q$-Lipschitz self-map of $C$. -/
theorem norm_picardIter_succ_sub_le {C : Set E} {T : E → E} (hT : Set.MapsTo T C C)
    {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖picardIter T u₀ (n + 1) - p‖ ≤ (q : ℝ) * ‖picardIter T u₀ n - p‖ := by
  have huC : picardIter T u₀ n ∈ C := picardIter_mem hT hu₀ n
  rw [picardIter_succ]
  nth_rw 1 [← hp.2.eq]
  simpa only [dist_eq_norm] using hq.dist_le_mul (picardIter T u₀ n) huC p hp.1

/-- Geometric error bound $\|u_n - p\| \le q^n \|u_0 - p\|$ for Picard iteration on a
$q$-Lipschitz self-map of $C$. -/
theorem norm_picardIter_sub_le {C : Set E} {T : E → E} (hT : Set.MapsTo T C C)
    {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖picardIter T u₀ n - p‖ ≤ (q : ℝ) ^ n * ‖u₀ - p‖ :=
  norm_sub_le_pow_of_step (picardIter T u₀) p q.coe_nonneg
    (norm_picardIter_succ_sub_le hT hq hp hu₀) n

/-- Convergence of Picard iteration to $p \in C \cap \mathrm{Fix}(T)$ when $q < 1$ and
$u_0 \in C$. -/
theorem tendsto_picardIter_of_lipschitzOnWith {C : Set E} {T : E → E} (hT : Set.MapsTo T C C)
    {q : ℝ≥0} (hq : LipschitzOnWith q T C) (hq1 : (q : ℝ) < 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) :
    Filter.Tendsto (picardIter T u₀) Filter.atTop (nhds p) :=
  tendsto_of_norm_sub_le_pow (picardIter T u₀) p q.coe_nonneg hq1
    (norm_picardIter_sub_le hT hq hp hu₀)

end PicardContraction

section ContractionRates

open NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_affine_combo_sub_fixedPt_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x y p : E} {r : ℝ} (hy : ‖y - p‖ ≤ r * ‖x - p‖) :
    ‖((1 - t) • x + t • y) - p‖ ≤ (1 - t * (1 - r)) * ‖x - p‖ := by
  have hsub : ((1 - t) • x + t • y) - p = (1 - t) • (x - p) + t • (y - p) := by module
  calc ‖((1 - t) • x + t • y) - p‖
      = ‖(1 - t) • (x - p) + t • (y - p)‖ := by rw [hsub]
    _ ≤ ‖(1 - t) • (x - p)‖ + ‖t • (y - p)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x - p‖ + t * ‖y - p‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1]
    _ ≤ (1 - t) * ‖x - p‖ + t * (r * ‖x - p‖) := by gcongr; exact ht.1
    _ = (1 - t * (1 - r)) * ‖x - p‖ := by ring

/-- Single-step contraction bound for a Krasnoselskii averaged operator $T_t$ ($t \in [0, 1]$)
around a fixed point $p \in C \cap \mathrm{Fix}(T)$ when $T$ is $q$-Lipschitz on $C$. -/
theorem norm_krasnoselskiiAvg_sub_fixedPt_le {C : Set E} {T : E → E} {q : ℝ≥0}
    (hq : LipschitzOnWith q T C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {x : E} (hx : x ∈ C) :
    ‖krasnoselskiiAvg t T x - p‖ ≤ (1 - t * (1 - (q : ℝ))) * ‖x - p‖ := by
  rw [krasnoselskiiAvg_apply]
  exact norm_affine_combo_sub_fixedPt_le ht
    (by simpa only [dist_eq_norm, hp.2.eq] using hq.dist_le_mul x hx p hp.1)

/-- Single-step error bound $\|u_{n+1} - p\| \le (1 - \alpha_n (1 - q)) \|u_n - p\|$ for Mann
iteration with weights $\alpha_n \in [0, 1]$ on a convex $T$-invariant set $C$. -/
theorem norm_mannIter_succ_sub_le {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖mannIter α T u₀ (n + 1) - p‖ ≤
      (1 - α n * (1 - (q : ℝ))) * ‖mannIter α T u₀ n - p‖ := by
  rw [mannIter_succ_eq_krasnoselskiiAvg]
  exact norm_krasnoselskiiAvg_sub_fixedPt_le hq (hα n) hp (mannIter_mem hC hT hα hu₀ n)

/-- Geometric error bound $\|u_n - p\| \le (1 - a(1 - q))^n \|u_0 - p\|$ for Mann iteration with
constant weight $a \in [0, 1]$. -/
theorem norm_mannIter_const_sub_le {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖mannIter (fun _ ↦ a) T u₀ n - p‖ ≤ (1 - a * (1 - (q : ℝ))) ^ n * ‖u₀ - p‖ :=
  norm_sub_le_pow_of_step (mannIter (fun _ ↦ a) T u₀) p
    (by nlinarith [ha.1, ha.2, q.coe_nonneg])
    (norm_mannIter_succ_sub_le hC hT hq (fun _ ↦ ha) hp hu₀) n

/-- Convergence of constant-parameter Mann iteration with $a \in (0, 1]$ to
$p \in C \cap \mathrm{Fix}(T)$ when $q < 1$ and $u_0 \in C$. -/
theorem tendsto_mannIter_const_of_lipschitzOnWith {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C) (hq1 : (q : ℝ) < 1)
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) :
    Filter.Tendsto (mannIter (fun _ ↦ a) T u₀) Filter.atTop (nhds p) :=
  tendsto_of_norm_sub_le_pow (mannIter (fun _ ↦ a) T u₀) p
    (by nlinarith [ha.1, ha.2, q.coe_nonneg])
    (sub_lt_self 1 (mul_pos ha.1 (sub_pos.mpr hq1)))
    (norm_mannIter_const_sub_le hC hT hq ⟨ha.1.le, ha.2⟩ hp hu₀)

/-- Single-step error bound for the Ishikawa intermediate predictor `ishikawaMid`. -/
theorem norm_ishikawaMid_sub_le {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖ishikawaMid α β T u₀ n - p‖ ≤
      (1 - β n * (1 - (q : ℝ))) * ‖ishikawaIter α β T u₀ n - p‖ := by
  rw [ishikawaMid_eq_krasnoselskiiAvg]
  exact norm_krasnoselskiiAvg_sub_fixedPt_le hq (hβ n) hp
    (ishikawaIter_mem hC hT hα hβ hu₀ n)

/-- Single-step error bound
$\|u_{n+1} - p\| \le (1 - \alpha_n (1 - q (1 - \beta_n (1 - q)))) \|u_n - p\|$ for Ishikawa
iteration on a convex $T$-invariant set $C$. -/
theorem norm_ishikawaIter_succ_sub_le {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖ishikawaIter α β T u₀ (n + 1) - p‖ ≤
      (1 - α n * (1 - (q : ℝ) * (1 - β n * (1 - (q : ℝ))))) *
        ‖ishikawaIter α β T u₀ n - p‖ := by
  have hvC : ishikawaMid α β T u₀ n ∈ C := ishikawaMid_mem hC hT hα hβ hu₀ n
  have hLip : ‖T (ishikawaMid α β T u₀ n) - p‖ ≤ (q : ℝ) * ‖ishikawaMid α β T u₀ n - p‖ := by
    simpa only [dist_eq_norm, hp.2.eq] using hq.dist_le_mul _ hvC p hp.1
  have hTv : ‖T (ishikawaMid α β T u₀ n) - p‖ ≤
      ((q : ℝ) * (1 - β n * (1 - (q : ℝ)))) * ‖ishikawaIter α β T u₀ n - p‖ :=
    hLip.trans ((mul_le_mul_of_nonneg_left
      (norm_ishikawaMid_sub_le hC hT hq hα hβ hp hu₀ n) q.coe_nonneg).trans_eq (by ring))
  exact norm_affine_combo_sub_fixedPt_le (hα n) hTv

/-- Single-step error bound
$\|u_{n+1} - p\| \le q (1 - \lambda (1 - q)) \|u_n - p\|$ for Hybrid Picard--Krasnoselskii
iteration with $\lambda \in [0, 1]$ on a convex $T$-invariant set $C$. -/
theorem norm_hybridPicardKrasnoselskiiIter_succ_sub_le {C : Set E} (hC : Convex ℝ C)
    {T : E → E} (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖hybridPicardKrasnoselskiiIter lam T u₀ (n + 1) - p‖ ≤
      ((q : ℝ) * (1 - lam * (1 - (q : ℝ)))) *
        ‖hybridPicardKrasnoselskiiIter lam T u₀ n - p‖ := by
  have huC : hybridPicardKrasnoselskiiIter lam T u₀ n ∈ C :=
    hybridPicardKrasnoselskiiIter_mem hC hT hlam hu₀ n
  have hvC : hybridPicardKrasnoselskiiMid lam T u₀ n ∈ C :=
    hybridPicardKrasnoselskiiMid_mem hC hT hlam hu₀ n
  have hTv : ‖T (hybridPicardKrasnoselskiiMid lam T u₀ n) - T p‖ ≤
      (q : ℝ) * ‖hybridPicardKrasnoselskiiMid lam T u₀ n - p‖ := by
    simpa only [dist_eq_norm] using hq.dist_le_mul _ hvC p hp.1
  have hmid : ‖hybridPicardKrasnoselskiiMid lam T u₀ n - p‖ ≤
      (1 - lam * (1 - (q : ℝ))) * ‖hybridPicardKrasnoselskiiIter lam T u₀ n - p‖ := by
    rw [hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg]
    exact norm_krasnoselskiiAvg_sub_fixedPt_le hq hlam hp huC
  calc ‖hybridPicardKrasnoselskiiIter lam T u₀ (n + 1) - p‖
      = ‖T (hybridPicardKrasnoselskiiMid lam T u₀ n) - T p‖ := by
        rw [hybridPicardKrasnoselskiiIter_succ_eq_mid, hp.2.eq]
    _ ≤ (q : ℝ) * ‖hybridPicardKrasnoselskiiMid lam T u₀ n - p‖ := hTv
    _ ≤ (q : ℝ) *
          ((1 - lam * (1 - (q : ℝ))) * ‖hybridPicardKrasnoselskiiIter lam T u₀ n - p‖) :=
        mul_le_mul_of_nonneg_left hmid q.coe_nonneg
    _ = ((q : ℝ) * (1 - lam * (1 - (q : ℝ)))) *
          ‖hybridPicardKrasnoselskiiIter lam T u₀ n - p‖ := by ring

/-- Geometric error bound $\|u_n - p\| \le \bigl(q (1 - \lambda (1 - q))\bigr)^n \|u_0 - p\|$
for Hybrid Picard--Krasnoselskii iteration with $\lambda \in [0, 1]$ on a convex $T$-invariant
set $C$. -/
theorem norm_hybridPicardKrasnoselskiiIter_sub_le {C : Set E} (hC : Convex ℝ C)
    {T : E → E} (hT : Set.MapsTo T C C) {q : ℝ≥0} (hq : LipschitzOnWith q T C)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) (n : ℕ) :
    ‖hybridPicardKrasnoselskiiIter lam T u₀ n - p‖ ≤
      ((q : ℝ) * (1 - lam * (1 - (q : ℝ)))) ^ n * ‖u₀ - p‖ :=
  norm_sub_le_pow_of_step (hybridPicardKrasnoselskiiIter lam T u₀) p
    (mul_nonneg q.coe_nonneg (by nlinarith [hlam.1, hlam.2, q.coe_nonneg]))
    (norm_hybridPicardKrasnoselskiiIter_succ_sub_le hC hT hq hlam hp hu₀) n

/-- Convergence of Hybrid Picard--Krasnoselskii iteration with $\lambda \in [0, 1]$ to
$p \in C \cap \mathrm{Fix}(T)$ when $q < 1$ and $u_0 \in C$. -/
theorem tendsto_hybridPicardKrasnoselskiiIter_of_lipschitzOnWith
    {C : Set E} (hC : Convex ℝ C) {T : E → E} (hT : Set.MapsTo T C C)
    {q : ℝ≥0} (hq : LipschitzOnWith q T C) (hq1 : (q : ℝ) < 1)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) :
    Filter.Tendsto (hybridPicardKrasnoselskiiIter lam T u₀) Filter.atTop (nhds p) := by
  have hr0 : 0 ≤ (q : ℝ) * (1 - lam * (1 - (q : ℝ))) :=
    mul_nonneg q.coe_nonneg (by nlinarith [hlam.1, hlam.2, q.coe_nonneg])
  have hr1 : (q : ℝ) * (1 - lam * (1 - (q : ℝ))) < 1 :=
    (mul_le_of_le_one_right q.coe_nonneg
      (sub_le_self 1 (mul_nonneg hlam.1 (sub_nonneg.mpr hq1.le)))).trans_lt hq1
  exact tendsto_of_norm_sub_le_pow (hybridPicardKrasnoselskiiIter lam T u₀) p hr0 hr1
    (norm_hybridPicardKrasnoselskiiIter_sub_le hC hT hq hlam hp hu₀)

/-- Strict rate dominance of the Hybrid Picard--Krasnoselskii contraction factor
$q (1 - \lambda (1 - q))$ over the Picard factor $q$, the Mann/Krasnoselskii factor
$1 - \lambda (1 - q)$, and the Ishikawa factor $1 - \lambda (1 - q^2)$ whenever
$q, \lambda \in (0, 1)$. -/
theorem hybrid_contraction_factor_lt {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    q * (1 - lam * (1 - q)) <
      min q (min (1 - lam * (1 - q)) (1 - lam * (1 - q ^ 2))) := by
  have h1 : q * (1 - lam * (1 - q)) < q := by
    nlinarith [mul_pos (mul_pos hq0 hlam0) (sub_pos.mpr hq1)]
  have h2 : q * (1 - lam * (1 - q)) < 1 - lam * (1 - q) := by
    have hpos : 0 < 1 - lam * (1 - q) := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr hq1) hpos]
  have h3 : q * (1 - lam * (1 - q)) < 1 - lam * (1 - q ^ 2) := by
    have hdiff : (1 - lam * (1 - q ^ 2)) - q * (1 - lam * (1 - q)) = (1 - lam) * (1 - q) := by
      ring
    linarith [mul_pos (sub_pos.mpr hlam1) (sub_pos.mpr hq1)]
  exact lt_min h1 (lt_min h2 h3)

/-- For $q, \lambda \in (0, 1)$ and every $n \ge 0$, the $(n+1)$-th power of the Hybrid
Picard--Krasnoselskii contraction factor is strictly smaller than the $(n+1)$-th power of the
minimum of the Picard, Mann, and Ishikawa factors. -/
theorem pow_hybrid_contraction_factor_lt {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    (q * (1 - lam * (1 - q))) ^ (n + 1) <
      (min q (min (1 - lam * (1 - q)) (1 - lam * (1 - q ^ 2)))) ^ (n + 1) := by
  have hr0 : 0 ≤ q * (1 - lam * (1 - q)) := mul_nonneg hq0.le (by nlinarith)
  exact pow_lt_pow_left₀ (hybrid_contraction_factor_lt hq0 hq1 hlam0 hlam1) hr0 (Nat.succ_ne_zero n)

end ContractionRates

section Examples

/-- The quadratic map $T(x) = \frac{x^2 + 1}{4}$ maps $[0, 1] \subseteq \mathbb{R}$ into
itself. -/
theorem mapsTo_quadContraction_Icc :
    Set.MapsTo (fun x : ℝ ↦ (x ^ 2 + 1) / 4) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  exact ⟨by linarith, by linarith⟩

/-- The quadratic map $T(x) = \frac{x^2 + 1}{4}$ is a $\frac{1}{2}$-Lipschitz contraction on
$[0, 1] \subseteq \mathbb{R}$. -/
theorem lipschitzOnWith_quadContraction_Icc :
    LipschitzOnWith (1 / 2) (fun x : ℝ ↦ (x ^ 2 + 1) / 4) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hdiff : (x ^ 2 + 1) / 4 - (y ^ 2 + 1) / 4 = ((x + y) / 4) * (x - y) := by ring
  have habs : |(x + y) / 4| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsum : |x + y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    linarith
  rw [hdiff, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using habs) (abs_nonneg (x - y))

/-- The point $2 - \sqrt{3}$ belongs to $[0, 1] \cap \mathrm{Fix}(T)$ for
$T(x) = \frac{x^2 + 1}{4}$. -/
theorem fixedPoint_mem_fixedPointsOn_quadContraction_Icc :
    2 - Real.sqrt 3 ∈ fixedPointsOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ (x ^ 2 + 1) / 4) := by
  have hsqrt_ge : 1 ≤ Real.sqrt 3 := by simp
  have hsqrt_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change ((2 - Real.sqrt 3) ^ 2 + 1) / 4 = 2 - Real.sqrt 3
  ring_nf
  rw [hsq]
  ring

/-- The quadratic contraction $T(x) = \frac{x^2 + 1}{4}$ is genuinely nonlinear (not affine) on
$[0, 1]$. -/
theorem not_affine_quadContraction_Icc :
    (fun x : ℝ ↦ (x ^ 2 + 1) / 4) ((1 - (1 / 2 : ℝ)) • 0 + (1 / 2 : ℝ) • 1) ≠
      (1 - (1 / 2 : ℝ)) • (fun x : ℝ ↦ (x ^ 2 + 1) / 4) 0 +
        (1 / 2 : ℝ) • (fun x : ℝ ↦ (x ^ 2 + 1) / 4) 1 := by
  norm_num

/-- For any $\lambda \in [0, 1]$ and $u_0 \in [0, 1]$, the Hybrid Picard--Krasnoselskii
iteration of $T(x) = \frac{x^2 + 1}{4}$ converges to $2 - \sqrt{3}$. -/
theorem tendsto_hybridPicardKrasnoselskiiIter_quadContraction_Icc
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (hybridPicardKrasnoselskiiIter lam (fun x : ℝ ↦ (x ^ 2 + 1) / 4) u₀)
      Filter.atTop (nhds (2 - Real.sqrt 3)) :=
  tendsto_hybridPicardKrasnoselskiiIter_of_lipschitzOnWith
    (convex_Icc 0 1) mapsTo_quadContraction_Icc lipschitzOnWith_quadContraction_Icc
    (by norm_num) hlam fixedPoint_mem_fixedPointsOn_quadContraction_Icc hu₀

/-- The affine map $T(x) = \frac{1}{2} x + \frac{1}{2}$ preserves all affine combinations on
$\mathbb{R}$. -/
theorem affineContraction_affine :
    ∀ x y (t : ℝ),
      (fun z : ℝ ↦ z / 2 + 1 / 2) ((1 - t) • x + t • y) =
        (1 - t) • (fun z : ℝ ↦ z / 2 + 1 / 2) x + t • (fun z : ℝ ↦ z / 2 + 1 / 2) y := by
  intro x y t
  simp only [smul_eq_mul]
  ring

/-- The affine map $T(x) = \frac{1}{2} x + \frac{1}{2}$ maps $[0, 2] \subseteq \mathbb{R}$ into
itself. -/
theorem mapsTo_affineContraction_Icc :
    Set.MapsTo (fun x : ℝ ↦ x / 2 + 1 / 2) (Set.Icc 0 2) (Set.Icc 0 2) :=
  fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The affine map $T(x) = \frac{1}{2} x + \frac{1}{2}$ is $\frac{1}{2}$-Lipschitz on
$[0, 2] \subseteq \mathbb{R}$. -/
theorem lipschitzOnWith_affineContraction_Icc :
    LipschitzOnWith (1 / 2) (fun x : ℝ ↦ x / 2 + 1 / 2) (Set.Icc 0 2) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hdiff : (x / 2 + 1 / 2) - (y / 2 + 1 / 2) = (1 / 2 : ℝ) * (x - y) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- The point $1$ belongs to $[0, 2] \cap \mathrm{Fix}(T)$ for
$T(x) = \frac{1}{2} x + \frac{1}{2}$. -/
theorem fixedPoint_mem_fixedPointsOn_affineContraction_Icc :
    (1 : ℝ) ∈ fixedPointsOn (Set.Icc (0 : ℝ) 2) (fun x : ℝ ↦ x / 2 + 1 / 2) :=
  ⟨⟨by norm_num, by norm_num⟩, by simp [Function.IsFixedPt]; norm_num⟩

/-- Closed-form error evolution for the Hybrid Picard--Krasnoselskii iteration on the affine
contraction $T(x) = \frac{1}{2} x + \frac{1}{2}$:
$u_n - 1 = \bigl(\frac{1}{2}(1 - \frac{\lambda}{2})\bigr)^n (u_0 - 1)$. -/
theorem hybridPicardKrasnoselskiiIter_affineContraction_sub_one
    (lam u₀ : ℝ) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam (fun x : ℝ ↦ x / 2 + 1 / 2) u₀ n - 1 =
      ((1 / 2 : ℝ) * (1 - lam / 2)) ^ n * (u₀ - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [hybridPicardKrasnoselskiiIter_succ_affine affineContraction_affine]
    simp only [smul_eq_mul]
    linear_combination (1 / 2 : ℝ) * (1 - lam / 2) * ih

/-- For any $\lambda \in [0, 1]$ and $u_0 \in [0, 2]$, the Hybrid Picard--Krasnoselskii
iteration of $T(x) = \frac{1}{2} x + \frac{1}{2}$ converges to $1$. -/
theorem tendsto_hybridPicardKrasnoselskiiIter_affineContraction_Icc
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 2) :
    Filter.Tendsto
      (hybridPicardKrasnoselskiiIter lam (fun x : ℝ ↦ x / 2 + 1 / 2) u₀)
      Filter.atTop (nhds 1) :=
  tendsto_hybridPicardKrasnoselskiiIter_of_lipschitzOnWith
    (convex_Icc 0 2) mapsTo_affineContraction_Icc lipschitzOnWith_affineContraction_Icc
    (by norm_num) hlam fixedPoint_mem_fixedPointsOn_affineContraction_Icc hu₀

end Examples
