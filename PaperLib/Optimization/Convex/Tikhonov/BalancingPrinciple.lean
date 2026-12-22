module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Nonsmooth Tikhonov Regularization and the Balancing Principle

General variational theory of (possibly nonsmooth and nonconvex) Tikhonov regularization
`J_λ(z) = Φ(z) + λ Ψ(z)` over an arbitrary feasible set `S : Set α`, together with the Balancing
Principle `γ λ* Ψ(z*) = Φ(z*)` and fixed-point monotone convergence theory of Ito, Jin, and
Takeuchi (*SIAM J. Sci. Comput.* **33**(3), 2011, 1415–1438):

1. **Tikhonov functional, value function, concavity, and two-point monotonicity**:
   `PaperLib.Optimization.tikhonovObj`, optimal value function `PaperLib.Optimization.tikhonovVal`,
   lower boundedness, attainment at `IsMinOn` minimizers, concave supergradient inequalities,
   monotonicity and concavity on `Set.Ici 0`, unconditional two-point antitonicity of the penalty
   (`PaperLib.Optimization.penalty_le_of_isMinOn_lt`) and monotonicity of the fidelity
   (`PaperLib.Optimization.fidelity_le_of_isMinOn_lt`), zero-level barrier positivity
   (`PaperLib.Optimization.penalty_pos_of_isMinOn_of_lt_zero_level`), and feasible reference-point
   bounds.
2. **Balancing Principle and Ito–Jin–Takeuchi monotone convergence**:
   `PaperLib.Optimization.balancingRatio`, `PaperLib.Optimization.IsBalancingSol`, optimal value
   decomposition, order-preserving property of `balancingRatio` across arbitrary minimizer
   selections (`PaperLib.Optimization.balancingRatio_le_of_isMinOn_lt`), selector-induced
   fixed-point step map `PaperLib.Optimization.balancingStepMap`, parameter sequence
   `PaperLib.Optimization.balancingStepSeq`, relational trajectory
   `PaperLib.Optimization.IsBalancingIterSeq`, trapping interval forward invariance and
   monotone/antitone convergence, compact-sublevel cluster-point optimality
   (`PaperLib.Optimization.exists_isBalancingSol_of_tendsto_isBalancingIterSeq`), Weierstrass
   Tikhonov subproblem attainment (`PaperLib.Optimization.exists_isMinOn_tikhonovObj`), and the
   Ito–Jin–Takeuchi existence and unique-parameter global monotone convergence theorems
   (`PaperLib.Optimization.exists_isBalancingSol_on_Icc`,
   `PaperLib.Optimization.existsUnique_isBalancingSol_param_and_tendsto`).
3. **Closed-form one-dimensional characterization and sharpness counterexamples**:
   closed-form characterization (`PaperLib.Optimization.quadLasso_closed_form_characterization`),
   degenerate zero-penalty collapse for `lam ≥ 2`
   (`PaperLib.Optimization.quadLasso_zero_collapse_counterexample`), and repelling fixed-point
   escape on `[1, 3 / 2]` for `η = 1 / 12` when trapping bounds are omitted
   (`PaperLib.Optimization.quadLasso_untrapped_escape_counterexample`).

## Main definitions

- `PaperLib.Optimization.tikhonovObj`, `PaperLib.Optimization.tikhonovVal`.
- `PaperLib.Optimization.balancingRatio`, `PaperLib.Optimization.IsBalancingSol`.
- `PaperLib.Optimization.balancingStepMap`, `PaperLib.Optimization.balancingStepSeq`,
  `PaperLib.Optimization.IsBalancingIterSeq`.

## Main results

- `PaperLib.Optimization.bddBelow_image_tikhonovObj`, `PaperLib.Optimization.tikhonovVal_nonneg`,
  `PaperLib.Optimization.tikhonovVal_le_apply`,
  `PaperLib.Optimization.tikhonovVal_eq_of_isMinOn`,
  `PaperLib.Optimization.tikhonovVal_le_add_mul_sub`,
  `PaperLib.Optimization.tikhonovVal_le_tikhonovVal_add_mul_sub`,
  `PaperLib.Optimization.monotoneOn_tikhonovVal`, `PaperLib.Optimization.concaveOn_tikhonovVal`.
- `PaperLib.Optimization.penalty_le_of_isMinOn_lt`,
  `PaperLib.Optimization.fidelity_le_of_isMinOn_lt`,
  `PaperLib.Optimization.penalty_pos_of_isMinOn_of_lt_zero_level`,
  `PaperLib.Optimization.fidelity_le_of_isMinOn`,
  `PaperLib.Optimization.penalty_le_add_div_of_isMinOn`.
- `PaperLib.Optimization.isBalancingSol_iff_eq_balancingRatio`,
  `PaperLib.Optimization.IsBalancingSol.tikhonovVal_eq_one_add_mul`,
  `PaperLib.Optimization.IsBalancingSol.tikhonovVal_eq_one_add_inv_mul`,
  `PaperLib.Optimization.IsBalancingSol.param_nonneg`,
  `PaperLib.Optimization.IsBalancingSol.param_pos`,
  `PaperLib.Optimization.balancingRatio_le_of_isMinOn_lt`.
- `PaperLib.Optimization.monotoneOn_balancingStepMap`,
  `PaperLib.Optimization.balancingStepSeq_mem_Icc`,
  `PaperLib.Optimization.isBalancingIterSeq_balancingStepSeq`,
  `PaperLib.Optimization.monotone_balancingStepSeq_of_le`,
  `PaperLib.Optimization.antitone_balancingStepSeq_of_le`,
  `PaperLib.Optimization.monotone_or_antitone_balancingStepSeq`,
  `PaperLib.Optimization.exists_tendsto_balancingStepSeq`.
- `PaperLib.Optimization.isBalancingSol_of_mapClusterPt`,
  `PaperLib.Optimization.exists_isBalancingSol_of_tendsto_isBalancingIterSeq`,
  `PaperLib.Optimization.exists_isMinOn_tikhonovObj`,
  `PaperLib.Optimization.exists_isBalancingSol_on_Icc`,
  `PaperLib.Optimization.existsUnique_isBalancingSol_param_and_tendsto`.
- `PaperLib.Optimization.quadLasso_closed_form_characterization`,
  `PaperLib.Optimization.quadLasso_zero_collapse_counterexample`,
  `PaperLib.Optimization.quadLasso_untrapped_escape_counterexample`.

## References

- K. Ito, B. Jin, and T. Takeuchi, *SIAM J. Sci. Comput.* **33**(3) (2011), 1415–1438.
- H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Springer, 1996,
  DOI `10.1007/978-94-009-1740-8`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
- P. Mathé and S. V. Pereverzev, *Geometry of linear ill-posed problems in variable Hilbert
  scales*, *Inverse Problems* **19** (2003), 789–803, DOI `10.1088/0266-5611/19/3/319`.
- E. De Vito, S. Pereverzyev, and L. Rosasco, *Adaptive Kernel Methods Using the Balancing
  Principle*, *Foundations of Computational Mathematics* **10** (2010), 455–479,
  DOI `10.1007/s10208-010-9064-2`.
* Germana Landi, Giovanni V. Spinelli, Fabiana Zama, Delia Chillura Martino, Pellegrino Conte,
  et al., *An automatic L1-based regularization method for the analysis of FFC dispersion
  profiles with quadrupolar peaks*, arXiv:2208.04413 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Tikhonov Functional, Value Function, Concavity, and Two-Point Monotonicity -/

section TikhonovValue

variable {α : Type*}

/-- General (possibly nonsmooth) Tikhonov functional `J_λ(z) = Φ(z) + λ Ψ(z)` pairing a data
fidelity functional `Φ : α → ℝ` and a regularization penalty `Ψ : α → ℝ` with scalar parameter
`lam : ℝ`. -/
def tikhonovObj (Φ Ψ : α → ℝ) (lam : ℝ) (z : α) : ℝ :=
  Φ z + lam * Ψ z

lemma tikhonovObj_def (Φ Ψ : α → ℝ) (lam : ℝ) :
    tikhonovObj Φ Ψ lam = fun z ↦ Φ z + lam * Ψ z := by
  rfl

@[grind =]
lemma tikhonovObj_apply (Φ Ψ : α → ℝ) (lam : ℝ) (z : α) :
    tikhonovObj Φ Ψ lam z = Φ z + lam * Ψ z := by
  rfl

/-- Optimal Tikhonov value function `F(λ) = inf_{z ∈ S} (Φ(z) + λ Ψ(z))` over a feasible set
`S : Set α`, defined as `sInf (tikhonovObj Φ Ψ lam '' S)`. -/
noncomputable def tikhonovVal (Φ Ψ : α → ℝ) (S : Set α) (lam : ℝ) : ℝ :=
  sInf (tikhonovObj Φ Ψ lam '' S)

lemma tikhonovVal_def (Φ Ψ : α → ℝ) (S : Set α) (lam : ℝ) :
    tikhonovVal Φ Ψ S lam = sInf (tikhonovObj Φ Ψ lam '' S) := by
  rfl

/-- When `Φ` and `Ψ` are nonnegative on `S` and `0 ≤ lam`, the image `tikhonovObj Φ Ψ lam '' S`
is bounded below by `0`. -/
theorem bddBelow_image_tikhonovObj {Φ Ψ : α → ℝ} {S : Set α} {lam : ℝ}
    (hS : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z) (hlam : 0 ≤ lam) :
    BddBelow (tikhonovObj Φ Ψ lam '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hΦ, hΨ⟩ := hS z hz
  simp only [tikhonovObj_apply]
  positivity

/-- Nonnegativity of `tikhonovVal Φ Ψ S lam` when `S` is nonempty, `Φ, Ψ ≥ 0` on `S`, and
`0 ≤ lam`. -/
theorem tikhonovVal_nonneg {Φ Ψ : α → ℝ} {S : Set α} {lam : ℝ}
    (hS_ne : S.Nonempty) (hS : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z) (hlam : 0 ≤ lam) :
    0 ≤ tikhonovVal Φ Ψ S lam := by
  rw [tikhonovVal_def]
  refine le_csInf (hS_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hΦ, hΨ⟩ := hS z hz
  simp only [tikhonovObj_apply]
  positivity

/-- Upper bound `tikhonovVal Φ Ψ S lam ≤ tikhonovObj Φ Ψ lam z` for any feasible `z ∈ S` whenever
`tikhonovObj Φ Ψ lam '' S` is bounded below. -/
theorem tikhonovVal_le_apply {Φ Ψ : α → ℝ} {S : Set α} {lam : ℝ} {z : α}
    (hz : z ∈ S) (hbdd : BddBelow (tikhonovObj Φ Ψ lam '' S)) :
    tikhonovVal Φ Ψ S lam ≤ tikhonovObj Φ Ψ lam z :=
  csInf_le hbdd ⟨z, hz, rfl⟩

/-- If `z ∈ S` minimizes `tikhonovObj Φ Ψ lam` on `S`, then the optimal value `tikhonovVal`
equals `tikhonovObj Φ Ψ lam z`. -/
theorem tikhonovVal_eq_of_isMinOn {Φ Ψ : α → ℝ} {S : Set α} {lam : ℝ} {z : α}
    (hz : z ∈ S) (hmin : IsMinOn (tikhonovObj Φ Ψ lam) S z) :
    tikhonovVal Φ Ψ S lam = tikhonovObj Φ Ψ lam z := by
  rw [tikhonovVal_def]
  have hlb : tikhonovObj Φ Ψ lam z ∈ lowerBounds (tikhonovObj Φ Ψ lam '' S) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmin hw
  exact le_antisymm (csInf_le ⟨_, hlb⟩ ⟨z, hz, rfl⟩) (le_csInf ⟨_, z, hz, rfl⟩ hlb)

/-- Affine supergradient upper bound `F(μ) ≤ J_λ(z) + (μ - λ) Ψ(z)` for any feasible `z ∈ S`
when `tikhonovObj Φ Ψ μ '' S` is bounded below. -/
theorem tikhonovVal_le_add_mul_sub {Φ Ψ : α → ℝ} {S : Set α} {lam μ : ℝ} {z : α}
    (hz : z ∈ S) (hbdd : BddBelow (tikhonovObj Φ Ψ μ '' S)) :
    tikhonovVal Φ Ψ S μ ≤ tikhonovObj Φ Ψ lam z + (μ - lam) * Ψ z := by
  have heq : tikhonovObj Φ Ψ lam z + (μ - lam) * Ψ z = tikhonovObj Φ Ψ μ z := by
    simp only [tikhonovObj_apply]
    ring
  rw [heq]
  exact tikhonovVal_le_apply hz hbdd

/-- Concave supergradient inequality `F(μ) ≤ F(λ) + (μ - λ) Ψ(z)` at any minimizer `z ∈ S` of
`tikhonovObj Φ Ψ lam` on `S`, showing that `Ψ(z)` is a concave supergradient of `tikhonovVal` at
`lam`. -/
theorem tikhonovVal_le_tikhonovVal_add_mul_sub {Φ Ψ : α → ℝ} {S : Set α} {lam μ : ℝ} {z : α}
    (hz : z ∈ S) (hmin : IsMinOn (tikhonovObj Φ Ψ lam) S z)
    (hbdd : BddBelow (tikhonovObj Φ Ψ μ '' S)) :
    tikhonovVal Φ Ψ S μ ≤ tikhonovVal Φ Ψ S lam + (μ - lam) * Ψ z := by
  rw [tikhonovVal_eq_of_isMinOn hz hmin]
  exact tikhonovVal_le_add_mul_sub hz hbdd

/-- Monotonicity of the Tikhonov value function `tikhonovVal Φ Ψ S` on `Set.Ici 0` when `S` is
nonempty and `Φ, Ψ ≥ 0` on `S`. -/
theorem monotoneOn_tikhonovVal {Φ Ψ : α → ℝ} {S : Set α}
    (hS_ne : S.Nonempty) (hS : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z) :
    MonotoneOn (tikhonovVal Φ Ψ S) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hle
  rw [tikhonovVal_def]
  refine le_csInf (hS_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hbdd₁ : BddBelow (tikhonovObj Φ Ψ lam₁ '' S) := bddBelow_image_tikhonovObj hS hlam₁
  have hΨ : 0 ≤ Ψ z := (hS z hz).2
  calc
    tikhonovVal Φ Ψ S lam₁ ≤ tikhonovObj Φ Ψ lam₁ z := tikhonovVal_le_apply hz hbdd₁
    _ = Φ z + lam₁ * Ψ z := rfl
    _ ≤ Φ z + lam₂ * Ψ z := by nlinarith

/-- Concavity of the Tikhonov value function `tikhonovVal Φ Ψ S` on `Set.Ici 0` as a pointwise
infimum of affine functions when `S` is nonempty and `Φ, Ψ ≥ 0` on `S`. -/
theorem concaveOn_tikhonovVal {Φ Ψ : α → ℝ} {S : Set α}
    (hS_ne : S.Nonempty) (hS : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z) :
    ConcaveOn ℝ (Set.Ici 0) (tikhonovVal Φ Ψ S) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab
  simp only [smul_eq_mul]
  rw [tikhonovVal_def]
  refine le_csInf (hS_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h₁ : tikhonovVal Φ Ψ S lam₁ ≤ Φ z + lam₁ * Ψ z :=
    tikhonovVal_le_apply hz (bddBelow_image_tikhonovObj hS hlam₁)
  have h₂ : tikhonovVal Φ Ψ S lam₂ ≤ Φ z + lam₂ * Ψ z :=
    tikhonovVal_le_apply hz (bddBelow_image_tikhonovObj hS hlam₂)
  calc
    a * tikhonovVal Φ Ψ S lam₁ + b * tikhonovVal Φ Ψ S lam₂
      ≤ a * (Φ z + lam₁ * Ψ z) + b * (Φ z + lam₂ * Ψ z) := by nlinarith
    _ = (a + b) * Φ z + (a * lam₁ + b * lam₂) * Ψ z := by ring
    _ = Φ z + (a * lam₁ + b * lam₂) * Ψ z := by rw [hab, one_mul]
    _ = tikhonovObj Φ Ψ (a * lam₁ + b * lam₂) z := rfl

/-- Two-point penalty antitonicity: for `lam₁ < lam₂`, any minimizer `z₁ ∈ S` of `J_{lam₁}` and
any minimizer `z₂ ∈ S` of `J_{lam₂}` satisfy `Ψ z₂ ≤ Ψ z₁`. -/
theorem penalty_le_of_isMinOn_lt {Φ Ψ : α → ℝ} {S : Set α} {lam₁ lam₂ : ℝ} {z₁ z₂ : α}
    (hlt : lam₁ < lam₂) (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hmin₁ : IsMinOn (tikhonovObj Φ Ψ lam₁) S z₁)
    (hmin₂ : IsMinOn (tikhonovObj Φ Ψ lam₂) S z₂) :
    Ψ z₂ ≤ Ψ z₁ := by
  have h₁ : Φ z₁ + lam₁ * Ψ z₁ ≤ Φ z₂ + lam₁ * Ψ z₂ := hmin₁ hz₂
  have h₂ : Φ z₂ + lam₂ * Ψ z₂ ≤ Φ z₁ + lam₂ * Ψ z₁ := hmin₂ hz₁
  have hprod : (lam₂ - lam₁) * (Ψ z₂ - Ψ z₁) ≤ 0 := by linarith
  have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlt
  nlinarith [hprod, hpos]

/-- Two-point fidelity monotonicity: for `0 ≤ lam₁ < lam₂`, any minimizer `z₁ ∈ S` of `J_{lam₁}`
and any minimizer `z₂ ∈ S` of `J_{lam₂}` satisfy `Φ z₁ ≤ Φ z₂`. -/
theorem fidelity_le_of_isMinOn_lt {Φ Ψ : α → ℝ} {S : Set α} {lam₁ lam₂ : ℝ} {z₁ z₂ : α}
    (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂) (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hmin₁ : IsMinOn (tikhonovObj Φ Ψ lam₁) S z₁)
    (hmin₂ : IsMinOn (tikhonovObj Φ Ψ lam₂) S z₂) :
    Φ z₁ ≤ Φ z₂ := by
  have hΨ : Ψ z₂ ≤ Ψ z₁ := penalty_le_of_isMinOn_lt hlt hz₁ hz₂ hmin₁ hmin₂
  have h₁ : Φ z₁ + lam₁ * Ψ z₁ ≤ Φ z₂ + lam₁ * Ψ z₂ := hmin₁ hz₂
  nlinarith

/-- Zero-level barrier criterion for strictly positive penalty: if `Ψ ≥ 0` on `S`, `Φ ≥ c` on the
zero-penalty locus `{z ∈ S | Ψ z = 0}`, and some `z₀ ∈ S` achieves `tikhonovObj Φ Ψ lam z₀ < c`,
then every minimizer `zStar ∈ S` of `tikhonovObj Φ Ψ lam` on `S` satisfies `0 < Ψ zStar`. -/
theorem penalty_pos_of_isMinOn_of_lt_zero_level {Φ Ψ : α → ℝ} {S : Set α} {lam c : ℝ} {zStar : α}
    (hΨ : ∀ z ∈ S, 0 ≤ Ψ z) (hzStar : zStar ∈ S)
    (hmin : IsMinOn (tikhonovObj Φ Ψ lam) S zStar)
    (hc : ∀ z ∈ S, Ψ z = 0 → c ≤ Φ z)
    (hex : ∃ z₀ ∈ S, tikhonovObj Φ Ψ lam z₀ < c) :
    0 < Ψ zStar := by
  obtain ⟨z₀, hz₀, hlt⟩ := hex
  have hnonneg : 0 ≤ Ψ zStar := hΨ zStar hzStar
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hc_le : c ≤ Φ zStar := hc zStar hzStar hzero.symm
  have hopt : Φ zStar + lam * Ψ zStar ≤ tikhonovObj Φ Ψ lam z₀ := hmin hz₀
  rw [← hzero, mul_zero, add_zero] at hopt
  linarith

/-- Reference-point fidelity bound `Φ zStar ≤ Φ w + lam * Ψ w` for a minimizer `zStar` of
`tikhonovObj Φ Ψ lam` on `S` when `0 ≤ lam` and `0 ≤ Ψ zStar`. -/
theorem fidelity_le_of_isMinOn {Φ Ψ : α → ℝ} {S : Set α} {lam : ℝ} {zStar w : α}
    (hlam : 0 ≤ lam) (hΨ : 0 ≤ Ψ zStar) (hw : w ∈ S)
    (hmin : IsMinOn (tikhonovObj Φ Ψ lam) S zStar) :
    Φ zStar ≤ Φ w + lam * Ψ w := by
  have hopt : Φ zStar + lam * Ψ zStar ≤ Φ w + lam * Ψ w := hmin hw
  nlinarith

/-- Reference-point penalty bound `Ψ zStar ≤ Ψ w + Φ w / lam` for a minimizer `zStar` of
`tikhonovObj Φ Ψ lam` on `S` when `0 < lam` and `0 ≤ Φ zStar`. -/
theorem penalty_le_add_div_of_isMinOn {Φ Ψ : α → ℝ} {S : Set α} {lam : ℝ} {zStar w : α}
    (hlam : 0 < lam) (hΦ : 0 ≤ Φ zStar) (hw : w ∈ S)
    (hmin : IsMinOn (tikhonovObj Φ Ψ lam) S zStar) :
    Ψ zStar ≤ Ψ w + Φ w / lam := by
  have hopt : Φ zStar + lam * Ψ zStar ≤ Φ w + lam * Ψ w := hmin hw
  have hmul : lam * Ψ zStar ≤ lam * (Ψ w + Φ w / lam) := by
    have hdiv : lam * (Φ w / lam) = Φ w := mul_div_cancel₀ (Φ w) hlam.ne'
    linarith
  exact le_of_mul_le_mul_left hmul hlam

end TikhonovValue

/-! ### 2. Balancing Principle and Ito–Jin–Takeuchi Fixed-Point Monotone Convergence -/

section BalancingPrinciple

variable {α : Type*}

/-- Balancing ratio `R_γ(z) = Φ(z) / (γ Ψ(z))` associated with fidelity `Φ`, penalty `Ψ`, and
balancing weight `γ : ℝ`. -/
noncomputable def balancingRatio (Φ Ψ : α → ℝ) (γ : ℝ) (z : α) : ℝ :=
  Φ z / (γ * Ψ z)

lemma balancingRatio_def (Φ Ψ : α → ℝ) (γ : ℝ) (z : α) :
    balancingRatio Φ Ψ γ z = Φ z / (γ * Ψ z) := by
  rfl

/-- Balancing Principle optimality predicate of Ito, Jin, and Takeuchi (2011): `z ∈ S` minimizes
`tikhonovObj Φ Ψ lam` on `S` with strictly positive penalty `0 < Ψ z` and balancing identity
`γ * lam * Ψ z = Φ z`. -/
def IsBalancingSol (Φ Ψ : α → ℝ) (S : Set α) (γ : ℝ) (z : α) (lam : ℝ) : Prop :=
  z ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S z ∧ 0 < Ψ z ∧ γ * lam * Ψ z = Φ z

lemma isBalancingSol_def (Φ Ψ : α → ℝ) (S : Set α) (γ : ℝ) (z : α) (lam : ℝ) :
    IsBalancingSol Φ Ψ S γ z lam =
      (z ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S z ∧ 0 < Ψ z ∧ γ * lam * Ψ z = Φ z) := by
  rfl

@[grind =]
lemma isBalancingSol_iff {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {z : α} {lam : ℝ} :
    IsBalancingSol Φ Ψ S γ z lam ↔
      z ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S z ∧ 0 < Ψ z ∧ γ * lam * Ψ z = Φ z :=
  Iff.rfl

/-- For `0 < γ`, `IsBalancingSol` is equivalent to `z ∈ S`, optimality of `z` for `J_lam` on `S`,
`0 < Ψ z`, and the fixed-point equation `lam = balancingRatio Φ Ψ γ z`. -/
theorem isBalancingSol_iff_eq_balancingRatio {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {z : α} {lam : ℝ}
    (hγ : 0 < γ) :
    IsBalancingSol Φ Ψ S γ z lam ↔
      z ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S z ∧ 0 < Ψ z ∧ lam = balancingRatio Φ Ψ γ z := by
  rw [isBalancingSol_iff, balancingRatio_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hΨ ↦ ?_
  have hden : γ * Ψ z ≠ 0 := (mul_pos hγ hΨ).ne'
  rw [eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- At any Balancing Principle solution `(z, lam)`, the optimal value `tikhonovVal` decomposes as
`(1 + γ) * lam * Ψ z`. -/
theorem IsBalancingSol.tikhonovVal_eq_one_add_mul {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {z : α}
    {lam : ℝ} (h : IsBalancingSol Φ Ψ S γ z lam) :
    tikhonovVal Φ Ψ S lam = (1 + γ) * lam * Ψ z := by
  rcases h with ⟨hz, hmin, _, hbal⟩
  rw [tikhonovVal_eq_of_isMinOn hz hmin, tikhonovObj_apply, ← hbal]
  ring

/-- At any Balancing Principle solution `(z, lam)` with `γ ≠ 0`, the optimal value `tikhonovVal`
decomposes in terms of the fidelity as `(1 + γ⁻¹) * Φ z`. -/
theorem IsBalancingSol.tikhonovVal_eq_one_add_inv_mul {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {z : α}
    {lam : ℝ} (h : IsBalancingSol Φ Ψ S γ z lam) (hγ : γ ≠ 0) :
    tikhonovVal Φ Ψ S lam = (1 + γ⁻¹) * Φ z := by
  have hval := h.tikhonovVal_eq_one_add_mul
  rcases h with ⟨_, _, _, hbal⟩
  rw [hval]
  calc
    (1 + γ) * lam * Ψ z = (1 + γ⁻¹) * (γ * lam * Ψ z) := by field_simp [hγ]; ring
    _ = (1 + γ⁻¹) * Φ z := by rw [hbal]

/-- If `(z, lam)` is a Balancing Principle solution with `0 < γ` and `0 ≤ Φ z`, then `0 ≤ lam`. -/
theorem IsBalancingSol.param_nonneg {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {z : α} {lam : ℝ}
    (h : IsBalancingSol Φ Ψ S γ z lam) (hγ : 0 < γ) (hΦ : 0 ≤ Φ z) :
    0 ≤ lam := by
  rcases h with ⟨_, _, hΨ, hbal⟩
  have hpos : 0 < γ * Ψ z := mul_pos hγ hΨ
  nlinarith

/-- If `(z, lam)` is a Balancing Principle solution with `0 < γ` and `0 < Φ z`, then `0 < lam`. -/
theorem IsBalancingSol.param_pos {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {z : α} {lam : ℝ}
    (h : IsBalancingSol Φ Ψ S γ z lam) (hγ : 0 < γ) (hΦ : 0 < Φ z) :
    0 < lam := by
  rcases h with ⟨_, _, hΨ, hbal⟩
  have hpos : 0 < γ * Ψ z := mul_pos hγ hΨ
  nlinarith

/-- Order-preserving property of `balancingRatio` across minimizers: for `0 < γ` and
`0 ≤ lam₁ < lam₂`, if `z₁, z₂ ∈ S` minimize `J_{lam₁}` and `J_{lam₂}` on `S` with `0 ≤ Φ z₁` and
`0 < Ψ z₂`, then `balancingRatio Φ Ψ γ z₁ ≤ balancingRatio Φ Ψ γ z₂`. -/
theorem balancingRatio_le_of_isMinOn_lt {Φ Ψ : α → ℝ} {S : Set α} {γ lam₁ lam₂ : ℝ} {z₁ z₂ : α}
    (hγ : 0 < γ) (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂) (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hmin₁ : IsMinOn (tikhonovObj Φ Ψ lam₁) S z₁)
    (hmin₂ : IsMinOn (tikhonovObj Φ Ψ lam₂) S z₂)
    (hΦ₁ : 0 ≤ Φ z₁) (hΨ₂ : 0 < Ψ z₂) :
    balancingRatio Φ Ψ γ z₁ ≤ balancingRatio Φ Ψ γ z₂ := by
  rw [balancingRatio_def, balancingRatio_def]
  have hΨ_le : Ψ z₂ ≤ Ψ z₁ := penalty_le_of_isMinOn_lt hlt hz₁ hz₂ hmin₁ hmin₂
  have hΦ_le : Φ z₁ ≤ Φ z₂ := fidelity_le_of_isMinOn_lt hlam₁ hlt hz₁ hz₂ hmin₁ hmin₂
  have hden₂ : 0 < γ * Ψ z₂ := mul_pos hγ hΨ₂
  have hden_le : γ * Ψ z₂ ≤ γ * Ψ z₁ := mul_le_mul_of_nonneg_left hΨ_le hγ.le
  calc
    Φ z₁ / (γ * Ψ z₁) ≤ Φ z₁ / (γ * Ψ z₂) := div_le_div_of_nonneg_left hΦ₁ hden₂ hden_le
    _ ≤ Φ z₂ / (γ * Ψ z₂) := div_le_div_of_nonneg_right hΦ_le hden₂.le

/-- Fixed-point operator `T(λ) = balancingRatio Φ Ψ γ (sel λ)` induced by a minimizer selector
`sel : ℝ → α`. -/
noncomputable def balancingStepMap (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) (lam : ℝ) : ℝ :=
  balancingRatio Φ Ψ γ (sel lam)

lemma balancingStepMap_def (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) :
    balancingStepMap Φ Ψ γ sel = fun lam ↦ balancingRatio Φ Ψ γ (sel lam) := by
  rfl

lemma balancingStepMap_apply (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) (lam : ℝ) :
    balancingStepMap Φ Ψ γ sel lam = balancingRatio Φ Ψ γ (sel lam) := by
  rfl

/-- Parameter sequence `λ_{k+1} = balancingStepMap Φ Ψ γ sel λ_k` of the Ito–Jin–Takeuchi
fixed-point balancing algorithm initialized at `lam₀`. -/
noncomputable def balancingStepSeq (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) (lam₀ : ℝ) : ℕ → ℝ
  | 0 => lam₀
  | k + 1 => balancingStepMap Φ Ψ γ sel (balancingStepSeq Φ Ψ γ sel lam₀ k)

lemma balancingStepSeq_def (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) (lam₀ : ℝ) :
    balancingStepSeq Φ Ψ γ sel lam₀ =
      Nat.rec lam₀ (fun _ prev ↦ balancingStepMap Φ Ψ γ sel prev) := by
  ext k
  induction k with
  | zero => rfl
  | succ n ih => exact congrArg (balancingStepMap Φ Ψ γ sel) ih

@[simp, grind =]
lemma balancingStepSeq_zero (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) (lam₀ : ℝ) :
    balancingStepSeq Φ Ψ γ sel lam₀ 0 = lam₀ := by
  rfl

@[simp, grind =]
lemma balancingStepSeq_succ (Φ Ψ : α → ℝ) (γ : ℝ) (sel : ℝ → α) (lam₀ : ℝ) (k : ℕ) :
    balancingStepSeq Φ Ψ γ sel lam₀ (k + 1) =
      balancingStepMap Φ Ψ γ sel (balancingStepSeq Φ Ψ γ sel lam₀ k) := by
  rfl

/-- Relational predicate characterizing a trajectory `(zSeq, lamSeq)` of the Ito–Jin–Takeuchi
fixed-point balancing algorithm on `S` with weight `γ`. -/
def IsBalancingIterSeq (Φ Ψ : α → ℝ) (S : Set α) (γ : ℝ) (zSeq : ℕ → α) (lamSeq : ℕ → ℝ) :
    Prop :=
  ∀ k, zSeq k ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ (lamSeq k)) S (zSeq k) ∧
    0 < Ψ (zSeq k) ∧ lamSeq (k + 1) = balancingRatio Φ Ψ γ (zSeq k)

lemma isBalancingIterSeq_def (Φ Ψ : α → ℝ) (S : Set α) (γ : ℝ) (zSeq : ℕ → α)
    (lamSeq : ℕ → ℝ) :
    IsBalancingIterSeq Φ Ψ S γ zSeq lamSeq =
      (∀ k, zSeq k ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ (lamSeq k)) S (zSeq k) ∧
        0 < Ψ (zSeq k) ∧ lamSeq (k + 1) = balancingRatio Φ Ψ γ (zSeq k)) := by
  rfl

@[grind =]
lemma isBalancingIterSeq_iff {Φ Ψ : α → ℝ} {S : Set α} {γ : ℝ} {zSeq : ℕ → α}
    {lamSeq : ℕ → ℝ} :
    IsBalancingIterSeq Φ Ψ S γ zSeq lamSeq ↔
      ∀ k, zSeq k ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ (lamSeq k)) S (zSeq k) ∧
        0 < Ψ (zSeq k) ∧ lamSeq (k + 1) = balancingRatio Φ Ψ γ (zSeq k) :=
  Iff.rfl

/-- Monotonicity of `balancingStepMap Φ Ψ γ sel` on `Set.Icc a b` when `0 < γ`, `0 ≤ a`, and `sel`
selects a minimizer in `S` with `0 ≤ Φ` and `0 < Ψ` at every `lam ∈ Set.Icc a b`. -/
theorem monotoneOn_balancingStepMap {Φ Ψ : α → ℝ} {S : Set α} {γ a b : ℝ} {sel : ℝ → α}
    (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam)) :
    MonotoneOn (balancingStepMap Φ Ψ γ sel) (Set.Icc a b) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨hz₁, hmin₁, hΦ₁, _⟩ := hsel lam₁ hlam₁
    obtain ⟨hz₂, hmin₂, _, hΨ₂⟩ := hsel lam₂ hlam₂
    exact balancingRatio_le_of_isMinOn_lt hγ (ha.trans hlam₁.1) hlt hz₁ hz₂ hmin₁ hmin₂ hΦ₁ hΨ₂

/-- Forward invariance of the trapping interval `Set.Icc a b` under `balancingStepSeq` when
`a ≤ balancingStepMap Φ Ψ γ sel a` and `balancingStepMap Φ Ψ γ sel b ≤ b`. -/
theorem balancingStepSeq_mem_Icc {Φ Ψ : α → ℝ} {S : Set α} {γ a b lam₀ : ℝ} {sel : ℝ → α}
    (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam))
    (ha_trap : a ≤ balancingStepMap Φ Ψ γ sel a)
    (hb_trap : balancingStepMap Φ Ψ γ sel b ≤ b)
    (hlam₀ : lam₀ ∈ Set.Icc a b) (k : ℕ) :
    balancingStepSeq Φ Ψ γ sel lam₀ k ∈ Set.Icc a b := by
  have hmono := monotoneOn_balancingStepMap hγ ha hsel
  have hab : a ≤ b := hlam₀.1.trans hlam₀.2
  induction k with
  | zero => exact hlam₀
  | succ n ih =>
    simp only [balancingStepSeq_succ]
    exact ⟨ha_trap.trans (hmono ⟨le_rfl, hab⟩ ih ih.1),
      (hmono ih ⟨hab, le_rfl⟩ ih.2).trans hb_trap⟩

/-- Under the trapping hypotheses on `Set.Icc a b`, `(fun k ↦ sel (lamSeq k), lamSeq)` forms a
valid `IsBalancingIterSeq` trajectory for every `lam₀ ∈ Set.Icc a b`. -/
theorem isBalancingIterSeq_balancingStepSeq {Φ Ψ : α → ℝ} {S : Set α} {γ a b lam₀ : ℝ}
    {sel : ℝ → α} (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam))
    (ha_trap : a ≤ balancingStepMap Φ Ψ γ sel a)
    (hb_trap : balancingStepMap Φ Ψ γ sel b ≤ b)
    (hlam₀ : lam₀ ∈ Set.Icc a b) :
    IsBalancingIterSeq Φ Ψ S γ
      (fun k ↦ sel (balancingStepSeq Φ Ψ γ sel lam₀ k))
      (balancingStepSeq Φ Ψ γ sel lam₀) := by
  intro k
  have hk := balancingStepSeq_mem_Icc hγ ha hsel ha_trap hb_trap hlam₀ k
  obtain ⟨hz, hmin, _, hΨ⟩ := hsel _ hk
  exact ⟨hz, hmin, hΨ, rfl⟩

/-- Under the trapping hypotheses on `Set.Icc a b`, `lam₀ ≤ balancingStepMap Φ Ψ γ sel lam₀`
implies that `balancingStepSeq Φ Ψ γ sel lam₀` is `Monotone`. -/
theorem monotone_balancingStepSeq_of_le {Φ Ψ : α → ℝ} {S : Set α} {γ a b lam₀ : ℝ}
    {sel : ℝ → α} (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam))
    (ha_trap : a ≤ balancingStepMap Φ Ψ γ sel a)
    (hb_trap : balancingStepMap Φ Ψ γ sel b ≤ b)
    (hlam₀ : lam₀ ∈ Set.Icc a b)
    (hstep₀ : lam₀ ≤ balancingStepMap Φ Ψ γ sel lam₀) :
    Monotone (balancingStepSeq Φ Ψ γ sel lam₀) := by
  have hmono := monotoneOn_balancingStepMap hγ ha hsel
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact hstep₀
  | succ n ih =>
    have hn := balancingStepSeq_mem_Icc hγ ha hsel ha_trap hb_trap hlam₀ n
    have hn1 := balancingStepSeq_mem_Icc hγ ha hsel ha_trap hb_trap hlam₀ (n + 1)
    exact hmono hn hn1 ih

/-- Under the trapping hypotheses on `Set.Icc a b`, `balancingStepMap Φ Ψ γ sel lam₀ ≤ lam₀`
implies that `balancingStepSeq Φ Ψ γ sel lam₀` is `Antitone`. -/
theorem antitone_balancingStepSeq_of_le {Φ Ψ : α → ℝ} {S : Set α} {γ a b lam₀ : ℝ}
    {sel : ℝ → α} (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam))
    (ha_trap : a ≤ balancingStepMap Φ Ψ γ sel a)
    (hb_trap : balancingStepMap Φ Ψ γ sel b ≤ b)
    (hlam₀ : lam₀ ∈ Set.Icc a b)
    (hstep₀ : balancingStepMap Φ Ψ γ sel lam₀ ≤ lam₀) :
    Antitone (balancingStepSeq Φ Ψ γ sel lam₀) := by
  have hmono := monotoneOn_balancingStepMap hγ ha hsel
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero => exact hstep₀
  | succ n ih =>
    have hn := balancingStepSeq_mem_Icc hγ ha hsel ha_trap hb_trap hlam₀ n
    have hn1 := balancingStepSeq_mem_Icc hγ ha hsel ha_trap hb_trap hlam₀ (n + 1)
    exact hmono hn1 hn ih

/-- Under the trapping hypotheses on `Set.Icc a b`, `balancingStepSeq Φ Ψ γ sel lam₀` is either
`Monotone` or `Antitone` for every `lam₀ ∈ Set.Icc a b`. -/
theorem monotone_or_antitone_balancingStepSeq {Φ Ψ : α → ℝ} {S : Set α} {γ a b lam₀ : ℝ}
    {sel : ℝ → α} (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam))
    (ha_trap : a ≤ balancingStepMap Φ Ψ γ sel a)
    (hb_trap : balancingStepMap Φ Ψ γ sel b ≤ b)
    (hlam₀ : lam₀ ∈ Set.Icc a b) :
    Monotone (balancingStepSeq Φ Ψ γ sel lam₀) ∨
      Antitone (balancingStepSeq Φ Ψ γ sel lam₀) := by
  rcases le_total lam₀ (balancingStepMap Φ Ψ γ sel lam₀) with hle | hge
  · exact Or.inl (monotone_balancingStepSeq_of_le hγ ha hsel ha_trap hb_trap hlam₀ hle)
  · exact Or.inr (antitone_balancingStepSeq_of_le hγ ha hsel ha_trap hb_trap hlam₀ hge)

/-- Under the trapping hypotheses on `Set.Icc a b`, `balancingStepSeq Φ Ψ γ sel lam₀` converges to
a limit `lamHat ∈ Set.Icc a b` for every `lam₀ ∈ Set.Icc a b`. -/
theorem exists_tendsto_balancingStepSeq {Φ Ψ : α → ℝ} {S : Set α} {γ a b lam₀ : ℝ}
    {sel : ℝ → α} (hγ : 0 < γ) (ha : 0 ≤ a)
    (hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam))
    (ha_trap : a ≤ balancingStepMap Φ Ψ γ sel a)
    (hb_trap : balancingStepMap Φ Ψ γ sel b ≤ b)
    (hlam₀ : lam₀ ∈ Set.Icc a b) :
    ∃ lamHat ∈ Set.Icc a b, Tendsto (balancingStepSeq Φ Ψ γ sel lam₀) atTop (𝓝 lamHat) := by
  set lamSeq := balancingStepSeq Φ Ψ γ sel lam₀
  have hmem : ∀ k, lamSeq k ∈ Set.Icc a b :=
    balancingStepSeq_mem_Icc hγ ha hsel ha_trap hb_trap hlam₀
  rcases monotone_or_antitone_balancingStepSeq hγ ha hsel ha_trap hb_trap hlam₀ with hmon | hant
  · have hbdd : BddAbove (Set.range lamSeq) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hmem k).2
    have htend : Tendsto lamSeq atTop (𝓝 (⨆ k, lamSeq k)) := tendsto_atTop_ciSup hmon hbdd
    exact ⟨⨆ k, lamSeq k, isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall hmem), htend⟩
  · have hbdd : BddBelow (Set.range lamSeq) := by
      refine ⟨a, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hmem k).1
    have htend : Tendsto lamSeq atTop (𝓝 (⨅ k, lamSeq k)) := tendsto_atTop_ciInf hant hbdd
    exact ⟨⨅ k, lamSeq k, isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall hmem), htend⟩

end BalancingPrinciple

/-! ### 3. Compact-Sublevel Cluster-Point Limit and Ito–Jin–Takeuchi Convergence Theorems -/

section TopologicalConvergence

/-- Weierstrass attainment for `tikhonovObj Φ Ψ lam` on `S`: if `S` is nonempty, `Φ` and `Ψ` are
continuous and nonnegative on `S`, every fidelity sublevel `{z ∈ S | Φ z ≤ c}` is compact, and
`0 ≤ lam`, then `tikhonovObj Φ Ψ lam` attains its minimum on `S`. -/
theorem exists_isMinOn_tikhonovObj {α : Type*} [TopologicalSpace α] {Φ Ψ : α → ℝ} {S : Set α}
    {lam : ℝ} (hS_ne : S.Nonempty) (hΦ_cont : ContinuousOn Φ S) (hΨ_cont : ContinuousOn Ψ S)
    (hS_nonneg : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z)
    (hcomp : ∀ c : ℝ, IsCompact {z ∈ S | Φ z ≤ c}) (hlam : 0 ≤ lam) :
    ∃ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lam) S z := by
  obtain ⟨z₀, hz₀⟩ := hS_ne
  let c : ℝ := tikhonovObj Φ Ψ lam z₀
  let K : Set α := {z ∈ S | Φ z ≤ c}
  have hz₀_K : z₀ ∈ K := by
    refine ⟨hz₀, ?_⟩
    have hΨ₀ : 0 ≤ Ψ z₀ := (hS_nonneg z₀ hz₀).2
    dsimp only [c, tikhonovObj]
    nlinarith
  have hK_sub : K ⊆ S := fun _ hz ↦ hz.1
  have hJ_cont : ContinuousOn (tikhonovObj Φ Ψ lam) K :=
    (hΦ_cont.mono hK_sub).add (continuousOn_const.mul (hΨ_cont.mono hK_sub))
  obtain ⟨zStar, hzStar_K, hmin_K⟩ := (hcomp c).exists_isMinOn ⟨z₀, hz₀_K⟩ hJ_cont
  refine ⟨zStar, hzStar_K.1, fun w hw ↦ ?_⟩
  by_cases hw_le : Φ w ≤ c
  · exact hmin_K ⟨hw, hw_le⟩
  · have hw_gt : c < Φ w := not_le.mp hw_le
    have hle₀ : tikhonovObj Φ Ψ lam zStar ≤ c := hmin_K hz₀_K
    have hΨw : 0 ≤ Ψ w := (hS_nonneg w hw).2
    change tikhonovObj Φ Ψ lam zStar ≤ Φ w + lam * Ψ w
    nlinarith [hw_gt, hle₀, hΨw, hlam]

section FirstCountable

variable {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]

/-- Every cluster point `zHat` of a balancing iteration trajectory `(zSeq, lamSeq)` with
`lamSeq → lamHat` belongs to `S` and satisfies `IsBalancingSol Φ Ψ S γ zHat lamHat`, provided `S`
is closed, `Φ` and `Ψ` are continuous on `S`, `0 < γ`, and every minimizer of `J_{lamHat}` on `S`
has `0 < Ψ`. -/
theorem isBalancingSol_of_mapClusterPt {Φ Ψ : α → ℝ} {S : Set α} {γ lamHat : ℝ}
    {zSeq : ℕ → α} {lamSeq : ℕ → ℝ} {zHat : α}
    (hS_closed : IsClosed S) (hΦ_cont : ContinuousOn Φ S) (hΨ_cont : ContinuousOn Ψ S)
    (hγ : 0 < γ) (hiter : IsBalancingIterSeq Φ Ψ S γ zSeq lamSeq)
    (htend : Tendsto lamSeq atTop (𝓝 lamHat))
    (hΨ_pos_hat : ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lamHat) S z → 0 < Ψ z)
    (hclust : MapClusterPt zHat atTop zSeq) :
    IsBalancingSol Φ Ψ S γ zHat lamHat := by
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hclust.tendsto_subseq
  have hz_mem : ∀ n, (zSeq ∘ φ) n ∈ S := fun n ↦ (hiter (φ n)).1
  have hzHat_S : zHat ∈ S := hS_closed.mem_of_tendsto hφ_tend (Eventually.of_forall hz_mem)
  have hφ_within : Tendsto (zSeq ∘ φ) atTop (𝓝[S] zHat) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend (Eventually.of_forall hz_mem)
  have hΦ_tend : Tendsto (fun n ↦ Φ (zSeq (φ n))) atTop (𝓝 (Φ zHat)) :=
    (hΦ_cont zHat hzHat_S).tendsto.comp hφ_within
  have hΨ_tend : Tendsto (fun n ↦ Ψ (zSeq (φ n))) atTop (𝓝 (Ψ zHat)) :=
    (hΨ_cont zHat hzHat_S).tendsto.comp hφ_within
  have hlam_sub : Tendsto (fun n ↦ lamSeq (φ n)) atTop (𝓝 lamHat) :=
    htend.comp hφ_mono.tendsto_atTop
  have hmin_hat : IsMinOn (tikhonovObj Φ Ψ lamHat) S zHat := by
    intro w hw
    have hle_n : ∀ n, Φ (zSeq (φ n)) + lamSeq (φ n) * Ψ (zSeq (φ n)) ≤
        Φ w + lamSeq (φ n) * Ψ w := fun n ↦ (hiter (φ n)).2.1 hw
    have hL : Tendsto (fun n ↦ Φ (zSeq (φ n)) + lamSeq (φ n) * Ψ (zSeq (φ n))) atTop
        (𝓝 (Φ zHat + lamHat * Ψ zHat)) := hΦ_tend.add (hlam_sub.mul hΨ_tend)
    have hR : Tendsto (fun n ↦ Φ w + lamSeq (φ n) * Ψ w) atTop
        (𝓝 (Φ w + lamHat * Ψ w)) := tendsto_const_nhds.add (hlam_sub.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hle_n)
  have hΨ_hat_pos : 0 < Ψ zHat := hΨ_pos_hat zHat hzHat_S hmin_hat
  have hφ_succ_atTop : Tendsto (fun n ↦ φ n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ hn.trans (Nat.le_succ_of_le (hφ_mono.id_le n))⟩
  have hlam_succ : Tendsto (fun n ↦ lamSeq (φ n + 1)) atTop (𝓝 lamHat) :=
    htend.comp hφ_succ_atTop
  have hbal_n : ∀ n, γ * lamSeq (φ n + 1) * Ψ (zSeq (φ n)) = Φ (zSeq (φ n)) := by
    intro n
    obtain ⟨_, _, hΨn, hstepn⟩ := hiter (φ n)
    rw [hstepn, balancingRatio_def]
    have hden : γ * Ψ (zSeq (φ n)) ≠ 0 := (mul_pos hγ hΨn).ne'
    field_simp [hden]
  have hbal_L : Tendsto (fun n ↦ γ * lamSeq (φ n + 1) * Ψ (zSeq (φ n))) atTop
      (𝓝 (γ * lamHat * Ψ zHat)) :=
    (tendsto_const_nhds.mul hlam_succ).mul hΨ_tend
  have hbal_R : Tendsto (fun n ↦ γ * lamSeq (φ n + 1) * Ψ (zSeq (φ n))) atTop (𝓝 (Φ zHat)) :=
    hΦ_tend.congr fun n ↦ (hbal_n n).symm
  exact ⟨hzHat_S, hmin_hat, hΨ_hat_pos, tendsto_nhds_unique hbal_L hbal_R⟩

/-- Compact-sublevel cluster-point limit theorem (Ito, Jin, and Takeuchi 2011): if `S` is closed,
`Φ` and `Ψ` are continuous on `S`, `0 < γ`, every fidelity sublevel `{z ∈ S | Φ z ≤ c}` is compact,
`(zSeq, lamSeq)` is a balancing iteration trajectory with `0 ≤ lamSeq k` and `lamSeq → lamHat`, and
every minimizer of `J_{lamHat}` on `S` satisfies `0 < Ψ`, then `zSeq` admits a cluster point
`zHat ∈ S` and every cluster point of `zSeq` forms a Balancing Principle solution `(zHat, lamHat)`.
-/
theorem exists_isBalancingSol_of_tendsto_isBalancingIterSeq {Φ Ψ : α → ℝ} {S : Set α}
    {γ lamHat : ℝ} {zSeq : ℕ → α} {lamSeq : ℕ → ℝ}
    (hS_closed : IsClosed S) (hΦ_cont : ContinuousOn Φ S) (hΨ_cont : ContinuousOn Ψ S)
    (hγ : 0 < γ) (hcomp : ∀ c : ℝ, IsCompact {z ∈ S | Φ z ≤ c})
    (hiter : IsBalancingIterSeq Φ Ψ S γ zSeq lamSeq)
    (hlam_nonneg : ∀ k, 0 ≤ lamSeq k)
    (htend : Tendsto lamSeq atTop (𝓝 lamHat))
    (hΨ_pos_hat : ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lamHat) S z → 0 < Ψ z) :
    (∃ zHat ∈ S, MapClusterPt zHat atTop zSeq ∧ IsBalancingSol Φ Ψ S γ zHat lamHat) ∧
      ∀ zHat, MapClusterPt zHat atTop zSeq → IsBalancingSol Φ Ψ S γ zHat lamHat := by
  have hall : ∀ zHat, MapClusterPt zHat atTop zSeq → IsBalancingSol Φ Ψ S γ zHat lamHat :=
    fun _ hcl ↦
      isBalancingSol_of_mapClusterPt hS_closed hΦ_cont hΨ_cont hγ hiter htend hΨ_pos_hat hcl
  refine ⟨?_, hall⟩
  let u : ℕ → ℝ := fun k ↦ Φ (zSeq 0) + lamSeq k * Ψ (zSeq 0)
  have hu_tend : Tendsto u atTop (𝓝 (Φ (zSeq 0) + lamHat * Ψ (zSeq 0))) :=
    tendsto_const_nhds.add (htend.mul tendsto_const_nhds)
  have hu_ev : ∀ᶠ k in atTop, u k < Φ (zSeq 0) + lamHat * Ψ (zSeq 0) + 1 :=
    hu_tend.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu_ev
  let B : ℝ :=
    Finset.sup' (insert 0 (Finset.range N)) (Finset.insert_nonempty 0 _) u
  let c : ℝ := max B (Φ (zSeq 0) + lamHat * Ψ (zSeq 0) + 1)
  have hΦ_le_c : ∀ k, zSeq k ∈ {z ∈ S | Φ z ≤ c} := by
    intro k
    obtain ⟨hzk, hmink, hΨk, _⟩ := hiter k
    refine ⟨hzk, ?_⟩
    have hopt : Φ (zSeq k) + lamSeq k * Ψ (zSeq k) ≤ u k := hmink (hiter 0).1
    have hprod_nonneg : 0 ≤ lamSeq k * Ψ (zSeq k) := mul_nonneg (hlam_nonneg k) hΨk.le
    have hΦ_le_u : Φ (zSeq k) ≤ u k := by linarith
    by_cases hk : k < N
    · have hmem_fin : k ∈ insert 0 (Finset.range N) :=
        Finset.mem_insert_of_mem (Finset.mem_range.mpr hk)
      exact hΦ_le_u.trans ((Finset.le_sup' u hmem_fin).trans (le_max_left _ _))
    · exact hΦ_le_u.trans ((hN k (not_lt.mp hk)).le.trans (le_max_right _ _))
  obtain ⟨zHat, hzHat_K, hcl⟩ :=
    (hcomp c).exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
      (Frequently.of_forall hΦ_le_c)
  exact ⟨zHat, hzHat_K.1, hcl, hall zHat hcl⟩

/-- Ito–Jin–Takeuchi Existence Theorem on a trapping interval `Set.Icc a b` (`0 < a ≤ b`): under
continuity and nonnegativity of `Φ, Ψ` on closed nonempty `S`, compact fidelity sublevels, strict
positivity `0 < Ψ` at all minimizers on `[a, b]`, and endpoint trapping `a ≤ R_γ(z)` at `a` and
`R_γ(z) ≤ b` at `b`, there exists `(zStar, lamStar)` with `lamStar ∈ Set.Icc a b` satisfying
`IsBalancingSol Φ Ψ S γ zStar lamStar`. -/
theorem exists_isBalancingSol_on_Icc {Φ Ψ : α → ℝ} {S : Set α} {γ a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hγ : 0 < γ)
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hΦ_cont : ContinuousOn Φ S) (hΨ_cont : ContinuousOn Ψ S)
    (hS_nonneg : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z)
    (hcomp : ∀ c : ℝ, IsCompact {z ∈ S | Φ z ≤ c})
    (hΨ_pos : ∀ lam ∈ Set.Icc a b, ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lam) S z → 0 < Ψ z)
    (ha_trap : ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ a) S z → a ≤ balancingRatio Φ Ψ γ z)
    (hb_trap : ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ b) S z → balancingRatio Φ Ψ γ z ≤ b) :
    ∃ zStar lamStar, lamStar ∈ Set.Icc a b ∧ IsBalancingSol Φ Ψ S γ zStar lamStar := by
  classical
  let sel : ℝ → α := fun lam ↦
    if h : ∃ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lam) S z then h.choose else hS_ne.some
  have hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam) := by
    intro lam hlam
    have hex : ∃ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lam) S z :=
      exists_isMinOn_tikhonovObj hS_ne hΦ_cont hΨ_cont hS_nonneg hcomp (ha.le.trans hlam.1)
    have hdef : sel lam = hex.choose := dite_eq_left hex
    obtain ⟨hzS, hmin⟩ := hex.choose_spec
    rw [hdef]
    exact ⟨hzS, hmin, (hS_nonneg _ hzS).1, hΨ_pos lam hlam _ hzS hmin⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have ha_step : a ≤ balancingStepMap Φ Ψ γ sel a :=
    ha_trap (sel a) (hsel a ha_mem).1 (hsel a ha_mem).2.1
  have hb_step : balancingStepMap Φ Ψ γ sel b ≤ b :=
    hb_trap (sel b) (hsel b hb_mem).1 (hsel b hb_mem).2.1
  obtain ⟨lamStar, hlamStar_mem, htend⟩ :=
    exists_tendsto_balancingStepSeq hγ ha.le hsel ha_step hb_step ha_mem
  have hiter := isBalancingIterSeq_balancingStepSeq hγ ha.le hsel ha_step hb_step ha_mem
  have hnonneg_seq : ∀ k, 0 ≤ balancingStepSeq Φ Ψ γ sel a k := fun k ↦
    ha.le.trans (balancingStepSeq_mem_Icc hγ ha.le hsel ha_step hb_step ha_mem k).1
  obtain ⟨⟨zStar, _, _, hsol⟩, _⟩ :=
    exists_isBalancingSol_of_tendsto_isBalancingIterSeq hS_closed hΦ_cont hΨ_cont hγ hcomp hiter
      hnonneg_seq htend (hΨ_pos lamStar hlamStar_mem)
  exact ⟨zStar, lamStar, hlamStar_mem, hsol⟩

/-- Ito–Jin–Takeuchi Unique-Parameter Global Monotone Convergence Theorem: when `Set.Icc a b`
satisfies the trapping hypotheses and contains at most one Balancing Principle parameter, there
exists a unique `lamStar ∈ Set.Icc a b` admitting a Balancing Principle solution, and for every
minimizer selector `sel` on `Set.Icc a b` and every `lam₀ ∈ Set.Icc a b`, `balancingStepSeq` is
monotone or antitone (specifically `Monotone` when `lam₀ ≤ lamStar` and `Antitone` when
`lamStar ≤ lam₀`) and converges to `lamStar`. -/
theorem existsUnique_isBalancingSol_param_and_tendsto {Φ Ψ : α → ℝ} {S : Set α} {γ a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hγ : 0 < γ)
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hΦ_cont : ContinuousOn Φ S) (hΨ_cont : ContinuousOn Ψ S)
    (hS_nonneg : ∀ z ∈ S, 0 ≤ Φ z ∧ 0 ≤ Ψ z)
    (hcomp : ∀ c : ℝ, IsCompact {z ∈ S | Φ z ≤ c})
    (hΨ_pos : ∀ lam ∈ Set.Icc a b, ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ lam) S z → 0 < Ψ z)
    (ha_trap : ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ a) S z → a ≤ balancingRatio Φ Ψ γ z)
    (hb_trap : ∀ z ∈ S, IsMinOn (tikhonovObj Φ Ψ b) S z → balancingRatio Φ Ψ γ z ≤ b)
    (huniq : ∀ l₁ ∈ Set.Icc a b, ∀ l₂ ∈ Set.Icc a b,
      (∃ z₁, IsBalancingSol Φ Ψ S γ z₁ l₁) → (∃ z₂, IsBalancingSol Φ Ψ S γ z₂ l₂) → l₁ = l₂) :
    ∃! lamStar, lamStar ∈ Set.Icc a b ∧ (∃ zStar, IsBalancingSol Φ Ψ S γ zStar lamStar) ∧
      ∀ (sel : ℝ → α),
        (∀ lam ∈ Set.Icc a b, sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam)) →
        ∀ lam₀ ∈ Set.Icc a b,
          (Monotone (balancingStepSeq Φ Ψ γ sel lam₀) ∨
            Antitone (balancingStepSeq Φ Ψ γ sel lam₀)) ∧
          (lam₀ ≤ lamStar → Monotone (balancingStepSeq Φ Ψ γ sel lam₀)) ∧
          (lamStar ≤ lam₀ → Antitone (balancingStepSeq Φ Ψ γ sel lam₀)) ∧
          Tendsto (balancingStepSeq Φ Ψ γ sel lam₀) atTop (𝓝 lamStar) := by
  obtain ⟨zStar, lamStar, hlamStar_mem, hsolStar⟩ :=
    exists_isBalancingSol_on_Icc ha hab hγ hS_ne hS_closed hΦ_cont hΨ_cont hS_nonneg hcomp
      hΨ_pos ha_trap hb_trap
  refine ⟨lamStar, ⟨hlamStar_mem, ⟨zStar, hsolStar⟩, ?_⟩, fun l hl ↦
    huniq l hl.1 lamStar hlamStar_mem hl.2.1 ⟨zStar, hsolStar⟩⟩
  intro sel hsel_min lam₀ hlam₀
  have hsel : ∀ lam ∈ Set.Icc a b,
      sel lam ∈ S ∧ IsMinOn (tikhonovObj Φ Ψ lam) S (sel lam) ∧
        0 ≤ Φ (sel lam) ∧ 0 < Ψ (sel lam) := by
    intro lam hlam
    obtain ⟨hz, hmin⟩ := hsel_min lam hlam
    exact ⟨hz, hmin, (hS_nonneg _ hz).1, hΨ_pos lam hlam _ hz hmin⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have ha_step : a ≤ balancingStepMap Φ Ψ γ sel a :=
    ha_trap (sel a) (hsel a ha_mem).1 (hsel a ha_mem).2.1
  have hb_step : balancingStepMap Φ Ψ γ sel b ≤ b :=
    hb_trap (sel b) (hsel b hb_mem).1 (hsel b hb_mem).2.1
  have hor := monotone_or_antitone_balancingStepSeq hγ ha.le hsel ha_step hb_step hlam₀
  obtain ⟨lamHat, hlamHat_mem, htend_hat⟩ :=
    exists_tendsto_balancingStepSeq hγ ha.le hsel ha_step hb_step hlam₀
  have hiter := isBalancingIterSeq_balancingStepSeq hγ ha.le hsel ha_step hb_step hlam₀
  have hnonneg_seq : ∀ k, 0 ≤ balancingStepSeq Φ Ψ γ sel lam₀ k := fun k ↦
    ha.le.trans (balancingStepSeq_mem_Icc hγ ha.le hsel ha_step hb_step hlam₀ k).1
  obtain ⟨⟨zHat, _, _, hsolHat⟩, _⟩ :=
    exists_isBalancingSol_of_tendsto_isBalancingIterSeq hS_closed hΦ_cont hΨ_cont hγ hcomp hiter
      hnonneg_seq htend_hat (hΨ_pos lamHat hlamHat_mem)
  have heq : lamHat = lamStar :=
    huniq lamHat hlamHat_mem lamStar hlamStar_mem ⟨zHat, hsolHat⟩ ⟨zStar, hsolStar⟩
  have htend : Tendsto (balancingStepSeq Φ Ψ γ sel lam₀) atTop (𝓝 lamStar) := heq ▸ htend_hat
  refine ⟨hor, ?_, ?_, htend⟩
  · intro hle
    rcases hor with hmon | hant
    · exact hmon
    · have hconst : ∀ k, balancingStepSeq Φ Ψ γ sel lam₀ k = lamStar := by
        intro k
        have hge : lamStar ≤ balancingStepSeq Φ Ψ γ sel lam₀ k :=
          le_of_tendsto htend (eventually_atTop.mpr ⟨k, fun n hn ↦ hant hn⟩)
        have hle_k : balancingStepSeq Φ Ψ γ sel lam₀ k ≤ lam₀ := hant (Nat.zero_le k)
        linarith
      intro m n _
      rw [hconst m, hconst n]
  · intro hge
    rcases hor with hmon | hant
    · have hconst : ∀ k, balancingStepSeq Φ Ψ γ sel lam₀ k = lamStar := by
        intro k
        have hle_k : balancingStepSeq Φ Ψ γ sel lam₀ k ≤ lamStar :=
          ge_of_tendsto htend (eventually_atTop.mpr ⟨k, fun n hn ↦ hmon hn⟩)
        have hge_k : lam₀ ≤ balancingStepSeq Φ Ψ γ sel lam₀ k := hmon (Nat.zero_le k)
        linarith
      intro m n _
      rw [hconst m, hconst n]
    · exact hant

end FirstCountable

end TopologicalConvergence

/-! ### 4. Closed-Form One-Dimensional Witnesses and Sharpness Counterexamples -/

section ConcreteWitnesses

private lemma isCompact_quadLasso_sublevel {η : ℝ} (hη : 0 < η) (c : ℝ) :
    IsCompact {x ∈ Set.Ici (0 : ℝ) | (1 - x) ^ 2 + η * x ^ 2 ≤ c} := by
  by_cases hc : c < 0
  · have hemp : {x ∈ Set.Ici (0 : ℝ) | (1 - x) ^ 2 + η * x ^ 2 ≤ c} = ∅ := by
      ext x
      simp only [Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hle⟩
      have hnonneg : 0 ≤ (1 - x) ^ 2 + η * x ^ 2 := by positivity
      linarith
    rw [hemp]
    exact isCompact_empty
  · have hc0 : 0 ≤ c := not_lt.mp hc
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := c / η + 1)) ?_ ?_
    · have heq_set :
          {x ∈ Set.Ici (0 : ℝ) | (1 - x) ^ 2 + η * x ^ 2 ≤ c} =
            Set.Ici (0 : ℝ) ∩ {x : ℝ | (1 - x) ^ 2 + η * x ^ 2 ≤ c} := by
        ext x
        simp
      rw [heq_set]
      refine isClosed_Ici.inter (isClosed_le ?_ continuous_const)
      fun_prop
    · rintro x ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      have hsq : (1 - x) ^ 2 ≥ 0 := sq_nonneg (1 - x)
      have hηx : η * x ^ 2 ≤ c := by linarith
      have hx2 : x ^ 2 ≤ c / η := (le_div_iff₀ hη).mpr (by linarith [hηx])
      have hcη : 0 ≤ c / η := div_nonneg hc0 hη.le
      by_cases hx1 : x ≤ 1
      · linarith
      · have hx1_gt : 1 < x := not_le.mp hx1
        have hxx2 : x ≤ x ^ 2 := by nlinarith [hx1_gt]
        linarith [hxx2, hx2]

private lemma isMinOn_quadLasso_iff_eq {η lam z : ℝ} (hη : 0 < η) (hlam : lam ≤ 2)
    (hz : z ∈ Set.Ici (0 : ℝ)) :
    IsMinOn (tikhonovObj (fun x : ℝ ↦ (1 - x) ^ 2 + η * x ^ 2) (fun x ↦ x) lam)
      (Set.Ici 0) z ↔ z = (2 - lam) / (2 * (1 + η)) := by
  let xStar : ℝ := (2 - lam) / (2 * (1 + η))
  have h1η : 0 < 1 + η := by linarith
  have hxStar_mem : xStar ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (2 - lam) / (2 * (1 + η))
    exact div_nonneg (by linarith) (by positivity)
  have hid : ∀ x : ℝ,
      tikhonovObj (fun t : ℝ ↦ (1 - t) ^ 2 + η * t ^ 2) (fun t ↦ t) lam x -
        tikhonovObj (fun t : ℝ ↦ (1 - t) ^ 2 + η * t ^ 2) (fun t ↦ t) lam xStar =
      (1 + η) * (x - xStar) ^ 2 := by
    intro x
    simp only [tikhonovObj_apply, xStar]
    field_simp [h1η.ne']
    ring
  constructor
  · intro hmin
    have hle : tikhonovObj (fun t : ℝ ↦ (1 - t) ^ 2 + η * t ^ 2) (fun t ↦ t) lam z ≤
        tikhonovObj (fun t : ℝ ↦ (1 - t) ^ 2 + η * t ^ 2) (fun t ↦ t) lam xStar :=
      hmin hxStar_mem
    have hdiff := hid z
    have hsq_nonpos : (1 + η) * (z - xStar) ^ 2 ≤ 0 := by linarith [hle, hdiff]
    have hsq_zero : (z - xStar) ^ 2 = 0 :=
      le_antisymm (by nlinarith [h1η, hsq_nonpos]) (sq_nonneg (z - xStar))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl w _
    have hdiff := hid w
    have hnonneg : 0 ≤ (1 + η) * (w - xStar) ^ 2 := by positivity
    change tikhonovObj (fun t : ℝ ↦ (1 - t) ^ 2 + η * t ^ 2) (fun t ↦ t) lam xStar ≤
      tikhonovObj (fun t : ℝ ↦ (1 - t) ^ 2 + η * t ^ 2) (fun t ↦ t) lam w
    linarith

private lemma balancingRatio_quadLasso_eq {η lam : ℝ} (hη : 0 < η) (hlam : lam < 2) :
    balancingRatio (fun x : ℝ ↦ (1 - x) ^ 2 + η * x ^ 2) (fun x ↦ x) 1
      ((2 - lam) / (2 * (1 + η))) = (lam ^ 2 + 4 * η) / (2 * (2 - lam)) := by
  rw [balancingRatio_def]
  have h1η : 1 + η ≠ 0 := by linarith
  have h2lam : 2 - lam ≠ 0 := by linarith
  field_simp [h1η, h2lam]
  ring

private lemma isBalancingSol_quadLasso_iff {η lam z : ℝ} (hη : 0 < η) (hlam : lam < 2) :
    IsBalancingSol (fun x : ℝ ↦ (1 - x) ^ 2 + η * x ^ 2) (fun x ↦ x) (Set.Ici 0) 1 z lam ↔
      z = (2 - lam) / (2 * (1 + η)) ∧ 3 * lam ^ 2 - 4 * lam + 4 * η = 0 := by
  rw [isBalancingSol_iff_eq_balancingRatio zero_lt_one]
  have h2lam : 0 < 2 - lam := sub_pos.mpr hlam
  constructor
  · rintro ⟨hz, hmin, _, hbal⟩
    have hz_eq : z = (2 - lam) / (2 * (1 + η)) :=
      (isMinOn_quadLasso_iff_eq hη hlam.le hz).mp hmin
    refine ⟨hz_eq, ?_⟩
    rw [hz_eq, balancingRatio_quadLasso_eq hη hlam] at hbal
    have hden : 2 * (2 - lam) ≠ 0 := (mul_pos two_pos h2lam).ne'
    rw [eq_div_iff hden] at hbal
    linarith
  · rintro ⟨rfl, hquad⟩
    have hz_pos : 0 < (2 - lam) / (2 * (1 + η)) := div_pos h2lam (by positivity)
    refine ⟨hz_pos.le, (isMinOn_quadLasso_iff_eq hη hlam.le hz_pos.le).mpr rfl, hz_pos, ?_⟩
    rw [balancingRatio_quadLasso_eq hη hlam]
    have hden : 2 * (2 - lam) ≠ 0 := (mul_pos two_pos h2lam).ne'
    rw [eq_div_iff hden]
    linarith

/-- Closed-form characterization of the one-dimensional nonnegative quadratic–linear lasso family
`Φ_η(x) = (1 - x) ^ 2 + η * x ^ 2`, `Ψ(x) = x`, `γ = 1` on `Set.Ici (0 : ℝ)` for arbitrary `0 < η`:
(1) compact fidelity sublevel sets for all `c : ℝ`;
(2) unique active minimizer `x_η*(λ) = (2 - λ) / (2 * (1 + η)) ∈ Set.Ici 0` for `λ ≤ 2`;
(3) exact optimal fidelity value, balancing ratio `(λ ^ 2 + 4 * η) / (2 * (2 - λ))`, and quadratic
Balancing Principle fixed-point characterization `3 * λ ^ 2 - 4 * λ + 4 * η = 0` for `λ < 2`; and
(4) unique collapse to `z = 0` on `Set.Ici 0` whenever `2 ≤ λ`. -/
theorem quadLasso_closed_form_characterization {η : ℝ} (hη : 0 < η) :
    let Φ : ℝ → ℝ := fun x ↦ (1 - x) ^ 2 + η * x ^ 2
    let Ψ : ℝ → ℝ := fun x ↦ x
    let xStar : ℝ → ℝ := fun lam ↦ (2 - lam) / (2 * (1 + η))
    (∀ c : ℝ, IsCompact {x ∈ Set.Ici (0 : ℝ) | Φ x ≤ c}) ∧
    (∀ lam ≤ 2, xStar lam ∈ Set.Ici (0 : ℝ) ∧
      ∀ z ∈ Set.Ici (0 : ℝ), IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) z ↔ z = xStar lam) ∧
    (∀ lam < 2, 0 < xStar lam ∧
      Φ (xStar lam) = (lam ^ 2 + 4 * η) / (4 * (1 + η)) ∧
      balancingRatio Φ Ψ 1 (xStar lam) = (lam ^ 2 + 4 * η) / (2 * (2 - lam)) ∧
      ∀ z : ℝ,
        (IsBalancingSol Φ Ψ (Set.Ici 0) 1 z lam ↔
          z = xStar lam ∧ 3 * lam ^ 2 - 4 * lam + 4 * η = 0)) ∧
    (∀ lam ≥ 2, ∀ z ∈ Set.Ici (0 : ℝ), IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) z ↔ z = 0) := by
  dsimp only
  have h1η : 0 < 1 + η := by linarith
  refine ⟨isCompact_quadLasso_sublevel hη, ?_, ?_, ?_⟩
  · intro lam hlam
    refine ⟨div_nonneg (by linarith) (by positivity), fun z hz ↦
      isMinOn_quadLasso_iff_eq hη hlam hz⟩
  · intro lam hlam
    have h2lam : 0 < 2 - lam := sub_pos.mpr hlam
    refine ⟨div_pos h2lam (by positivity), ?_, balancingRatio_quadLasso_eq hη hlam, fun z ↦
      isBalancingSol_quadLasso_iff hη hlam⟩
    field_simp [h1η.ne']
    ring
  · intro lam hlam z (hz : 0 ≤ z)
    have hmin0 : IsMinOn
        (tikhonovObj (fun x : ℝ ↦ (1 - x) ^ 2 + η * x ^ 2) (fun x ↦ x) lam) (Set.Ici 0) 0 := by
      intro x (hx : 0 ≤ x)
      change (1 - (0 : ℝ)) ^ 2 + η * 0 ^ 2 + lam * 0 ≤ (1 - x) ^ 2 + η * x ^ 2 + lam * x
      nlinarith
    refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ hmin0⟩
    have hle : tikhonovObj (fun x : ℝ ↦ (1 - x) ^ 2 + η * x ^ 2) (fun x ↦ x) lam z ≤
        tikhonovObj (fun x : ℝ ↦ (1 - x) ^ 2 + η * x ^ 2) (fun x ↦ x) lam 0 :=
      hmin (Set.mem_Ici.mpr le_rfl)
    simp only [tikhonovObj_apply] at hle
    nlinarith

/-- Positive one-dimensional witness on `S = Set.Ici (0 : ℝ)` with
`Φ(x) = (1 - x) ^ 2 + (1 / 10) * x ^ 2`, `Ψ(x) = x`, and `γ = 1`: the interval
`Set.Icc (1 / 20) 1` satisfies every trapping and uniqueness hypothesis of the Ito–Jin–Takeuchi
theorem, hence admits a unique Balancing Principle parameter `lamStar ∈ Set.Icc (1 / 20) 1` with
global monotone convergence of `balancingStepSeq` from every `lam₀ ∈ Set.Icc (1 / 20) 1`. -/
private theorem quadLasso_positive_trapping_witness :
    let Φ : ℝ → ℝ := fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2
    let Ψ : ℝ → ℝ := fun x ↦ x
    (∀ lam ∈ Set.Icc (1 / 20 : ℝ) 1, ∀ z ∈ Set.Ici (0 : ℝ),
      IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) z → 0 < Ψ z) ∧
    (∀ z ∈ Set.Ici (0 : ℝ), IsMinOn (tikhonovObj Φ Ψ (1 / 20)) (Set.Ici 0) z →
      (1 / 20 : ℝ) ≤ balancingRatio Φ Ψ 1 z) ∧
    (∀ z ∈ Set.Ici (0 : ℝ), IsMinOn (tikhonovObj Φ Ψ 1) (Set.Ici 0) z →
      balancingRatio Φ Ψ 1 z ≤ 1) ∧
    (∃! lamStar, lamStar ∈ Set.Icc (1 / 20 : ℝ) 1 ∧
      (∃ zStar, IsBalancingSol Φ Ψ (Set.Ici 0) 1 zStar lamStar) ∧
      ∀ (sel : ℝ → ℝ),
        (∀ lam ∈ Set.Icc (1 / 20 : ℝ) 1,
          sel lam ∈ Set.Ici 0 ∧ IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) (sel lam)) →
        ∀ lam₀ ∈ Set.Icc (1 / 20 : ℝ) 1,
          (Monotone (balancingStepSeq Φ Ψ 1 sel lam₀) ∨
            Antitone (balancingStepSeq Φ Ψ 1 sel lam₀)) ∧
          (lam₀ ≤ lamStar → Monotone (balancingStepSeq Φ Ψ 1 sel lam₀)) ∧
          (lamStar ≤ lam₀ → Antitone (balancingStepSeq Φ Ψ 1 sel lam₀)) ∧
          Tendsto (balancingStepSeq Φ Ψ 1 sel lam₀) atTop (𝓝 lamStar)) := by
  dsimp only
  have hη : (0 : ℝ) < 1 / 10 := by norm_num
  have hΨ_pos : ∀ lam ∈ Set.Icc (1 / 20 : ℝ) 1, ∀ z ∈ Set.Ici (0 : ℝ),
      IsMinOn (tikhonovObj (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x) lam)
        (Set.Ici 0) z → 0 < z := by
    intro lam hlam z hz hmin
    have hlam2 : lam ≤ 2 := by linarith [hlam.2]
    rw [(isMinOn_quadLasso_iff_eq hη hlam2 hz).mp hmin]
    have hnum : 0 < 2 - lam := by linarith [hlam.2]
    positivity
  have ha_trap : ∀ z ∈ Set.Ici (0 : ℝ),
      IsMinOn (tikhonovObj (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x) (1 / 20))
        (Set.Ici 0) z →
      (1 / 20 : ℝ) ≤
        balancingRatio (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x) 1 z := by
    intro z hz hmin
    rw [(isMinOn_quadLasso_iff_eq hη (by norm_num) hz).mp hmin,
      balancingRatio_quadLasso_eq hη (by norm_num)]
    norm_num
  have hb_trap : ∀ z ∈ Set.Ici (0 : ℝ),
      IsMinOn (tikhonovObj (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x) 1)
        (Set.Ici 0) z →
      balancingRatio (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x) 1 z ≤ 1 := by
    intro z hz hmin
    rw [(isMinOn_quadLasso_iff_eq hη (by norm_num) hz).mp hmin,
      balancingRatio_quadLasso_eq hη (by norm_num)]
    norm_num
  have huniq : ∀ l₁ ∈ Set.Icc (1 / 20 : ℝ) 1, ∀ l₂ ∈ Set.Icc (1 / 20 : ℝ) 1,
      (∃ z₁, IsBalancingSol (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x)
        (Set.Ici 0) 1 z₁ l₁) →
      (∃ z₂, IsBalancingSol (fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2) (fun x ↦ x)
        (Set.Ici 0) 1 z₂ l₂) →
      l₁ = l₂ := by
    rintro l₁ hl₁ l₂ hl₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    have hq₁ : 3 * l₁ ^ 2 - 4 * l₁ + 4 * (1 / 10) = 0 :=
      ((isBalancingSol_quadLasso_iff hη (by linarith [hl₁.2])).mp hz₁).2
    have hq₂ : 3 * l₂ ^ 2 - 4 * l₂ + 4 * (1 / 10) = 0 :=
      ((isBalancingSol_quadLasso_iff hη (by linarith [hl₂.2])).mp hz₂).2
    have hlt₁ : 3 * l₁ - 2 < 0 := by
      by_contra hge
      have hge' : 0 ≤ 3 * l₁ - 2 := not_lt.mp hge
      have hle1 : 3 * l₁ - 2 ≤ 1 := by linarith [hl₁.2]
      nlinarith [hge', hle1, hq₁]
    have hlt₂ : 3 * l₂ - 2 < 0 := by
      by_contra hge
      have hge' : 0 ≤ 3 * l₂ - 2 := not_lt.mp hge
      have hle2 : 3 * l₂ - 2 ≤ 1 := by linarith [hl₂.2]
      nlinarith [hge', hle2, hq₂]
    have hdiff : (l₁ - l₂) * (3 * l₁ + 3 * l₂ - 4) = 0 := by linarith [hq₁, hq₂]
    nlinarith [hdiff, hlt₁, hlt₂]
  refine ⟨hΨ_pos, ha_trap, hb_trap, ?_⟩
  refine existsUnique_isBalancingSol_param_and_tendsto (by norm_num) (by norm_num) zero_lt_one
    ⟨0, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici ?_ continuousOn_id ?_ (isCompact_quadLasso_sublevel hη)
    hΨ_pos ha_trap hb_trap huniq
  · fun_prop
  · intro x hx
    exact ⟨by positivity, hx⟩

/-- Sharpness counterexample (degenerate zero collapse): for
`Φ(x) = (1 - x) ^ 2 + (1 / 10) * x ^ 2` and `Ψ(x) = x` on `Set.Ici (0 : ℝ)`, whenever `2 ≤ lam`,
`z = 0` is the unique minimizer of `tikhonovObj Φ Ψ lam` on `Set.Ici 0` with `Ψ 0 = 0`, so no
Balancing Principle solution exists at `lam`. -/
theorem quadLasso_zero_collapse_counterexample {lam : ℝ} (hlam : 2 ≤ lam) :
    let Φ : ℝ → ℝ := fun x ↦ (1 - x) ^ 2 + (1 / 10) * x ^ 2
    let Ψ : ℝ → ℝ := fun x ↦ x
    IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) 0 ∧
      Ψ 0 = 0 ∧
      (∀ z ∈ Set.Ici (0 : ℝ), IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) z ↔ z = 0) ∧
      ∀ z, ¬ IsBalancingSol Φ Ψ (Set.Ici 0) 1 z lam := by
  dsimp only
  have huniq0 :=
    (quadLasso_closed_form_characterization (by norm_num : (0 : ℝ) < 1 / 10)).2.2.2 lam hlam
  have hmin0 := (huniq0 0 (Set.mem_Ici.mpr le_rfl)).mpr rfl
  refine ⟨hmin0, rfl, huniq0, ?_⟩
  rintro z ⟨hz, hmin, hΨ_pos, _⟩
  have hz0 : z = 0 := (huniq0 z hz).mp hmin
  linarith

/-- Sharpness counterexample (escape without trapping bounds): for
`Φ(x) = (1 - x) ^ 2 + (1 / 12) * x ^ 2`, `Ψ(x) = x`, and `γ = 1` on `Set.Ici (0 : ℝ)`, the upper
root `lamPlus = (2 + √3) / 3` of `3 * lam ^ 2 - 4 * lam + 1 / 3 = 0` belongs to
`Set.Icc 1 (3 / 2)` with `lamPlus < 3 / 2`, is the unique Balancing Principle parameter in
`Set.Icc 1 (3 / 2)`, and every minimizer on `Set.Icc 1 (3 / 2)` satisfies `0 < Ψ`; yet at
`lam₀ = 3 / 2 ∈ Set.Icc 1 (3 / 2)`, every minimizer selector `sel` on `Set.Icc 1 (3 / 2)` yields
`balancingRatio Φ Ψ 1 (sel (3 / 2)) = 31 / 12 > 3 / 2 > lamPlus`, so `balancingStepSeq` moves
strictly away from `lamPlus` and leaves `Set.Icc 1 (3 / 2)`. -/
theorem quadLasso_untrapped_escape_counterexample :
    let Φ : ℝ → ℝ := fun x ↦ (1 - x) ^ 2 + (1 / 12) * x ^ 2
    let Ψ : ℝ → ℝ := fun x ↦ x
    let lamPlus : ℝ := (2 + Real.sqrt 3) / 3
    3 * lamPlus ^ 2 - 4 * lamPlus + 1 / 3 = 0 ∧
    lamPlus ∈ Set.Icc (1 : ℝ) (3 / 2) ∧
    lamPlus < 3 / 2 ∧
    (∃ zPlus, IsBalancingSol Φ Ψ (Set.Ici 0) 1 zPlus lamPlus) ∧
    (∀ lam ∈ Set.Icc (1 : ℝ) (3 / 2),
      (∃ z, IsBalancingSol Φ Ψ (Set.Ici 0) 1 z lam) → lam = lamPlus) ∧
    (∀ lam ∈ Set.Icc (1 : ℝ) (3 / 2), ∀ z ∈ Set.Ici (0 : ℝ),
      IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) z → 0 < Ψ z) ∧
    ∀ (sel : ℝ → ℝ),
      (∀ lam ∈ Set.Icc (1 : ℝ) (3 / 2),
        sel lam ∈ Set.Ici 0 ∧ IsMinOn (tikhonovObj Φ Ψ lam) (Set.Ici 0) (sel lam)) →
      3 / 2 < balancingRatio Φ Ψ 1 (sel (3 / 2)) ∧
      balancingStepSeq Φ Ψ 1 sel (3 / 2) 1 = 31 / 12 ∧
      balancingStepSeq Φ Ψ 1 sel (3 / 2) 1 ∉ Set.Icc (1 : ℝ) (3 / 2) := by
  dsimp only
  set lamPlus : ℝ := (2 + Real.sqrt 3) / 3
  have hη : (0 : ℝ) < 1 / 12 := by norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have hpos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [hpos, hsq3]
  have hsqrt_lt : Real.sqrt 3 < (5 / 2 : ℝ) := by
    have hpos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [hpos, hsq3]
  have hquad_plus : 3 * lamPlus ^ 2 - 4 * lamPlus + 1 / 3 = 0 := by
    have hexp :
        3 * ((2 + Real.sqrt 3) / 3) ^ 2 - 4 * ((2 + Real.sqrt 3) / 3) + 1 / 3 =
          (Real.sqrt 3 ^ 2 - 3) / 3 := by ring
    change 3 * ((2 + Real.sqrt 3) / 3) ^ 2 - 4 * ((2 + Real.sqrt 3) / 3) + 1 / 3 = 0
    rw [hexp, hsq3]
    norm_num
  have hmem_plus : lamPlus ∈ Set.Icc (1 : ℝ) (3 / 2) := by
    change 1 ≤ (2 + Real.sqrt 3) / 3 ∧ (2 + Real.sqrt 3) / 3 ≤ 3 / 2
    constructor <;> linarith
  have hlt_plus : lamPlus < 3 / 2 := by
    change (2 + Real.sqrt 3) / 3 < 3 / 2
    linarith
  have hex_plus :
      ∃ zPlus, IsBalancingSol (fun x ↦ (1 - x) ^ 2 + (1 / 12) * x ^ 2) (fun x ↦ x)
        (Set.Ici 0) 1 zPlus lamPlus := by
    refine ⟨(2 - lamPlus) / (2 * (1 + 1 / 12)), ?_⟩
    rw [isBalancingSol_quadLasso_iff hη (by linarith)]
    exact ⟨rfl, by linarith⟩
  have huniq_plus : ∀ lam ∈ Set.Icc (1 : ℝ) (3 / 2),
      (∃ z, IsBalancingSol (fun x ↦ (1 - x) ^ 2 + (1 / 12) * x ^ 2) (fun x ↦ x)
        (Set.Ici 0) 1 z lam) → lam = lamPlus := by
    rintro lam hlam ⟨z, hz⟩
    have hq : 3 * lam ^ 2 - 4 * lam + 4 * (1 / 12) = 0 :=
      ((isBalancingSol_quadLasso_iff hη (by linarith [hlam.2])).mp hz).2
    have hdiff : (lam - lamPlus) * (3 * lam + 3 * lamPlus - 4) = 0 := by linarith [hq, hquad_plus]
    have hpos_sum : 0 < 3 * lam + 3 * lamPlus - 4 := by linarith [hlam.1, hmem_plus.1]
    nlinarith [hdiff, hpos_sum]
  have hΨ_pos : ∀ lam ∈ Set.Icc (1 : ℝ) (3 / 2), ∀ z ∈ Set.Ici (0 : ℝ),
      IsMinOn (tikhonovObj (fun x ↦ (1 - x) ^ 2 + (1 / 12) * x ^ 2) (fun x ↦ x) lam)
        (Set.Ici 0) z → 0 < z := by
    intro lam hlam z hz hmin
    rw [(isMinOn_quadLasso_iff_eq hη (by linarith [hlam.2]) hz).mp hmin]
    have hnum : 0 < 2 - lam := by linarith [hlam.2]
    positivity
  refine ⟨hquad_plus, hmem_plus, hlt_plus, hex_plus, huniq_plus, hΨ_pos, ?_⟩
  intro sel hsel
  have hmem_32 : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) (3 / 2) := by norm_num
  obtain ⟨hsel_mem, hsel_min⟩ := hsel (3 / 2) hmem_32
  have hsel_eq : sel (3 / 2) = (2 - 3 / 2) / (2 * (1 + 1 / 12)) :=
    (isMinOn_quadLasso_iff_eq hη (by norm_num) hsel_mem).mp hsel_min
  have hrat :
      balancingRatio (fun x : ℝ ↦ (1 - x) ^ 2 + (1 / 12) * x ^ 2) (fun x ↦ x) 1 (sel (3 / 2)) =
        31 / 12 := by
    rw [hsel_eq, balancingRatio_quadLasso_eq hη (by norm_num)]
    norm_num
  refine ⟨by linarith, ?_, ?_⟩
  · simp only [balancingStepSeq_succ, balancingStepSeq_zero, balancingStepMap_apply, hrat]
  · simp only [balancingStepSeq_succ, balancingStepSeq_zero, balancingStepMap_apply, hrat,
      Set.mem_Icc]
    norm_num

end ConcreteWitnesses

end PaperLib.Optimization
