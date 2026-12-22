module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Cerami Metric, Weak*-Continuous Gâteaux Differentiability, and the Cerami Mountain Pass Theorem

Unconditional, ODE-free Cerami minimax theory on arbitrary real Banach spaces for continuous
functionals that are only Gâteaux differentiable with norm-to-weak* continuous derivative.

## Main declarations

- `PaperLib.Analysis.CalculusOfVariations.ceramiSegCost`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiChainCost`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDist`,
  `PaperLib.Analysis.CalculusOfVariations.WithCeramiDist`,
  `PaperLib.Analysis.CalculusOfVariations.equivWithCeramiDist`: discrete-chain Cerami metric and its
  complete metric-space wrapper.
- `PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`,
  `PaperLib.Analysis.CalculusOfVariations.IsCeramiSeqAt`: weak*-continuous Gâteaux
  differentiability (with algebraic closure and $C^1$ bridge) and Cerami sequences at a level `c`.
- `PaperLib.Analysis.CalculusOfVariations.exists_weighted_tent_pseudogradient`,
  `exists_pathSupremum_add_smul_le_of_hasWeakStarGateauxDeriv` (in
  `PaperLib.Analysis.CalculusOfVariations`):
  weighted tent pseudogradient vector field and 1D mean-value steepest-descent deformation.
- `PaperLib.Analysis.CalculusOfVariations.exists_approx_cerami_point_minimaxValue`,
  `PaperLib.Analysis.CalculusOfVariations.exists_isCeramiSeqAt_minimaxValue`,
  `PaperLib.Analysis.CalculusOfVariations.HasMountainPassGeometry.exists_approx_cerami_point`,
  `PaperLib.Analysis.CalculusOfVariations.HasMountainPassGeometry.exists_isCeramiSeqAt`,
  `PaperLib.Analysis.CalculusOfVariations.HasMountainPassGeometry.exists_isCeramiSeqAt_fderiv`:
  Ghoussoub--Preiss / Cerami minimax and Mountain Pass theorems.
- `PaperLib.Analysis.CalculusOfVariations.exists_cerami_mountainPass_witness_real`,
  `PaperLib.Analysis.CalculusOfVariations.not_hasWeakStarGateauxDeriv_abs_real`,
  `PaperLib.Analysis.CalculusOfVariations.exists_isPalaisSmaleSeqAt_not_isCeramiSeqAt`: positive,
  negative, and Palais--Smale-vs-Cerami separation witnesses on `ℝ`.

## References

* N. Ghoussoub and D. Preiss, *A general mountain pass principle for locating and classifying
  critical points*, Ann. Inst. H. Poincaré C Anal. Non Linéaire **6** (1989), 321--330.
* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge University
  Press, 1993.
* M. Struwe, *Variational Methods*, Springer, 1996.
* Lucas da Silva, Marco Souto, *A Generalized Choquard equation with weighted anisotropic
  Stein-Weiss potential on nonreflexive Orlicz-Sobolev Spaces*, arXiv:2301.08899 (2023) (source
  licensed under CC0 1.0).
-/

public section

open Filter Set Topology

namespace PaperLib.Analysis.CalculusOfVariations

open TauCeti (HasMountainPassGeometry IsApproxMinOn IsPalaisSmaleSeqAt
  add_smul_mem_minimaxPathSpace continuous_pathSupremum ekeland_two_param
  exists_isApproxMinOn hasMountainPassGeometry_iff isClosed_minimaxPathSpace
  isClosed_mountainPassBoundary isPalaisSmaleSeqAt_iff le_pathSupremum
  mem_minimaxPathSpace_iff mem_mountainPassBoundary_iff minimaxPathSpace minimaxValue
  minimaxValue_def minimaxValue_le_pathSupremum mountainPassBoundary nonempty_minimaxPathSpace
  one_half_le_tentFunction_of_dist_lt originMountainPassLevel originMountainPassLevel_def
  pathSupremum pathSupremum_le_iff straightLinePath straightLinePath_apply tentFunction
  tentFunction_eq_zero_of_le_dist tentFunction_nonneg)

/-! ### Discrete-chain Cerami metric and completeness -/

section CeramiMetric

/-- Type synonym equipping a normed space `E` with the discrete-chain Cerami metric
`PaperLib.Analysis.CalculusOfVariations.ceramiDist`. -/
@[ext] structure WithCeramiDist (E : Type*) where
  /-- Underlying vector in `E`. -/
  toNormed : E

section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Single-step *Cerami segment cost* `‖u - v‖ / (1 + min ‖u‖ ‖v‖)` between `u` and `v`. -/
noncomputable def ceramiSegCost (u v : E) : ℝ := ‖u - v‖ / (1 + min ‖u‖ ‖v‖)

theorem ceramiSegCost_def (u v : E) : ceramiSegCost u v = ‖u - v‖ / (1 + min ‖u‖ ‖v‖) := by rfl

theorem ceramiSegCost_nonneg (u v : E) : 0 ≤ ceramiSegCost u v :=
  div_nonneg (norm_nonneg _) (by linarith [le_min (norm_nonneg u) (norm_nonneg v)])

@[simp, grind =] theorem ceramiSegCost_self (x : E) : ceramiSegCost x x = 0 := by
  simp [ceramiSegCost_def]

theorem ceramiSegCost_comm (u v : E) : ceramiSegCost u v = ceramiSegCost v u := by
  rw [ceramiSegCost_def, ceramiSegCost_def, norm_sub_rev, min_comm]

theorem ceramiSegCost_le_norm (u v : E) : ceramiSegCost u v ≤ ‖u - v‖ :=
  div_le_self (norm_nonneg _) (by linarith [le_min (norm_nonneg u) (norm_nonneg v)])

private lemma log_sub_le_seg_of_le {u v : E} (huv : ‖u‖ ≤ ‖v‖) :
    Real.log (1 + ‖v‖) - Real.log (1 + ‖u‖) ≤ ceramiSegCost u v := by
  have hu : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hv : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  rw [ceramiSegCost_def, min_eq_left huv, ← Real.log_div hv.ne' hu.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hv hu)).trans ?_
  rw [show (1 + ‖v‖) / (1 + ‖u‖) - 1 = (‖v‖ - ‖u‖) / (1 + ‖u‖) by field_simp [hu.ne']; ring]
  exact div_le_div_of_nonneg_right (by rw [norm_sub_rev]; exact norm_sub_norm_le v u) hu.le

/-- Single-step radial logarithmic lower bound
`|Real.log (1 + ‖u‖) - Real.log (1 + ‖v‖)| ≤ ceramiSegCost u v`. -/
theorem abs_log_one_add_norm_sub_le_ceramiSegCost (u v : E) :
    |Real.log (1 + ‖u‖) - Real.log (1 + ‖v‖)| ≤ ceramiSegCost u v := by
  rcases le_total ‖u‖ ‖v‖ with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (by linarith [norm_nonneg u]) (by linarith)))]
    exact log_sub_le_seg_of_le huv
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (by linarith [norm_nonneg v]) (by linarith))), ceramiSegCost_comm]
    exact log_sub_le_seg_of_le hvu

/-- Discrete polygonal *Cerami chain cost* from `x` to `y` through intermediate vertices `l`. -/
noncomputable def ceramiChainCost (x y : E) : List E → ℝ
  | [] => ceramiSegCost x y
  | z :: zs => ceramiSegCost x z + ceramiChainCost z y zs

theorem ceramiChainCost_def (x y : E) (l : List E) :
    ceramiChainCost x y l = match l with
      | [] => ceramiSegCost x y | z :: zs => ceramiSegCost x z + ceramiChainCost z y zs := by
  cases l <;> rfl

@[simp, grind =] theorem ceramiChainCost_nil (x y : E) :
    ceramiChainCost x y [] = ceramiSegCost x y := by rfl

@[simp, grind =] theorem ceramiChainCost_cons (x y z : E) (zs : List E) :
    ceramiChainCost x y (z :: zs) = ceramiSegCost x z + ceramiChainCost z y zs := by rfl

theorem ceramiChainCost_nonneg (x y : E) (l : List E) : 0 ≤ ceramiChainCost x y l := by
  induction l generalizing x with
  | nil => exact ceramiSegCost_nonneg x y
  | cons z zs ih => exact add_nonneg (ceramiSegCost_nonneg x z) (ih z)

/-- Concatenation additivity of
`PaperLib.Analysis.CalculusOfVariations.ceramiChainCost` at an intermediate vertex `y`. -/
theorem ceramiChainCost_append (x y z : E) (l₁ l₂ : List E) :
    ceramiChainCost x z (l₁ ++ y :: l₂) = ceramiChainCost x y l₁ + ceramiChainCost y z l₂ := by
  induction l₁ generalizing x with | nil => simp | cons w ws ih => simp [ih w, add_assoc]

/-- Reversing a discrete chain preserves
`PaperLib.Analysis.CalculusOfVariations.ceramiChainCost`. -/
theorem ceramiChainCost_reverse (x y : E) (l : List E) :
    ceramiChainCost x y l = ceramiChainCost y x l.reverse := by
  induction l generalizing x with
  | nil => exact ceramiSegCost_comm x y
  | cons z zs ih =>
    rw [ceramiChainCost_cons, List.reverse_cons, ceramiChainCost_append, ceramiChainCost_nil,
      ← ih z, ceramiSegCost_comm x z, add_comm]

private lemma abs_log_sub_le_chain (x y : E) (l : List E) :
    |Real.log (1 + ‖x‖) - Real.log (1 + ‖y‖)| ≤ ceramiChainCost x y l := by
  induction l generalizing x with
  | nil => exact abs_log_one_add_norm_sub_le_ceramiSegCost x y
  | cons z zs ih =>
    exact (abs_sub_le _ _ _).trans
      (add_le_add (abs_log_one_add_norm_sub_le_ceramiSegCost x z) (ih z))

private lemma norm_sub_div_le_chain {x y : E} {R : ℝ} (hR : 0 ≤ R) (hx : ‖x‖ ≤ R)
    {l : List E} (hl : ∀ w ∈ l, ‖w‖ ≤ R) : ‖x - y‖ / (1 + R) ≤ ceramiChainCost x y l := by
  induction l generalizing x with
  | nil =>
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (by linarith [le_min (norm_nonneg x) (norm_nonneg y)]) (by linarith [min_le_left ‖x‖ ‖y‖])
  | cons z zs ih =>
    have hstep : ‖x - z‖ / (1 + R) ≤ ceramiSegCost x z := div_le_div_of_nonneg_left (norm_nonneg _)
      (by linarith [le_min (norm_nonneg x) (norm_nonneg z)]) (by linarith [min_le_left ‖x‖ ‖z‖])
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    exact ((div_le_div_of_nonneg_right htri (by linarith)).trans_eq (add_div _ _ _)).trans
      (add_le_add hstep (ih (hl z List.mem_cons_self) fun w hw ↦ hl w (List.mem_cons_of_mem z hw)))

private lemma min_log_two_le_chain (x y : E) (l : List E) :
    min (Real.log 2) (‖x - y‖ / (2 + 2 * ‖x‖)) ≤ ceramiChainCost x y l := by
  by_cases hall : ∀ w ∈ l, ‖w‖ ≤ 2 * ‖x‖ + 1
  · have hle := norm_sub_div_le_chain (y := y) (R := 2 * ‖x‖ + 1)
      (by linarith [norm_nonneg x]) (by linarith [norm_nonneg x]) hall
    rw [show (1 : ℝ) + (2 * ‖x‖ + 1) = 2 + 2 * ‖x‖ by ring] at hle
    exact (min_le_right _ _).trans hle
  · push Not at hall
    obtain ⟨w, hw_mem, hw_gt⟩ := hall; obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hw_mem
    have hx : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hlog : Real.log 2 ≤ |Real.log (1 + ‖x‖) - Real.log (1 + ‖w‖)| := by
      rw [abs_sub_comm]
      refine (?_ : Real.log 2 ≤ Real.log (1 + ‖w‖) - Real.log (1 + ‖x‖)).trans (le_abs_self _)
      rw [← Real.log_div (by linarith) hx.ne']
      exact Real.log_le_log zero_lt_two ((le_div_iff₀ hx).mpr (by linarith))
    exact (min_le_left _ _).trans <| hlog.trans <| (abs_log_sub_le_chain x w l₁).trans <|
      (le_add_of_nonneg_right (ceramiChainCost_nonneg w y l₂)).trans_eq
        (ceramiChainCost_append x w y l₁ l₂).symm

/-- The *discrete-chain Cerami distance* `ceramiDist x y = ⨅ l, ceramiChainCost x y l`. -/
noncomputable def ceramiDist (x y : E) : ℝ := ⨅ l : List E, ceramiChainCost x y l

theorem ceramiDist_def (x y : E) : ceramiDist x y = ⨅ l : List E, ceramiChainCost x y l := by rfl

/-- `PaperLib.Analysis.CalculusOfVariations.ceramiDist` is always nonnegative. -/
theorem ceramiDist_nonneg (x y : E) : 0 ≤ ceramiDist x y := le_ciInf (ceramiChainCost_nonneg x y)

/-- `PaperLib.Analysis.CalculusOfVariations.ceramiDist` is bounded above by the cost of any
discrete chain `l`. -/
theorem ceramiDist_le_ceramiChainCost (x y : E) (l : List E) :
    ceramiDist x y ≤ ceramiChainCost x y l :=
  ciInf_le ⟨0, forall_mem_range.mpr (ceramiChainCost_nonneg x y)⟩ l

theorem ceramiDist_le_ceramiSegCost (x y : E) : ceramiDist x y ≤ ceramiSegCost x y :=
  ceramiDist_le_ceramiChainCost x y []

/-- `PaperLib.Analysis.CalculusOfVariations.ceramiDist` is bounded above by the norm distance
`‖x - y‖`. -/
theorem ceramiDist_le_norm (x y : E) : ceramiDist x y ≤ ‖x - y‖ :=
  (ceramiDist_le_ceramiSegCost x y).trans (ceramiSegCost_le_norm x y)

@[simp, grind =] theorem ceramiDist_self (x : E) : ceramiDist x x = 0 :=
  le_antisymm ((ceramiDist_le_ceramiSegCost x x).trans_eq (ceramiSegCost_self x))
    (ceramiDist_nonneg x x)

/-- Symmetry of `PaperLib.Analysis.CalculusOfVariations.ceramiDist`. -/
theorem ceramiDist_comm (x y : E) : ceramiDist x y = ceramiDist y x :=
  le_antisymm
    (le_ciInf fun l ↦ (ceramiDist_le_ceramiChainCost x y l.reverse).trans_eq
      (ceramiChainCost_reverse x y l.reverse ▸ by simp))
    (le_ciInf fun l ↦ (ceramiDist_le_ceramiChainCost y x l.reverse).trans_eq
      (ceramiChainCost_reverse y x l.reverse ▸ by simp))

/-- Triangle inequality for `PaperLib.Analysis.CalculusOfVariations.ceramiDist`. -/
theorem ceramiDist_triangle (x y z : E) : ceramiDist x z ≤ ceramiDist x y + ceramiDist y z := by
  have h1 (l₂ : List E) : ceramiDist x z - ceramiChainCost y z l₂ ≤ ceramiDist x y :=
    le_ciInf fun l₁ ↦ by
      have hle := ceramiDist_le_ceramiChainCost x z (l₁ ++ y :: l₂)
      rw [ceramiChainCost_append] at hle; linarith
  have h2 : ceramiDist x z - ceramiDist x y ≤ ceramiDist y z :=
    le_ciInf fun l₂ ↦ by linarith [h1 l₂]
  linarith

/-- Radial logarithmic lower bound `|Real.log (1 + ‖x‖) - Real.log (1 + ‖y‖)| ≤ ceramiDist x y`. -/
theorem abs_log_one_add_norm_sub_le_ceramiDist (x y : E) :
    |Real.log (1 + ‖x‖) - Real.log (1 + ‖y‖)| ≤ ceramiDist x y :=
  le_ciInf (abs_log_sub_le_chain x y)

/-- Local norm lower bound `min (Real.log 2) (‖x - y‖ / (2 + 2 * ‖x‖)) ≤ ceramiDist x y`. -/
theorem min_log_two_norm_sub_div_le_ceramiDist (x y : E) :
    min (Real.log 2) (‖x - y‖ / (2 + 2 * ‖x‖)) ≤ ceramiDist x y :=
  le_ciInf (min_log_two_le_chain x y)

/-- Quantitative single-step upper bound: if `0 ≤ t < 1` and `‖v‖ ≤ t * (1 + ‖x‖)`, then
`ceramiDist x (x + v) ≤ t / (1 - t)`. -/
theorem ceramiDist_add_le_div {x v : E} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hv : ‖v‖ ≤ t * (1 + ‖x‖)) : ceramiDist x (x + v) ≤ t / (1 - t) := by
  have hx : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hxv : ‖x‖ - ‖v‖ ≤ ‖x + v‖ := by
    have h := norm_add_le (x + v) (-v); simp only [add_neg_cancel_right, norm_neg] at h; linarith
  have hmin : (1 - t) * (1 + ‖x‖) ≤ 1 + min ‖x‖ ‖x + v‖ := by
    rw [add_min]; exact le_min (by nlinarith) (by linarith)
  have hden : 0 < (1 - t) * (1 + ‖x‖) := mul_pos (sub_pos.mpr ht1) hx
  refine (ceramiDist_le_ceramiSegCost x (x + v)).trans ?_
  rw [ceramiSegCost_def, sub_add_cancel_left, norm_neg]
  exact ((div_le_div_of_nonneg_right hv (hden.le.trans hmin)).trans
    (div_le_div_of_nonneg_left (mul_nonneg ht0 hx.le) hden hmin)).trans_eq
      (mul_div_mul_right t (1 - t) hx.ne')
end Seminormed

section Normed
variable {E : Type*} [NormedAddCommGroup E]

/-- On a normed group, `ceramiDist x y = 0` implies `x = y`. -/
theorem eq_of_ceramiDist_eq_zero {x y : E} (h : ceramiDist x y = 0) : x = y := by
  rcases min_le_iff.mp ((min_log_two_norm_sub_div_le_ceramiDist x y).trans_eq h) with hbad | hdiv
  · linarith [Real.log_pos one_lt_two]
  · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (((div_le_iff₀
      (by linarith [norm_nonneg x])).mp hdiv).trans_eq (zero_mul _)) (norm_nonneg _)))

/-- The discrete-chain Cerami metric on
`PaperLib.Analysis.CalculusOfVariations.WithCeramiDist E`. -/
noncomputable instance instMetricSpaceWithCeramiDist : MetricSpace (WithCeramiDist E) where
  dist x y := ceramiDist x.toNormed y.toNormed
  dist_self x := ceramiDist_self x.toNormed
  dist_comm x y := ceramiDist_comm x.toNormed y.toNormed
  dist_triangle x y z := ceramiDist_triangle x.toNormed y.toNormed z.toNormed
  eq_of_dist_eq_zero h := WithCeramiDist.ext (eq_of_ceramiDist_eq_zero h)

@[simp, grind =] theorem withCeramiDist_dist_eq (x y : WithCeramiDist E) :
    dist x y = ceramiDist x.toNormed y.toNormed := rfl

/-- Canonical homeomorphism `E ≃ₜ WithCeramiDist E` showing that
`PaperLib.Analysis.CalculusOfVariations.ceramiDist` induces the same topology as the norm metric
on `E`. -/
noncomputable def equivWithCeramiDist : E ≃ₜ WithCeramiDist E where
  toFun := WithCeramiDist.mk; invFun := WithCeramiDist.toNormed
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦
    (ceramiDist_le_norm y x).trans_lt (by simpa only [dist_eq_norm] using hy)⟩
  continuous_invFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
    have hden : 0 < 2 + 2 * ‖x.toNormed‖ := by linarith [norm_nonneg x.toNormed]
    refine ⟨min (Real.log 2) (ε / (2 + 2 * ‖x.toNormed‖)),
      lt_min (Real.log_pos one_lt_two) (div_pos hε hden), fun y hy ↦ ?_⟩
    rw [withCeramiDist_dist_eq, ceramiDist_comm] at hy
    rcases min_lt_iff.mp ((min_log_two_norm_sub_div_le_ceramiDist
      x.toNormed y.toNormed).trans_lt hy) with hbad | hok
    · exact (lt_irrefl _ (hbad.trans_le (min_le_left _ _))).elim
    · rw [dist_eq_norm, norm_sub_rev]
      exact (div_lt_div_iff_of_pos_right hden).mp (hok.trans_le (min_le_right _ _))

theorem equivWithCeramiDist_def (x : E) : equivWithCeramiDist x = WithCeramiDist.mk x := by rfl

@[simp, grind =] theorem equivWithCeramiDist_apply (x : E) :
    (equivWithCeramiDist x).toNormed = x := by rfl

@[simp, grind =] theorem equivWithCeramiDist_symm_apply (x : WithCeramiDist E) :
    equivWithCeramiDist.symm x = x.toNormed := by rfl

/-- Completeness of `PaperLib.Analysis.CalculusOfVariations.WithCeramiDist E` whenever `E` is
complete. -/
noncomputable instance instCompleteSpaceWithCeramiDist [CompleteSpace E] :
    CompleteSpace (WithCeramiDist E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have htail (n : ℕ) (hn : N₀ ≤ n) : ‖(u n).toNormed‖ ≤ (1 + ‖(u N₀).toNormed‖) * Real.exp 1 := by
    have hlog := (le_abs_self _).trans ((abs_log_one_add_norm_sub_le_ceramiDist
      (u n).toNormed (u N₀).toNormed).trans_lt (hN₀ n hn N₀ le_rfl)).le
    have hexp := Real.exp_le_exp.mpr
      (by linarith : Real.log (1 + ‖(u n).toNormed‖) ≤ Real.log (1 + ‖(u N₀).toNormed‖) + 1)
    rw [Real.exp_log (by linarith [norm_nonneg (u n).toNormed]), Real.exp_add,
      Real.exp_log (by linarith [norm_nonneg (u N₀).toNormed])] at hexp; linarith
  let M : ℝ := max (∑ k ∈ Finset.range N₀, ‖(u k).toNormed‖)
    ((1 + ‖(u N₀).toNormed‖) * Real.exp 1)
  have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (le_max_left _ _)
  have hbound (n : ℕ) : ‖(u n).toNormed‖ ≤ M := by
    by_cases hn : N₀ ≤ n
    · exact (htail n hn).trans (le_max_right _ _)
    · exact (Finset.single_le_sum (f := fun k ↦ ‖(u k).toNormed‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_left _ _)
  have hcauchy : CauchySeq (fun n ↦ (u n).toNormed) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; have hMden : 0 < 2 + 2 * M := by linarith
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu _
      (lt_min (Real.log_pos one_lt_two) (div_pos hε hMden))
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    rcases min_lt_iff.mp ((min_log_two_norm_sub_div_le_ceramiDist
      (u m).toNormed (u n).toNormed).trans_lt (hN₁ m hm n hn)) with hbad | hok
    · exact (lt_irrefl _ (hbad.trans_le (min_le_left _ _))).elim
    · rw [dist_eq_norm]
      exact (((div_lt_iff₀ (by linarith [norm_nonneg (u m).toNormed])).mp
        (hok.trans_le (min_le_right _ _))).trans_le (mul_le_mul_of_nonneg_left
          (by linarith [hbound m]) (div_nonneg hε.le hMden.le))).trans_eq
            (div_mul_cancel₀ ε hMden.ne')
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨equivWithCeramiDist x, (equivWithCeramiDist.continuous.tendsto x).comp hx⟩
end Normed
end CeramiMetric

/-! ### Weak*-continuous Gâteaux differentiability and Cerami sequences -/

section WeakStarGateauxAndCerami
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional `φ : E → ℝ` has *weak*-continuous Gâteaux derivative* `dφ : E → (E →L[ℝ] ℝ)` if
`φ` is continuous, every directional derivative along `t ↦ φ (x + t • v)` at `0` equals `dφ x v`,
and `x ↦ dφ x v` is continuous for every fixed direction `v : E`. -/
def HasWeakStarGateauxDeriv (φ : E → ℝ) (dφ : E → (E →L[ℝ] ℝ)) : Prop :=
  Continuous φ ∧ (∀ x v : E, HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (dφ x v) 0) ∧
    ∀ v : E, Continuous (fun x : E ↦ dφ x v)

theorem hasWeakStarGateauxDeriv_def (φ : E → ℝ) (dφ : E → (E →L[ℝ] ℝ)) :
    HasWeakStarGateauxDeriv φ dφ = (Continuous φ ∧
      (∀ x v : E, HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (dφ x v) 0) ∧
      ∀ v : E, Continuous (fun x : E ↦ dφ x v)) := by rfl

@[grind =] theorem hasWeakStarGateauxDeriv_iff {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} :
    HasWeakStarGateauxDeriv φ dφ ↔ Continuous φ ∧
      (∀ x v : E, HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (dφ x v) 0) ∧
      ∀ v : E, Continuous (fun x : E ↦ dφ x v) := by exact Iff.rfl

section GateauxAPI
variable {φ φ₁ φ₂ : E → ℝ} {dφ dφ₁ dφ₂ : E → (E →L[ℝ] ℝ)}
theorem HasWeakStarGateauxDeriv.continuous (h : HasWeakStarGateauxDeriv φ dφ) : Continuous φ := h.1

theorem HasWeakStarGateauxDeriv.hasDerivAt (h : HasWeakStarGateauxDeriv φ dφ) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (dφ x v) 0 := h.2.1 x v

theorem HasWeakStarGateauxDeriv.continuous_apply (h : HasWeakStarGateauxDeriv φ dφ) (v : E) :
    Continuous (fun x : E ↦ dφ x v) := h.2.2 v

/-- Directional derivative along an arbitrary affine line `t ↦ φ (x + t • v)` at any `s : ℝ`. -/
theorem HasWeakStarGateauxDeriv.hasDerivAt_line (h : HasWeakStarGateauxDeriv φ dφ) (x v : E)
    (s : ℝ) : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (dφ (x + s • v) v) s := by
  let g : ℝ → ℝ := fun t ↦ t - s
  have hd0 : HasDerivAt (fun t : ℝ ↦ φ (x + s • v + t • v)) (dφ (x + s • v) v) (g s) := by
    change HasDerivAt _ _ (s - s); rw [sub_self]; exact h.hasDerivAt (x + s • v) v
  have heq : (fun t : ℝ ↦ φ (x + s • v + (t - s) • v)) = fun t : ℝ ↦ φ (x + t • v) := by
    ext t; rw [add_assoc, ← add_smul, add_sub_cancel]
  simpa only [g, Function.comp_def, heq, mul_one] using
    hd0.comp s ((hasDerivAt_id' s).sub_const s : HasDerivAt g 1 s)

/-- Uniqueness of the weak*-continuous Gâteaux derivative. -/
theorem HasWeakStarGateauxDeriv.unique (h₁ : HasWeakStarGateauxDeriv φ dφ₁)
    (h₂ : HasWeakStarGateauxDeriv φ dφ₂) : dφ₁ = dφ₂ := by
  ext x v; exact (h₁.hasDerivAt x v).unique (h₂.hasDerivAt x v)

theorem hasWeakStarGateauxDeriv_const (c : ℝ) :
    HasWeakStarGateauxDeriv (fun _ : E ↦ c) (fun _ ↦ 0) :=
  ⟨continuous_const, fun _ _ ↦ hasDerivAt_const 0 c, fun _ ↦ continuous_const⟩

theorem ContinuousLinearMap.hasWeakStarGateauxDeriv (L : E →L[ℝ] ℝ) :
    HasWeakStarGateauxDeriv L (fun _ ↦ L) :=
  ⟨L.continuous, fun x v ↦ by
    simpa only [map_add, map_smul, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (L v)).const_add (L x), fun _ ↦ continuous_const⟩

/-- Sum closure of `PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`. -/
theorem HasWeakStarGateauxDeriv.add (h₁ : HasWeakStarGateauxDeriv φ₁ dφ₁)
    (h₂ : HasWeakStarGateauxDeriv φ₂ dφ₂) :
    HasWeakStarGateauxDeriv (fun x ↦ φ₁ x + φ₂ x) (fun x ↦ dφ₁ x + dφ₂ x) :=
  ⟨h₁.continuous.add h₂.continuous, fun x v ↦ (h₁.hasDerivAt x v).add (h₂.hasDerivAt x v),
    fun v ↦ (h₁.continuous_apply v).add (h₂.continuous_apply v)⟩

/-- Negation closure of `PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`. -/
theorem HasWeakStarGateauxDeriv.neg (h : HasWeakStarGateauxDeriv φ dφ) :
    HasWeakStarGateauxDeriv (fun x ↦ -φ x) (fun x ↦ -dφ x) :=
  ⟨h.continuous.neg, fun x v ↦ (h.hasDerivAt x v).neg, fun v ↦ (h.continuous_apply v).neg⟩

/-- Difference closure of `PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`. -/
theorem HasWeakStarGateauxDeriv.sub (h₁ : HasWeakStarGateauxDeriv φ₁ dφ₁)
    (h₂ : HasWeakStarGateauxDeriv φ₂ dφ₂) :
    HasWeakStarGateauxDeriv (fun x ↦ φ₁ x - φ₂ x) (fun x ↦ dφ₁ x - dφ₂ x) :=
  ⟨h₁.continuous.sub h₂.continuous, fun x v ↦ (h₁.hasDerivAt x v).sub (h₂.hasDerivAt x v),
    fun v ↦ (h₁.continuous_apply v).sub (h₂.continuous_apply v)⟩

/-- Scalar-multiplication closure (`a • φ`) of
`PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`. -/
theorem HasWeakStarGateauxDeriv.const_smul (h : HasWeakStarGateauxDeriv φ dφ) (a : ℝ) :
    HasWeakStarGateauxDeriv (fun x ↦ a • φ x) (fun x ↦ a • dφ x) :=
  ⟨h.continuous.const_smul a, fun x v ↦ (h.hasDerivAt x v).const_smul a, fun v ↦ by
    change Continuous (fun x ↦ a * dφ x v); exact continuous_const.mul (h.continuous_apply v)⟩

/-- Real multiplication closure (`a * φ`) of
`PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`. -/
theorem HasWeakStarGateauxDeriv.const_mul (h : HasWeakStarGateauxDeriv φ dφ) (a : ℝ) :
    HasWeakStarGateauxDeriv (fun x ↦ a * φ x) (fun x ↦ a • dφ x) := h.const_smul a

theorem HasWeakStarGateauxDeriv.add_const (h : HasWeakStarGateauxDeriv φ dφ) (c : ℝ) :
    HasWeakStarGateauxDeriv (fun x ↦ φ x + c) dφ :=
  ⟨h.continuous.add continuous_const, fun x v ↦ (h.hasDerivAt x v).add_const c, h.continuous_apply⟩
end GateauxAPI

private lemma hasDerivAt_line_of_differentiableAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : F → ℝ} {x : F} (hd : DifferentiableAt ℝ φ x) (v : F) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (fderiv ℝ φ x v) 0 :=
  (by simpa only [zero_smul, add_zero] using hd.hasFDerivAt :
    HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v)).comp_hasDerivAt 0
    (by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

/-- Every $C^1$ functional on a real normed space has weak*-continuous Gâteaux derivative equal
to `fderiv ℝ φ`. -/
theorem ContDiff.hasWeakStarGateauxDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → ℝ} (hφ : ContDiff ℝ 1 φ) : HasWeakStarGateauxDeriv φ (fderiv ℝ φ) :=
  ⟨hφ.continuous, fun x v ↦ hasDerivAt_line_of_differentiableAt (hφ.differentiable one_ne_zero x) v,
    fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv one_ne_zero)⟩

/-- At any point of Fréchet differentiability, a weak*-continuous Gâteaux derivative coincides
with `fderiv ℝ φ x`. -/
theorem HasWeakStarGateauxDeriv.eq_fderiv_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → ℝ} {dφ : F → (F →L[ℝ] ℝ)} (h : HasWeakStarGateauxDeriv φ dφ) {x : F}
    (hd : DifferentiableAt ℝ φ x) : dφ x = fderiv ℝ φ x := by
  ext v; exact (h.hasDerivAt x v).unique (hasDerivAt_line_of_differentiableAt hd v)

/-- A sequence `u : ℕ → E` is a *Cerami sequence for `(φ, dφ)` at level `c`* if `φ (u n) → c` and
`(1 + ‖u n‖) * ‖dφ (u n)‖ → 0` as `n → ∞`. -/
def IsCeramiSeqAt (φ : E → ℝ) (dφ : E → (E →L[ℝ] ℝ)) (c : ℝ) (u : ℕ → E) : Prop :=
  Tendsto (φ ∘ u) atTop (𝓝 c) ∧ Tendsto (fun n ↦ (1 + ‖u n‖) * ‖dφ (u n)‖) atTop (𝓝 0)

theorem isCeramiSeqAt_def (φ : E → ℝ) (dφ : E → (E →L[ℝ] ℝ)) (c : ℝ) (u : ℕ → E) :
    IsCeramiSeqAt φ dφ c u = (Tendsto (φ ∘ u) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ (1 + ‖u n‖) * ‖dφ (u n)‖) atTop (𝓝 0)) := by rfl

@[simp, grind =] theorem isCeramiSeqAt_iff {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} {c : ℝ} {u : ℕ → E} :
    IsCeramiSeqAt φ dφ c u ↔ Tendsto (φ ∘ u) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ (1 + ‖u n‖) * ‖dφ (u n)‖) atTop (𝓝 0) := by exact Iff.rfl

section CeramiSeqAPI
variable {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} {c c₁ c₂ : ℝ} {u : ℕ → E}
theorem IsCeramiSeqAt.tendsto_apply (hu : IsCeramiSeqAt φ dφ c u) :
    Tendsto (φ ∘ u) atTop (𝓝 c) := hu.1

theorem IsCeramiSeqAt.tendsto_cerami_norm (hu : IsCeramiSeqAt φ dφ c u) :
    Tendsto (fun n ↦ (1 + ‖u n‖) * ‖dφ (u n)‖) atTop (𝓝 0) := hu.2

/-- Along a Cerami sequence, `‖dφ (u n)‖ → 0`. -/
theorem IsCeramiSeqAt.tendsto_norm_deriv (hu : IsCeramiSeqAt φ dφ c u) :
    Tendsto (fun n ↦ ‖dφ (u n)‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.2 (fun _ ↦ norm_nonneg _)
    fun n ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (u n)])

/-- Along a Cerami sequence, `dφ (u n) → 0` in the dual operator-norm topology. -/
theorem IsCeramiSeqAt.tendsto_deriv (hu : IsCeramiSeqAt φ dφ c u) :
    Tendsto (fun n ↦ dφ (u n)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr hu.tendsto_norm_deriv

/-- Along a Cerami sequence, the radial pairing `dφ (u n) (u n)` converges to `0`. -/
theorem IsCeramiSeqAt.tendsto_apply_self (hu : IsCeramiSeqAt φ dφ c u) :
    Tendsto (fun n ↦ dφ (u n) (u n)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.2 (fun _ ↦ norm_nonneg _)
      fun n ↦ ((dφ (u n)).le_opNorm (u n)).trans (by nlinarith [norm_nonneg (dφ (u n))]))

/-- Along a Cerami sequence, `dφ (u n) v → 0` for every fixed direction `v : E`. -/
theorem IsCeramiSeqAt.tendsto_apply_const (hu : IsCeramiSeqAt φ dφ c u) (v : E) :
    Tendsto (fun n ↦ dφ (u n) v) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_apply] using
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto 0).comp hu.tendsto_deriv

theorem IsCeramiSeqAt.level_unique (h₁ : IsCeramiSeqAt φ dφ c₁ u) (h₂ : IsCeramiSeqAt φ dφ c₂ u) :
    c₁ = c₂ := tendsto_nhds_unique h₁.1 h₂.1

/-- Every strictly increasing subsequence of a Cerami sequence at level `c` is again a Cerami
sequence at level `c`. -/
theorem IsCeramiSeqAt.comp_strictMono (hu : IsCeramiSeqAt φ dφ c u) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : IsCeramiSeqAt φ dφ c (u ∘ σ) :=
  ⟨hu.1.comp hσ.tendsto_atTop, hu.2.comp hσ.tendsto_atTop⟩
end CeramiSeqAPI

/-- Every Cerami sequence for `(φ, fderiv ℝ φ)` at level `c` is a Palais--Smale sequence at `c`. -/
theorem IsCeramiSeqAt.isPalaisSmaleSeqAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → ℝ} {c : ℝ} {u : ℕ → F} (hu : IsCeramiSeqAt φ (fderiv ℝ φ) c u) :
    IsPalaisSmaleSeqAt φ c u := isPalaisSmaleSeqAt_iff.mpr ⟨hu.tendsto_apply, hu.tendsto_norm_deriv⟩
end WeakStarGateauxAndCerami

/-! ### Weighted tent pseudogradient and weak*-continuous steepest descent -/

section WeightedTentAndDescent

private lemma exists_weighted_descent_dir {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {x : E} {m : ℝ} (hm : 0 < m) (hL : m < (1 + ‖x‖) * ‖L‖) :
    ∃ (η : ℝ) (v : E), 0 < η ∧ ‖v‖ ≤ 1 + ‖x‖ - η ∧ L v < -m := by
  have hx : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL_pos : 0 < ‖L‖ := by
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hx.le hle]
  let η : ℝ := min (1 / 4) (((1 + ‖x‖) * ‖L‖ - m) / (2 * ‖L‖))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hL) (by positivity))
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hc : 0 < 1 + ‖x‖ - η := by linarith [norm_nonneg x]
  have hη_mul : η * ‖L‖ < (1 + ‖x‖) * ‖L‖ - m := by
    have hle : η ≤ ((1 + ‖x‖) * ‖L‖ - m) / (2 * ‖L‖) := min_le_right _ _
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * ‖L‖)).mp hle, sub_pos.mpr hL]
  have hex : ∃ w : E, ‖w‖ ≤ 1 ∧ L w < -(m / (1 + ‖x‖ - η)) := by
    by_contra! h
    refine ((div_lt_iff₀ hc).mpr (by linarith)).not_ge
      (L.opNorm_le_of_unit_norm (div_pos hm hc).le fun w hw ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h w hw.le, by linarith [h (-w) (by simpa only [norm_neg] using hw.le), map_neg L w]⟩
  obtain ⟨w, hw_norm, hw_lt⟩ := hex
  exact ⟨η, (1 + ‖x‖ - η) • w, hη, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]; exact mul_le_of_le_one_right hc.le hw_norm, by
    rw [map_smul, smul_eq_mul]
    simpa only [mul_neg, mul_div_cancel₀ _ hc.ne'] using mul_lt_mul_of_pos_left hw_lt hc⟩

/-- **Weighted partition-of-unity tent pseudogradient lemma.** On a pseudometric space `K`, given
closed `K₀ ⊆ K`, compact `A ⊆ K` disjoint from `K₀`, continuous `γ₀ : C(K, E)`, a weak*-continuous
map `dφ : E → (E →L[ℝ] ℝ)`, and `m > 0` with `m < (1 + ‖γ₀ u‖) * ‖dφ (γ₀ u)‖` on `A`, there exists
a finite-rank continuous field `W : C(K, E)` vanishing on `K₀` with `‖W w‖ ≤ 1 + ‖γ₀ w‖` and
`dφ (γ₀ w) (W w) ≤ 0` on `K`, `dφ (γ₀ w) (W w) ≤ -m` on `A`, and finite-sum representation
`W w = ∑ u ∈ s, α u w • v u` with continuous scalar weights `α u : C(K, ℝ)`. -/
theorem exists_weighted_tent_pseudogradient {K E : Type*} [PseudoMetricSpace K]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K₀ A : Set K} (hK₀ : IsClosed K₀)
    (hA : IsCompact A) (hdisj : Disjoint A K₀) (γ₀ : C(K, E)) {dφ : E → (E →L[ℝ] ℝ)}
    (hdφ : ∀ v : E, Continuous (fun x : E ↦ dφ x v)) {m : ℝ} (hm : 0 < m)
    (hnorm : ∀ u ∈ A, m < (1 + ‖γ₀ u‖) * ‖dφ (γ₀ u)‖) :
    ∃ (W : C(K, E)) (s : Finset K) (α : K → C(K, ℝ)) (v : K → E),
      (∀ w : K, W w = ∑ u ∈ s, α u w • v u) ∧ (∀ w ∈ K₀, W w = 0) ∧
      (∀ w : K, ‖W w‖ ≤ 1 + ‖γ₀ w‖) ∧ (∀ w : K, dφ (γ₀ w) (W w) ≤ 0) ∧
      ∀ w ∈ A, dφ (γ₀ w) (W w) ≤ -m := by
  classical
  have hlocal (u : K) : ∃ (v : E) (r : ℝ), 0 < r ∧ (u ∈ A → Metric.ball u r ⊆ K₀ᶜ ∧
      (∀ w ∈ Metric.ball u r, ‖v‖ ≤ 1 + ‖γ₀ w‖) ∧ ∀ w ∈ Metric.ball u r, dφ (γ₀ w) v < -m) := by
    by_cases hu : u ∈ A
    · obtain ⟨η, v, hη, hv_norm, hv_lt⟩ := exists_weighted_descent_dir hm (hnorm u hu)
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.isOpen_iff.mp hK₀.isOpen_compl u (Disjoint.subset_compl_right hdisj hu)
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp
        (isOpen_lt ((hdφ v).comp γ₀.continuous) continuous_const) u hv_lt
      have hopen_γ : IsOpen {w : K | ‖γ₀ w - γ₀ u‖ < η} :=
        isOpen_lt (γ₀.continuous.sub continuous_const).norm continuous_const
      obtain ⟨r₃, hr₃, hball₃⟩ := Metric.isOpen_iff.mp hopen_γ u (by simpa using hη)
      refine ⟨v, min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun _ ↦
        ⟨(Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, fun w hw ↦ ?_, fun w hw ↦
          hball₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)⟩⟩
      have hclose : ‖γ₀ w - γ₀ u‖ < η :=
        hball₃ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)
      have htri : ‖γ₀ u‖ ≤ ‖γ₀ w‖ + ‖γ₀ w - γ₀ u‖ := by
        rw [norm_sub_rev]; simpa only [add_sub_cancel] using norm_add_le (γ₀ w) (γ₀ u - γ₀ w)
      linarith
    · exact ⟨0, 1, one_pos, fun h ↦ (hu h).elim⟩
  choose v r hr_pos hball using hlocal
  obtain ⟨b, hbA, hb_fin, hA_sub⟩ := hA.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball)
    fun u hu ↦ mem_biUnion hu (Metric.mem_ball_self (half_pos (hr_pos u)))
  let s : Finset K := hb_fin.toFinset
  let S : K → ℝ := fun w ↦ ∑ u ∈ s, tentFunction u (r u) w
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hS_nonneg (w : K) : 0 ≤ S w := Finset.sum_nonneg fun u _ ↦ tentFunction_nonneg u (r u) w
  let D : K → ℝ := fun w ↦ max (1 / 2 : ℝ) (S w)
  have hD_pos (w : K) : 0 < D w := lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2 : ℝ) (S w))
  let α : K → C(K, ℝ) := fun u ↦ ⟨fun w ↦ (D w)⁻¹ * tentFunction u (r u) w,
    ((continuous_const.max hS_cont).inv₀ fun w ↦ (hD_pos w).ne').mul
      (tentFunction u (r u)).continuous⟩
  let W : C(K, E) := ⟨fun w ↦ ∑ u ∈ s, α u w • v u, by fun_prop⟩
  have hW_eq (w : K) : W w = (D w)⁻¹ • ∑ u ∈ s, tentFunction u (r u) w • v u := by
    change ∑ u ∈ s, ((D w)⁻¹ * tentFunction u (r u) w) • v u = _
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun u _ ↦ mul_smul _ _ _
  have hdW (w : K) : dφ (γ₀ w) (W w) ≤ -m * ((D w)⁻¹ * S w) := by
    rw [hW_eq w, map_smul, map_sum, smul_eq_mul]
    have hsum : ∑ u ∈ s, dφ (γ₀ w) (tentFunction u (r u) w • v u) ≤ (-m) * S w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [map_smul, smul_eq_mul]; have huA : u ∈ A := hbA (hb_fin.mem_toFinset.mp hu)
      by_cases hdist : dist w u < r u
      · nlinarith [(hball u huA).2.2 w (Metric.mem_ball.mpr hdist), tentFunction_nonneg u (r u) w]
      · rw [tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp hdist)]; simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr (hD_pos w)).le).trans_eq (by ring)
  refine ⟨W, s, α, v, fun _ ↦ rfl, ?_, ?_,
    fun w ↦ (hdW w).trans (by nlinarith [mul_nonneg (inv_pos.mpr (hD_pos w)).le (hS_nonneg w)]), ?_⟩
  · intro w hw; rw [hW_eq w, Finset.sum_eq_zero fun u hu ↦ ?_, smul_zero]
    have hnb : w ∉ Metric.ball u (r u) :=
      fun hm_b ↦ (hball u (hbA (hb_fin.mem_toFinset.mp hu))).1 hm_b hw
    rw [tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp (Metric.mem_ball.not.mp hnb)),
      zero_smul]
  · intro w; rw [hW_eq w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hD_pos w))]
    have hsum_norm : ‖∑ u ∈ s, tentFunction u (r u) w • v u‖ ≤ S w * (1 + ‖γ₀ w‖) := by
      rw [Finset.sum_mul]; refine (norm_sum_le s _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tentFunction_nonneg u (r u) w)]
      by_cases hdist : dist w u < r u
      · exact mul_le_mul_of_nonneg_left
          ((hball u (hbA (hb_fin.mem_toFinset.mp hu))).2.1 w (Metric.mem_ball.mpr hdist))
          (tentFunction_nonneg u (r u) w)
      · rw [tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp hdist)]; simp
    exact (mul_le_mul_of_nonneg_left (hsum_norm.trans (mul_le_mul_of_nonneg_right
      (le_max_right (1 / 2) (S w)) (by linarith [norm_nonneg (γ₀ w)])))
      (inv_pos.mpr (hD_pos w)).le).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ (hD_pos w).ne', one_mul])
  · intro w hw
    obtain ⟨u₀, hu₀_mem⟩ := mem_iUnion.mp (hA_sub hw)
    obtain ⟨hu₀_b, hu₀_ball⟩ := mem_iUnion.mp hu₀_mem
    have hhalf : 1 / 2 ≤ S w :=
      (one_half_le_tentFunction_of_dist_lt (hr_pos u₀) (Metric.mem_ball.mp hu₀_ball)).trans
        (Finset.single_le_sum (fun u _ ↦ tentFunction_nonneg u (r u) w)
          (hb_fin.mem_toFinset.mpr hu₀_b))
    have hcancel : (D w)⁻¹ * S w = 1 := by
      rw [show D w = S w from max_eq_right hhalf]; exact inv_mul_cancel₀ (by linarith)
    simpa only [hcancel, mul_one] using hdW w

/-- **Weak*-continuous Gâteaux steepest-descent deformation step.** On nonempty compact `K`, for
`φ : E → ℝ` with `HasWeakStarGateauxDeriv φ dφ`, `γ₀, W : C(K, E)` with finite-rank decomposition
`W w = ∑ u ∈ s, α u w • v u`, and `δ > 0`: if `dφ (γ₀ w) (W w) ≤ 0` on `K` and
`dφ (γ₀ w) (W w) ≤ -(3 / 2) * δ` whenever `pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ w)`, then there exists
`t ∈ (0, 1 / 10]` with `pathSupremum φ (γ₀ + t • W) ≤ pathSupremum φ γ₀ - (5 / 4) * δ * t`. -/
theorem exists_pathSupremum_add_smul_le_of_hasWeakStarGateauxDeriv {K E : Type*}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} (hφ : HasWeakStarGateauxDeriv φ dφ) {γ₀ W : C(K, E)}
    {s : Finset K} {α : K → C(K, ℝ)} {v : K → E} (hW_sum : ∀ w : K, W w = ∑ u ∈ s, α u w • v u)
    {δ : ℝ} (hδ : 0 < δ) (hdesc : ∀ w : K, dφ (γ₀ w) (W w) ≤ 0)
    (hsteep : ∀ w : K, pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ w) → dφ (γ₀ w) (W w) ≤ -(3 / 2) * δ) :
    ∃ t > 0, t ≤ 1 / 10 ∧
      pathSupremum φ (γ₀ + t • W) ≤ pathSupremum φ γ₀ - (5 / 4) * δ * t := by
  classical
  let P := K × Icc (0 : ℝ) 1; let ⟨w₀⟩ := ‹Nonempty K›
  let F : ℝ → P → ℝ := fun t p ↦
    dφ (γ₀ p.1 + (t * (p.2 : ℝ)) • W p.1) (W p.1) - dφ (γ₀ p.1) (W p.1)
  have hγ_proj : Continuous (fun q : ℝ × P ↦ γ₀ q.2.1) :=
    γ₀.continuous.comp (continuous_fst.comp continuous_snd)
  have hpt : Continuous (fun q : ℝ × P ↦ γ₀ q.2.1 + (q.1 * (q.2.2 : ℝ)) • W q.2.1) :=
    hγ_proj.add ((continuous_fst.mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))).smul
        (W.continuous.comp (continuous_fst.comp continuous_snd)))
  have hcont_eval (p_map : ℝ × P → E) (hp : Continuous p_map) :
      Continuous (fun q : ℝ × P ↦ dφ (p_map q) (W q.2.1)) := by
    rw [show (fun q : ℝ × P ↦ dφ (p_map q) (W q.2.1)) =
      fun q ↦ ∑ u ∈ s, α u q.2.1 * dφ (p_map q) (v u) from funext fun q ↦ by
        rw [hW_sum q.2.1, map_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, smul_eq_mul]]
    refine Finset.induction_on s continuous_const fun u t hu ih ↦ ?_
    rw [show (fun q : ℝ × P ↦ ∑ x ∈ insert u t, α x q.2.1 * dφ (p_map q) (v x)) =
      fun q ↦ α u q.2.1 * dφ (p_map q) (v u) + ∑ x ∈ t, α x q.2.1 * dφ (p_map q) (v x) from
      funext fun _ ↦ Finset.sum_insert hu]
    exact (((α u).continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((hφ.continuous_apply (v u)).comp hp)).add ih
  have hF_cont : Continuous ↿F := (hcont_eval _ hpt).sub (hcont_eval _ hγ_proj)
  let ω : ℝ → ℝ := fun t ↦ sSup (F t '' univ)
  have hω0 : ω 0 = 0 := by
    have himg : F 0 '' univ = {0} := Set.ext fun y ↦ by
      simp only [F, zero_mul, zero_smul, add_zero, sub_self, mem_image, mem_univ, true_and,
        mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(w₀, ⟨0, left_mem_Icc.mpr zero_le_one⟩), hy.symm⟩⟩
    change sSup (F 0 '' univ) = 0; rw [himg, csSup_singleton]
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.eventually_nhds_iff.mp <|
    ((isCompact_univ.continuous_sSup hF_cont).tendsto 0).eventually
      (gt_mem_nhds (by rw [hω0]; positivity : ω 0 < (1 / 4) * δ))
  let t : ℝ := min (min (r / 2) (δ / 2)) (1 / 10)
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hr_pos) (half_pos hδ)) (by norm_num)
  have hωt : ω t < (1 / 4) * δ := hr_lt <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_pos)
  have hFt_le (w : K) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      dφ (γ₀ w + (t * τ) • W w) (W w) ≤ dφ (γ₀ w) (W w) + (1 / 4) * δ := by
    have hlt := (le_csSup (isCompact_univ.image (hF_cont.comp (Continuous.prodMk_right t))).bddAbove
      (mem_image_of_mem (F t) (mem_univ (w, ⟨τ, hτ⟩)))).trans_lt hωt
    dsimp only [F] at hlt; linarith
  refine ⟨t, ht_pos, min_le_right _ _, (pathSupremum_le_iff hφ.continuous).mpr fun w ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ φ (γ₀ w + (t * u) • W w)
  have hg_deriv (u : ℝ) : HasDerivAt g (t * dφ (γ₀ w + (t * u) • W w) (W w)) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ t * x) t u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul t
    simpa only [g, Function.comp_def, mul_comm] using
      (hφ.hasDerivAt_line (γ₀ w) (W w) (t * u)).comp u hlin
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun u ↦ t * dφ (γ₀ w + (t * u) • W w) (W w)) zero_lt_one
    (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hg_deriv u)
  have hstep : φ ((γ₀ + t • W) w) ≤ φ (γ₀ w) + t * (dφ (γ₀ w) (W w) + (1 / 4) * δ) := by
    have hg1 : g 1 = φ ((γ₀ + t • W) w) := by
      simp [g, add_apply, smul_apply]
    have hg0 : g 0 = φ (γ₀ w) := by simp [g]
    linarith [hslope, mul_le_mul_of_nonneg_left (hFt_le w τ (Ioo_subset_Icc_self hτ)) ht_pos.le]
  by_cases hnear : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ w)
  · nlinarith [hsteep w hnear, le_pathSupremum hφ.continuous γ₀ w]
  · push Not at hnear
    nlinarith [hdesc w, (min_le_left (min (r / 2) (δ / 2)) (1 / 10)).trans (min_le_right _ _)]
end WeightedTentAndDescent

/-! ### Cerami path-space minimax and Mountain Pass theorems -/

section CeramiMinimax
variable {K E : Type*} [PseudoMetricSpace K] [CompactSpace K] [Nonempty K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **General Ekeland--Cerami path-space minimax theorem (quantitative approximate Cerami
points).** Let `E` be a real Banach space, `K` a nonempty compact pseudometric space, `K₀ ⊆ K`
closed, `g₀ : C(K, E)`, and `φ : E → ℝ` satisfy
`PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv φ dφ`. If
`pathSupremum φ '' minimaxPathSpace K₀ g₀` is bounded below and
`φ (g₀ u) < minimaxValue φ K₀ g₀` on `K₀`, then for every `ε > 0` there exists `x : E` with
`|φ x - minimaxValue φ K₀ g₀| ≤ ε` and `(1 + ‖x‖) * ‖dφ x‖ ≤ ε`. -/
theorem exists_approx_cerami_point_minimaxValue {K₀ : Set K} (hK₀ : IsClosed K₀) {g₀ : C(K, E)}
    {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} (hφ : HasWeakStarGateauxDeriv φ dφ)
    (hbdd : BddBelow (pathSupremum φ '' minimaxPathSpace K₀ g₀))
    (hboundary : ∀ u ∈ K₀, φ (g₀ u) < minimaxValue φ K₀ g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, |φ x - minimaxValue φ K₀ g₀| ≤ ε ∧ (1 + ‖x‖) * ‖dφ x‖ ≤ ε := by
  let c : ℝ := minimaxValue φ K₀ g₀; by_contra! hno
  obtain ⟨ε₀, hε₀, hgap⟩ : ∃ ε₀ > 0, ∀ u ∈ K₀, φ (g₀ u) ≤ c - ε₀ := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨u_max, hu_mem, hu_max⟩ :=
        hK₀.isCompact.exists_isMaxOn hne (hφ.continuous.comp g₀.continuous).continuousOn
      exact ⟨c - φ (g₀ u_max), sub_pos.mpr (hboundary u_max hu_mem), fun u hu ↦ by
        linarith [show φ (g₀ u) ≤ φ (g₀ u_max) from isMaxOn_iff.mp hu_max u hu]⟩
    · exact ⟨1, one_pos, fun u hu ↦ (hne ⟨u, hu⟩).elim⟩
  let η : ℝ := min (ε / 2) (ε₀ / 2); have hη : 0 < η := lt_min (half_pos hε) (half_pos hε₀)
  let δ : ℝ := min (ε / 2) √η; have hδ : 0 < δ := lt_min (half_pos hε) (Real.sqrt_pos.mpr hη)
  have hδ_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_sq : δ ^ 2 ≤ η :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq (Real.sq_sqrt hη.le)
  have hδ_eps : δ ^ 2 ≤ ε / 2 := hδ_sq.trans (min_le_left _ _)
  have hδ_gap : δ ^ 2 ≤ ε₀ / 2 := hδ_sq.trans (min_le_right _ _)
  let e : E ≃ₜ WithCeramiDist E := equivWithCeramiDist
  let toC : C(K, E) → C(K, WithCeramiDist E) := fun γ ↦ (⟨e, e.continuous⟩ : C(E, _)).comp γ
  let ofC : C(K, WithCeramiDist E) → C(K, E) :=
    fun γ ↦ (⟨e.symm, e.symm.continuous⟩ : C(_, E)).comp γ
  have hof_to (γ : C(K, E)) : ofC (toC γ) = γ := by ext u; exact e.left_inv (γ u)
  let C_cer : Set C(K, WithCeramiDist E) := minimaxPathSpace K₀ (toC g₀)
  let Ψ : C(K, WithCeramiDist E) → ℝ := pathSupremum (φ ∘ e.symm)
  have hΨ_eq (γ : C(K, WithCeramiDist E)) : Ψ γ = pathSupremum φ (ofC γ) := rfl
  have hmem_C {γ : C(K, WithCeramiDist E)} : γ ∈ C_cer ↔ ofC γ ∈ minimaxPathSpace K₀ g₀ := by
    simp only [C_cer, mem_minimaxPathSpace_iff, toC, ofC, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    exact ⟨fun h u hu ↦ by rw [h u hu, e.symm_apply_apply],
      fun h u hu ↦ by rw [← h u hu, e.apply_symm_apply]⟩
  have himg_eq : Ψ '' C_cer = pathSupremum φ '' minimaxPathSpace K₀ g₀ := Set.ext fun y ↦
    ⟨fun ⟨γ, hγ, hy⟩ ↦ ⟨ofC γ, hmem_C.mp hγ, (hΨ_eq γ).symm.trans hy⟩,
      fun ⟨γ, hγ, hy⟩ ↦ ⟨toC γ, hmem_C.mpr (by rwa [hof_to]), by rw [hΨ_eq, hof_to, hy]⟩⟩
  have hbdd_C : BddBelow (Ψ '' C_cer) := himg_eq ▸ hbdd
  have hΨ_cont : Continuous Ψ := continuous_pathSupremum (hφ.continuous.comp e.symm.continuous)
  obtain ⟨η_init, hη_init, -⟩ :=
    exists_isApproxMinOn (nonempty_minimaxPathSpace K₀ (toC g₀)) hbdd_C (sq_pos_of_pos hδ)
  obtain ⟨η₀, hη₀_mem, hη₀_le, -, hη₀_ek⟩ :=
    hη_init.exists_ekeland (isClosed_minimaxPathSpace K₀ (toC g₀))
      (hΨ_cont.lowerSemicontinuous.lowerSemicontinuousOn _) hbdd_C (sq_pos_of_pos hδ) hδ
  have hslope : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ.ne']
  rw [hslope] at hη₀_le
  let γ₀ : C(K, E) := ofC η₀; have hγ₀_mem : γ₀ ∈ minimaxPathSpace K₀ g₀ := hmem_C.mp hη₀_mem
  have hc_le : c ≤ pathSupremum φ γ₀ := minimaxValue_le_pathSupremum hbdd hγ₀_mem
  have hγ₀_up : pathSupremum φ γ₀ ≤ c + δ ^ 2 := by
    have h1 := hη_init.le_sInf_add; rw [himg_eq, ← minimaxValue_def] at h1
    have h2 : pathSupremum φ γ₀ = Ψ η₀ := rfl
    linarith [mul_nonneg hδ.le (dist_nonneg (x := η₀) (y := η_init))]
  let A : Set K := {u : K | pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ u)}
  have hA_disj : Disjoint A K₀ := disjoint_left.mpr fun u huA huK₀ ↦ by
    have h1 : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ u) := huA
    have h2 : φ (γ₀ u) = φ (g₀ u) := by rw [mem_minimaxPathSpace_iff.mp hγ₀_mem u huK₀]
    linarith [hgap u huK₀]
  have hA_grad (u : K) (hu : u ∈ A) : (3 / 2) * δ < (1 + ‖γ₀ u‖) * ‖dφ (γ₀ u)‖ := by
    have hlow : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ u) := hu
    have hhigh : φ (γ₀ u) ≤ pathSupremum φ γ₀ := le_pathSupremum hφ.continuous γ₀ u
    linarith [hno (γ₀ u) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  obtain ⟨W, s, α, v, hW_sum, hW_K₀, hW_norm, hW_desc, hW_steep⟩ :=
    exists_weighted_tent_pseudogradient hK₀
      (isClosed_le continuous_const (hφ.continuous.comp γ₀.continuous)).isCompact hA_disj γ₀
      hφ.continuous_apply (by positivity) hA_grad
  obtain ⟨t, ht_pos, ht_tenth, ht_deform⟩ :=
    exists_pathSupremum_add_smul_le_of_hasWeakStarGateauxDeriv hφ hW_sum hδ hW_desc
      fun w hw ↦ by linarith [hW_steep w hw]
  let γ₁ : C(K, E) := γ₀ + t • W; let η₁ : C(K, WithCeramiDist E) := toC γ₁
  have hη₁_mem : η₁ ∈ C_cer := hmem_C.mpr <| by
    rw [hof_to]; exact add_smul_mem_minimaxPathSpace hγ₀_mem hW_K₀ t
  have hdist : dist η₁ η₀ ≤ (10 / 9 : ℝ) * t := by
    have hfrac : t / (1 - t) ≤ (10 / 9 : ℝ) * t := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    refine ((ContinuousMap.dist_le (div_nonneg ht_pos.le (by linarith))).mpr fun w ↦ ?_).trans hfrac
    change ceramiDist (γ₀ w + t • W w) (γ₀ w) ≤ t / (1 - t); rw [ceramiDist_comm]
    refine ceramiDist_add_le_div ht_pos.le (by linarith) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_le_mul_of_nonneg_left (hW_norm w) ht_pos.le
  have hek : pathSupremum φ γ₀ ≤ pathSupremum φ γ₁ + δ * dist η₁ η₀ := by
    have hΨ1 : Ψ η₁ = pathSupremum φ γ₁ := by rw [hΨ_eq, hof_to]
    rw [← hΨ_eq η₀, ← hΨ1]
    rcases eq_or_ne η₁ η₀ with heq | hne
    · rw [heq]; simp
    · have hlt := hη₀_ek η₁ hη₁_mem hne; rw [hslope] at hlt; exact hlt.le
  nlinarith [mul_le_mul_of_nonneg_left hdist hδ.le, mul_pos hδ ht_pos]

/-- **General Ekeland--Cerami path-space minimax theorem (Cerami sequence existence).** Under the
hypotheses of `PaperLib.Analysis.CalculusOfVariations.exists_approx_cerami_point_minimaxValue`,
`(φ, dφ)` admits a Cerami sequence at the minimax level `minimaxValue φ K₀ g₀`. -/
theorem exists_isCeramiSeqAt_minimaxValue {K₀ : Set K} (hK₀ : IsClosed K₀) {g₀ : C(K, E)}
    {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} (hφ : HasWeakStarGateauxDeriv φ dφ)
    (hbdd : BddBelow (pathSupremum φ '' minimaxPathSpace K₀ g₀))
    (hboundary : ∀ u ∈ K₀, φ (g₀ u) < minimaxValue φ K₀ g₀) :
    ∃ u : ℕ → E, IsCeramiSeqAt φ dφ (minimaxValue φ K₀ g₀) u := by
  choose u hu_val hu_cer using fun n : ℕ ↦ exists_approx_cerami_point_minimaxValue hK₀ hφ hbdd
    hboundary (ε := ((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  exact ⟨u, isCeramiSeqAt_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ mul_nonneg (by linarith [norm_nonneg (u n)]) (norm_nonneg _)) hu_cer⟩⟩
end CeramiMinimax

section CeramiMountainPass
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma boundary_lt_mountainPassLevel {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : Continuous φ) :
    ∀ t ∈ mountainPassBoundary, φ (straightLinePath e t) < originMountainPassLevel φ e := by
  have hpos := hmp.mountainPassLevel_pos hφ
  obtain ⟨-, -, -, h0, he, -⟩ := hasMountainPassGeometry_iff.mp hmp
  intro t ht; rcases mem_mountainPassBoundary_iff.mp ht with ht0 | ht1
  · rw [straightLinePath_apply, ht0, zero_smul]; exact h0.trans_lt hpos
  · rw [straightLinePath_apply, ht1, one_smul]; exact he.trans_lt hpos

variable [CompleteSpace E]

/-- **Ghoussoub--Preiss / Cerami Mountain Pass theorem (quantitative approximate Cerami points).**
For a real Banach space `E`, `φ : E → ℝ` with `HasWeakStarGateauxDeriv φ dφ` and
`HasMountainPassGeometry φ e ρ α`, every `ε > 0` admits `u : E` with
`|φ u - originMountainPassLevel φ e| ≤ ε` and `(1 + ‖u‖) * ‖dφ u‖ ≤ ε`. -/
theorem HasMountainPassGeometry.exists_approx_cerami_point {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)}
    {e : E} {ρ α : ℝ} (hmp : HasMountainPassGeometry φ e ρ α) (hφ : HasWeakStarGateauxDeriv φ dφ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, |φ u - originMountainPassLevel φ e| ≤ ε ∧ (1 + ‖u‖) * ‖dφ u‖ ≤ ε := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  rw [originMountainPassLevel_def]
  exact exists_approx_cerami_point_minimaxValue isClosed_mountainPassBoundary hφ
    (hmp.bddBelow hφ.continuous) (boundary_lt_mountainPassLevel hmp hφ.continuous) hε

/-- **Ghoussoub--Preiss / Cerami Mountain Pass theorem (Cerami sequence for weak*-continuous
Gâteaux differentiable functionals).** Every functional `φ : E → ℝ` on a real Banach space `E`
with `HasWeakStarGateauxDeriv φ dφ` and `HasMountainPassGeometry φ e ρ α` admits a Cerami sequence
at `TauCeti.originMountainPassLevel φ e`. -/
theorem HasMountainPassGeometry.exists_isCeramiSeqAt {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)}
    {e : E} {ρ α : ℝ} (hmp : HasMountainPassGeometry φ e ρ α) (hφ : HasWeakStarGateauxDeriv φ dφ) :
    ∃ u : ℕ → E, IsCeramiSeqAt φ dφ (originMountainPassLevel φ e) u := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  rw [originMountainPassLevel_def]
  exact exists_isCeramiSeqAt_minimaxValue isClosed_mountainPassBoundary hφ
    (hmp.bddBelow hφ.continuous) (boundary_lt_mountainPassLevel hmp hφ.continuous)

/-- **Cerami Mountain Pass theorem for $C^1$ functionals.** Every $C^1$ functional `φ : E → ℝ` on
a real Banach space `E` with `HasMountainPassGeometry φ e ρ α` admits a Cerami sequence for
`(φ, fderiv ℝ φ)` at `TauCeti.originMountainPassLevel φ e`. -/
theorem HasMountainPassGeometry.exists_isCeramiSeqAt_fderiv {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ) :
    ∃ u : ℕ → E, IsCeramiSeqAt φ (fderiv ℝ φ) (originMountainPassLevel φ e) u :=
  HasMountainPassGeometry.exists_isCeramiSeqAt hmp (ContDiff.hasWeakStarGateauxDeriv hφ)
end CeramiMountainPass

/-! ### Domain-authentic positive, negative, and separation witnesses -/

section Witnesses

/-- **Positive witness on `ℝ`.** The quartic functional `φ(x) = x ^ 2 / 2 - x ^ 4 / 4` satisfies
`HasWeakStarGateauxDeriv φ (fderiv ℝ φ)` and `HasMountainPassGeometry φ 2 1 (1 / 4)`, admits a
Cerami sequence at `originMountainPassLevel φ 2`, and has `u_n = 1` as an explicit Cerami sequence
at level `1 / 4`. -/
theorem exists_cerami_mountainPass_witness_real :
    ∃ φ : ℝ → ℝ, HasWeakStarGateauxDeriv φ (fderiv ℝ φ) ∧
      HasMountainPassGeometry φ 2 1 (1 / 4) ∧
      (∃ u : ℕ → ℝ, IsCeramiSeqAt φ (fderiv ℝ φ) (originMountainPassLevel φ 2) u) ∧
      IsCeramiSeqAt φ (fderiv ℝ φ) (1 / 4) (fun _ ↦ (1 : ℝ)) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x ^ 4 / 4
  have hφ_c1 : ContDiff ℝ 1 φ :=
    ((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 4).div_const 4)
  have hmp : HasMountainPassGeometry φ 2 1 (1 / 4) := hasMountainPassGeometry_iff.mpr
    ⟨one_pos, by norm_num, by norm_num, by simp [φ], by norm_num [φ], fun u hu ↦ by
      rw [Real.norm_eq_abs] at hu; have hsq : u ^ 2 = 1 := by nlinarith [sq_abs u]
      dsimp only [φ]; nlinarith⟩
  have hd1 : HasDerivAt φ 0 1 := by
    convert ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).sub
      ((hasDerivAt_pow 4 (1 : ℝ)).div_const 4) using 1; norm_num
  have hfd1 : fderiv ℝ φ 1 = 0 := by rw [hd1.hasFDerivAt.fderiv]; simp
  refine ⟨φ, ContDiff.hasWeakStarGateauxDeriv hφ_c1, hmp,
    HasMountainPassGeometry.exists_isCeramiSeqAt_fderiv hmp hφ_c1,
    isCeramiSeqAt_iff.mpr ⟨?_, by simp only [hfd1, norm_zero, mul_zero]; exact tendsto_const_nhds⟩⟩
  rw [show (φ ∘ fun _ : ℕ ↦ (1 : ℝ)) = fun _ ↦ (1 / 4 : ℝ) from funext fun _ ↦ by
    dsimp only [Function.comp_def, φ]; norm_num]; exact tendsto_const_nhds

/-- **Negative witness for `PaperLib.Analysis.CalculusOfVariations.HasWeakStarGateauxDeriv`.** The
absolute value function `x ↦ |x|` on `ℝ` fails `HasWeakStarGateauxDeriv` for every candidate
derivative map `dφ`. -/
theorem not_hasWeakStarGateauxDeriv_abs_real (dφ : ℝ → (ℝ →L[ℝ] ℝ)) :
    ¬ HasWeakStarGateauxDeriv (fun x : ℝ ↦ |x|) dφ := fun h ↦
  not_differentiableAt_abs_zero (show HasDerivAt (fun t : ℝ ↦ |t|) (dφ 0 1) 0 by
    simpa only [zero_add, smul_eq_mul, mul_one] using h.hasDerivAt 0 1).differentiableAt

/-- **Strict separation of Palais--Smale and Cerami sequences on `ℝ`.** The $C^1$ functional
`ψ(x) = Real.sin x / Real.sqrt (1 + x ^ 2)` along `u n = 2 * Real.pi * (n + 1)` satisfies
`IsPalaisSmaleSeqAt ψ 0 u` while failing `IsCeramiSeqAt ψ (fderiv ℝ ψ) 0 u`. -/
theorem exists_isPalaisSmaleSeqAt_not_isCeramiSeqAt :
    ∃ (ψ : ℝ → ℝ) (u : ℕ → ℝ), ContDiff ℝ 1 ψ ∧ HasWeakStarGateauxDeriv ψ (fderiv ℝ ψ) ∧
      IsPalaisSmaleSeqAt ψ 0 u ∧ ¬ IsCeramiSeqAt ψ (fderiv ℝ ψ) 0 u := by
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2); let ψ : ℝ → ℝ := fun x ↦ Real.sin x / r x
  let u : ℕ → ℝ := fun n ↦ 2 * Real.pi * ((n : ℝ) + 1)
  have hr_pos (x : ℝ) : 0 < r x := Real.sqrt_pos.mpr (by positivity)
  have hr_c1 : ContDiff ℝ 1 r := (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity
  have hψ_c1 : ContDiff ℝ 1 ψ := (Real.contDiff_sin.of_le le_top).div hr_c1 fun x ↦ (hr_pos x).ne'
  have hsin_u (n : ℕ) : Real.sin (u n) = 0 := by
    rw [show u n = 0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; dsimp only [u]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hcos_u (n : ℕ) : Real.cos (u n) = 1 := by
    rw [show u n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; dsimp only [u]; ring,
      Real.cos_nat_mul_two_pi]
  have hderiv_u (n : ℕ) : HasDerivAt ψ (1 / r (u n)) (u n) := by
    convert (Real.hasDerivAt_sin (u n)).div ((hr_c1.differentiable one_ne_zero) (u n)).hasDerivAt
      (hr_pos (u n)).ne' using 1
    rw [hsin_u n, hcos_u n, one_mul, zero_mul, sub_zero, sq, div_mul_eq_div_div,
      div_self (hr_pos (u n)).ne']
  have hnorm_fd (n : ℕ) : ‖fderiv ℝ ψ (u n)‖ = 1 / r (u n) := by
    rw [(hderiv_u n).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hr_pos (u n)))]
  have hu_ge (n : ℕ) : (n : ℝ) + 1 ≤ u n := by
    dsimp only [u]; nlinarith [Real.two_le_pi, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  have hu_one (n : ℕ) : 1 ≤ u n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hu_ge n)
  have hr_ge (n : ℕ) : (n : ℝ) + 1 ≤ r (u n) := by
    simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] using
      Real.sqrt_le_sqrt (by nlinarith [hu_ge n] : ((n : ℝ) + 1) ^ 2 ≤ 1 + (u n) ^ 2)
  have hr_le (n : ℕ) : r (u n) ≤ 2 * u n := by
    simpa only [Real.sqrt_sq (by linarith [hu_one n] : (0 : ℝ) ≤ 2 * u n)] using
      Real.sqrt_le_sqrt (by nlinarith [hu_one n] : 1 + (u n) ^ 2 ≤ (2 * u n) ^ 2)
  refine ⟨ψ, u, hψ_c1, ContDiff.hasWeakStarGateauxDeriv hψ_c1, isPalaisSmaleSeqAt_iff.mpr ⟨?_, ?_⟩,
    fun hcer ↦ ?_⟩
  · rw [show ψ ∘ u = fun _ ↦ (0 : ℝ) from funext fun n ↦ by simp [ψ, hsin_u n]]
    exact tendsto_const_nhds
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [hnorm_fd n]; exact one_div_le_one_div_of_le (by positivity) (hr_ge n)
  · have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hcer.tendsto_cerami_norm fun n ↦ by
      rw [hnorm_fd n, Real.norm_eq_abs, abs_of_pos (by linarith [hu_one n]),
        mul_one_div, le_div_iff₀ (hr_pos (u n))]
      linarith [hr_le n]
    norm_num at hle0
end Witnesses
end PaperLib.Analysis.CalculusOfVariations
