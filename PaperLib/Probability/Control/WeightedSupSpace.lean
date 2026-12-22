/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.WeightedPicard
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted Supremum-Norm Banach Spaces and Monotone Contractive Operators

Domain-agnostic functional-analytic infrastructure for weighted supremum-norm spaces
`B_v(X) = {f : X → ℝ | ∃ C ≥ 0, ∀ x, |f x| ≤ C * v x}` without measurability hypotheses,
canonical weight-scaling isometric isomorphism `B_v(X) ≃ₗᵢ[ℝ] ℓ^∞(X)`, closed-subset Banach
contraction on complete metric spaces, weight-shift and monotone contraction comparison on closed
shift-invariant subsets (Bertsekas's weighted-norm dynamic programming lemma), and quantitative
vanishing-error contractive scalar recurrences.

## Main declarations

* `ProbabilityTheory.WeightedSupFun`: bundled space of real-valued functions `f : X → ℝ` with finite
  weighted supremum norm `sup_x |f x| / v x`, equipped with `FunLike`, `AddCommGroup`, `Module ℝ`,
  `PartialOrder`, `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` (under
  `[MeasureTheory.IsPosWeight v]`), together with `ofFun`, `weightFun`, `norm_def`, `norm_le_iff`,
  `dist_le_iff`, `abs_apply_le_norm_mul`, `abs_sub_le_dist_mul`, `tendsto_apply_of_tendsto`,
  `continuous_apply`, the canonical order-preserving isometric isomorphism `WeightedSupFun.toLp`
  (`WeightedSupFun X v ≃ₗᵢ[ℝ] lp (fun _ : X ↦ ℝ) ⊤`) with `toLp_apply`, `toLp_symm_apply`,
  `toLp_le_iff`, `toLp_symm_le_iff`, the closed convex shift-invariant cone `nonnegSet`
  (`convex_nonnegSet`, `add_smul_weightFun_mem_nonnegSet`, `isClosed_nonnegSet`), and pointwise
  order-limit preservation (`le_of_tendsto_of_tendsto`, `le_of_tendsto_of_tendsto_nat`).
* `ProbabilityTheory.closedContractingFixedPoint`,
  `ProbabilityTheory.dist_iterate_closedContractingFixedPoint_le`,
  `ProbabilityTheory.apriori_dist_iterate_closedContractingFixedPoint_le`,
  `ProbabilityTheory.dist_closedContractingFixedPoint_le`,
  `ProbabilityTheory.existsUnique_fixedPoint_of_contractingOn_closed`: Banach fixed-point theorem
  for a `ρ`-contraction (`0 ≤ ρ < 1`) preserving a nonempty closed subset of a complete metric
  space, with geometric, a priori, and a posteriori error bounds, plus normed helpers
  `dist_le_of_norm_sub_le` and `norm_iterate_sub_closedContractingFixedPoint_le`.
* `ProbabilityTheory.WeightedSupFun.iterate_mono_on`,
  `ProbabilityTheory.WeightedSupFun.apply_le_apply_add_smul_weightFun`,
  `ProbabilityTheory.WeightedSupFun.apply_add_smul_weightFun_le`,
  `ProbabilityTheory.WeightedSupFun.iterate_le_iterate_add_smul_weightFun`,
  `ProbabilityTheory.WeightedSupFun.iterate_add_smul_weightFun_le`,
  `ProbabilityTheory.WeightedSupFun.fixedPoint_le_add_div_one_sub_weight_of_le_add`,
  `ProbabilityTheory.WeightedSupFun.fixedPoint_le_of_le_self`,
  `ProbabilityTheory.WeightedSupFun.le_fixedPoint_add_div_one_sub_weight_of_le_apply_add`,
  `ProbabilityTheory.WeightedSupFun.le_fixedPoint_of_self_le`,
  `ProbabilityTheory.WeightedSupFun.fixedPoint_le_fixedPoint_of_le`: weight-shift inequalities and
  monotone contraction comparison on arbitrary nonempty closed shift-invariant subsets `S`.
* `ProbabilityTheory.contractiveErrorSeq`, `ProbabilityTheory.le_pow_mul_add_sum_of_le_mul_add`,
  `ProbabilityTheory.le_pow_mul_add_tail_split_of_le`,
  `ProbabilityTheory.le_pow_mul_add_tail_split_sSup`,
  `ProbabilityTheory.tendsto_zero_of_le_mul_add_vanishing`,
  `ProbabilityTheory.tendsto_contractiveErrorSeq_zero`,
  `ProbabilityTheory.tendsto_sum_pow_mul_vanishing`: discrete convolution, quantitative
  tail-split bounds, and vanishing-limit theorems for scalar contractive recurrences.
* Concrete `[Nontrivial]` witnesses on `ℝ` with weight `x ↦ 1 + x ^ 2`:
  `ProbabilityTheory.WeightedSupFun.sqWeightedSupFun`,
  `ProbabilityTheory.WeightedSupFun.norm_sqWeightedSupFun`,
  `ProbabilityTheory.WeightedSupFun.negOneWeightedSupFun`,
  `ProbabilityTheory.WeightedSupFun.negOneWeightedSupFun_not_mem_nonnegSet`, and
  `ProbabilityTheory.WeightedSupFun.not_weightedSupBounded_pow_four`.

## References

* Shaan Ul Haque, Vivek Borkar, *Concentration bounds for SSP Q-learning for average cost MDPs*,
  arXiv:2206.03328 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

/-! ### Weighted Supremum-Norm Function Space -/

/-- The space of real-valued functions `f : X → ℝ` bounded in magnitude by a nonnegative multiple
of a weight `v : X → ℝ`, i.e. `∃ C ≥ 0, ∀ x, |f x| ≤ C * v x`. -/
structure WeightedSupFun (X : Type*) (v : X → ℝ) where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Uniform weighted growth bound `|toFun x| ≤ C * v x`. -/
  bdd_weighted : ∃ C ≥ 0, ∀ x, |toFun x| ≤ C * v x

namespace WeightedSupFun

section Basic

variable {X : Type*} {v : X → ℝ}

/-- `FunLike` coercion of a `WeightedSupFun` to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (WeightedSupFun X v) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : WeightedSupFun X v} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Equational characterization of the underlying function of a `WeightedSupFun`. -/
theorem toFun_eq_coe (f : WeightedSupFun X v) : f.toFun = f := rfl

/-- Weighted boundedness witness of a `WeightedSupFun`. -/
protected theorem bdd (f : WeightedSupFun X v) : ∃ C ≥ 0, ∀ x, |f x| ≤ C * v x :=
  f.bdd_weighted

/-- Construct a `WeightedSupFun` from a function and an explicit weighted growth bound. -/
def ofFun (f : X → ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * v x) :
    WeightedSupFun X v :=
  ⟨f, ⟨C, hC, hb⟩⟩

/-- Equational unfolding of `ofFun`. -/
theorem ofFun_def (f : X → ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * v x) :
    (ofFun f hC hb : X → ℝ) = f := rfl

@[simp, grind =]
theorem ofFun_apply (f : X → ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * v x) (x : X) :
    ofFun f hC hb x = f x := rfl

/-- The weight function `v` itself viewed as an element of `WeightedSupFun X v`, provided `v` is
pointwise nonnegative. -/
def weightFun (hv : ∀ x, 0 ≤ v x) : WeightedSupFun X v :=
  ⟨v, ⟨1, zero_le_one, fun x ↦ by rw [one_mul, abs_of_nonneg (hv x)]⟩⟩

/-- Equational unfolding of `weightFun`. -/
theorem weightFun_def (hv : ∀ x, 0 ≤ v x) : (weightFun hv : X → ℝ) = v := rfl

@[simp, grind =]
theorem weightFun_apply (hv : ∀ x, 0 ≤ v x) (x : X) : weightFun hv x = v x := rfl

/-- Zero element of `WeightedSupFun X v`. -/
instance instZero : Zero (WeightedSupFun X v) where
  zero := ⟨0, ⟨0, le_rfl, fun x ↦ by simp⟩⟩

@[simp, grind =]
theorem coe_zero (x : X) : ((0 : WeightedSupFun X v) : X → ℝ) x = 0 := rfl

/-- Pointwise negation on `WeightedSupFun X v`. -/
instance instNeg : Neg (WeightedSupFun X v) where
  neg f :=
    ⟨fun x ↦ -f x, by
      obtain ⟨C, hC, hb⟩ := f.bdd
      exact ⟨C, hC, fun x ↦ by simpa only [abs_neg] using hb x⟩⟩

@[simp, grind =]
theorem coe_neg (f : WeightedSupFun X v) (x : X) :
    ((-f : WeightedSupFun X v) : X → ℝ) x = -f x := rfl

/-- Pointwise addition on `WeightedSupFun X v`. -/
instance instAdd : Add (WeightedSupFun X v) where
  add f g :=
    ⟨fun x ↦ f x + g x, by
      obtain ⟨Cf, hCf, hbf⟩ := f.bdd
      obtain ⟨Cg, hCg, hbg⟩ := g.bdd
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
      calc
        |f x + g x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
        _ ≤ Cf * v x + Cg * v x := add_le_add (hbf x) (hbg x)
        _ = (Cf + Cg) * v x := (add_mul Cf Cg (v x)).symm⟩

@[simp, grind =]
theorem coe_add (f g : WeightedSupFun X v) (x : X) :
    ((f + g : WeightedSupFun X v) : X → ℝ) x = f x + g x := rfl

/-- Pointwise subtraction on `WeightedSupFun X v`. -/
instance instSub : Sub (WeightedSupFun X v) where
  sub f g :=
    ⟨fun x ↦ f x - g x, by
      obtain ⟨Cf, hCf, hbf⟩ := f.bdd
      obtain ⟨Cg, hCg, hbg⟩ := g.bdd
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
      calc
        |f x - g x| ≤ |f x| + |g x| := abs_sub (f x) (g x)
        _ ≤ Cf * v x + Cg * v x := add_le_add (hbf x) (hbg x)
        _ = (Cf + Cg) * v x := (add_mul Cf Cg (v x)).symm⟩

@[simp, grind =]
theorem coe_sub (f g : WeightedSupFun X v) (x : X) :
    ((f - g : WeightedSupFun X v) : X → ℝ) x = f x - g x := rfl

/-- Pointwise real scalar multiplication on `WeightedSupFun X v`. -/
instance instSMul : SMul ℝ (WeightedSupFun X v) where
  smul c f :=
    ⟨fun x ↦ c * f x, by
      obtain ⟨C, hC, hb⟩ := f.bdd
      refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
      calc
        |c * f x| = |c| * |f x| := abs_mul c (f x)
        _ ≤ |c| * (C * v x) := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)
        _ = |c| * C * v x := (mul_assoc |c| C (v x)).symm⟩

@[simp, grind =]
theorem coe_smul (c : ℝ) (f : WeightedSupFun X v) (x : X) :
    ((c • f : WeightedSupFun X v) : X → ℝ) x = c * f x := rfl

/-- Additive commutative group structure on `WeightedSupFun X v`. -/
instance instAddCommGroup : AddCommGroup (WeightedSupFun X v) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `WeightedSupFun X v`. -/
instance instModule : Module ℝ (WeightedSupFun X v) where
  one_smul f := ext fun x ↦ one_mul (f x)
  mul_smul a b f := ext fun x ↦ mul_assoc a b (f x)
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add a f g := ext fun x ↦ mul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_mul a b (f x)
  zero_smul f := ext fun x ↦ zero_mul (f x)

/-- Pointwise partial order on `WeightedSupFun X v`. -/
instance instPartialOrder : PartialOrder (WeightedSupFun X v) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := ext fun x ↦ le_antisymm (hfg x) (hgf x)

/-- Pointwise characterization of the partial order on `WeightedSupFun X v`. -/
theorem le_def {f g : WeightedSupFun X v} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- Weighted supremum norm on `WeightedSupFun X v`:
`‖f‖ = sSup (Set.range fun x ↦ |f x| / v x)`. -/
noncomputable instance instNorm : Norm (WeightedSupFun X v) where
  norm f := sSup (Set.range fun x : X ↦ |f x| / v x)

/-- Equational unfolding of the norm on `WeightedSupFun X v`. -/
theorem norm_def (f : WeightedSupFun X v) :
    ‖f‖ = sSup (Set.range fun x : X ↦ |f x| / v x) := rfl

end Basic

section NormedSpace

variable {X : Type*} {v : X → ℝ} [IsPosWeight v]

private theorem bddAbove_range_abs_div_weight (f : WeightedSupFun X v) :
    BddAbove (Set.range fun x : X ↦ |f x| / v x) := by
  obtain ⟨C, -, hb⟩ := f.bdd
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (div_le_iff₀ (isPosWeight_pos v x)).mpr (hb x)

/-- Nonnegativity of the weighted supremum norm (without invoking `NormedAddCommGroup`). -/
theorem norm_nonneg' (f : WeightedSupFun X v) : 0 ≤ ‖f‖ := by
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    have h0 : 0 ≤ |f x| / v x := div_nonneg (abs_nonneg _) (isPosWeight_pos v x).le
    exact h0.trans (le_csSup (bddAbove_range_abs_div_weight f) ⟨x, rfl⟩)
  · rw [norm_def, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hX), Real.sSup_empty]

/-- Pointwise quotient bound `|f x| / v x ≤ ‖f‖`. -/
theorem abs_div_weight_le_norm (f : WeightedSupFun X v) (x : X) :
    |f x| / v x ≤ ‖f‖ :=
  le_csSup (bddAbove_range_abs_div_weight f) ⟨x, rfl⟩

/-- Pointwise weighted growth bound `|f x| ≤ ‖f‖ * v x`. -/
theorem abs_apply_le_norm_mul (f : WeightedSupFun X v) (x : X) :
    |f x| ≤ ‖f‖ * v x :=
  (div_le_iff₀ (isPosWeight_pos v x)).mp (abs_div_weight_le_norm f x)

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` by the pointwise weighted inequality
`∀ x, |f x| ≤ C * v x`. -/
theorem norm_le_iff {f : WeightedSupFun X v} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C * v x := by
  constructor
  · intro h x
    exact (abs_apply_le_norm_mul f x).trans
      (mul_le_mul_of_nonneg_right h (isPosWeight_pos v x).le)
  · intro h
    rw [norm_def]
    refine Real.sSup_le ?_ hC
    rintro _ ⟨x, rfl⟩
    exact (div_le_iff₀ (isPosWeight_pos v x)).mpr (h x)

/-- Upper bound `‖weightFun hv‖ ≤ 1` (valid even when `X` may be empty). -/
theorem norm_weightFun_le (hv : ∀ x, 0 ≤ v x) : ‖weightFun hv‖ ≤ 1 := by
  refine (norm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [weightFun_apply, one_mul, abs_of_nonneg (hv x)]

/-- Exact norm `‖weightFun hv‖ = 1` when the state space `X` is nonempty. -/
theorem norm_weightFun [Nonempty X] (hv : ∀ x, 0 ≤ v x) : ‖weightFun hv‖ = 1 := by
  apply le_antisymm (norm_weightFun_le hv)
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := abs_div_weight_le_norm (weightFun hv) x
  rw [weightFun_apply, abs_of_nonneg (hv x), div_self (isPosWeight_pos v x).ne'] at h
  exact h

private theorem norm_zero_aux : ‖(0 : WeightedSupFun X v)‖ = 0 := by
  apply le_antisymm
  · exact (norm_le_iff le_rfl).mpr fun x ↦ by simp
  · exact norm_nonneg' 0

private theorem norm_smul_aux (c : ℝ) (f : WeightedSupFun X v) :
    ‖c • f‖ = |c| * ‖f‖ := by
  apply le_antisymm
  · refine (norm_le_iff (mul_nonneg (abs_nonneg c) (norm_nonneg' f))).mpr fun x ↦ ?_
    calc
      |(c • f) x| = |c| * |f x| := by rw [coe_smul, abs_mul]
      _ ≤ |c| * (‖f‖ * v x) := mul_le_mul_of_nonneg_left (abs_apply_le_norm_mul f x) (abs_nonneg c)
      _ = |c| * ‖f‖ * v x := (mul_assoc _ _ _).symm
  · by_cases hc : c = 0
    · simp [hc, norm_zero_aux]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine (norm_le_iff (div_nonneg (norm_nonneg' (c • f)) hc_pos.le)).mpr fun x ↦ ?_
      have h := abs_apply_le_norm_mul (c • f) x
      rw [coe_smul, abs_mul] at h
      calc
        |f x| = (|c| * |f x|) / |c| := (mul_div_cancel_left₀ |f x| hc_pos.ne').symm
        _ ≤ (‖c • f‖ * v x) / |c| := div_le_div_of_nonneg_right h hc_pos.le
        _ = ‖c • f‖ / |c| * v x := (div_mul_eq_mul_div _ _ _).symm

private theorem norm_add_le_aux (f g : WeightedSupFun X v) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  refine (norm_le_iff (add_nonneg (norm_nonneg' f) (norm_nonneg' g))).mpr fun x ↦ ?_
  calc
    |(f + g) x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
    _ ≤ ‖f‖ * v x + ‖g‖ * v x :=
      add_le_add (abs_apply_le_norm_mul f x) (abs_apply_le_norm_mul g x)
    _ = (‖f‖ + ‖g‖) * v x := (add_mul _ _ _).symm

private theorem eq_zero_of_norm_eq_zero_aux (f : WeightedSupFun X v) (hf : ‖f‖ = 0) :
    f = 0 := by
  ext x
  have h1 : |f x| ≤ 0 := by simpa [hf] using abs_apply_le_norm_mul f x
  exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))

/-- Core normed-space axioms for `WeightedSupFun X v`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeightedSupFun X v) where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff f := ⟨eq_zero_of_norm_eq_zero_aux f, fun h ↦ h ▸ norm_zero_aux⟩
  norm_smul c f := by simpa [Real.norm_eq_abs] using norm_smul_aux c f
  norm_triangle := norm_add_le_aux

/-- Normed additive commutative group structure on `WeightedSupFun X v`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedSupFun X v) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `WeightedSupFun X v`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedSupFun X v) :=
  NormedSpace.ofCore normedSpaceCore

/-- Characterization of `dist f g ≤ C` for `0 ≤ C` by `∀ x, |f x - g x| ≤ C * v x`. -/
theorem dist_le_iff {f g : WeightedSupFun X v} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ x, |f x - g x| ≤ C * v x := by
  rw [dist_eq_norm, norm_le_iff hC]
  rfl

/-- Pointwise weighted difference bound `|f x - g x| ≤ dist f g * v x`. -/
theorem abs_sub_le_dist_mul (f g : WeightedSupFun X v) (x : X) :
    |f x - g x| ≤ dist f g * v x := by
  simpa [dist_eq_norm, coe_sub] using abs_apply_le_norm_mul (f - g) x

/-- Convergence in the weighted supremum norm implies pointwise convergence at every `x : X`. -/
theorem tendsto_apply_of_tendsto {ι : Type*} {l : Filter ι} {u : ι → WeightedSupFun X v}
    {f : WeightedSupFun X v} (h : Tendsto u l (𝓝 f)) (x : X) :
    Tendsto (fun n ↦ u n x) l (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  have hvx : 0 < v x := isPosWeight_pos v x
  filter_upwards [h (ε / v x) (div_pos hε hvx)] with n hn
  rw [Real.dist_eq]
  calc
    |u n x - f x| ≤ dist (u n) f * v x := abs_sub_le_dist_mul (u n) f x
    _ < (ε / v x) * v x := mul_lt_mul_of_pos_right hn hvx
    _ = ε := div_mul_cancel₀ ε hvx.ne'

/-- Point evaluation `f ↦ f x` is continuous on `WeightedSupFun X v`. -/
theorem continuous_apply (x : X) : Continuous fun f : WeightedSupFun X v ↦ f x :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_apply_of_tendsto tendsto_id x

/-- Completeness of `WeightedSupFun X v` for any pointwise positive weight `v`. -/
instance instCompleteSpace : CompleteSpace (WeightedSupFun X v) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : X, CauchySeq fun n ↦ u n x := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hvx : 0 < v x := isPosWeight_pos v x
    obtain ⟨N, hN⟩ := hu (ε / v x) (div_pos hε hvx)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |u m x - u n x| ≤ dist (u m) (u n) * v x := abs_sub_le_dist_mul (u m) (u n) x
      _ < (ε / v x) * v x := mul_lt_mul_of_pos_right (hN m hm n hn) hvx
      _ = ε := div_mul_cancel₀ ε hvx.ne'
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hbound : ∃ C ≥ 0, ∀ x, |g x| ≤ C * v x := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    refine ⟨‖u N‖ + 1, add_nonneg (norm_nonneg (u N)) zero_le_one, fun x ↦ ?_⟩
    have hlim : Tendsto (fun n ↦ |u n x|) atTop (𝓝 |g x|) :=
      continuous_abs.continuousAt.tendsto.comp (hg x)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdiff : |u n x - u N x| ≤ v x := by
      have h1 : |u n x - u N x| ≤ dist (u n) (u N) * v x := abs_sub_le_dist_mul (u n) (u N) x
      have h2 : dist (u n) (u N) ≤ 1 := (hN n hn N le_rfl).le
      calc
        |u n x - u N x| ≤ dist (u n) (u N) * v x := h1
        _ ≤ 1 * v x := mul_le_mul_of_nonneg_right h2 (isPosWeight_pos v x).le
        _ = v x := one_mul (v x)
    have htri : |u n x| ≤ |u N x| + |u n x - u N x| := by
      simpa [add_sub_cancel] using abs_add_le (u N x) (u n x - u N x)
    calc
      |u n x| ≤ |u N x| + |u n x - u N x| := htri
      _ ≤ ‖u N‖ * v x + v x := add_le_add (abs_apply_le_norm_mul (u N) x) hdiff
      _ = (‖u N‖ + 1) * v x := by ring
  let f : WeightedSupFun X v := ⟨g, hbound⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : dist (u n) f ≤ ε / 2 := by
    refine (dist_le_iff (half_pos hε).le).mpr fun x ↦ ?_
    have hlim : Tendsto (fun m ↦ |u n x - u m x|) atTop (𝓝 |u n x - g x|) :=
      continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hg x))
    change |u n x - g x| ≤ (ε / 2) * v x
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    calc
      |u n x - u m x| ≤ dist (u n) (u m) * v x := abs_sub_le_dist_mul (u n) (u m) x
      _ ≤ (ε / 2) * v x :=
        mul_le_mul_of_nonneg_right (hN n hn m hm).le (isPosWeight_pos v x).le
  linarith

/-- Pointwise scaling `x ↦ J x / v x` of `J : WeightedSupFun X v` lies in `ℓ^∞(X)`. -/
theorem memℓp_div_weight (J : WeightedSupFun X v) :
    Memℓp (fun x : X ↦ J x / v x) ⊤ := by
  rw [memℓp_infty_iff]
  refine ⟨‖J‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (isPosWeight_pos v x)]
  exact abs_div_weight_le_norm J x

/-- Canonical weight-scaling linear isometric isomorphism
`Φ_v : WeightedSupFun X v ≃ₗᵢ[ℝ] lp (fun _ : X ↦ ℝ) ⊤`, given by `(Φ_v J) x = J x / v x`
with inverse `(Φ_v⁻¹ φ) x = v x * φ x`. -/
noncomputable def toLp : WeightedSupFun X v ≃ₗᵢ[ℝ] lp (fun _ : X ↦ ℝ) ⊤ where
  toFun J := ⟨fun x ↦ J x / v x, memℓp_div_weight J⟩
  map_add' J₁ J₂ := by
    ext x
    exact add_div (J₁ x) (J₂ x) (v x)
  map_smul' c J := by
    ext x
    exact mul_div_assoc c (J x) (v x)
  invFun φ := ofFun (fun x ↦ v x * φ x) (norm_nonneg φ) fun x ↦ by
    have hvx : 0 < v x := isPosWeight_pos v x
    calc
      |v x * φ x| = v x * ‖φ x‖ := by
        rw [abs_mul, abs_of_pos hvx, Real.norm_eq_abs]
      _ ≤ v x * ‖φ‖ :=
        mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero φ x) hvx.le
      _ = ‖φ‖ * v x := mul_comm (v x) ‖φ‖
  left_inv J := by
    ext x
    exact mul_div_cancel₀ (J x) (isPosWeight_pos v x).ne'
  right_inv φ := by
    ext x
    exact mul_div_cancel_left₀ (φ x) (isPosWeight_pos v x).ne'
  norm_map' J := by
    have hfun : (fun x : X ↦ ‖J x / v x‖) = fun x : X ↦ |J x| / v x := by
      ext x
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (isPosWeight_pos v x)]
    rw [lp.norm_eq_ciSup]
    change ⨆ x : X, ‖J x / v x‖ = ‖J‖
    rw [hfun, norm_def]
    rfl

@[simp, grind =]
theorem toLp_apply (J : WeightedSupFun X v) (x : X) :
    (toLp J : X → ℝ) x = J x / v x := rfl

@[simp, grind =]
theorem toLp_symm_apply (φ : lp (fun _ : X ↦ ℝ) ⊤) (x : X) :
    (toLp (v := v)).symm φ x = v x * (φ : X → ℝ) x := rfl

/-- `WeightedSupFun.toLp` is an order embedding into `lp (fun _ : X ↦ ℝ) ⊤`. -/
@[simp, grind =]
theorem toLp_le_iff {J₁ J₂ : WeightedSupFun X v} :
    ((toLp J₁ : X → ℝ) ≤ (toLp J₂ : X → ℝ)) ↔ J₁ ≤ J₂ := by
  constructor
  · intro h x
    exact (div_le_div_iff_of_pos_right (isPosWeight_pos v x)).mp (h x)
  · intro h x
    exact (div_le_div_iff_of_pos_right (isPosWeight_pos v x)).mpr (h x)

/-- The inverse weight-scaling map `WeightedSupFun.toLp.symm` preserves pointwise order. -/
@[simp, grind =]
theorem toLp_symm_le_iff {φ₁ φ₂ : lp (fun _ : X ↦ ℝ) ⊤} :
    (toLp (v := v)).symm φ₁ ≤ (toLp (v := v)).symm φ₂ ↔ (φ₁ : X → ℝ) ≤ (φ₂ : X → ℝ) := by
  constructor
  · intro h x
    exact (mul_le_mul_iff_right₀ (isPosWeight_pos v x)).mp (h x)
  · intro h x
    exact (mul_le_mul_iff_right₀ (isPosWeight_pos v x)).mpr (h x)

end NormedSpace

/-! ### Nonnegative Cone and Pointwise Order Limits in `WeightedSupFun` -/

section NonnegSet

variable {X : Type*} {v : X → ℝ}

/-- The pointwise nonnegative cone `{f ∈ WeightedSupFun X v | ∀ x, 0 ≤ f x}`. -/
def nonnegSet (X : Type*) (v : X → ℝ) : Set (WeightedSupFun X v) :=
  {f | ∀ x, 0 ≤ f x}

@[simp, grind =]
theorem mem_nonnegSet_iff {f : WeightedSupFun X v} :
    f ∈ nonnegSet X v ↔ ∀ x, 0 ≤ f x := Iff.rfl

/-- The zero function belongs to `nonnegSet X v`. -/
theorem zero_mem_nonnegSet : (0 : WeightedSupFun X v) ∈ nonnegSet X v :=
  fun _ ↦ le_rfl

/-- `nonnegSet X v` is closed under addition. -/
theorem add_mem_nonnegSet {f g : WeightedSupFun X v}
    (hf : f ∈ nonnegSet X v) (hg : g ∈ nonnegSet X v) :
    f + g ∈ nonnegSet X v :=
  fun x ↦ add_nonneg (hf x) (hg x)

/-- `nonnegSet X v` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nonnegSet {c : ℝ} {f : WeightedSupFun X v}
    (hc : 0 ≤ c) (hf : f ∈ nonnegSet X v) :
    c • f ∈ nonnegSet X v :=
  fun x ↦ mul_nonneg hc (hf x)

/-- The weight function `weightFun hv` belongs to `nonnegSet X v`. -/
theorem weightFun_mem_nonnegSet (hv : ∀ x, 0 ≤ v x) :
    weightFun hv ∈ nonnegSet X v :=
  hv

/-- The nonnegative cone `nonnegSet X v` is convex. -/
theorem convex_nonnegSet : Convex ℝ (nonnegSet X v) :=
  fun _ hf _ hg _ _ ha hb _ x ↦ add_nonneg (mul_nonneg ha (hf x)) (mul_nonneg hb (hg x))

/-- `nonnegSet X v` is closed under nonnegative weight shifts `J ↦ J + c • v`. -/
theorem add_smul_weightFun_mem_nonnegSet {J : WeightedSupFun X v} {c : ℝ} {hv : ∀ x, 0 ≤ v x}
    (hJ : J ∈ nonnegSet X v) (hc : 0 ≤ c) :
    J + c • weightFun hv ∈ nonnegSet X v :=
  add_mem_nonnegSet hJ (smul_mem_nonnegSet hc (weightFun_mem_nonnegSet hv))

/-- Pointwise order is preserved under convergence in `WeightedSupFun X v` along any `NeBot`
filter. -/
theorem le_of_tendsto_of_tendsto [IsPosWeight v] {ι : Type*} {l : Filter ι} [l.NeBot]
    {u₁ u₂ : ι → WeightedSupFun X v} {f₁ f₂ : WeightedSupFun X v}
    (hu₁ : Tendsto u₁ l (𝓝 f₁)) (hu₂ : Tendsto u₂ l (𝓝 f₂))
    (hle : ∀ᶠ i in l, u₁ i ≤ u₂ i) : f₁ ≤ f₂ := fun x ↦
  _root_.le_of_tendsto_of_tendsto (tendsto_apply_of_tendsto hu₁ x)
    (tendsto_apply_of_tendsto hu₂ x) (hle.mono fun _ hi ↦ hi x)

/-- Sequence form of pointwise order preservation under convergence in `WeightedSupFun X v`. -/
theorem le_of_tendsto_of_tendsto_nat [IsPosWeight v]
    {u₁ u₂ : ℕ → WeightedSupFun X v} {f₁ f₂ : WeightedSupFun X v}
    (hu₁ : Tendsto u₁ atTop (𝓝 f₁)) (hu₂ : Tendsto u₂ atTop (𝓝 f₂))
    (hle : ∀ k, u₁ k ≤ u₂ k) : f₁ ≤ f₂ :=
  le_of_tendsto_of_tendsto hu₁ hu₂ (Eventually.of_forall hle)

/-- The nonnegative cone `nonnegSet X v` is closed in `WeightedSupFun X v`. -/
theorem isClosed_nonnegSet [IsPosWeight v] : IsClosed (nonnegSet X v) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  exact le_of_tendsto_of_tendsto_nat (f₁ := 0) tendsto_const_nhds hlim hu

end NonnegSet

end WeightedSupFun

/-! ### Closed-Subset Banach Contraction -/

section ClosedSubsetContraction

section MetricSpace

variable {Z : Type*} [MetricSpace Z]

/-- A `ρ`-contraction (`0 ≤ ρ < 1`) preserving a subset `S` restricts to a `ContractingWith` map
on the subtype `S`. -/
theorem contractingWith_restrict_of_dist_le {S : Set Z} {F : Z → Z} {ρ : ℝ}
    (hmap : MapsTo F S S) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂) :
    ContractingWith ⟨ρ, hρ0⟩ (hmap.restrict F S S) :=
  ⟨by exact_mod_cast hρ1, LipschitzWith.of_dist_le_mul fun x y ↦ hcontr x.val x.property y.val
      y.property⟩

omit [MetricSpace Z] in
private theorem coe_iterate_restrict {S : Set Z} {F : Z → Z} (hmap : MapsTo F S S)
    (x : S) (k : ℕ) : ((hmap.restrict F S S)^[k] x : Z) = F^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg F ih

variable [CompleteSpace Z]

/-- The unique fixed point in a nonempty closed subset `S` of a complete metric space for a
`ρ`-contraction `F : Z → Z` (`0 ≤ ρ < 1`) preserving `S`. -/
noncomputable def closedContractingFixedPoint {S : Set Z} (hSne : S.Nonempty) (hS : IsClosed S)
    {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂) : Z :=
  let _ : Nonempty S := hSne.to_subtype
  let _ : CompleteSpace S := hS.isComplete.completeSpace_coe
  (ContractingWith.fixedPoint (hmap.restrict F S S)
    (contractingWith_restrict_of_dist_le hmap hρ0 hρ1 hcontr)).val

/-- The fixed point `closedContractingFixedPoint` lies in `S`. -/
theorem closedContractingFixedPoint_mem {S : Set Z} (hSne : S.Nonempty) (hS : IsClosed S)
    {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂) :
    closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr ∈ S := by
  have : Nonempty S := hSne.to_subtype
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  exact (ContractingWith.fixedPoint (hmap.restrict F S S)
    (contractingWith_restrict_of_dist_le hmap hρ0 hρ1 hcontr)).property

/-- The fixed point `closedContractingFixedPoint` satisfies `F z* = z*`. -/
theorem closedContractingFixedPoint_isFixedPt {S : Set Z} (hSne : S.Nonempty) (hS : IsClosed S)
    {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂) :
    F (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) =
      closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr := by
  have : Nonempty S := hSne.to_subtype
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have hfix := (contractingWith_restrict_of_dist_le hmap hρ0 hρ1 hcontr).fixedPoint_isFixedPt
  exact congrArg Subtype.val hfix

/-- Uniqueness of the fixed point in `S` for a `ρ`-contraction preserving `S`. -/
theorem closedContractingFixedPoint_unique {S : Set Z} (hSne : S.Nonempty) (hS : IsClosed S)
    {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂)
    {z : Z} (hzS : z ∈ S) (hz : F z = z) :
    z = closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr := by
  have : Nonempty S := hSne.to_subtype
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have huniq := (contractingWith_restrict_of_dist_le hmap hρ0 hρ1 hcontr).fixedPoint_unique
    (x := ⟨z, hzS⟩) (Subtype.ext hz)
  exact congrArg Subtype.val huniq

/-- Geometric contraction error bound `dist (F^[k] z) z* ≤ ρ ^ k * dist z z*` for every `z ∈ S`. -/
theorem dist_iterate_closedContractingFixedPoint_le {S : Set Z} (hSne : S.Nonempty)
    (hS : IsClosed S) {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂)
    {z : Z} (hzS : z ∈ S) (k : ℕ) :
    dist (F^[k] z) (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤
      ρ ^ k * dist z (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) := by
  set zStar := closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr
  have hzStar_mem : zStar ∈ S := closedContractingFixedPoint_mem hSne hS hmap hρ0 hρ1 hcontr
  have hzStar_fix : F zStar = zStar :=
    closedContractingFixedPoint_isFixedPt hSne hS hmap hρ0 hρ1 hcontr
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : F^[k] z ∈ S := hmap.iterate k hzS
    rw [Function.iterate_succ_apply']
    calc
      dist (F (F^[k] z)) zStar = dist (F (F^[k] z)) (F zStar) := by rw [hzStar_fix]
      _ ≤ ρ * dist (F^[k] z) zStar := hcontr _ hmem _ hzStar_mem
      _ ≤ ρ * (ρ ^ k * dist z zStar) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (k + 1) * dist z zStar := by rw [pow_succ', mul_assoc]

/-- A posteriori fixed-point distance bound `dist z z* ≤ (1 - ρ)⁻¹ * dist (F z) z` for `z ∈ S`. -/
theorem dist_closedContractingFixedPoint_le {S : Set Z} (hSne : S.Nonempty) (hS : IsClosed S)
    {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂)
    {z : Z} (hzS : z ∈ S) :
    dist z (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤
      (1 - ρ)⁻¹ * dist (F z) z := by
  have : Nonempty S := hSne.to_subtype
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have h := (contractingWith_restrict_of_dist_le hmap hρ0 hρ1 hcontr).dist_fixedPoint_le ⟨z, hzS⟩
  change dist z (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤
    dist z (F z) / (1 - ρ) at h
  calc
    dist z (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤ dist z (F z) / (1 - ρ) := h
    _ = (1 - ρ)⁻¹ * dist (F z) z := by rw [dist_comm z (F z), div_eq_inv_mul]

/-- A priori iterate distance bound `dist (F^[k] z) z* ≤ ρ ^ k / (1 - ρ) * dist (F z) z` for
`z ∈ S`. -/
theorem apriori_dist_iterate_closedContractingFixedPoint_le {S : Set Z} (hSne : S.Nonempty)
    (hS : IsClosed S) {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂)
    {z : Z} (hzS : z ∈ S) (k : ℕ) :
    dist (F^[k] z) (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤
      ρ ^ k / (1 - ρ) * dist (F z) z := by
  have : Nonempty S := hSne.to_subtype
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have h := (contractingWith_restrict_of_dist_le hmap hρ0 hρ1 hcontr
    ).apriori_dist_iterate_fixedPoint_le ⟨z, hzS⟩ k
  change dist ((hmap.restrict F S S)^[k] ⟨z, hzS⟩ : Z)
    (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤
      dist z (F z) * ρ ^ k / (1 - ρ) at h
  rw [coe_iterate_restrict hmap ⟨z, hzS⟩ k, dist_comm z (F z)] at h
  calc
    dist (F^[k] z) (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr) ≤
        dist (F z) z * ρ ^ k / (1 - ρ) := h
    _ = ρ ^ k / (1 - ρ) * dist (F z) z := by ring

/-- Convergence of Picard iterates `F^[k] z → closedContractingFixedPoint` for every `z ∈ S`. -/
theorem tendsto_iterate_closedContractingFixedPoint {S : Set Z} (hSne : S.Nonempty)
    (hS : IsClosed S) {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂)
    {z : Z} (hzS : z ∈ S) :
    Tendsto (fun k ↦ F^[k] z) atTop
      (𝓝 (closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr)) := by
  set zStar := closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ ρ ^ k * dist z zStar) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (dist z zStar)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (dist_iterate_closedContractingFixedPoint_le hSne hS hmap hρ0 hρ1 hcontr hzS) hzero

/-- Closed-subset Banach contraction theorem: a `ρ`-contraction (`0 ≤ ρ < 1`) preserving a nonempty
closed subset `S` of a complete metric space has a unique fixed point `z* ∈ S`, and iterates from
every `z ∈ S` converge to `z*` with geometric, a priori, and a posteriori distance bounds. -/
theorem existsUnique_fixedPoint_of_contractingOn_closed {S : Set Z} (hSne : S.Nonempty)
    (hS : IsClosed S) {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂) :
    ∃ zStar ∈ S, F zStar = zStar ∧
      (∀ z ∈ S, F z = z → z = zStar) ∧
      (∀ z ∈ S, Tendsto (fun k ↦ F^[k] z) atTop (𝓝 zStar)) ∧
      (∀ z ∈ S, ∀ k : ℕ, dist (F^[k] z) zStar ≤ ρ ^ k * dist z zStar) ∧
      (∀ z ∈ S, ∀ k : ℕ, dist (F^[k] z) zStar ≤ ρ ^ k / (1 - ρ) * dist (F z) z) ∧
      (∀ z ∈ S, dist z zStar ≤ 1 / (1 - ρ) * dist (F z) z) :=
  ⟨closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr,
    closedContractingFixedPoint_mem hSne hS hmap hρ0 hρ1 hcontr,
    closedContractingFixedPoint_isFixedPt hSne hS hmap hρ0 hρ1 hcontr,
    fun _ hzS hz ↦ closedContractingFixedPoint_unique hSne hS hmap hρ0 hρ1 hcontr hzS hz,
    fun _ hzS ↦ tendsto_iterate_closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hcontr hzS,
    fun _ hzS k ↦ dist_iterate_closedContractingFixedPoint_le hSne hS hmap hρ0 hρ1 hcontr hzS k,
    fun _ hzS k ↦
      apriori_dist_iterate_closedContractingFixedPoint_le hSne hS hmap hρ0 hρ1 hcontr hzS k,
    fun _ hzS ↦ by
      rw [one_div]
      exact dist_closedContractingFixedPoint_le hSne hS hmap hρ0 hρ1 hcontr hzS⟩

end MetricSpace

section NormedAddCommGroup

variable {Z : Type*} [NormedAddCommGroup Z]

/-- Convert a norm-difference contraction hypothesis on `S` into a metric-distance contraction
hypothesis on `S`. -/
theorem dist_le_of_norm_sub_le {S : Set Z} {F : Z → Z} {ρ : ℝ}
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖F z₁ - F z₂‖ ≤ ρ * ‖z₁ - z₂‖) :
    ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist (F z₁) (F z₂) ≤ ρ * dist z₁ z₂ := by
  intro z₁ hz₁ z₂ hz₂
  rw [dist_eq_norm, dist_eq_norm]
  exact hcontr z₁ hz₁ z₂ hz₂

/-- Norm-difference wrapper for `contractingWith_restrict_of_dist_le`. -/
theorem contractingWith_restrict_of_norm_le {S : Set Z} {F : Z → Z} {ρ : ℝ}
    (hmap : MapsTo F S S) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ ρ * ‖x - y‖) :
    ContractingWith ⟨ρ, hρ0⟩ (hmap.restrict F S S) :=
  contractingWith_restrict_of_dist_le hmap hρ0 hρ1 (dist_le_of_norm_sub_le hcontr)

variable [CompleteSpace Z]

/-- Geometric contraction error bound in norm form `‖F^[k] z - z*‖ ≤ ρ ^ k * ‖z - z*‖`. -/
theorem norm_iterate_sub_closedContractingFixedPoint_le {S : Set Z} (hSne : S.Nonempty)
    (hS : IsClosed S) {F : Z → Z} (hmap : MapsTo F S S) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖F z₁ - F z₂‖ ≤ ρ * ‖z₁ - z₂‖)
    {z : Z} (hzS : z ∈ S) (k : ℕ) :
    ‖F^[k] z - closedContractingFixedPoint hSne hS hmap hρ0 hρ1
        (dist_le_of_norm_sub_le hcontr)‖ ≤
      ρ ^ k * ‖z - closedContractingFixedPoint hSne hS hmap hρ0 hρ1
        (dist_le_of_norm_sub_le hcontr)‖ := by
  simpa only [← dist_eq_norm] using
    dist_iterate_closedContractingFixedPoint_le hSne hS hmap hρ0 hρ1
      (dist_le_of_norm_sub_le hcontr) hzS k

end NormedAddCommGroup

end ClosedSubsetContraction

/-! ### Weight-Shift and Monotone Contraction Comparison -/

namespace WeightedSupFun

section MonotoneContraction

variable {X : Type*} {v : X → ℝ}

/-- Iterates of a monotone operator preserving `S` are monotone on `S`. -/
theorem iterate_mono_on {S : Set (WeightedSupFun X v)}
    {F : WeightedSupFun X v → WeightedSupFun X v}
    (hmap : MapsTo F S S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    {J₁ J₂ : WeightedSupFun X v} (hJ₁ : J₁ ∈ S) (hJ₂ : J₂ ∈ S)
    (hle : J₁ ≤ J₂) (m : ℕ) :
    F^[m] J₁ ≤ F^[m] J₂ := by
  induction m with
  | zero => exact hle
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hmono _ (hmap.iterate m hJ₁) _ (hmap.iterate m hJ₂) ih

variable [IsPosWeight v]

/-- Lower weight-shift bound for a monotone operator on a shift-invariant subset `S`: shifting
`J ∈ S` by `c • v` (`c ≥ 0`) does not decrease `F J` pointwise. -/
theorem apply_le_apply_add_smul_weightFun {S : Set (WeightedSupFun X v)}
    {F : WeightedSupFun X v → WeightedSupFun X v}
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    {J : WeightedSupFun X v} (hJ : J ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ x, 0 ≤ v x) (x : X) :
    F J x ≤ F (J + c • weightFun hv) x := by
  have hw : weightFun hv = weightFun (fun y ↦ (isPosWeight_pos v y).le) := rfl
  have hle : J ≤ J + c • weightFun hv := fun y ↦
    le_add_of_nonneg_right (mul_nonneg hc (hv y))
  exact hmono J hJ (J + c • weightFun hv) (hw ▸ hshift J hJ c hc) hle x

/-- Upper weight-shift bound for a `ρ`-contraction on a shift-invariant subset `S`: shifting
`J ∈ S` by `c • v` (`c ≥ 0`) increases `F J` pointwise by at most `ρ * c * v x`. -/
theorem apply_add_smul_weightFun_le {S : Set (WeightedSupFun X v)}
    {F : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    (hρ0 : 0 ≤ ρ) (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {J : WeightedSupFun X v} (hJ : J ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ x, 0 ≤ v x) (x : X) :
    F (J + c • weightFun hv) x ≤ F J x + ρ * c * v x := by
  have hw : weightFun hv = weightFun (fun y ↦ (isPosWeight_pos v y).le) := rfl
  have hshift_mem : J + c • weightFun hv ∈ S := hw ▸ hshift J hJ c hc
  have hnorm_diff : ‖(J + c • weightFun hv) - J‖ ≤ c := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      c * ‖weightFun hv‖ ≤ c * 1 := mul_le_mul_of_nonneg_left (norm_weightFun_le hv) hc
      _ = c := mul_one c
  have hF_norm : ‖F (J + c • weightFun hv) - F J‖ ≤ ρ * c :=
    (hcontr _ hshift_mem _ hJ).trans (mul_le_mul_of_nonneg_left hnorm_diff hρ0)
  have hpt : |F (J + c • weightFun hv) x - F J x| ≤ (ρ * c) * v x := by
    have h1 := abs_apply_le_norm_mul (F (J + c • weightFun hv) - F J) x
    rw [coe_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hF_norm (isPosWeight_pos v x).le)
  linarith [le_abs_self (F (J + c • weightFun hv) x - F J x)]

/-- Iterated lower weight-shift bound `F^[k] J x ≤ F^[k] (J + c • v) x` on a shift-invariant
subset `S`. -/
theorem iterate_le_iterate_add_smul_weightFun {S : Set (WeightedSupFun X v)}
    {F : WeightedSupFun X v → WeightedSupFun X v}
    (hmap : MapsTo F S S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    {J : WeightedSupFun X v} (hJ : J ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ x, 0 ≤ v x) (k : ℕ) (x : X) :
    F^[k] J x ≤ F^[k] (J + c • weightFun hv) x := by
  have hw : weightFun hv = weightFun (fun y ↦ (isPosWeight_pos v y).le) := rfl
  have hJc : J + c • weightFun hv ∈ S := hw ▸ hshift J hJ c hc
  exact iterate_mono_on hmap hmono hJ hJc
    (fun y ↦ le_add_of_nonneg_right (mul_nonneg hc (hv y))) k x

/-- Iterated upper weight-shift bound `F^[k] (J + c • v) x ≤ F^[k] J x + ρ ^ k * c * v x` on a
shift-invariant subset `S`. -/
theorem iterate_add_smul_weightFun_le {S : Set (WeightedSupFun X v)}
    {F : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hmap : MapsTo F S S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    (hρ0 : 0 ≤ ρ) (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {J : WeightedSupFun X v} (hJ : J ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ x, 0 ≤ v x) (k : ℕ) (x : X) :
    F^[k] (J + c • weightFun hv) x ≤ F^[k] J x + ρ ^ k * c * v x := by
  have hw : weightFun hv = weightFun (fun y ↦ (isPosWeight_pos v y).le) := rfl
  have hJc : J + c • weightFun hv ∈ S := hw ▸ hshift J hJ c hc
  revert x
  induction k with
  | zero =>
    intro y
    simp
  | succ k ih =>
    intro y
    set s : ℝ := ρ ^ k * c
    have hs : 0 ≤ s := mul_nonneg (pow_nonneg hρ0 k) hc
    have hFk_mem : F^[k] J ∈ S := hmap.iterate k hJ
    have hFk_shift_mem : F^[k] J + s • weightFun hv ∈ S := hw ▸ hshift _ hFk_mem s hs
    have hstep1 : F (F^[k] (J + c • weightFun hv)) y ≤ F (F^[k] J + s • weightFun hv) y :=
      hmono _ (hmap.iterate k hJc) _ hFk_shift_mem ih y
    have hstep2 : F (F^[k] J + s • weightFun hv) y ≤ F (F^[k] J) y + ρ * s * v y :=
      apply_add_smul_weightFun_le hshift hρ0 hcontr hFk_mem hs hv y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      F (F^[k] (J + c • weightFun hv)) y ≤ F (F^[k] J) y + ρ * s * v y := hstep1.trans hstep2
      _ = F (F^[k] J) y + ρ ^ (k + 1) * c * v y := by
        dsimp only [s]
        rw [pow_succ']
        ring

private theorem sum_pow_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, ρ ^ i ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [geom_sum_eq hρ1.ne]
  have hnum : 1 - ρ ^ k ≤ 1 := by linarith [pow_nonneg hρ0 k]
  rw [show (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  rw [div_eq_mul_inv]
  calc
    (1 - ρ ^ k) * (1 - ρ)⁻¹ ≤ 1 * (1 - ρ)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h1ρ.le)
    _ = (1 - ρ)⁻¹ := one_mul _

/-- One-sided upper fixed-point bound (Bertsekas Prop. 2.1.4(b)): if `S` is closed and closed
under nonnegative weight shifts, `F` preserves `S` and is monotone and `ρ`-contractive
(`0 ≤ ρ < 1`) on `S`, and `Jhat ∈ S` is a fixed point of `F`, then `F J ≤ J + c • v` (`c ≥ 0`)
implies `Jhat ≤ J + (c / (1 - ρ)) • v` pointwise. -/
theorem fixedPoint_le_add_div_one_sub_weight_of_le_add {S : Set (WeightedSupFun X v)}
    (hS : IsClosed S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    {F : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hmap : MapsTo F S S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {Jhat J : WeightedSupFun X v} (hJhat_mem : Jhat ∈ S) (hJhat_fix : F Jhat = Jhat)
    (hJ_mem : J ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hsub : ∀ x, F J x ≤ J x + c * v x) (x : X) :
    Jhat x ≤ J x + c / (1 - ρ) * v x := by
  let hv : ∀ y, 0 ≤ v y := fun y ↦ (isPosWeight_pos v y).le
  have hiter : ∀ k : ℕ, ∀ y : X,
      F^[k] J y ≤ J y + (∑ i ∈ Finset.range k, ρ ^ i) * c * v y := by
    intro k
    induction k with
    | zero =>
      intro y
      simp
    | succ k ih =>
      intro y
      set s : ℝ := (∑ i ∈ Finset.range k, ρ ^ i) * c
      have hs_nonneg : 0 ≤ s :=
        mul_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg hρ0 i) hc
      have hFk_mem : F^[k] J ∈ S := hmap.iterate k hJ_mem
      have hJs_mem : J + s • weightFun hv ∈ S := hshift J hJ_mem s hs_nonneg
      have hle_Js : F^[k] J ≤ J + s • weightFun hv := fun z ↦ by
        simpa [coe_add, coe_smul, weightFun_apply, s] using ih z
      have hstep1 : F (F^[k] J) y ≤ F (J + s • weightFun hv) y :=
        hmono _ hFk_mem _ hJs_mem hle_Js y
      have hstep2 : F (J + s • weightFun hv) y ≤ F J y + ρ * s * v y :=
        apply_add_smul_weightFun_le hshift hρ0 hcontr hJ_mem hs_nonneg hv y
      have hsum : ∑ i ∈ Finset.range (k + 1), ρ ^ i = 1 + ρ * ∑ i ∈ Finset.range k, ρ ^ i := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ pow_succ' ρ i
      rw [Function.iterate_succ_apply']
      calc
        F (F^[k] J) y ≤ F J y + ρ * s * v y := hstep1.trans hstep2
        _ ≤ (J y + c * v y) + ρ * s * v y := add_le_add_left (hsub y) _
        _ = J y + (1 + ρ * ∑ i ∈ Finset.range k, ρ ^ i) * c * v y := by
          dsimp only [s]
          ring
        _ = J y + (∑ i ∈ Finset.range (k + 1), ρ ^ i) * c * v y := by rw [← hsum]
  have hSne : S.Nonempty := ⟨Jhat, hJhat_mem⟩
  have hdcontr := dist_le_of_norm_sub_le hcontr
  have huniq : Jhat = closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hdcontr :=
    closedContractingFixedPoint_unique hSne hS hmap hρ0 hρ1 hdcontr hJhat_mem hJhat_fix
  have htend_F : Tendsto (fun k ↦ F^[k] J x) atTop (𝓝 (Jhat x)) := by
    rw [huniq]
    exact tendsto_apply_of_tendsto
      (tendsto_iterate_closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hdcontr hJ_mem) x
  refine le_of_tendsto htend_F (Eventually.of_forall fun k ↦ ?_)
  have hvx : 0 ≤ v x := hv x
  calc
    F^[k] J x ≤ J x + (∑ i ∈ Finset.range k, ρ ^ i) * c * v x := hiter k x
    _ ≤ J x + (1 - ρ)⁻¹ * c * v x := by
      gcongr
      exact sum_pow_le_inv_one_sub hρ0 hρ1 k
    _ = J x + c / (1 - ρ) * v x := by rw [div_eq_mul_inv, mul_comm c]

/-- Monotone contraction upper comparison (`c = 0` case): on any closed shift-invariant subset `S`,
if `F J ≤ J`, then the fixed point `Jhat ∈ S` of `F` satisfies `Jhat ≤ J`. -/
theorem fixedPoint_le_of_le_self {S : Set (WeightedSupFun X v)} (hS : IsClosed S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    {F : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hmap : MapsTo F S S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {Jhat J : WeightedSupFun X v} (hJhat_mem : Jhat ∈ S) (hJhat_fix : F Jhat = Jhat)
    (hJ_mem : J ∈ S) (hsub : F J ≤ J) :
    Jhat ≤ J := fun x ↦ by
  simpa using fixedPoint_le_add_div_one_sub_weight_of_le_add hS hshift hmap hmono hρ0 hρ1 hcontr
    hJhat_mem hJhat_fix hJ_mem le_rfl (fun y ↦ by simpa using hsub y) x

/-- One-sided lower fixed-point bound: under the same hypotheses on `(S, F)`, `J ≤ F J + c • v`
(`c ≥ 0`) implies `J ≤ Jhat + (c / (1 - ρ)) • v` pointwise (without requiring negative shifts in
`S`). -/
theorem le_fixedPoint_add_div_one_sub_weight_of_le_apply_add {S : Set (WeightedSupFun X v)}
    (hS : IsClosed S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    {F : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hmap : MapsTo F S S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {Jhat J : WeightedSupFun X v} (hJhat_mem : Jhat ∈ S) (hJhat_fix : F Jhat = Jhat)
    (hJ_mem : J ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hsup : ∀ x, J x ≤ F J x + c * v x) (x : X) :
    J x ≤ Jhat x + c / (1 - ρ) * v x := by
  let hv : ∀ y, 0 ≤ v y := fun y ↦ (isPosWeight_pos v y).le
  have hiter : ∀ k : ℕ, ∀ y : X,
      J y ≤ F^[k] J y + (∑ i ∈ Finset.range k, ρ ^ i) * c * v y := by
    intro k
    induction k with
    | zero =>
      intro y
      simp
    | succ k ih =>
      intro y
      set s : ℝ := (∑ i ∈ Finset.range k, ρ ^ i) * c
      have hs_nonneg : 0 ≤ s :=
        mul_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg hρ0 i) hc
      have hFk_mem : F^[k] J ∈ S := hmap.iterate k hJ_mem
      have hFk_shift_mem : F^[k] J + s • weightFun hv ∈ S := hshift _ hFk_mem s hs_nonneg
      have hle_Fks : J ≤ F^[k] J + s • weightFun hv := fun z ↦ by
        simpa [coe_add, coe_smul, weightFun_apply, s] using ih z
      have hstep1 : F J y ≤ F (F^[k] J + s • weightFun hv) y :=
        hmono _ hJ_mem _ hFk_shift_mem hle_Fks y
      have hstep2 : F (F^[k] J + s • weightFun hv) y ≤ F (F^[k] J) y + ρ * s * v y :=
        apply_add_smul_weightFun_le hshift hρ0 hcontr hFk_mem hs_nonneg hv y
      have hsum : ∑ i ∈ Finset.range (k + 1), ρ ^ i = 1 + ρ * ∑ i ∈ Finset.range k, ρ ^ i := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ pow_succ' ρ i
      rw [Function.iterate_succ_apply']
      calc
        J y ≤ F J y + c * v y := hsup y
        _ ≤ (F (F^[k] J) y + ρ * s * v y) + c * v y := add_le_add_left (hstep1.trans hstep2) _
        _ = F (F^[k] J) y + (1 + ρ * ∑ i ∈ Finset.range k, ρ ^ i) * c * v y := by
          dsimp only [s]
          ring
        _ = F (F^[k] J) y + (∑ i ∈ Finset.range (k + 1), ρ ^ i) * c * v y := by rw [← hsum]
  have hSne : S.Nonempty := ⟨Jhat, hJhat_mem⟩
  have hdcontr := dist_le_of_norm_sub_le hcontr
  have huniq : Jhat = closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hdcontr :=
    closedContractingFixedPoint_unique hSne hS hmap hρ0 hρ1 hdcontr hJhat_mem hJhat_fix
  have htend_F : Tendsto (fun k ↦ F^[k] J x + c / (1 - ρ) * v x) atTop
      (𝓝 (Jhat x + c / (1 - ρ) * v x)) := by
    rw [huniq]
    exact (tendsto_apply_of_tendsto
      (tendsto_iterate_closedContractingFixedPoint hSne hS hmap hρ0 hρ1 hdcontr hJ_mem) x).add
      tendsto_const_nhds
  refine ge_of_tendsto htend_F (Eventually.of_forall fun k ↦ ?_)
  have hvx : 0 ≤ v x := hv x
  calc
    J x ≤ F^[k] J x + (∑ i ∈ Finset.range k, ρ ^ i) * c * v x := hiter k x
    _ ≤ F^[k] J x + (1 - ρ)⁻¹ * c * v x := by
      gcongr
      exact sum_pow_le_inv_one_sub hρ0 hρ1 k
    _ = F^[k] J x + c / (1 - ρ) * v x := by rw [div_eq_mul_inv, mul_comm c]

/-- Monotone contraction lower comparison (`c = 0` case): on any closed shift-invariant subset `S`,
if `J ≤ F J`, then `J ≤ Jhat`. -/
theorem le_fixedPoint_of_self_le {S : Set (WeightedSupFun X v)} (hS : IsClosed S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    {F : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hmap : MapsTo F S S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {Jhat J : WeightedSupFun X v} (hJhat_mem : Jhat ∈ S) (hJhat_fix : F Jhat = Jhat)
    (hJ_mem : J ∈ S) (hsup : J ≤ F J) :
    J ≤ Jhat := fun x ↦ by
  simpa using le_fixedPoint_add_div_one_sub_weight_of_le_apply_add hS hshift hmap hmono hρ0 hρ1
    hcontr hJhat_mem hJhat_fix hJ_mem le_rfl (fun y ↦ by simpa using hsup y) x

/-- Operator comparison for monotone contractions on a closed shift-invariant subset `S`: if
`F J ≤ G J` for all `J ∈ S`, then the fixed point `Jhat` of `F` is pointwise at most any fixed
point `Jtilde ∈ S` of `G`. -/
theorem fixedPoint_le_fixedPoint_of_le {S : Set (WeightedSupFun X v)} (hS : IsClosed S)
    (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
      J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
    {F G : WeightedSupFun X v → WeightedSupFun X v} {ρ : ℝ}
    (hmap : MapsTo F S S)
    (hmono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → F J₁ ≤ F J₂)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖F J₁ - F J₂‖ ≤ ρ * ‖J₁ - J₂‖)
    {Jhat Jtilde : WeightedSupFun X v} (hJhat_mem : Jhat ∈ S) (hJhat_fix : F Jhat = Jhat)
    (hJtilde_mem : Jtilde ∈ S) (hJtilde_fix : G Jtilde = Jtilde)
    (hle_FG : ∀ J ∈ S, F J ≤ G J) :
    Jhat ≤ Jtilde :=
  fixedPoint_le_of_le_self hS hshift hmap hmono hρ0 hρ1 hcontr hJhat_mem hJhat_fix hJtilde_mem
    ((hle_FG Jtilde hJtilde_mem).trans_eq hJtilde_fix)

end MonotoneContraction

end WeightedSupFun

/-! ### Vanishing-Error Contractive Scalar Recurrence -/

section ContractiveRecurrence

/-- The scalar contractive error sequence generated by `a 0 = ε 0` and
`a (k + 1) = α * a k + ε (k + 1)`. -/
def contractiveErrorSeq (α : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => ε 0
  | k + 1 => α * contractiveErrorSeq α ε k + ε (k + 1)

@[simp, grind =]
theorem contractiveErrorSeq_zero (α : ℝ) (ε : ℕ → ℝ) :
    contractiveErrorSeq α ε 0 = ε 0 := rfl

@[simp, grind =]
theorem contractiveErrorSeq_succ (α : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    contractiveErrorSeq α ε (k + 1) = α * contractiveErrorSeq α ε k + ε (k + 1) := rfl

/-- Closed-form convolution expansion `contractiveErrorSeq α ε k = ∑ i ≤ k, α ^ (k - i) * ε i`. -/
theorem contractiveErrorSeq_eq_sum (α : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    contractiveErrorSeq α ε k = ∑ i ∈ Finset.range (k + 1), α ^ (k - i) * ε i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [contractiveErrorSeq_succ, ih, Finset.mul_sum]
    symm
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.succ_sub hik, pow_succ', mul_assoc]

/-- Nonnegativity of `contractiveErrorSeq α ε` when `0 ≤ α` and `∀ k, 0 ≤ ε k`. -/
theorem contractiveErrorSeq_nonneg {α : ℝ} {ε : ℕ → ℝ} (hα : 0 ≤ α) (hε : ∀ k, 0 ≤ ε k) (k : ℕ) :
    0 ≤ contractiveErrorSeq α ε k := by
  induction k with
  | zero => exact hε 0
  | succ k ih => exact add_nonneg (mul_nonneg hα ih) (hε (k + 1))

/-- Discrete convolution bound for a scalar recurrence `a (k + 1) ≤ α * a k + e k` (`0 ≤ α`):
`a k ≤ α ^ k * a 0 + ∑ j < k, α ^ (k - 1 - j) * e j`. -/
theorem le_pow_mul_add_sum_of_le_mul_add {α : ℝ} {a e : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hrec : ∀ k, a (k + 1) ≤ α * a k + e k) (k : ℕ) :
    a k ≤ α ^ k * a 0 + ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : α * (∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j) + e k =
        ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * e j := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
    calc
      a (k + 1) ≤ α * a k + e k := hrec k
      _ ≤ α * (α ^ k * a 0 + ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j) + e k :=
        add_le_add (mul_le_mul_of_nonneg_left ih hα0) le_rfl
      _ = α ^ (k + 1) * a 0 + (α * (∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j) + e k) := by
        rw [pow_succ']
        ring
      _ = α ^ (k + 1) * a 0 + ∑ j ∈ Finset.range (k + 1), α ^ (k + 1 - 1 - j) * e j := by
        simpa using congrArg (α ^ (k + 1) * a 0 + ·) hsum

/-- Quantitative tail-split bound for `a (k + 1) ≤ α * a k + e k` (`0 ≤ α < 1`): if `e j ≤ M`
globally and `e j ≤ Mm` for `j ≥ m`, then for all `m ≤ k`,
`a k ≤ α ^ k * a 0 + α ^ (k - m) * M / (1 - α) + Mm / (1 - α)`. -/
theorem le_pow_mul_add_tail_split_of_le {α M Mm : ℝ} {a e : ℕ → ℝ} {m k : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hrec : ∀ n, a (n + 1) ≤ α * a n + e n)
    (hM0 : 0 ≤ M) (hM : ∀ j, e j ≤ M)
    (hMm0 : 0 ≤ Mm) (hMm : ∀ j ≥ m, e j ≤ Mm) (hmk : m ≤ k) :
    a k ≤ α ^ k * a 0 + α ^ (k - m) * M / (1 - α) + Mm / (1 - α) := by
  have hconv := le_pow_mul_add_sum_of_le_mul_add hα0 hrec k
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, α ^ i ≤ (1 - α)⁻¹ := by
    intro n
    rw [geom_sum_eq hα1.ne]
    have hnum : 1 - α ^ n ≤ 1 := by linarith [pow_nonneg hα0 n]
    rw [show (α ^ n - 1) / (α - 1) = (1 - α ^ n) / (1 - α) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub], div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h1α.le)).trans_eq (one_mul _)
  have hk_split : k = m + (k - m) := (Nat.add_sub_cancel' hmk).symm
  have hsplit_sum : ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j =
      (∑ j ∈ Finset.range m, α ^ (k - 1 - j) * e j) +
        ∑ i ∈ Finset.range (k - m), α ^ (k - 1 - (m + i)) * e (m + i) := by
    rw [← Finset.sum_range_add (fun j ↦ α ^ (k - 1 - j) * e j) m (k - m), ← hk_split]
  have hhead : ∑ j ∈ Finset.range m, α ^ (k - 1 - j) * e j ≤ α ^ (k - m) * M / (1 - α) := by
    calc
      ∑ j ∈ Finset.range m, α ^ (k - 1 - j) * e j
          ≤ ∑ j ∈ Finset.range m, α ^ (k - m) * α ^ (m - 1 - j) * M := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : k - 1 - j = (k - m) + (m - 1 - j) := by omega
        rw [hexp, pow_add]
        exact mul_le_mul_of_nonneg_left (hM j) (by positivity)
      _ = α ^ (k - m) * M * ∑ j ∈ Finset.range m, α ^ (m - 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = α ^ (k - m) * M * ∑ i ∈ Finset.range m, α ^ i := by
        congr 1
        exact Finset.sum_range_reflect (fun i ↦ α ^ i) m
      _ ≤ α ^ (k - m) * M * (1 - α)⁻¹ :=
        mul_le_mul_of_nonneg_left (hgeom m) (mul_nonneg (pow_nonneg hα0 _) hM0)
      _ = α ^ (k - m) * M / (1 - α) := by rw [div_eq_mul_inv]
  have htail : ∑ i ∈ Finset.range (k - m), α ^ (k - 1 - (m + i)) * e (m + i) ≤ Mm / (1 - α) := by
    calc
      ∑ i ∈ Finset.range (k - m), α ^ (k - 1 - (m + i)) * e (m + i)
          ≤ ∑ i ∈ Finset.range (k - m), α ^ ((k - m) - 1 - i) * Mm := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i < k - m := Finset.mem_range.mp hi
        have hexp : k - 1 - (m + i) = (k - m) - 1 - i := by omega
        rw [hexp]
        exact mul_le_mul_of_nonneg_left (hMm (m + i) (Nat.le_add_right m i)) (pow_nonneg hα0 _)
      _ = Mm * ∑ i ∈ Finset.range (k - m), α ^ ((k - m) - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Mm * ∑ i ∈ Finset.range (k - m), α ^ i := by
        congr 1
        exact Finset.sum_range_reflect (fun i ↦ α ^ i) (k - m)
      _ ≤ Mm * (1 - α)⁻¹ := mul_le_mul_of_nonneg_left (hgeom (k - m)) hMm0
      _ = Mm / (1 - α) := by rw [div_eq_mul_inv]
  linarith

/-- Supremum form of the quantitative tail-split bound (`lem:contractive-vanishing-recurrence(b)`):
for nonnegative `e` bounded above and `m ≤ k`,
`a k ≤ α ^ k * a 0 + α ^ (k - m) * (⨆ j, e j) / (1 - α) + (⨆ j, e (m + j)) / (1 - α)`. -/
theorem le_pow_mul_add_tail_split_sSup {α : ℝ} {a e : ℕ → ℝ} {m k : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (he0 : ∀ j, 0 ≤ e j) (hbdd : BddAbove (Set.range e))
    (hrec : ∀ n, a (n + 1) ≤ α * a n + e n) (hmk : m ≤ k) :
    a k ≤ α ^ k * a 0 + α ^ (k - m) * (⨆ j, e j) / (1 - α) +
      (⨆ j, e (m + j)) / (1 - α) := by
  have hbdd_tail : BddAbove (Set.range fun j ↦ e (m + j)) :=
    hbdd.mono (Set.range_comp_subset_range (fun j ↦ m + j) e)
  refine le_pow_mul_add_tail_split_of_le hα0 hα1 hrec
    (Real.iSup_nonneg he0) (fun j ↦ le_ciSup hbdd j)
    (Real.iSup_nonneg fun j ↦ he0 (m + j)) ?_ hmk
  intro j hmj
  rw [show j = m + (j - m) from (Nat.add_sub_cancel' hmj).symm]
  exact le_ciSup hbdd_tail (j - m)

/-- If a nonnegative sequence `d : ℕ → ℝ` obeys `d (k + 1) ≤ α * d k + ε k` with `0 ≤ α < 1`
and `ε k → 0`, then `d k → 0`. -/
theorem tendsto_zero_of_le_mul_add_vanishing {α : ℝ} {d ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k, d (k + 1) ≤ α * d k + ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [Metric.tendsto_atTop] at hε ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hε ((1 - α) * δ / 2) (by positivity)
  have hshift : ∀ m : ℕ, d (N + m) ≤ α ^ m * d N + (1 - α) * δ / 2 / (1 - α) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith [show (0 : ℝ) < (1 - α) * δ / 2 / (1 - α) by positivity]
    | succ m ih =>
      have hεm : ε (N + m) ≤ (1 - α) * δ / 2 := by
        have hdist := hN (N + m) (Nat.le_add_right N m)
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      have hdiv : (1 - α) * δ / 2 / (1 - α) = δ / 2 := by
        field_simp [h1α.ne']
      rw [← Nat.add_assoc]
      calc
        d (N + m + 1) ≤ α * d (N + m) + ε (N + m) := hrec (N + m)
        _ ≤ α * (α ^ m * d N + (1 - α) * δ / 2 / (1 - α)) + (1 - α) * δ / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih hα0) hεm
        _ = α ^ (m + 1) * d N + (1 - α) * δ / 2 / (1 - α) := by
          rw [hdiv, pow_succ']
          ring
  have hpow : Tendsto (fun m : ℕ ↦ α ^ m * d N) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (d N)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨M, hM⟩ := hpow (δ / 2) (half_pos hδ)
  refine ⟨N + M, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd k)]
  have hk_eq : k = N + (k - N) := (Nat.add_sub_cancel' (le_trans (Nat.le_add_right N M) hk)).symm
  have hM_le : M ≤ k - N := Nat.le_sub_of_add_le' hk
  have hpow_lt : α ^ (k - N) * d N < δ / 2 := by
    have hdist := hM (k - N) hM_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hα0 _) (hd N))] at hdist
    exact hdist
  have hdiv : (1 - α) * δ / 2 / (1 - α) = δ / 2 := by field_simp [h1α.ne']
  rw [hk_eq]
  have hbound := hshift (k - N)
  rw [hdiv] at hbound
  linarith

/-- If `0 ≤ α < 1`, `∀ k, 0 ≤ ε k`, and `ε k → 0`, then `contractiveErrorSeq α ε k → 0`. -/
theorem tendsto_contractiveErrorSeq_zero {α : ℝ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (contractiveErrorSeq α ε) atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_vanishing hα0 hα1
    (contractiveErrorSeq_nonneg hα0 hε0)
    (fun _ ↦ le_rfl)
    (hε.comp (tendsto_add_atTop_nat 1))

/-- Vanishing of the zero-initialized discounted convolution
`k ↦ ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j` when `0 ≤ α < 1`, `0 ≤ e j`, and `e k → 0`. -/
theorem tendsto_sum_pow_mul_vanishing {α : ℝ} {e : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (he0 : ∀ k, 0 ≤ e k) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j) atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_vanishing hα0 hα1
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hα0 _) (he0 j))
    (fun k ↦ le_of_eq <| by
      rw [Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc])
    he

end ContractiveRecurrence

/-! ### Nontrivial Positive and Negative Witnesses -/

namespace WeightedSupFun

/-- Nontrivial nonnegative witness in `WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)`: `x ↦ x ^ 2`. -/
def sqWeightedSupFun : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  ofFun (fun x : ℝ ↦ x ^ 2) zero_le_one fun x ↦ by
    rw [one_mul, abs_of_nonneg (sq_nonneg x)]
    linarith

@[simp, grind =]
theorem sqWeightedSupFun_apply (x : ℝ) : sqWeightedSupFun x = x ^ 2 := rfl

/-- `sqWeightedSupFun` belongs to the nonnegative cone `nonnegSet`. -/
theorem sqWeightedSupFun_mem_nonnegSet :
    sqWeightedSupFun ∈ nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  fun x ↦ sq_nonneg x

/-- The weighted supremum norm of `sqWeightedSupFun` with weight `1 + x ^ 2` equals `1`. -/
theorem norm_sqWeightedSupFun :
    ‖sqWeightedSupFun‖ = 1 := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  apply le_antisymm
  · refine (norm_le_iff zero_le_one).mpr fun x ↦ ?_
    rw [sqWeightedSupFun_apply, one_mul, abs_of_nonneg (sq_nonneg x)]
    linarith
  · by_contra hlt
    push Not at hlt
    have hgap : 0 < 1 - ‖sqWeightedSupFun‖ := sub_pos.mpr hlt
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (1 / (1 - ‖sqWeightedSupFun‖))
    have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hle := abs_div_weight_le_norm sqWeightedSupFun (n : ℝ)
    rw [sqWeightedSupFun_apply, abs_of_nonneg (sq_nonneg _)] at hle
    have hden_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
    have hmul : (n : ℝ) ^ 2 ≤ ‖sqWeightedSupFun‖ * (1 + (n : ℝ) ^ 2) :=
      (div_le_iff₀ hden_pos).mp hle
    have h1 : (1 - ‖sqWeightedSupFun‖) * (n : ℝ) ^ 2 ≤ ‖sqWeightedSupFun‖ := by linarith
    have h2 : 1 < (1 - ‖sqWeightedSupFun‖) * (n : ℝ) := (div_lt_iff₀' hgap).mp hn
    have h3 : (1 : ℝ) < (n : ℝ) := by
      have hnn : 0 ≤ ‖sqWeightedSupFun‖ := norm_nonneg' sqWeightedSupFun
      have hgap_le : 1 - ‖sqWeightedSupFun‖ ≤ 1 := by linarith
      nlinarith
    have h4 : (1 - ‖sqWeightedSupFun‖) * (n : ℝ) < (1 - ‖sqWeightedSupFun‖) * (n : ℝ) ^ 2 := by
      nlinarith
    linarith

/-- Nontrivial signed witness in `WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)`: the constant function
`x ↦ -1`. -/
def negOneWeightedSupFun : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  ofFun (fun _ : ℝ ↦ (-1 : ℝ)) zero_le_one fun x ↦ by
    rw [one_mul, abs_neg, abs_one]
    nlinarith [sq_nonneg x]

@[simp, grind =]
theorem negOneWeightedSupFun_apply (x : ℝ) : negOneWeightedSupFun x = -1 := rfl

/-- Negative membership witness for `nonnegSet`: `negOneWeightedSupFun ∉ nonnegSet`. -/
theorem negOneWeightedSupFun_not_mem_nonnegSet :
    negOneWeightedSupFun ∉ nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2) := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 := h 0
  norm_num at h0

/-- Negative weighted-boundedness witness: `x ↦ x ^ 4` is not bounded by any nonnegative multiple
of `x ↦ 1 + x ^ 2` on `ℝ`. -/
theorem not_weightedSupBounded_pow_four :
    ¬ ∃ C ≥ 0, ∀ x : ℝ, |x ^ 4| ≤ C * (1 + x ^ 2) := by
  rintro ⟨C, hC, h⟩
  set t : ℝ := Real.sqrt (C + 1) + 1
  have ht_pos : 0 < t := by positivity
  have ht2 : C + 1 < t ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (C + 1) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (C + 1) ^ 2 = C + 1 := Real.sq_sqrt (by linarith)
    nlinarith
  have h1 := h t
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)] at h1
  have ht4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
  nlinarith

end WeightedSupFun

end ProbabilityTheory
