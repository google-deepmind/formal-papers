module

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.TrustRegion.ClusterSet

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Penalty Successive Linear Programming: Models and Stationarity

Develops the box-constrained $\ell_1$ penalty model, LP slack reformulation, and predicted-reduction
stationarity theory on finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Box and trust-region domains**: `feasibleBox` and `trBox`, compactness, convexity,
   nonemptiness (`0 ∈ trBox`), radius monotonicity, and Euclidean norm bounds.
2. **Exact $\ell_1$ penalty and piecewise-linear LP slack model**: `l1Penalty` (bridged directly to
   `Optimization.l1Merit`), `l1PenaltyModel`, `pslpSlackObj`, `IsPSLPSubproblemFeasible`,
   `IsPSLPSubproblemOptimal`, exact slack equivalence, and attainment via compactness.
3. **Predicted reduction and scale-invariant stationarity**: `pslpPredRed`, `pslpOptPredRed`,
   unconditional nonnegativity of predicted change at LP optima, and scale-invariance of
   `IsL1PenaltyBoxStationary`.

## Main declarations

- `Optimization.feasibleBox`, `Optimization.trBox`, `Optimization.l1Penalty`,
  `Optimization.l1PenaltyModel`, `Optimization.pslpSlackObj`,
  `Optimization.IsPSLPSubproblemFeasible`, `Optimization.IsPSLPSubproblemOptimal`,
  `Optimization.pslpPredRed`, `Optimization.pslpOptPredRed`,
  `Optimization.IsL1PenaltyBoxStationary`.
- `Optimization.isCompact_trBox`, `Optimization.exists_isPSLPSubproblemOptimal`,
  `Optimization.isPSLPSubproblemOptimal_iff_isMinOn`,
  `Optimization.pslpPredRed_nonneg_of_isPSLPSubproblemOptimal`,
  `Optimization.isL1PenaltyBoxStationary_iff_pslpOptPredRed_eq_zero`.

## References

* Rahul Ranjan Jha, Anamika Dubey, *Network-Level Optimization for Unbalanced Power Distribution
  System: Approximation and Relaxation*, arXiv:2103.00692 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Optimization

/-! ### 1. Box Domains and Trust-Region Boxes -/

section BoxDomains

variable {ι : Type*}

/-- Box constraint domain `{x : EuclideanSpace ℝ ι | ∀ j, l j ≤ x j ∧ x j ≤ u j}`. -/
def feasibleBox (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, l j ≤ x j ∧ x j ≤ u j}

lemma feasibleBox_def (l u : ι → ℝ) :
    feasibleBox l u = {x | ∀ j, l j ≤ x j ∧ x j ≤ u j} := rfl

@[simp, grind =] lemma mem_feasibleBox_iff {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ feasibleBox l u ↔ ∀ j, l j ≤ x j ∧ x j ≤ u j := .rfl

/-- Trust-region box `{d | (∀ j, -s ≤ d j ∧ d j ≤ s) ∧ x + d ∈ feasibleBox l u}`. -/
def trBox (l u : ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {d | (∀ j, -s ≤ d j ∧ d j ≤ s) ∧ x + d ∈ feasibleBox l u}

lemma trBox_def (l u : ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    trBox l u x s = {d | (∀ j, -s ≤ d j ∧ d j ≤ s) ∧ x + d ∈ feasibleBox l u} := rfl

@[simp, grind =] lemma mem_trBox_iff {l u : ι → ℝ} {x d : EuclideanSpace ℝ ι} {s : ℝ} :
    d ∈ trBox l u x s ↔ (∀ j, -s ≤ d j ∧ d j ≤ s) ∧ x + d ∈ feasibleBox l u := .rfl

/-- Zero step belongs to `trBox l u x s` whenever `x ∈ feasibleBox l u` and `0 ≤ s`. -/
theorem zero_mem_trBox {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} {s : ℝ}
    (hx : x ∈ feasibleBox l u) (hs : 0 ≤ s) : (0 : EuclideanSpace ℝ ι) ∈ trBox l u x s := by
  refine ⟨fun j ↦ ?_, by simpa using hx⟩
  simp only [PiLp.zero_apply]
  exact ⟨by linarith, hs⟩

/-- Trust-region box monotonicity in the step radius `s`. -/
theorem trBox_mono_radius {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    trBox l u x s₁ ⊆ trBox l u x s₂ := fun _ hd ↦
  ⟨fun j ↦ ⟨by linarith [(hd.1 j).1], by linarith [(hd.1 j).2]⟩, hd.2⟩

/-- Convex combination of scalar bounds `[lo, hi]`. -/
lemma convex_comb_bounds {a b x y lo hi : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
  have hlo : lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
  have hhi : hi = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Convexity of the feasible box `feasibleBox l u`. -/
theorem convex_feasibleBox (l u : ι → ℝ) : Convex ℝ (feasibleBox l u) := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_comb_bounds ha hb hab (hx j) (hy j)

/-- Convexity of the trust-region box `trBox l u x s`. -/
theorem convex_trBox (l u : ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    Convex ℝ (trBox l u x s) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convex_comb_bounds ha hb hab (hd₁.1 j) (hd₂.1 j)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := hd₁.2 j
    have h2 := hd₂.2 j
    simp only [PiLp.add_apply] at h1 h2
    have hcomb := convex_comb_bounds ha hb hab h1 h2
    have hlin : a * (x j + d₁ j) + b * (x j + d₂ j) = x j + (a * d₁ j + b * d₂ j) := by
      have h1x : a * x j + b * x j = x j := by rw [← add_mul, hab, one_mul]
      linarith
    rwa [hlin] at hcomb

/-- Scaling a step in `trBox l u x s` by `t ∈ [0, 1]` yields a point in `trBox l u x (t * s)`. -/
theorem smul_mem_trBox_of_le_one {l u : ι → ℝ} {x d : EuclideanSpace ℝ ι} {s t : ℝ}
    (hx : x ∈ feasibleBox l u) (hd : d ∈ trBox l u x s)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • d ∈ trBox l u x (t * s) :=
  ⟨fun j ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hd.1 j).1], by nlinarith [(hd.1 j).2]⟩,
   fun j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hd' := hd.2 j
    simp only [PiLp.add_apply] at hd'
    have hcomb := convex_comb_bounds (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) (hx j) hd'
    have hlin : (1 - t) * x j + t * (x j + d j) = x j + t * d j := by ring
    rwa [hlin] at hcomb⟩

/-- Closedness of the feasible box `feasibleBox l u` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_feasibleBox (l u : ι → ℝ) : IsClosed (feasibleBox l u) := by
  rw [feasibleBox_def, show {x : EuclideanSpace ℝ ι | ∀ j, l j ≤ x j ∧ x j ≤ u j} =
      ⋂ j, {x : EuclideanSpace ℝ ι | l j ≤ x j} ∩ {x : EuclideanSpace ℝ ι | x j ≤ u j} by
    ext x; simp]
  refine isClosed_iInter fun j ↦ (isClosed_le continuous_const ?_).inter
    (isClosed_le ?_ continuous_const) <;>
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j)

/-- Closedness of the trust-region box `trBox l u x s` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_trBox (l u : ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    IsClosed (trBox l u x s) := by
  rw [trBox_def]
  have h1 : IsClosed {d : EuclideanSpace ℝ ι | ∀ j, -s ≤ d j ∧ d j ≤ s} := by
    rw [show {d : EuclideanSpace ℝ ι | ∀ j, -s ≤ d j ∧ d j ≤ s} =
        ⋂ j, {d : EuclideanSpace ℝ ι | -s ≤ d j} ∩ {d : EuclideanSpace ℝ ι | d j ≤ s} by
      ext d; simp]
    refine isClosed_iInter fun j ↦ (isClosed_le continuous_const ?_).inter
      (isClosed_le ?_ continuous_const) <;>
      exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j)
  have hadd : Continuous (fun d : EuclideanSpace ℝ ι ↦ x + d) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
      (continuous_const.add (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)))
  have h2 : IsClosed {d : EuclideanSpace ℝ ι | x + d ∈ feasibleBox l u} :=
    (isClosed_feasibleBox l u).preimage hadd
  exact h1.inter h2

private lemma abs_coord_le_norm [Fintype ι] (x : EuclideanSpace ℝ ι) (j : ι) : |x j| ≤ ‖x‖ :=
  PiLp.norm_apply_le x j

/-- Coordinatewise `ℓ∞` bound `|d j| ≤ s` implies Euclidean norm bound `‖d‖ ≤ √|ι| * s`. -/
theorem norm_le_sqrt_card_mul_of_forall_abs_le [Fintype ι] {d : EuclideanSpace ℝ ι} {s : ℝ}
    (hs : 0 ≤ s) (hd : ∀ j, |d j| ≤ s) : ‖d‖ ≤ √(Fintype.card ι : ℝ) * s := by
  rw [EuclideanSpace.norm_eq]
  calc
    √(∑ j, ‖d j‖ ^ 2) ≤ √(∑ _j : ι, s ^ 2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
    _ = √((Fintype.card ι : ℝ) * s ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = √(Fintype.card ι : ℝ) * s := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hs]

/-- Every step `d ∈ trBox l u x s` with `0 ≤ s` satisfies `‖d‖ ≤ √|ι| * s`. -/
theorem norm_le_sqrt_card_mul_of_mem_trBox [Fintype ι] {l u : ι → ℝ} {x d : EuclideanSpace ℝ ι}
    {s : ℝ} (hs : 0 ≤ s) (hd : d ∈ trBox l u x s) :
    ‖d‖ ≤ √(Fintype.card ι : ℝ) * s :=
  norm_le_sqrt_card_mul_of_forall_abs_le hs fun j ↦ abs_le.mpr (hd.1 j)

/-- Compactness of `feasibleBox l u` in finite dimensions. -/
theorem isCompact_feasibleBox [Finite ι] (l u : ι → ℝ) : IsCompact (feasibleBox l u) :=
  (nonempty_fintype ι).elim fun _ ↦ by
    by_cases hne : (feasibleBox l u).Nonempty
    · let M : ℝ := ∑ j : ι, max (|l j|) (|u j|)
      have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
      refine IsCompact.of_isClosed_subset
        (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (√(Fintype.card ι : ℝ) * M))
        (isClosed_feasibleBox l u) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine norm_le_sqrt_card_mul_of_forall_abs_le hM fun j ↦ ?_
      have hj := hx j
      have hle : |x j| ≤ max (|l j|) (|u j|) := abs_le.mpr
        ⟨by linarith [neg_abs_le (l j), le_max_left (|l j|) (|u j|)],
         by linarith [le_abs_self (u j), le_max_right (|l j|) (|u j|)]⟩
      exact hle.trans (Finset.single_le_sum (f := fun k ↦ max (|l k|) (|u k|))
        (fun k _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)) (Finset.mem_univ j))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isCompact_empty

/-- Compactness of `trBox l u x s` in finite dimensions for every `s : ℝ`. -/
theorem isCompact_trBox [Finite ι] (l u : ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    IsCompact (trBox l u x s) :=
  (nonempty_fintype ι).elim fun _ ↦ by
    by_cases hs : 0 ≤ s
    · exact IsCompact.of_isClosed_subset
        (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (√(Fintype.card ι : ℝ) * s))
        (isClosed_trBox l u x s) fun d hd ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact norm_le_sqrt_card_mul_of_mem_trBox hs hd
    · by_cases hne : Nonempty ι
      · obtain ⟨j⟩ := hne
        have hemp : trBox l u x s = ∅ := by
          ext d
          simp only [mem_trBox_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro h _
          linarith [(h j).1, (h j).2]
        rw [hemp]
        exact isCompact_empty
      · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
        have hsub : (trBox l u x s).Subsingleton := fun d₁ _ d₂ _ ↦ by
          ext j; exact hempty.elim j
        exact hsub.isCompact

end BoxDomains

/-! ### 2. Exact l₁ Penalty, Piecewise-Linear Model, and LP Slack Equivalence -/

section PenaltyAndModel

variable {ι κ : Type*}

/-- Exact $\ell_1$ penalty function `f x + W * ∑ i, |g i x - b i|` on `EuclideanSpace ℝ ι`,
bridged directly to `Optimization.l1Merit`. -/
def l1Penalty [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ)
    (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  l1Merit f (fun i y ↦ g i y - b i) (fun j : Empty ↦ j.elim) W x

lemma l1Penalty_def [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ)
    (b : κ → ℝ) (W : ℝ) :
    l1Penalty f g b W =
      l1Merit f (fun i y ↦ g i y - b i) (fun j : Empty ↦ j.elim) W := rfl

@[simp, grind =] lemma l1Penalty_apply [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    l1Penalty f g b W x = f x + W * ∑ i, |g i x - b i| := by
  simp [l1Penalty, l1Merit_apply, l1Violation_apply]

/-- At any constraint-satisfying point `∀ i, g i x = b i`, `l1Penalty` equals `f x`. -/
theorem l1Penalty_eq_obj_of_eq [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} (W : ℝ) {x : EuclideanSpace ℝ ι}
    (hg : ∀ i, g i x = b i) : l1Penalty f g b W x = f x :=
  l1Merit_eq_obj_of_feasible f W (fun i ↦ sub_eq_zero.mpr (hg i)) (fun j ↦ j.elim)

/-- Continuity of `Optimization.l1Penalty`. -/
theorem continuous_l1Penalty [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} (b : κ → ℝ) (W : ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) :
    Continuous (l1Penalty f g b W) :=
  continuous_l1Merit W hf (fun i ↦ (hg i).sub continuous_const) (fun j ↦ j.elim)

/-- First-order piecewise-linear $\ell_1$ model around `x` along step `d`:
`f x + fderiv ℝ f x d + W * ∑ i, |g i x + fderiv ℝ (g i) x d - b i|`. -/
noncomputable def l1PenaltyModel [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ)
    (x d : EuclideanSpace ℝ ι) : ℝ :=
  f x + fderiv ℝ f x d + W * ∑ i, |g i x + fderiv ℝ (g i) x d - b i|

lemma l1PenaltyModel_def [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ)
    (x d : EuclideanSpace ℝ ι) :
    l1PenaltyModel f g b W x d =
      f x + fderiv ℝ f x d + W * ∑ i, |g i x + fderiv ℝ (g i) x d - b i| := rfl

@[simp, grind =] lemma l1PenaltyModel_zero [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    l1PenaltyModel f g b W x 0 = l1Penalty f g b W x := by
  simp [l1PenaltyModel_def, l1Penalty_apply]

/-- Continuity of `Optimization.l1PenaltyModel` in step `d`. -/
theorem continuous_l1PenaltyModel [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    Continuous (l1PenaltyModel f g b W x) := by
  rw [show l1PenaltyModel f g b W x = fun d ↦
      f x + fderiv ℝ f x d + W * ∑ i, |g i x + fderiv ℝ (g i) x d - b i| by ext d; rfl]
  refine (continuous_const.add (fderiv ℝ f x).continuous).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_))
  exact ((continuous_const.add (fderiv ℝ (g i) x).continuous).sub continuous_const).abs

/-- Convexity of `Optimization.l1PenaltyModel f g b W x` on any convex set when `0 ≤ W`. -/
theorem convexOn_l1PenaltyModel [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (x : EuclideanSpace ℝ ι) (S : Set (EuclideanSpace ℝ ι)) (hS : Convex ℝ S) :
    ConvexOn ℝ S (l1PenaltyModel f g b W x) := by
  refine ⟨hS, fun d₁ _ d₂ _ a b' ha hb' hab ↦ ?_⟩
  simp only [l1PenaltyModel_def, smul_eq_mul, map_add, map_smul]
  have hf : f x + (a * fderiv ℝ f x d₁ + b' * fderiv ℝ f x d₂) =
      a * (f x + fderiv ℝ f x d₁) + b' * (f x + fderiv ℝ f x d₂) := by
    have hfx : a * f x + b' * f x = f x := by rw [← add_mul, hab, one_mul]
    linarith
  have hterm : ∀ i,
      |g i x + (a * fderiv ℝ (g i) x d₁ + b' * fderiv ℝ (g i) x d₂) - b i| ≤
        a * |g i x + fderiv ℝ (g i) x d₁ - b i| +
          b' * |g i x + fderiv ℝ (g i) x d₂ - b i| := fun i ↦ by
    have hlin : g i x + (a * fderiv ℝ (g i) x d₁ + b' * fderiv ℝ (g i) x d₂) - b i =
        a * (g i x + fderiv ℝ (g i) x d₁ - b i) +
          b' * (g i x + fderiv ℝ (g i) x d₂ - b i) := by
      have hg : a * (g i x - b i) + b' * (g i x - b i) = g i x - b i := by
        rw [← add_mul, hab, one_mul]
      linarith
    rw [hlin]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']
  have hsum : ∑ i, |g i x + (a * fderiv ℝ (g i) x d₁ + b' * fderiv ℝ (g i) x d₂) - b i| ≤
      a * (∑ i, |g i x + fderiv ℝ (g i) x d₁ - b i|) +
        b' * (∑ i, |g i x + fderiv ℝ (g i) x d₂ - b i|) := by
    calc
      ∑ i, |g i x + (a * fderiv ℝ (g i) x d₁ + b' * fderiv ℝ (g i) x d₂) - b i|
          ≤ ∑ i, (a * |g i x + fderiv ℝ (g i) x d₁ - b i| +
              b' * |g i x + fderiv ℝ (g i) x d₂ - b i|) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = a * (∑ i, |g i x + fderiv ℝ (g i) x d₁ - b i|) +
            b' * (∑ i, |g i x + fderiv ℝ (g i) x d₂ - b i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hWsum := mul_le_mul_of_nonneg_left hsum hW
  linarith

/-- Objective of the PSLP LP slack subproblem: `f x + fderiv ℝ f x d + W * ∑ i, (m i + n i)`. -/
noncomputable def pslpSlackObj [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ) (W : ℝ)
    (x d : EuclideanSpace ℝ ι) (m n : κ → ℝ) : ℝ :=
  f x + fderiv ℝ f x d + W * ∑ i, (m i + n i)

lemma pslpSlackObj_def [Fintype κ] (f : EuclideanSpace ℝ ι → ℝ) (W : ℝ)
    (x d : EuclideanSpace ℝ ι) (m n : κ → ℝ) :
    pslpSlackObj f W x d m n = f x + fderiv ℝ f x d + W * ∑ i, (m i + n i) := rfl

/-- Slack-feasibility for the PSLP LP subproblem at `(x, s)`. -/
def IsPSLPSubproblemFeasible (l u : ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ)
    (b : κ → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) (d : EuclideanSpace ℝ ι) (m n : κ → ℝ) : Prop :=
  d ∈ trBox l u x s ∧
    (∀ i, g i x + fderiv ℝ (g i) x d - b i = m i - n i) ∧
    (∀ i, 0 ≤ m i) ∧ (∀ i, 0 ≤ n i)

@[simp, grind =] lemma isPSLPSubproblemFeasible_iff (l u : ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ)
    (d : EuclideanSpace ℝ ι) (m n : κ → ℝ) :
    IsPSLPSubproblemFeasible l u g b x s d m n ↔
      d ∈ trBox l u x s ∧
        (∀ i, g i x + fderiv ℝ (g i) x d - b i = m i - n i) ∧
        (∀ i, 0 ≤ m i) ∧ (∀ i, 0 ≤ n i) := .rfl

/-- Global optimality of `(dStar, mStar, nStar)` for the PSLP LP slack subproblem at `(x, s)`. -/
def IsPSLPSubproblemOptimal [Fintype κ] (l u : ι → ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ)
    (x : EuclideanSpace ℝ ι) (s : ℝ) (dStar : EuclideanSpace ℝ ι) (mStar nStar : κ → ℝ) : Prop :=
  IsPSLPSubproblemFeasible l u g b x s dStar mStar nStar ∧
    ∀ d m n, IsPSLPSubproblemFeasible l u g b x s d m n →
      pslpSlackObj f W x dStar mStar nStar ≤ pslpSlackObj f W x d m n

/-- The piecewise-linear penalty model never exceeds the LP slack objective at any slack-feasible
tuple when `0 ≤ W`. -/
theorem l1PenaltyModel_le_pslpSlackObj [Fintype κ] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ}
    (hW : 0 ≤ W) {x : EuclideanSpace ℝ ι} {s : ℝ} {d : EuclideanSpace ℝ ι} {m n : κ → ℝ}
    (hfeas : IsPSLPSubproblemFeasible l u g b x s d m n) :
    l1PenaltyModel f g b W x d ≤ pslpSlackObj f W x d m n := by
  rw [l1PenaltyModel_def, pslpSlackObj_def]
  have hsum : ∑ i, |g i x + fderiv ℝ (g i) x d - b i| ≤ ∑ i, (m i + n i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hfeas.2.1 i]
    exact (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hfeas.2.2.1 i), abs_of_nonneg (hfeas.2.2.2 i)])
  gcongr

/-- Exact slack-decomposition witness attaining `pslpSlackObj = l1PenaltyModel` for any
`d ∈ trBox l u x s`. -/
theorem exists_slack_pslpSlackObj_eq_l1PenaltyModel [Fintype κ] {l u : ι → ℝ}
    (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ)
    {x : EuclideanSpace ℝ ι} {s : ℝ} {d : EuclideanSpace ℝ ι} (hd : d ∈ trBox l u x s) :
    ∃ m n : κ → ℝ,
      IsPSLPSubproblemFeasible l u g b x s d m n ∧
        pslpSlackObj f W x d m n = l1PenaltyModel f g b W x d := by
  let r : κ → ℝ := fun i ↦ g i x + fderiv ℝ (g i) x d - b i
  refine ⟨fun i ↦ max (r i) 0, fun i ↦ max (-r i) 0,
    ⟨hd, fun i ↦ ?_, fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _⟩, ?_⟩
  · dsimp only [r]
    rcases le_total (g i x + fderiv ℝ (g i) x d - b i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · simp only [pslpSlackObj_def, l1PenaltyModel_def]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [r]
    rcases le_total (g i x + fderiv ℝ (g i) x d - b i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]

/-- Equivalence between LP slack optimality (`IsPSLPSubproblemOptimal`) and minimizing
`l1PenaltyModel f g b W x` over `trBox l u x s`. -/
theorem isPSLPSubproblemOptimal_iff_isMinOn [Fintype κ] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ}
    (hW : 0 ≤ W) {x : EuclideanSpace ℝ ι} {s : ℝ} {dStar : EuclideanSpace ℝ ι}
    {mStar nStar : κ → ℝ} :
    IsPSLPSubproblemOptimal l u f g b W x s dStar mStar nStar ↔
      IsPSLPSubproblemFeasible l u g b x s dStar mStar nStar ∧
        IsMinOn (l1PenaltyModel f g b W x) (trBox l u x s) dStar ∧
        W * ∑ i, (mStar i + nStar i) = W * ∑ i, |g i x + fderiv ℝ (g i) x dStar - b i| := by
  constructor
  · intro ⟨hfeas, hopt⟩
    obtain ⟨m₀, n₀, hfeas₀, heq₀⟩ :=
      exists_slack_pslpSlackObj_eq_l1PenaltyModel f g b W hfeas.1
    have hle₀ : pslpSlackObj f W x dStar mStar nStar ≤ pslpSlackObj f W x dStar m₀ n₀ :=
      hopt dStar m₀ n₀ hfeas₀
    have hge₀ := l1PenaltyModel_le_pslpSlackObj (f := f) hW hfeas
    have heq_obj : pslpSlackObj f W x dStar mStar nStar = l1PenaltyModel f g b W x dStar :=
      le_antisymm (hle₀.trans_eq heq₀) hge₀
    refine ⟨hfeas, fun d hd ↦ ?_, ?_⟩
    · obtain ⟨m, n, hfd, hobj⟩ := exists_slack_pslpSlackObj_eq_l1PenaltyModel f g b W hd
      exact heq_obj.symm.trans_le ((hopt d m n hfd).trans_eq hobj)
    · rw [pslpSlackObj_def, l1PenaltyModel_def] at heq_obj
      linarith
  · intro ⟨hfeas, hmin, hslack⟩
    refine ⟨hfeas, fun d m n hfd ↦ ?_⟩
    have h1 : pslpSlackObj f W x dStar mStar nStar = l1PenaltyModel f g b W x dStar := by
      rw [pslpSlackObj_def, l1PenaltyModel_def, hslack]
    exact h1.trans_le ((hmin hfd.1).trans (l1PenaltyModel_le_pslpSlackObj hW hfd))

/-- Compactness attainment of a global optimal solution to the PSLP LP slack subproblem whenever
`x ∈ feasibleBox l u` and `0 ≤ s`. -/
theorem exists_isPSLPSubproblemOptimal [Finite ι] [Fintype κ] {l u : ι → ℝ}
    (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ feasibleBox l u) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (dStar : EuclideanSpace ℝ ι) (mStar nStar : κ → ℝ),
      dStar ∈ trBox l u x s ∧
        IsMinOn (l1PenaltyModel f g b W x) (trBox l u x s) dStar ∧
        IsPSLPSubproblemFeasible l u g b x s dStar mStar nStar ∧
        pslpSlackObj f W x dStar mStar nStar = l1PenaltyModel f g b W x dStar ∧
        (0 ≤ W → IsPSLPSubproblemOptimal l u f g b W x s dStar mStar nStar) := by
  have hcomp := isCompact_trBox l u x s
  have hne : (trBox l u x s).Nonempty := ⟨0, zero_mem_trBox hx hs⟩
  obtain ⟨dStar, hdStar, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuous_l1PenaltyModel f g b W x).continuousOn
  obtain ⟨mStar, nStar, hfeas, heq⟩ := exists_slack_pslpSlackObj_eq_l1PenaltyModel f g b W hdStar
  refine ⟨dStar, mStar, nStar, hdStar, hmin, hfeas, heq, fun hW ↦ ?_⟩
  refine (isPSLPSubproblemOptimal_iff_isMinOn hW).mpr ⟨hfeas, hmin, ?_⟩
  rw [pslpSlackObj_def, l1PenaltyModel_def] at heq
  linarith

end PenaltyAndModel

/-! ### 3. Predicted Reduction and Scale-Invariant Stationarity -/

section PredReductionAndStationarity

variable {ι κ : Type*} [Fintype κ]

/-- Predicted penalty reduction `l1Penalty f g b W x - l1PenaltyModel f g b W x d`. -/
noncomputable def pslpPredRed (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ)
    (b : κ → ℝ) (W : ℝ) (x d : EuclideanSpace ℝ ι) : ℝ :=
  l1Penalty f g b W x - l1PenaltyModel f g b W x d

lemma pslpPredRed_def (f : EuclideanSpace ℝ ι → ℝ) (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ)
    (W : ℝ) (x d : EuclideanSpace ℝ ι) :
    pslpPredRed f g b W x d = l1Penalty f g b W x - l1PenaltyModel f g b W x d := rfl

@[simp, grind =] lemma pslpPredRed_zero (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    pslpPredRed f g b W x 0 = 0 := by simp [pslpPredRed_def]

/-- Optimal predicted penalty reduction over the trust-region box `trBox l u x s`:
`l1Penalty f g b W x - sInf (l1PenaltyModel f g b W x '' trBox l u x s)`. -/
noncomputable def pslpOptPredRed (l u : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι)
    (s : ℝ) : ℝ :=
  l1Penalty f g b W x - sInf (l1PenaltyModel f g b W x '' trBox l u x s)

lemma pslpOptPredRed_def (l u : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    pslpOptPredRed l u f g b W x s =
      l1Penalty f g b W x - sInf (l1PenaltyModel f g b W x '' trBox l u x s) := rfl

/-- At any minimizer `dStar` of `l1PenaltyModel` on `trBox l u x s`, `pslpOptPredRed` equals
`pslpPredRed f g b W x dStar`. -/
theorem pslpOptPredRed_eq_pslpPredRed_of_isMinOn {l u : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ} {x dStar : EuclideanSpace ℝ ι}
    {s : ℝ} (hdStar : dStar ∈ trBox l u x s)
    (hmin : IsMinOn (l1PenaltyModel f g b W x) (trBox l u x s) dStar) :
    pslpOptPredRed l u f g b W x s = pslpPredRed f g b W x dStar := by
  have hleast : IsLeast (l1PenaltyModel f g b W x '' trBox l u x s)
      (l1PenaltyModel f g b W x dStar) :=
    ⟨⟨dStar, hdStar, rfl⟩, fun _ ⟨_, hd, hy⟩ ↦ hy ▸ hmin hd⟩
  rw [pslpOptPredRed_def, hleast.csInf_eq, pslpPredRed_def]

/-- **PSLP Theorem 1 (Predicted reduction nonnegativity)**: at any LP optimal solution
`(dStar, mStar, nStar)`, the predicted penalty change is nonnegative (`0 ≤ pslpPredRed`). -/
theorem pslpPredRed_nonneg_of_isPSLPSubproblemOptimal {l u : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ feasibleBox l u) {s : ℝ} (hs : 0 ≤ s)
    {dStar : EuclideanSpace ℝ ι} {mStar nStar : κ → ℝ}
    (hopt : IsPSLPSubproblemOptimal l u f g b W x s dStar mStar nStar) :
    0 ≤ pslpPredRed f g b W x dStar := by
  have hmin := ((isPSLPSubproblemOptimal_iff_isMinOn hW).mp hopt).2.1
  have hle : l1PenaltyModel f g b W x dStar ≤ l1PenaltyModel f g b W x 0 :=
    hmin (zero_mem_trBox hx hs)
  rw [l1PenaltyModel_zero] at hle
  rw [pslpPredRed_def]
  linarith

/-- Nonnegativity of `pslpOptPredRed l u f g b W x s` whenever `x ∈ feasibleBox l u` and
`0 ≤ s`. -/
theorem pslpOptPredRed_nonneg [Finite ι] {l u : ι → ℝ} (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ feasibleBox l u) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pslpOptPredRed l u f g b W x s := by
  obtain ⟨dStar, _, _, hdStar, hmin, _, _, _⟩ :=
    exists_isPSLPSubproblemOptimal f g b W hx hs
  rw [pslpOptPredRed_eq_pslpPredRed_of_isMinOn hdStar hmin]
  have hle : l1PenaltyModel f g b W x dStar ≤ l1PenaltyModel f g b W x 0 :=
    hmin (zero_mem_trBox hx hs)
  rw [l1PenaltyModel_zero] at hle
  rw [pslpPredRed_def]
  linarith

/-- For any feasible step `d ∈ trBox l u x s`, `pslpPredRed f g b W x d ≤ pslpOptPredRed`. -/
theorem pslpPredRed_le_pslpOptPredRed [Finite ι] {l u : ι → ℝ} (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) {x d : EuclideanSpace ℝ ι}
    {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ feasibleBox l u) (hd : d ∈ trBox l u x s) :
    pslpPredRed f g b W x d ≤ pslpOptPredRed l u f g b W x s := by
  obtain ⟨dStar, _, _, hdStar, hmin, _, _, _⟩ :=
    exists_isPSLPSubproblemOptimal f g b W hx hs
  rw [pslpOptPredRed_eq_pslpPredRed_of_isMinOn hdStar hmin, pslpPredRed_def, pslpPredRed_def]
  have hle : l1PenaltyModel f g b W x dStar ≤ l1PenaltyModel f g b W x d := hmin hd
  linarith

/-- Monotonicity of `pslpOptPredRed` in the trust-region radius `s`. -/
theorem pslpOptPredRed_mono_radius [Finite ι] {l u : ι → ℝ} (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ feasibleBox l u) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    pslpOptPredRed l u f g b W x s₁ ≤ pslpOptPredRed l u f g b W x s₂ := by
  obtain ⟨dStar, _, _, hdStar, hmin, _, _, _⟩ :=
    exists_isPSLPSubproblemOptimal f g b W hx hs₁
  rw [pslpOptPredRed_eq_pslpPredRed_of_isMinOn hdStar hmin]
  exact pslpPredRed_le_pslpOptPredRed f g b W (hs₁.trans h) hx (trBox_mono_radius h hdStar)

/-- Box-constrained stationarity for the exact $\ell_1$ penalty `l1Penalty f g b W`:
`x ∈ feasibleBox l u` and `l1Penalty f g b W x ≤ l1PenaltyModel f g b W x d` for all steps `d`
in the unit trust-region box `trBox l u x 1`. -/
def IsL1PenaltyBoxStationary (l u : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ feasibleBox l u ∧
    ∀ d ∈ trBox l u x 1, l1Penalty f g b W x ≤ l1PenaltyModel f g b W x d

@[simp, grind =] lemma isL1PenaltyBoxStationary_iff (l u : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → ℝ) (b : κ → ℝ) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    IsL1PenaltyBoxStationary l u f g b W x ↔
      x ∈ feasibleBox l u ∧
        ∀ d ∈ trBox l u x 1, l1Penalty f g b W x ≤ l1PenaltyModel f g b W x d := .rfl

private lemma forall_trBox_le_scale {l u : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ feasibleBox l u) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hstat : ∀ d ∈ trBox l u x s₁, l1Penalty f g b W x ≤ l1PenaltyModel f g b W x d) :
    ∀ d ∈ trBox l u x s₂, l1Penalty f g b W x ≤ l1PenaltyModel f g b W x d := by
  intro d hd
  by_cases hs₂ : s₂ ≤ 0
  · have hd0 : d = 0 := by
      ext j
      simp only [PiLp.zero_apply]
      linarith [(hd.1 j).1, (hd.1 j).2]
    subst hd0
    rw [l1PenaltyModel_zero]
  · push Not at hs₂
    let t : ℝ := min 1 (s₁ / s₂)
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hs₁ hs₂)
    have ht1 : t ≤ 1 := min_le_left 1 (s₁ / s₂)
    have hts : t * s₂ ≤ s₁ :=
      (mul_le_mul_of_nonneg_right (min_le_right 1 (s₁ / s₂)) hs₂.le).trans_eq
        (div_mul_cancel₀ s₁ hs₂.ne')
    have htd : t • d ∈ trBox l u x s₁ :=
      trBox_mono_radius hts (smul_mem_trBox_of_le_one hx hd ht0.le ht1)
    have hle := hstat (t • d) htd
    have hconv := (convexOn_l1PenaltyModel f g b hW x univ convex_univ).2
      (mem_univ (0 : EuclideanSpace ℝ ι)) (mem_univ d) (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    have heq : (1 - t) • (0 : EuclideanSpace ℝ ι) + t • d = t • d := by simp
    rw [heq, smul_eq_mul, smul_eq_mul, l1PenaltyModel_zero] at hconv
    have ht_ineq : t * l1Penalty f g b W x ≤ t * l1PenaltyModel f g b W x d := by linarith
    exact (mul_le_mul_iff_right₀ ht0).mp ht_ineq

/-- Scale-invariance of `IsL1PenaltyBoxStationary` for any positive trust-region radius `s > 0`.
-/
theorem isL1PenaltyBoxStationary_iff_forall_trBox {l u : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    {x : EuclideanSpace ℝ ι} {s : ℝ} (hs : 0 < s) :
    IsL1PenaltyBoxStationary l u f g b W x ↔
      x ∈ feasibleBox l u ∧
        ∀ d ∈ trBox l u x s, l1Penalty f g b W x ≤ l1PenaltyModel f g b W x d :=
  ⟨fun ⟨hx, h⟩ ↦ ⟨hx, forall_trBox_le_scale hW hx zero_lt_one h⟩,
   fun ⟨hx, h⟩ ↦ ⟨hx, forall_trBox_le_scale hW hx hs h⟩⟩

/-- Stationarity equivalence: for `s > 0`, `x ∈ feasibleBox l u` is $\ell_1$ box stationary iff
the optimal predicted reduction `pslpOptPredRed l u f g b W x s` vanishes. -/
theorem isL1PenaltyBoxStationary_iff_pslpOptPredRed_eq_zero [Finite ι] {l u : ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : κ → EuclideanSpace ℝ ι → ℝ} {b : κ → ℝ} {W : ℝ}
    (hW : 0 ≤ W) {x : EuclideanSpace ℝ ι} (hx : x ∈ feasibleBox l u) {s : ℝ} (hs : 0 < s) :
    IsL1PenaltyBoxStationary l u f g b W x ↔ pslpOptPredRed l u f g b W x s = 0 := by
  rw [isL1PenaltyBoxStationary_iff_forall_trBox hW hs]
  have hcomp := isCompact_trBox l u x s
  have hne : (trBox l u x s).Nonempty := ⟨0, zero_mem_trBox hx hs.le⟩
  obtain ⟨dStar, hdStar, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuous_l1PenaltyModel f g b W x).continuousOn
  rw [pslpOptPredRed_eq_pslpPredRed_of_isMinOn hdStar hmin, pslpPredRed_def]
  constructor
  · intro ⟨_, hall⟩
    have h1 := hall dStar hdStar
    have h2 : l1PenaltyModel f g b W x dStar ≤ l1PenaltyModel f g b W x 0 :=
      hmin (zero_mem_trBox hx hs.le)
    rw [l1PenaltyModel_zero] at h2
    linarith
  · intro hzero
    refine ⟨hx, fun d hd ↦ ?_⟩
    have h2 : l1PenaltyModel f g b W x dStar ≤ l1PenaltyModel f g b W x d := hmin hd
    linarith

end PredReductionAndStationarity

end Optimization
