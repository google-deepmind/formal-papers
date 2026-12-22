module

public import PaperLib.Optimization.IntegerProgramming.SplitCuts.Basic

/-!
# Ch\'etelat--Lodi Subadditive Cuts and Split-Cut Representability

This module develops the Ch\'etelat--Lodi subadditive cut-generating function $\Phi_{w, t}$ on
$\mathbb{R}^m$, its global subadditivity, pure-integer cut validity, optimality of the canonical
threshold $t^\star = \{-b^\top w\}$, and exact realization of Ch\'etelat--Lodi subadditive cuts
as feasible points of the trivial-normalized cut-generating program (CGP):

- The scalar tent function `PaperLib.Optimization.SplitCuts.subaddTent` ($f_t(\alpha) =
  \min(\{\alpha\},\, \frac{t}{1 - t}(1 - \{\alpha\}))$) and vector subadditive function
  `PaperLib.Optimization.SplitCuts.subaddPhi` ($\Phi_{w, t}(y) = f_t(w^\top y) +
  \sum_i \max(-w_i, \frac{t}{1 - t} w_i) y_i$).
- Global subadditivity of `subaddTent` (`subaddTent_add_le`) and `subaddPhi` (`subaddPhi_add_le`),
  nonnegative integer subhomogeneity (`subaddPhi_nsmul_le`), nonpositivity on $-\mathbb{R}_+^m$
  (`subaddPhi_neg_nonpos_of_nonneg`), and validity of the induced pure-integer inequality
  $\sum_j \Phi_{w, t}(-A_j) x_j \ge \Phi_{w, t}(-b)$ on $\mathrm{conv}(X_{\mathrm{int}}(A, b))$
  (`validHalfspaceIneq_convexHull_pureIntRegion_subaddCut`).
- Global threshold dominance (`subaddCut_slack_ge_of_ge`, `subaddCut_slack_mul_ge_of_le`,
  `subaddCut_dominates_of_eq_fract_neg_dotProduct`): for every $w \in \mathbb{R}^m$, the threshold
  $t^\star = \{-b^\top w\} \in [0, 1)$ dominates every other $\hat{t} \in [0, 1)$ on the entire
  linear relaxation $\tilde{X}(A, b)$.
- Exact split-cut realization (`subaddSplitDisj`, `subaddSplitEta`, `subaddSplitU`,
  `subaddSplitV`, `subaddSplitG`, `subaddSplitH`, `subaddSplit_isCgpFeasible_trivial`,
  `subaddSplit_validHalfspaceIneq_convexHull_pureIntRegion`, `subaddSplit_ineq_iff_subaddCut`): for
  $t^\star = \{-b^\top w\}$ and $\eta = \lfloor -b^\top w \rfloor$, the integer disjunction
  $\pi_j = \lfloor -A_j^\top w \rfloor$ (when $\{-A_j^\top w\} \le t^\star$) or
  $\lceil -A_j^\top w \rceil$ (when $\{-A_j^\top w\} > t^\star$) yields a trivial-normalized CGP
  feasible point $(g, h, u, v)$ with $g_j = -(1 - t^\star)\Phi_{w, t^\star}(-A_j)$ and
  $h = -(1 - t^\star)\Phi_{w, t^\star}(-b)$.

## Main declarations

- `PaperLib.Optimization.SplitCuts.subaddTent`, `PaperLib.Optimization.SplitCuts.subaddPhi`,
  `PaperLib.Optimization.SplitCuts.subaddCutVec`: the Ch\'etelat--Lodi scalar tent, vector
  subadditive function, and cut coefficient vector.
- `PaperLib.Optimization.SplitCuts.subaddTent_add_le`,
  `PaperLib.Optimization.SplitCuts.subaddPhi_add_le`,
  `PaperLib.Optimization.SplitCuts.subaddPhi_neg_nonpos_of_nonneg`,
  `PaperLib.Optimization.SplitCuts.validHalfspaceIneq_pureIntRegion_subaddCut`,
  `PaperLib.Optimization.SplitCuts.validHalfspaceIneq_convexHull_pureIntRegion_subaddCut`:
  subadditivity and cut validity for pure-integer programs.
- `PaperLib.Optimization.SplitCuts.subaddCut_slack_ge_of_ge`,
  `PaperLib.Optimization.SplitCuts.subaddCut_slack_mul_ge_of_le`,
  `PaperLib.Optimization.SplitCuts.subaddCut_dominates_of_eq_fract_neg_dotProduct`: global
  dominance of the threshold $t^\star = \{-b^\top w\}$.
- `PaperLib.Optimization.SplitCuts.subaddSplitDisj`,
  `PaperLib.Optimization.SplitCuts.subaddSplitEta`,
  `PaperLib.Optimization.SplitCuts.subaddSplitU`, `PaperLib.Optimization.SplitCuts.subaddSplitV`,
  `PaperLib.Optimization.SplitCuts.subaddSplitG`, `PaperLib.Optimization.SplitCuts.subaddSplitH`,
  `PaperLib.Optimization.SplitCuts.subaddSplitG_eq`,
  `PaperLib.Optimization.SplitCuts.subaddSplitH_eq`,
  `PaperLib.Optimization.SplitCuts.subaddSplit_isCgpFeasible_trivial`,
  `PaperLib.Optimization.SplitCuts.subaddSplit_ineq_iff_subaddCut`: split-cut realization and CGP
  feasibility.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics 271, Springer, 2014, DOI `10.1007/978-3-319-11008-0`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- W. Cook, R. Kannan, and A. Schrijver, *Chvátal closures for mixed integer programming problems*,
  *Math. Program.* **47** (1990), 155--174, DOI `10.1007/bf01580858`.
- A. Caprara and A. N. Letchford, *On the separation of split cuts and related inequalities*,
  *Math. Program.* **94** (2003), 279--294, DOI `10.1007/s10107-002-0320-3`.
- K. Andersen, G. Cornuéjols, and Y. Li, *Reduce-and-Split Cuts: Improving the Performance of
  Mixed-Integer Gomory Cuts*, *Management Science* **51** (2005), 1720--1732,
  DOI `10.1287/mnsc.1050.0382`.
- G. Cornuéjols, *Valid inequalities for mixed integer linear programs*, *Math. Program.*
  **112** (2008), 3--44, DOI `10.1007/s10107-006-0086-0`.
* Gabriele Dragotto, Stefan Clarke, Jaime Fernández Fisac, Bartolomeo Stellato, *Differentiable
  Cutting-plane Layers for Mixed-integer Linear Optimization*, arXiv:2311.03350 (2023) (source
  licensed under CC0 1.0).
-/

public section

open scoped Matrix ENNReal

namespace PaperLib.Optimization.SplitCuts

/-! ### Scalar tent function and Ch\'etelat--Lodi subadditive function -/

section SubadditiveFunction

/-- The scalar tent function $f_t(\alpha) = \min(\{\alpha\},\, \frac{t}{1 - t}(1 - \{\alpha\}))$
underlying the Ch\'etelat--Lodi subadditive cut family. -/
@[expose]
noncomputable def subaddTent (t α : ℝ) : ℝ :=
  min (Int.fract α) (t / (1 - t) * (1 - Int.fract α))

/-- Definitional equality for `subaddTent`. -/
lemma subaddTent_def (t α : ℝ) :
    subaddTent t α = min (Int.fract α) (t / (1 - t) * (1 - Int.fract α)) :=
  rfl

/-- At `0`, `subaddTent t 0 = 0` for every $t \in [0, 1)$. -/
@[simp]
lemma subaddTent_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    subaddTent t 0 = 0 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hnonneg : 0 ≤ t / (1 - t) := div_nonneg ht0 h1t.le
  simp [subaddTent, hnonneg]

/-- `subaddTent t α` is nonnegative for $t \in [0, 1)$. -/
lemma subaddTent_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (α : ℝ) :
    0 ≤ subaddTent t α := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  exact le_min (Int.fract_nonneg α)
    (mul_nonneg (div_nonneg ht0 h1t.le) (by linarith [Int.fract_lt_one α]))

/-- `subaddTent t α ≤ t` for all $t \in [0, 1)$ and $\alpha \in \mathbb{R}$. -/
lemma subaddTent_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (α : ℝ) :
    subaddTent t α ≤ t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  by_cases h : Int.fract α ≤ t
  · exact (min_le_left _ _).trans h
  · push Not at h
    refine (min_le_right _ _).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h1t]
    nlinarith

/-- Clearing the denominator $(1 - t)$ in `subaddTent t α` for $t < 1$. -/
theorem one_sub_mul_subaddTent {t : ℝ} (ht1 : t < 1) (α : ℝ) :
    (1 - t) * subaddTent t α = min ((1 - t) * Int.fract α) (t * (1 - Int.fract α)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [subaddTent_def, mul_min_of_nonneg _ _ h1t.le]
  congr 1
  field_simp [h1t.ne']

/-- When `Int.fract α = t` with $t \in [0, 1)$, `subaddTent t α = t`. -/
lemma subaddTent_eq_self_of_fract_eq {t : ℝ} (ht1 : t < 1) {α : ℝ} (hα : Int.fract α = t) :
    subaddTent t α = t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [subaddTent_def, hα, div_mul_cancel₀ _ h1t.ne', min_self]

/-- **Subadditivity of the scalar tent function.** For every $t \in [0, 1)$ and
$\alpha, \beta \in \mathbb{R}$, $f_t(\alpha + \beta) \le f_t(\alpha) + f_t(\beta)$. -/
theorem subaddTent_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (α β : ℝ) :
    subaddTent t (α + β) ≤ subaddTent t α + subaddTent t β := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  suffices h : (1 - t) * subaddTent t (α + β) ≤ (1 - t) * (subaddTent t α + subaddTent t β) from
    le_of_mul_le_mul_left h h1t
  rw [mul_add, one_sub_mul_subaddTent ht1, one_sub_mul_subaddTent ht1, one_sub_mul_subaddTent ht1]
  set a := Int.fract α
  set b := Int.fract β
  have ha0 : 0 ≤ a := Int.fract_nonneg α
  have ha1 : a < 1 := Int.fract_lt_one α
  have hb0 : 0 ≤ b := Int.fract_nonneg β
  have hb1 : b < 1 := Int.fract_lt_one β
  have hsum_eq : Int.fract (α + β) = if a + b < 1 then a + b else a + b - 1 := by
    have hα : α = (⌊α⌋ : ℝ) + a := (Int.floor_add_fract α).symm
    have hβ : β = (⌊β⌋ : ℝ) + b := (Int.floor_add_fract β).symm
    split_ifs with hab
    · have heq : α + β = ((⌊α⌋ + ⌊β⌋ : ℤ) : ℝ) + (a + b) := by
        push_cast; linarith
      rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨add_nonneg ha0 hb0, hab⟩]
    · push Not at hab
      have heq : α + β = ((⌊α⌋ + ⌊β⌋ + 1 : ℤ) : ℝ) + (a + b - 1) := by
        push_cast; linarith
      rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  rw [hsum_eq]
  split_ifs with hab
  · rcases le_total ((1 - t) * a) (t * (1 - a)) with hma | hma <;>
      rcases le_total ((1 - t) * b) (t * (1 - b)) with hmb | hmb
    · rw [min_eq_left hma, min_eq_left hmb]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left hma, min_eq_right hmb]
      exact (min_le_right _ _).trans (by nlinarith)
    · rw [min_eq_right hma, min_eq_left hmb]
      exact (min_le_right _ _).trans (by nlinarith)
    · rw [min_eq_right hma, min_eq_right hmb]
      exact (min_le_right _ _).trans (by nlinarith)
  · push Not at hab
    rcases le_total ((1 - t) * a) (t * (1 - a)) with hma | hma <;>
      rcases le_total ((1 - t) * b) (t * (1 - b)) with hmb | hmb
    · rw [min_eq_left hma, min_eq_left hmb]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_left hma, min_eq_right hmb]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right hma, min_eq_left hmb]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right hma, min_eq_right hmb]
      exact (min_le_right _ _).trans (by nlinarith)

variable {m : Type*} [Fintype m]

/-- The Ch\'etelat--Lodi subadditive function $\Phi_{w, t} : \mathbb{R}^m \to \mathbb{R}$ defined by
$\Phi_{w, t}(y) = \min(\{w^\top y\},\, \frac{t}{1 - t}(1 - \{w^\top y\})) +
\sum_i \max(-w_i, \frac{t}{1 - t} w_i) y_i$. -/
@[expose]
noncomputable def subaddPhi (w : m → ℝ) (t : ℝ) (y : m → ℝ) : ℝ :=
  subaddTent t (w ⬝ᵥ y) + ∑ i, max (-w i) (t / (1 - t) * w i) * y i

/-- Definitional equality for `subaddPhi`. -/
lemma subaddPhi_def (w : m → ℝ) (t : ℝ) (y : m → ℝ) :
    subaddPhi w t y = subaddTent t (w ⬝ᵥ y) + ∑ i, max (-w i) (t / (1 - t) * w i) * y i :=
  rfl

/-- At `0`, `subaddPhi w t 0 = 0` for every $t \in [0, 1)$. -/
@[simp]
lemma subaddPhi_zero (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    subaddPhi w t 0 = 0 := by
  simp [subaddPhi, subaddTent_zero ht0 ht1]

/-- **Global subadditivity of $\Phi_{w, t}$.** For all $w \in \mathbb{R}^m$, $t \in [0, 1)$, and
$y, z \in \mathbb{R}^m$, $\Phi_{w, t}(y + z) \le \Phi_{w, t}(y) + \Phi_{w, t}(z)$. -/
theorem subaddPhi_add_le (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (y z : m → ℝ) :
    subaddPhi w t (y + z) ≤ subaddPhi w t y + subaddPhi w t z := by
  simp only [subaddPhi_def, dotProduct_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  linarith [subaddTent_add_le ht0 ht1 (w ⬝ᵥ y) (w ⬝ᵥ z)]

/-- Subadditivity of $\Phi_{w, t}$ over finite sums. -/
theorem subaddPhi_sum_le {ι : Type*} (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (s : Finset ι) (f : ι → m → ℝ) :
    subaddPhi w t (∑ k ∈ s, f k) ≤ ∑ k ∈ s, subaddPhi w t (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [subaddPhi_zero w ht0 ht1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := subaddPhi_add_le w ht0 ht1 (f a) (∑ x ∈ s, f x)
    linarith

/-- Nonnegative integer subhomogeneity: $\Phi_{w, t}(k \cdot y) \le k \cdot \Phi_{w, t}(y)$ for
every $k \in \mathbb{N}$ and $t \in [0, 1)$. -/
theorem subaddPhi_nsmul_le (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (k : ℕ) (y : m → ℝ) :
    subaddPhi w t ((k : ℝ) • y) ≤ (k : ℝ) * subaddPhi w t y := by
  induction k with
  | zero => simp [subaddPhi_zero w ht0 ht1]
  | succ k ih =>
    have hsucc : ((k + 1 : ℕ) : ℝ) • y = (k : ℝ) • y + y := by
      push_cast
      rw [add_smul, one_smul]
    rw [hsucc]
    have hadd := subaddPhi_add_le w ht0 ht1 ((k : ℝ) • y) y
    push_cast
    linarith

/-- Clearing $(1 - t)$ in the linear part of `subaddPhi w t y` expresses it via the positive and
negative parts of $w$. -/
lemma one_sub_mul_max_weight {t : ℝ} (ht1 : t < 1) (wi : ℝ) :
    (1 - t) * max (-wi) (t / (1 - t) * wi) = (1 - t) * max (-wi) 0 + t * max wi 0 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [mul_max_of_nonneg _ _ h1t.le]
  have hcancel : (1 - t) * (t / (1 - t) * wi) = t * wi := by
    field_simp [h1t.ne']
  rw [hcancel]
  rcases le_total wi 0 with hle | hge
  · have hneg : 0 ≤ -wi := neg_nonneg.mpr hle
    have hmax1 : max wi 0 = 0 := max_eq_right hle
    have hmax2 : max (-wi) 0 = -wi := max_eq_left hneg
    have hcmp : t * wi ≤ (1 - t) * (-wi) := by
      have : (1 - t) * (-wi) - t * wi = -wi := by ring
      linarith
    rw [max_eq_left hcmp, hmax1, hmax2]
    ring
  · have hmax1 : max wi 0 = wi := max_eq_left hge
    have hmax2 : max (-wi) 0 = 0 := max_eq_right (neg_nonpos.mpr hge)
    have hcmp : (1 - t) * (-wi) ≤ t * wi := by
      have : t * wi - (1 - t) * (-wi) = wi := by ring
      linarith
    rw [max_eq_right hcmp, hmax1, hmax2]
    ring

/-- Scaled evaluation formula for $(1 - t) \Phi_{w, t}(-y)$ in terms of positive and negative parts
of $w$. -/
theorem one_sub_mul_subaddPhi_neg (w : m → ℝ) {t : ℝ} (ht1 : t < 1) (y : m → ℝ) :
    (1 - t) * subaddPhi w t (-y) =
      min ((1 - t) * Int.fract (-(w ⬝ᵥ y))) (t * (1 - Int.fract (-(w ⬝ᵥ y)))) -
        (t * ((fun i ↦ max (w i) 0) ⬝ᵥ y) + (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ y)) := by
  rw [subaddPhi_def, mul_add, one_sub_mul_subaddTent ht1, dotProduct_neg, Finset.mul_sum]
  have hsum :
      ∑ i : m, (1 - t) * (max (-w i) (t / (1 - t) * w i) * (-y) i) =
        -(t * ((fun i ↦ max (w i) 0) ⬝ᵥ y) + (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ y)) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := one_sub_mul_max_weight ht1 (w i)
    calc
      (1 - t) * (max (-w i) (t / (1 - t) * w i) * -y i)
        = -(((1 - t) * max (-w i) (t / (1 - t) * w i)) * y i) := by ring
      _ = -(((1 - t) * max (-w i) 0 + t * max (w i) 0) * y i) := by rw [h]
      _ = -(t * (max (w i) 0 * y i) + (1 - t) * (max (-w i) 0 * y i)) := by ring
  rw [hsum]
  ring

/-- **Nonpositivity on $-\mathbb{R}_+^m$.** For every $w \in \mathbb{R}^m$, $t \in [0, 1)$, and
$s \ge 0$, we have $\Phi_{w, t}(-s) \le 0$. -/
theorem subaddPhi_neg_nonpos_of_nonneg (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {s : m → ℝ} (hs : 0 ≤ s) :
    subaddPhi w t (-s) ≤ 0 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  suffices h : (1 - t) * subaddPhi w t (-s) ≤ 0 from
    nonpos_of_mul_nonpos_right h h1t
  rw [one_sub_mul_subaddPhi_neg w ht1 s]
  have hwp_nonneg : 0 ≤ (fun i ↦ max (w i) 0) ⬝ᵥ s :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hs i)
  have hwm_nonneg : 0 ≤ (fun i ↦ max (-w i) 0) ⬝ᵥ s :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hs i)
  have hdiff : (fun i ↦ max (w i) 0) ⬝ᵥ s - (fun i ↦ max (-w i) 0) ⬝ᵥ s = w ⬝ᵥ s := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  rcases le_or_gt 0 (w ⬝ᵥ s) with hws | hws
  · by_cases h1 : 1 ≤ w ⬝ᵥ s
    · have hmin :
          min ((1 - t) * Int.fract (-(w ⬝ᵥ s))) (t * (1 - Int.fract (-(w ⬝ᵥ s)))) ≤ t := by
        refine (min_le_right _ _).trans ?_
        have := Int.fract_nonneg (-(w ⬝ᵥ s))
        nlinarith
      nlinarith
    · push Not at h1
      by_cases h0 : w ⬝ᵥ s = 0
      · have hmin :
            min ((1 - t) * Int.fract (-(w ⬝ᵥ s))) (t * (1 - Int.fract (-(w ⬝ᵥ s)))) ≤ 0 := by
          refine (min_le_left _ _).trans ?_
          simp [h0]
        nlinarith
      · have hpos : 0 < w ⬝ᵥ s := lt_of_le_of_ne hws (Ne.symm h0)
        have hfract : Int.fract (-(w ⬝ᵥ s)) = 1 - w ⬝ᵥ s := by
          have heq : -(w ⬝ᵥ s) = ((-1 : ℤ) : ℝ) + (1 - w ⬝ᵥ s) := by push_cast; ring
          rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        have hmin :
            min ((1 - t) * Int.fract (-(w ⬝ᵥ s))) (t * (1 - Int.fract (-(w ⬝ᵥ s)))) ≤
              t * (w ⬝ᵥ s) := by
          refine (min_le_right _ _).trans ?_
          rw [hfract]; linarith
        nlinarith
  · by_cases h1 : 1 ≤ -(w ⬝ᵥ s)
    · have hmin :
          min ((1 - t) * Int.fract (-(w ⬝ᵥ s))) (t * (1 - Int.fract (-(w ⬝ᵥ s)))) ≤ 1 - t := by
        refine (min_le_left _ _).trans ?_
        have := Int.fract_lt_one (-(w ⬝ᵥ s))
        nlinarith
      nlinarith
    · push Not at h1
      have hfract : Int.fract (-(w ⬝ᵥ s)) = -(w ⬝ᵥ s) :=
        Int.fract_eq_self.mpr ⟨by linarith, h1⟩
      have hmin :
          min ((1 - t) * Int.fract (-(w ⬝ᵥ s))) (t * (1 - Int.fract (-(w ⬝ᵥ s)))) ≤
            (1 - t) * (-(w ⬝ᵥ s)) := by
        refine (min_le_left _ _).trans ?_
        rw [hfract]
      nlinarith

/-- The Ch\'etelat--Lodi subadditive cut vector on columns of `-A`, with $j$-th entry
$\Phi_{w, t}(-A_j)$ where $A_j$ is the $j$-th column of $A$. -/
@[expose]
noncomputable def subaddCutVec {n : Type*} (A : Matrix m n ℝ) (w : m → ℝ) (t : ℝ) : n → ℝ :=
  fun j ↦ subaddPhi w t (fun i ↦ -A i j)

/-- Coordinate evaluation of `subaddCutVec`. -/
@[grind =]
lemma subaddCutVec_apply {n : Type*} (A : Matrix m n ℝ) (w : m → ℝ) (t : ℝ) (j : n) :
    subaddCutVec A w t j = subaddPhi w t (fun i ↦ -A i j) :=
  rfl

/-- **Validity of Ch\'etelat--Lodi subadditive inequalities for pure-integer programs.** For any
$w \in \mathbb{R}^m$ and $t \in [0, 1)$, every pure-integer point $x \in \tilde{X}(A, b) \cap
\mathbb{Z}^n$ satisfies $\sum_j \Phi_{w, t}(-A_j) x_j \ge \Phi_{w, t}(-b)$, i.e.,
$(-\Phi_{w, t}(-A))^\top x \le -\Phi_{w, t}(-b)$. -/
theorem validHalfspaceIneq_pureIntRegion_subaddCut {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ValidHalfspaceIneq (pureIntRegion A b) (-subaddCutVec A w t) (-subaddPhi w t (-b)) := by
  refine ⟨fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨hAx, hx0⟩, hxint⟩
  rw [mem_intPoints_iff] at hxint
  have hnat : ∀ j, ∃ k : ℕ, (k : ℝ) = x j := by
    intro j
    obtain ⟨z, hz⟩ := hxint j
    have hz0 : 0 ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := hz.symm ▸ hx0 j
      exact_mod_cast this
    refine ⟨z.toNat, ?_⟩
    have hcast : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by rw [Int.toNat_of_nonneg hz0]
    exact_mod_cast hcast.trans hz
  choose k hk using hnat
  let s : m → ℝ := b - A *ᵥ x
  have hs0 : 0 ≤ s := fun i ↦ sub_nonneg.mpr (hAx i)
  have hdecomp : -b = (∑ j : n, (k j : ℝ) • (fun i ↦ -A i j)) + (-s) := by
    ext i
    simp only [s, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    have hmul : ∑ j : n, (k j : ℝ) * -A i j = -(∑ j : n, A i j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hk j]; ring
    linarith
  have h1 : subaddPhi w t (-b) ≤
      subaddPhi w t (∑ j : n, (k j : ℝ) • (fun i ↦ -A i j)) + subaddPhi w t (-s) := by
    rw [hdecomp]
    exact subaddPhi_add_le w ht0 ht1 _ _
  have h2 : subaddPhi w t (∑ j : n, (k j : ℝ) • (fun i ↦ -A i j)) ≤
      ∑ j : n, subaddPhi w t ((k j : ℝ) • (fun i ↦ -A i j)) :=
    subaddPhi_sum_le w ht0 ht1 Finset.univ _
  have h3 : ∑ j : n, subaddPhi w t ((k j : ℝ) • (fun i ↦ -A i j)) ≤
      subaddCutVec A w t ⬝ᵥ x := by
    simp only [dotProduct, subaddCutVec_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hk j, mul_comm]
    exact subaddPhi_nsmul_le w ht0 ht1 (k j) _
  have h4 : subaddPhi w t (-s) ≤ 0 := subaddPhi_neg_nonpos_of_nonneg w ht0 ht1 hs0
  rw [neg_dotProduct]
  linarith

/-- The Ch\'etelat--Lodi subadditive inequality is valid for $\mathrm{conv}(X_{\mathrm{int}}(A, b))$
for every $w \in \mathbb{R}^m$ and $t \in [0, 1)$. -/
theorem validHalfspaceIneq_convexHull_pureIntRegion_subaddCut {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ValidHalfspaceIneq (convexHull ℝ (pureIntRegion A b))
      (-subaddCutVec A w t) (-subaddPhi w t (-b)) :=
  validHalfspaceIneq_convexHull_iff.mpr (validHalfspaceIneq_pureIntRegion_subaddCut A b w ht0 ht1)

/-! ### Global threshold dominance of `t⋆ = {-bᵀ w}` -/

/-- Exact slack identity for the Ch\'etelat--Lodi subadditive inequality on any vector `x`:
multiplying by $(1 - t)$ separates the tent terms from the linear slack term in $s = b - A x$. -/
private lemma one_sub_mul_subaddCut_slack {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) {t : ℝ} (ht1 : t < 1) (x : n → ℝ) :
    (1 - t) * (subaddCutVec A w t ⬝ᵥ x - subaddPhi w t (-b)) =
      (∑ j : n, (1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j) -
        (1 - t) * subaddTent t (-(w ⬝ᵥ b)) +
        (t * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
         (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x))) := by
  have hcol :
      (1 - t) * (subaddCutVec A w t ⬝ᵥ x) =
        (∑ j : n, (1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j) -
          (t * ((fun i ↦ max (w i) 0) ⬝ᵥ (A *ᵥ x)) +
           (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ (A *ᵥ x))) := by
    simp only [dotProduct, subaddCutVec_apply, Finset.mul_sum]
    have hterm : ∀ j : n,
        (1 - t) * (subaddPhi w t (fun i ↦ -A i j) * x j) =
          (1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j -
            (t * (∑ i : m, max (w i) 0 * A i j) * x j +
             (1 - t) * (∑ i : m, max (-w i) 0 * A i j) * x j) := by
      intro j
      have hphi := one_sub_mul_subaddPhi_neg w ht1 (fun i ↦ A i j)
      have hneg : -(fun i ↦ A i j) = (fun i ↦ -A i j) := rfl
      rw [hneg, ← one_sub_mul_subaddTent ht1] at hphi
      have hmul := congrArg (· * x j) hphi
      change (1 - t) * subaddPhi w t (fun i ↦ -A i j) * x j =
          ((1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) -
            (t * (∑ i : m, max (w i) 0 * A i j) +
             (1 - t) * (∑ i : m, max (-w i) 0 * A i j))) * x j at hmul
      linarith
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsw : ∀ c : m → ℝ,
        ∑ j : n, (t * ∑ i : m, c i * A i j) * x j =
          t * ∑ i : m, c i * (A *ᵥ x) i := by
      intro c
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsw2 : ∀ c : m → ℝ,
        ∑ j : n, ((1 - t) * ∑ i : m, c i * A i j) * x j =
          (1 - t) * ∑ i : m, c i * (A *ᵥ x) i := by
      intro c
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsw (fun i ↦ max (w i) 0), hsw2 (fun i ↦ max (-w i) 0)]
    simp only [dotProduct, Finset.mul_sum]
  have hb := one_sub_mul_subaddPhi_neg w ht1 b
  rw [← one_sub_mul_subaddTent ht1] at hb
  rw [mul_sub, hcol, hb]
  simp only [dotProduct_sub]
  ring

/-- For $\hat{t} \ge t^\star = \{-b^\top w\}$, the subadditive inequality at $\hat{t}$ has
pointwise greater-or-equal slack than at $t^\star$ on the entire linear relaxation
$\tilde{X}(A, b)$. -/
theorem subaddCut_slack_ge_of_ge {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ)
    {t t' : ℝ} (ht : t = Int.fract (-(b ⬝ᵥ w))) (htt' : t ≤ t') (ht'1 : t' < 1)
    {x : n → ℝ} (hx : x ∈ relaxRegion A b) :
    subaddCutVec A w t ⬝ᵥ x - subaddPhi w t (-b) ≤
      subaddCutVec A w t' ⬝ᵥ x - subaddPhi w t' (-b) := by
  have ht1 : t < 1 := ht ▸ Int.fract_lt_one _
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1t' : 0 < 1 - t' := sub_pos.mpr ht'1
  have hfrac_le : t / (1 - t) ≤ t' / (1 - t') := by
    rw [div_le_div_iff₀ h1t h1t']
    nlinarith
  have htent_mono : ∀ α : ℝ, subaddTent t α ≤ subaddTent t' α := fun α ↦
    min_le_min le_rfl (mul_le_mul_of_nonneg_right hfrac_le (by linarith [Int.fract_lt_one α]))
  have htent_b_t : subaddTent t (-(w ⬝ᵥ b)) = t := by
    apply subaddTent_eq_self_of_fract_eq ht1
    rw [dotProduct_comm, ← ht]
  have htent_b_t' : subaddTent t' (-(w ⬝ᵥ b)) = t := by
    rw [subaddTent_def, dotProduct_comm w b, ← ht]
    refine min_eq_left ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ h1t']
    nlinarith
  have hs0 : 0 ≤ b - A *ᵥ x := fun i ↦ sub_nonneg.mpr (hx.1 i)
  have hwp : 0 ≤ (fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hs0 i)
  have heq_t :
      subaddCutVec A w t ⬝ᵥ x - subaddPhi w t (-b) =
        (∑ j : n, subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j) -
          subaddTent t (-(w ⬝ᵥ b)) +
          (t / (1 - t) * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
           (fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x)) := by
    have h := one_sub_mul_subaddCut_slack A b w ht1 x
    have hdiv := congrArg ((1 - t)⁻¹ * ·) h
    change (1 - t)⁻¹ * ((1 - t) * (subaddCutVec A w t ⬝ᵥ x - subaddPhi w t (-b))) =
        (1 - t)⁻¹ * ((∑ j : n, (1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j) -
          (1 - t) * subaddTent t (-(w ⬝ᵥ b)) +
          (t * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
           (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x)))) at hdiv
    rw [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul] at hdiv
    rw [hdiv]
    have hsum :
        (1 - t)⁻¹ * ∑ j : n, (1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j =
          ∑ j : n, subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [h1t.ne']
    rw [mul_add, mul_sub, hsum]
    field_simp [h1t.ne']
  have heq_t' :
      subaddCutVec A w t' ⬝ᵥ x - subaddPhi w t' (-b) =
        (∑ j : n, subaddTent t' (-(w ⬝ᵥ fun i ↦ A i j)) * x j) -
          subaddTent t' (-(w ⬝ᵥ b)) +
          (t' / (1 - t') * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
           (fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x)) := by
    have h := one_sub_mul_subaddCut_slack A b w ht'1 x
    have hdiv := congrArg ((1 - t')⁻¹ * ·) h
    change (1 - t')⁻¹ * ((1 - t') * (subaddCutVec A w t' ⬝ᵥ x - subaddPhi w t' (-b))) =
        (1 - t')⁻¹ * ((∑ j : n, (1 - t') * subaddTent t' (-(w ⬝ᵥ fun i ↦ A i j)) * x j) -
          (1 - t') * subaddTent t' (-(w ⬝ᵥ b)) +
          (t' * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
           (1 - t') * ((fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x)))) at hdiv
    rw [← mul_assoc, inv_mul_cancel₀ h1t'.ne', one_mul] at hdiv
    rw [hdiv]
    have hsum :
        (1 - t')⁻¹ * ∑ j : n, (1 - t') * subaddTent t' (-(w ⬝ᵥ fun i ↦ A i j)) * x j =
          ∑ j : n, subaddTent t' (-(w ⬝ᵥ fun i ↦ A i j)) * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [h1t'.ne']
    rw [mul_add, mul_sub, hsum]
    field_simp [h1t'.ne']
  rw [heq_t, heq_t', htent_b_t, htent_b_t']
  have hsum_le :
      ∑ j : n, subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j ≤
        ∑ j : n, subaddTent t' (-(w ⬝ᵥ fun i ↦ A i j)) * x j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (htent_mono _) (hx.2 j)
  have hlin_le := mul_le_mul_of_nonneg_right hfrac_le hwp
  linarith

/-- For $0 \le \hat{t} \le t^\star = \{-b^\top w\}$ with $t^\star > 0$, the scaled slack at
$\hat{t}$ dominates $\frac{\hat{t}}{t^\star}$ times the scaled slack at $t^\star$ on
$\tilde{X}(A, b)$. -/
theorem subaddCut_slack_mul_ge_of_le {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ)
    {t t' : ℝ} (ht : t = Int.fract (-(b ⬝ᵥ w))) (htpos : 0 < t)
    (ht'0 : 0 ≤ t') (ht't : t' ≤ t)
    {x : n → ℝ} (hx : x ∈ relaxRegion A b) :
    (t' / t) * ((1 - t) * (subaddCutVec A w t ⬝ᵥ x - subaddPhi w t (-b))) ≤
      (1 - t') * (subaddCutVec A w t' ⬝ᵥ x - subaddPhi w t' (-b)) := by
  have ht1 : t < 1 := ht ▸ Int.fract_lt_one _
  have ht'1 : t' < 1 := lt_of_le_of_lt ht't ht1
  have hlam0 : 0 ≤ t' / t := div_nonneg ht'0 htpos.le
  have hlam1 : t' / t ≤ 1 := (div_le_one htpos).mpr ht't
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlam_1t : (t' / t) * (1 - t) ≤ 1 - t' := by
    calc
      (t' / t) * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right hlam1 h1t.le
      _ = 1 - t := one_mul _
      _ ≤ 1 - t' := by linarith
  have htent_scale : ∀ α : ℝ,
      (t' / t) * ((1 - t) * subaddTent t α) ≤ (1 - t') * subaddTent t' α := by
    intro α
    rw [one_sub_mul_subaddTent ht1, one_sub_mul_subaddTent ht'1, mul_min_of_nonneg _ _ hlam0]
    refine min_le_min ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlam_1t (Int.fract_nonneg α)
    · rw [← mul_assoc, div_mul_cancel₀ _ htpos.ne']
  have htent_b_eq :
      (t' / t) * ((1 - t) * subaddTent t (-(w ⬝ᵥ b))) =
        (1 - t') * subaddTent t' (-(w ⬝ᵥ b)) := by
    rw [one_sub_mul_subaddTent ht1, one_sub_mul_subaddTent ht'1, dotProduct_comm w b, ← ht]
    have hmin_t : min ((1 - t) * t) (t * (1 - t)) = t * (1 - t) := by
      rw [mul_comm (1 - t) t, min_self]
    have hmin_t' : min ((1 - t') * t) (t' * (1 - t)) = t' * (1 - t) :=
      min_eq_right (by nlinarith)
    rw [hmin_t, hmin_t', ← mul_assoc, div_mul_cancel₀ _ htpos.ne']
  rw [one_sub_mul_subaddCut_slack A b w ht1 x, one_sub_mul_subaddCut_slack A b w ht'1 x]
  rw [mul_add, mul_sub, htent_b_eq]
  have hs0 : 0 ≤ b - A *ᵥ x := fun i ↦ sub_nonneg.mpr (hx.1 i)
  have hwm : 0 ≤ (fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hs0 i)
  have hsum_le :
      (t' / t) * ∑ j : n, (1 - t) * subaddTent t (-(w ⬝ᵥ fun i ↦ A i j)) * x j ≤
        ∑ j : n, (1 - t') * subaddTent t' (-(w ⬝ᵥ fun i ↦ A i j)) * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (htent_scale _) (hx.2 j)
  have hlin_le :
      (t' / t) * (t * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
        (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x))) ≤
      t' * ((fun i ↦ max (w i) 0) ⬝ᵥ (b - A *ᵥ x)) +
        (1 - t') * ((fun i ↦ max (-w i) 0) ⬝ᵥ (b - A *ᵥ x)) := by
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ htpos.ne', ← mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hlam_1t hwm) _
  linarith

/-- **Dominance of $t^\star = \{-b^\top w\}$.** For every $w \in \mathbb{R}^m$ and every
$\hat{t} \in [0, 1)$, every point $x \in \tilde{X}(A, b)$ satisfying the subadditive inequality
at $t^\star = \{-b^\top w\}$ also satisfies the subadditive inequality at $\hat{t}$. -/
theorem subaddCut_dominates_of_eq_fract_neg_dotProduct {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ)
    (w : m → ℝ) {t t' : ℝ} (ht : t = Int.fract (-(b ⬝ᵥ w))) (ht'0 : 0 ≤ t') (ht'1 : t' < 1)
    {x : n → ℝ} (hx : x ∈ relaxRegion A b)
    (hcut : subaddPhi w t (-b) ≤ subaddCutVec A w t ⬝ᵥ x) :
    subaddPhi w t' (-b) ≤ subaddCutVec A w t' ⬝ᵥ x := by
  rcases le_or_gt t t' with hle | hgt
  · have h := subaddCut_slack_ge_of_ge A b w ht hle ht'1 hx
    linarith
  · have htpos : 0 < t := lt_of_le_of_lt ht'0 hgt
    have ht1 : t < 1 := ht ▸ Int.fract_lt_one _
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have h1t' : 0 < 1 - t' := sub_pos.mpr ht'1
    have h := subaddCut_slack_mul_ge_of_le A b w ht htpos ht'0 hgt.le hx
    have hnonneg : 0 ≤ (t' / t) * ((1 - t) * (subaddCutVec A w t ⬝ᵥ x - subaddPhi w t (-b))) :=
      mul_nonneg (div_nonneg ht'0 htpos.le) (mul_nonneg h1t.le (sub_nonneg.mpr hcut))
    have hprod : 0 ≤ (1 - t') * (subaddCutVec A w t' ⬝ᵥ x - subaddPhi w t' (-b)) :=
      le_trans hnonneg h
    linarith [nonneg_of_mul_nonneg_right hprod h1t']

/-! ### Split-cut realization of Ch\'etelat--Lodi subadditive cuts -/

/-- The integer split disjunction vector $\pi \in \mathbb{Z}^n$ realizing the Ch\'etelat--Lodi
subadditive cut for $(A, b, w)$ at $t^\star = \{-b^\top w\}$:
$\pi_j = \lfloor -A_j^\top w \rfloor$ if $\{-A_j^\top w\} \le t^\star$ and
$\lceil -A_j^\top w \rceil$ otherwise. -/
@[expose]
noncomputable def subaddSplitDisj {n : Type*} (A : Matrix m n ℝ) (b : m → ℝ)
    (w : m → ℝ) (j : n) : ℤ :=
  if Int.fract (-((fun i ↦ A i j) ⬝ᵥ w)) ≤ Int.fract (-(b ⬝ᵥ w)) then
    ⌊-((fun i ↦ A i j) ⬝ᵥ w)⌋
  else
    ⌈-((fun i ↦ A i j) ⬝ᵥ w)⌉

/-- The integer split threshold $\eta = \lfloor -b^\top w \rfloor$ realizing the Ch\'etelat--Lodi
subadditive cut. -/
@[expose]
noncomputable def subaddSplitEta (b : m → ℝ) (w : m → ℝ) : ℤ :=
  ⌊-(b ⬝ᵥ w)⌋

/-- The lower-branch CGP multiplier $u = (w_+, 1 - t^\star)$ with $t^\star = \{-b^\top w\}$. -/
@[expose]
noncomputable def subaddSplitU (b : m → ℝ) (w : m → ℝ) : m ⊕ Unit → ℝ :=
  Sum.elim (fun i ↦ max (w i) 0) (fun _ ↦ 1 - Int.fract (-(b ⬝ᵥ w)))

/-- The upper-branch CGP multiplier $v = (w_-, t^\star)$ with $t^\star = \{-b^\top w\}$. -/
@[expose]
noncomputable def subaddSplitV (b : m → ℝ) (w : m → ℝ) : m ⊕ Unit → ℝ :=
  Sum.elim (fun i ↦ max (-w i) 0) (fun _ ↦ Int.fract (-(b ⬝ᵥ w)))

/-- The split-cut coefficient vector $g = \mathrm{cgpOptimalCut}(A, \pi, u, v)$ associated with
$(A, b, w)$. -/
@[expose]
noncomputable def subaddSplitG {n : Type*} (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) : n → ℝ :=
  cgpOptimalCut A (fun j ↦ (subaddSplitDisj A b w j : ℝ))
    (subaddSplitU b w) (subaddSplitV b w)

/-- The split-cut right-hand side $h = b^\top w_- - t^\star (\eta + 1)$ associated with
$(A, b, w)$. -/
@[expose]
noncomputable def subaddSplitH (b : m → ℝ) (w : m → ℝ) : ℝ :=
  disjRhsV b (subaddSplitEta b w : ℝ) (subaddSplitV b w)

/-- Definitional equality for `subaddSplitU` on row indices. -/
@[simp]
lemma subaddSplitU_inl (b : m → ℝ) (w : m → ℝ) (i : m) :
    subaddSplitU b w (Sum.inl i) = max (w i) 0 :=
  rfl

/-- Definitional equality for `subaddSplitU` on the disjunction index. -/
@[simp]
lemma subaddSplitU_inr (b : m → ℝ) (w : m → ℝ) :
    subaddSplitU b w (Sum.inr ()) = 1 - Int.fract (-(b ⬝ᵥ w)) :=
  rfl

/-- Definitional equality for `subaddSplitV` on row indices. -/
@[simp]
lemma subaddSplitV_inl (b : m → ℝ) (w : m → ℝ) (i : m) :
    subaddSplitV b w (Sum.inl i) = max (-w i) 0 :=
  rfl

/-- Definitional equality for `subaddSplitV` on the disjunction index. -/
@[simp]
lemma subaddSplitV_inr (b : m → ℝ) (w : m → ℝ) :
    subaddSplitV b w (Sum.inr ()) = Int.fract (-(b ⬝ᵥ w)) :=
  rfl

/-- `subaddSplitU` is coordinatewise nonnegative. -/
lemma subaddSplitU_nonneg (b : m → ℝ) (w : m → ℝ) : 0 ≤ subaddSplitU b w := by
  intro r
  cases r with
  | inl i => exact le_max_right _ _
  | inr x =>
    cases x
    exact sub_nonneg.mpr (Int.fract_lt_one _).le

/-- `subaddSplitV` is coordinatewise nonnegative. -/
lemma subaddSplitV_nonneg (b : m → ℝ) (w : m → ℝ) : 0 ≤ subaddSplitV b w := by
  intro r
  cases r with
  | inl i => exact le_max_right _ _
  | inr x =>
    cases x
    exact Int.fract_nonneg _

/-- Exact equality of both right-hand side branches:
$b^\top w_+ + (1 - t^\star)\eta = b^\top w_- - t^\star(\eta + 1)$. -/
theorem subaddSplit_disjRhsU_eq_disjRhsV (b : m → ℝ) (w : m → ℝ) :
    disjRhsU b (subaddSplitEta b w : ℝ) (subaddSplitU b w) =
      disjRhsV b (subaddSplitEta b w : ℝ) (subaddSplitV b w) := by
  simp only [disjRhsU_eq, disjRhsV_eq, subaddSplitU_inl, subaddSplitU_inr,
    subaddSplitV_inl, subaddSplitV_inr, subaddSplitEta]
  have hdiff : b ⬝ᵥ (fun i ↦ max (w i) 0) - b ⬝ᵥ (fun i ↦ max (-w i) 0) = b ⬝ᵥ w := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hfl : (⌊-(b ⬝ᵥ w)⌋ : ℝ) + Int.fract (-(b ⬝ᵥ w)) = -(b ⬝ᵥ w) :=
    Int.floor_add_fract _
  linarith

/-- Exact formula for `subaddSplitH`: $h = -(1 - t^\star) \Phi_{w, t^\star}(-b)$ where
$t^\star = \{-b^\top w\}$. -/
theorem subaddSplitH_eq (b : m → ℝ) (w : m → ℝ) :
    subaddSplitH b w = -(1 - Int.fract (-(b ⬝ᵥ w))) * subaddPhi w (Int.fract (-(b ⬝ᵥ w))) (-b) := by
  set t := Int.fract (-(b ⬝ᵥ w))
  have ht1 : t < 1 := Int.fract_lt_one _
  have hphi := one_sub_mul_subaddPhi_neg w ht1 b
  have hcomm : w ⬝ᵥ b = b ⬝ᵥ w := dotProduct_comm w b
  have hmin : min ((1 - t) * Int.fract (-(w ⬝ᵥ b))) (t * (1 - Int.fract (-(w ⬝ᵥ b)))) =
      t * (1 - t) := by
    rw [hcomm]
    change min ((1 - t) * t) (t * (1 - t)) = t * (1 - t)
    rw [mul_comm (1 - t) t, min_self]
  rw [hmin] at hphi
  have hcomb :
      subaddSplitH b w =
        t * disjRhsU b (subaddSplitEta b w : ℝ) (subaddSplitU b w) +
          (1 - t) * disjRhsV b (subaddSplitEta b w : ℝ) (subaddSplitV b w) := by
    rw [subaddSplitH, subaddSplit_disjRhsU_eq_disjRhsV]
    ring
  rw [hcomb]
  simp only [disjRhsU_eq, disjRhsV_eq, subaddSplitU_inl, subaddSplitU_inr,
    subaddSplitV_inl, subaddSplitV_inr]
  have hc1 : b ⬝ᵥ (fun i ↦ max (w i) 0) = (fun i ↦ max (w i) 0) ⬝ᵥ b := dotProduct_comm _ _
  have hc2 : b ⬝ᵥ (fun i ↦ max (-w i) 0) = (fun i ↦ max (-w i) 0) ⬝ᵥ b := dotProduct_comm _ _
  have hrhs_id :
      t * ((b ⬝ᵥ fun i ↦ max (w i) 0) + (1 - t) * (subaddSplitEta b w : ℝ)) +
          (1 - t) * ((b ⬝ᵥ fun i ↦ max (-w i) 0) - t * ((subaddSplitEta b w : ℝ) + 1)) =
        t * ((fun i ↦ max (w i) 0) ⬝ᵥ b) + (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ b) -
          t * (1 - t) := by
    rw [hc1, hc2]
    ring
  change t * ((b ⬝ᵥ fun i ↦ max (w i) 0) + (1 - t) * (subaddSplitEta b w : ℝ)) +
      (1 - t) * ((b ⬝ᵥ fun i ↦ max (-w i) 0) - t * ((subaddSplitEta b w : ℝ) + 1)) =
    -(1 - t) * subaddPhi w t (-b)
  rw [hrhs_id]
  linarith

/-- Exact coordinatewise formula for `subaddSplitG`:
$g_j = -(1 - t^\star) \Phi_{w, t^\star}(-A_j)$ where $t^\star = \{-b^\top w\}$. -/
theorem subaddSplitG_eq {n : Type*} (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) (j : n) :
    subaddSplitG A b w j =
      -(1 - Int.fract (-(b ⬝ᵥ w))) * subaddCutVec A w (Int.fract (-(b ⬝ᵥ w))) j := by
  set t := Int.fract (-(b ⬝ᵥ w))
  have ht1 : t < 1 := Int.fract_lt_one _
  set col : m → ℝ := fun i ↦ A i j
  set q : ℝ := -(col ⬝ᵥ w)
  have hAw_pos : (Aᵀ *ᵥ fun i ↦ max (w i) 0) j = (fun i ↦ max (w i) 0) ⬝ᵥ col := by
    simp [col, Matrix.mulVec, dotProduct, mul_comm]
  have hAw_neg : (Aᵀ *ᵥ fun i ↦ max (-w i) 0) j = (fun i ↦ max (-w i) 0) ⬝ᵥ col := by
    simp [col, Matrix.mulVec, dotProduct, mul_comm]
  have hdiff :
      (fun i ↦ max (w i) 0) ⬝ᵥ col - (fun i ↦ max (-w i) 0) ⬝ᵥ col = -q := by
    simp only [q, col, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hphi := one_sub_mul_subaddPhi_neg w ht1 col
  have hq_comm : -(w ⬝ᵥ col) = q := by simp [q, dotProduct_comm]
  rw [hq_comm] at hphi
  have hcut_eq : subaddCutVec A w t j = subaddPhi w t (-col) := rfl
  rw [hcut_eq]
  simp only [subaddSplitG, cgpOptimalCut_apply, disjLhsU_apply, disjLhsV_apply,
    subaddSplitU_inl, subaddSplitU_inr, subaddSplitV_inl, subaddSplitV_inr, hAw_pos, hAw_neg]
  change min ((fun i ↦ max (w i) 0) ⬝ᵥ col + (1 - t) * (subaddSplitDisj A b w j : ℝ))
      ((fun i ↦ max (-w i) 0) ⬝ᵥ col - t * (subaddSplitDisj A b w j : ℝ)) =
    -(1 - t) * subaddPhi w t (-col)
  set lin : ℝ := t * ((fun i ↦ max (w i) 0) ⬝ᵥ col) + (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ col)
  have hU_id : ∀ π : ℝ,
      (fun i ↦ max (w i) 0) ⬝ᵥ col + (1 - t) * π = (1 - t) * (π - q) + lin := by
    intro π
    calc
      (fun i ↦ max (w i) 0) ⬝ᵥ col + (1 - t) * π
        = (1 - t) * ((fun i ↦ max (w i) 0) ⬝ᵥ col - (fun i ↦ max (-w i) 0) ⬝ᵥ col) +
            (t * ((fun i ↦ max (w i) 0) ⬝ᵥ col) + (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ col)) +
            (1 - t) * π := by ring
      _ = (1 - t) * (π - q) + lin := by rw [hdiff]; dsimp only [lin]; ring
  have hV_id : ∀ π : ℝ,
      (fun i ↦ max (-w i) 0) ⬝ᵥ col - t * π = t * (q - π) + lin := by
    intro π
    calc
      (fun i ↦ max (-w i) 0) ⬝ᵥ col - t * π
        = -t * ((fun i ↦ max (w i) 0) ⬝ᵥ col - (fun i ↦ max (-w i) 0) ⬝ᵥ col) +
            (t * ((fun i ↦ max (w i) 0) ⬝ᵥ col) + (1 - t) * ((fun i ↦ max (-w i) 0) ⬝ᵥ col)) -
            t * π := by ring
      _ = t * (q - π) + lin := by rw [hdiff]; dsimp only [lin]; ring
  rw [hU_id, hV_id]
  simp only [subaddSplitDisj]
  change min ((1 - t) * (((if Int.fract q ≤ t then ⌊q⌋ else ⌈q⌉ : ℤ) : ℝ) - q) + lin)
      (t * (q - ((if Int.fract q ≤ t then ⌊q⌋ else ⌈q⌉ : ℤ) : ℝ)) + lin) =
    -(1 - t) * subaddPhi w t (-col)
  split_ifs with hfq
  · have hfl : (⌊q⌋ : ℝ) - q = -Int.fract q := by
      linarith [Int.floor_add_fract q]
    have hq_fl : q - (⌊q⌋ : ℝ) = Int.fract q := by
      linarith [Int.floor_add_fract q]
    rw [hfl, hq_fl]
    have hmin_left : (1 - t) * (-Int.fract q) + lin ≤ t * Int.fract q + lin := by
      have : 0 ≤ Int.fract q := Int.fract_nonneg q
      linarith
    rw [min_eq_left hmin_left]
    have hmin_phi : min ((1 - t) * Int.fract q) (t * (1 - Int.fract q)) = (1 - t) * Int.fract q :=
      min_eq_left (by nlinarith)
    rw [hmin_phi] at hphi
    linarith
  · push Not at hfq
    have hfq_pos : 0 < Int.fract q := lt_of_le_of_lt (Int.fract_nonneg _) hfq
    have hceil : (⌈q⌉ : ℝ) = (⌊q⌋ : ℝ) + 1 := by
      have hnotint : ¬ ∃ z : ℤ, (z : ℝ) = q := by
        rintro ⟨z, hz⟩
        have hfl_z : Int.fract q = 0 := by rw [← hz, Int.fract_intCast]
        linarith
      have hlt : (⌊q⌋ : ℝ) < q := lt_of_le_of_ne (Int.floor_le q) (fun h ↦ hnotint ⟨⌊q⌋, h⟩)
      have hle : q ≤ ((⌊q⌋ + 1 : ℤ) : ℝ) := by
        push_cast
        exact (Int.lt_floor_add_one q).le
      have hceil_eq : ⌈q⌉ = ⌊q⌋ + 1 := by
        apply le_antisymm
        · exact Int.ceil_le.mpr hle
        · exact Int.add_one_le_of_lt (Int.cast_lt.mp (lt_of_lt_of_le hlt (Int.le_ceil q)))
      rw [hceil_eq]
      push_cast
      rfl
    have hcl_sub : (⌈q⌉ : ℝ) - q = 1 - Int.fract q := by
      linarith [hceil, Int.floor_add_fract q]
    have hq_cl : q - (⌈q⌉ : ℝ) = -(1 - Int.fract q) := by
      linarith [hcl_sub]
    rw [hcl_sub, hq_cl]
    have hmin_right : t * (-(1 - Int.fract q)) + lin ≤ (1 - t) * (1 - Int.fract q) + lin := by
      have : 0 ≤ 1 - Int.fract q := by linarith [Int.fract_lt_one q]
      linarith
    rw [min_eq_right hmin_right]
    have hmin_phi : min ((1 - t) * Int.fract q) (t * (1 - Int.fract q)) = t * (1 - Int.fract q) :=
      min_eq_right (by nlinarith)
    rw [hmin_phi] at hphi
    linarith

/-- The split-cut quadruple `(subaddSplitG, subaddSplitH, subaddSplitU, subaddSplitV)` is feasible
in the trivial-normalized $\ell_1$ cut-generating program. -/
theorem subaddSplit_isCgpFeasible_trivial {n : Type*}
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) :
    IsCgpFeasible A b (fun j ↦ (subaddSplitDisj A b w j : ℝ)) (subaddSplitEta b w : ℝ)
      (trivialNormMatrix m) 1
      (subaddSplitG A b w) (subaddSplitH b w) (subaddSplitU b w) (subaddSplitV b w) := by
  rw [isCgpFeasible_trivial_one_iff]
  refine ⟨⟨fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _, ?_, le_rfl,
    subaddSplitU_nonneg b w, subaddSplitV_nonneg b w⟩, ?_⟩
  · rw [subaddSplitH, subaddSplit_disjRhsU_eq_disjRhsV]
  · simp [subaddSplitU_inr, subaddSplitV_inr]

/-- The split cut `(subaddSplitG, subaddSplitH)` is valid for
$\mathrm{conv}(X_{\mathrm{int}}(A, b))$. -/
theorem subaddSplit_validHalfspaceIneq_convexHull_pureIntRegion {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) :
    ValidHalfspaceIneq (convexHull ℝ (pureIntRegion A b))
      (subaddSplitG A b w) (subaddSplitH b w) := by
  have hfeas := (subaddSplit_isCgpFeasible_trivial A b w).1
  have hsplit : ValidSplitDisj (pureIntRegion A b)
      (fun j ↦ (subaddSplitDisj A b w j : ℝ)) (subaddSplitEta b w : ℝ) := by
    have hsub : pureIntRegion A b ⊆ mixedIntPoints (Set.univ : Set n) := by
      rw [mixedIntPoints_univ]
      exact Set.inter_subset_right
    exact validSplitDisj_of_int hsub (subaddSplitDisj A b w)
      (fun j hj ↦ absurd (Set.mem_univ j) hj) (subaddSplitEta b w)
  exact hfeas.validHalfspaceIneq_convexHull Set.inter_subset_left hsplit

/-- **Equivalence of the split cut and the Ch\'etelat--Lodi subadditive inequality.** For every
$x \in \mathbb{R}^n$, `subaddSplitG A b w ⬝ᵥ x ≤ subaddSplitH b w` holds if and only if
`subaddPhi w t⋆ (-b) ≤ subaddCutVec A w t⋆ ⬝ᵥ x` with $t^\star = \{-b^\top w\}$. -/
theorem subaddSplit_ineq_iff_subaddCut {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ) (x : n → ℝ) :
    subaddSplitG A b w ⬝ᵥ x ≤ subaddSplitH b w ↔
      subaddPhi w (Int.fract (-(b ⬝ᵥ w))) (-b) ≤
        subaddCutVec A w (Int.fract (-(b ⬝ᵥ w))) ⬝ᵥ x := by
  set t := Int.fract (-(b ⬝ᵥ w))
  have h1t : 0 < 1 - t := sub_pos.mpr (Int.fract_lt_one _)
  have hg : subaddSplitG A b w ⬝ᵥ x = -(1 - t) * (subaddCutVec A w t ⬝ᵥ x) := by
    simp only [dotProduct, subaddSplitG_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -(1 - t) * subaddCutVec A w t j * x j = -(1 - t) * (subaddCutVec A w t j * x j)
    ring
  rw [hg, subaddSplitH_eq]
  change -(1 - t) * (subaddCutVec A w t ⬝ᵥ x) ≤ -(1 - t) * subaddPhi w t (-b) ↔
    subaddPhi w t (-b) ≤ subaddCutVec A w t ⬝ᵥ x
  constructor
  · intro h
    have hmul : (1 - t) * subaddPhi w t (-b) ≤ (1 - t) * (subaddCutVec A w t ⬝ᵥ x) := by
      linarith
    exact le_of_mul_le_mul_left hmul h1t
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h h1t.le
    linarith

end SubadditiveFunction

end PaperLib.Optimization.SplitCuts
