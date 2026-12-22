module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Prod
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Generalized Norm Regularization and Asymptotic Box Constraints

Weighted $\ell_p$-norm penalty functions raised to an outer exponent $q$,
\[
  \Phi_{p, q}(w, e)
  = \left( \sum_{i \in \iota} \left| \frac{e_i}{w_i} \right|^p \right)^{q / p},
\]
together with their algebraic properties, regularized optimization trade-offs, asymptotic limits as
$p, q \to \infty$ recovering hard box constraints $|e_i| \le w_i$, and concrete `Fin 2` witnesses:

1. **Weighted $\ell_p$ penalty and basic algebraic properties**: `weightedLpPenalty`,
   `weightedLpPenalty_def`, `weightedLpPenalty_apply`, `weightedLpPenalty_nonneg`,
   `weightedLpPenalty_zero`, `weightedLpPenalty_eq_zero_iff`,
   `weightedLpPenalty_antitone_scale`, `weightedLpPenalty_diag_eq`.
2. **Regularized optimization and optimality-vs-accuracy trade-offs**: `le_add_weightedLpPenalty`,
   `isMinOn_add_weightedLpPenalty_of_eq_zero`, `optimality_tradeoff_add_weightedLpPenalty`,
   `weightedLpPenalty_le_of_isMinOn`.
3. **Asymptotic hard-constraint limit as $p, q \to \infty$**:
   - `tendsto_weightedLpPenalty_interior`: convergence to `0` on the strict box interior
     $-w_i < e_i < w_i$ along `Filter.atTop ×ˢ Filter.atTop`;
   - `tendsto_weightedLpPenalty_exterior`: divergence to `Filter.atTop` whenever some coordinate
     violates $-w_i \le e_i \le w_i$;
   - `tendsto_weightedLpPenalty_diag_of_box`: diagonal ($p = q$) convergence on the closed box
     $-w_i \le e_i \le w_i$ to the number of active boundary coordinates $|e_i| = w_i$;
   - `bddAbove_weightedLpPenalty_diag_iff_box`: boundedness of the diagonal sequence
     $n \mapsto \Phi_{n + 1, n + 1}(w, e)$ characterizes the box constraints $-w_i \le e_i \le w_i$.
4. **Concrete `Fin 2` witnesses**:
   - `exists_weightedLpPenalty_interior_tendsto_zero_fin2`: strict interior witness converging to
     `0`;
   - `exists_weightedLpPenalty_diag_tendsto_two_fin2`: boundary witness on $p = q$ converging to
     `2`;
   - `exists_weightedLpPenalty_exterior_tendsto_atTop_fin2`: exterior witness diverging to
     `Filter.atTop`;
   - `tendsto_weightedLpPenalty_boundary_sq_fin2` and
     `exists_weightedLpPenalty_boundary_sq_fin2`: boundary divergence along $q = p^2$ on
     $e = (1, 1)$ with unit weights $w = (1, 1)$.

## Main declarations

- `Optimization.weightedLpPenalty`, `Optimization.weightedLpPenalty_def`,
  `Optimization.weightedLpPenalty_apply`, `Optimization.weightedLpPenalty_nonneg`,
  `Optimization.weightedLpPenalty_zero`, `Optimization.weightedLpPenalty_eq_zero_iff`,
  `Optimization.weightedLpPenalty_antitone_scale`, `Optimization.weightedLpPenalty_diag_eq`.
- `Optimization.le_add_weightedLpPenalty`, `Optimization.isMinOn_add_weightedLpPenalty_of_eq_zero`,
  `Optimization.optimality_tradeoff_add_weightedLpPenalty`,
  `Optimization.weightedLpPenalty_le_of_isMinOn`.
- `Optimization.tendsto_weightedLpPenalty_interior`,
  `Optimization.tendsto_weightedLpPenalty_exterior`,
  `Optimization.tendsto_weightedLpPenalty_diag_of_box`,
  `Optimization.bddAbove_weightedLpPenalty_diag_iff_box`.
- `Optimization.exists_weightedLpPenalty_interior_tendsto_zero_fin2`,
  `Optimization.exists_weightedLpPenalty_diag_tendsto_two_fin2`,
  `Optimization.exists_weightedLpPenalty_exterior_tendsto_atTop_fin2`,
  `Optimization.tendsto_weightedLpPenalty_boundary_sq_fin2`,
  `Optimization.exists_weightedLpPenalty_boundary_sq_fin2`.

## References

* Jakob Harzer, Jochem De Schutter, Moritz Diehl, *Integration Error Regularization in Direct
  Optimal Control using Embedded Runge Kutta Methods*, arXiv:2503.12621 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Optimization

/-! ### 1. Weighted $\ell_p$ Penalty and Basic Properties -/

section Basic

variable {ι : Type*} [Fintype ι]

/-- Generalized weighted $\ell_p$ penalty with outer exponent $q$:
$\left(\sum_{i \in \iota} |e_i / w_i|^p\right)^{q / p}$. -/
noncomputable def weightedLpPenalty (w : ι → ℝ) (e : ι → ℝ) (p q : ℝ) : ℝ :=
  (∑ i : ι, |e i / w i| ^ p) ^ (q / p)

/-- Definitional unfolding of `Optimization.weightedLpPenalty`. -/
theorem weightedLpPenalty_def (w : ι → ℝ) (e : ι → ℝ) :
    weightedLpPenalty w e = fun p q ↦ (∑ i : ι, |e i / w i| ^ p) ^ (q / p) := rfl

@[simp, grind =]
theorem weightedLpPenalty_apply (w : ι → ℝ) (e : ι → ℝ) (p q : ℝ) :
    weightedLpPenalty w e p q = (∑ i : ι, |e i / w i| ^ p) ^ (q / p) := rfl

/-- The weighted $\ell_p$ penalty is everywhere nonnegative. -/
theorem weightedLpPenalty_nonneg (w : ι → ℝ) (e : ι → ℝ) (p q : ℝ) :
    0 ≤ weightedLpPenalty w e p q :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (q / p)

@[grind =]
theorem weightedLpPenalty_zero (w : ι → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    weightedLpPenalty w 0 p q = 0 := by
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (div_ne_zero hq.ne' hp.ne')]

/-- For positive exponents `p, q > 0` and nonvanishing weights `w i ≠ 0`,
`weightedLpPenalty w e p q = 0` holds if and only if `e = 0`. -/
theorem weightedLpPenalty_eq_zero_iff {w e : ι → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hw : ∀ i, w i ≠ 0) :
    weightedLpPenalty w e p q = 0 ↔ e = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact weightedLpPenalty_zero w hp hq⟩
  rw [weightedLpPenalty_apply, Real.rpow_eq_zero
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (div_ne_zero hq.ne' hp.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)] at h
  have hi := (Real.rpow_eq_zero (abs_nonneg _) hp.ne').1 (h i (Finset.mem_univ i))
  exact (div_eq_zero_iff.1 (abs_eq_zero.1 hi)).resolve_right (hw i)

/-- Monotonicity of `Optimization.weightedLpPenalty` with respect to positive scale weights:
increasing `0 < w₁ i ≤ w₂ i` decreases the penalty whenever `0 < p` and `0 ≤ q`. -/
theorem weightedLpPenalty_antitone_scale {w₁ w₂ e : ι → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hw₁ : ∀ i, 0 < w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    weightedLpPenalty w₂ e p q ≤ weightedLpPenalty w₁ e p q := by
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le)
    (div_nonneg hq hp.le)
  have hw₂ : 0 < w₂ i := lt_of_lt_of_le (hw₁ i) (hle i)
  rw [abs_div, abs_div, abs_of_pos (hw₁ i), abs_of_pos hw₂]
  exact div_le_div_of_nonneg_left (abs_nonneg (e i)) (hw₁ i) (hle i)

/-- Along the diagonal `q = p` with `0 < p`, the outer exponent cancels:
`weightedLpPenalty w e p p = ∑ i : ι, |e i / w i| ^ p`. -/
theorem weightedLpPenalty_diag_eq (w : ι → ℝ) (e : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    weightedLpPenalty w e p p = ∑ i : ι, |e i / w i| ^ p := by
  rw [weightedLpPenalty_apply, div_self hp.ne', Real.rpow_one]

end Basic

/-! ### 2. Regularized Optimization and Optimality-vs-Accuracy Trade-offs -/

section RegularizedOptimization

variable {X ι : Type*} [Fintype ι]

/-- Adding a weighted $\ell_p$ penalty never decreases the objective value. -/
theorem le_add_weightedLpPenalty (J : X → ℝ) (w : ι → ℝ) (E : X → ι → ℝ) (p q : ℝ) (x : X) :
    J x ≤ J x + weightedLpPenalty w (E x) p q :=
  le_add_of_nonneg_right (weightedLpPenalty_nonneg w (E x) p q)

/-- Exact zero-residual preservation: if `0 < p`, `0 < q`, `x₀` minimizes `J` on `S`, and
`E x₀ = 0`, then `x₀` also minimizes the regularized objective on `S`. -/
theorem isMinOn_add_weightedLpPenalty_of_eq_zero {J : X → ℝ} {w : ι → ℝ} {E : X → ι → ℝ}
    {p q : ℝ} {S : Set X} {x₀ : X} (hp : 0 < p) (hq : 0 < q)
    (hmin : IsMinOn J S x₀) (hE : E x₀ = 0) :
    IsMinOn (fun x ↦ J x + weightedLpPenalty w (E x) p q) S x₀ := by
  intro x hx
  dsimp only
  rw [hE, weightedLpPenalty_zero w hp hq, add_zero]
  exact (hmin hx).trans (le_add_weightedLpPenalty J w E p q x)

/-- Fundamental optimality-vs-accuracy trade-off between an unregularized minimizer `x₀ ∈ S` of
`J` and a regularized minimizer `x₁ ∈ S` of `J + weightedLpPenalty w (E ·) p q`. -/
theorem optimality_tradeoff_add_weightedLpPenalty {J : X → ℝ} {w : ι → ℝ} {E : X → ι → ℝ}
    {p q : ℝ} {S : Set X} {x₀ x₁ : X}
    (hx₀ : x₀ ∈ S) (hmin₀ : IsMinOn J S x₀)
    (hx₁ : x₁ ∈ S) (hmin₁ : IsMinOn (fun x ↦ J x + weightedLpPenalty w (E x) p q) S x₁) :
    J x₀ ≤ J x₁ ∧
      J x₁ + weightedLpPenalty w (E x₁) p q ≤ J x₀ + weightedLpPenalty w (E x₀) p q :=
  ⟨hmin₀ hx₁, hmin₁ hx₀⟩

/-- Under the optimality trade-off, the regularized minimizer `x₁` attains no larger penalty
than the unregularized minimizer `x₀`. -/
theorem weightedLpPenalty_le_of_isMinOn {J : X → ℝ} {w : ι → ℝ} {E : X → ι → ℝ}
    {p q : ℝ} {S : Set X} {x₀ x₁ : X}
    (hx₀ : x₀ ∈ S) (hmin₀ : IsMinOn J S x₀)
    (hx₁ : x₁ ∈ S) (hmin₁ : IsMinOn (fun x ↦ J x + weightedLpPenalty w (E x) p q) S x₁) :
    weightedLpPenalty w (E x₁) p q ≤ weightedLpPenalty w (E x₀) p q := by
  obtain ⟨hJ, htot⟩ := optimality_tradeoff_add_weightedLpPenalty hx₀ hmin₀ hx₁ hmin₁
  linarith

end RegularizedOptimization

/-! ### 3. Asymptotic Hard-Constraint Limit as $p, q \to \infty$ -/

section AsymptoticLimits

variable {ι : Type*} [Fintype ι]

/-- On the strict interior of the box (`-w i < e i ∧ e i < w i` for all `i`),
`weightedLpPenalty w e p q` converges to `0` as `(p, q) → (∞, ∞)` in `atTop ×ˢ atTop`. -/
theorem tendsto_weightedLpPenalty_interior {w e : ι → ℝ}
    (hw : ∀ i, 0 < w i) (he : ∀ i, -w i < e i ∧ e i < w i) :
    Tendsto (fun pq : ℝ × ℝ ↦ weightedLpPenalty w e pq.1 pq.2) (atTop ×ˢ atTop) (𝓝 0) := by
  by_cases hne : Nonempty ι
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |e i / w i|)
    have hM_lt : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ by
      rw [abs_div, abs_of_pos (hw i)]
      exact (div_lt_one (hw i)).2 (abs_lt.2 (he i))
    let M' : ℝ := max M (1 / 2)
    have hM'_pos : 0 < M' := lt_of_lt_of_le (by norm_num) (le_max_right M (1 / 2))
    have hM'_lt : M' < 1 := max_lt hM_lt (by norm_num)
    let c : ℝ := (M' + 1) / 2
    have hc_def : c = (M' + 1) / 2 := rfl
    have hc_pos : 0 < c := by linarith
    have hc_lt : c < 1 := by linarith
    have h_base : 1 < c / M' := (one_lt_div hM'_pos).2 (by linarith)
    have hp_ev : ∀ᶠ p : ℝ in atTop, 0 < p ∧ (Fintype.card ι : ℝ) ≤ (c / M') ^ p :=
      (eventually_gt_atTop 0).and
        ((tendsto_rpow_atTop_of_base_gt_one (c / M') h_base).eventually (eventually_ge_atTop _))
    have hub : ∀ᶠ pq : ℝ × ℝ in atTop ×ˢ atTop, weightedLpPenalty w e pq.1 pq.2 ≤ c ^ pq.2 := by
      filter_upwards [hp_ev.prod_mk (eventually_gt_atTop (0 : ℝ))] with pq ⟨⟨hp, hpow⟩, hq⟩
      have hsum : ∑ i : ι, |e i / w i| ^ pq.1 ≤ c ^ pq.1 := by
        calc
          ∑ i : ι, |e i / w i| ^ pq.1
              ≤ ∑ _ : ι, M' ^ pq.1 := Finset.sum_le_sum fun i _ ↦
                Real.rpow_le_rpow (abs_nonneg _)
                  (le_trans (Finset.le_sup' (fun j ↦ |e j / w j|) (Finset.mem_univ i))
                    (le_max_left _ _)) hp.le
          _ = (Fintype.card ι : ℝ) * M' ^ pq.1 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (c / M') ^ pq.1 * M' ^ pq.1 :=
                mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hM'_pos.le pq.1)
          _ = ((c / M') * M') ^ pq.1 :=
                (Real.mul_rpow (div_nonneg hc_pos.le hM'_pos.le) hM'_pos.le).symm
          _ = c ^ pq.1 := by rw [div_mul_cancel₀ c hM'_pos.ne']
      calc
        weightedLpPenalty w e pq.1 pq.2
            ≤ (c ^ pq.1) ^ (pq.2 / pq.1) := Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) pq.1)
              hsum (div_nonneg hq.le hp.le)
        _ = c ^ (pq.1 * (pq.2 / pq.1)) := (Real.rpow_mul hc_pos.le pq.1 (pq.2 / pq.1)).symm
        _ = c ^ pq.2 := by rw [mul_div_cancel₀ pq.2 hp.ne']
    have hlim_c : Tendsto (fun pq : ℝ × ℝ ↦ c ^ pq.2) (atTop ×ˢ atTop) (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one c (by linarith) hc_lt).comp tendsto_snd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_c
      (Eventually.of_forall fun pq ↦ weightedLpPenalty_nonneg w e pq.1 pq.2) hub
  · have h_empty : IsEmpty ι := not_nonempty_iff.1 hne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
      with pq ⟨hp, hq⟩
    simp [weightedLpPenalty_apply, Real.zero_rpow (div_ne_zero hq.ne' hp.ne')]

/-- Whenever some coordinate violates the closed box constraint `-w i ≤ e i ∧ e i ≤ w i`,
`weightedLpPenalty w e p q` diverges to `Filter.atTop` as `(p, q) → (∞, ∞)`. -/
theorem tendsto_weightedLpPenalty_exterior {w e : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hex : ¬ (∀ i, -w i ≤ e i ∧ e i ≤ w i)) :
    Tendsto (fun pq : ℝ × ℝ ↦ weightedLpPenalty w e pq.1 pq.2) (atTop ×ˢ atTop) atTop := by
  push Not at hex
  obtain ⟨i₀, hi₀⟩ := hex
  have hlt : w i₀ < |e i₀| := by
    by_cases hle : -w i₀ ≤ e i₀
    · exact lt_of_lt_of_le (hi₀ hle) (le_abs_self (e i₀))
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs (e i₀))
  let r : ℝ := |e i₀ / w i₀|
  have hr_gt : 1 < r := by
    have hr_eq : r = |e i₀| / w i₀ := by dsimp only [r]; rw [abs_div, abs_of_pos (hw i₀)]
    rw [hr_eq]
    exact (one_lt_div (hw i₀)).2 hlt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hlb : ∀ᶠ pq : ℝ × ℝ in atTop ×ˢ atTop, r ^ pq.2 ≤ weightedLpPenalty w e pq.1 pq.2 := by
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
      with pq ⟨hp, hq⟩
    have hterm : r ^ pq.1 ≤ ∑ i : ι, |e i / w i| ^ pq.1 := by
      change |e i₀ / w i₀| ^ pq.1 ≤ ∑ i : ι, |e i / w i| ^ pq.1
      exact Finset.single_le_sum (f := fun i ↦ |e i / w i| ^ pq.1)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) pq.1) (Finset.mem_univ i₀)
    calc
      r ^ pq.2
          = r ^ (pq.1 * (pq.2 / pq.1)) := by rw [mul_div_cancel₀ pq.2 hp.ne']
      _ = (r ^ pq.1) ^ (pq.2 / pq.1) := Real.rpow_mul hr_pos.le pq.1 (pq.2 / pq.1)
      _ ≤ weightedLpPenalty w e pq.1 pq.2 :=
            Real.rpow_le_rpow (Real.rpow_nonneg hr_pos.le pq.1) hterm (div_nonneg hq.le hp.le)
  exact tendsto_atTop_mono' _ hlb ((tendsto_rpow_atTop_of_base_gt_one r hr_gt).comp tendsto_snd)

/-- On the closed box `-w i ≤ e i ∧ e i ≤ w i`, the diagonal penalty `weightedLpPenalty w e p p`
converges as `p → ∞` to the number of active boundary coordinates `|e i| = w i`. -/
theorem tendsto_weightedLpPenalty_diag_of_box {w e : ι → ℝ}
    (hw : ∀ i, 0 < w i) (he : ∀ i, -w i ≤ e i ∧ e i ≤ w i) :
    Tendsto (fun p : ℝ ↦ weightedLpPenalty w e p p) atTop
      (𝓝 ((Finset.univ.filter fun i ↦ |e i| = w i).card : ℝ)) := by
  have hcoord : ∀ i : ι, Tendsto (fun p : ℝ ↦ |e i / w i| ^ p) atTop
      (𝓝 (if |e i| = w i then (1 : ℝ) else 0)) := by
    intro i
    split_ifs with heq
    · have h1 : |e i / w i| = 1 := by
        rw [abs_div, abs_of_pos (hw i), heq, div_self (hw i).ne']
      simp only [h1, Real.one_rpow]
      exact tendsto_const_nhds
    · have hlt : |e i / w i| < 1 := by
        rw [abs_div, abs_of_pos (hw i)]
        exact (div_lt_one (hw i)).2 (lt_of_le_of_ne (abs_le.2 (he i)) heq)
      exact tendsto_rpow_atTop_of_base_lt_one |e i / w i| (by linarith [abs_nonneg (e i / w i)]) hlt
  have hsum : Tendsto (fun p : ℝ ↦ ∑ i : ι, |e i / w i| ^ p) atTop
      (𝓝 ((Finset.univ.filter fun i ↦ |e i| = w i).card : ℝ)) := by
    simpa [Finset.sum_boole] using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  exact (weightedLpPenalty_diag_eq w e hp).symm

/-- Boundedness of the diagonal penalty sequence `n ↦ weightedLpPenalty w e (n + 1) (n + 1)`
characterizes membership in the box `-w i ≤ e i ∧ e i ≤ w i`. -/
theorem bddAbove_weightedLpPenalty_diag_iff_box {w e : ι → ℝ} (hw : ∀ i, 0 < w i) :
    BddAbove (Set.range fun n : ℕ ↦ weightedLpPenalty w e (n + 1) (n + 1)) ↔
      ∀ i, -w i ≤ e i ∧ e i ≤ w i := by
  constructor
  · intro hbdd
    by_contra hex
    obtain ⟨M, hM⟩ := hbdd
    have hnat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1, (n : ℝ) + 1)) atTop (atTop ×ˢ atTop) :=
      hnat1.prodMk hnat1
    have hdiv : Tendsto (fun n : ℕ ↦ weightedLpPenalty w e (n + 1) (n + 1)) atTop atTop := by
      simpa only [Function.comp_def] using (tendsto_weightedLpPenalty_exterior hw hex).comp hnat
    obtain ⟨n, hn⟩ := (hdiv.eventually (eventually_gt_atTop M)).exists
    exact absurd (hM (Set.mem_range_self n)) (not_le_of_gt hn)
  · intro he
    refine ⟨(Fintype.card ι : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    dsimp only
    rw [weightedLpPenalty_diag_eq w e hn]
    calc
      ∑ i : ι, |e i / w i| ^ ((n : ℝ) + 1)
          ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            refine Real.rpow_le_one (abs_nonneg _) ?_ hn.le
            rw [abs_div, abs_of_pos (hw i)]
            exact (div_le_one (hw i)).2 (abs_le.2 (he i))
      _ = (Fintype.card ι : ℝ) := by simp

end AsymptoticLimits

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` strict-interior witness with unequal positive weights `w = (2, 3)` and
signed residuals `e = (1, -1)` converging to `0` as `(p, q) → (∞, ∞)`. -/
theorem exists_weightedLpPenalty_interior_tendsto_zero_fin2 :
    ∃ (w e : Fin 2 → ℝ), (∀ i, 0 < w i) ∧ (∀ i, -w i < e i ∧ e i < w i) ∧
      Tendsto (fun pq : ℝ × ℝ ↦ weightedLpPenalty w e pq.1 pq.2) (atTop ×ˢ atTop) (𝓝 0) := by
  let w : Fin 2 → ℝ := ![2, 3]
  let e : Fin 2 → ℝ := ![1, -1]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have he : ∀ i, -w i < e i ∧ e i < w i := fun i ↦ by fin_cases i <;> norm_num [w, e]
  exact ⟨w, e, hw, he, tendsto_weightedLpPenalty_interior hw he⟩

/-- Concrete `Fin 2` boundary witness with `w = (2, 3)` and `e = (2, -3)` where both
coordinates are active (`|e i| = w i`) and the diagonal penalty converges to `2`. -/
theorem exists_weightedLpPenalty_diag_tendsto_two_fin2 :
    ∃ (w e : Fin 2 → ℝ), (∀ i, 0 < w i) ∧ (∀ i, -w i ≤ e i ∧ e i ≤ w i) ∧
      Tendsto (fun p : ℝ ↦ weightedLpPenalty w e p p) atTop (𝓝 2) := by
  let w : Fin 2 → ℝ := ![2, 3]
  let e : Fin 2 → ℝ := ![2, -3]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have he : ∀ i, -w i ≤ e i ∧ e i ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w, e]
  have hcard : ((Finset.univ.filter fun i : Fin 2 ↦ |e i| = w i).card : ℝ) = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ |e i| = w i) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ by fin_cases i <;> norm_num [w, e]
    simp [hfilt]
  exact ⟨w, e, hw, he, hcard ▸ tendsto_weightedLpPenalty_diag_of_box hw he⟩

/-- Concrete `Fin 2` exterior witness with `w = (2, 3)` and `e = (1, 4)` (violating the second
coordinate bound) diverging to `Filter.atTop` as `(p, q) → (∞, ∞)`. -/
theorem exists_weightedLpPenalty_exterior_tendsto_atTop_fin2 :
    ∃ (w e : Fin 2 → ℝ), (∀ i, 0 < w i) ∧ ¬ (∀ i, -w i ≤ e i ∧ e i ≤ w i) ∧
      Tendsto (fun pq : ℝ × ℝ ↦ weightedLpPenalty w e pq.1 pq.2) (atTop ×ˢ atTop) atTop := by
  let w : Fin 2 → ℝ := ![2, 3]
  let e : Fin 2 → ℝ := ![1, 4]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hex : ¬ (∀ i, -w i ≤ e i ∧ e i ≤ w i) := fun h ↦ by
    have h1 := (h 1).2
    norm_num [w, e] at h1
  exact ⟨w, e, hw, hex, tendsto_weightedLpPenalty_exterior hw hex⟩

/-- Along the superlinear schedule `q = p ^ 2`, the unit-box boundary point `e = (1, 1)` with
weights `w = (1, 1)` evaluates to `2 ^ p` for `p > 0` and diverges to `Filter.atTop`. -/
theorem tendsto_weightedLpPenalty_boundary_sq_fin2 :
    Tendsto
      (fun p : ℝ ↦ weightedLpPenalty (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ 1) p (p ^ 2))
      atTop atTop := by
  have hcongr : (fun p : ℝ ↦ (2 : ℝ) ^ p) =ᶠ[atTop]
      fun p : ℝ ↦ weightedLpPenalty (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ 1) p (p ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hexp : p ^ 2 / p = p := by rw [sq, mul_div_cancel_right₀ p hp.ne']
    simp [weightedLpPenalty_apply, hexp]
  exact (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).congr' hcongr

/-- Existential witness packaging `tendsto_weightedLpPenalty_boundary_sq_fin2`: `e = (1, 1)`
satisfies the box constraints `-w i ≤ e i ≤ w i` for `w = (1, 1)` yet diverges along `q = p ^ 2`. -/
theorem exists_weightedLpPenalty_boundary_sq_fin2 :
    ∃ (w e : Fin 2 → ℝ), (∀ i, 0 < w i) ∧ (∀ i, -w i ≤ e i ∧ e i ≤ w i) ∧
      e = (fun _ ↦ 1) ∧
      Tendsto (fun p : ℝ ↦ weightedLpPenalty w e p (p ^ 2)) atTop atTop :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ ⟨by norm_num, le_rfl⟩, rfl,
    tendsto_weightedLpPenalty_boundary_sq_fin2⟩

end Witnesses

end Optimization
