/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.EVIGeneration.CauchyComparison
public import PaperLib.Geometry.Metric.Hadamard

import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence

/-!
# Perturbed Quasi-Féjer Recurrences and Moreau–Yosida Resolvents on Hadamard Spaces

This module develops the Tan–Xu perturbed quasi-Féjer convergence lemma for nonnegative real
sequences and the Jost–Mayer Moreau–Yosida resolvent calculus for proper, $0$-geodesically convex,
lower semicontinuous extended-real functionals on general Hadamard spaces (complete
$\mathrm{CAT}(0)$ metric spaces, without assuming local compactness or `ProperSpace`):

- Quantitative multi-step exponential-tail bounds and convergence for perturbed quasi-Féjer
  recurrences $a_{n+1} \le (1 + b_n) a_n + c_n$ under $\sum b_n < \infty$ and $\sum c_n < \infty$
  (`Filter.le_exp_tsum_mul_add_tsum_of_le_one_add_mul_add`,
  `Filter.exists_tendsto_of_le_one_add_mul_add`), plus a harmonic counterexample when summability
  of $(c_n)$ is omitted (`Filter.exists_not_tendsto_of_not_summable_add`).
- Constrained finite-energy minimizer sets (`Metric.minimizersOn`) and convex indicator
  functionals (`Metric.indicatorEnergy`), including closedness of minimizer sets and preservation
  of properness, $0$-geodesic convexity, and lower semicontinuity under indicator penalization.
- Global affine metric lower bounds (`Metric.exists_affine_dist_le_of_geodesicallyConvex`) and
  existence and uniqueness of Moreau–Yosida resolvent steps on Hadamard spaces without local
  compactness (`Metric.existsUnique_mem_moreauYosidaResolvent_of_hadamard`).
- Single-valued unconstrained (`Metric.hadamardResolvent`) and constrained
  (`Metric.hadamardResolventOn`) Hadamard resolvents, discrete subdifferential variational
  inequalities, $1$-Lipschitz nonexpansiveness via Reshetnyak's quadruple inequality, fixed-point
  optimality characterizations, the geodesic resolvent identity across step sizes $0 < \eta < k$,
  and the quadratic benchmark on $\mathbb{R}$ (`Metric.hadamardResolvent_half_sq_real`).

## Main declarations

- `Filter.le_exp_tsum_mul_add_tsum_of_le_one_add_mul_add`,
  `Filter.exists_tendsto_of_le_one_add_mul_add`, `Filter.exists_not_tendsto_of_not_summable_add`:
  perturbed quasi-Féjer upper bound, convergence, and non-summable perturbation counterexample.
- `Metric.minimizersOn`, `Metric.indicatorEnergy`: finite-energy subset minimizers and $\iota_C$.
- `Metric.exists_affine_dist_le_of_geodesicallyConvex`,
  `Metric.existsUnique_mem_moreauYosidaResolvent_of_hadamard`: affine metric lower bound and
  Jost–Mayer resolvent existence and uniqueness on Hadamard spaces.
- `Metric.hadamardResolvent`, `Metric.hadamardResolvent_subdiff_ineq`,
  `Metric.lipschitzWith_one_hadamardResolvent`, `Metric.isFixedPt_hadamardResolvent_iff`,
  `Metric.hadamardResolvent_resolvent_identity`: single-valued Hadamard resolvent calculus.
- `Metric.hadamardResolventOn`, `Metric.hadamardResolventOn_mem`,
  `Metric.lipschitzWith_one_hadamardResolventOn`, `Metric.isFixedPt_hadamardResolventOn_iff`,
  `Metric.hadamardResolventOn_subdiff_ineq`, `Metric.dist_hadamardResolventOn_sq_le_sub`,
  `Metric.hadamardResolventOn_resolvent_identity`, `Metric.hadamardResolvent_half_sq_real`:
  constrained Hadamard resolvent calculus and quadratic benchmark on $\mathbb{R}$.

## References

* Muhammad Aqeel Ahmad Khan, Hafiza Arham Maqbool, *A multi-step approximant for fixed point
  problem and convex optimization problem in Hadamard spaces*, arXiv:1802.09717 (2018) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Perturbed quasi-Féjer recurrences -/

namespace Filter

private lemma one_le_prod_one_add {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) :
    ∀ d, 1 ≤ ∏ k ∈ Finset.range d, (1 + b k)
  | 0 => by simp
  | d + 1 => by rw [Finset.prod_range_succ]; nlinarith [one_le_prod_one_add hb d, hb d]

private lemma prod_one_add_le_exp_tsum {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hbsum : Summable b)
    (n d : ℕ) : (∏ k ∈ Finset.range d, (1 + b (n + k))) ≤ Real.exp (∑' k, b k) := by
  have hb_shift : Summable (fun k ↦ b (n + k)) := hbsum.comp_injective (add_right_injective n)
  have hsum_le : (∑ k ∈ Finset.range d, b (n + k)) ≤ ∑' k, b k := by
    have h1 := hb_shift.sum_le_tsum (Finset.range d) fun k _ ↦ hb (n + k)
    have h2 := hbsum.sum_add_tsum_nat_add n
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, b i := Finset.sum_nonneg fun i _ ↦ hb i
    have heq : (∑' k, b (n + k)) = ∑' k, b (k + n) := tsum_congr fun k ↦ by rw [add_comm]
    linarith
  have hprod_exp : ∀ j, (∏ k ∈ Finset.range j, (1 + b (n + k))) ≤
      ∏ k ∈ Finset.range j, Real.exp (b (n + k)) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (b (n + j))])
        (by linarith [hb (n + j)]) (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
  exact (hprod_exp d).trans ((Real.exp_sum _ _).symm ▸ Real.exp_le_exp.2 hsum_le)

/-- **Quantitative multi-step upper bound for perturbed quasi-Féjer recurrences.** If nonnegative
sequences `a, b, c : ℕ → ℝ` satisfy `∑ b_n < ∞`, `∑ c_n < ∞`, and
`a (n + 1) ≤ (1 + b n) * a n + c n` for all `n`, then for every `n ≤ m`,
`a m ≤ exp (∑' k, b k) * (a n + ∑' k, c (n + k))`. -/
theorem le_exp_tsum_mul_add_tsum_of_le_one_add_mul_add {a b c : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n) (hbsum : Summable b)
    (hcsum : Summable c) (hrec : ∀ n, a (n + 1) ≤ (1 + b n) * a n + c n) {n m : ℕ}
    (hnm : n ≤ m) : a m ≤ Real.exp (∑' k, b k) * (a n + ∑' k, c (n + k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  let Q : ℕ → ℝ := fun j ↦ ∏ k ∈ Finset.range j, (1 + b (n + k))
  have hQ_one (j : ℕ) : 1 ≤ Q j := one_le_prod_one_add (fun k ↦ hb (n + k)) j
  have hQ_pos (j : ℕ) : 0 < Q j := zero_lt_one.trans_le (hQ_one j)
  have hdiv : ∀ j, a (n + j) / Q j ≤ a n + ∑ k ∈ Finset.range j, c (n + k) := by
    intro j; induction j with
    | zero => simp [Q]
    | succ j ih =>
      have hQ_succ : Q (j + 1) = Q j * (1 + b (n + j)) := Finset.prod_range_succ _ j
      have hb1 : 0 < 1 + b (n + j) := by linarith [hb (n + j)]
      have hstep : a (n + (j + 1)) / Q (j + 1) ≤ a (n + j) / Q j + c (n + j) := by
        calc a (n + (j + 1)) / Q (j + 1)
            ≤ ((1 + b (n + j)) * a (n + j) + c (n + j)) / (Q j * (1 + b (n + j))) := by
              rw [← hQ_succ, ← add_assoc]
              exact div_le_div_of_nonneg_right (hrec (n + j)) (hQ_pos (j + 1)).le
          _ = a (n + j) / Q j + c (n + j) / Q (j + 1) := by
              rw [add_div, ← hQ_succ]; congr 1; rw [hQ_succ]; field_simp [hb1.ne', (hQ_pos j).ne']
          _ ≤ a (n + j) / Q j + c (n + j) := by
              gcongr; exact div_le_self (hc (n + j)) (hQ_one (j + 1))
      rw [Finset.sum_range_succ]; linarith
  have hc_shift : Summable (fun k ↦ c (n + k)) := hcsum.comp_injective (add_right_injective n)
  have hc_le := hc_shift.sum_le_tsum (Finset.range d) fun k _ ↦ hc (n + k)
  have htsum_nonneg : 0 ≤ ∑' k, c (n + k) := tsum_nonneg fun k ↦ hc (n + k)
  have ham : a (n + d) ≤ Q d * (a n + ∑ k ∈ Finset.range d, c (n + k)) := by
    have := (div_le_iff₀ (hQ_pos d)).1 (hdiv d); linarith
  exact (ham.trans (mul_le_mul_of_nonneg_left (by linarith) (hQ_pos d).le)).trans
    (mul_le_mul_of_nonneg_right (prod_one_add_le_exp_tsum hb hbsum n d)
      (add_nonneg (ha n) htsum_nonneg))

/-- **Perturbed quasi-Féjer convergence.** If nonnegative sequences `a, b, c : ℕ → ℝ` satisfy
`∑ b_n < ∞`, `∑ c_n < ∞`, and `a (n + 1) ≤ (1 + b n) * a n + c n` for all `n`, then `a` converges
to a finite nonnegative limit. -/
theorem exists_tendsto_of_le_one_add_mul_add {a b c : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n) (hbsum : Summable b)
    (hcsum : Summable c) (hrec : ∀ n, a (n + 1) ≤ (1 + b n) * a n + c n) :
    ∃ L ≥ 0, Filter.Tendsto a Filter.atTop (nhds L) := by
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (1 + b k)
  have hP_one (n : ℕ) : 1 ≤ P n := one_le_prod_one_add hb n
  have hP_pos (n : ℕ) : 0 < P n := zero_lt_one.trans_le (hP_one n)
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    dsimp [P]; rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hP_pos n).le (le_add_of_nonneg_right (hb n))
  have hP_bdd : BddAbove (range P) := ⟨Real.exp (∑' k, b k), by
    rintro _ ⟨n, rfl⟩; simpa [P] using prod_one_add_le_exp_tsum hb hbsum 0 n⟩
  have hP_lim : Tendsto P atTop (𝓝 (⨆ n, P n)) := tendsto_atTop_ciSup hP_mono hP_bdd
  have hP_sup_nonneg : 0 ≤ ⨆ n, P n := ge_of_tendsto' hP_lim fun n ↦ (hP_pos n).le
  let R : ℕ → ℝ := fun n ↦ ∑' k, c (k + n)
  have hR_eq (n : ℕ) : R n = ∑' k, c k - ∑ k ∈ Finset.range n, c k := by
    have := hcsum.sum_add_tsum_nat_add n; dsimp [R]; linarith
  have hR_step (n : ℕ) : R n = c n + R (n + 1) := by
    rw [hR_eq n, hR_eq (n + 1), Finset.sum_range_succ]; ring
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := ∑' k, c k)).sub hcsum.hasSum.tendsto_sum_nat
    rw [sub_self] at this; exact this.congr fun n ↦ (hR_eq n).symm
  let v : ℕ → ℝ := fun n ↦ a n / P n + R n
  have hv_nonneg (n : ℕ) : 0 ≤ v n :=
    add_nonneg (div_nonneg (ha n) (hP_pos n).le) (tsum_nonneg fun k ↦ hc (k + n))
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    have hP_succ : P (n + 1) = P n * (1 + b n) := Finset.prod_range_succ _ n
    have hb1 : 0 < 1 + b n := by linarith [hb n]
    have hstep : a (n + 1) / P (n + 1) ≤ a n / P n + c n := by
      calc a (n + 1) / P (n + 1)
          ≤ ((1 + b n) * a n + c n) / (P n * (1 + b n)) := by
            rw [← hP_succ]; exact div_le_div_of_nonneg_right (hrec n) (hP_pos (n + 1)).le
        _ = a n / P n + c n / P (n + 1) := by
            rw [add_div, ← hP_succ]; congr 1; rw [hP_succ]; field_simp [hb1.ne', (hP_pos n).ne']
        _ ≤ a n / P n + c n := by gcongr; exact div_le_self (hc n) (hP_one (n + 1))
    dsimp [v]; linarith [hR_step n]
  have hv_bdd : BddBelow (range v) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hv_nonneg n⟩
  have hv_lim : Tendsto v atTop (𝓝 (⨅ n, v n)) := tendsto_atTop_ciInf hv_anti hv_bdd
  refine ⟨(⨆ n, P n) * (⨅ n, v n), mul_nonneg hP_sup_nonneg (ge_of_tendsto' hv_lim hv_nonneg), ?_⟩
  have ha_eq (n : ℕ) : a n = P n * (v n - R n) := by
    dsimp [v]; rw [add_sub_cancel_right, mul_div_cancel₀ _ (hP_pos n).ne']
  have hprod := hP_lim.mul (hv_lim.sub hR_lim)
  rw [sub_zero] at hprod; exact hprod.congr fun n ↦ (ha_eq n).symm

/-- **Sharpness of summability of the additive perturbation.** With `b n = 0`,
`c n = 1 / (n + 1)`, and `a n = ∑_{k < n} 1 / (k + 1)`, all nonnegativity, `Summable b`, and
one-step recurrence hypotheses of `exists_tendsto_of_le_one_add_mul_add` hold while `Summable c`
fails and `a` diverges to `+∞`. -/
theorem exists_not_tendsto_of_not_summable_add :
    ∃ a b c : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ (∀ n, 0 ≤ b n) ∧ (∀ n, 0 ≤ c n) ∧ Summable b ∧
      ¬ Summable c ∧ (∀ n, a (n + 1) ≤ (1 + b n) * a n + c n) ∧
      ¬ ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  let b : ℕ → ℝ := fun _ ↦ 0
  let c : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  let a : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, c k
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ by dsimp [c]; positivity
  have hnot_lim : ¬ ∃ L : ℝ, Tendsto a atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hblock (n : ℕ) : (1 / 2 : ℝ) ≤ a (2 * (n + 1)) - a (n + 1) := by
      set m := n + 1
      have hm : (0 : ℝ) < m := by positivity
      have hdiff : a (2 * m) - a m = ∑ k ∈ Finset.Ico m (2 * m), c k := by
        dsimp [a]; rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m), add_sub_cancel_left]
      rw [hdiff]
      calc (1 / 2 : ℝ) = (m : ℝ) * (1 / (2 * (m : ℝ))) := by field_simp [hm.ne']
        _ = ∑ k ∈ Finset.Ico m (2 * m), (1 / (2 * (m : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico m (2 * m), c k := Finset.sum_le_sum fun k hk ↦ by
            have hk_lt : k + 1 ≤ 2 * m := by have := (Finset.mem_Ico.1 hk).2; omega
            dsimp [c]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk_lt)
    have hsub1 : Tendsto (fun n ↦ a (2 * (n + 1))) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
    have hzero : Tendsto (fun n ↦ a (2 * (n + 1)) - a (n + 1)) atTop (𝓝 0) := by
      simpa using hsub1.sub (hL.comp (tendsto_add_atTop_nat 1))
    linarith [ge_of_tendsto' hzero hblock]
  refine ⟨a, b, c, fun n ↦ Finset.sum_nonneg fun k _ ↦ hc_nonneg k, fun _ ↦ le_rfl, hc_nonneg,
    summable_zero, fun hsum ↦ hnot_lim ⟨_, hsum.hasSum.tendsto_sum_nat⟩, fun n ↦ ?_, hnot_lim⟩
  dsimp [a, b]; rw [Finset.sum_range_succ, add_zero, one_mul]

end Filter

/-! ### Subset minimizers and indicator energies -/

namespace Metric

open TauCeti

section MinimizersAndIndicator

/-- The set `arg min_{y ∈ C} φ y` of finite-energy minimizers of `φ : X → EReal` on `C ⊆ X`. -/
def minimizersOn {X : Type*} (C : Set X) (φ : X → EReal) : Set X :=
  {x ∈ C | φ x ≠ ⊤ ∧ ∀ y ∈ C, φ x ≤ φ y}

/-- Definitional equality for `Metric.minimizersOn`. -/
theorem minimizersOn_def {X : Type*} (C : Set X) (φ : X → EReal) :
    minimizersOn C φ = {x ∈ C | φ x ≠ ⊤ ∧ ∀ y ∈ C, φ x ≤ φ y} := (rfl)

@[simp, grind =]
theorem mem_minimizersOn_iff {X : Type*} {C : Set X} {φ : X → EReal} {x : X} :
    x ∈ minimizersOn C φ ↔ x ∈ C ∧ φ x ≠ ⊤ ∧ ∀ y ∈ C, φ x ≤ φ y := Iff.rfl

/-- Every point of `minimizersOn C φ` belongs to `C`. -/
theorem minimizersOn_subset {X : Type*} (C : Set X) (φ : X → EReal) :
    minimizersOn C φ ⊆ C := fun _ hx ↦ hx.1

/-- For a proper functional `φ`, `x ∈ minimizersOn univ φ` is equivalent to `IsMinOn φ univ x`. -/
theorem mem_minimizersOn_univ_iff_isMinOn {X : Type*} {φ : X → EReal} (hφ : IsProper φ)
    {x : X} : x ∈ minimizersOn univ φ ↔ IsMinOn φ univ x := by
  rw [mem_minimizersOn_iff, isMinOn_univ_iff]
  refine ⟨fun ⟨_, _, hmin⟩ y ↦ hmin y (mem_univ y),
    fun hmin ↦ ⟨mem_univ x, ?_, fun y _ ↦ hmin y⟩⟩
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  exact ne_top_of_le_ne_top hx₀ (hmin x₀)

/-- For closed `C` and lower semicontinuous `φ`, `minimizersOn C φ` is closed. -/
theorem isClosed_minimizersOn {X : Type*} [TopologicalSpace X] {C : Set X} {φ : X → EReal}
    (hC : IsClosed C) (hlsc : LowerSemicontinuous φ) : IsClosed (minimizersOn C φ) := by
  rcases (minimizersOn C φ).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact isClosed_empty
  · have heq : minimizersOn C φ = C ∩ φ ⁻¹' Iic (φ x₀) := by
      ext x; simp only [mem_minimizersOn_iff, mem_inter_iff, mem_preimage, mem_Iic]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.2 x₀ hx₀.1⟩, fun ⟨hxC, hle⟩ ↦
        ⟨hxC, ne_top_of_le_ne_top hx₀.2.1 hle, fun y hyC ↦ hle.trans (hx₀.2.2 y hyC)⟩⟩
    exact heq ▸ hC.inter (hlsc.isClosed_preimage (φ x₀))

/-- Extended-real convex indicator functional `ι_C : X → EReal` (`0` on `C` and `⊤` off `C`). -/
noncomputable def indicatorEnergy {X : Type*} (C : Set X) (x : X) : EReal := by
  classical exact if x ∈ C then 0 else ⊤

/-- Definitional `ite` formula for `Metric.indicatorEnergy`. -/
theorem indicatorEnergy_def {X : Type*} (C : Set X) (x : X) :
    indicatorEnergy C x = @ite EReal (x ∈ C) (Classical.propDecidable _) 0 ⊤ := (rfl)

@[simp, grind =]
theorem indicatorEnergy_of_mem {X : Type*} {C : Set X} {x : X} (hx : x ∈ C) :
    indicatorEnergy C x = 0 := by simp [indicatorEnergy_def, hx]

@[simp, grind =]
theorem indicatorEnergy_of_notMem {X : Type*} {C : Set X} {x : X} (hx : x ∉ C) :
    indicatorEnergy C x = ⊤ := by simp [indicatorEnergy_def, hx]

/-- The indicator energy `indicatorEnergy C` is nonnegative everywhere. -/
theorem indicatorEnergy_nonneg {X : Type*} (C : Set X) (x : X) : 0 ≤ indicatorEnergy C x := by
  classical by_cases hx : x ∈ C <;> simp [hx]

/-- The indicator energy `indicatorEnergy C` never takes the value `⊥`. -/
theorem indicatorEnergy_ne_bot {X : Type*} (C : Set X) (x : X) : indicatorEnergy C x ≠ ⊥ := by
  classical by_cases hx : x ∈ C <;> simp [hx]

@[simp, grind =]
theorem indicatorEnergy_ne_top_iff {X : Type*} {C : Set X} {x : X} :
    indicatorEnergy C x ≠ ⊤ ↔ x ∈ C := by
  classical by_cases hx : x ∈ C <;> simp [hx]

/-- If `C` is geodesically convex, `indicatorEnergy C` is `0`-convex along every geodesic. -/
theorem convexAlongGeodesics_indicatorEnergy {X : Type*} [PseudoMetricSpace X] {C : Set X}
    (hC : Metric.IsGeodesicallyConvex C) : ConvexAlongGeodesics 0 (indicatorEnergy C) := by
  rw [convexAlongGeodesics_def]; intro x y hx hy γ hγ
  have hxC := indicatorEnergy_ne_top_iff.1 hx
  have hyC := indicatorEnergy_ne_top_iff.1 hy
  rw [hγ.convexAlong_iff]; intro t ht
  simp [hxC, hyC, Metric.isGeodesicallyConvex_iff.1 hC hγ hxC hyC t ht]

/-- If `C` is closed in a topological space, `indicatorEnergy C` is lower semicontinuous. -/
theorem lowerSemicontinuous_indicatorEnergy {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) : LowerSemicontinuous (indicatorEnergy C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · convert isClosed_univ; ext x; simp
  · by_cases hy0 : 0 ≤ y
    · convert hC; ext x; classical by_cases hx : x ∈ C <;> simp [hx, hy0, hy_top]
    · convert isClosed_empty; ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact fun hle ↦ hy0 ((indicatorEnergy_nonneg C x).trans hle)

/-- Adding `indicatorEnergy C` to a proper functional finite somewhere on `C` stays proper. -/
theorem isProper_add_indicatorEnergy {X : Type*} {C : Set X} {φ : X → EReal}
    (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤) : IsProper (φ + indicatorEnergy C) := by
  rw [isProper_iff]
  refine ⟨fun x ↦ ?_, let ⟨y, hyC, hy⟩ := hdom; ⟨y, by simpa [Pi.add_apply, hyC] using hy⟩⟩
  rw [Pi.add_apply]; simp [EReal.add_eq_bot_iff, hφ.ne_bot x, indicatorEnergy_ne_bot C x]

/-- Adding `indicatorEnergy C` (`C` geodesically convex) preserves `0`-geodesic convexity. -/
theorem geodesicallyConvex_add_indicatorEnergy {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {φ : X → EReal} (hconv : GeodesicallyConvex 0 φ) (hbot : ∀ x, φ x ≠ ⊥)
    (hC : Metric.IsGeodesicallyConvex C) : GeodesicallyConvex 0 (φ + indicatorEnergy C) := by
  simpa only [add_zero] using hconv.add_convexAlongGeodesics
    (convexAlongGeodesics_indicatorEnergy hC) hbot (indicatorEnergy_ne_bot C)

/-- Adding `indicatorEnergy C` (`C` closed) to a functional avoiding `⊥` preserves lower
semicontinuity. -/
theorem lowerSemicontinuous_add_indicatorEnergy {X : Type*} [TopologicalSpace X] {C : Set X}
    {φ : X → EReal} (hC : IsClosed C) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥) :
    LowerSemicontinuous (φ + indicatorEnergy C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · convert isClosed_univ; ext x; simp
  · convert hC.inter (hlsc.isClosed_preimage y); ext x
    simp only [mem_preimage, Pi.add_apply, mem_Iic, mem_inter_iff]
    classical by_cases hx : x ∈ C <;> simp [hx, EReal.add_top_of_ne_bot (hbot x), hy_top]

/-- Global minimizers of `φ + indicatorEnergy C` equal `minimizersOn C φ` when `∀ x, φ x ≠ ⊥`. -/
@[grind =]
theorem minimizersOn_univ_add_indicatorEnergy {X : Type*} {C : Set X} {φ : X → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) : minimizersOn univ (φ + indicatorEnergy C) = minimizersOn C φ := by
  ext x; simp only [mem_minimizersOn_iff, mem_univ, true_and, forall_const, Pi.add_apply]
  constructor
  · rintro ⟨hx_top, hmin⟩
    have hxC : x ∈ C := by
      by_contra hxC
      rw [indicatorEnergy_of_notMem hxC, EReal.add_top_of_ne_bot (hbot x)] at hx_top
      exact hx_top rfl
    rw [indicatorEnergy_of_mem hxC, add_zero] at hx_top hmin
    exact ⟨hxC, hx_top, fun y hyC ↦ by simpa [hyC] using hmin y⟩
  · rintro ⟨hxC, hx_top, hmin⟩
    rw [indicatorEnergy_of_mem hxC, add_zero]; refine ⟨hx_top, fun y ↦ ?_⟩
    classical
    by_cases hyC : y ∈ C
    · simpa [hyC] using hmin y hyC
    · rw [indicatorEnergy_of_notMem hyC, EReal.add_top_of_ne_bot (hbot y)]; exact le_top

end MinimizersAndIndicator

/-! ### Affine metric lower bound and Jost–Mayer resolvent existence/uniqueness -/

section ExistenceAndUniqueness

/-- **Global affine metric lower bound.** On any pseudometric space, if `φ : X → EReal` is proper,
`0`-geodesically convex, and lower semicontinuous, there exist `z₀ : X` (`φ z₀ ≠ ⊤`) and constants
`A : ℝ`, `B ≥ 0` such that `A - B * dist z₀ y ≤ φ y` for all `y : X`. -/
theorem exists_affine_dist_le_of_geodesicallyConvex {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) :
    ∃ z₀ : X, ∃ A B : ℝ, φ z₀ ≠ ⊤ ∧ 0 ≤ B ∧
      ∀ y : X, ((A - B * dist z₀ y : ℝ) : EReal) ≤ φ y := by
  obtain ⟨z₀, c₀, hz₀⟩ := hφ.exists_eq_coe
  have hz₀_top : φ z₀ ≠ ⊤ := hz₀ ▸ EReal.coe_ne_top c₀
  have hlt : ((c₀ - 1 : ℝ) : EReal) < φ z₀ := by rw [hz₀, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hlsc z₀ ((c₀ - 1 : ℝ) : EReal) hlt)
  let r := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hball : ∀ w : X, dist z₀ w ≤ r → ((c₀ - 1 : ℝ) : EReal) ≤ φ w := fun w hw ↦
    (hr₀ w (by rw [Metric.mem_ball, dist_comm]; dsimp [r] at hw; linarith)).le
  refine ⟨z₀, c₀ - 1, r⁻¹, hz₀_top, inv_nonneg.2 hr_pos.le, fun y ↦ ?_⟩
  rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
  · rw [hy_top]; exact le_top
  rcases le_or_gt (dist z₀ y) r with hdist | hdist
  · refine (EReal.coe_le_coe_iff.2 ?_).trans (hball y hdist)
    have : 0 ≤ r⁻¹ * dist z₀ y := mul_nonneg (inv_nonneg.2 hr_pos.le) dist_nonneg
    linarith
  · obtain ⟨γ, hγ, hγconv⟩ := geodesicallyConvex_def.1 hconv hz₀_top hy_top
    lift φ y to ℝ using ⟨hy_top, hφ.ne_bot y⟩ with c hc
    set t := r / dist z₀ y
    have hdy_pos : 0 < dist z₀ y := hr_pos.trans hdist
    have ht0 : 0 < t := div_pos hr_pos hdy_pos
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ((div_lt_one hdy_pos).2 hdist).le⟩
    have hdγ : dist z₀ (γ t) ≤ r := by
      rw [hγ.dist_source_apply ht, div_mul_cancel₀ _ hdy_pos.ne']
    have hcomb := (hball (γ t) hdγ).trans ((hγ.convexAlong_iff.1 hγconv) t ht)
    rw [hz₀, ← hc] at hcomb
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hcomb
    rw [EReal.coe_le_coe_iff]
    have htr : t * (r⁻¹ * dist z₀ y) = 1 := by simp only [t]; field_simp [hr_pos.ne', hdy_pos.ne']
    have hc_ge : c₀ - r⁻¹ * dist z₀ y ≤ c := le_of_mul_le_mul_left (by nlinarith) ht0
    linarith

/-- On any pseudometric space, for a proper functional `φ` and positive step `τ > 0`, the
Moreau–Yosida approximation `moreauYosida φ τ x` is never `⊤`. -/
theorem moreauYosida_ne_top_of_isProper {X : Type*} [PseudoMetricSpace X] {φ : X → EReal}
    (hφ : IsProper φ) {τ : ℝ≥0} (hτ : 0 < τ) (x : X) : moreauYosida φ τ x ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  refine ne_top_of_le_ne_top ?_ (moreauYosida_le φ τ (edist_ne_top x z₀))
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)

/-- On any pseudometric space, for a proper, `0`-geodesically convex, lower semicontinuous
functional `φ` and positive step `τ > 0`, `moreauYosida φ τ x` is never `⊥`. -/
theorem moreauYosida_ne_bot_of_geodesicallyConvex {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (x : X) :
    moreauYosida φ τ x ≠ ⊥ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  obtain ⟨z₀, A, B, _, hB, haff⟩ := exists_affine_dist_le_of_geodesicallyConvex hφ hconv hlsc
  let M₀ : ℝ := A - B * dist z₀ x - (τ : ℝ) * B ^ 2 / 2
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot M₀) (le_moreauYosida_iff.2 fun y _ ↦ ?_)
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  calc (M₀ : EReal) ≤ ((A - B * dist z₀ y + dist x y ^ 2 / (2 * τ) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have htri : B * dist z₀ y ≤ B * dist z₀ x + B * dist x y := by
          have := mul_le_mul_of_nonneg_left (dist_triangle z₀ x y) hB; linarith
        have hsq : 0 ≤ (dist x y - (τ : ℝ) * B) ^ 2 / (2 * τ) := by positivity
        have hid : (dist x y - (τ : ℝ) * B) ^ 2 / (2 * τ) =
            dist x y ^ 2 / (2 * τ) - B * dist x y + (τ : ℝ) * B ^ 2 / 2 := by field_simp; ring
        dsimp [M₀]; linarith
    _ = ((A - B * dist z₀ y : ℝ) : EReal) + ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal) := by
        rw [EReal.coe_add]
    _ ≤ φ y + ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal) := add_le_add_left (haff y) _

/-- **Jost–Mayer existence and uniqueness of Moreau–Yosida resolvent steps on Hadamard spaces.**
On any complete `CAT(0)` metric space (with no local compactness assumption), for every proper,
`0`-geodesically convex, lower semicontinuous functional `φ : X → EReal`, every step size `τ > 0`,
and every `x : X`, the Moreau–Yosida resolvent `moreauYosidaResolvent φ τ x` is a singleton. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_hadamard {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {φ : X → EReal} (hφ : IsProper φ)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : X) : ∃! y : X, y ∈ moreauYosidaResolvent φ τ x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let g : X → EReal := fun y ↦ φ y + ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal)
  have hg_eq (y : X) : φ y + ((edist x y ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) = g y := by
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  have hmy_top : moreauYosida φ τ x ≠ ⊤ := moreauYosida_ne_top_of_isProper hφ hτ x
  have hmy_bot : moreauYosida φ τ x ≠ ⊥ :=
    moreauYosida_ne_bot_of_geodesicallyConvex hφ hconv hlsc hτ x
  set I := (moreauYosida φ τ x).toReal
  have hI : moreauYosida φ τ x = (I : EReal) := (EReal.coe_toReal hmy_top hmy_bot).symm
  have hchoose (n : ℕ) : ∃ y : X, g y < ((I + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
    have hlt : moreauYosida φ τ x < ((I + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
      rw [hI, EReal.coe_lt_coe_iff]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rw [moreauYosida_eq_iInf, iInf_lt_iff] at hlt; obtain ⟨y, hy⟩ := hlt; exact ⟨y, hg_eq y ▸ hy⟩
  choose u hu_lt using hchoose
  have hu_top (n : ℕ) : φ (u n) ≠ ⊤ := by
    intro htop; have := hu_lt n; dsimp [g] at this
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at this; exact not_top_lt this
  have hg_real (n : ℕ) : ∃ e : ℝ, g (u n) = e ∧ e < I + 1 / (n + 1 : ℝ) := by
    have hg_top : g (u n) ≠ ⊤ := EReal.add_ne_top (hu_top n) (EReal.coe_ne_top _)
    have hg_bot : g (u n) ≠ ⊥ := by dsimp [g]; simp [EReal.add_eq_bot_iff, hφ.ne_bot (u n)]
    refine ⟨(g (u n)).toReal, (EReal.coe_toReal hg_top hg_bot).symm, ?_⟩
    have hlt := hu_lt n; rwa [← EReal.coe_toReal hg_top hg_bot, EReal.coe_lt_coe_iff] at hlt
  choose e he_eq he_lt using hg_real
  have hpconv : PenalizedConvex 0 τ φ := hconv.penalizedConvex
  have hpconv' := penalizedConvex_def.1 hpconv
  have hu_dist_sq (j l : ℕ) :
      dist (u j) (u l) ^ 2 ≤ 4 * τ * (e j - I) + 4 * τ * (e l - I) := by
    obtain ⟨γ, hγ0, hγ1, hγconv⟩ := @hpconv' x (u j) (u l) (hu_top j) (hu_top l)
    have hmid := (convexAlong_def.1 hγconv) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hI_le : (I : EReal) ≤ g (γ (1 / 2)) := by
      have := moreauYosida_le φ τ (edist_ne_top x (γ (1 / 2))); rwa [hg_eq, hI] at this
    have hcomb := hI_le.trans hmid
    dsimp [g] at he_eq; rw [hγ0, hγ1, he_eq j, he_eq l] at hcomb
    simp only [zero_add, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 8 * τ)
    have hpen : 8 * (τ : ℝ) * ((τ : ℝ)⁻¹ / 2 * (1 / 2) * (1 - 1 / 2) * dist (u j) (u l) ^ 2) =
        dist (u j) (u l) ^ 2 := by field_simp; ring
    linarith
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (τ : ℝ) / ε ^ 2)
    refine ⟨N, fun j hj l hl ↦ ?_⟩
    have hbound (n : ℕ) (hn : N ≤ n) : 4 * (τ : ℝ) * (e n - I) < ε ^ 2 / 2 := by
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      have h1 : e n - I < 1 / (n + 1 : ℝ) := by linarith [he_lt n]
      have h2 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h3 : 4 * (τ : ℝ) * (1 / (N + 1 : ℝ)) < ε ^ 2 / 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN
        rw [mul_one_div, div_lt_div_iff₀ hN1 (by norm_num)]; nlinarith [sq_pos_of_pos hε]
      exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le
        ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3.le)
    have hj_b := hbound j hj; have hl_b := hbound l hl
    have hd_sq : dist (u j) (u l) ^ 2 < ε ^ 2 := by linarith [hu_dist_sq j l]
    nlinarith [dist_nonneg (x := u j) (y := u l)]
  obtain ⟨z, hzu⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hz_mem : z ∈ moreauYosidaResolvent φ τ x := by
    rw [mem_moreauYosidaResolvent_iff_eq_moreauYosida]
    refine ⟨edist_ne_top x z, le_antisymm ?_ (moreauYosida_le φ τ (edist_ne_top x z))⟩
    have hd_lim : edist x z ≤ liminf (fun n ↦ edist x (u n)) atTop :=
      (((continuous_const.edist continuous_id).tendsto z).comp hzu).liminf_eq.ge
    have hφ_lim : φ z ≤ liminf (fun n ↦ φ (u n)) atTop :=
      (hlsc.le_liminf z).trans hzu.liminf_le_liminf_comp
    have hlim_I : Tendsto (fun n : ℕ ↦ ((I + 1 / (n + 1 : ℝ) : ℝ) : EReal)) atTop (𝓝 (I : EReal)) :=
      EReal.tendsto_coe.2 (by
        simpa using (tendsto_const_nhds (x := I)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [hI, ← hlim_I.liminf_eq]
    exact (le_liminf_apply_add_edist_sq_div hd_lim hφ_lim).trans
      (liminf_le_liminf (Eventually.of_forall fun n ↦ by rw [hg_eq]; exact (hu_lt n).le))
  have hsub := hpconv.subsingleton_moreauYosidaResolvent hτ (by simp) hφ.ne_bot hφ.exists_ne_top x
  exact ⟨z, hz_mem, fun y hy ↦ hsub hy hz_mem⟩
end ExistenceAndUniqueness

/-! ### Single-valued Hadamard resolvent -/

section HadamardResolvent

/-- The single-valued Moreau–Yosida resolvent `J_k^φ : X → X`, selecting an element of
`moreauYosidaResolvent φ k.toNNReal x` when `k > 0` and returning `x` for `k ≤ 0`. -/
@[expose] noncomputable def hadamardResolvent {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal)
    (k : ℝ) (x : X) : X := by
  classical exact
    if h : 0 < k ∧ (moreauYosidaResolvent φ k.toNNReal x).Nonempty then h.2.some else x

/-- Definitional `dite` formula for `Metric.hadamardResolvent`. -/
theorem hadamardResolvent_def {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (k : ℝ)
    (x : X) :
    hadamardResolvent φ k x =
      @dite X (0 < k ∧ (moreauYosidaResolvent φ k.toNNReal x).Nonempty)
        (Classical.propDecidable _) (fun h ↦ h.2.some) (fun _ ↦ x) := by
  classical
  by_cases h : 0 < k ∧ (moreauYosidaResolvent φ k.toNNReal x).Nonempty
  · simp [hadamardResolvent, h.1, h.2]
  · simp [hadamardResolvent, h]

@[simp, grind =]
theorem hadamardResolvent_of_nonpos {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal} {k : ℝ}
    (hk : k ≤ 0) (x : X) : hadamardResolvent φ k x = x := by
  have hk' : ¬ 0 < k := not_lt_of_ge hk; simp [hadamardResolvent_def, hk']

@[grind =]
theorem hadamardResolvent_zero {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal} (x : X) :
    hadamardResolvent φ 0 x = x := hadamardResolvent_of_nonpos le_rfl x

/-- Whenever `moreauYosidaResolvent φ k.toNNReal x = ∅`, `hadamardResolvent` returns `x`. -/
@[simp, grind =]
theorem hadamardResolvent_of_empty {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (k : ℝ)
    {x : X} (hempty : moreauYosidaResolvent φ k.toNNReal x = ∅) :
    hadamardResolvent φ k x = x := by
  rw [hadamardResolvent_def]; simp [hempty]

/-- Whenever `0 < k` and `moreauYosidaResolvent φ k.toNNReal x` is nonempty,
`hadamardResolvent φ k x` belongs to it. -/
theorem hadamardResolvent_mem_of_nonempty {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal}
    {k : ℝ} {x : X} (hk : 0 < k) (hne : (moreauYosidaResolvent φ k.toNNReal x).Nonempty) :
    hadamardResolvent φ k x ∈ moreauYosidaResolvent φ k.toNNReal x := by
  rw [hadamardResolvent_def]
  have h : 0 < k ∧ (moreauYosidaResolvent φ k.toNNReal x).Nonempty := ⟨hk, hne⟩
  rw [dite_eq_left h]
  exact hne.some_mem

/-- Whenever `0 < k` and `moreauYosidaResolvent φ k.toNNReal x = {p}`,
`hadamardResolvent φ k x = p`. -/
theorem hadamardResolvent_eq_of_eq_singleton {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal}
    {k : ℝ} {x p : X} (hk : 0 < k) (h : moreauYosidaResolvent φ k.toNNReal x = {p}) :
    hadamardResolvent φ k x = p := by
  have hmem := hadamardResolvent_mem_of_nonempty hk (h.symm ▸ singleton_nonempty p)
  rwa [h, mem_singleton_iff] at hmem

/-- For any proper functional `φ`, `φ (hadamardResolvent φ k x)` is never `⊥`. -/
theorem apply_hadamardResolvent_ne_bot {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal}
    (hφ : IsProper φ) (k : ℝ) (x : X) : φ (hadamardResolvent φ k x) ≠ ⊥ := hφ.ne_bot _

section Basic

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsCATZeroSpace X] {φ : X → EReal}

/-- For proper `0`-geodesically convex lower semicontinuous `φ` and `k > 0`,
`hadamardResolvent φ k x` belongs to `moreauYosidaResolvent φ k.toNNReal x`. -/
theorem hadamardResolvent_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) :
    hadamardResolvent φ k x ∈ moreauYosidaResolvent φ k.toNNReal x :=
  hadamardResolvent_mem_of_nonempty hk
    (existsUnique_mem_moreauYosidaResolvent_of_hadamard hφ hconv hlsc
      (Real.toNNReal_pos.2 hk) x).exists

/-- Any element of `moreauYosidaResolvent φ k.toNNReal x` (`k > 0`) equals `hadamardResolvent`. -/
theorem eq_hadamardResolvent_of_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) {x y : X}
    (hy : y ∈ moreauYosidaResolvent φ k.toNNReal x) : y = hadamardResolvent φ k x :=
  (existsUnique_mem_moreauYosidaResolvent_of_hadamard hφ hconv hlsc
    (Real.toNNReal_pos.2 hk) x).unique hy
    (hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk x)

/-- Characterization of `hadamardResolvent φ k x` as the unique element of
`moreauYosidaResolvent φ k.toNNReal x`. -/
theorem eq_hadamardResolvent_iff_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) {x y : X} :
    y = hadamardResolvent φ k x ↔ y ∈ moreauYosidaResolvent φ k.toNNReal x :=
  ⟨fun h ↦ h ▸ hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk x,
    eq_hadamardResolvent_of_mem_moreauYosidaResolvent hφ hconv hlsc hk⟩

/-- On a Hadamard space, `moreauYosidaResolvent φ k.toNNReal x = {hadamardResolvent φ k x}`
for `0 < k`. -/
theorem moreauYosidaResolvent_eq_singleton_hadamardResolvent (hφ : IsProper φ)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) :
    moreauYosidaResolvent φ k.toNNReal x = {hadamardResolvent φ k x} := by
  ext y; rw [mem_singleton_iff, eq_hadamardResolvent_iff_mem_moreauYosidaResolvent hφ hconv hlsc hk]

/-- At `k > 0`, the energy `φ (hadamardResolvent φ k x)` is strictly less than `⊤`. -/
theorem apply_hadamardResolvent_ne_top (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) :
    φ (hadamardResolvent φ k x) ≠ ⊤ :=
  hφ.apply_ne_top_of_mem_moreauYosidaResolvent (Real.toNNReal_pos.2 hk)
    (hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk x)

/-- **Subdifferential inequality for the Hadamard resolvent.** For `k > 0` and all `x, y : X`,
`(d(J_k x, y)² - d(x, y)² + d(J_k x, x)²) / (2k) + φ(J_k x) ≤ φ(y)`. -/
theorem hadamardResolvent_subdiff_ineq (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x y : X) :
    (((dist (hadamardResolvent φ k x) y ^ 2 / (2 * k) - dist x y ^ 2 / (2 * k) +
      dist (hadamardResolvent φ k x) x ^ 2 / (2 * k)) : ℝ) : EReal) +
        φ (hadamardResolvent φ k x) ≤ φ y := by
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · rw [hy]; exact le_top
  have hz_mem := hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk x
  have hz_top := apply_hadamardResolvent_ne_top hφ hconv hlsc hk x
  have hvi := (hconv.penalizedConvex (τ := k.toNNReal)).apply_add_le_of_mem_moreauYosidaResolvent
    (Real.toNNReal_pos.2 hk) hz_mem hy
  rw [Real.coe_toNNReal k hk.le, dist_comm x (hadamardResolvent φ k x),
    ← EReal.coe_toReal hz_top (hφ.ne_bot _), ← EReal.coe_toReal hy (hφ.ne_bot y),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hvi
  rw [← EReal.coe_toReal hz_top (hφ.ne_bot _), ← EReal.coe_toReal hy (hφ.ne_bot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Real-valued quadratic subdifferential inequality for `hadamardResolvent` when `φ y ≠ ⊤`. -/
theorem dist_hadamardResolvent_sq_sub_le (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) {y : X} (hy : φ y ≠ ⊤) :
    dist (hadamardResolvent φ k x) y ^ 2 - dist x y ^ 2 + dist (hadamardResolvent φ k x) x ^ 2 ≤
      2 * k * ((φ y).toReal - (φ (hadamardResolvent φ k x)).toReal) := by
  have hineq := hadamardResolvent_subdiff_ineq hφ hconv hlsc hk x y
  have hz_top := apply_hadamardResolvent_ne_top hφ hconv hlsc hk x
  rw [← EReal.coe_toReal hz_top (hφ.ne_bot _), ← EReal.coe_toReal hy (hφ.ne_bot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  have hm := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ 2 * k)
  field_simp at hm; linarith

/-- Firm-type metric contraction of `hadamardResolvent` toward any global minimizer `p` of `φ`. -/
theorem dist_hadamardResolvent_sq_le_sub (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) (k : ℝ) (x : X) {p : X} (hp : p ∈ minimizersOn univ φ) :
    dist (hadamardResolvent φ k x) x ^ 2 ≤
      dist x p ^ 2 - dist (hadamardResolvent φ k x) p ^ 2 := by
  rcases le_or_gt k 0 with hk | hk
  · simp [hk]
  · obtain ⟨-, hp_top, hp_min⟩ := mem_minimizersOn_iff.1 hp
    have hz_top := apply_hadamardResolvent_ne_top hφ hconv hlsc hk x
    have hle := EReal.toReal_le_toReal (hp_min _ (mem_univ _)) (hφ.ne_bot p) hz_top
    nlinarith [dist_hadamardResolvent_sq_sub_le hφ hconv hlsc hk x hp_top]

/-- **Nonexpansiveness of the Hadamard resolvent.** For every `k : ℝ` and all `x, y : X`,
`dist (hadamardResolvent φ k x) (hadamardResolvent φ k y) ≤ dist x y`. -/
theorem dist_hadamardResolvent_le (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) (k : ℝ) (x y : X) :
    dist (hadamardResolvent φ k x) (hadamardResolvent φ k y) ≤ dist x y := by
  rcases le_or_gt k 0 with hk | hk
  · simp [hk]
  set x₁ := hadamardResolvent φ k x; set y₁ := hadamardResolvent φ k y
  have hτ : 0 < k.toNNReal := Real.toNNReal_pos.2 hk
  have hpconv : PenalizedConvex 0 k.toNNReal φ := hconv.penalizedConvex
  have hkob := hφ.mul_dist_sq_add_le_of_mem_moreauYosidaResolvent hpconv hpconv hτ hτ
    (hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk x)
    (hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk y)
  rw [Real.coe_toNNReal k hk.le] at hkob
  have hkob' : 2 * dist x₁ y₁ ^ 2 + dist x x₁ ^ 2 + dist y y₁ ^ 2 ≤
      dist x y₁ ^ 2 + dist x₁ y ^ 2 := le_of_mul_le_mul_left (a := k) (by linarith) hk
  have hquad := IsCATZeroSpace.dist_sq_add_dist_sq_le x x₁ y₁ y
  rw [dist_comm y x, dist_comm y₁ y] at hquad
  nlinarith [hquad, sq_nonneg (dist x x₁ - dist y y₁),
    dist_nonneg (x := x₁) (y := y₁), dist_nonneg (x := x) (y := y)]

/-- For every `k : ℝ`, `hadamardResolvent φ k` is `1`-Lipschitz. -/
theorem lipschitzWith_one_hadamardResolvent (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) (k : ℝ) : LipschitzWith 1 (hadamardResolvent φ k) :=
  LipschitzWith.mk_one (dist_hadamardResolvent_le hφ hconv hlsc k)

/-- **Fixed-point characterization.** For `k > 0`, `x` is a fixed point of `hadamardResolvent φ k`
if and only if `x ∈ minimizersOn univ φ`. -/
theorem isFixedPt_hadamardResolvent_iff (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) {x : X} :
    Function.IsFixedPt (hadamardResolvent φ k) x ↔ x ∈ minimizersOn univ φ := by
  rw [Function.IsFixedPt, mem_minimizersOn_iff]; constructor
  · intro hfix
    refine ⟨mem_univ x, hfix ▸ apply_hadamardResolvent_ne_top hφ hconv hlsc hk x, fun y _ ↦ ?_⟩
    have hineq := hadamardResolvent_subdiff_ineq hφ hconv hlsc hk x y
    rw [hfix] at hineq; simpa using hineq
  · rintro ⟨-, _, hmin⟩; symm
    refine eq_hadamardResolvent_of_mem_moreauYosidaResolvent hφ hconv hlsc hk ?_
    rw [mem_moreauYosidaResolvent_iff]; refine ⟨edist_ne_top x x, fun z _ ↦ ?_⟩
    simp only [edist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero]
    exact (hmin z (mem_univ z)).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Hadamard resolvent identity.** For `0 < η < k` and every `x : X`,
`hadamardResolvent φ k x = hadamardResolvent φ η [hadamardResolvent φ k x, x](η / k)`. -/
theorem hadamardResolvent_resolvent_identity (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k η : ℝ} (hη : 0 < η) (hηk : η < k) (x : X) :
    hadamardResolvent φ k x =
      hadamardResolvent φ η (catZeroGeodesic (hadamardResolvent φ k x) x (η / k)) := by
  have hk : 0 < k := hη.trans hηk; have hsub : 0 < k - η := sub_pos.2 hηk
  set z := hadamardResolvent φ k x; set w := catZeroGeodesic z x (η / k)
  refine eq_hadamardResolvent_of_mem_moreauYosidaResolvent hφ hconv hlsc hη ?_
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro y
  rw [coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hη),
    coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hη), Real.coe_toNNReal η hη.le]
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · rw [hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hz_mem : z ∈ moreauYosidaResolvent φ k.toNNReal x :=
    hadamardResolvent_mem_moreauYosidaResolvent hφ hconv hlsc hk x
  have hz_top : φ z ≠ ⊤ := apply_hadamardResolvent_ne_top hφ hconv hlsc hk x
  have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent (Real.toNNReal_pos.2 hk) hz_mem y
  rw [Real.coe_toNNReal k hk.le, ← EReal.coe_toReal hz_top (hφ.ne_bot z),
    ← EReal.coe_toReal hy (hφ.ne_bot y), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmin
  rw [← EReal.coe_toReal hz_top (hφ.ne_bot z), ← EReal.coe_toReal hy (hφ.ne_bot y),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have ht : η / k ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hη.le hk.le, (div_le_one hk).2 hηk.le⟩
  have hγ := isGeodesicSegment_catZeroGeodesic z x
  have hzw : dist w z = η / k * dist x z := by
    rw [dist_comm w z, dist_comm x z]; exact hγ.dist_source_apply ht
  have hxw : dist x w = (k - η) / k * dist x z := by
    rw [dist_comm x w, dist_comm x z, hγ.dist_apply_target ht]; field_simp [hk.ne']
  have hsplit : dist x w ^ 2 / (2 * (k - η)) + dist w z ^ 2 / (2 * η) =
      dist x z ^ 2 / (2 * k) := by rw [hxw, hzw]; field_simp [hk.ne', hη.ne', hsub.ne']; ring
  have htri_sq : dist x y ^ 2 ≤ (dist x w + dist w y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle x w y) 2
  have hcs : dist x y ^ 2 / (2 * k) ≤
      dist x w ^ 2 / (2 * (k - η)) + dist w y ^ 2 / (2 * η) := by
    refine (div_le_div_of_nonneg_right htri_sq (by positivity)).trans ?_
    have hsq : 0 ≤ (η * dist x w - (k - η) * dist w y) ^ 2 / (2 * k * η * (k - η)) := by
      positivity
    have hid : dist x w ^ 2 / (2 * (k - η)) + dist w y ^ 2 / (2 * η) -
        (dist x w + dist w y) ^ 2 / (2 * k) =
          (η * dist x w - (k - η) * dist w y) ^ 2 / (2 * k * η * (k - η)) := by
      field_simp [hk.ne', hη.ne', hsub.ne']; ring
    linarith
  linarith

/-- Symmetric geodesic parameterization of `hadamardResolvent_resolvent_identity`. -/
theorem hadamardResolvent_resolvent_identity_symm (hφ : IsProper φ) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k η : ℝ} (hη : 0 < η) (hηk : η < k) (x : X) :
    hadamardResolvent φ k x =
      hadamardResolvent φ η (catZeroGeodesic x (hadamardResolvent φ k x) ((k - η) / k)) := by
  have hk : 0 < k := hη.trans hηk
  have ht : η / k ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hη.le hk.le, (div_le_one hk).2 hηk.le⟩
  have hrev : catZeroGeodesic x (hadamardResolvent φ k x) ((k - η) / k) =
      catZeroGeodesic (hadamardResolvent φ k x) x (η / k) := by
    rw [sub_div, div_self hk.ne']
    exact (isGeodesicSegment_catZeroGeodesic x (hadamardResolvent φ k x)).reverse.eq_catZeroGeodesic
      ht
  rw [hrev]; exact hadamardResolvent_resolvent_identity hφ hconv hlsc hη hηk x
end Basic
end HadamardResolvent

/-! ### Constrained Hadamard resolvent and quadratic benchmark -/

section HadamardResolventOn

/-- Constrained Moreau–Yosida resolvent `hadamardResolvent (φ + indicatorEnergy C) k`. -/
noncomputable def hadamardResolventOn {X : Type*} [MetricSpace X] (C : Set X) (φ : X → EReal)
    (k : ℝ) (x : X) : X := hadamardResolvent (φ + indicatorEnergy C) k x

/-- Definitional equality for `Metric.hadamardResolventOn`. -/
theorem hadamardResolventOn_def {X : Type*} [MetricSpace X] (C : Set X) (φ : X → EReal)
    (k : ℝ) (x : X) :
    hadamardResolventOn C φ k x = hadamardResolvent (φ + indicatorEnergy C) k x := (rfl)

@[simp, grind =]
theorem hadamardResolventOn_of_nonpos {X : Type*} [MetricSpace X] {C : Set X} {φ : X → EReal}
    {k : ℝ} (hk : k ≤ 0) (x : X) : hadamardResolventOn C φ k x = x :=
  hadamardResolvent_of_nonpos hk x

@[grind =]
theorem hadamardResolventOn_zero {X : Type*} [MetricSpace X] {C : Set X} {φ : X → EReal} (x : X) :
    hadamardResolventOn C φ 0 x = x := hadamardResolventOn_of_nonpos le_rfl x

private lemma constrained_bundle {X : Type*} [PseudoMetricSpace X] {C : Set X} {φ : X → EReal}
    (hCcl : IsClosed C) (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ)
    (hdom : ∃ y ∈ C, φ y ≠ ⊤) (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) :
    IsProper (φ + indicatorEnergy C) ∧ GeodesicallyConvex 0 (φ + indicatorEnergy C) ∧
      LowerSemicontinuous (φ + indicatorEnergy C) :=
  ⟨isProper_add_indicatorEnergy hφ hdom,
    geodesicallyConvex_add_indicatorEnergy hconv hφ.ne_bot hCconv,
    lowerSemicontinuous_add_indicatorEnergy hCcl hlsc hφ.ne_bot⟩

section ConstrainedAPI
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsCATZeroSpace X] {C : Set X}
  {φ : X → EReal}

/-- For `k > 0`, `hadamardResolventOn C φ k` maps `X` into `C`. -/
theorem hadamardResolventOn_mem (hCcl : IsClosed C) (hCconv : Metric.IsGeodesicallyConvex C)
    (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) :
    hadamardResolventOn C φ k x ∈ C := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  have htop := apply_hadamardResolvent_ne_top hφC hconvC hlscC hk x
  rw [← hadamardResolventOn_def C φ k x, Pi.add_apply] at htop; by_contra hxC
  rw [indicatorEnergy_of_notMem hxC, EReal.add_top_of_ne_bot (hφ.ne_bot _)] at htop; exact htop rfl

/-- For `k > 0`, `φ (hadamardResolventOn C φ k x)` is strictly less than `⊤`. -/
theorem apply_hadamardResolventOn_ne_top (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) :
    φ (hadamardResolventOn C φ k x) ≠ ⊤ := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  have hmem := hadamardResolventOn_mem hCcl hCconv hφ hdom hconv hlsc hk x
  have htop := apply_hadamardResolvent_ne_top hφC hconvC hlscC hk x
  rw [← hadamardResolventOn_def C φ k x] at htop; simpa [Pi.add_apply, hmem] using htop

/-- For `k > 0`, `hadamardResolventOn C φ k x` minimizes `y ↦ φ y + d(x, y)² / (2k)` over `C`. -/
theorem isMinOn_hadamardResolventOn (hCcl : IsClosed C) (hCconv : Metric.IsGeodesicallyConvex C)
    (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X) :
    IsMinOn (fun y ↦ φ y + ((dist x y ^ 2 / (2 * k) : ℝ) : EReal)) C
      (hadamardResolventOn C φ k x) := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc; intro y hyC
  have hzC := hadamardResolventOn_mem hCcl hCconv hφ hdom hconv hlsc hk x
  have hmem := hadamardResolvent_mem_moreauYosidaResolvent hφC hconvC hlscC hk x
  have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent (Real.toNNReal_pos.2 hk) hmem y
  rw [Real.coe_toNNReal k hk.le, ← hadamardResolventOn_def C φ k x] at hmin
  simpa [Pi.add_apply, hzC, hyC] using hmin

/-- Any `z ∈ C` minimizing `y ↦ φ y + d(x, y)² / (2k)` over `C` (`k > 0`) equals
`hadamardResolventOn C φ k x`. -/
theorem eq_hadamardResolventOn_of_isMinOn (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) {x z : X}
    (hzC : z ∈ C) (hmin : IsMinOn (fun y ↦ φ y + ((dist x y ^ 2 / (2 * k) : ℝ) : EReal)) C z) :
    z = hadamardResolventOn C φ k x := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  refine eq_hadamardResolvent_of_mem_moreauYosidaResolvent hφC hconvC hlscC hk ?_
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro y
  rw [coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hk),
    coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hk), Real.coe_toNNReal k hk.le]
  simp only [Pi.add_apply, indicatorEnergy_of_mem hzC, add_zero]; classical
  by_cases hyC : y ∈ C
  · simpa [hyC] using hmin hyC
  · rw [indicatorEnergy_of_notMem hyC, EReal.add_top_of_ne_bot (hφ.ne_bot y),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Nonexpansiveness of the constrained Hadamard resolvent `hadamardResolventOn C φ k`. -/
theorem dist_hadamardResolventOn_le (hCcl : IsClosed C) (hCconv : Metric.IsGeodesicallyConvex C)
    (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤) (hconv : GeodesicallyConvex 0 φ)
    (hlsc : LowerSemicontinuous φ) (k : ℝ) (x y : X) :
    dist (hadamardResolventOn C φ k x) (hadamardResolventOn C φ k y) ≤ dist x y :=
  let ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  dist_hadamardResolvent_le hφC hconvC hlscC k x y

/-- For every `k : ℝ`, `hadamardResolventOn C φ k` is `1`-Lipschitz. -/
theorem lipschitzWith_one_hadamardResolventOn (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) (k : ℝ) :
    LipschitzWith 1 (hadamardResolventOn C φ k) :=
  let ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  lipschitzWith_one_hadamardResolvent hφC hconvC hlscC k

/-- For `k > 0`, `x` is a fixed point of `hadamardResolventOn C φ k` iff `x ∈ minimizersOn C φ`. -/
theorem isFixedPt_hadamardResolventOn_iff (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) {x : X} :
    Function.IsFixedPt (hadamardResolventOn C φ k) x ↔ x ∈ minimizersOn C φ := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  rw [Function.IsFixedPt, hadamardResolventOn_def, ← Function.IsFixedPt,
    isFixedPt_hadamardResolvent_iff hφC hconvC hlscC hk,
    minimizersOn_univ_add_indicatorEnergy hφ.ne_bot]

/-- Constrained subdifferential inequality for `hadamardResolventOn C φ k` (`k > 0`, `y ∈ C`). -/
theorem hadamardResolventOn_subdiff_ineq (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X)
    {y : X} (hyC : y ∈ C) :
    (((dist (hadamardResolventOn C φ k x) y ^ 2 / (2 * k) - dist x y ^ 2 / (2 * k) +
      dist (hadamardResolventOn C φ k x) x ^ 2 / (2 * k)) : ℝ) : EReal) +
        φ (hadamardResolventOn C φ k x) ≤ φ y := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  have hzC := hadamardResolventOn_mem hCcl hCconv hφ hdom hconv hlsc hk x
  have hineq := hadamardResolvent_subdiff_ineq hφC hconvC hlscC hk x y
  rw [← hadamardResolventOn_def C φ k x] at hineq; simpa [Pi.add_apply, hzC, hyC] using hineq

/-- Real-valued constrained subdifferential inequality (`k > 0`, `y ∈ C`, `φ y ≠ ⊤`). -/
theorem dist_hadamardResolventOn_sq_sub_le (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) (x : X)
    {y : X} (hyC : y ∈ C) (hy : φ y ≠ ⊤) :
    dist (hadamardResolventOn C φ k x) y ^ 2 - dist x y ^ 2 +
      dist (hadamardResolventOn C φ k x) x ^ 2 ≤
        2 * k * ((φ y).toReal - (φ (hadamardResolventOn C φ k x)).toReal) := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  have hzC := hadamardResolventOn_mem hCcl hCconv hφ hdom hconv hlsc hk x
  have hy' : (φ + indicatorEnergy C) y ≠ ⊤ := by simpa [Pi.add_apply, hyC] using hy
  have hsub := dist_hadamardResolvent_sq_sub_le hφC hconvC hlscC hk x hy'
  rw [← hadamardResolventOn_def C φ k x] at hsub; simpa [Pi.add_apply, hzC, hyC] using hsub

/-- Firm-type metric contraction of `hadamardResolventOn C φ k` toward `p ∈ minimizersOn C φ`. -/
theorem dist_hadamardResolventOn_sq_le_sub (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) (k : ℝ) (x : X) {p : X}
    (hp : p ∈ minimizersOn C φ) :
    dist (hadamardResolventOn C φ k x) x ^ 2 ≤
      dist x p ^ 2 - dist (hadamardResolventOn C φ k x) p ^ 2 := by
  obtain ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  rw [← minimizersOn_univ_add_indicatorEnergy hφ.ne_bot] at hp
  exact dist_hadamardResolvent_sq_le_sub hφC hconvC hlscC k x hp

/-- Geodesic resolvent identity for `hadamardResolventOn` across step sizes `0 < η < k`. -/
theorem hadamardResolventOn_resolvent_identity (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k η : ℝ} (hη : 0 < η)
    (hηk : η < k) (x : X) :
    hadamardResolventOn C φ k x =
      hadamardResolventOn C φ η (catZeroGeodesic (hadamardResolventOn C φ k x) x (η / k)) :=
  let ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  hadamardResolvent_resolvent_identity hφC hconvC hlscC hη hηk x

/-- Symmetric geodesic resolvent identity for `hadamardResolventOn` (`0 < η < k`). -/
theorem hadamardResolventOn_resolvent_identity_symm (hCcl : IsClosed C)
    (hCconv : Metric.IsGeodesicallyConvex C) (hφ : IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k η : ℝ} (hη : 0 < η)
    (hηk : η < k) (x : X) :
    hadamardResolventOn C φ k x =
      hadamardResolventOn C φ η
        (catZeroGeodesic x (hadamardResolventOn C φ k x) ((k - η) / k)) :=
  let ⟨hφC, hconvC, hlscC⟩ := constrained_bundle hCcl hCconv hφ hdom hconv hlsc
  hadamardResolvent_resolvent_identity_symm hφC hconvC hlscC hη hηk x
end ConstrainedAPI

/-- Explicit closed-form benchmark on `ℝ`: for `k > 0`, the Hadamard resolvent of the quadratic
energy `y ↦ y² / 2` evaluates to `x / (1 + k)`. -/
@[simp, grind =]
theorem hadamardResolvent_half_sq_real {k : ℝ} (hk : 0 < k) (x : ℝ) :
    hadamardResolvent (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) k x = x / (1 + k) := by
  have hfun : (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) =
      (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by ext y; simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have hset := moreauYosidaResolvent_half_norm_sq k.toNNReal x
  have hne : (moreauYosidaResolvent (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
      k.toNNReal x).Nonempty := by rw [hset]; exact singleton_nonempty _
  have hmem : hadamardResolvent (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) k x ∈
      moreauYosidaResolvent (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) k.toNNReal x := by
    rw [hadamardResolvent_def]; simp only [hk, hne, and_self, ↓reduceDIte]
    exact (⟨hk, hne⟩ : 0 < k ∧ (moreauYosidaResolvent _ k.toNNReal x).Nonempty).2.some_mem
  rw [hset, mem_singleton_iff, Real.coe_toNNReal k hk.le, smul_eq_mul, inv_mul_eq_div] at hmem
  exact hmem
end HadamardResolventOn

end Metric

end

end
