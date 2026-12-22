module

public import PaperLib.Algebra.QuantumGroup.XXXQKZSubchain
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Algebra.QuantumGroup.XXXQKZLatticeShift
import PaperLib.Algebra.QuantumGroup.XXXMonodromyTrace
import TauCeti.Analysis.Calculus.FDeriv.Multiset
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Logic.Equiv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analyticity and Uniform Majorants for Rational XXX qKZ Series

Uniform non-resonant ball estimates, summable majorants, termwise holomorphy, and analyticity of
`offShellBetheQKZ` on `QuantumInformation.QubitSpace N` with respect to the inhomogeneity
parameters $w \in \mathbb{C}^N$, together with a two-sided integer-series majorant criterion.

## Formalization notes

None.

## References

* Parameshwar R. Pasnoori, *Quantum Knizhnik-Zamolodchikov Equations and Integrability of
  Quantum Field Theories with Time-dependent Interaction Strength*, arXiv:2510.14764 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace XXXSpinChain

open QuantumInformation
open scoped BigOperators Topology

/-- A non-negative function `g : ℤ → ℝ` whose non-negative and negative partial sums are uniformly
bounded above by `C₁` and `C₂` is summable over `ℤ` with `∑' n : ℤ, g n ≤ C₁ + C₂`. -/
theorem tsum_int_nonneg_le_of_sum_range_le (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n) {C₁ C₂ : ℝ}
    (h1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, g k ≤ C₁)
    (h2 : ∀ m : ℕ, ∑ k ∈ Finset.range m, g (Int.negSucc k) ≤ C₂) :
    Summable g ∧ ∑' n : ℤ, g n ≤ C₁ + C₂ := by
  have hp : Summable (fun k : ℕ ↦ g k) := summable_of_sum_range_le (fun k ↦ hg0 k) h1
  have hn : Summable (fun k : ℕ ↦ g (Int.negSucc k)) :=
    summable_of_sum_range_le (fun k ↦ hg0 _) h2
  have hp' : Summable ((g ∘ Equiv.intEquivNatSumNat.symm) ∘ Sum.inl) := hp.congr fun _ ↦ rfl
  have hn' : Summable ((g ∘ Equiv.intEquivNatSumNat.symm) ∘ Sum.inr) := hn.congr fun _ ↦ rfl
  have hs_sum : Summable (g ∘ Equiv.intEquivNatSumNat.symm) := Summable.sum _ hp' hn'
  refine ⟨(Equiv.summable_iff Equiv.intEquivNatSumNat.symm).mp hs_sum, ?_⟩
  rw [← Equiv.tsum_eq Equiv.intEquivNatSumNat.symm g]
  change ∑' s : ℕ ⊕ ℕ, (g ∘ Equiv.intEquivNatSumNat.symm) s ≤ C₁ + C₂
  rw [Summable.tsum_sum hp' hn']
  change (∑' n : ℕ, g n) + ∑' n : ℕ, g (Int.negSucc n) ≤ C₁ + C₂
  have htp := Real.tsum_le_of_sum_range_le (fun k ↦ hg0 k) h1
  have htn := Real.tsum_le_of_sum_range_le (fun k ↦ hg0 _) h2
  linarith

/-- Existence of a positive radius `ρ` and uniform bound `B ≥ 2` around `w₀` avoiding all integer
and shifted-integer lattice singularities `z + n = 0` and `z - c + n = 0` for
`z ∈ Metric.closedBall (w₀ i - uTilde β) ρ`. -/
theorem exists_nonresonant_ball_radius {N M : ℕ} (w₀ : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w₀ i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w₀ i - uTilde β - c + n ≠ 0) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 2 ≤ B ∧
      ∀ (i : Fin N) (β : Fin M), ∀ z ∈ Metric.closedBall (w₀ i - uTilde β) ρ, ∀ n : ℤ,
        z + n ≠ 0 ∧ z - c + n ≠ 0 ∧ (1 + |(n : ℝ)|) / ‖z - c + n‖ ≤ B := by
  choose B₁ hB₁2 hB₁ using fun (i : Fin N) (β : Fin M) ↦
    exists_bound_one_add_abs_div_norm (w₀ i - uTilde β) (hwu i β)
  choose B₂ hB₂2 hB₂ using fun (i : Fin N) (β : Fin M) ↦
    exists_bound_one_add_abs_div_norm (w₀ i - uTilde β - c) (hwuc i β)
  let Bmax : ℝ := 2 + ∑ i : Fin N, ∑ β : Fin M, (B₁ i β + B₂ i β)
  have hB12 : ∀ i β, 0 ≤ B₁ i β := fun i β ↦ by linarith [hB₁2 i β]
  have hB22 : ∀ i β, 0 ≤ B₂ i β := fun i β ↦ by linarith [hB₂2 i β]
  have hBmax_ge : 2 ≤ Bmax := by
    have hs : 0 ≤ ∑ i : Fin N, ∑ β : Fin M, (B₁ i β + B₂ i β) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun β _ ↦ add_nonneg (hB12 i β) (hB22 i β)
    linarith
  let ρ : ℝ := 1 / (2 * Bmax)
  have hρ : 0 < ρ := by positivity
  have hB₁_le : ∀ i β, B₁ i β ≤ Bmax := fun i β ↦ by
    have h1 : B₁ i β ≤ B₁ i β + B₂ i β := le_add_of_nonneg_right (hB22 i β)
    have h2 : B₁ i β + B₂ i β ≤ ∑ γ : Fin M, (B₁ i γ + B₂ i γ) :=
      Finset.single_le_sum (fun γ _ ↦ add_nonneg (hB12 i γ) (hB22 i γ)) (Finset.mem_univ β)
    have h3 : ∑ γ : Fin M, (B₁ i γ + B₂ i γ) ≤ ∑ k : Fin N, ∑ γ : Fin M, (B₁ k γ + B₂ k γ) :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun γ _ ↦
        add_nonneg (hB12 k γ) (hB22 k γ)) (Finset.mem_univ i)
    linarith
  have hB₂_le : ∀ i β, B₂ i β ≤ Bmax := fun i β ↦ by
    have h1 : B₂ i β ≤ B₁ i β + B₂ i β := le_add_of_nonneg_left (hB12 i β)
    have h2 : B₁ i β + B₂ i β ≤ ∑ γ : Fin M, (B₁ i γ + B₂ i γ) :=
      Finset.single_le_sum (fun γ _ ↦ add_nonneg (hB12 i γ) (hB22 i γ)) (Finset.mem_univ β)
    have h3 : ∑ γ : Fin M, (B₁ i γ + B₂ i γ) ≤ ∑ k : Fin N, ∑ γ : Fin M, (B₁ k γ + B₂ k γ) :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun γ _ ↦
        add_nonneg (hB12 k γ) (hB22 k γ)) (Finset.mem_univ i)
    linarith
  refine ⟨ρ, 2 * Bmax, hρ, by linarith, fun i β z hz n ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 := (uniform_norm_add_int_bound (hwu i β) (hB₁2 i β) (hB₁ i β)
    (le_trans le_rfl (div_le_div_of_nonneg_left zero_le_one (by linarith [hB₁2 i β])
      (mul_le_mul_of_nonneg_left (hB₁_le i β) zero_le_two))) hz n).1
  have hz' : ‖(z - c) - (w₀ i - uTilde β - c)‖ ≤ ρ := by
    simpa only [show (z - c) - (w₀ i - uTilde β - c) = z - (w₀ i - uTilde β) by ring] using hz
  have h2 := uniform_norm_add_int_bound (hwuc i β) (hB₂2 i β) (hB₂ i β)
    (le_trans le_rfl (div_le_div_of_nonneg_left zero_le_one (by linarith [hB₂2 i β])
      (mul_le_mul_of_nonneg_left (hB₂_le i β) zero_le_two))) hz' n
  exact ⟨h1, h2.1, h2.2.trans (mul_le_mul_of_nonneg_left (hB₂_le i β) zero_le_two)⟩

/-- Uniform summable majorant for `offShellBetheTerm w uTilde c` over the closed ball
`Metric.closedBall w₀ ρ` when all lattice parameters on that ball avoid poles with uniform
denominator bound `B`. -/
theorem exists_uniform_offShellBetheTerm_bound {N M : ℕ} (w₀ : Fin N → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0)
    {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hball : ∀ (i : Fin N) (β : Fin M), ∀ z ∈ Metric.closedBall (w₀ i - uTilde β) ρ, ∀ n : ℤ,
      z + n ≠ 0 ∧ z - c + n ≠ 0 ∧ (1 + |(n : ℝ)|) / ‖z - c + n‖ ≤ B) :
    ∃ uMaj : (Fin M → ℤ) → ℝ, Summable uMaj ∧
      ∀ (l : Fin M → ℤ), ∀ w ∈ Metric.closedBall w₀ ρ,
        ‖offShellBetheTerm w uTilde c l‖ ≤ uMaj l := by
  choose Cg hCg_pos hCg_bd using fun i β ↦
    exists_uniform_gammaShiftRatio_bound (w₀ i - uTilde β) c hc ρ hρ
      (fun z hz n ↦ (hball i β z hz n).1) (fun z hz n ↦ (hball i β z hz n).2.1)
  have hD_ex : ∀ i j : Fin M, ∃ D : ℝ, 0 < D ∧ (i < j → ∀ n : ℤ,
      ‖Complex.qkzKernel (uTilde i - uTilde j + n) c‖ ≤ D * (1 + |(n : ℝ)|) ^ (-2 * c.re)) :=
    fun i j ↦ by
      by_cases hij : i < j
      · obtain ⟨D, hD, hb⟩ := Complex.norm_qkzKernel_add_int_le (huuc1 i j hij) (huuc2 i j hij)
        exact ⟨D, hD, fun _ ↦ hb⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hij⟩
  choose D hD_pos hD_bd using hD_ex
  let B₀ : ℝ := (N : ℝ) * (‖c‖ * B) * (2 * (1 + ‖c‖ * B)) ^ N
  have hB₀_nn : 0 ≤ B₀ := by positivity
  let C₀ : ℝ := ((∏ i : Fin N, ∏ β : Fin M, Cg i β) *
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j)) * B₀ ^ M * ‖(refVacuum : QubitSpace N)‖
  let uMaj : (Fin M → ℤ) → ℝ := fun l ↦
    C₀ * (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 + (N : ℝ) * c.re)) *
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re))
  have hball_sub : ∀ {w : Fin N → ℂ}, w ∈ Metric.closedBall w₀ ρ → ∀ i : Fin N,
      ‖w i - w₀ i‖ ≤ ρ := fun {w} hw i ↦ by
    have h1 : ‖w i - w₀ i‖ ≤ ‖w - w₀‖ := norm_le_pi_norm (w - w₀) i
    exact h1.trans (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw)
  have hterm_bd : ∀ l : Fin M → ℤ, ∀ w ∈ Metric.closedBall w₀ ρ,
      ‖offShellBetheTerm w uTilde c l‖ ≤ uMaj l := fun l w hw_cl ↦ by
    have hzk : ∀ (k : Fin N) (β : Fin M), w k - uTilde β ∈ Metric.closedBall (w₀ k - uTilde β) ρ :=
      fun k β ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show w k - uTilde β - (w₀ k - uTilde β) = w k - w₀ k by ring]
        exact hball_sub hw_cl k
    have hw_uc : ∀ (k : Fin N) (β : Fin M) (n : ℤ), w k - uTilde β - c + n ≠ 0 ∧
        (1 + |(n : ℝ)|) / ‖w k - uTilde β - c + n‖ ≤ B :=
      fun k β n ↦ (hball k β (w k - uTilde β) (hzk k β) n).2
    have hsc_bd := offShellBetheScalar_bound_of_bounds w uTilde c Cg
      (fun i β ↦ (hCg_pos i β).le)
      (fun i β n ↦ hCg_bd i β (w i - uTilde β) (hzk i β) n) D hD_bd l
    have hab_list : ∀ (bs : List (Fin M)) (φ : QubitSpace N),
        ‖(bs.foldl (fun T β ↦ T * abaB w (uTilde β - (l β : ℂ)) c) 1) φ‖ ≤
          B₀ ^ bs.length * (∏ i ∈ bs.toFinset, (1 + |(l i : ℝ)|) ^ (-1 : ℝ)) * ‖φ‖ := by
      intro bs
      induction bs using List.reverseRecOn with
      | nil => intro φ; simp
      | append_singleton bs β ih =>
        intro φ
        have h_op := norm_abaB_le_of_uniform_bound w (uTilde β) c B hB.le (hw_uc · β) (l β)
        have hφ := (LinearMap.toContinuousLinearMap (abaB w (uTilde β - (l β : ℂ)) c)).le_opNorm φ
        simp only [LinearMap.coe_toContinuousLinearMap'] at hφ
        have h1 := (ih (abaB w (uTilde β - (l β : ℂ)) c φ)).trans
          (mul_le_mul_of_nonneg_left hφ (by positivity))
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Module.End.mul_eq_comp,
          LinearMap.comp_apply, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.union_singleton, List.length_append, List.length_singleton,
          pow_succ]
        by_cases hmem : β ∈ bs
        · have h2 : ‖LinearMap.toContinuousLinearMap (abaB w (uTilde β - (l β : ℂ)) c)‖ ≤ B₀ :=
            h_op.trans (div_le_self hB₀_nn (le_add_of_nonneg_right (abs_nonneg _)))
          rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem)]
          calc _ ≤ (B₀ ^ bs.length * ∏ i ∈ bs.toFinset, (1 + |(l i : ℝ)|) ^ (-1 : ℝ)) *
                  (‖LinearMap.toContinuousLinearMap (abaB w (uTilde β - (l β : ℂ)) c)‖ *
                    ‖φ‖) := h1
            _ ≤ (B₀ ^ bs.length * ∏ i ∈ bs.toFinset, (1 + |(l i : ℝ)|) ^ (-1 : ℝ)) *
                  (B₀ * ‖φ‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                  (by positivity)
            _ = _ := by ring
        · rw [Finset.prod_insert (List.mem_toFinset.not.mpr hmem)]
          calc _ ≤ (B₀ ^ bs.length * ∏ i ∈ bs.toFinset, (1 + |(l i : ℝ)|) ^ (-1 : ℝ)) *
                  (‖LinearMap.toContinuousLinearMap (abaB w (uTilde β - (l β : ℂ)) c)‖ *
                    ‖φ‖) := h1
            _ ≤ (B₀ ^ bs.length * ∏ i ∈ bs.toFinset, (1 + |(l i : ℝ)|) ^ (-1 : ℝ)) *
                  ((B₀ / (1 + |(l β : ℝ)|)) * ‖φ‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_op (norm_nonneg _))
                  (by positivity)
            _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg_one]; ring
    have haba_bd : ‖abaBProd w (fun β ↦ uTilde β - (l β : ℂ)) c refVacuum‖ ≤
        B₀ ^ M * (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 : ℝ)) *
          ‖(refVacuum : QubitSpace N)‖ := by
      simpa only [abaBProd_def, List.length_finRange, List.toFinset_finRange] using
        hab_list (List.finRange M) refVacuum
    rw [offShellBetheTerm_def, norm_smul]
    have htot := mul_le_mul hsc_bd haba_bd (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        (hCg_pos _ _).le) (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        (hD_pos _ _).le)) (Finset.prod_nonneg fun _ _ ↦ by positivity))
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity))
    exact htot.trans_eq (by dsimp [uMaj, C₀]; rw [← qkzLattice_merge_rpow N c l]; ring)
  have huMaj_sum : Summable uMaj := by
    have hnn : ∀ l : Fin M → ℤ, 0 ≤ uMaj l := fun l ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hCg_pos _ _).le)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hD_pos _ _).le))
        (pow_nonneg hB₀_nn _)) (norm_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ by positivity))
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    have h := Complex.summable_norm_qkzLattice_of_bound hc hNM C₀ uMaj
      fun l ↦ (Real.norm_of_nonneg (hnn l)).le
    exact h.congr fun l ↦ Real.norm_of_nonneg (hnn l)
  exact ⟨uMaj, huMaj_sum, hterm_bd⟩

/-- Termwise complex differentiability of `w' ↦ offShellBetheTerm w' uTilde c l` at every point
`w ∈ Metric.ball w₀ ρ` avoiding all integer and shifted-integer lattice singularities. -/
theorem differentiableAt_offShellBetheTerm {N M : ℕ} (w₀ : Fin N → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) {ρ : ℝ}
    (hball : ∀ (i : Fin N) (β : Fin M), ∀ z ∈ Metric.closedBall (w₀ i - uTilde β) ρ, ∀ n : ℤ,
      z + n ≠ 0 ∧ z - c + n ≠ 0)
    (l : Fin M → ℤ) {w : Fin N → ℂ} (hw : w ∈ Metric.ball w₀ ρ) :
    DifferentiableAt ℂ (fun w' ↦ offShellBetheTerm w' uTilde c l) w := by
  have hw_cl : w ∈ Metric.closedBall w₀ ρ := Metric.ball_subset_closedBall hw
  have hzk : ∀ (i : Fin N) (β : Fin M), w i - uTilde β ∈ Metric.closedBall (w₀ i - uTilde β) ρ :=
    fun i β ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show w i - uTilde β - (w₀ i - uTilde β) = w i - w₀ i by ring]
      exact (norm_le_pi_norm (w - w₀) i).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw_cl)
  have hgam_diff : ∀ (i : Fin N) (β : Fin M), DifferentiableAt ℂ
      (fun w' : Fin N → ℂ ↦ Complex.gammaShiftRatio (w' i - (uTilde β - (l β : ℂ))) c) w :=
    fun i β ↦ by
      have h1 : ∀ m : ℕ, w i - (uTilde β - (l β : ℂ)) ≠ -(m : ℂ) := fun m h ↦
        (hball i β (w i - uTilde β) (hzk i β) (l β + m)).1
          (by push_cast; linear_combination h)
      have h2 : ∀ m : ℕ, w i - (uTilde β - (l β : ℂ)) - c ≠ -(m : ℂ) := fun m h ↦
        (hball i β (w i - uTilde β) (hzk i β) (l β + m)).2
          (by push_cast; linear_combination h)
      have hdiv : DifferentiableAt ℂ
          (fun z : ℂ ↦ Complex.Gamma z / Complex.Gamma (z - c)) (w i - (uTilde β - (l β : ℂ))) :=
        (Complex.differentiableAt_Gamma _ h1).div
          ((Complex.differentiableAt_Gamma _ h2).comp (w i - (uTilde β - (l β : ℂ)))
            ((differentiableAt_id : DifferentiableAt ℂ id _).sub_const c))
          (Complex.Gamma_ne_zero h2)
      have hcoord : DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦ w' i - (uTilde β - (l β : ℂ))) w :=
        (differentiableAt_apply i w).sub_const _
      have hcomp := hdiv.comp w hcoord
      have heq_g : (fun w' : Fin N → ℂ ↦
            Complex.gammaShiftRatio (w' i - (uTilde β - (l β : ℂ))) c) =
          (fun z : ℂ ↦ Complex.Gamma z / Complex.Gamma (z - c)) ∘
            fun w' ↦ w' i - (uTilde β - (l β : ℂ)) := by
        funext w'; exact Complex.gammaShiftRatio_def _ c
      rw [heq_g]; convert hcomp
  have hprod_fin : ∀ (s : Finset (Fin N × Fin M)),
      DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦ ∏ p ∈ s,
        Complex.gammaShiftRatio (w' p.1 - (uTilde p.2 - (l p.2 : ℂ))) c) w := fun s ↦ by
    simpa only [Finset.prod_eq_multiset_prod] using
      DifferentiableAt.fun_multisetProd (m := s.val)
        (f := fun (p : Fin N × Fin M) (w' : Fin N → ℂ) ↦
          Complex.gammaShiftRatio (w' p.1 - (uTilde p.2 - (l p.2 : ℂ))) c)
        fun p _ ↦ hgam_diff p.1 p.2
  have hsc_diff : DifferentiableAt ℂ
      (fun w' : Fin N → ℂ ↦ offShellBetheScalar w' (fun β ↦ uTilde β - (l β : ℂ)) c) w := by
    have heq : (fun w' : Fin N → ℂ ↦ offShellBetheScalar w' (fun β ↦ uTilde β - (l β : ℂ)) c) =
        fun w' ↦ (∏ p : Fin N × Fin M,
          Complex.gammaShiftRatio (w' p.1 - (uTilde p.2 - (l p.2 : ℂ))) c) *
          ∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
            Complex.qkzKernel ((uTilde i - (l i : ℂ)) - (uTilde j - (l j : ℂ))) c := by
      ext w'; rw [offShellBetheScalar_def, Fintype.prod_prod_type]
    rw [heq]; exact (hprod_fin Finset.univ).mul_const _
  have haba_op_diff : ∀ β : Fin M, DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦
      LinearMap.toContinuousLinearMap (abaB w' (uTilde β - (l β : ℂ)) c)) w := fun β ↦ by
    simp_rw [abaB_def, ← subMono_finRange]
    refine differentiableAt_subMono (uTilde β - (l β : ℂ)) c (List.finRange N) 0 1 fun k _ ↦ ?_
    have h := (hball k β (w k - uTilde β) (hzk k β) (l β)).2
    exact fun e ↦ h (by linear_combination e)
  have haba_fold_diff : ∀ bs : List (Fin M), DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦
      LinearMap.toContinuousLinearMap
        (bs.foldl (fun T β ↦ T * abaB w' (uTilde β - (l β : ℂ)) c) 1)) w := fun bs ↦ by
    induction bs using List.reverseRecOn with
    | nil => simp only [List.foldl_nil]; exact differentiableAt_const _
    | append_singleton bs β ih =>
      have heq : (fun w' : Fin N → ℂ ↦ LinearMap.toContinuousLinearMap
            ((bs ++ [β]).foldl (fun T γ ↦ T * abaB w' (uTilde γ - (l γ : ℂ)) c) 1)) =
          (fun w' ↦ LinearMap.toContinuousLinearMap
            (bs.foldl (fun T γ ↦ T * abaB w' (uTilde γ - (l γ : ℂ)) c) 1)) *
          fun w' ↦ LinearMap.toContinuousLinearMap (abaB w' (uTilde β - (l β : ℂ)) c) := by
        ext1 w'; ext1 ψ
        simp [List.foldl_append, Module.End.mul_eq_comp, LinearMap.toContinuousLinearMap_comp]
      rw [heq]; exact ih.mul (haba_op_diff β)
  have haba_vec_diff : DifferentiableAt ℂ (fun w' : Fin N → ℂ ↦
      abaBProd w' (fun β ↦ uTilde β - (l β : ℂ)) c refVacuum) w := by
    simpa only [abaBProd_def, LinearMap.coe_toContinuousLinearMap'] using
      (haba_fold_diff (List.finRange M)).clm_apply (differentiableAt_const refVacuum)
  have hsm := hsc_diff.smul haba_vec_diff
  have heq_term : (fun w' : Fin N → ℂ ↦ offShellBetheTerm w' uTilde c l) =
      (fun w' : Fin N → ℂ ↦ offShellBetheScalar w' (fun β ↦ uTilde β - (l β : ℂ)) c) •
        fun w' : Fin N → ℂ ↦ abaBProd w' (fun β ↦ uTilde β - (l β : ℂ)) c refVacuum := by
    funext w'; exact offShellBetheTerm_def w' uTilde c l
  rw [heq_term]; convert hsm

/-- Complex differentiability of `w ↦ offShellBetheQKZ w uTilde c` on any non-resonant open ball
`Metric.ball w₀ ρ` satisfying uniform denominator bounds on `Metric.closedBall w₀ ρ`. -/
theorem differentiableOn_offShellBetheQKZ_ball {N M : ℕ} (w₀ : Fin N → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0)
    {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hball : ∀ (i : Fin N) (β : Fin M), ∀ z ∈ Metric.closedBall (w₀ i - uTilde β) ρ, ∀ n : ℤ,
      z + n ≠ 0 ∧ z - c + n ≠ 0 ∧ (1 + |(n : ℝ)|) / ‖z - c + n‖ ≤ B) :
    DifferentiableOn ℂ (fun w ↦ offShellBetheQKZ w uTilde c) (Metric.ball w₀ ρ) := by
  obtain ⟨uMaj, huMaj_sum, hterm_bd⟩ :=
    exists_uniform_offShellBetheTerm_bound w₀ uTilde c hc hNM huuc1 huuc2 hρ hB hball
  have hunif : TendstoUniformlyOn
      (fun t : Finset (Fin M → ℤ) ↦ fun w ↦ ∑ l ∈ t, offShellBetheTerm w uTilde c l)
      (fun w ↦ offShellBetheQKZ w uTilde c) Filter.atTop (Metric.ball w₀ ρ) := by
    simpa only [offShellBetheQKZ_def] using
      tendstoUniformlyOn_tsum huMaj_sum
        (fun l w hw ↦ hterm_bd l w (Metric.ball_subset_closedBall hw))
  have hdiff_fin : ∀ t : Finset (Fin M → ℤ), DifferentiableOn ℂ
      (fun w ↦ ∑ l ∈ t, offShellBetheTerm w uTilde c l) (Metric.ball w₀ ρ) := fun t w hw ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact differentiableWithinAt_const _
    | insert l t hl ih =>
      simp only [Finset.sum_insert hl]
      have hterm := differentiableAt_offShellBetheTerm w₀ uTilde c
        (fun i β z hz n ↦ ⟨(hball i β z hz n).1, (hball i β z hz n).2.1⟩) l hw
      exact hterm.differentiableWithinAt.add ih
  exact hunif.differentiableOn (Filter.Eventually.of_forall hdiff_fin) Metric.isOpen_ball

end XXXSpinChain

end
