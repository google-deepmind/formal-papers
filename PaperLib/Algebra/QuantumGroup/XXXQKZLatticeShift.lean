module

public import PaperLib.Algebra.QuantumGroup.XXXQKZSubchain

import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Order.Compact

/-!
# Lattice Summability, Cyclic Scalar Identities, and Uniform Bounds for Rational XXX qKZ

Reusable lattice summability bounds, difference-equation scalar shift identities, and uniform
analytic estimates on closed balls for the rational XXX quantum Knizhnik--Zamolodchikov state.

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

/-- Linear lower bound `(1 + |n|) / ‖z + n‖ ≤ B` for `z ∉ ℤ`. -/
lemma exists_bound_one_add_abs_div_norm (z : ℂ) (hz : ∀ n : ℤ, z + n ≠ 0) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ n : ℤ, (1 + |(n : ℝ)|) / ‖z + n‖ ≤ B := by
  let K : ℤ := Int.ceil (2 * ‖z‖ + 1)
  let s : Finset ℤ := Finset.Icc (-K) K
  have hK0 : 0 ≤ K := Int.ceil_nonneg (by positivity)
  refine ⟨max 2 (s.sup' ⟨0, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hK0, hK0⟩⟩
    fun m ↦ (1 + |(m : ℝ)|) / ‖z + m‖), le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : n ∈ s
  · exact le_trans (Finset.le_sup' (fun m : ℤ ↦ (1 + |(m : ℝ)|) / ‖z + m‖) hn) (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    simp only [s, Finset.mem_Icc, not_and, not_le] at hn
    have hK : 2 * ‖z‖ + 1 ≤ |(n : ℝ)| := (Int.le_ceil _).trans <| by
      by_cases hn0 : -K ≤ n
      · exact le_trans (by exact_mod_cast (hn hn0).le) (le_abs_self _)
      · exact le_trans (by exact_mod_cast (show K < -n by omega).le) (neg_le_abs _)
    have htri : ‖(n : ℂ)‖ - ‖z‖ ≤ ‖z + n‖ := by simpa using norm_sub_le (z + n) z
    rw [Complex.norm_intCast] at htri
    rw [div_le_iff₀ (norm_pos_iff.mpr (hz n))]; linarith

/-- Uniform lower bound and nonvanishing of `z + n` on a closed ball `‖z - z₀‖ ≤ ρ`. -/
lemma uniform_norm_add_int_bound {z₀ : ℂ} (hz₀ : ∀ n : ℤ, z₀ + n ≠ 0) {B ρ : ℝ}
    (hB2 : 2 ≤ B) (hB : ∀ n : ℤ, (1 + |(n : ℝ)|) / ‖z₀ + n‖ ≤ B)
    (hBρ : ρ ≤ 1 / (2 * B)) {z : ℂ} (hz : ‖z - z₀‖ ≤ ρ) (n : ℤ) :
    z + n ≠ 0 ∧ (1 + |(n : ℝ)|) / ‖z + n‖ ≤ 2 * B := by
  have hB0 : 0 < B := by linarith
  have hn1 : (1 : ℝ) ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  have hlow : (1 + |(n : ℝ)|) / B ≤ ‖z₀ + n‖ := (div_le_iff₀ hB0).mpr
    (by simpa [mul_comm] using (div_le_iff₀ (norm_pos_iff.mpr (hz₀ n))).mp (hB n))
  have htri : ‖z₀ + n‖ - ‖z - z₀‖ ≤ ‖z + n‖ := by
    have h1 := norm_add_le (z + n) (z₀ - z)
    rw [show (z + n) + (z₀ - z) = z₀ + n by ring, norm_sub_rev] at h1; linarith
  have hρ1 : ρ ≤ (1 + |(n : ℝ)|) / (2 * B) :=
    hBρ.trans (div_le_div_of_nonneg_right hn1 (by positivity))
  have hhalf : (1 + |(n : ℝ)|) / B - (1 + |(n : ℝ)|) / (2 * B) = (1 + |(n : ℝ)|) / (2 * B) := by
    ring
  have hzn : (1 + |(n : ℝ)|) / (2 * B) ≤ ‖z + n‖ := by linarith
  have hpos : 0 < ‖z + n‖ := lt_of_lt_of_le (by positivity) hzn
  exact ⟨norm_pos_iff.mp hpos, (div_le_iff₀ hpos).mpr (by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp hzn; linarith)⟩

/-- Lattice shifts of `uTilde` remain injective when pairwise differences avoid `ℤ`. -/
lemma lattice_inj_of_ne_int {M : ℕ} (uTilde : Fin M → ℂ)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0) (l : Fin M → ℤ) :
    Function.Injective (fun β ↦ uTilde β - (l β : ℂ)) := fun β γ h ↦ by
  by_contra hne; exact huu_nz β γ hne (l β - l γ) (by push_cast; linear_combination -h)

/-- Lattice shifts of `uTilde` avoid pairwise resonance difference `c`. -/
lemma lattice_sub_ne_c {M : ℕ} (uTilde : Fin M → ℂ) (c : ℂ)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (l : Fin M → ℤ) {β γ : Fin M} (hne : β ≠ γ) :
    (uTilde γ - (l γ : ℂ)) - (uTilde β - (l β : ℂ)) ≠ c := fun h ↦
  huuc β γ hne (l β - l γ) (by push_cast; linear_combination h)

/-- Lattice shifts of `uTilde` avoid inhomogeneity resonance `w i - u_β = c`. -/
lemma lattice_w_sub_ne_c {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (l : Fin M → ℤ) (i : Fin N) (β : Fin M) :
    w i - (uTilde β - (l β : ℂ)) ≠ c := fun h ↦
  hwuc i β (l β) (by linear_combination h)

/-- Combine `1 + |l_β|` powers from scalar prefactor and `abaB` operator bounds. -/
lemma qkzLattice_merge_rpow {M : ℕ} (N : ℕ) (c : ℂ) (l : Fin M → ℤ) :
    (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
        (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 : ℝ)) =
      ∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 + (N : ℝ) * c.re) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun β _ ↦ by rw [← Real.rpow_add (by positivity)]; ring_nf

/-- Lattice bound on `offShellBetheScalar` from factorwise gamma and kernel bounds. -/
lemma offShellBetheScalar_bound_of_bounds {N M : ℕ} (w : Fin N → ℂ)
    (uTilde : Fin M → ℂ) (c : ℂ) (Cg : Fin N → Fin M → ℝ) (hCg_nn : ∀ i β, 0 ≤ Cg i β)
    (hCg : ∀ i β (n : ℤ), ‖Complex.gammaShiftRatio (w i - uTilde β + n) c‖ ≤
      Cg i β * (1 + |(n : ℝ)|) ^ c.re)
    (D : Fin M → Fin M → ℝ)
    (hD : ∀ i j, i < j → ∀ n : ℤ,
      ‖Complex.qkzKernel (uTilde i - uTilde j + n) c‖ ≤ D i j * (1 + |(n : ℝ)|) ^ (-2 * c.re))
    (l : Fin M → ℤ) :
    ‖offShellBetheScalar w (fun β ↦ uTilde β - (l β : ℂ)) c‖ ≤
      ((∏ i : Fin N, ∏ β : Fin M, Cg i β) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j)) *
        (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := by
  rw [offShellBetheScalar_def, norm_mul, norm_prod, norm_prod]; simp_rw [norm_prod]
  have h1 : (∏ i : Fin N, ∏ β : Fin M,
      ‖Complex.gammaShiftRatio (w i - (uTilde β - (l β : ℂ))) c‖) ≤
      (∏ i : Fin N, ∏ β : Fin M, Cg i β) *
        (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) := by
    calc _ ≤ ∏ i : Fin N, ∏ β : Fin M, Cg i β * (1 + |(l β : ℝ)|) ^ c.re := by
          gcongr with i _ β _
          rw [show w i - (uTilde β - (l β : ℂ)) = w i - uTilde β + (l β : ℤ) by ring]
          exact hCg i β (l β)
      _ = (∏ i : Fin N, ∏ β : Fin M, Cg i β) *
            (∏ i : Fin N, ∏ β : Fin M, (1 + |(l β : ℝ)|) ^ c.re) := by
              simp_rw [Finset.prod_mul_distrib]
      _ = _ := by
          congr 1; rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun β _ ↦ by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h2 : (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
      ‖Complex.qkzKernel ((uTilde i - (l i : ℂ)) - (uTilde j - (l j : ℂ))) c‖) ≤
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := by
    calc _ ≤ ∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          D i j * (1 + |((l j - l i : ℤ) : ℝ)|) ^ (-2 * c.re) := by
          gcongr with i _ j hj
          rw [show (uTilde i - (l i : ℂ)) - (uTilde j - (l j : ℂ)) =
            uTilde i - uTilde j + ((l j - l i : ℤ) : ℂ) by push_cast; ring]
          exact hD i j (Finset.mem_Ioi.mp hj) (l j - l i)
      _ = _ := by
          simp_rw [Finset.prod_mul_distrib]; congr 1
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          rw [show ((l j - l i : ℤ) : ℝ) = -((l i - l j : ℤ) : ℝ) by push_cast; ring, abs_neg]
  have h3 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    norm_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      hCg_nn _ _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  exact h3.trans_eq (by ring)

private lemma exists_offShellBetheScalar_bound_aux {N M : ℕ} (w : Fin N → ℂ)
    (uTilde : Fin M → ℂ) (c : ℂ)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : Fin M → ℤ,
      ‖offShellBetheScalar w (fun β ↦ uTilde β - (l β : ℂ)) c‖ ≤
        C * (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
          (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
            (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := by
  choose Cg hCg_pos hCg_bd using fun i β ↦ Complex.norm_gammaShiftRatio_add_int_le
    (hwu i β) (hwuc i β)
  have hD_ex : ∀ i j : Fin M, ∃ D : ℝ, 0 < D ∧ (i < j → ∀ n : ℤ,
      ‖Complex.qkzKernel (uTilde i - uTilde j + n) c‖ ≤ D * (1 + |(n : ℝ)|) ^ (-2 * c.re)) :=
    fun i j ↦ by
      by_cases hij : i < j
      · obtain ⟨D, hD, hb⟩ := Complex.norm_qkzKernel_add_int_le (huuc1 i j hij) (huuc2 i j hij)
        exact ⟨D, hD, fun _ ↦ hb⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hij⟩
  choose D hD_pos hD_bd using hD_ex
  exact ⟨(∏ i : Fin N, ∏ β : Fin M, Cg i β) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j),
    mul_pos (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ hCg_pos _ _)
      (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ hD_pos _ _),
    offShellBetheScalar_bound_of_bounds w uTilde c Cg (fun i β ↦ (hCg_pos i β).le) hCg_bd
      D hD_bd⟩

/-- Summability of the tail subchain term (`T0`) in the cyclic shift decomposition. -/
lemma summable_tail_zero_term {N M : ℕ} (w : Fin (N + 1) → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hc : c.re < 0) (hNM : 2 * (M - 1) < N + 1)
    (hwu : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    Summable (fun l : Fin M → ℤ ↦
      let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
      offShellBetheScalar w u c • subBProd w u c ((List.finRange N).map Fin.succ)
        ((List.nodup_finRange N).map (Fin.succ_injective N)) Finset.univ
        (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum) := by
  obtain ⟨Cs, hCs_pos, hCs_bd⟩ :=
    exists_offShellBetheScalar_bound_aux w uTilde c hwu hwuc huuc1 huuc2
  choose Bs hBs_pos hBs_bd using fun β : Fin M ↦ exists_norm_abaB_le w c (uTilde β) fun i n ↦ by
    rw [show w i - (uTilde β - (n : ℂ)) - c =
      w i - uTilde β - c + (n : ℤ) by ring]; exact hwuc i β n
  refine Complex.summable_qkzLattice_of_bound hc hNM
    (Cs * (∏ β : Fin M, Bs β) * ‖(refVacuum : QubitSpace (N + 1))‖) _ fun l ↦ ?_
  dsimp only; rw [norm_smul]
  have hsub := norm_subBProd_tail_refVacuum_le w (fun β ↦ uTilde β - (l β : ℂ)) c
    (fun β ↦ Bs β / (1 + |(l β : ℝ)|)) (fun β ↦ div_nonneg (hBs_pos β).le (by positivity))
    (fun β ↦ hBs_bd β (l β)) (fun β ↦ lattice_w_sub_ne_c w uTilde c hwuc l 0 β)
    (fun β γ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) Finset.univ
  have hB : (∏ β : Fin M, Bs β / (1 + |(l β : ℝ)|)) * ‖(refVacuum : QubitSpace (N + 1))‖ =
      ((∏ β : Fin M, Bs β) * ‖(refVacuum : QubitSpace (N + 1))‖) *
        ∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 : ℝ) := by
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Real.rpow_neg_one]; ring
  have htot := mul_le_mul (hCs_bd l) (hsub.trans_eq hB) (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCs_pos.le (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity))
  exact htot.trans_eq (by rw [← qkzLattice_merge_rpow (N + 1) c l]; ring)

private lemma norm_spinLoweringOp_apply_le {N : ℕ} (k : Fin N) (φ : QubitSpace N) :
    ‖spinLoweringOp k φ‖ ≤ ‖φ‖ := by
  have h := (LinearMap.toContinuousLinearMap (spinLoweringOp k)).le_opNorm φ
  simpa [LinearMap.coe_toContinuousLinearMap'] using
    h.trans (mul_le_mul_of_nonneg_right (norm_spinLoweringOp_le_one k) (norm_nonneg φ))

/-- Summability of the site-`0` magnon-creation branch (`T β`) in the cyclic shift decomposition. -/
lemma summable_tail_magnon_term {N M : ℕ} (w : Fin (N + 1) → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hc : c.re < 0) (hNM : 2 * (M - 1) < N + 1)
    (hwu : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0)
    (β : Fin M) :
    Summable (fun l : Fin M → ℤ ↦
      let u : Fin M → ℂ := fun γ ↦ uTilde γ - (l γ : ℂ)
      offShellBetheScalar w u c • spinLoweringOp 0
        (((((-c) / (w 0 - u β - c)) *
          (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β))) •
          subBProd w u c ((List.finRange N).map Fin.succ)
            ((List.nodup_finRange N).map (Fin.succ_injective N)) (Finset.univ.erase β)
            (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum)) := by
  obtain ⟨Cs, hCs_pos, hCs_bd⟩ :=
    exists_offShellBetheScalar_bound_aux w uTilde c hwu hwuc huuc1 huuc2
  choose Bs hBs_pos hBs_bd using fun γ : Fin M ↦ exists_norm_abaB_le w c (uTilde γ) fun i n ↦ by
    rw [show w i - (uTilde γ - (n : ℂ)) - c =
      w i - uTilde γ - c + (n : ℤ) by ring]; exact hwuc i γ n
  choose Bw hBw_ge hBw_bd using fun i : Fin (N + 1) ↦
    exists_bound_one_add_abs_div_norm (w i - uTilde β - c) (hwuc i β)
  have hBu_ex : ∀ γ : Fin M, ∃ B : ℝ, 2 ≤ B ∧ ∀ n : ℤ,
      γ ≠ β → (1 + |(n : ℝ)|) / ‖uTilde γ - uTilde β + n‖ ≤ B := fun γ ↦ by
    by_cases hne : γ = β
    · exact ⟨2, le_rfl, fun _ h ↦ (h hne).elim⟩
    · obtain ⟨B, hB2, hB⟩ :=
        exists_bound_one_add_abs_div_norm (uTilde γ - uTilde β) (huu_nz β γ (Ne.symm hne))
      exact ⟨B, hB2, fun n _ ↦ hB n⟩
  choose Bu hBu_ge hBu_bd using hBu_ex
  let K_w : ℝ := ∏ k : Fin N, (1 + ‖c‖ * Bw k.succ)
  let K_u : ℝ := ∏ γ ∈ Finset.univ.erase β, (1 + ‖c‖ * Bu γ)
  let Bβ : ℝ := ‖c‖ * Bw 0 * K_w * K_u
  let Bprod : Fin M → ℝ := fun γ ↦ if γ = β then Bβ else Bs γ
  have hKw : 0 ≤ K_w := Finset.prod_nonneg fun k _ ↦ by
    have := hBw_ge k.succ; positivity
  have hKu : 0 ≤ K_u := Finset.prod_nonneg fun g _ ↦ by
    have := hBu_ge g; positivity
  have hBw0 : 0 ≤ Bw 0 := by linarith [hBw_ge 0]
  have hBprod_nn : ∀ γ, 0 ≤ Bprod γ := fun γ ↦ by
    dsimp [Bprod]; split_ifs; exacts [by positivity, (hBs_pos γ).le]
  refine Complex.summable_qkzLattice_of_bound hc hNM
    (Cs * (∏ γ : Fin M, Bprod γ) * ‖(refVacuum : QubitSpace (N + 1))‖) _ fun l ↦ ?_
  let u : Fin M → ℂ := fun γ ↦ uTilde γ - (l γ : ℂ)
  change ‖offShellBetheScalar w u c • spinLoweringOp 0 _‖ ≤ _
  rw [map_smul, norm_smul, norm_smul]
  have hS0 := mul_le_mul_of_nonneg_left (norm_spinLoweringOp_apply_le (0 : Fin (N + 1))
    (subBProd w u c ((List.finRange N).map Fin.succ)
      ((List.nodup_finRange N).map (Fin.succ_injective N)) (Finset.univ.erase β)
      (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum))
    (norm_nonneg (((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β -
      c)) *
      ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)))
  have h_inv_bd : ∀ a z : ℂ, ∀ r B : ℝ, 0 ≤ r → 0 ≤ B → (1 + r) / ‖z‖ ≤ B →
      ‖1 + a / z‖ ≤ 1 + ‖a‖ * B := fun a z r B hr hB0 hB ↦ by
    by_cases hz : z = 0
    · simp only [hz, div_zero, add_zero, norm_one, le_add_iff_nonneg_right]
      exact mul_nonneg (norm_nonneg a) hB0
    · refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div, add_le_add_iff_left, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
      calc ‖z‖⁻¹ = 1 / ‖z‖ := (one_div ‖z‖).symm
        _ ≤ (1 + r) / ‖z‖ := div_le_div_of_nonneg_right (by linarith) (norm_nonneg z)
        _ ≤ B := hB
  have h_w0 : ‖(-c) / (w 0 - u β - c)‖ ≤ (‖c‖ * Bw 0) / (1 + |(l β : ℝ)|) := by
    rw [norm_div, norm_neg, show w 0 - u β - c = w 0 - uTilde β - c + (l β : ℤ) by dsimp [u]; ring,
      div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    calc ‖w 0 - uTilde β - c + (l β : ℤ)‖⁻¹
        = ((1 + |(l β : ℝ)|) / ‖w 0 - uTilde β - c + (l β : ℤ)‖) / (1 + |(l β : ℝ)|) := by
            field_simp
      _ ≤ Bw 0 / (1 + |(l β : ℝ)|) := div_le_div_of_nonneg_right (hBw_bd 0 (l β)) (by positivity)
      _ = Bw 0 * (1 + |(l β : ℝ)|)⁻¹ := div_eq_mul_inv _ _
  have h_wk : ‖∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)‖ ≤ K_w := by
    rw [norm_prod]; dsimp only [K_w]; gcongr with k _
    have hnz : w k.succ - uTilde β - c + (l β : ℤ) ≠ 0 := hwuc k.succ β (l β)
    have hden : w k.succ - u β - c = w k.succ - uTilde β - c + (l β : ℤ) := by dsimp [u]; ring
    rw [hden, show (w k.succ - u β) / (w k.succ - uTilde β - c + (l β : ℤ)) =
      1 + c / (w k.succ - uTilde β - c + (l β : ℤ)) by dsimp [u]; field_simp [hnz]; ring]
    exact h_inv_bd c _ |(l β : ℝ)| (Bw k.succ) (abs_nonneg _)
      (by linarith [hBw_ge k.succ]) (hBw_bd k.succ (l β))
  have h_uu : ‖∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)‖ ≤ K_u := by
    rw [norm_prod]; dsimp only [K_u]; gcongr with γ hγ
    have hne : γ ≠ β := Finset.ne_of_mem_erase hγ
    have hden : u γ - u β = uTilde γ - uTilde β + ((l β - l γ : ℤ) : ℂ) := by
      dsimp [u]; push_cast; ring
    have hnz : uTilde γ - uTilde β + ((l β - l γ : ℤ) : ℂ) ≠ 0 :=
      huu_nz β γ (Ne.symm hne) (l β - l γ)
    rw [hden, show (uTilde γ - uTilde β + ((l β - l γ : ℤ) : ℂ) - c) /
        (uTilde γ - uTilde β + ((l β - l γ : ℤ) : ℂ)) =
        1 + (-c) / (uTilde γ - uTilde β + ((l β - l γ : ℤ) : ℂ)) by field_simp [hnz]; ring]
    simpa [norm_neg] using h_inv_bd (-c) _ |((l β - l γ : ℤ) : ℝ)| (Bu γ) (abs_nonneg _)
      (by linarith [hBu_ge γ]) (hBu_bd γ (l β - l γ) hne)
  have hsub := norm_subBProd_tail_refVacuum_le w u c (fun γ ↦ Bs γ / (1 + |(l γ : ℝ)|))
    (fun γ ↦ div_nonneg (hBs_pos γ).le (by positivity)) (fun γ ↦ hBs_bd γ (l γ))
    (fun γ ↦ lattice_w_sub_ne_c w uTilde c hwuc l 0 γ)
    (fun γ δ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) (Finset.univ.erase β)
  have hcoeff : ‖((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
      ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)‖ ≤ Bβ / (1 + |(l β : ℝ)|) := by
    rw [norm_mul, norm_mul]
    calc _ ≤ ((‖c‖ * Bw 0) / (1 + |(l β : ℝ)|)) * K_w * K_u :=
          mul_le_mul (mul_le_mul h_w0 h_wk (norm_nonneg _) (by positivity)) h_uu
            (norm_nonneg _) (by positivity)
      _ = Bβ / (1 + |(l β : ℝ)|) := by dsimp [Bβ]; ring
  have hB : ‖((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
        ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)‖ *
      ‖subBProd w u c ((List.finRange N).map Fin.succ)
        ((List.nodup_finRange N).map (Fin.succ_injective N)) (Finset.univ.erase β)
        (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum‖ ≤
      ((∏ γ : Fin M, Bprod γ) * ‖(refVacuum : QubitSpace (N + 1))‖) *
        ∏ γ : Fin M, (1 + |(l γ : ℝ)|) ^ (-1 : ℝ) := by
    refine (mul_le_mul hcoeff hsub (norm_nonneg _)
      (div_nonneg (by simpa [Bprod] using hBprod_nn β) (by positivity))).trans_eq ?_
    have hpr_B : (Bprod β / (1 + |(l β : ℝ)|)) *
        ∏ γ ∈ Finset.univ.erase β, Bprod γ / (1 + |(l γ : ℝ)|) =
        ∏ γ : Fin M, Bprod γ / (1 + |(l γ : ℝ)|) :=
      Finset.mul_prod_erase Finset.univ (fun γ ↦ Bprod γ / (1 + |(l γ : ℝ)|)) (Finset.mem_univ β)
    have hpr_er : (∏ γ ∈ Finset.univ.erase β, Bs γ / (1 + |(l γ : ℝ)|)) =
        ∏ γ ∈ Finset.univ.erase β, Bprod γ / (1 + |(l γ : ℝ)|) :=
      Finset.prod_congr rfl fun γ hγ ↦ by simp [Bprod, Finset.ne_of_mem_erase hγ]
    rw [hpr_er, show Bβ = Bprod β by simp [Bprod], ← mul_assoc, hpr_B]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Real.rpow_neg_one]; ring
  have htot := mul_le_mul (hCs_bd l) (hS0.trans hB) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hCs_pos.le (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity))
  exact htot.trans_eq (by rw [← qkzLattice_merge_rpow (N + 1) c l]; ring)

/-- Difference identity for the `qkzKernel` product when shifting one Bethe parameter
`u β ↦ u β - 1`. -/
lemma cyclic_qkzKernel_shift_eq {M : ℕ} (u : Fin M → ℂ) (c : ℂ) (β : Fin M)
    (hu_inj : Function.Injective u) (huuc : ∀ α γ : Fin M, α ≠ γ → u γ - u α ≠ c)
    (hadd1 : ∀ i : Fin M, i < β → u i - u β + 1 + c ≠ 0)
    (hadd2 : ∀ i : Fin M, i < β → u i - u β + 1 ≠ 0)
    (hsub1 : ∀ j : Fin M, β < j → u β - u j - 1 ≠ 0)
    (hsub2 : ∀ j : Fin M, β < j → u β - u j - 1 - c ≠ 0)
    (hsub3 : ∀ j : Fin M, β < j → u β - u j + c ≠ 0) :
    let u' : Fin M → ℂ := fun γ ↦ if γ = β then u β - 1 else u γ
    (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, Complex.qkzKernel (u i - u j) c) *
        (∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)) =
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, Complex.qkzKernel (u' i - u' j) c) *
        (∏ γ ∈ Finset.univ.erase β, (u' γ - u' β + c) / (u' γ - u' β)) := by
  intro u'
  have hsplit_qkz : ∀ f : Fin M → Fin M → ℂ, (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ i ∈ Finset.Iio β, f i β) * (∏ j ∈ Finset.Ioi β, f β j) *
        (∏ i ∈ Finset.univ.erase β, ∏ j ∈ (Finset.Ioi i).erase β, f i j) := fun f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∏ j ∈ Finset.Ioi i, f i j) (Finset.mem_univ β)]
    have hinner : (∏ i ∈ Finset.univ.erase β, ∏ j ∈ Finset.Ioi i, f i j) =
        (∏ i ∈ Finset.univ.erase β, if i < β then f i β else 1) *
          ∏ i ∈ Finset.univ.erase β, ∏ j ∈ (Finset.Ioi i).erase β, f i j := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hiβ : i < β
      · simp only [hiβ, ↓reduceIte,
          ← Finset.mul_prod_erase (Finset.Ioi i) (f i) (Finset.mem_Ioi.mpr hiβ)]
      · have hm : β ∉ Finset.Ioi i := fun h ↦ hiβ (Finset.mem_Ioi.mp h)
        simp only [hiβ, ↓reduceIte, one_mul, Finset.erase_eq_of_notMem hm]
    have hIio : (∏ i ∈ Finset.univ.erase β, if i < β then f i β else 1) =
        ∏ i ∈ Finset.Iio β, f i β := by
      rw [← Finset.prod_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    rw [hinner, hIio]; ring
  have hsplit_er : ∀ g : Fin M → ℂ,
      (∏ γ ∈ Finset.univ.erase β, g γ) = (∏ γ ∈ Finset.Iio β, g γ) * (∏ γ ∈ Finset.Ioi β, g γ) :=
    fun g ↦ by
      have hun : Finset.univ.erase β = Finset.Iio β ∪ Finset.Ioi β := by
        ext γ; simp [Finset.mem_Iio, Finset.mem_Ioi]
      have hd : Disjoint (Finset.Iio β) (Finset.Ioi β) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1)
          (Finset.mem_Ioi.mp h2)
      rw [hun, Finset.prod_union hd]
  rw [hsplit_qkz (fun i j ↦ Complex.qkzKernel (u i - u j) c),
    hsplit_qkz (fun i j ↦ Complex.qkzKernel (u' i - u' j) c),
    hsplit_er (fun γ ↦ (u γ - u β - c) / (u γ - u β)),
    hsplit_er (fun γ ↦ (u' γ - u' β + c) / (u' γ - u' β))]
  have h_mid : (∏ i ∈ Finset.univ.erase β, ∏ j ∈ (Finset.Ioi i).erase β,
        Complex.qkzKernel (u i - u j) c) =
      ∏ i ∈ Finset.univ.erase β, ∏ j ∈ (Finset.Ioi i).erase β,
        Complex.qkzKernel (u' i - u' j) c :=
    Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
      simp only [u', Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase hj, ↓reduceIte]
  have h_Iio : (∏ i ∈ Finset.Iio β, Complex.qkzKernel (u i - u β) c) *
        (∏ i ∈ Finset.Iio β, (u i - u β - c) / (u i - u β)) =
      (∏ i ∈ Finset.Iio β, Complex.qkzKernel (u' i - u' β) c) *
        (∏ i ∈ Finset.Iio β, (u' i - u' β + c) / (u' i - u' β)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiβ : i < β := Finset.mem_Iio.mp hi; have hne : i ≠ β := ne_of_lt hiβ
    have hd : u i - u β ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hu_inj h))
    have hdc : u i - u β - c ≠ 0 := sub_ne_zero.mpr (huuc β i hne.symm)
    rw [show u' i - u' β = u i - u β + 1 by simp only [u', hne, ↓reduceIte]; ring,
      Complex.qkzKernel_add_one hd hdc (hadd1 i hiβ)]
    have hfac := Complex.qkzKernel_add_one_factor hd (hadd2 i hiβ) (hadd1 i hiβ)
    calc Complex.qkzKernel (u i - u β) c * ((u i - u β - c) / (u i - u β))
        = ((u i - u β - c) / (u i - u β)) * Complex.qkzKernel (u i - u β) c := by ring
      _ = _ := by rw [← hfac]; ring
  have h_Ioi : (∏ j ∈ Finset.Ioi β, Complex.qkzKernel (u β - u j) c) *
        (∏ j ∈ Finset.Ioi β, (u j - u β - c) / (u j - u β)) =
      (∏ j ∈ Finset.Ioi β, Complex.qkzKernel (u' β - u' j) c) *
        (∏ j ∈ Finset.Ioi β, (u' j - u' β + c) / (u' j - u' β)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hβj : β < j := Finset.mem_Ioi.mp hj; have hne : β ≠ j := ne_of_lt hβj
    have hd : u β - u j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hu_inj h))
    have hd' : u j - u β ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne.symm (hu_inj h))
    rw [show u' β - u' j = u β - u j - 1 by simp only [u', hne.symm, ↓reduceIte]; ring,
      show u' j - u' β = -(u β - u j) + 1 by simp only [u', hne.symm, ↓reduceIte]; ring,
      Complex.qkzKernel_sub_one hd (hsub2 j hβj) (hsub3 j hβj)]
    have hfac := Complex.qkzKernel_sub_one_factor hd (hsub1 j hβj) (hsub2 j hβj)
    have hfr : (u j - u β - c) / (u j - u β) = (u β - u j + c) / (u β - u j) := by
      field_simp [hd, hd']; ring
    calc Complex.qkzKernel (u β - u j) c * ((u j - u β - c) / (u j - u β))
        = ((u β - u j + c) / (u β - u j)) * Complex.qkzKernel (u β - u j) c := by rw [hfr]; ring
      _ = _ := by rw [← hfac]; ring
  rw [h_mid]
  calc _ = ((∏ i ∈ Finset.Iio β, Complex.qkzKernel (u i - u β) c) *
            (∏ i ∈ Finset.Iio β, (u i - u β - c) / (u i - u β))) *
          ((∏ j ∈ Finset.Ioi β, Complex.qkzKernel (u β - u j) c) *
            (∏ j ∈ Finset.Ioi β, (u j - u β - c) / (u j - u β))) *
          (∏ i ∈ Finset.univ.erase β, ∏ j ∈ (Finset.Ioi i).erase β,
            Complex.qkzKernel (u' i - u' j) c) := by ring
    _ = _ := by rw [h_Iio, h_Ioi]; ring

/-- Cyclic shift identity for the `offShellBetheScalar` prefactor on the `T0` branch. -/
lemma cyclic_gamma_zero_eq {N M : ℕ} (w : Fin (N + 1) → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (hwu0 : ∀ β : Fin M, w 0 - 1 - u β ≠ 0) (hwuc0 : ∀ β : Fin M, w 0 - 1 - u β - c ≠ 0) :
    let wRot : Fin (N + 1) → ℂ := Fin.snoc (fun k : Fin N ↦ w k.succ) (w 0 - 1)
    offShellBetheScalar w u c = offShellBetheScalar wRot u c *
      ∏ γ : Fin M, (wRot (Fin.last N) - u γ) / (wRot (Fin.last N) - u γ - c) := by
  intro wRot; rw [offShellBetheScalar_def, offShellBetheScalar_def]
  have hgam : (∏ i : Fin (N + 1), ∏ β : Fin M, Complex.gammaShiftRatio (w i - u β) c) =
      (∏ i : Fin (N + 1), ∏ β : Fin M, Complex.gammaShiftRatio (wRot i - u β) c) *
        ∏ γ : Fin M, (wRot (Fin.last N) - u γ) / (wRot (Fin.last N) - u γ - c) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have htail : (∏ i : Fin N, ∏ β : Fin M, Complex.gammaShiftRatio (w i.succ - u β) c) =
        ∏ i : Fin N, ∏ β : Fin M, Complex.gammaShiftRatio (wRot i.castSucc - u β) c :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun β _ ↦ by simp [wRot]
    have hhead : (∏ β : Fin M, Complex.gammaShiftRatio (w 0 - u β) c) =
        (∏ β : Fin M, Complex.gammaShiftRatio (wRot (Fin.last N) - u β) c) *
          ∏ γ : Fin M, (wRot (Fin.last N) - u γ) / (wRot (Fin.last N) - u γ - c) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun β _ ↦ ?_
      have hw0 : wRot (Fin.last N) = w 0 - 1 := by simp [wRot]
      rw [hw0, show w 0 - u β = (w 0 - 1 - u β) + 1 by ring,
        Complex.gammaShiftRatio_add_one (hwu0 β) (hwuc0 β), mul_comm]
    rw [htail, hhead]; ring
  rw [hgam]; ring

/-- Scalar reindexing identity matching the magnon-creation branch at `l` with
`l + Pi.single β 1`. -/
lemma cyclic_magnon_scalar_eq {N M : ℕ} (w : Fin (N + 1) → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hwu : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0)
    (β : Fin M) (l : Fin M → ℤ) :
    let wRot : Fin (N + 1) → ℂ := Fin.snoc (fun k : Fin N ↦ w k.succ) (w 0 - 1)
    let l' : Fin M → ℤ := l + Pi.single β 1
    let u : Fin M → ℂ := fun γ ↦ uTilde γ - (l γ : ℂ)
    let u' : Fin M → ℂ := fun γ ↦ uTilde γ - (l' γ : ℂ)
    offShellBetheScalar w u c *
        (((-c) / (w 0 - u β - c)) *
          (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)) =
      offShellBetheScalar wRot u' c *
        (((-c) / (wRot (Fin.last N) - u' β - c)) *
          ∏ γ ∈ Finset.univ.erase β, ((wRot (Fin.last N) - u' γ) /
            (wRot (Fin.last N) - u' γ - c)) * ((u' γ - u' β + c) / (u' γ - u' β))) := by
  intro wRot l' u u'
  have hu'_if : u' = fun γ ↦ if γ = β then u β - 1 else u γ := by
    ext γ; by_cases h : γ = β <;> simp [l', u, u', h]; ring
  have hqkz := cyclic_qkzKernel_shift_eq u c β (lattice_inj_of_ne_int uTilde huu_nz l)
    (fun α γ hne ↦ lattice_sub_ne_c uTilde c huuc l hne)
    (fun i hi ↦ by
      rw [show u i - u β + 1 + c = uTilde i - uTilde β + c + 1 + ((l β - l i : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact huuc2 i β hi (l β - l i))
    (fun i hi ↦ by
      rw [show u i - u β + 1 = uTilde i - uTilde β + ((l β - l i + 1 : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact huu_nz β i (ne_of_gt hi) (l β - l i + 1))
    (fun j hj ↦ by
      rw [show u β - u j - 1 = uTilde β - uTilde j + ((l j - l β - 1 : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact huu_nz j β (ne_of_gt hj) (l j - l β - 1))
    (fun j hj ↦ by
      rw [show u β - u j - 1 - c = uTilde β - uTilde j - c + ((l j - l β - 1 : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact huuc1 β j hj (l j - l β - 1))
    (fun j hj ↦ by
      rw [show u β - u j + c = uTilde β - uTilde j + c + 1 + ((l j - l β - 1 : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact huuc2 β j hj (l j - l β - 1))
  rw [← hu'_if] at hqkz
  have hgam : (∏ i : Fin (N + 1), ∏ γ : Fin M, Complex.gammaShiftRatio (w i - u γ) c) *
        (((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c))) =
      (∏ i : Fin (N + 1), ∏ γ : Fin M, Complex.gammaShiftRatio (wRot i - u' γ) c) *
        (((-c) / (wRot (Fin.last N) - u' β - c)) *
          ∏ γ ∈ Finset.univ.erase β,
            (wRot (Fin.last N) - u' γ) / (wRot (Fin.last N) - u' γ - c)) := by
    conv_lhs => arg 1; rw [Finset.prod_comm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
    conv_rhs => arg 1; rw [Finset.prod_comm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
    have hβ : (∏ i : Fin (N + 1), Complex.gammaShiftRatio (w i - u β) c) *
          (((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c))) =
        (∏ i : Fin (N + 1), Complex.gammaShiftRatio (wRot i - u' β) c) *
          ((-c) / (wRot (Fin.last N) - u' β - c)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have hlast : wRot (Fin.last N) - u' β = w 0 - u β := by simp [wRot, l', u', u]; ring
      have hsucc : (∏ i : Fin N, Complex.gammaShiftRatio (w i.succ - u β) c) *
            (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) =
          ∏ i : Fin N, Complex.gammaShiftRatio (wRot i.castSucc - u' β) c := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hwk : wRot k.castSucc - u' β = (w k.succ - u β) + 1 := by simp [wRot, l', u', u]; ring
        have hw1 : w k.succ - u β ≠ 0 := by
          rw [show w k.succ - u β = w k.succ - uTilde β + (l β : ℤ) by dsimp [u]; ring]
          exact hwu k.succ β (l β)
        have hw2 : w k.succ - u β - c ≠ 0 := by
          rw [show w k.succ - u β - c = w k.succ - uTilde β - c + (l β : ℤ) by dsimp [u]; ring]
          exact hwuc k.succ β (l β)
        rw [hwk, Complex.gammaShiftRatio_add_one hw1 hw2]; ring
      rw [hlast]; calc _ = Complex.gammaShiftRatio (w 0 - u β) c * ((-c) / (w 0 - u β - c)) *
          ((∏ i : Fin N, Complex.gammaShiftRatio (w i.succ - u β) c) *
            ∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) := by ring
        _ = _ := by rw [hsucc]; ring
    have her : (∏ γ ∈ Finset.univ.erase β,
          ∏ i : Fin (N + 1), Complex.gammaShiftRatio (w i - u γ) c) =
        (∏ γ ∈ Finset.univ.erase β,
          ∏ i : Fin (N + 1), Complex.gammaShiftRatio (wRot i - u' γ) c) *
        ∏ γ ∈ Finset.univ.erase β,
          (wRot (Fin.last N) - u' γ) / (wRot (Fin.last N) - u' γ - c) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun γ hγ ↦ ?_
      have huγ : u' γ = u γ := by simp [l', u', u, Finset.ne_of_mem_erase hγ]
      rw [huγ, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have htail : (∏ i : Fin N, Complex.gammaShiftRatio (w i.succ - u γ) c) =
          ∏ i : Fin N, Complex.gammaShiftRatio (wRot i.castSucc - u γ) c :=
        Finset.prod_congr rfl fun k _ ↦ by simp [wRot]
      have hwL : wRot (Fin.last N) = w 0 - 1 := by simp [wRot]
      have hw1 : wRot (Fin.last N) - u γ ≠ 0 := by
        rw [hwL, show w 0 - 1 - u γ = w 0 - uTilde γ + ((l γ - 1 : ℤ) : ℂ) by
          dsimp [u]; push_cast; ring]; exact hwu 0 γ (l γ - 1)
      have hw2 : wRot (Fin.last N) - u γ - c ≠ 0 := by
        rw [hwL, show w 0 - 1 - u γ - c = w 0 - uTilde γ - c + ((l γ - 1 : ℤ) : ℂ) by
          dsimp [u]; push_cast; ring]; exact hwuc 0 γ (l γ - 1)
      rw [htail, show w 0 - u γ = (wRot (Fin.last N) - u γ) + 1 by simp [wRot]; ring,
        Complex.gammaShiftRatio_add_one hw1 hw2]; ring
    calc _ = ((∏ i : Fin (N + 1), Complex.gammaShiftRatio (w i - u β) c) *
            (((-c) / (w 0 - u β - c)) * ∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c))) *
          (∏ γ ∈ Finset.univ.erase β, ∏ i : Fin (N +
            1), Complex.gammaShiftRatio (w i - u γ) c) := by
          ring
      _ = _ := by rw [hβ, her]; ring
  rw [offShellBetheScalar_def, offShellBetheScalar_def]
  simp_rw [Finset.prod_mul_distrib] at hqkz ⊢
  calc _ = ((∏ i : Fin (N + 1), ∏ γ : Fin M, Complex.gammaShiftRatio (w i - u γ) c) *
              (((-c) / (w 0 - u β - c)) *
                ∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c))) *
            ((∏ i : Fin M, ∏ j ∈ Finset.Ioi i, Complex.qkzKernel (u i - u j) c) *
              ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)) := by ring
    _ = _ := by rw [hgam, hqkz]; ring

private lemma uniform_gamma_tail_prod_bound (z c : ℂ) (R₀ : ℝ) (hR0 : 0 < R₀)
    (hzc_bd : ‖z - c‖ ≤ R₀) (hc : c.re < 0) (K m : ℕ) (hK : 2 * R₀ + 2 ≤ K)
    (hK2 : 2 ≤ K) :
    let A : ℝ := 16 * ‖c‖ * ((1 + R₀) ^ 2 + R₀) + 4 * ‖c‖ ^ 2
    ∏ j ∈ Finset.range m, ‖(z + K + j) / (z - c + K + j)‖ ≤
      Real.sqrt (Real.exp (A - 2 * c.re * Real.log (K + 1))) *
        ((K : ℝ) + (m : ℝ) + 1) ^ c.re := by
  intro A
  have hA_nn : 0 ≤ A := by positivity
  have hu_abs : |(z - c).re| ≤ R₀ := (Complex.abs_re_le_norm _).trans hzc_bd
  have hv_abs : |(z - c).im| ≤ R₀ := (Complex.abs_im_le_norm _).trans hzc_bd
  have hfac_sq : ∀ j ∈ Finset.range m,
      ‖(z + K + j) / (z - c + K + j)‖ ^ 2 ≤
        Real.exp (2 * c.re / ((K + j : ℝ) + 1) + A / (K + j : ℝ) ^ 2) := fun j _ ↦ by
    let b : ℂ := z - c + (K : ℂ) + (j : ℂ)
    let r : ℝ := (K : ℝ) + (j : ℝ)
    have hr_ge : 2 * R₀ + 2 ≤ r := by dsimp [r]; linarith [show (0 : ℝ) ≤ j by positivity]
    have hr_pos : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hbn : r / 2 ≤ ‖b‖ := by
      have h1 := norm_add_le ((K + j : ℂ) + (z - c)) (-(z - c))
      rw [add_neg_cancel_right, norm_neg] at h1
      have hKj : ‖(K + j : ℂ)‖ = r := by
        rw [show (K + j : ℂ) = ((r : ℝ) : ℂ) by dsimp [r]; push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      rw [show b = (K + j : ℂ) + (z - c) by dsimp [b]; ring]; linarith
    have hbn_pos : 0 < ‖b‖ := by linarith
    have hb0 : b ≠ 0 := norm_pos_iff.mp hbn_pos
    have hratio : (z + K + j) / b = 1 + c / b := by
      have : z + K + j = b + c := by dsimp [b]; ring
      rw [this]; field_simp [hb0]
    have hsq : ‖(z + K + j) / b‖ ^ 2 =
        1 + 2 * ((c.re * b.re + c.im * b.im) / ‖b‖ ^ 2) + ‖c‖ ^ 2 / ‖b‖ ^ 2 := by
      rw [hratio, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
        one_mul, Complex.conj_re, Complex.normSq_div, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Complex.div_re, Complex.normSq_eq_norm_sq]; ring
    let u : ℝ := (z - c).re; let v : ℝ := (z - c).im
    have hbre : b.re = r + u := by dsimp [b, r, u]; ring
    have hbim : b.im = v := by dsimp [b, v]; ring
    have hb_sq : ‖b‖ ^ 2 = (r + u) ^ 2 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hbre, hbim]; ring
    have hden_lb : r ^ 3 / 4 ≤ (r + 1) * ‖b‖ ^ 2 := by
      have h1 : (r / 2) ^ 2 ≤ ‖b‖ ^ 2 := sq_le_sq' (by linarith) hbn
      calc r ^ 3 / 4 = r * (r / 2) ^ 2 := by ring
        _ ≤ (r + 1) * ‖b‖ ^ 2 := mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have hc_re : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c
    have hc_im : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c
    have hnum_bd : 2 * c.re * ((r + u) * (r + 1) - ‖b‖ ^ 2) + 2 * c.im * v * (r + 1) ≤
        4 * ‖c‖ * ((1 + R₀) ^ 2 + R₀) * r := by
      have hp1 : |(r + u) * (r + 1) - ‖b‖ ^ 2| ≤ 2 * (1 + R₀) ^ 2 * r := by
        rw [hb_sq, show (r + u) * (r + 1) - ((r + u) ^ 2 + v ^ 2) =
          r * (1 - u) + u - u ^ 2 - v ^ 2 by ring]
        have h1u : |1 - u| ≤ 1 + R₀ :=
          (abs_sub _ _).trans (by simp only [abs_one, add_le_add_iff_left]; exact hu_abs)
        have hu2 : u ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_nonneg u, neg_abs_le u, le_abs_self u]
        have hv2 : v ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_nonneg v, neg_abs_le v, le_abs_self v]
        calc |r * (1 - u) + u - u ^ 2 - v ^ 2|
            ≤ |r * (1 - u)| + |u| + |u ^ 2| + |v ^ 2| := by
              have t1 := abs_sub (r * (1 - u) + u - u ^ 2) (v ^ 2)
              have t2 := abs_sub (r * (1 - u) + u) (u ^ 2)
              have t3 := abs_add_le (r * (1 - u)) u; linarith
          _ ≤ r * (1 + R₀) + R₀ + R₀ ^ 2 + R₀ ^ 2 := by
              rw [abs_mul, abs_of_pos hr_pos, abs_of_nonneg (sq_nonneg u),
                abs_of_nonneg (sq_nonneg v)]; gcongr
          _ ≤ r * (1 + R₀) + r * R₀ + r * R₀ ^ 2 + r * R₀ ^ 2 := by
              have := mul_le_mul_of_nonneg_right hr1 hR0.le
              have := mul_le_mul_of_nonneg_right hr1 (sq_nonneg R₀); linarith
          _ = r * (1 + 2 * R₀ + 2 * R₀ ^ 2) := by ring
          _ ≤ 2 * (1 + R₀) ^ 2 * r := by nlinarith [hr_pos]
      have hp2 : |v * (r + 1)| ≤ 2 * R₀ * r := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < r + 1)]
        exact (mul_le_mul_of_nonneg_right hv_abs (by linarith)).trans (by nlinarith)
      calc 2 * c.re * ((r + u) * (r + 1) - ‖b‖ ^ 2) + 2 * c.im * v * (r + 1)
          ≤ |2 * c.re * ((r + u) * (r + 1) - ‖b‖ ^ 2)| + |2 * c.im * (v * (r + 1))| := by
            have := le_abs_self (2 * c.re * ((r + u) * (r + 1) - ‖b‖ ^ 2) +
              2 * c.im * (v * (r + 1)))
            have := abs_add_le (2 * c.re * ((r + u) * (r + 1) - ‖b‖ ^ 2))
              (2 * c.im * (v * (r + 1)))
            linarith [show 2 * c.im * v * (r + 1) = 2 * c.im * (v * (r + 1)) by ring]
        _ = 2 * |c.re| * |(r + u) * (r + 1) - ‖b‖ ^ 2| + 2 * |c.im| * |v * (r + 1)| := by
            simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ 2 * ‖c‖ * (2 * (1 + R₀) ^ 2 * r) + 2 * ‖c‖ * (2 * R₀ * r) := by gcongr
        _ = 4 * ‖c‖ * ((1 + R₀) ^ 2 + R₀) * r := by ring
    have hdiff_bd : 2 * ((c.re * b.re + c.im * b.im) / ‖b‖ ^ 2) - 2 * c.re / (r + 1) ≤
        (16 * ‖c‖ * ((1 + R₀) ^ 2 + R₀)) / r ^ 2 := by
      have heq : 2 * ((c.re * b.re + c.im * b.im) / ‖b‖ ^ 2) - 2 * c.re / (r + 1) =
          (2 * c.re * ((r + u) * (r + 1) - ‖b‖ ^ 2) + 2 * c.im * v * (r + 1)) /
            ((r + 1) * ‖b‖ ^ 2) := by
        rw [hbre, hbim]
        field_simp [ne_of_gt (by positivity : 0 < ‖b‖ ^ 2), ne_of_gt (by linarith : 0 < r + 1)]
        ring
      rw [heq]
      calc _ ≤ (4 * ‖c‖ * ((1 + R₀) ^ 2 + R₀) * r) / ((r + 1) * ‖b‖ ^ 2) :=
            div_le_div_of_nonneg_right hnum_bd (by positivity)
        _ ≤ (4 * ‖c‖ * ((1 + R₀) ^ 2 + R₀) * r) / (r ^ 3 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        _ = (16 * ‖c‖ * ((1 + R₀) ^ 2 + R₀)) / r ^ 2 := by field_simp [ne_of_gt hr_pos]; ring
    have hsq_c : ‖c‖ ^ 2 / ‖b‖ ^ 2 ≤ 4 * ‖c‖ ^ 2 / r ^ 2 := by
      have h1 : (r / 2) ^ 2 ≤ ‖b‖ ^ 2 := sq_le_sq' (by linarith) hbn
      calc ‖c‖ ^ 2 / ‖b‖ ^ 2 ≤ ‖c‖ ^ 2 / (r / 2) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h1
        _ = 4 * ‖c‖ ^ 2 / r ^ 2 := by field_simp [ne_of_gt hr_pos]; ring
    have htot_step : ‖(z + K + j) / b‖ ^ 2 ≤ 1 + (2 * c.re / (r + 1) + A / r ^ 2) := by
      have hAsum : (16 * ‖c‖ * ((1 + R₀) ^ 2 + R₀)) / r ^ 2 + 4 * ‖c‖ ^ 2 / r ^ 2 = A / r ^ 2 := by
        dsimp [A]; ring
      rw [hsq]; linarith
    rw [add_comm 1 _] at htot_step
    exact htot_step.trans (Real.add_one_le_exp _)
  have hprod_sq : (∏ j ∈ Finset.range m, ‖(z + K + j) / (z - c + K + j)‖) ^ 2 ≤
      Real.exp (A - 2 * c.re * Real.log (K + 1)) * ((K : ℝ) + (m : ℝ) + 1) ^ (2 * c.re) := by
    rw [← Finset.prod_pow]
    have h1 : (∏ j ∈ Finset.range m, ‖(z + K + j) / (z - c + K + j)‖ ^ 2) ≤
        ∏ j ∈ Finset.range m, Real.exp (2 * c.re / ((K + j : ℝ) + 1) + A / (K + j : ℝ) ^ 2) := by
      gcongr with j hj; exact hfac_sq j hj
    rw [← Real.exp_sum, Finset.sum_add_distrib] at h1
    simp_rw [← mul_one_div (2 * c.re), ← mul_one_div A, ← Finset.mul_sum] at h1
    have hlog : Real.log ((K : ℝ) + m + 1) - Real.log ((K : ℝ) + 1) ≤
        ∑ j ∈ Finset.range m, 1 / ((K + j : ℝ) + 1) := by
      have hsub : ∀ j : ℕ, Real.log ((K + j + 1 : ℝ) + 1) - Real.log ((K + j : ℝ) + 1) ≤
          1 / ((K + j : ℝ) + 1) := fun j ↦ by
        have hp : 0 < ((K + j : ℝ) + 1) := by positivity
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        field_simp; ring
      have hsum := Finset.sum_le_sum (s := Finset.range m) fun j _ ↦ hsub j
      have htel := Finset.sum_range_sub (fun j ↦ Real.log ((K : ℝ) + j + 1)) m
      have hsum_eq : (∑ x ∈ Finset.range m,
            (Real.log ((K : ℝ) + ↑(x + 1) + 1) - Real.log ((K : ℝ) + ↑x + 1))) =
          ∑ i ∈ Finset.range m,
            (Real.log ((K + i + 1 : ℝ) + 1) - Real.log ((K + i : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; push_cast; ring_nf
      rw [hsum_eq] at htel
      have hz0 : Real.log ((K : ℝ) + (0 : ℕ) + 1) = Real.log ((K : ℝ) + 1) := by simp
      linarith
    have hinv2 : ∑ j ∈ Finset.range m, 1 / (K + j : ℝ) ^ 2 ≤ 1 := by
      have hsub : ∀ j : ℕ, 1 / (K + j : ℝ) ^ 2 ≤
          1 / ((K + j : ℝ) - 1) - 1 / (K + j : ℝ) := fun j ↦ by
        have hk1 : (1 : ℝ) ≤ (K + j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ K + j := by exact_mod_cast le_add_of_le_left hK2
          linarith
        have hk0 : 0 < (K + j : ℝ) := by linarith
        rw [div_sub_div _ _ (by linarith) (ne_of_gt hk0),
          show (1 : ℝ) * (K + j : ℝ) - ((K + j : ℝ) - 1) * 1 = 1 by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have hsum := Finset.sum_le_sum (s := Finset.range m) fun j _ ↦ hsub j
      have htel := Finset.sum_range_sub' (fun j ↦ 1 / ((K + j : ℝ) - 1)) m
      have hshift : ∑ j ∈ Finset.range m, (1 / ((K + j : ℝ) - 1) - 1 / (K + j : ℝ)) =
          ∑ j ∈ Finset.range m, (1 / ((K + j : ℝ) - 1) - 1 / ((K + (j + 1 : ℕ) : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring_nf
      rw [hshift, htel] at hsum
      have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      have h0 : 1 / ((K + (0 : ℕ) : ℝ) - 1) ≤ 1 :=
        div_le_one_of_le₀ (by norm_num; linarith) (by norm_num; linarith)
      have hm0 : 0 ≤ 1 / ((K + (m : ℕ) : ℝ) - 1) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have : 0 < (K + (m : ℕ) : ℝ) - 1 := by linarith
        positivity
      linarith
    have hexp_le : 2 * c.re * (∑ j ∈ Finset.range m, 1 / ((K + j : ℝ) + 1)) +
          A * (∑ j ∈ Finset.range m, 1 / (K + j : ℝ) ^ 2) ≤
        (A - 2 * c.re * Real.log (K + 1)) + 2 * c.re * Real.log ((K : ℝ) + m + 1) := by
      have h1' := mul_le_mul_of_nonpos_left hlog (by linarith : 2 * c.re ≤ 0)
      have h2' : A * ∑ j ∈ Finset.range m, 1 / (K + j : ℝ) ^ 2 ≤ A := by
        simpa using mul_le_mul_of_nonneg_left hinv2 hA_nn
      linarith
    refine h1.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq ?_)
    rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < (K : ℝ) + m + 1),
      mul_comm (Real.log _) (2 * c.re)]
  have hs := Real.sqrt_le_sqrt hprod_sq
  rw [Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (2 * c.re) * (1 / 2 : ℝ) = c.re by ring,
    ← Real.sqrt_eq_rpow] at hs
  exact hs

private lemma exists_uniform_gamma_nat_div_bound (z₀ c : ℂ) (hc : c.re < 0) (ρ : ℝ) (_ : 0 < ρ)
    (hz : ∀ z ∈ Metric.closedBall z₀ ρ, ∀ n : ℕ, z + n ≠ 0)
    (hzc : ∀ z ∈ Metric.closedBall z₀ ρ, ∀ n : ℕ, z - c + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.closedBall z₀ ρ, ∀ n : ℕ,
      ‖Complex.Gamma (z + n) / Complex.Gamma (z - c + n)‖ ≤ C * (1 + (n : ℝ)) ^ c.re := by
  let S : Set ℂ := Metric.closedBall z₀ ρ
  have hS_comp : IsCompact S := isCompact_closedBall z₀ ρ
  have hcont : ∀ k : ℕ, ContinuousOn
      (fun z : ℂ ↦ ‖Complex.Gamma (z + k) / Complex.Gamma (z - c + k)‖) S := fun k z hzS ↦ by
    have ha : ∀ m : ℕ, z + k ≠ -(m : ℂ) := fun m h ↦ hz z hzS (k + m) (by
      push_cast; linear_combination h)
    have hb : ∀ m : ℕ, z - c + k ≠ -(m : ℂ) := fun m h ↦ hzc z hzS (k + m) (by
      push_cast; linear_combination h)
    have hca : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (z + k)) z :=
      ((Complex.differentiableAt_Gamma _ ha).comp z (differentiableAt_id.add_const _)).continuousAt
    have hcb : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (z - c + k)) z :=
      ((Complex.differentiableAt_Gamma _ hb).comp z
        ((differentiableAt_id.sub_const _).add_const _)).continuousAt
    exact ((hca.div hcb (Complex.Gamma_ne_zero hb)).norm).continuousWithinAt
  choose M hM using fun k : ℕ ↦ hS_comp.bddAbove_image (hcont k)
  let R₀ : ℝ := ‖z₀ - c‖ + ρ + 1
  let K : ℕ := Nat.ceil (2 * R₀) + 2
  have hR0_pos : 0 < R₀ := by positivity
  have hK_ge : 2 * R₀ + 2 ≤ K := by
    have h1 : 2 * R₀ ≤ (Nat.ceil (2 * R₀) : ℝ) := Nat.le_ceil _
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have hK2 : 2 ≤ K := by dsimp [K]; omega
  let M₀ : ℝ := 1 + ∑ k ∈ Finset.range (K + 1), max 0 (M k)
  have hM0_pos : 0 < M₀ := by
    have : 0 ≤ ∑ k ∈ Finset.range (K + 1), max 0 (M k) :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    linarith
  have hMk_le : ∀ k ≤ K, ∀ z ∈ S, ‖Complex.Gamma (z + k) / Complex.Gamma (z - c + k)‖ ≤ M₀ :=
    fun k hk z hzS ↦ by
      have h1 : ‖Complex.Gamma (z + k) / Complex.Gamma (z - c + k)‖ ≤ M k := hM k ⟨z, hzS, rfl⟩
      have h2 : M k ≤ ∑ j ∈ Finset.range (K + 1), max 0 (M j) :=
        (le_max_right 0 (M k)).trans
          (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (M j))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      linarith
  let A : ℝ := 16 * ‖c‖ * ((1 + R₀) ^ 2 + R₀) + 4 * ‖c‖ ^ 2
  let C_tail : ℝ := Real.sqrt (Real.exp (A - 2 * c.re * Real.log (K + 1))) * M₀
  let C_head : ℝ := M₀ * (1 + (K : ℝ)) ^ (-c.re)
  have hCh_pos : 0 < C_head := mul_pos hM0_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨max C_head C_tail, lt_of_lt_of_le hCh_pos (le_max_left _ _), fun z hzS n ↦ ?_⟩
  by_cases hn : n < K
  · have hle : 1 + (n : ℝ) ≤ 1 + (K : ℝ) := by exact_mod_cast (Nat.add_le_add_left hn.le 1)
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle hc.le
    calc ‖Complex.Gamma (z + n) / Complex.Gamma (z - c + n)‖
        ≤ M₀ := hMk_le n hn.le z hzS
      _ = C_head * (1 + (K : ℝ)) ^ c.re := by
          dsimp [C_head]; rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel,
            Real.rpow_zero, mul_one]
      _ ≤ C_head * (1 + (n : ℝ)) ^ c.re := mul_le_mul_of_nonneg_left hpow hCh_pos.le
      _ ≤ max C_head C_tail * (1 + (n : ℝ)) ^ c.re :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · have hKn : K ≤ n := le_of_not_gt hn
    let m : ℕ := n - K
    have hnm : (n : ℂ) = (K : ℂ) + (m : ℂ) := by exact_mod_cast (Nat.add_sub_of_le hKn).symm
    have hnmR : (1 + (n : ℝ)) = (K : ℝ) + (m : ℝ) + 1 := by
      have : n = K + m := (Nat.add_sub_of_le hKn).symm
      rw [this]; push_cast; ring
    have hdiv := Complex.Gamma_add_natCast_div (a := z + K) (b := z - c + K) (n := m)
      (fun j _ ↦ by
        rw [show z + K + j = z + ((K + j : ℕ) : ℂ) by push_cast; ring]; exact hz z hzS (K + j))
      (fun j _ ↦ by
        rw [show z - c + K + j = z - c + ((K + j : ℕ) : ℂ) by push_cast; ring]
        exact hzc z hzS (K + j))
    rw [show z + (n : ℂ) = z + K + m by rw [hnm]; ring,
      show z - c + (n : ℂ) = z - c + K + m by rw [hnm]; ring, hdiv, norm_mul, norm_prod]
    have hzc_bd : ‖z - c‖ ≤ R₀ := by
      have hd : ‖z - z₀‖ ≤ ρ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hzS
      have htri : ‖z - c‖ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := by
        rw [show z - c = (z - z₀) + (z₀ - c) by ring]; exact norm_add_le _ _
      dsimp [R₀]; linarith
    have hprod_le := uniform_gamma_tail_prod_bound z c R₀ hR0_pos hzc_bd hc K m hK_ge hK2
    rw [← hnmR] at hprod_le
    calc (∏ j ∈ Finset.range m, ‖(z + K + j) / (z - c + K + j)‖) *
          ‖Complex.Gamma (z + K) / Complex.Gamma (z - c + K)‖
        ≤ (Real.sqrt (Real.exp (A - 2 * c.re * Real.log (K + 1))) * (1 + (n : ℝ)) ^ c.re) * M₀ :=
          mul_le_mul hprod_le (hMk_le K le_rfl z hzS) (norm_nonneg _) (by positivity)
      _ = C_tail * (1 + (n : ℝ)) ^ c.re := by dsimp [C_tail, A]; ring
      _ ≤ max C_head C_tail * (1 + (n : ℝ)) ^ c.re :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

/-- Uniform bound on `Complex.gammaShiftRatio (z + n) c` over a closed ball avoiding `ℤ` and
`c + ℤ`. -/
lemma exists_uniform_gammaShiftRatio_bound (z₀ c : ℂ) (hc : c.re < 0) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ∀ z ∈ Metric.closedBall z₀ ρ, ∀ n : ℤ, z + n ≠ 0)
    (hzc : ∀ z ∈ Metric.closedBall z₀ ρ, ∀ n : ℤ, z - c + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.closedBall z₀ ρ, ∀ n : ℤ,
      ‖Complex.gammaShiftRatio (z + n) c‖ ≤ C * (1 + |(n : ℝ)|) ^ c.re := by
  obtain ⟨C₁, hC₁, hpos⟩ := exists_uniform_gamma_nat_div_bound z₀ c hc ρ hρ
    (fun z hzS n ↦ hz z hzS n) (fun z hzS n ↦ hzc z hzS n)
  obtain ⟨C₂, hC₂, hneg⟩ := exists_uniform_gamma_nat_div_bound (1 - z₀ + c) c hc ρ hρ
    (fun w hwS m ↦ by
      have hwS' : (1 - w + c) ∈ Metric.closedBall z₀ ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hwS ⊢
        rw [show (1 - w + c) - z₀ = -(w - (1 - z₀ + c)) by ring, norm_neg]; exact hwS
      have hne := hzc (1 - w + c) hwS' (-(m + 1 : ℤ))
      intro h; apply hne; push_cast at h ⊢; linear_combination -h)
    (fun w hwS m ↦ by
      have hwS' : (1 - w + c) ∈ Metric.closedBall z₀ ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hwS ⊢
        rw [show (1 - w + c) - z₀ = -(w - (1 - z₀ + c)) by ring, norm_neg]; exact hwS
      have hne := hz (1 - w + c) hwS' (-(m + 1 : ℤ))
      intro h; apply hne; push_cast at h ⊢; linear_combination -h)
  have hsin_nz : ∀ z ∈ Metric.closedBall z₀ ρ, Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    intro z hzS h; obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact hz z hzS (-k) (by push_cast; apply mul_left_cancel₀ hpi; linear_combination hk)
  have hsin_c_nz : ∀ z ∈ Metric.closedBall z₀ ρ, Complex.sin ((Real.pi : ℂ) * (z - c)) ≠ 0 := by
    intro z hzS h; obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact hzc z hzS (-k) (by push_cast; apply mul_left_cancel₀ hpi; linear_combination hk)
  have hsin_cont : ContinuousOn
      (fun z : ℂ ↦ ‖Complex.sin ((Real.pi : ℂ) * (z - c)) / Complex.sin ((Real.pi : ℂ) * z)‖)
      (Metric.closedBall z₀ ρ) := fun z hzS ↦ by
    have h1 : ContinuousAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * (z - c))) z :=
      (Complex.continuous_sin.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
    have h2 : ContinuousAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) z :=
      (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
    exact ((h1.div h2 (hsin_nz z hzS)).norm).continuousWithinAt
  obtain ⟨Msin, hMsin⟩ := (isCompact_closedBall z₀ ρ).bddAbove_image hsin_cont
  let Msin' : ℝ := max 1 Msin
  refine ⟨max C₁ (Msin' * C₂), lt_of_lt_of_le hC₁ (le_max_left _ _), fun z hzS n ↦ ?_⟩
  rw [Complex.gammaShiftRatio_def, show z + n - c = z - c + n by ring]
  cases n with
  | ofNat k =>
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
      (hpos z hzS k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  | negSucc k =>
    let m : ℕ := k + 1
    have hm : (Int.negSucc k : ℂ) = -((m : ℕ) : ℂ) := by push_cast [m]; ring
    have hmR : |(Int.negSucc k : ℝ)| = (m : ℝ) := by
      have : (Int.negSucc k : ℝ) = -(m : ℝ) := by push_cast [m]; ring
      rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    rw [hm, hmR, show z + -((m : ℕ) : ℂ) = z - (m : ℕ) by ring,
      show z - c + -((m : ℕ) : ℂ) = z - c - (m : ℕ) by ring,
      Complex.Gamma_sub_natCast_div_eq_sin_div_mul (hsin_nz z hzS) (hsin_c_nz z hzS) m,
      norm_mul]
    have h1 : ‖Complex.sin ((Real.pi : ℂ) * (z - c)) / Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Msin' :=
      (hMsin ⟨z, hzS, rfl⟩).trans (le_max_right _ _)
    have hz' : 1 - z + c ∈ Metric.closedBall (1 - z₀ + c) ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hzS ⊢
      rw [show (1 - z + c) - (1 - z₀ + c) = -(z - z₀) by ring, norm_neg]; exact hzS
    have h2 : ‖Complex.Gamma (1 - (z - c) + m) / Complex.Gamma (1 - z + m)‖ ≤
        C₂ * (1 + (m : ℝ)) ^ c.re := by
      rw [show 1 - (z - c) + m = (1 - z + c) + m by ring,
        show 1 - z + m = (1 - z + c) - c + m by ring]
      exact hneg (1 - z + c) hz' m
    calc _ ≤ Msin' * (C₂ * (1 + (m : ℝ)) ^ c.re) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Msin' * C₂) * (1 + (m : ℝ)) ^ c.re := by ring
      _ ≤ max C₁ (Msin' * C₂) * (1 + (m : ℝ)) ^ c.re :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Operator norm bound `‖abaB w (uTilde - n) c‖ ≤ C / (1 + |n|)` from uniform denominator
bounds. -/
lemma norm_abaB_le_of_uniform_bound {N : ℕ} (w : Fin N → ℂ) (uTilde c : ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (k : Fin N) (n : ℤ),
      w k - uTilde - c + n ≠ 0 ∧ (1 + |(n : ℝ)|) / ‖w k - uTilde - c + n‖ ≤ B) (n : ℤ) :
    ‖LinearMap.toContinuousLinearMap (abaB w (uTilde - n) c)‖ ≤
      ((N : ℝ) * (‖c‖ * B) * (2 * (1 + ‖c‖ * B)) ^ N) / (1 + |(n : ℝ)|) := by
  let A : ℝ := ‖c‖ * B; let D : ℝ := 1 + A; let r : ℝ := 1 + |(n : ℝ)|
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (abs_nonneg _)
  have hA0 : 0 ≤ A := mul_nonneg (norm_nonneg c) hB0
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hL_off : ∀ k : Fin N, ∀ {a b : Fin 2}, a ≠ b →
      ‖LinearMap.toContinuousLinearMap (laxMatrix (w k) (uTilde - n) c k a b)‖ ≤ A / r := by
    intro k a b hab
    have hzk : w k - (uTilde - n) - c = w k - uTilde - c + n := by ring
    have hinv : 1 / ‖w k - (uTilde - n) - c‖ ≤ B / r := by
      rw [hzk]
      calc 1 / ‖w k - uTilde - c + n‖ = (r / ‖w k - uTilde - c + n‖) / r := by field_simp
        _ ≤ B / r := div_le_div_of_nonneg_right (hB k n).2 (by positivity)
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · exact (hab rfl).elim
    · rw [laxMatrix_apply, laxPolyMatrix_apply_zero_one, smul_smul, map_smul,
        norm_smul, norm_mul, norm_inv, norm_neg]
      calc (‖w k - (uTilde - n) - c‖⁻¹ * ‖c‖) * ‖LinearMap.toContinuousLinearMap (spinLoweringOp k)‖
          ≤ (‖w k - (uTilde - n) - c‖⁻¹ * ‖c‖) * 1 :=
            mul_le_mul_of_nonneg_left (norm_spinLoweringOp_le_one k) (by positivity)
        _ = ‖c‖ * (1 / ‖w k - (uTilde - n) - c‖) := by ring
        _ ≤ ‖c‖ * (B / r) := mul_le_mul_of_nonneg_left hinv (norm_nonneg c)
        _ = A / r := by dsimp [A]; ring
    · rw [laxMatrix_apply, laxPolyMatrix_apply_one_zero, smul_smul, map_smul,
        norm_smul, norm_mul, norm_inv, norm_neg]
      calc (‖w k - (uTilde - n) - c‖⁻¹ * ‖c‖) * ‖LinearMap.toContinuousLinearMap (spinRaisingOp k)‖
          ≤ (‖w k - (uTilde - n) - c‖⁻¹ * ‖c‖) * 1 :=
            mul_le_mul_of_nonneg_left (norm_spinRaisingOp_le_one k) (by positivity)
        _ = ‖c‖ * (1 / ‖w k - (uTilde - n) - c‖) := by ring
        _ ≤ ‖c‖ * (B / r) := mul_le_mul_of_nonneg_left hinv (norm_nonneg c)
        _ = A / r := by dsimp [A]; ring
    · exact (hab rfl).elim
  have hL_all : ∀ k : Fin N, ∀ a b : Fin 2,
      ‖LinearMap.toContinuousLinearMap (laxMatrix (w k) (uTilde - n) c k a b)‖ ≤ D := by
    intro k a b
    have hzk : w k - (uTilde - n) - c = w k - uTilde - c + n := by ring
    have hnz : w k - (uTilde - n) - c ≠ 0 := by rw [hzk]; exact (hB k n).1
    have hinv : 1 / ‖w k - (uTilde - n) - c‖ ≤ B := by
      rw [hzk]
      calc 1 / ‖w k - uTilde - c + n‖ ≤ r / ‖w k - uTilde - c + n‖ :=
            div_le_div_of_nonneg_right hr1 (norm_nonneg _)
        _ ≤ B := (hB k n).2
    have h1_le : ‖(1 : QubitSpace N →L[ℂ] QubitSpace N)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have hpoly : laxPolyMatrix (w k) (uTilde - n) c k 0 0 =
          (w k - (uTilde - n) - c) • 1 + c • spinProjDownOp k := by
        rw [laxPolyMatrix_apply_zero_zero, ← spinProjUpOp_add_spinProjDownOp k]; module
      have heq : laxMatrix (w k) (uTilde - n) c k 0 0 =
          1 + (c / (w k - (uTilde - n) - c)) • spinProjDownOp k := by
        rw [laxMatrix_apply, hpoly, smul_add, smul_smul, inv_mul_cancel₀ hnz, one_smul,
          smul_smul, div_eq_inv_mul]
      rw [heq, map_add, map_smul]
      calc ‖(1 : QubitSpace N →L[ℂ] QubitSpace N) + _‖
          ≤ ‖(1 : QubitSpace N →L[ℂ] QubitSpace N)‖ +
              ‖(c / (w k - (uTilde - n) -
                c)) • LinearMap.toContinuousLinearMap (spinProjDownOp k)‖ :=
            norm_add_le _ _
        _ ≤ 1 + (‖c‖ * (1 / ‖w k - (uTilde - n) - c‖)) * 1 := by
            rw [norm_smul, norm_div, div_eq_mul_one_div]
            gcongr; exact norm_spinProjDownOp_le_one k
        _ ≤ 1 + ‖c‖ * B := by
            rw [mul_one]; gcongr
    · exact (hL_off k (by decide)).trans (le_trans (div_le_self hA0 hr1) (by dsimp [D]; linarith))
    · exact (hL_off k (by decide)).trans (le_trans (div_le_self hA0 hr1) (by dsimp [D]; linarith))
    · have hpoly : laxPolyMatrix (w k) (uTilde - n) c k 1 1 =
          (w k - (uTilde - n) - c) • 1 + c • spinProjUpOp k := by
        rw [laxPolyMatrix_apply_one_one, ← spinProjUpOp_add_spinProjDownOp k]; module
      have heq : laxMatrix (w k) (uTilde - n) c k 1 1 =
          1 + (c / (w k - (uTilde - n) - c)) • spinProjUpOp k := by
        rw [laxMatrix_apply, hpoly, smul_add, smul_smul, inv_mul_cancel₀ hnz, one_smul,
          smul_smul, div_eq_inv_mul]
      rw [heq, map_add, map_smul]
      calc ‖(1 : QubitSpace N →L[ℂ] QubitSpace N) + _‖
          ≤ ‖(1 : QubitSpace N →L[ℂ] QubitSpace N)‖ +
              ‖(c / (w k - (uTilde - n) - c)) • LinearMap.toContinuousLinearMap (spinProjUpOp k)‖ :=
            norm_add_le _ _
        _ ≤ 1 + (‖c‖ * (1 / ‖w k - (uTilde - n) - c‖)) * 1 := by
            rw [norm_smul, norm_div, div_eq_mul_one_div]
            gcongr; exact norm_spinProjUpOp_le_one k
        _ ≤ 1 + ‖c‖ * B := by
            rw [mul_one]; gcongr
  have hS_all : ∀ ks : List (Fin N), ∀ a b : Fin 2,
      ‖LinearMap.toContinuousLinearMap (subMono w (uTilde - n) c ks a b)‖ ≤
        (2 * D) ^ ks.length := by
    intro ks; induction ks with
    | nil =>
      intro a b; rw [subMono_nil]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.one_apply_eq, List.length_nil, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · simp [Matrix.one_apply_ne hab]
    | cons k ks ih =>
      intro a b; rw [subMono_cons, Matrix.mul_apply, map_sum]
      calc ‖∑ d : Fin 2, LinearMap.toContinuousLinearMap
              (laxMatrix (w k) (uTilde - n) c k a d * subMono w (uTilde - n) c ks d b)‖
          ≤ ∑ d : Fin 2, ‖LinearMap.toContinuousLinearMap (laxMatrix (w k) (uTilde - n) c k a d)‖ *
              ‖LinearMap.toContinuousLinearMap (subMono w (uTilde - n) c ks d b)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
            rw [Module.End.mul_eq_comp, LinearMap.toContinuousLinearMap_comp]
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ∑ _d : Fin 2, D * (2 * D) ^ ks.length :=
            Finset.sum_le_sum fun d _ ↦ mul_le_mul (hL_all k a d) (ih d b) (norm_nonneg _)
              (by positivity)
        _ = (2 * D) ^ (k :: ks).length := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              List.length_cons, pow_succ']; ring
  have hS_off : ∀ ks : List (Fin N), ∀ a b : Fin 2, a ≠ b →
      ‖LinearMap.toContinuousLinearMap (subMono w (uTilde - n) c ks a b)‖ ≤
        ((ks.length : ℝ) * A * (2 * D) ^ ks.length) / r := by
    intro ks; induction ks with
    | nil =>
      intro a b hab; rw [subMono_nil, Matrix.one_apply_ne hab]; simp
    | cons k ks ih =>
      intro a b hab; rw [subMono_cons, Matrix.mul_apply, Fin.sum_univ_two, map_add]
      have hterm : ∀ d : Fin 2,
          ‖LinearMap.toContinuousLinearMap
              (laxMatrix (w k) (uTilde - n) c k a d * subMono w (uTilde - n) c ks d b)‖ ≤
            ‖LinearMap.toContinuousLinearMap (laxMatrix (w k) (uTilde - n) c k a d)‖ *
              ‖LinearMap.toContinuousLinearMap (subMono w (uTilde - n) c ks d b)‖ := fun d ↦ by
        rw [Module.End.mul_eq_comp, LinearMap.toContinuousLinearMap_comp]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      fin_cases a <;> fin_cases b <;> dsimp only
      · exact (hab rfl).elim
      · have t0 := (hterm 0).trans
          (mul_le_mul (hL_all k 0 0) (ih 0 1 h01) (norm_nonneg _) (by positivity))
        have t1 := (hterm 1).trans
          (mul_le_mul (hL_off k h01) (hS_all ks 1 1) (norm_nonneg _) (by positivity))
        have hd2 : D ≤ 2 * D := by linarith
        have h12 : (2 * D) ^ ks.length ≤ (2 * D) * (2 * D) ^ ks.length :=
          le_mul_of_one_le_left (pow_nonneg (by positivity) _) (by linarith)
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ D * ((ks.length : ℝ) * A * (2 * D) ^ ks.length / r) +
                (A / r) * (2 * D) ^ ks.length := add_le_add t0 t1
          _ ≤ (2 * D) * ((ks.length : ℝ) * A * (2 * D) ^ ks.length / r) +
                (A / r) * ((2 * D) * (2 * D) ^ ks.length) := by gcongr
          _ = (((k :: ks).length : ℝ) * A * (2 * D) ^ (k :: ks).length) / r := by
              rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ']; ring
      · have t0 := (hterm 0).trans
          (mul_le_mul (hL_off k h01.symm) (hS_all ks 0 0) (norm_nonneg _) (by positivity))
        have t1 := (hterm 1).trans
          (mul_le_mul (hL_all k 1 1) (ih 1 0 h01.symm) (norm_nonneg _) (by positivity))
        have hd2 : D ≤ 2 * D := by linarith
        have h12 : (2 * D) ^ ks.length ≤ (2 * D) * (2 * D) ^ ks.length :=
          le_mul_of_one_le_left (pow_nonneg (by positivity) _) (by linarith)
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (A / r) * (2 * D) ^ ks.length +
                D * ((ks.length : ℝ) * A * (2 * D) ^ ks.length / r) := add_le_add t0 t1
          _ ≤ (A / r) * ((2 * D) * (2 * D) ^ ks.length) +
                (2 * D) * ((ks.length : ℝ) * A * (2 * D) ^ ks.length / r) := by gcongr
          _ = (((k :: ks).length : ℝ) * A * (2 * D) ^ (k :: ks).length) / r := by
              rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ']; ring
      · exact (hab rfl).elim
  simpa [abaB_def, subMono_finRange, List.length_finRange, A, D, r] using
    hS_off (List.finRange N) 0 1 (by decide)

end XXXSpinChain
end
