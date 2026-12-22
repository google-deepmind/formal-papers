/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Noor's Logarithm Sequence, Invariant Subspace, and Mellin–Zeta Orthogonality

This module develops Noor's logarithmic Hardy-space sequence $h_k \in H^2(\mathbb{D})$, its
$\mathcal{W}$-invariant span $\mathcal{N}$, and the Mellin–zeta orthogonality pairing on
$\mathrm{Re}(s) > 1 / 2$ ($s \ne 1$), proved under standard Lean axioms:

* **Noor's logarithm sequence** `PaperLib.HardySpace.noorLog`: Maclaurin coefficients
  `noorLogCoeff k n` $= H_n - H_{\lfloor n / k \rfloor} - \log k$, explicit $O_k((n + 1)^{-1})$
  decay (`abs_noorLogCoeff_le`), principal-branch disc-function formulas (`diskFunction_noorLog`
  and `diskFunction_noorLog_eq_sub_log`), and the multiplicative cocycle law
  $W_j h_k = h_{j k} - h_j$ (`noorOp_noorLog`).
* **Noor's invariant subspace** `PaperLib.HardySpace.noorSpan`: invariance under Noor's weighted
  composition semigroup $\{W_n : n \in \mathbb{N}_+\}$ and equivalence between existence of a
  $\mathcal{W}$-cyclic vector in $\overline{\mathcal{N}}$ and $\overline{\mathcal{N}} = H^2$
  (`exists_mem_topologicalClosure_noorSpan_cyclic_iff`).
* **Mellin–zeta test vectors and unconditional necessity**: test vectors
  `PaperLib.HardySpace.zetaTestHardy` ($g_s \in H^2$ for $\mathrm{Re}(s) > 1 / 2$, $s \ne 1$), the
  exact pairing identity $\langle g_s, h_k \rangle = -\frac{1 - k^{1 - s}}{1 - s}\,\zeta(s)$
  (`inner_zetaTestHardy_noorLog`), unconditional proof that $\overline{\mathcal{N}} = H^2$ implies
  `RiemannHypothesis` (`riemannHypothesis_of_noorSpan_topologicalClosure_eq_top`), and
  unconditional non-completeness of $\{h_1\}$ and of geometric progressions $\{h_{q^{m + 1}}\}$
  ($q \ge 2$, including dyadic $q = 2$).

## Main declarations

* `PaperLib.HardySpace.noorLogCoeff`, `PaperLib.HardySpace.noorLog`: Noor's logarithmic sequence
  $h_k \in H^2(\mathbb{D})$.
* `PaperLib.HardySpace.one_sub_pow_mem_slitPlane_of_norm_lt_one`,
  `PaperLib.HardySpace.noorLogArg_mem_slitPlane`,
  `PaperLib.HardySpace.log_div_one_sub_pow_eq`,
  `PaperLib.HardySpace.diskFunction_noorLog`, `PaperLib.HardySpace.noorOp_noorLog`: slit-plane
  membership, principal-branch logarithm decomposition, closed-form holomorphic disc formula, and
  semigroup cocycle law.
* `PaperLib.HardySpace.noorSpan`,
  `PaperLib.HardySpace.exists_mem_topologicalClosure_noorSpan_cyclic_iff`:
  Noor's span $\mathcal{N}$ and equivalence of $\mathcal{W}$-cyclicity in $\overline{\mathcal{N}}$
  with $\overline{\mathcal{N}} = \top$.
* `PaperLib.HardySpace.zetaTestCoeff`, `PaperLib.HardySpace.zetaTestHardy`: Mellin–zeta test
  vectors $g_s \in H^2(\mathbb{D})$.
* `PaperLib.HardySpace.inner_zetaTestHardy_noorLog`: exact zeta pairing on
  $\mathrm{Re}(s) > 1 / 2$, $s \ne 1$.
* `PaperLib.HardySpace.riemannHypothesis_of_noorSpan_topologicalClosure_eq_top`: unconditional
  implication $\overline{\mathcal{N}} = \top \implies \mathrm{RH}$.
* `PaperLib.HardySpace.geometricNoorSpan_topologicalClosure_ne_top`,
  `PaperLib.HardySpace.dyadicNoorSpan_topologicalClosure_ne_top`: geometric and dyadic
  non-completeness in $H^2(\mathbb{D})$.

## References

* B. Nyman, *On the one-dimensional translation group and semi-group in certain function spaces*,
  Ph.D. thesis, University of Uppsala (1950).
* A. Beurling, *A closure problem related to the Riemann zeta-function*,
  Proc. Natl. Acad. Sci. U.S.A. (1955), DOI `10.1073/pnas.41.5.312`.
* L. Báez-Duarte, *A strengthening of the Nyman–Beurling criterion for the Riemann hypothesis*,
  Atti Accad. Naz. Lincei Cl. Sci. Fis. Mat. Natur. Rend. Lincei (9) Mat. Appl. 14 (2003).
* B. Bagchi, *On Nyman, Beurling and Baez-Duarte's Hilbert space reformulation of the Riemann
  hypothesis*, Proc. Indian Acad. Sci. Math. Sci. (2006), DOI `10.1007/bf02829783`.
* S. Waleed Noor, *A Hardy space analysis of the Báez-Duarte criterion for the RH*,
  Adv. Math. (2019), DOI `10.1016/j.aim.2019.04.064`.
* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule TauCeti Topology
open TauCeti.HardySpace
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.HardySpace

/-! ### Noor's logarithm sequence and principal-branch disc formula -/

section NoorLog

/-- Maclaurin coefficient $H_n - H_{\lfloor n / k \rfloor} - \log k$ of Noor's $k$-th logarithmic
function ($0$ by convention at $k = 0$). -/
def noorLogCoeff (k n : ℕ) : ℝ :=
  if k = 0 then 0
  else (∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) -
    (∑ j ∈ Finset.Icc 1 (n / k), (j : ℝ)⁻¹) - Real.log k

/-- Explicit definition of `PaperLib.HardySpace.noorLogCoeff`. -/
theorem noorLogCoeff_def (k n : ℕ) :
    noorLogCoeff k n =
      if k = 0 then 0
      else (∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) -
        (∑ j ∈ Finset.Icc 1 (n / k), (j : ℝ)⁻¹) - Real.log k := (rfl)

/-- At $k = 0$, `noorLogCoeff 0 n = 0` for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem noorLogCoeff_zero_left (n : ℕ) : noorLogCoeff 0 n = 0 := (rfl)

/-- At $k = 1$, `noorLogCoeff 1 n = 0` for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem noorLogCoeff_one_left (n : ℕ) : noorLogCoeff 1 n = 0 := by
  simp [noorLogCoeff]

/-- Harmonic-number difference formula for `PaperLib.HardySpace.noorLogCoeff` when $k \ne 0$. -/
theorem noorLogCoeff_of_ne_zero {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    noorLogCoeff k n =
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) -
        (∑ j ∈ Finset.Icc 1 (n / k), (j : ℝ)⁻¹) - Real.log k := by
  rw [noorLogCoeff, ite_eq_right hk]

/-- Constant Maclaurin term `noorLogCoeff k 0 = -Real.log k` for every $k \ne 0$. -/
theorem noorLogCoeff_zero_right {k : ℕ} (hk : k ≠ 0) :
    noorLogCoeff k 0 = -Real.log k := by
  simp [noorLogCoeff_of_ne_zero hk]

private def eulerTerm (i : ℕ) : ℝ :=
  ((i : ℝ) + 1)⁻¹ - (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1))

private lemma eulerTerm_nonneg (i : ℕ) : 0 ≤ eulerTerm i := by
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hdiv_pos : (0 : ℝ) < ((i : ℝ) + 2) / ((i : ℝ) + 1) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div (by positivity) hi1.ne'] at hlog
  have hsub : ((i : ℝ) + 2) / ((i : ℝ) + 1) - 1 = ((i : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [hsub] at hlog
  dsimp only [eulerTerm]
  linarith

private lemma eulerTerm_le (i : ℕ) :
    eulerTerm i ≤ ((i : ℝ) + 1)⁻¹ - ((i : ℝ) + 2)⁻¹ := by
  have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hdiv_pos : (0 : ℝ) < ((i : ℝ) + 1) / ((i : ℝ) + 2) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div (by positivity) hi2.ne'] at hlog
  have hsub : ((i : ℝ) + 1) / ((i : ℝ) + 2) - 1 = -(((i : ℝ) + 2)⁻¹) := by
    field_simp
    ring
  rw [hsub] at hlog
  dsimp only [eulerTerm]
  linarith

private lemma summable_eulerTerm : Summable eulerTerm := by
  refine summable_of_sum_range_le eulerTerm_nonneg (c := 1) fun m ↦ ?_
  calc
    ∑ i ∈ Finset.range m, eulerTerm i
        ≤ ∑ i ∈ Finset.range m, (((i : ℝ) + 1)⁻¹ - ((i : ℝ) + 2)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ eulerTerm_le i
    _ = 1 - ((m : ℝ) + 1)⁻¹ := by
          have h := Finset.sum_range_sub' (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) m
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h
    _ ≤ 1 := sub_le_self 1 (by positivity)

private lemma sum_Icc_one_inv_eq_range (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ = ∑ i ∈ Finset.range m, ((i : ℝ) + 1)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ, ih]
    push_cast
    rfl

private lemma abs_harmonic_sub_log_sub_tsum_le (m : ℕ) :
    |(∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹) - Real.log ((m : ℝ) + 1) - ∑' i : ℕ, eulerTerm i| ≤
      ((m : ℝ) + 1)⁻¹ := by
  have hsum_eq : ∑ i ∈ Finset.range m, eulerTerm i =
      (∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹) - Real.log ((m : ℝ) + 1) := by
    dsimp only [eulerTerm]
    rw [Finset.sum_sub_distrib, ← sum_Icc_one_inv_eq_range]
    have ht := Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i : ℝ) + 1)) m
    have hlog : ∑ i ∈ Finset.range m, (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) =
        Real.log ((m : ℝ) + 1) := by
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using ht
    rw [hlog]
  have htail := summable_eulerTerm.sum_add_tsum_nat_add m
  have hdiff : (∑' i : ℕ, eulerTerm i) -
      ((∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹) - Real.log ((m : ℝ) + 1)) =
      ∑' i : ℕ, eulerTerm (i + m) := by
    rw [← hsum_eq, ← htail, add_sub_cancel_left]
  have hnonneg : 0 ≤ ∑' i : ℕ, eulerTerm (i + m) :=
    tsum_nonneg fun i ↦ eulerTerm_nonneg (i + m)
  have htel_hasSum : HasSum (fun i : ℕ ↦ (((i + m : ℕ) : ℝ) + 1)⁻¹ - (((i + m : ℕ) : ℝ) + 2)⁻¹)
      (((m : ℝ) + 1)⁻¹) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hcongr : (fun N : ℕ ↦
          ∑ i ∈ Finset.range N, ((((i + m : ℕ) : ℝ) + 1)⁻¹ - (((i + m : ℕ) : ℝ) + 2)⁻¹)) =
          fun N : ℕ ↦ ((m : ℝ) + 1)⁻¹ - (((N + m : ℕ) : ℝ) + 1)⁻¹ := by
        ext N
        have ht := Finset.sum_range_sub' (fun i : ℕ ↦ (((i + m : ℕ) : ℝ) + 1)⁻¹) N
        rw [Nat.zero_add] at ht
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans ht
        push_cast
        ring_nf
      rw [hcongr]
      have hzero : Tendsto (fun N : ℕ ↦ (((N + m : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine (h1.comp (tendsto_add_atTop_nat m)).congr fun N ↦ ?_
        simp [Function.comp_apply, one_div]
      simpa using tendsto_const_nhds.sub hzero
    · refine summable_of_sum_range_le (fun i ↦ ?_) (c := ((m : ℝ) + 1)⁻¹) fun N ↦ ?_
      · exact norm_nonneg _
      · have hle : ∀ i : ℕ, 0 ≤ (((i + m : ℕ) : ℝ) + 1)⁻¹ - (((i + m : ℕ) : ℝ) + 2)⁻¹ := fun i ↦
          sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
        have h1 : ∑ i ∈ Finset.range N, ‖(((i + m : ℕ) : ℝ) + 1)⁻¹ - (((i + m : ℕ) : ℝ) + 2)⁻¹‖ =
            ∑ i ∈ Finset.range N, ((((i + m : ℕ) : ℝ) + 1)⁻¹ - (((i + m : ℕ) : ℝ) + 2)⁻¹) :=
          Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hle i)
        rw [h1]
        have ht := Finset.sum_range_sub' (fun i : ℕ ↦ (((i + m : ℕ) : ℝ) + 1)⁻¹) N
        rw [Nat.zero_add] at ht
        have ht' : ∑ i ∈ Finset.range N,
            ((((i + m : ℕ) : ℝ) + 1)⁻¹ - (((i + m : ℕ) : ℝ) + 2)⁻¹) =
            ((m : ℝ) + 1)⁻¹ - (((N + m : ℕ) : ℝ) + 1)⁻¹ :=
          (Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf).trans ht
        rw [ht']
        exact sub_le_self _ (by positivity)
  have hle : ∑' i : ℕ, eulerTerm (i + m) ≤ ((m : ℝ) + 1)⁻¹ := by
    rw [← htel_hasSum.tsum_eq]
    exact (summable_eulerTerm.comp_injective (add_left_injective m)).tsum_le_tsum
      (fun i ↦ eulerTerm_le (i + m)) htel_hasSum.summable
  rw [abs_sub_comm, hdiff, abs_of_nonneg hnonneg]
  exact hle

/-- Explicit uniform $O_k((n + 1)^{-1})$ upper bound on `PaperLib.HardySpace.noorLogCoeff`:
$|c_k(n)| \le \frac{2k}{n + 1}$ for all $k, n \in \mathbb{N}$. -/
theorem abs_noorLogCoeff_le (k n : ℕ) :
    |noorLogCoeff k n| ≤ 2 * (k : ℝ) / ((n : ℝ) + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  rw [noorLogCoeff_of_ne_zero hk]
  set q : ℕ := n / k
  set γ : ℝ := ∑' i : ℕ, eulerTerm i
  have hn_lt : n < k * (q + 1) := by
    have hdiv := Nat.div_add_mod n k
    have hmod := Nat.mod_lt n hk_pos
    dsimp only [q]
    nlinarith
  have hn1_le : n + 1 ≤ k * (q + 1) := hn_lt
  have hle_real : (n : ℝ) + 1 ≤ (k : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hn1_le
  have hhi_real : (k : ℝ) * ((q : ℝ) + 1) ≤ ((n : ℝ) + 1) + ((k : ℝ) - 1) := by
    have hle_nat : k * (q + 1) ≤ n + k := by
      have hdiv := Nat.div_add_mod n k
      dsimp only [q]
      rw [Nat.mul_succ]
      omega
    have hr : (k : ℝ) * ((q : ℝ) + 1) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hle_nat
    linarith
  let e₁ : ℝ := (∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) - Real.log ((n : ℝ) + 1) - γ
  let e₂ : ℝ := (∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹) - Real.log ((q : ℝ) + 1) - γ
  let e₃ : ℝ := Real.log ((n : ℝ) + 1) - Real.log ((k : ℝ) * ((q : ℝ) + 1))
  have hdecomp : (∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) -
      (∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹) - Real.log k = e₁ - e₂ + e₃ := by
    have hlog_mul : Real.log ((k : ℝ) * ((q : ℝ) + 1)) =
        Real.log (k : ℝ) + Real.log ((q : ℝ) + 1) :=
      Real.log_mul (by positivity) (by positivity)
    dsimp only [e₁, e₂, e₃]
    linarith
  have he₁ : |e₁| ≤ 1 / ((n : ℝ) + 1) := by
    simpa [e₁, γ, one_div] using abs_harmonic_sub_log_sub_tsum_le n
  have he₂ : |e₂| ≤ (k : ℝ) / ((n : ℝ) + 1) := by
    have hq := abs_harmonic_sub_log_sub_tsum_le q
    have hq' : |e₂| ≤ ((q : ℝ) + 1)⁻¹ := hq
    refine hq'.trans ?_
    have hpos_q : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hpos_q hpos_n]
    linarith
  have he₃ : |e₃| ≤ ((k : ℝ) - 1) / ((n : ℝ) + 1) := by
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos_kq : (0 : ℝ) < (k : ℝ) * ((q : ℝ) + 1) := by positivity
    have he₃_neg : -e₃ = Real.log (((k : ℝ) * ((q : ℝ) + 1)) / ((n : ℝ) + 1)) := by
      dsimp only [e₃]
      rw [Real.log_div hpos_kq.ne' hpos_n.ne']
      ring
    have hnonneg : 0 ≤ -e₃ := by
      rw [he₃_neg]
      exact Real.log_nonneg ((one_le_div hpos_n).mpr hle_real)
    have hupper : -e₃ ≤ ((k : ℝ) - 1) / ((n : ℝ) + 1) := by
      rw [he₃_neg]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hpos_n.ne']
      exact div_le_div_of_nonneg_right (by linarith) hpos_n.le
    rw [← abs_neg, abs_of_nonneg hnonneg]
    exact hupper
  rw [hdecomp]
  calc
    |e₁ - e₂ + e₃| ≤ |e₁ - e₂| + |e₃| := abs_add_le _ _
    _ ≤ |e₁| + |e₂| + |e₃| := by gcongr; exact abs_sub _ _
    _ ≤ 1 / ((n : ℝ) + 1) + (k : ℝ) / ((n : ℝ) + 1) + ((k : ℝ) - 1) / ((n : ℝ) + 1) := by
          gcongr
    _ = 2 * (k : ℝ) / ((n : ℝ) + 1) := by ring

/-- Noor's coefficient sequence `(noorLogCoeff k n)` belongs to $\ell^2(\mathbb{N})$. -/
theorem memℓp_noorLogCoeff (k : ℕ) :
    Memℓp (fun n : ℕ ↦ (noorLogCoeff k n : ℂ)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs]
  have hp2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun n ↦ ?_
    simp [one_div]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (hp2.mul_left ((2 * (k : ℝ)) ^ 2))
  have hb := abs_noorLogCoeff_le k n
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [div_pow] at hsq
  simpa [div_eq_mul_inv, mul_one] using hsq

/-- Noor's $k$-th logarithmic function $h_k \in H^2(\mathbb{D})$, whose $n$-th Hardy basis
coordinate is $H_n - H_{\lfloor n / k \rfloor} - \log k$ ($0$ for $k \in \{0, 1\}$). -/
def noorLog (k : ℕ) : HardySpace :=
  hardyBasis.repr.symm ⟨fun n : ℕ ↦ (noorLogCoeff k n : ℂ), memℓp_noorLogCoeff k⟩

/-- Explicit definition of `PaperLib.HardySpace.noorLog` via `hardyBasis.repr.symm`. -/
theorem noorLog_def (k : ℕ) :
    noorLog k =
      hardyBasis.repr.symm ⟨fun n : ℕ ↦ (noorLogCoeff k n : ℂ), memℓp_noorLogCoeff k⟩ := (rfl)

/-- Hardy-basis coordinates of `PaperLib.HardySpace.noorLog`. -/
@[simp, grind =] theorem hardyBasis_repr_noorLog (k n : ℕ) :
    hardyBasis.repr (noorLog k) n = (noorLogCoeff k n : ℂ) := by
  simp [noorLog]

/-- At $k = 0$, `noorLog 0 = 0`. -/
@[simp, grind =] theorem noorLog_zero : noorLog 0 = 0 := by
  apply hardyBasis.repr.injective
  ext n
  simp

/-- At $k = 1$, `noorLog 1 = 0`. -/
@[simp, grind =] theorem noorLog_one : noorLog 1 = 0 := by
  apply hardyBasis.repr.injective
  ext n
  simp

/-- For every integer $k \ge 2$, `noorLog k` is nonzero in `TauCeti.HardySpace`. -/
theorem noorLog_ne_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) : noorLog k ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : HardySpace ↦ hardyBasis.repr f 0) h0
  simp only [hardyBasis_repr_noorLog, noorLogCoeff_zero_right (by omega : k ≠ 0), map_zero,
    FunLike.coe_zero, Pi.zero_apply, Complex.ofReal_neg, neg_eq_zero, Complex.ofReal_eq_zero] at hc
  exact (Real.log_pos (by exact_mod_cast hk : (1 : ℝ) < k)).ne' hc

private lemma noorLogCoeff_succ_sub (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    noorLogCoeff k (r + 1) - noorLogCoeff k r =
      ((r + 1 : ℕ) : ℝ)⁻¹ -
        if k ∣ r + 1 then (((r + 1) / k : ℕ) : ℝ)⁻¹ else 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [noorLogCoeff_of_ne_zero hk0, noorLogCoeff_of_ne_zero hk0,
    Finset.sum_Icc_succ_top (Nat.succ_pos r)]
  by_cases hdvd : k ∣ r + 1
  · obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hdiv1 : (r + 1) / k = j + 1 := by
      rw [hm, Nat.mul_div_right _ (by omega : 0 < k)]
    have hdiv0 : r / k = j := by
      have hr : r = k * j + (k - 1) := by
        rw [Nat.mul_succ] at hm
        omega
      rw [hr, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (by omega : k - 1 < k),
        add_zero]
    rw [ite_eq_left ⟨j + 1, hm⟩, hdiv1, hdiv0, Finset.sum_Icc_succ_top (Nat.succ_pos j)]
    ring
  · have hmod_ne : (r + 1) % k ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hdiv_eq : (r + 1) / k = r / k := by
      have hdiv := Nat.div_add_mod (r + 1) k
      have hlt := Nat.mod_lt (r + 1) (by omega : 0 < k)
      set q := (r + 1) / k
      set rem := (r + 1) % k
      have hr : r = k * q + (rem - 1) := by omega
      rw [hr, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (by omega : rem - 1 < k),
        add_zero]
    rw [ite_eq_right hdvd, hdiv_eq]
    ring

/-- Decomposed disc-function formula for `PaperLib.HardySpace.noorLog` ($k \ge 1$, $\|z\| < 1$):
$(h_k)(z) = (1 - z)^{-1}(\log(1 - z^k) - \log(1 - z) - \log k)$. -/
theorem diskFunction_noorLog_eq_sub_log {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    (noorLog k).diskFunction z =
      (1 - z)⁻¹ * (Complex.log (1 - z ^ k) - Complex.log (1 - z) - Real.log k) := by
  have hz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz
    exact lt_irrefl 1 hz
  have hzk : ‖z ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  let F : HardySpace := (ContinuousLinearMap.id ℂ HardySpace - hardyShift) (noorLog k)
  have hF_disk : F.diskFunction z = (1 - z) * (noorLog k).diskFunction z := by
    have hF_eq : F = noorLog k + (-1 : ℂ) • hardyShift (noorLog k) := by
      dsimp only [F]
      rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg, ← neg_one_smul ℂ]
    rw [hF_eq, diskFunction_add _ _ hz, diskFunction_smul, diskFunction_hardyShift _ hz]
    ring
  suffices hF_val : F.diskFunction z =
      Complex.log (1 - z ^ k) - Complex.log (1 - z) - Real.log k by
    rw [← hF_val, hF_disk, inv_mul_cancel_left₀ hz_ne]
  have hF_coeff0 : AddCircle.fourierCoeff (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (0 : ℕ) =
      -(Real.log k : ℂ) := by
    rw [← hardyBasis_repr]
    dsimp only [F]
    rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
      hardyBasis_repr_noorLog, noorLogCoeff_zero_right (by omega : k ≠ 0),
      hardyBasis_repr, coe_hardyShift_apply, fourierCoeff_fourierLp_smul,
      TauCeti.HardySpace.fourierCoeff_eq_zero _ (by omega)]
    simp
  have hF_coeff_succ : ∀ r : ℕ,
      AddCircle.fourierCoeff (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (r + 1 : ℕ) =
        ((r + 1 : ℕ) : ℂ)⁻¹ -
          if k ∣ r + 1 then (((r + 1) / k : ℕ) : ℂ)⁻¹ else 0 := fun r ↦ by
    rw [← hardyBasis_repr]
    dsimp only [F]
    rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
      hardyBasis_repr_noorLog, hardyBasis_repr, coe_hardyShift_apply,
      fourierCoeff_fourierLp_smul]
    have hshift : AddCircle.fourierCoeff ((noorLog k : HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (((r + 1 : ℕ) : ℤ) - 1) =
        (noorLogCoeff k r : ℂ) := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hardyBasis_repr,
        hardyBasis_repr_noorLog]
    rw [hshift, ← Complex.ofReal_sub, noorLogCoeff_succ_sub k hk r]
    split_ifs <;> simp
  have hlog1 : HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℂ)⁻¹ * z ^ (r + 1)) (-Complex.log (1 - z)) :=
    (Complex.hasSum_taylorSeries_neg_log' hz).congr_fun fun r ↦ by
      simp [div_eq_inv_mul]
  have hlogk : HasSum (fun r : ℕ ↦
      (if k ∣ r + 1 then (((r + 1) / k : ℕ) : ℂ)⁻¹ else 0) * z ^ (r + 1))
      (-Complex.log (1 - z ^ k)) := by
    have hinj : Function.Injective (fun j : ℕ ↦ k * (j + 1) - 1) := by
      intro i j hij
      dsimp only at hij
      have h1 : 1 ≤ k * (i + 1) := Nat.mul_pos (by omega) (Nat.succ_pos i)
      have h2 : 1 ≤ k * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
      have heq : k * (i + 1) = k * (j + 1) := by omega
      exact Nat.succ_injective (mul_left_cancel₀ (by omega : k ≠ 0) heq)
    have hcomp : HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ)⁻¹ * (z ^ k) ^ (j + 1))
        (-Complex.log (1 - z ^ k)) :=
      (Complex.hasSum_taylorSeries_neg_log' hzk).congr_fun fun j ↦ by
        simp [div_eq_inv_mul]
    refine (hinj.hasSum_iff ?_).mp (hcomp.congr_fun fun j ↦ ?_)
    · intro r hr
      have hndvd : ¬ (k ∣ r + 1) := by
        rintro ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          rw [this, mul_zero] at hm
          omega
        refine hr ⟨m - 1, ?_⟩
        dsimp only
        rw [Nat.sub_add_cancel hm1, ← hm, Nat.add_sub_cancel]
      rw [ite_eq_right hndvd, zero_mul]
    · dsimp only [Function.comp_apply]
      have hpos : 1 ≤ k * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
      have h1 : k * (j + 1) - 1 + 1 = k * (j + 1) := Nat.sub_add_cancel hpos
      rw [h1, ite_eq_left ⟨j + 1, rfl⟩, Nat.mul_div_right _ (by omega : 0 < k), pow_mul]
  have htail : HasSum (fun r : ℕ ↦
      AddCircle.fourierCoeff (F : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) (r + 1 : ℕ) * z ^ (r + 1))
      (Complex.log (1 - z ^ k) - Complex.log (1 - z)) := by
    have hsub : -Complex.log (1 - z) - -Complex.log (1 - z ^ k) =
        Complex.log (1 - z ^ k) - Complex.log (1 - z) := by ring
    rw [← hsub]
    refine (hlog1.sub hlogk).congr_fun fun r ↦ ?_
    rw [hF_coeff_succ r, sub_mul]
  have hfull : HasSum (fun n : ℕ ↦
      AddCircle.fourierCoeff (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n * z ^ n)
      (Complex.log (1 - z ^ k) - Complex.log (1 - z) - Real.log k) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, hF_coeff0, pow_zero, mul_one]
    convert htail using 1
    ring
  exact (F.hasSum_diskFunction hz).unique hfull

/-- For every $k \ge 1$ and $z$ in the open unit disc, $1 - z^k$ lies in the slit plane
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem one_sub_pow_mem_slitPlane_of_norm_lt_one {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ^ k ∈ Complex.slitPlane := by
  have hzk : ‖z ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  exact Complex.one_sub_mem_slitPlane_of_norm_lt_one hzk

private lemma exp_sub_log_eq_and_im_bounds {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    let w : ℂ := Complex.log (1 - z ^ k) - Complex.log (1 - z) - (Real.log k : ℂ)
    Complex.exp w = (1 - z ^ k) / ((k : ℂ) * (1 - z)) ∧ -Real.pi < w.im ∧ w.im < Real.pi := by
  have hzk : ‖z ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hre1 : 0 < (1 - z).re := by
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hrek : 0 < (1 - z ^ k).re := by
    have hle : (z ^ k).re ≤ ‖z ^ k‖ := Complex.re_le_norm (z ^ k)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hne1 : 1 - z ≠ 0 := fun h ↦ by simp [h] at hre1
  have hnek : 1 - z ^ k ≠ 0 := fun h ↦ by simp [h] at hrek
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have harg1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre1))
  have hargk := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hrek))
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hnek, Complex.exp_log hne1,
      ← Complex.ofReal_exp, Real.exp_log hk_pos, Complex.ofReal_natCast, div_div, mul_comm]
  · simp only [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero]
    linarith
  · simp only [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero]
    linarith

/-- Principal-branch logarithm decomposition
$\log\bigl(\frac{1 - z^k}{k(1 - z)}\bigr) = \log(1 - z^k) - \log(1 - z) - \log k$ for $k \ge 1$
and $\|z\| < 1$. -/
theorem log_div_one_sub_pow_eq {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log ((1 - z ^ k) / ((k : ℂ) * (1 - z))) =
      Complex.log (1 - z ^ k) - Complex.log (1 - z) - Real.log k := by
  obtain ⟨hexp, him_lo, him_hi⟩ := exp_sub_log_eq_and_im_bounds hk hz
  rw [← hexp, Complex.log_exp him_lo him_hi.le]

/-- For every $k \ge 1$ and $z$ in the open unit disc, the quotient $\frac{1 - z^k}{k(1 - z)}$
lies in the slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem noorLogArg_mem_slitPlane {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z ^ k) / ((k : ℂ) * (1 - z)) ∈ Complex.slitPlane := by
  obtain ⟨hexp, _, him_hi⟩ := exp_sub_log_eq_and_im_bounds hk hz
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩
  · rw [← Complex.log_im, log_div_one_sub_pow_eq hk hz]
    exact him_hi.ne
  · rw [← hexp]
    exact Complex.exp_ne_zero _

/-- Principal-branch disc-function formula for `PaperLib.HardySpace.noorLog` ($k \ge 1$,
$\|z\| < 1$): $(h_k)(z) = (1 - z)^{-1} \log\bigl(\frac{1 - z^k}{k(1 - z)}\bigr)$. -/
theorem diskFunction_noorLog {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    (noorLog k).diskFunction z =
      (1 - z)⁻¹ * Complex.log ((1 - z ^ k) / ((k : ℂ) * (1 - z))) := by
  rw [diskFunction_noorLog_eq_sub_log hk hz, log_div_one_sub_pow_eq hk hz]

/-- Multiplicative cocycle identity $W_j h_k = h_{j k} - h_j$ ($j \in \mathbb{N}_+$, $k \ge 1$). -/
theorem noorOp_noorLog (j : ℕ+) (k : ℕ) (hk : 1 ≤ k) :
    noorOp j (noorLog k) = noorLog ((j : ℕ) * k) - noorLog (j : ℕ) := by
  apply hardyBasis.repr.injective
  ext n
  have hj0 : (j : ℕ) ≠ 0 := j.ne_zero
  have hk0 : k ≠ 0 := by omega
  have hjk0 : (j : ℕ) * k ≠ 0 := mul_ne_zero hj0 hk0
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, hardyBasis_repr_noorOp,
    hardyBasis_repr_noorLog, ← Complex.ofReal_sub]
  congr 1
  rw [noorLogCoeff_of_ne_zero hk0, noorLogCoeff_of_ne_zero hjk0, noorLogCoeff_of_ne_zero hj0,
    Nat.div_div_eq_div_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  ring

/-- `ℕ+`-indexed specialization of the cocycle identity $W_j h_k = h_{j k} - h_j$. -/
theorem noorOp_noorLog_pnat (j k : ℕ+) :
    noorOp j (noorLog (k : ℕ)) = noorLog ((j : ℕ) * (k : ℕ)) - noorLog (j : ℕ) :=
  noorOp_noorLog j (k : ℕ) k.pos

end NoorLog

/-! ### Noor's invariant subspace and $\mathcal{W}$-cyclicity equivalence -/

section NoorSpan

/-- Noor's subspace $\mathcal{N} = \mathrm{span}_{\mathbb{C}}\{h_k : k \ge 2\} \subseteq
H^2(\mathbb{D})$. -/
def noorSpan : Submodule ℂ HardySpace :=
  Submodule.span ℂ (Set.range fun k : {k : ℕ // 2 ≤ k} ↦ noorLog k.val)

/-- Explicit definition of `PaperLib.HardySpace.noorSpan`. -/
theorem noorSpan_def :
    noorSpan = Submodule.span ℂ (Set.range fun k : {k : ℕ // 2 ≤ k} ↦ noorLog k.val) := (rfl)

/-- Including $k = 1$ leaves `noorSpan` unchanged since $h_1 = 0$. -/
theorem noorSpan_eq_span_Ici_one :
    noorSpan = Submodule.span ℂ ((fun k : ℕ ↦ noorLog k) '' Set.Ici 1) := by
  rw [noorSpan_def]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact Submodule.subset_span ⟨k, by dsimp [Set.Ici]; omega, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hk) with rfl | hk2
    · simp
    · exact Submodule.subset_span ⟨⟨k, hk2⟩, rfl⟩

/-- Every $h_k$ with $k \ge 1$ belongs to `PaperLib.HardySpace.noorSpan`. -/
theorem noorLog_mem_noorSpan {k : ℕ} (hk : 1 ≤ k) : noorLog k ∈ noorSpan := by
  rw [noorSpan_eq_span_Ici_one]
  exact Submodule.subset_span ⟨k, hk, rfl⟩

/-- `PaperLib.HardySpace.noorSpan` is invariant under every operator $W_n$ in Noor's semigroup. -/
theorem noorOp_mem_noorSpan (n : ℕ+) {f : HardySpace} (hf : f ∈ noorSpan) :
    noorOp n f ∈ noorSpan := by
  rw [noorSpan_def] at hf
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hx
    rw [noorOp_noorLog n k (by omega)]
    exact noorSpan.sub_mem
      (noorLog_mem_noorSpan (Nat.mul_pos n.pos (by omega)))
      (noorLog_mem_noorSpan n.pos)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact noorSpan.add_mem hx hy
  | smul c _ _ hx => rw [map_smul]; exact noorSpan.smul_mem c hx

/-- The union of all semigroup images $W_n(\mathcal{N})$ over $n \in \mathbb{N}_+$ equals
$\mathcal{N}$. -/
theorem iUnion_image_noorOp_noorSpan :
    (⋃ n : ℕ+, (noorOp n) '' (noorSpan : Set HardySpace)) = (noorSpan : Set HardySpace) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨n, rfl⟩, f, hf, rfl⟩
    exact noorOp_mem_noorSpan n hf
  · intro f hf
    refine Set.mem_iUnion.mpr ⟨1, f, hf, ?_⟩
    simp

/-- The norm closure $\overline{\mathcal{N}}$ is invariant under every operator $W_n$. -/
theorem noorOp_mem_topologicalClosure_noorSpan (n : ℕ+) {f : HardySpace}
    (hf : f ∈ noorSpan.topologicalClosure) :
    noorOp n f ∈ noorSpan.topologicalClosure := by
  have hle : noorSpan.topologicalClosure ≤
      noorSpan.topologicalClosure.comap (noorOp n).toLinearMap :=
    Submodule.topologicalClosure_minimal (s := noorSpan)
      (t := noorSpan.topologicalClosure.comap (noorOp n).toLinearMap)
      (fun g hg ↦ Submodule.le_topologicalClosure _ (noorOp_mem_noorSpan n hg))
      ((Submodule.isClosed_topologicalClosure _).preimage (noorOp n).continuous)
  exact hle hf

/-- Existence of a $\mathcal{W}$-cyclic vector inside $\overline{\mathcal{N}}$ is equivalent to
$\overline{\mathcal{N}} = H^2(\mathbb{D})$. -/
theorem exists_mem_topologicalClosure_noorSpan_cyclic_iff :
    (∃ f ∈ noorSpan.topologicalClosure,
      (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n f)).topologicalClosure = ⊤) ↔
      noorSpan.topologicalClosure = ⊤ := by
  constructor
  · rintro ⟨f, hf, hcyc⟩
    have hsub : Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n f) ≤
        noorSpan.topologicalClosure := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact noorOp_mem_topologicalClosure_noorSpan n hf
    have hcl := Submodule.topologicalClosure_minimal (s := Submodule.span ℂ
        (Set.range fun n : ℕ+ ↦ noorOp n f)) (t := noorSpan.topologicalClosure)
      hsub (Submodule.isClosed_topologicalClosure _)
    rw [hcyc] at hcl
    exact top_unique hcl
  · intro htop
    refine ⟨oneSubShiftVec, ?_, topologicalClosure_span_noorOp_oneSubShiftVec⟩
    rw [htop]
    trivial

end NoorSpan

/-! ### Mellin–zeta test vectors, exact pairing, necessity of RH, and geometric non-completeness -/

section ZetaPairing

/-- $n$-th Hardy-basis coordinate of the Mellin–zeta test vector $g_s$ ($\mathrm{Re}(s) > 1 / 2$,
$s \ne 1$; $0$ outside that domain). -/
def zetaTestCoeff (s : ℂ) (n : ℕ) : ℂ :=
  if 1 / 2 < s.re ∧ s ≠ 1 then
    star (((n + 1 : ℂ) ^ (1 - s) - if n = 0 then 0 else (n : ℂ) ^ (1 - s)) / (1 - s))
  else 0

/-- Explicit definition of `PaperLib.HardySpace.zetaTestCoeff`. -/
theorem zetaTestCoeff_def (s : ℂ) (n : ℕ) :
    zetaTestCoeff s n =
      if 1 / 2 < s.re ∧ s ≠ 1 then
        star (((n + 1 : ℂ) ^ (1 - s) - if n = 0 then 0 else (n : ℂ) ^ (1 - s)) / (1 - s))
      else 0 := (rfl)

private lemma ofReal_cpow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.ofReal_log hx.le]

private lemma norm_cpow_diff_div_le {s : ℂ} (hs_pos : 0 < s.re) (hs_ne : s ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)‖ ≤ (n : ℝ) ^ (-s.re) := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne.symm
  let φ : ℝ → ℂ := fun t ↦ Complex.exp ((Real.log t : ℂ) * (1 - s)) / (1 - s)
  let φ' : ℝ → ℂ := fun t ↦ Complex.exp ((Real.log t : ℂ) * (1 - s)) * ((t : ℂ)⁻¹)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have hlog : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((t : ℂ)⁻¹) t := by
      simpa using (Real.hasDerivAt_log ht_pos.ne').ofReal_comp
    have hmul : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ) * (1 - s))
        ((t : ℂ)⁻¹ * (1 - s)) t := hlog.mul_const (1 - s)
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((Real.log u : ℂ) * (1 - s)))
        (Complex.exp ((Real.log t : ℂ) * (1 - s)) * ((t : ℂ)⁻¹ * (1 - s))) t := hmul.cexp
    refine (hexp.div_const (1 - s)).congr_deriv ?_
    dsimp only [φ']
    rw [← mul_assoc, mul_div_cancel_right₀ _ h1s]
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), ‖φ' t‖ ≤ (n : ℝ) ^ (-s.re) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    dsimp only [φ']
    rw [norm_mul, Complex.norm_exp, norm_inv, Complex.norm_of_nonneg ht_pos.le]
    have hre : ((Real.log t : ℂ) * (1 - s)).re = Real.log t * (1 - s.re) := by
      simp [Complex.mul_re]
    rw [hre, show t⁻¹ = Real.exp (-Real.log t) by rw [Real.exp_neg, Real.exp_log ht_pos],
      ← Real.exp_add, show Real.log t * (1 - s.re) + -Real.log t = -s.re * Real.log t by ring,
      Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-s.re)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log hn_pos ht.1
    nlinarith
  have hmvt := (convex_Icc (n : ℝ) ((n : ℝ) + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have hφn : φ (n : ℝ) = (n : ℂ) ^ (1 - s) / (1 - s) := by
    dsimp only [φ]
    rw [← ofReal_cpow_eq_exp_mul_log hn_pos, Complex.ofReal_natCast]
  have hφn1 : φ ((n : ℝ) + 1) = (n + 1 : ℂ) ^ (1 - s) / (1 - s) := by
    dsimp only [φ]
    rw [← ofReal_cpow_eq_exp_mul_log hn1_pos]
    push_cast
    rfl
  rw [hφn1, hφn, ← sub_div, add_sub_cancel_left, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

/-- The Mellin–zeta coefficient sequence `zetaTestCoeff s` belongs to $\ell^2(\mathbb{N})$. -/
theorem memℓp_zetaTestCoeff (s : ℂ) : Memℓp (zetaTestCoeff s) 2 := by
  by_cases hs : 1 / 2 < s.re ∧ s ≠ 1
  · refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat]
    rw [← summable_nat_add_iff 1]
    have h2s : 1 < 2 * s.re := by linarith [hs.1]
    have hp : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (2 * s.re))⁻¹) := by
      have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 * s.re))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr h2s
      exact ((summable_nat_add_iff 1).mpr h0).congr fun m ↦ by push_cast; rfl
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hp
    rw [Real.rpow_two]
    have hcoeff : ‖zetaTestCoeff s (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) ^ (-s.re) := by
      rw [zetaTestCoeff_def, ite_eq_left hs, norm_star, ite_eq_right (Nat.succ_ne_zero m)]
      exact norm_cpow_diff_div_le (by linarith [hs.1]) hs.2 (by omega : 1 ≤ m + 1)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcoeff 2
    refine hsq.trans_eq ?_
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_natCast (((m + 1 : ℕ) : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hm_pos.le,
      Nat.cast_ofNat, show -s.re * 2 = -(2 * s.re) by ring, Real.rpow_neg hm_pos.le]
    push_cast
    rfl
  · refine memℓp_gen ?_
    have h0 : (fun n : ℕ ↦ ‖zetaTestCoeff s n‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ 0 := by
      ext n
      rw [zetaTestCoeff_def, ite_eq_right hs, ENNReal.toReal_ofNat]
      simp
    rw [h0]
    exact summable_zero

/-- The Mellin–zeta test vector $g_s \in H^2(\mathbb{D})$ ($\mathrm{Re}(s) > 1 / 2$, $s \ne 1$;
$0$ outside that domain). -/
def zetaTestHardy (s : ℂ) : HardySpace :=
  hardyBasis.repr.symm ⟨zetaTestCoeff s, memℓp_zetaTestCoeff s⟩

/-- Explicit definition of `PaperLib.HardySpace.zetaTestHardy`. -/
theorem zetaTestHardy_def (s : ℂ) :
    zetaTestHardy s = hardyBasis.repr.symm ⟨zetaTestCoeff s, memℓp_zetaTestCoeff s⟩ := (rfl)

/-- Hardy-basis coordinates of `PaperLib.HardySpace.zetaTestHardy`. -/
@[simp, grind =] theorem hardyBasis_repr_zetaTestHardy (s : ℂ) (n : ℕ) :
    hardyBasis.repr (zetaTestHardy s) n = zetaTestCoeff s n := by
  simp [zetaTestHardy]

/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1 / 2$ and $s \ne 1$, the test vector
`zetaTestHardy s` is nonzero in `TauCeti.HardySpace`. -/
theorem zetaTestHardy_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) (hne : s ≠ 1) :
    zetaTestHardy s ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : HardySpace ↦ hardyBasis.repr f 0) h0
  rw [hardyBasis_repr_zetaTestHardy, zetaTestCoeff_def, ite_eq_left ⟨hs, hne⟩,
    ite_eq_left rfl, map_zero hardyBasis.repr, FunLike.coe_zero, Pi.zero_apply] at hc
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, sub_zero, one_div, star_eq_zero,
    inv_eq_zero] at hc
  exact sub_ne_zero.mpr hne.symm hc

private lemma abel_sum_parts {A b : ℕ → ℂ} :
    ∀ N : ℕ, A 0 * b 0 + ∑ n ∈ Finset.range N, (A (n + 1) - A n) * b (n + 1) =
      A N * b N - ∑ n ∈ Finset.range N, A n * (b (n + 1) - b n)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, abel_sum_parts N, Finset.sum_range_succ]
    ring

private lemma sum_range_mul_dvd_succ {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (f : ℕ → M) :
    ∀ m : ℕ, (∑ n ∈ Finset.range (k * m), if k ∣ n + 1 then f ((n + 1) / k - 1) else 0) =
      ∑ j ∈ Finset.range m, f j
  | 0 => by simp
  | m + 1 => by
    have hsplit : ∑ n ∈ Finset.range (k * (m + 1)),
        (if k ∣ n + 1 then f ((n + 1) / k - 1) else 0) =
        (∑ n ∈ Finset.range (k * m), if k ∣ n + 1 then f ((n + 1) / k - 1) else 0) +
          ∑ r ∈ Finset.range k,
            if k ∣ k * m + r + 1 then f ((k * m + r + 1) / k - 1) else 0 := by
      rw [Nat.mul_succ, Finset.sum_range_add]
    rw [hsplit, sum_range_mul_dvd_succ hk f m, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single (k - 1)]
    · have hk1 : k * m + (k - 1) + 1 = k * (m + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [hk1, ite_eq_left ⟨m + 1, rfl⟩, Nat.mul_div_right _ (by omega : 0 < k),
        Nat.add_sub_cancel]
    · intro r hr hne
      have hr_lt : r + 1 < k := by
        have := Finset.mem_range.mp hr
        omega
      have hndvd : ¬ (k ∣ k * m + r + 1) := by
        intro hd
        have hmod := Nat.mod_eq_zero_of_dvd hd
        rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt] at hmod
        omega
      exact ite_eq_right hndvd
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : k - 1 < k)) hmem

private lemma natCast_mul_cpow_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (w : ℂ) :
    (((a * b : ℕ) : ℂ)) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by positivity
  rw [show (((a * b : ℕ) : ℂ)) = (((a * b : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    show (a : ℂ) = ((a : ℝ) : ℂ) from rfl,
    show (b : ℂ) = ((b : ℝ) : ℂ) from rfl,
    ofReal_cpow_eq_exp_mul_log hab_pos, ofReal_cpow_eq_exp_mul_log ha_pos,
    ofReal_cpow_eq_exp_mul_log hb_pos, ← Complex.exp_add]
  congr 1
  rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', Complex.ofReal_add, add_mul]

private lemma inner_zetaTestHardy_noorLog_of_one_lt_re {s : ℂ} (hs1 : 1 < s.re)
    {k : ℕ} (hk : 1 ≤ k) :
    ⟪zetaTestHardy s, noorLog k⟫_ℂ = -((1 - (k : ℂ) ^ (1 - s)) / (1 - s)) * riemannZeta s := by
  have hs_half : 1 / 2 < s.re := by linarith
  have hs_ne : s ≠ 1 := fun h ↦ by simp [h] at hs1
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne.symm
  let A : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)
  let b : ℕ → ℂ := fun n ↦ (noorLogCoeff k n : ℂ)
  let u : ℕ → ℂ := fun n ↦ inner ℂ (hardyBasis.repr (zetaTestHardy s) n)
    (hardyBasis.repr (noorLog k) n)
  have hu_sum : Summable u :=
    lp.summable_inner (hardyBasis.repr (zetaTestHardy s)) (hardyBasis.repr (noorLog k))
  have hinner_eq : ⟪zetaTestHardy s, noorLog k⟫_ℂ = ∑' n : ℕ, u n := by
    rw [← hardyBasis.repr.inner_map_map, lp.inner_eq_tsum]
  have hu0 : u 0 = A 0 * b 0 := by
    dsimp only [u, A, b]
    rw [hardyBasis_repr_zetaTestHardy, hardyBasis_repr_noorLog, RCLike.inner_apply,
      zetaTestCoeff_def, ite_eq_left ⟨hs_half, hs_ne⟩, ite_eq_left rfl, starRingEnd_apply,
      star_star]
    push_cast
    simp [mul_comm]
  have hu_succ : ∀ n : ℕ, u (n + 1) = (A (n + 1) - A n) * b (n + 1) := fun n ↦ by
    dsimp only [u, A, b]
    rw [hardyBasis_repr_zetaTestHardy, hardyBasis_repr_noorLog, RCLike.inner_apply,
      zetaTestCoeff, ite_eq_left ⟨hs_half, hs_ne⟩, ite_eq_right (Nat.succ_ne_zero n),
      starRingEnd_apply, star_star, sub_div, mul_comm]
    push_cast
    rfl
  have hcpow_inv : ∀ r : ℕ, 1 ≤ r →
      ((r : ℂ) ^ (1 - s)) * ((r : ℂ)⁻¹) = 1 / (r : ℂ) ^ s := fun r hr ↦ by
    have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_sub _ _ hr_ne, Complex.cpow_one, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ hr_ne, one_mul, one_div]
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range (k * M + 1), u n =
      A (k * M) * b (k * M) -
        ((1 - s)⁻¹ * ∑ n ∈ Finset.range (k * M), 1 / ((n + 1 : ℕ) : ℂ) ^ s -
          (1 - s)⁻¹ * (k : ℂ) ^ (1 - s) *
            ∑ j ∈ Finset.range M, 1 / ((j + 1 : ℕ) : ℂ) ^ s) := by
    intro M
    rw [Finset.sum_range_succ' u (k * M), hu0]
    have hcongr : ∑ n ∈ Finset.range (k * M), u (n + 1) =
        ∑ n ∈ Finset.range (k * M), (A (n + 1) - A n) * b (n + 1) :=
      Finset.sum_congr rfl fun n _ ↦ hu_succ n
    rw [hcongr, add_comm, abel_sum_parts (k * M)]
    congr 1
    have hdiff_sum : ∑ n ∈ Finset.range (k * M), A n * (b (n + 1) - b n) =
        (∑ n ∈ Finset.range (k * M), (1 - s)⁻¹ * (1 / ((n + 1 : ℕ) : ℂ) ^ s)) -
          ∑ n ∈ Finset.range (k * M),
            if k ∣ n + 1 then
              (1 - s)⁻¹ * (k : ℂ) ^ (1 - s) * (1 / ((((n + 1) / k - 1) + 1 : ℕ) : ℂ) ^ s)
            else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [A, b]
      rw [← Complex.ofReal_sub, noorLogCoeff_succ_sub k hk n, Complex.ofReal_sub,
        Complex.ofReal_inv, Complex.ofReal_natCast, mul_sub]
      congr 1
      · rw [div_eq_mul_inv _ (1 - s), mul_right_comm, mul_comm _ ((1 - s)⁻¹),
          hcpow_inv (n + 1) (by omega)]
      · by_cases hd : k ∣ n + 1
        · obtain ⟨m, hm⟩ := hd
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have : m = 0 := by omega
            rw [this, mul_zero] at hm
            omega
          have hdiv : (n + 1) / k = m := by rw [hm, Nat.mul_div_right _ (by omega : 0 < k)]
          have hm_sub : m - 1 + 1 = m := by omega
          rw [ite_eq_left ⟨m, hm⟩, ite_eq_left ⟨m, hm⟩, hdiv, hm_sub, Complex.ofReal_inv,
            Complex.ofReal_natCast, hm, natCast_mul_cpow_of_pos hk hm1 (1 - s)]
          have hcm := hcpow_inv m hm1
          calc
            (k : ℂ) ^ (1 - s) * (m : ℂ) ^ (1 - s) / (1 - s) * (m : ℂ)⁻¹
                = (1 - s)⁻¹ * (k : ℂ) ^ (1 - s) * ((m : ℂ) ^ (1 - s) * (m : ℂ)⁻¹) := by ring
            _ = (1 - s)⁻¹ * (k : ℂ) ^ (1 - s) * (1 / (m : ℂ) ^ s) := by rw [hcm]
        · simp [ite_eq_right hd]
    rw [hdiff_sum, ← Finset.mul_sum]
    congr 1
    have hreidx := sum_range_mul_dvd_succ hk
      (fun j : ℕ ↦ (1 - s)⁻¹ * (k : ℂ) ^ (1 - s) * (1 / ((j + 1 : ℕ) : ℂ) ^ s)) M
    rw [hreidx, ← Finset.mul_sum]
  have hzeta_sum : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℂ) ^ s) := by
    have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hs1
    have h1 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹) :=
      (summable_nat_add_iff 1).mpr h0
    refine Summable.of_norm_bounded h1 fun j ↦ ?_
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [one_div, norm_inv,
      show ((j + 1 : ℕ) : ℂ) = (((j + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_cpow_eq_exp_mul_log hj_pos, Complex.norm_exp,
      show ((Real.log ((j + 1 : ℕ) : ℝ) : ℂ) * s).re = Real.log ((j + 1 : ℕ) : ℝ) * s.re by
        simp [Complex.mul_re],
      ← Real.rpow_def_of_pos hj_pos]
  have hzeta_eq : (∑' j : ℕ, 1 / ((j + 1 : ℕ) : ℂ) ^ s) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
    exact tsum_congr fun j ↦ by push_cast; rfl
  have hlim_M : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, 1 / ((j + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    rw [← hzeta_eq]
    exact hzeta_sum.hasSum.tendsto_sum_nat
  have hk_atTop : Tendsto (fun M : ℕ ↦ k * M) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M (by omega : 0 < k)) tendsto_id
  have hlim_kM : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (k * M), 1 / ((n + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) := hlim_M.comp hk_atTop
  have hlim_bdy : Tendsto (fun M : ℕ ↦ A (k * M) * b (k * M)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun M : ℕ ↦ ‖1 - s‖⁻¹ * (2 * (k : ℝ) / (((k * M : ℕ) : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ?_
    · dsimp only [A, b]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      have hA_le : ‖((k * M + 1 : ℕ) : ℂ) ^ (1 - s)‖ ≤ 1 := by
        have hpos : (0 : ℝ) < ((k * M + 1 : ℕ) : ℝ) := by positivity
        rw [show ((k * M + 1 : ℕ) : ℂ) = (((k * M + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          ofReal_cpow_eq_exp_mul_log hpos, Complex.norm_exp]
        have hre : ((Real.log ((k * M + 1 : ℕ) : ℝ) : ℂ) * (1 - s)).re =
            Real.log ((k * M + 1 : ℕ) : ℝ) * (1 - s.re) := by simp [Complex.mul_re]
        rw [hre, Real.exp_le_one_iff]
        have hlog_nonneg : 0 ≤ Real.log ((k * M + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.succ_pos (k * M))
        exact mul_nonpos_of_nonneg_of_nonpos hlog_nonneg (by linarith)
      have hb_le := abs_noorLogCoeff_le k (k * M)
      calc
        ‖((k * M + 1 : ℕ) : ℂ) ^ (1 - s)‖ / ‖1 - s‖ * |noorLogCoeff k (k * M)|
            ≤ (1 / ‖1 - s‖) * (2 * (k : ℝ) / (((k * M : ℕ) : ℝ) + 1)) := by
              gcongr
        _ = ‖1 - s‖⁻¹ * (2 * (k : ℝ) / (((k * M : ℕ) : ℝ) + 1)) := by rw [one_div]
    · have h0 : Tendsto (fun N : ℕ ↦ ‖1 - s‖⁻¹ * (2 * (k : ℝ) * (1 / ((N : ℝ) + 1))))
          atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (k : ℝ))).const_mul
          (‖1 - s‖⁻¹)
      refine (h0.comp hk_atTop).congr fun M ↦ ?_
      simp [Function.comp_apply, div_eq_mul_inv]
  have hlim_rhs : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (k * M + 1), u n) atTop
      (𝓝 (-((1 - (k : ℂ) ^ (1 - s)) / (1 - s)) * riemannZeta s)) := by
    simp_rw [hpart]
    have hcomb := hlim_bdy.sub
      ((hlim_kM.const_mul ((1 - s)⁻¹)).sub
        (hlim_M.const_mul ((1 - s)⁻¹ * (k : ℂ) ^ (1 - s))))
    convert hcomb using 2
    field_simp [h1s_ne]
    ring
  have hlim_lhs : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (k * M + 1), u n) atTop
      (𝓝 ⟪zetaTestHardy s, noorLog k⟫_ℂ) := by
    rw [hinner_eq]
    have hk1_atTop : Tendsto (fun M : ℕ ↦ k * M + 1) atTop atTop :=
      tendsto_atTop_mono (fun M ↦ Nat.le_succ_of_le (Nat.le_mul_of_pos_left M (by omega)))
        tendsto_id
    exact hu_sum.hasSum.tendsto_sum_nat.comp hk1_atTop
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma isPreconnected_halfPlane_punctured {σ₀ : ℝ} (hσ : σ₀ ≤ 3 / 4) :
    IsPreconnected {w : ℂ | σ₀ < w.re ∧ w ≠ 1} := by
  let A₁ : Set ℂ := {w : ℂ | 1 < w.re}
  let A₂ : Set ℂ := {w : ℂ | σ₀ < w.re} ∩ {w : ℂ | 0 < w.im}
  let A₃ : Set ℂ := {w : ℂ | σ₀ < w.re} ∩ {w : ℂ | w.im < 0}
  let A₄ : Set ℂ := {w : ℂ | σ₀ < w.re} ∩ {w : ℂ | w.re < 1}
  have hA₁ : Convex ℝ A₁ := convex_halfSpace_gt Complex.reLm.isLinear 1
  have hA₂ : Convex ℝ A₂ := (convex_halfSpace_gt Complex.reLm.isLinear σ₀).inter
    (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hA₃ : Convex ℝ A₃ := (convex_halfSpace_gt Complex.reLm.isLinear σ₀).inter
    (convex_halfSpace_lt Complex.imLm.isLinear 0)
  have hA₄ : Convex ℝ A₄ := (convex_halfSpace_gt Complex.reLm.isLinear σ₀).inter
    (convex_halfSpace_lt Complex.reLm.isLinear 1)
  have h12 : IsPreconnected (A₁ ∪ A₂) :=
    hA₁.isPreconnected.union' ⟨(2 : ℂ) + Complex.I,
      by simp [A₁], ⟨by simp; linarith, by simp⟩⟩ hA₂.isPreconnected
  have h123 : IsPreconnected ((A₁ ∪ A₂) ∪ A₃) :=
    h12.union' ⟨(2 : ℂ) - Complex.I,
      Or.inl (by simp [A₁]), ⟨by simp; linarith, by simp⟩⟩ hA₃.isPreconnected
  have h1234 : IsPreconnected (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) :=
    h123.union' ⟨(7 / 8 : ℂ) + Complex.I,
      Or.inl (Or.inr ⟨by simp; linarith, by simp⟩), ⟨by simp; linarith, by simp; norm_num⟩⟩
      hA₄.isPreconnected
  have hset_eq : (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) = {w : ℂ | σ₀ < w.re ∧ w ≠ 1} := by
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, A₁, A₂, A₃, A₄]
    constructor
    · rintro (((hw | ⟨hw1, hw2⟩) | ⟨hw1, hw2⟩) | ⟨hw1, hw2⟩)
      · exact ⟨by linarith, fun h ↦ by simp [h] at hw⟩
      · exact ⟨hw1, fun h ↦ by simp [h] at hw2⟩
      · exact ⟨hw1, fun h ↦ by simp [h] at hw2⟩
      · exact ⟨hw1, fun h ↦ by simp [h] at hw2⟩
    · rintro ⟨hw_re, hw_ne⟩
      rcases lt_trichotomy w.re 1 with hlt | heq | hgt
      · exact Or.inr ⟨hw_re, hlt⟩
      · rcases lt_trichotomy w.im 0 with him_lt | him_eq | him_gt
        · exact Or.inl (Or.inr ⟨hw_re, him_lt⟩)
        · exfalso
          apply hw_ne
          apply Complex.ext <;> simp [heq, him_eq]
        · exact Or.inl (Or.inl (Or.inr ⟨hw_re, him_gt⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [hset_eq] at h1234

/-- **Exact Mellin–Zeta Pairing Identity.** For every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1 / 2$ and $s \ne 1$, and every integer $k \ge 1$,
$\langle g_s, h_k \rangle = -\frac{1 - k^{1 - s}}{1 - s}\,\zeta(s)$. -/
theorem inner_zetaTestHardy_noorLog {s : ℂ} (hs : 1 / 2 < s.re) (hne : s ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ⟪zetaTestHardy s, noorLog k⟫_ℂ = -((1 - (k : ℂ) ^ (1 - s)) / (1 - s)) * riemannZeta s := by
  let σ₀ : ℝ := min ((1 / 2 + s.re) / 2) (3 / 4)
  have hσ_gt : 1 / 2 < σ₀ := lt_min (by linarith) (by norm_num)
  have hσ_le : σ₀ ≤ 3 / 4 := min_le_right _ _
  have hs_σ : σ₀ < s.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  let term : ℕ → ℂ → ℂ := fun m w ↦
    (((m + 2 : ℕ) : ℂ) ^ (1 - w) - ((m + 1 : ℕ) : ℂ) ^ (1 - w)) / (1 - w) *
      (noorLogCoeff k (m + 1) : ℂ)
  let F : ℂ → ℂ := fun w ↦ (1 - w)⁻¹ * (noorLogCoeff k 0 : ℂ) + ∑' m : ℕ, term m w
  let G : ℂ → ℂ := fun w ↦ -((1 - (k : ℂ) ^ (1 - w)) / (1 - w)) * riemannZeta w
  have hF_eq : ∀ w ∈ U, ⟪zetaTestHardy w, noorLog k⟫_ℂ = F w := by
    rintro w ⟨hw_σ, hw_ne⟩
    have hw_half : 1 / 2 < w.re := hσ_gt.trans hw_σ
    rw [← hardyBasis.repr.inner_map_map, lp.inner_eq_tsum]
    have hsum_lp := lp.summable_inner (𝕜 := ℂ) (hardyBasis.repr (zetaTestHardy w))
      (hardyBasis.repr (noorLog k))
    rw [hsum_lp.tsum_eq_zero_add]
    dsimp only [F]
    congr 1
    · rw [hardyBasis_repr_zetaTestHardy, hardyBasis_repr_noorLog, RCLike.inner_apply,
        zetaTestCoeff_def, ite_eq_left ⟨hw_half, hw_ne⟩, ite_eq_left rfl, starRingEnd_apply,
        star_star]
      simp [one_div, mul_comm]
    · refine tsum_congr fun m ↦ ?_
      dsimp only [term]
      rw [hardyBasis_repr_zetaTestHardy, hardyBasis_repr_noorLog, RCLike.inner_apply,
        zetaTestCoeff, ite_eq_left ⟨hw_half, hw_ne⟩, ite_eq_right (Nat.succ_ne_zero m),
        starRingEnd_apply, star_star, mul_comm]
      push_cast
      ring_nf
  have hF_diff : DifferentiableOn ℂ F U := by
    refine DifferentiableOn.add ?_ ?_
    · refine DifferentiableOn.mul ?_ (differentiableOn_const _)
      exact DifferentiableOn.inv
        ((differentiableOn_const 1).sub differentiableOn_id)
        fun w hw ↦ sub_ne_zero.mpr hw.2.symm
    · have hu_sum : Summable (fun m : ℕ ↦ 2 * (k : ℝ) / ((m + 1 : ℝ) ^ (1 + σ₀))) := by
        have h1σ : 1 < 1 + σ₀ := by linarith
        have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + σ₀))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr h1σ
        have h1 := ((summable_nat_add_iff 1).mpr h0).mul_left (2 * (k : ℝ))
        refine h1.congr fun m ↦ ?_
        push_cast
        rw [div_eq_mul_inv]
      refine Complex.differentiableOn_tsum_of_summable_norm hu_sum (fun m ↦ ?_) hU_open
        fun m w hw ↦ ?_
      · have hcongr : EqOn (fun w : ℂ ↦
            ((Complex.exp ((Real.log ((m + 2 : ℕ) : ℝ) : ℂ) * (1 - w)) -
              Complex.exp ((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) * (1 - w))) / (1 - w)) *
              (noorLogCoeff k (m + 1) : ℂ)) (term m) U := fun w _ ↦ by
          dsimp only [term]
          rw [← ofReal_cpow_eq_exp_mul_log (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ)),
            ← ofReal_cpow_eq_exp_mul_log (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
            Complex.ofReal_natCast, Complex.ofReal_natCast]
        refine DifferentiableOn.congr ?_ hcongr.symm
        refine DifferentiableOn.mul ?_ (differentiableOn_const _)
        refine DifferentiableOn.div ?_
          ((differentiableOn_const 1).sub differentiableOn_id)
          (fun w hw ↦ sub_ne_zero.mpr hw.2.symm)
        exact (((differentiableOn_const _).mul
          ((differentiableOn_const 1).sub differentiableOn_id)).cexp).sub
          (((differentiableOn_const _).mul
            ((differentiableOn_const 1).sub differentiableOn_id)).cexp)
      · dsimp only [term]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm1_eq : (((m + 2 : ℕ) : ℂ) ^ (1 - w) - ((m + 1 : ℕ) : ℂ) ^ (1 - w)) / (1 - w) =
            ((((m + 1 : ℕ) : ℂ) + 1) ^ (1 - w) - ((m + 1 : ℕ) : ℂ) ^ (1 - w)) / (1 - w) := by
          push_cast; ring_nf
        rw [hm1_eq]
        have h1 := norm_cpow_diff_div_le (by linarith [hw.1]) hw.2 (Nat.succ_pos m)
        have h1' : (((m + 1 : ℕ) : ℝ)) ^ (-w.re) ≤ ((m + 1 : ℝ)) ^ (-σ₀) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hw.1.le)
        have h2 := abs_noorLogCoeff_le k (m + 1)
        have h2' : 2 * (k : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ 2 * (k : ℝ) / ((m : ℝ) + 1) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          push_cast
          linarith
        calc
          ‖((((m + 1 : ℕ) : ℂ) + 1) ^ (1 - w) - ((m + 1 : ℕ) : ℂ) ^ (1 - w)) / (1 - w)‖ *
              |noorLogCoeff k (m + 1)|
              ≤ ((m + 1 : ℝ) ^ (-σ₀)) * (2 * (k : ℝ) / ((m : ℝ) + 1)) :=
                mul_le_mul (h1.trans h1') (h2.trans h2') (abs_nonneg _) (by positivity)
          _ = 2 * (k : ℝ) / ((m + 1 : ℝ) ^ (1 + σ₀)) := by
                have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
                rw [Real.rpow_add hm_pos, Real.rpow_one, Real.rpow_neg hm_pos.le]
                field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos σ₀).ne']
  have hG_diff : DifferentiableOn ℂ G U := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hcongr : EqOn (fun w : ℂ ↦
        -((1 - Complex.exp ((Real.log k : ℂ) * (1 - w))) / (1 - w)) * riemannZeta w) G U :=
      fun w _ ↦ by
        dsimp only [G]
        rw [← ofReal_cpow_eq_exp_mul_log hk_pos, Complex.ofReal_natCast]
    refine DifferentiableOn.congr ?_ hcongr.symm
    refine DifferentiableOn.mul ?_
      (fun w hw ↦ (differentiableAt_riemannZeta hw.2).differentiableWithinAt)
    refine DifferentiableOn.neg ?_
    refine DifferentiableOn.div ?_ ((differentiableOn_const 1).sub differentiableOn_id)
      (fun w hw ↦ sub_ne_zero.mpr hw.2.symm)
    exact (differentiableOn_const 1).sub
      (((differentiableOn_const _).mul
        ((differentiableOn_const 1).sub differentiableOn_id)).cexp)
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : F =ᶠ[𝓝 (2 : ℂ)] G := by
    have hnhds : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnhds] with w hw
    have hw_U : w ∈ U := ⟨by linarith, fun h ↦ by simp [h] at hw⟩
    rw [← hF_eq w hw_U]
    exact inner_zetaTestHardy_noorLog_of_one_lt_re hw hk
  have hs_mem : s ∈ U := ⟨hs_σ, hne⟩
  rw [hF_eq s hs_mem]
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an
    (isPreconnected_halfPlane_punctured hσ_le) h2_mem hev hs_mem

private lemma mem_topologicalClosure_orthogonal_of_forall_inner_eq_zero
    (M : Submodule ℂ HardySpace) {g : HardySpace} (h : ∀ f ∈ M, ⟪f, g⟫_ℂ = 0) :
    g ∈ M.topologicalClosureᗮ := by
  refine (Submodule.mem_orthogonal M.topologicalClosure g).mpr ?_
  have hcl : closure (M : Set HardySpace) ⊆ {f : HardySpace | ⟪f, g⟫_ℂ = 0} :=
    closure_minimal h (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  exact fun f hf ↦ hcl hf

/-- **Unconditional Necessity.** If Noor's subspace `noorSpan` is dense in `TauCeti.HardySpace`,
then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_noorSpan_topologicalClosure_eq_top
    (h : noorSpan.topologicalClosure = ⊤) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  intro s hs hne hζ
  have horth : zetaTestHardy s ∈ noorSpan.topologicalClosureᗮ := by
    refine mem_topologicalClosure_orthogonal_of_forall_inner_eq_zero noorSpan fun f hf ↦ ?_
    rw [noorSpan_def] at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨k, hk⟩, rfl⟩ := hx
      have hk1 : 1 ≤ k := by omega
      rw [inner_eq_zero_symm, inner_zetaTestHardy_noorLog hs hne hk1, hζ, mul_zero]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [h, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact zetaTestHardy_ne_zero hs hne horth

/-- Boundary sharpness at $k = 1$: $\overline{\mathrm{span}}\{h_1\} = \bot \ne \top$. -/
theorem span_singleton_noorLog_one_ne_top :
    (Submodule.span ℂ {noorLog 1}).topologicalClosure ≠ ⊤ := by
  rw [noorLog_one, Submodule.span_zero_singleton]
  have hbot : (⊥ : Submodule ℂ HardySpace).topologicalClosure = ⊥ :=
    le_antisymm (Submodule.topologicalClosure_minimal (s := ⊥) (t := ⊥) le_rfl
      (by simp [Submodule.bot_coe])) bot_le
  rw [hbot]
  intro htop
  have hmem : hardyBasis 0 ∈ (⊥ : Submodule ℂ HardySpace) := by
    rw [htop]
    trivial
  rw [Submodule.mem_bot] at hmem
  have hn := hardyBasis.orthonormal.1 0
  rw [hmem, norm_zero] at hn
  exact zero_ne_one hn

/-- **Geometric-Progression Non-Completeness** (Báez-Duarte, Balazard, Landreau, and Saias, 2000;
Noor, 2019): for every integer $q \ge 2$, the closed linear span of $\{h_{q^{m + 1}} : m \in
\mathbb{N}\}$ is a proper subspace of `TauCeti.HardySpace`. -/
theorem geometricNoorSpan_topologicalClosure_ne_top {q : ℕ} (hq : 2 ≤ q) :
    (Submodule.span ℂ (Set.range fun m : ℕ ↦ noorLog (q ^ (m + 1)))).topologicalClosure ≠ ⊤ := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
  let t₀ : ℝ := 2 * Real.pi / Real.log (q : ℝ)
  have ht₀_pos : 0 < t₀ := div_pos Real.two_pi_pos hlogq_pos
  let sq : ℂ := 1 + (t₀ : ℂ) * Complex.I
  have hsq_re : 1 / 2 < sq.re := by
    simp only [sq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    norm_num
  have hsq_ne : sq ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    simp only [sq, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at him
    exact ht₀_pos.ne' him
  intro htop
  have horth : zetaTestHardy sq ∈
      (Submodule.span ℂ (Set.range fun m : ℕ ↦ noorLog (q ^ (m + 1)))).topologicalClosureᗮ := by
    refine mem_topologicalClosure_orthogonal_of_forall_inner_eq_zero _ fun f hf ↦ ?_
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨m, rfl⟩ := hx
      have hqm_pos : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q (by omega)
      rw [inner_eq_zero_symm, inner_zetaTestHardy_noorLog hsq_re hsq_ne hqm_pos]
      have hpow1 : (((q ^ (m + 1) : ℕ) : ℂ)) ^ (1 - sq) = 1 := by
        have hqm_rpos : (0 : ℝ) < ((q ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hqm_pos
        rw [show (((q ^ (m + 1) : ℕ) : ℂ)) = (((q ^ (m + 1) : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          ofReal_cpow_eq_exp_mul_log hqm_rpos]
        have hexp_arg : (Real.log ((q ^ (m + 1) : ℕ) : ℝ) : ℂ) * (1 - sq) =
            ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have h1sq : 1 - sq = -((t₀ : ℂ) * Complex.I) := by dsimp [sq]; ring
          rw [h1sq, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
          dsimp only [t₀]
          rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
          have hlog_ne : (Real.log (q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogq_pos.ne'
          rw [Int.cast_neg, Int.cast_natCast]
          field_simp [hlog_ne]
        rw [hexp_arg]
        exact Complex.exp_int_mul_two_pi_mul_I (-((m + 1 : ℕ) : ℤ))
      rw [hpow1, sub_self, zero_div, neg_zero, zero_mul]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact zetaTestHardy_ne_zero hsq_re hsq_ne horth

/-- **Dyadic Non-Completeness** (Báez-Duarte, Balazard, Landreau, and Saias, 2000; Noor, 2019):
the closed linear span of $\{h_{2^{m + 1}} : m \in \mathbb{N}\}$ is a proper subspace of
`TauCeti.HardySpace`. -/
theorem dyadicNoorSpan_topologicalClosure_ne_top :
    (Submodule.span ℂ (Set.range fun m : ℕ ↦ noorLog (2 ^ (m + 1)))).topologicalClosure ≠ ⊤ :=
  geometricNoorSpan_topologicalClosure_ne_top le_rfl

end ZetaPairing

end PaperLib.HardySpace
