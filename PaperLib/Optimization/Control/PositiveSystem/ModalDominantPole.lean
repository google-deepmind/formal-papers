module

public import PaperLib.Optimization.Control.PositiveSystem.DominantPole
public import PaperLib.Optimization.Control.PositiveSystem.Hankel
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Modal Dominant-Pole Positive Realizations and Boundary-Spectrum Obstructions

This module extends discrete-time dominant-pole positive realization theory to higher-multiplicity
real poles and cyclotomic families of simple poles of equal modulus, and establishes the
Karlin–Wielandt peripheral-eigenvector rationality obstruction separating internal positivity from
external positivity among rational $\ell^1(\mathbb{N})$ impulse responses:

1. **Binomial modes and higher-multiplicity real dominant poles**: upper-bidiagonal Jordan block
   realization of binomial geometric modes $t \mapsto \binom{t}{m} \rho^t$
   (`PositiveSystem.isInternallyPositive_choose_mul_pow`) and Gregory–Newton forward-difference
   tail decomposition proving internal positivity for higher-multiplicity dominant real poles
   $P(t) \rho^t + h_t$ with positive leading coefficient
   (`PositiveSystem.isInternallyPositive_of_polyDominantPole`).
2. **Block-cyclic upsampling and cyclotomic multiple simple dominant poles**: phase-shifted
   upsampling closure (`PositiveSystem.isInternallyPositive_upsample`) and $n$-fold decimation
   proving internal positivity when the dominant spectral contribution satisfies
   $f(t + n) = \rho^n f(t)$ with $f(r) > 0$ for all $0 \le r < n$
   (`PositiveSystem.isInternallyPositive_of_cyclicDominantPole`).
3. **Karlin–Wielandt peripheral rationality and irrational-cosine non-realizability**: root-of-unity
   constraint $\mu^k = 1$ ($1 \le k \le m$) for unit-modulus eigenvalues of entrywise nonnegative
   power-bounded matrices
   (`PositiveSystem.exists_pow_eq_one_of_nonneg_powerBounded_eigenvector`), the damped irrational-
   frequency cosine impulse response `PositiveSystem.irrationalCosineImpulse` which belongs to
   $\ell^1(\mathbb{N})$, is externally positive, and has finite Hankel rank yet fails internal
   positivity (`PositiveSystem.not_isInternallyPositive_irrationalCosine`), and strictness of the
   inclusion of internally positive systems inside externally positive finite-Hankel-rank systems
   (`PositiveSystem.exists_hasFiniteHankelRank_externallyPositive_not_internallyPositive`).

All results are proved under standard Lean axioms.

## Main declarations

- `PositiveSystem.isInternallyPositive_choose_mul_pow`,
  `PositiveSystem.isInternallyPositive_of_polyDominantPole`.
- `PositiveSystem.isInternallyPositive_upsample`,
  `PositiveSystem.isInternallyPositive_of_cyclicDominantPole`.
- `PositiveSystem.exists_pow_eq_one_of_nonneg_powerBounded_eigenvector`,
  `PositiveSystem.irrationalCosineImpulse`,
  `PositiveSystem.irrationalCosineImpulse_def`,
  `PositiveSystem.irrationalCosineImpulse_apply`,
  `PositiveSystem.irrationalCosineImpulse_nonneg`,
  `PositiveSystem.memℓp_irrationalCosineImpulse`,
  `PositiveSystem.isExternallyPositive_irrationalCosineImpulse`,
  `PositiveSystem.hasFiniteHankelRank_irrationalCosineImpulse`,
  `PositiveSystem.not_isInternallyPositive_irrationalCosine`,
  `PositiveSystem.exists_hasFiniteHankelRank_externallyPositive_not_internallyPositive`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped BigOperators ENNReal

namespace PositiveSystem

/-! ### Part 1: Binomial Modes and Higher-Multiplicity Real Dominant Poles -/

private lemma memℓp_one_iff_summable_abs' (g : ℕ → ℝ) :
    Memℓp g 1 ↔ Summable fun t : ℕ ↦ |g t| := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma choose_le_pow_self (t m : ℕ) : t.choose m ≤ t ^ m := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ s =>
      have h1 : (s + 1).choose (m + 1) ≤ (s + 1).choose (m + 1) * (m + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      have h2 : (s + 1).choose (m + 1) * (m + 1) = (s + 1) * s.choose m :=
        (Nat.add_one_mul_choose_eq s m).symm
      calc
        (s + 1).choose (m + 1)
          ≤ (s + 1) * s.choose m := h1.trans_eq h2
        _ ≤ (s + 1) * s ^ m := Nat.mul_le_mul_left (s + 1) (ih s)
        _ ≤ (s + 1) * (s + 1) ^ m :=
            Nat.mul_le_mul_left (s + 1) (Nat.pow_le_pow_left (Nat.le_succ s) m)
        _ = (s + 1) ^ (m + 1) := (pow_succ' (s + 1) m).symm

private def jordanBinomMatrix (m : ℕ) (ρ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val ∨ j.val = i.val + 1 then ρ else 0

private lemma jordanBinomMatrix_pow_mulVec_last (m : ℕ) (ρ : ℝ) (t : ℕ) (i : Fin (m + 1)) :
    ((jordanBinomMatrix m ρ ^ t) *ᵥ Pi.single (Fin.last m) 1) i =
      (t.choose (m - i.val) : ℝ) * ρ ^ t := by
  induction t generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Pi.single_apply, mul_one]
    by_cases him : i = Fin.last m
    · subst him
      simp
    · have hlt : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ him (Fin.ext h)
      have hsub : m - i.val = (m - i.val - 1) + 1 := by omega
      rw [hsub]
      simp [him]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
    simp_rw [Matrix.row_apply, ih]
    by_cases him : i.val = m
    · rw [Finset.sum_eq_single i]
      · simp [jordanBinomMatrix, him, pow_succ']
      · intro j _ hji
        have hj1 : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        have hj2 : j.val ≠ i.val + 1 := by omega
        simp [jordanBinomMatrix, hj1, hj2]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    · have hlt : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him
      let i₁ : Fin (m + 1) := ⟨i.val + 1, Nat.succ_lt_succ hlt⟩
      have hi_ne : i ≠ i₁ := fun h ↦ by
        have hv := congr_arg Fin.val h
        dsimp [i₁] at hv
        omega
      let term : Fin (m + 1) → ℝ :=
        fun j ↦ jordanBinomMatrix m ρ i j * ((t.choose (m - j.val) : ℝ) * ρ ^ t)
      have hpair : (∑ j : Fin (m + 1), term j) = term i + term i₁ := by
        rw [← Finset.sum_pair hi_ne]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj1 : j.val ≠ i.val := fun h ↦ hj.1 (Fin.ext h)
        have hj2 : j.val ≠ i.val + 1 := fun h ↦ hj.2 (Fin.ext h)
        simp [term, jordanBinomMatrix, hj1, hj2]
      change (∑ j : Fin (m + 1), term j) = _
      rw [hpair]
      dsimp only [term]
      have hsub : m - i.val = (m - (i.val + 1)) + 1 := by omega
      have hch : (t + 1).choose (m - i.val) =
          t.choose (m - (i.val + 1)) + t.choose (m - i.val) := by
        rw [hsub]
        exact Nat.choose_succ_succ' t (m - (i.val + 1))
      have hi0 : jordanBinomMatrix m ρ i i = ρ := by simp [jordanBinomMatrix]
      have hi1 : jordanBinomMatrix m ρ i i₁ = ρ := by simp [jordanBinomMatrix, i₁]
      rw [hi0, hi1, hch]
      dsimp only [i₁]
      push_cast
      rw [pow_succ']
      ring

/-- Every damped binomial geometric mode $t \mapsto \binom{t}{m} \rho^t$ with $0 \le \rho < 1$ and
$m \in \mathbb{N}$ is internally positive. -/
theorem isInternallyPositive_choose_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    IsInternallyPositive (fun t : ℕ ↦ (Nat.choose t m : ℝ) * ρ ^ t) := by
  let J := jordanBinomMatrix m ρ
  have hJ_nonneg : ∀ i j : Fin (m + 1), 0 ≤ J i j := fun i j ↦ by
    dsimp only [J, jordanBinomMatrix, Matrix.of_apply]
    split_ifs <;> linarith
  let eLast : Fin (m + 1) := Fin.last m
  let b : Fin (m + 1) → ℝ := J *ᵥ Pi.single eLast 1
  let c : Fin (m + 1) → ℝ := Pi.single 0 1
  have hb_nonneg : ∀ i : Fin (m + 1), 0 ≤ b i := fun i ↦ by
    dsimp only [b]
    rw [Matrix.mulVec_apply, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hJ_nonneg i j) ?_
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have hc_nonneg : ∀ i : Fin (m + 1), 0 ≤ c i := fun i ↦ by
    dsimp only [c]
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have hl1 : Memℓp (fun t : ℕ ↦ (Nat.choose t m : ℝ) * ρ ^ t) 1 := by
    rw [memℓp_one_iff_summable_abs']
    have hmaj : Summable fun t : ℕ ↦ (t : ℝ) ^ m * ρ ^ t :=
      summable_pow_mul_geometric_of_norm_lt_one m
        (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hmaj
    have hnonneg : 0 ≤ (t.choose m : ℝ) * ρ ^ t :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 t)
    rw [abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast choose_le_pow_self t m) (pow_nonneg hρ0 t)
  refine isInternallyPositive_of_fintype_realization J b c ((Nat.choose 0 m : ℝ) * ρ ^ 0)
    hJ_nonneg hb_nonneg hc_nonneg (by positivity) hl1 rfl fun t ↦ ?_
  have hmul : (J ^ t) *ᵥ b = (J ^ (t + 1)) *ᵥ Pi.single eLast 1 := by
    dsimp only [b]
    rw [pow_succ, ← Matrix.mulVec_mulVec]
  rw [hmul, dotProduct, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [c, J, eLast, jordanBinomMatrix_pow_mulVec_last]
  · intro i _ hi0
    simp [c, Pi.single_eq_of_ne hi0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma gregory_newton_poly_eval (P : Polynomial ℝ) (t₀ k : ℕ) :
    P.eval ((t₀ + k : ℕ) : ℝ) =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        (k.choose m : ℝ) * (((fwdDiff (1 : ℝ))^[m] P.eval) (t₀ : ℝ)) := by
  have hgn := shift_eq_sum_fwdDiff_iter (1 : ℝ) P.eval k (t₀ : ℝ)
  have harg : (t₀ : ℝ) + k • (1 : ℝ) = ((t₀ + k : ℕ) : ℝ) := by
    push_cast
    simp
  rw [harg] at hgn
  rw [hgn]
  simp_rw [nsmul_eq_mul]
  rcases le_or_gt k P.natDegree with hkd | hdk
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkd)) fun m hm hmk ↦ ?_
    have hlt : k < m := by
      rw [Finset.mem_range] at hmk
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdk.le)) fun m hm hmd ↦ ?_).symm
    have hlt : P.natDegree < m := by
      rw [Finset.mem_range] at hmd
      omega
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt, Pi.zero_apply, mul_zero]

private lemma eventually_pos_fwdDiff_poly (P : Polynomial ℝ) (hlead : 0 < P.leadingCoeff) :
    ∃ T₁ : ℕ, ∀ t₀ ≥ T₁,
      (∀ m ≤ P.natDegree, 0 < (((fwdDiff (1 : ℝ))^[m] P.eval) (t₀ : ℝ))) ∧
      P.eval (T₁ : ℝ) ≤ P.eval (t₀ : ℝ) := by
  let d := P.natDegree
  let cDiff : ℕ → ℕ → ℝ := fun m t ↦ (((fwdDiff (1 : ℝ))^[m] P.eval) (t : ℝ))
  have hstep_diff : ∀ m t : ℕ, cDiff (m + 1) t = cDiff m (t + 1) - cDiff m t := fun m t ↦ by
    dsimp only [cDiff]
    rw [Function.iterate_succ_apply']
    simp [fwdDiff, Nat.cast_add, Nat.cast_one]
  have hdown : ∀ r ≤ d, ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ t ≥ N, ε ≤ cDiff (d - r) t := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P.leadingCoeff * (d.factorial : ℝ),
        mul_pos hlead (Nat.cast_pos.mpr (Nat.factorial_pos d)), 0, fun t _ ↦ ?_⟩
      dsimp only [cDiff, d]
      rw [Nat.sub_zero, Polynomial.fwdDiff_iter_degree_eq_factorial]
      simp
    | succ r ih =>
      intro hr
      obtain ⟨ε, hε, N, hN⟩ := ih (Nat.le_of_succ_le hr)
      let m := d - (r + 1)
      have hsub : d - r = m + 1 := by omega
      have hlin : ∀ j : ℕ, cDiff m N + (j : ℝ) * ε ≤ cDiff m (N + j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          have h1 := hN (N + j) (Nat.le_add_right N j)
          rw [hsub, hstep_diff] at h1
          have h2 : N + (j + 1) = (N + j) + 1 := by omega
          rw [h2]
          push_cast
          linarith
      obtain ⟨j₀, hj₀⟩ := exists_nat_ge ((1 - cDiff m N) / ε)
      refine ⟨1, zero_lt_one, N + j₀, fun t ht ↦ ?_⟩
      have hmul : 1 - cDiff m N ≤ (j₀ : ℝ) * ε := (div_le_iff₀ hε).mp hj₀
      have hle_j : (j₀ : ℝ) * ε ≤ ((t - N : ℕ) : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε.le
        exact_mod_cast (by omega : j₀ ≤ t - N)
      have hlin_t := hlin (t - N)
      rw [show N + (t - N) = t by omega] at hlin_t
      linarith
  have hall : ∀ m ≤ d, ∃ N : ℕ, ∀ t ≥ N, 0 < cDiff m t := fun m hm ↦ by
    obtain ⟨ε, hε, N, hN⟩ := hdown (d - m) (Nat.sub_le d m)
    refine ⟨N, fun t ht ↦ hε.trans_le ?_⟩
    simpa [show d - (d - m) = m by omega] using hN t ht
  choose N_fn hN_fn using fun m : Fin (d + 1) ↦ hall m.val (Nat.lt_succ_iff.mp m.isLt)
  let T₁ : ℕ := Finset.univ.sup N_fn
  have hT₁_pos : ∀ t ≥ T₁, ∀ m ≤ d, 0 < cDiff m t := fun t ht m hm ↦
    hN_fn ⟨m, Nat.lt_succ_of_le hm⟩ t
      (le_trans (Finset.le_sup (Finset.mem_univ (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (d + 1)))) ht)
  refine ⟨T₁, fun t₀ ht₀ ↦ ⟨hT₁_pos t₀ ht₀, ?_⟩⟩
  have hmono : ∀ k : ℕ, P.eval (T₁ : ℝ) ≤ P.eval ((T₁ + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have hc1 : 0 ≤ cDiff 1 (T₁ + k) := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · dsimp only [cDiff]
          have hlt : P.natDegree < 1 := by omega
          rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt]
          simp
        · exact (hT₁_pos (T₁ + k) (Nat.le_add_right T₁ k) 1 hdpos).le
      have hdiff := hstep_diff 0 (T₁ + k)
      dsimp only [cDiff, Function.iterate_zero, id_eq] at hdiff
      have hidx : T₁ + (k + 1) = (T₁ + k) + 1 := by omega
      rw [hidx]
      linarith
  simpa [show T₁ + (t₀ - T₁) = t₀ by omega] using hmono (t₀ - T₁)

/-- **Higher-Multiplicity Real Dominant-Pole Positive Realization Theorem**: if a coordinatewise
nonnegative causal impulse response $g : \mathbb{N} \to \mathbb{R}$ decomposes for $t \ge 0$ as
$g_{t+1} = P(t + 1) \rho^{t+1} + \rho^{t+1} (c \cdot B^t b)$ where $\rho \in (0, 1)$, $P \in
\mathbb{R}[X]$ has strictly positive leading coefficient, and $B^t \to 0$ entrywise as $t \to
\infty$, then $g$ is internally positive. -/
theorem isInternallyPositive_of_polyDominantPole {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (P : Polynomial ℝ) (hlead : 0 < P.leadingCoeff) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (hB : ∀ i j : Fin n, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0))
    {g : ℕ → ℝ} (hgnonneg : ∀ t : ℕ, 0 ≤ g t)
    (hg : ∀ t : ℕ,
      g (t + 1) = P.eval ((t + 1 : ℕ) : ℝ) * ρ ^ (t + 1) + ρ ^ (t + 1) * (c ⬝ᵥ ((B ^ t) *ᵥ b))) :
    IsInternallyPositive g := by
  obtain ⟨T₁, hT₁⟩ := eventually_pos_fwdDiff_poly P hlead
  have hc0_T₁ : 0 < P.eval (T₁ : ℝ) := (hT₁ T₁ le_rfl).1 0 (Nat.zero_le _)
  have hsub_tendsto :
      Filter.Tendsto (fun s : ℕ ↦ c ⬝ᵥ ((B ^ s) *ᵥ b)) Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∑ i : Fin n, c i * ∑ j : Fin n, 0 * b j := by simp
    rw [hzero]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    refine Filter.Tendsto.const_mul (c i) ?_
    exact tendsto_finsetSum Finset.univ fun j _ ↦ (hB i j).mul_const (b j)
  have hev : ∀ᶠ s : ℕ in Filter.atTop, |c ⬝ᵥ ((B ^ s) *ᵥ b)| < P.eval (T₁ : ℝ) / 2 := by
    have habs : Filter.Tendsto (fun s : ℕ ↦ |c ⬝ᵥ ((B ^ s) *ᵥ b)|) Filter.atTop (nhds 0) := by
      simpa using hsub_tendsto.abs
    exact (tendsto_order.mp habs).2 _ (half_pos hc0_T₁)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp hev
  let t₀ : ℕ := max T₁ T₂
  obtain ⟨hdiff_pos, hP_ge⟩ := hT₁ t₀ (le_max_left T₁ T₂)
  let cDiff : ℕ → ℝ := fun m ↦ (((fwdDiff (1 : ℝ))^[m] P.eval) (t₀ : ℝ))
  have hc0_pos : 0 < cDiff 0 := hdiff_pos 0 (Nat.zero_le _)
  let g₀ : ℕ → ℝ
    | 0 => g t₀
    | j + 1 =>
        (cDiff 0 * ρ ^ t₀) * ρ ^ (j + 1) +
          ρ ^ (j + 1) * ((ρ ^ t₀ • c) ⬝ᵥ ((B ^ j) *ᵥ ((B ^ t₀) *ᵥ b)))
  have hg₀_nonneg : ∀ k : ℕ, 0 ≤ g₀ k := by
    intro k
    cases k with
    | zero => exact hgnonneg t₀
    | succ j =>
      dsimp only [g₀]
      have hmul : (B ^ j) *ᵥ ((B ^ t₀) *ᵥ b) = (B ^ (t₀ + j)) *ᵥ b := by
        rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm]
      rw [hmul, smul_dotProduct, smul_eq_mul]
      have hfactor : (cDiff 0 * ρ ^ t₀) * ρ ^ (j + 1) +
            ρ ^ (j + 1) * (ρ ^ t₀ * (c ⬝ᵥ ((B ^ (t₀ + j)) *ᵥ b))) =
          ρ ^ (t₀ + j + 1) * (cDiff 0 + c ⬝ᵥ ((B ^ (t₀ + j)) *ᵥ b)) := by
        rw [show t₀ + j + 1 = t₀ + (j + 1) by omega, pow_add]
        ring
      rw [hfactor]
      refine mul_nonneg (pow_nonneg hρ0.le _) ?_
      have habs : |c ⬝ᵥ ((B ^ (t₀ + j)) *ᵥ b)| < P.eval (T₁ : ℝ) / 2 :=
        hT₂ (t₀ + j) (le_trans (le_max_right T₁ T₂) (Nat.le_add_right t₀ j))
      have hc0_eq : cDiff 0 = P.eval (t₀ : ℝ) := rfl
      linarith [neg_abs_le (c ⬝ᵥ ((B ^ (t₀ + j)) *ᵥ b))]
  have hg₀_pos : IsInternallyPositive g₀ :=
    isInternallyPositive_of_dominantPole_realization hρ0 hρ1
      (mul_pos hc0_pos (pow_pos hρ0 t₀)) B ((B ^ t₀) *ᵥ b) (ρ ^ t₀ • c) hB hg₀_nonneg
      (fun _ ↦ rfl)
  have hsum_pos : IsInternallyPositive
      (fun k : ℕ ↦ ∑ m ∈ Finset.Ico 1 (P.natDegree + 1),
        (cDiff m * ρ ^ t₀) * ((k.choose m : ℝ) * ρ ^ k)) := by
    refine IsInternallyPositive.sum (Finset.Ico 1 (P.natDegree + 1)) fun m hm ↦ ?_
    have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
    have hcm_nonneg : 0 ≤ cDiff m * ρ ^ t₀ :=
      mul_nonneg (hdiff_pos m hm_le).le (pow_nonneg hρ0.le t₀)
    exact (isInternallyPositive_choose_mul_pow hρ0.le hρ1 m).smul hcm_nonneg
  have htail_eq : (fun k : ℕ ↦ g (t₀ + k)) =
      g₀ + fun k : ℕ ↦ ∑ m ∈ Finset.Ico 1 (P.natDegree + 1),
        (cDiff m * ρ ^ t₀) * ((k.choose m : ℝ) * ρ ^ k) := by
    funext k
    cases k with
    | zero =>
      simp only [Nat.add_zero, Pi.add_apply, pow_zero, mul_one]
      have hzero : (∑ m ∈ Finset.Ico 1 (P.natDegree + 1),
          (cDiff m * ρ ^ t₀) * (Nat.choose 0 m : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm1 : 0 < m := (Finset.mem_Ico.mp hm).1
        rw [Nat.choose_eq_zero_of_lt hm1, Nat.cast_zero, mul_zero]
      rw [hzero, add_zero]
    | succ j =>
      simp only [Pi.add_apply]
      have hidx : t₀ + (j + 1) = (t₀ + j) + 1 := by omega
      rw [hidx, hg (t₀ + j)]
      dsimp only [g₀]
      have hmul : (B ^ j) *ᵥ ((B ^ t₀) *ᵥ b) = (B ^ (t₀ + j)) *ᵥ b := by
        rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm]
      rw [hmul, smul_dotProduct, smul_eq_mul]
      have hgn := gregory_newton_poly_eval P t₀ (j + 1)
      rw [hidx] at hgn
      rw [hgn]
      have hsplit : (∑ m ∈ Finset.range (P.natDegree + 1),
            ((j + 1).choose m : ℝ) * (((fwdDiff (1 : ℝ))^[m] P.eval) (t₀ : ℝ))) =
          cDiff 0 + ∑ m ∈ Finset.Ico 1 (P.natDegree + 1),
            ((j + 1).choose m : ℝ) * cDiff m := by
        dsimp only [cDiff]
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
        simp
      rw [hsplit, show t₀ + j + 1 = t₀ + (j + 1) by omega, pow_add]
      have hsum_rw : (∑ m ∈ Finset.Ico 1 (P.natDegree + 1),
            (cDiff m * ρ ^ t₀) * (((j + 1).choose m : ℝ) * ρ ^ (j + 1))) =
          (∑ m ∈ Finset.Ico 1 (P.natDegree + 1),
            ((j + 1).choose m : ℝ) * cDiff m) * (ρ ^ t₀ * ρ ^ (j + 1)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum_rw]
      ring
  refine isInternallyPositive_of_shift hgnonneg (t₀ := t₀) ?_
  rw [htail_eq]
  exact hg₀_pos.add hsum_pos

/-! ### Part 2: Upsampling and Cyclotomic Multiple Simple Dominant Poles -/

private lemma upsampleZeroMatrix_pow_mulVec {n m : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (k : ℕ) (p : Fin n × Fin m) :
    (((Matrix.of fun (u v : Fin n × Fin m) ↦
        if v.1.val + 1 < n then
          if u.1.val = v.1.val + 1 ∧ u.2 = v.2 then 1 else 0
        else
          if u.1.val = 0 then A u.2 v.2 else 0) ^ k) *ᵥ
      (fun u : Fin n × Fin m ↦ if u.1.val = 0 then b u.2 else 0)) p =
      if p.1.val = k % n then ((A ^ (k / n)) *ᵥ b) p.2 else 0 := by
  let A' : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
    Matrix.of fun u v ↦
      if v.1.val + 1 < n then
        if u.1.val = v.1.val + 1 ∧ u.2 = v.2 then 1 else 0
      else
        if u.1.val = 0 then A u.2 v.2 else 0
  let b' : Fin n × Fin m → ℝ := fun u ↦ if u.1.val = 0 then b u.2 else 0
  change ((A' ^ k) *ᵥ b') p = if p.1.val = k % n then ((A ^ (k / n)) *ᵥ b) p.2 else 0
  induction k generalizing p with
  | zero =>
    simp [b', Nat.zero_mod, Nat.zero_div]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct,
      Fintype.sum_prod_type]
    let rMod : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
    rw [Finset.sum_eq_single rMod]
    · simp_rw [Matrix.row_apply, ih]
      simp only [rMod, ↓reduceIte]
      by_cases hlt : k % n + 1 < n
      · have hk_eq : k + 1 = (k % n + 1) + n * (k / n) := by
          have hdiv := Nat.div_add_mod k n
          omega
        have hmod : (k + 1) % n = k % n + 1 := by
          rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        have hdiv : (k + 1) / n = k / n := by
          rw [hk_eq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlt, zero_add]
        rw [hmod, hdiv]
        simp only [A', Matrix.of_apply, hlt, ↓reduceIte]
        by_cases hp1 : p.1.val = k % n + 1
        · simp only [hp1, true_and, ↓reduceIte]
          rw [Finset.sum_eq_single p.2]
          · simp
          · intro j _ hjp
            simp [Ne.symm hjp]
          · intro hmem
            exact absurd (Finset.mem_univ p.2) hmem
        · simp [hp1]
      · have hwrap : k % n + 1 = n := by
          have hmod_lt := Nat.mod_lt k hn
          omega
        have hk_eq : k + 1 = n * (k / n + 1) := by
          have hdiv := Nat.div_add_mod k n
          linarith
        have hmod : (k + 1) % n = 0 := by
          rw [hk_eq, Nat.mul_mod_right]
        have hdiv : (k + 1) / n = k / n + 1 := by
          rw [hk_eq, Nat.mul_div_right _ hn]
        rw [hmod, hdiv]
        simp only [A', Matrix.of_apply, hlt, ↓reduceIte]
        by_cases hp0 : p.1.val = 0
        · simp only [hp0, ↓reduceIte]
          rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
          rfl
        · simp [hp0]
    · intro q₁ _ hq₁
      have hne : q₁.val ≠ k % n := fun h ↦ hq₁ (Fin.ext h)
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.row_apply, ih]
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ rMod) hmem

private theorem isInternallyPositive_upsample_zero {n : ℕ} (hn : 0 < n) {h : ℕ → ℝ}
    (hh : IsInternallyPositive h) :
    IsInternallyPositive (fun t : ℕ ↦ if t % n = 0 then h (t / n) else 0) := by
  obtain ⟨hl1, m, S, hS, rfl⟩ := (isInternallyPositive_iff_exists_entrywiseNonneg h).mp hh
  obtain ⟨hA, hb, hc, hd⟩ := (isEntrywiseNonneg_iff S).mp hS
  have hl1_up :
      Memℓp (fun t : ℕ ↦ if t % n = 0 then S.impulseResponse (t / n) else 0) 1 := by
    rw [memℓp_one_iff_summable_abs'] at hl1 ⊢
    have hinj : Function.Injective (fun q : ℕ ↦ n * q) := fun q₁ q₂ hq ↦
      Nat.eq_of_mul_eq_mul_left hn hq
    rw [← hinj.summable_iff]
    · refine hl1.congr fun q ↦ ?_
      simp [Nat.mul_mod_right, Nat.mul_div_right q hn]
    · intro t ht
      have hmod : t % n ≠ 0 := by
        intro h0
        apply ht
        refine ⟨t / n, ?_⟩
        dsimp only
        have hdiv := Nat.div_add_mod t n
        omega
      simp [hmod]
  have : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, S.hn⟩)⟩
  let A' : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
    Matrix.of fun u v ↦
      if v.1.val + 1 < n then
        if u.1.val = v.1.val + 1 ∧ u.2 = v.2 then 1 else 0
      else
        if u.1.val = 0 then S.A u.2 v.2 else 0
  let b' : Fin n × Fin m → ℝ := fun u ↦ if u.1.val = 0 then S.b u.2 else 0
  let c' : Fin n × Fin m → ℝ := fun u ↦ if u.1.val + 1 = n then S.c u.2 else 0
  refine isInternallyPositive_of_fintype_realization A' b' c' S.d
    (fun u v ↦ by
      dsimp only [A', Matrix.of_apply]
      split_ifs <;> linarith [hA u.2 v.2])
    (fun u ↦ by dsimp only [b']; split_ifs <;> linarith [hb u.2])
    (fun u ↦ by dsimp only [c']; split_ifs <;> linarith [hc u.2])
    hd hl1_up (by simp) fun k ↦ ?_
  rw [dotProduct, Fintype.sum_prod_type]
  let pLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsum : (∑ p₁ : Fin n, ∑ i : Fin m, c' (p₁, i) * ((A' ^ k) *ᵥ b') (p₁, i)) =
      ∑ i : Fin m, c' (pLast, i) * ((A' ^ k) *ᵥ b') (pLast, i) := by
    refine Finset.sum_eq_single pLast (fun p₁ _ hp₁ ↦ ?_)
      (fun hmem ↦ absurd (Finset.mem_univ pLast) hmem)
    have hne : p₁.val + 1 ≠ n := by
      intro heq
      apply hp₁
      ext
      dsimp [pLast]
      omega
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [c', hne]
  rw [hsum]
  dsimp only [A', b']
  simp_rw [upsampleZeroMatrix_pow_mulVec hn S.A S.b k]
  have hpLast_succ : pLast.val + 1 = n := by dsimp [pLast]; omega
  simp only [c', hpLast_succ, ↓reduceIte]
  by_cases hmod0 : (k + 1) % n = 0
  · simp only [hmod0, ↓reduceIte]
    have hk_mod : pLast.val = k % n := by
      have hdiv := Nat.div_add_mod k n
      have hlt := Nat.mod_lt k hn
      have h1 : (k % n + 1) % n = 0 := by
        have hk1 : k + 1 = (k % n + 1) + n * (k / n) := by omega
        rwa [hk1, Nat.add_mul_mod_self_left] at hmod0
      have hk_wrap : k % n + 1 = n := by
        by_contra hne
        have hlt1 : k % n + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt1] at h1
        omega
      dsimp [pLast]
      omega
    have hk_div : (k + 1) / n = k / n + 1 := by
      have hdiv := Nat.div_add_mod k n
      have hk1 : k + 1 = n * (k / n + 1) := by
        dsimp [pLast] at hk_mod
        linarith
      rw [hk1, Nat.mul_div_right _ hn]
    simp only [hk_mod, ↓reduceIte, hk_div, LinearStateSpace.impulseResponse_succ, dotProduct]
  · simp only [hmod0, ↓reduceIte]
    have hne : pLast.val ≠ k % n := by
      intro heq
      dsimp [pLast] at heq
      have hdiv := Nat.div_add_mod k n
      have hk1 : k + 1 = n * (k / n + 1) := by linarith
      exact hmod0 (by rw [hk1, Nat.mul_mod_right])
    simp [hne]

/-- **Upsampling / Phase-Interleaving Closure**: if $h \in \mathcal{P}$, $n \ge 1$, and
$r \in \{0, \dots, n - 1\}$, then the $n$-fold upsampled sequence supported on residue class
$t \equiv r \pmod{n}$ belongs to $\mathcal{P}$. -/
theorem isInternallyPositive_upsample {n : ℕ} (hn : 0 < n) (r : Fin n) {h : ℕ → ℝ}
    (hh : IsInternallyPositive h) :
    IsInternallyPositive (fun t : ℕ ↦ if t % n = r.val then h (t / n) else 0) := by
  have hnonneg : ∀ t : ℕ, 0 ≤ (if t % n = r.val then h (t / n) else 0) := fun t ↦ by
    split_ifs
    · exact hh.nonneg _
    · exact le_rfl
  refine isInternallyPositive_of_shift
    (g := fun t : ℕ ↦ if t % n = r.val then h (t / n) else 0) hnonneg (t₀ := r.val) ?_
  have hshift_eq :
      (fun s : ℕ ↦ if (r.val + s) % n = r.val then h ((r.val + s) / n) else 0) =
        fun s : ℕ ↦ if s % n = 0 then h (s / n) else 0 := by
    funext s
    by_cases hs0 : s % n = 0
    · have hs_eq : s = n * (s / n) := by
        have hdiv := Nat.div_add_mod s n
        omega
      have hmod : (r.val + s) % n = r.val := by
        rw [hs_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      have hdiv : (r.val + s) / n = s / n := by
        calc
          (r.val + s) / n = (r.val + n * (s / n)) / n := by rw [← hs_eq]
          _ = r.val / n + s / n := Nat.add_mul_div_left _ _ hn
          _ = s / n := by rw [Nat.div_eq_of_lt r.isLt, zero_add]
      simp [hs0, hmod, hdiv]
    · have hne : (r.val + s) % n ≠ r.val := by
        intro heq
        have hsm_lt := Nat.mod_lt s hn
        have hmod_add : (r.val + s) % n = (r.val + s % n) % n := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]
        rw [hmod_add] at heq
        by_cases hsum : r.val + s % n < n
        · rw [Nat.mod_eq_of_lt hsum] at heq
          omega
        · have hsub : (r.val + s % n) % n = r.val + s % n - n := by
            calc
              (r.val + s % n) % n = ((r.val + s % n - n) + n * 1) % n := by
                congr 1
                omega
              _ = (r.val + s % n - n) % n := Nat.add_mul_mod_self_left _ _ _
              _ = r.val + s % n - n := Nat.mod_eq_of_lt (by omega)
          rw [hsub] at heq
          omega
      simp [hs0, hne]
  rw [hshift_eq]
  exact isInternallyPositive_upsample_zero hn hh

/-- **Cyclotomic Multiple Simple Dominant-Pole Positive Realization Theorem**: suppose $n \ge 1$,
$\rho \in (0, 1)$, $f : \mathbb{N} \to \mathbb{R}$ satisfies $f(t + n) = \rho^n f(t)$ for all
$t \in \mathbb{N}$ and $f(r) > 0$ for all $0 \le r < n$, and $B \in \mathbb{R}^{m \times m}$
satisfies $B^t \to 0$ entrywise as $t \to \infty$. If $g : \mathbb{N} \to \mathbb{R}$ is
coordinatewise nonnegative and $g_{t+1} = f(t + 1) + \rho^{t+1} (c \cdot B^t b)$ for all
$t \in \mathbb{N}$, then $g$ is internally positive. -/
theorem isInternallyPositive_of_cyclicDominantPole {n : ℕ} (hn : 0 < n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (f : ℕ → ℝ)
    (hf_per : ∀ t : ℕ, f (t + n) = ρ ^ n * f t)
    (hf_pos : ∀ r : Fin n, 0 < f r.val) {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (b c : Fin m → ℝ)
    (hB : ∀ i j : Fin m, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0))
    {g : ℕ → ℝ} (hgnonneg : ∀ t : ℕ, 0 ≤ g t)
    (hg : ∀ t : ℕ, g (t + 1) = f (t + 1) + ρ ^ (t + 1) * (c ⬝ᵥ ((B ^ t) *ᵥ b))) :
    IsInternallyPositive g := by
  have hf_dec : ∀ (r : Fin n) (q : ℕ), f (n * q + r.val) = f r.val * (ρ ^ n) ^ q := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      have hidx : n * (q + 1) + r.val = (n * q + r.val) + n := by ring
      rw [hidx, hf_per, ih, pow_succ']
      ring
  have hBn_tendsto :
      ∀ i j : Fin m, Filter.Tendsto (fun q : ℕ ↦ ((B ^ n) ^ q) i j) Filter.atTop (nhds 0) := by
    intro i j
    have hmul_atTop : Filter.Tendsto (fun q : ℕ ↦ n * q) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun N ↦
        Filter.eventually_atTop.mpr ⟨N, fun q hq ↦ le_trans hq (Nat.le_mul_of_pos_left q hn)⟩
    have hcomp := (hB i j).comp hmul_atTop
    exact hcomp.congr fun q ↦ by simp [pow_mul]
  have hdec_pos : ∀ r : Fin n, IsInternallyPositive (fun q : ℕ ↦ g (n * q + r.val)) := fun r ↦ by
    refine isInternallyPositive_of_dominantPole_realization
      (g := fun q : ℕ ↦ g (n * q + r.val)) (pow_pos hρ0 n)
      (pow_lt_one₀ hρ0.le hρ1 hn.ne') (hf_pos r) (B ^ n)
      ((B ^ (n - 1 + r.val)) *ᵥ b) (ρ ^ r.val • c) hBn_tendsto
      (fun q ↦ hgnonneg (n * q + r.val)) fun q ↦ ?_
    let t := n * q + (n - 1 + r.val)
    have ht_succ : n * (q + 1) + r.val = t + 1 := by
      dsimp [t]
      have hmul : n * (q + 1) = n * q + n := Nat.mul_succ n q
      omega
    rw [ht_succ, hg t, ← ht_succ, hf_dec r (q + 1)]
    have hpow_ρ : ρ ^ (n * (q + 1) + r.val) = (ρ ^ n) ^ (q + 1) * ρ ^ r.val := by
      rw [pow_add, pow_mul]
    have hpow_B : (B ^ t) *ᵥ b = ((B ^ n) ^ q) *ᵥ ((B ^ (n - 1 + r.val)) *ᵥ b) := by
      dsimp [t]
      rw [pow_add, pow_mul, Matrix.mulVec_mulVec]
    rw [hpow_ρ, hpow_B, smul_dotProduct, smul_eq_mul]
    ring
  have hg_sum : g = fun t : ℕ ↦
      ∑ r : Fin n, if t % n = r.val then g (n * (t / n) + r.val) else 0 := by
    funext t
    symm
    rw [Finset.sum_eq_single ⟨t % n, Nat.mod_lt t hn⟩]
    · simp [Nat.div_add_mod]
    · intro r _ hr
      have hne : t % n ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hg_sum]
  exact @IsInternallyPositive.sum (Fin n) Finset.univ
    (fun r t ↦ if t % n = r.val then g (n * (t / n) + r.val) else 0)
    fun r _ ↦ isInternallyPositive_upsample (h := fun q ↦ g (n * q + r.val)) hn r (hdec_pos r)

/-! ### Part 3: Karlin–Wielandt Boundary Obstruction and Irrational Cosine Non-Positivity -/

private lemma nonneg_pow_entry {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j : Fin m, 0 ≤ B i j) (t : ℕ) (i j : Fin m) :
    0 ≤ (B ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hB k j)

/-- **Karlin–Wielandt Peripheral Eigenvector Rationality Theorem**: if $B \in \mathbb{R}_+^{m \times
m}$ is entrywise nonnegative and entrywise power-bounded, and $\mu \in \mathbb{C}$ with $|\mu| = 1$
satisfies $B v = \mu v$ for some nonzero $v \in \mathbb{C}^m$, then $\mu^k = 1$ for some integer
$1 \le k \le m$. -/
theorem exists_pow_eq_one_of_nonneg_powerBounded_eigenvector {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (hB_nonneg : ∀ i j : Fin m, 0 ≤ B i j)
    (hB_bdd : ∃ M : ℝ, ∀ t : ℕ, ∀ i j : Fin m, (B ^ t) i j ≤ M)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {v : Fin m → ℂ} (hv : v ≠ 0)
    (heig : (B.map Complex.ofReal) *ᵥ v = μ • v) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ μ ^ k = 1 := by
  classical
  obtain ⟨M₀, hM₀⟩ := hB_bdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ t : ℕ, ∀ i j : Fin m, (B ^ t) i j ≤ M := fun t i j ↦
    (hM₀ t i j).trans (le_max_left M₀ 0)
  let w : Fin m → ℝ := fun i ↦ ‖v i‖
  have hw_nonneg : ∀ i : Fin m, 0 ≤ w i := fun i ↦ norm_nonneg (v i)
  have hw_step : ∀ i : Fin m, w i ≤ (B *ᵥ w) i := fun i ↦ by
    have hi := congr_fun heig i
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    calc
      w i = ‖μ * v i‖ := by rw [norm_mul, hμ, one_mul]
      _ = ‖∑ j : Fin m, (B i j : ℂ) * v j‖ := by rw [← hi]
      _ ≤ ∑ j : Fin m, ‖(B i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, B i j * w j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB_nonneg i j)]
      _ = (B *ᵥ w) i := by simp [Matrix.mulVec_apply, dotProduct]
  have hmono : ∀ i : Fin m, Monotone (fun t : ℕ ↦ ((B ^ t) *ᵥ w) i) := fun i ↦
    monotone_nat_of_le_succ fun t ↦ by
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct,
        dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hw_step j) (nonneg_pow_entry hB_nonneg t i j)
  have hbdd : ∀ i : Fin m, BddAbove (Set.range fun t : ℕ ↦ ((B ^ t) *ᵥ w) i) := fun i ↦ by
    refine ⟨∑ j : Fin m, M * w j, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM t i j) (hw_nonneg j)
  let u : Fin m → ℝ := fun i ↦ ⨆ t : ℕ, ((B ^ t) *ᵥ w) i
  have hu_lim : ∀ i : Fin m,
      Filter.Tendsto (fun t : ℕ ↦ ((B ^ t) *ᵥ w) i) Filter.atTop (nhds (u i)) :=
    fun i ↦ tendsto_atTop_ciSup (hmono i) (hbdd i)
  have hw_le_u : ∀ i : Fin m, w i ≤ u i := fun i ↦ by
    have h0 : w i = ((B ^ 0) *ᵥ w) i := by simp
    rw [h0]
    exact le_ciSup (hbdd i) 0
  have hBu : B *ᵥ u = u := by
    ext i
    have h1 : Filter.Tendsto (fun t : ℕ ↦ ((B ^ (t + 1)) *ᵥ w) i) Filter.atTop (nhds (u i)) :=
      (hu_lim i).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun t : ℕ ↦ (B *ᵥ ((B ^ t) *ᵥ w)) i)
        Filter.atTop (nhds ((B *ᵥ u) i)) := by
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      exact tendsto_finsetSum Finset.univ fun j _ ↦ (hu_lim j).const_mul (B i j)
    have heq : (fun t : ℕ ↦ ((B ^ (t + 1)) *ᵥ w) i) = fun t : ℕ ↦ (B *ᵥ ((B ^ t) *ᵥ w)) i := by
      funext t
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [heq] at h1
    exact tendsto_nhds_unique h2 h1
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < u i)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
  have hi₁_pos : 0 < w i₁ := norm_pos_iff.mpr hi₁
  have hi₁S : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_pos.trans_le (hw_le_u i₁)⟩
  let z : Fin m → ℂ := fun i ↦ if 0 < u i then v i / (u i : ℂ) else 0
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i ↦ ‖z i‖) ⟨i₁, hi₁S⟩
  let R : ℝ := ‖z i₀‖
  have hR_pos : 0 < R := by
    have hz₁ : z i₁ ≠ 0 := by
      have hu₁ : 0 < u i₁ := (Finset.mem_filter.mp hi₁S).2
      simp only [z, hu₁, ↓reduceIte]
      exact div_ne_zero hi₁ (Complex.ofReal_ne_zero.mpr hu₁.ne')
    exact (norm_pos_iff.mpr hz₁).trans_le (hi₀_max i₁ hi₁S)
  have hstep_T : ∀ i ∈ S, ‖z i‖ = R → ∃ j ∈ S, ‖z j‖ = R ∧ z j = μ * z i := by
    intro i hiS hzi
    have hui : 0 < u i := (Finset.mem_filter.mp hiS).2
    let p : Fin m → ℝ := fun j ↦ B i j * u j / u i
    have hp_nonneg : ∀ j ∈ S, 0 ≤ p j := fun j hjS ↦
      div_nonneg (mul_nonneg (hB_nonneg i j) (Finset.mem_filter.mp hjS).2.le) hui.le
    have hu_zero_outside : ∀ j ∉ S, u j = 0 := fun j hjS ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
      exact le_antisymm hjS ((hw_nonneg j).trans (hw_le_u j))
    have hv_zero_outside : ∀ j ∉ S, v j = 0 := fun j hjS ↦ by
      have huj := hu_zero_outside j hjS
      have hw0 : w j = 0 := le_antisymm ((hw_le_u j).trans_eq huj) (hw_nonneg j)
      exact norm_eq_zero.mp hw0
    have hp_sum : ∑ j ∈ S, p j = 1 := by
      dsimp only [p]
      rw [← Finset.sum_div]
      have hsum_all : ∑ j ∈ S, B i j * u j = ∑ j : Fin m, B i j * u j := by
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        rw [hu_zero_outside j hjS, mul_zero]
      rw [hsum_all]
      have hBui : ∑ j : Fin m, B i j * u j = u i := by
        simpa [Matrix.mulVec_apply, dotProduct] using congr_fun hBu i
      rw [hBui, div_self hui.ne']
    let w₀ : ℂ := μ * z i
    have hw₀_conv : w₀ = ∑ j ∈ S, (p j : ℂ) * z j := by
      have huiC : (u i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hui.ne'
      apply mul_right_cancel₀ huiC
      have hlhs : w₀ * (u i : ℂ) = μ * v i := by
        dsimp only [w₀, z]
        simp only [hui, ↓reduceIte, mul_assoc, div_mul_cancel₀ _ huiC]
      have hrhs : (∑ j ∈ S, (p j : ℂ) * z j) * (u i : ℂ) =
          ∑ j : Fin m, (B i j : ℂ) * v j := by
        rw [Finset.sum_mul]
        have h1 : ∑ j ∈ S, (p j : ℂ) * z j * (u i : ℂ) = ∑ j ∈ S, (B i j : ℂ) * v j := by
          refine Finset.sum_congr rfl fun j hjS ↦ ?_
          have huj : 0 < u j := (Finset.mem_filter.mp hjS).2
          have hujC : (u j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huj.ne'
          dsimp only [p, z]
          simp only [huj, ↓reduceIte]
          push_cast
          field_simp [huiC, hujC]
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        rw [hv_zero_outside j hjS, mul_zero]
      have heigi := congr_fun heig i
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul] at heigi
      rw [hlhs, hrhs, heigi]
    have hw₀_norm : ‖w₀‖ = R := by
      dsimp only [w₀]
      rw [norm_mul, hμ, one_mul, hzi]
    have hw₀_nsq : Complex.normSq w₀ = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hw₀_norm]
    have hre_conv : w₀.re = ∑ j ∈ S, p j * (z j).re := by
      rw [hw₀_conv, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have him_conv : w₀.im = ∑ j ∈ S, p j * (z j).im := by
      rw [hw₀_conv, Complex.im_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hquad_le : ∑ j ∈ S, p j * Complex.normSq (z j - w₀) ≤ 0 := by
      have hterm : ∀ j ∈ S,
          p j * Complex.normSq (z j - w₀) ≤
            p j * (2 * R ^ 2 - 2 * ((z j).re * w₀.re + (z j).im * w₀.im)) := by
        intro j hjS
        refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg j hjS)
        have hzj_le : Complex.normSq (z j) ≤ R ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hi₀_max j hjS) 2
        have hexp : Complex.normSq (z j - w₀) =
            Complex.normSq (z j) + Complex.normSq w₀ -
              2 * ((z j).re * w₀.re + (z j).im * w₀.im) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          ring
        rw [hexp, hw₀_nsq]
        linarith
      have hpt : ∀ j : Fin m,
          p j * (2 * R ^ 2 - 2 * ((z j).re * w₀.re + (z j).im * w₀.im)) =
            p j * (2 * R ^ 2) - p j * (z j).re * (2 * w₀.re) -
              p j * (z j).im * (2 * w₀.im) := fun _ ↦ by ring
      calc
        ∑ j ∈ S, p j * Complex.normSq (z j - w₀)
          ≤ ∑ j ∈ S, p j * (2 * R ^ 2 - 2 * ((z j).re * w₀.re + (z j).im * w₀.im)) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ S, p j) * (2 * R ^ 2) - (∑ j ∈ S, p j * (z j).re) * (2 * w₀.re) -
              (∑ j ∈ S, p j * (z j).im) * (2 * w₀.im) := by
            simp_rw [hpt, Finset.sum_sub_distrib]
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = 2 * R ^ 2 - 2 * Complex.normSq w₀ := by
            rw [hp_sum, ← hre_conv, ← him_conv, Complex.normSq_apply]; ring
        _ = 0 := by rw [hw₀_nsq]; ring
    have hquad_zero : ∀ j ∈ S, p j * Complex.normSq (z j - w₀) = 0 := by
      have hsum_nonneg : 0 ≤ ∑ j ∈ S, p j * Complex.normSq (z j - w₀) :=
        Finset.sum_nonneg fun j hjS ↦ mul_nonneg (hp_nonneg j hjS) (Complex.normSq_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j hjS ↦
        mul_nonneg (hp_nonneg j hjS) (Complex.normSq_nonneg _)).mp
        (le_antisymm hquad_le hsum_nonneg)
    have hex_p : ∃ j ∈ S, p j ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ j ∈ S, p j = 0 := Finset.sum_eq_zero hall0
      linarith [hp_sum]
    obtain ⟨j, hjS, hpj_ne⟩ := hex_p
    have hnsq0 : Complex.normSq (z j - w₀) = 0 :=
      (mul_eq_zero.mp (hquad_zero j hjS)).resolve_left hpj_ne
    have hzj_eq : z j = w₀ := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnsq0)
    exact ⟨j, hjS, by rw [hzj_eq, hw₀_norm], hzj_eq⟩
  let T := {i : Fin m // i ∈ S ∧ ‖z i‖ = R}
  let t₀ : T := ⟨i₀, hi₀S, rfl⟩
  choose nextIdx hnextS hnextNorm hnextEq using
    fun t : T ↦ hstep_T t.val t.property.1 t.property.2
  let next : T → T := fun t ↦ ⟨nextIdx t, hnextS t, hnextNorm t⟩
  have hiter : ∀ r : ℕ, z (next^[r] t₀).val = μ ^ r * z t₀.val := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', hnextEq, ih, pow_succ']
      ring
  obtain ⟨a, b, hab_ne, hmap_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (m + 1) ↦ (next^[r.val] t₀).val) (by simp)
  have hex_lt : ∃ a' b' : Fin (m + 1), a'.val < b'.val ∧
      (next^[a'.val] t₀).val = (next^[b'.val] t₀).val := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a, b, hlt, hmap_eq⟩
    · exact absurd (Fin.ext heq) hab_ne
    · exact ⟨b, a, hgt, hmap_eq.symm⟩
  obtain ⟨a', b', hlt, heq_idx⟩ := hex_lt
  refine ⟨b'.val - a'.val, by omega, by omega, ?_⟩
  have hza_ne : z (next^[a'.val] t₀).val ≠ 0 := by
    rw [← norm_pos_iff, (next^[a'.val] t₀).property.2]
    exact hR_pos
  have hpow_eq :
      μ ^ (b'.val - a'.val) * z (next^[a'.val] t₀).val = 1 * z (next^[a'.val] t₀).val := by
    calc
      μ ^ (b'.val - a'.val) * z (next^[a'.val] t₀).val
        = μ ^ (b'.val - a'.val) * (μ ^ a'.val * z t₀.val) := by rw [hiter a'.val]
      _ = μ ^ (b'.val - a'.val + a'.val) * z t₀.val := by rw [← mul_assoc, ← pow_add]
      _ = μ ^ b'.val * z t₀.val := by rw [show b'.val - a'.val + a'.val = b'.val by omega]
      _ = z (next^[b'.val] t₀).val := (hiter b'.val).symm
      _ = 1 * z (next^[a'.val] t₀).val := by rw [← heq_idx, one_mul]
  exact mul_right_cancel₀ hza_ne hpow_eq

/-- Damped cosine impulse response $g_t = \rho^t \bigl(1 + \cos(2\pi \omega t)\bigr)$ at decay
factor $\rho \in \mathbb{R}$ and normalized frequency $\omega \in \mathbb{R}$. -/
noncomputable def irrationalCosineImpulse (ρ ω : ℝ) (t : ℕ) : ℝ :=
  ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ)))

/-- Function-level definitional identity for `PositiveSystem.irrationalCosineImpulse`. -/
theorem irrationalCosineImpulse_def (ρ ω : ℝ) :
    irrationalCosineImpulse ρ ω =
      fun t : ℕ ↦ ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ))) := by
  rfl

@[simp, grind =]
lemma irrationalCosineImpulse_apply (ρ ω : ℝ) (t : ℕ) :
    irrationalCosineImpulse ρ ω t =
      ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ))) := by
  rfl

/-- Coordinatewise nonnegativity of `irrationalCosineImpulse ρ ω` for $\rho \ge 0$. -/
theorem irrationalCosineImpulse_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ω : ℝ) (t : ℕ) :
    0 ≤ irrationalCosineImpulse ρ ω t := by
  rw [irrationalCosineImpulse_apply]
  exact mul_nonneg (pow_nonneg hρ0 t) (by linarith [Real.neg_one_le_cos (2 * Real.pi * ω * t)])

/-- Summability in $\ell^1(\mathbb{N})$ of `irrationalCosineImpulse ρ ω` for $0 \le \rho < 1$. -/
theorem memℓp_irrationalCosineImpulse {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ω : ℝ) :
    Memℓp (irrationalCosineImpulse ρ ω) 1 := by
  rw [memℓp_one_iff_summable_abs']
  have hgeom : Summable fun t : ℕ ↦ 2 * ρ ^ t :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hgeom
  rw [abs_of_nonneg (irrationalCosineImpulse_nonneg hρ0 ω t), irrationalCosineImpulse_apply]
  have hcos : 1 + Real.cos (2 * Real.pi * ω * (t : ℝ)) ≤ 2 := by
    linarith [Real.cos_le_one (2 * Real.pi * ω * (t : ℝ))]
  calc
    ρ ^ t * (1 + Real.cos (2 * Real.pi * ω * (t : ℝ)))
      ≤ ρ ^ t * 2 := mul_le_mul_of_nonneg_left hcos (pow_nonneg hρ0 t)
    _ = 2 * ρ ^ t := mul_comm _ _

/-- External positivity of `irrationalCosineImpulse ρ ω` for $0 \le \rho < 1$. -/
theorem isExternallyPositive_irrationalCosineImpulse {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ω : ℝ) :
    IsExternallyPositive (irrationalCosineImpulse ρ ω) :=
  (isExternallyPositive_iff_nonneg
    ⟨irrationalCosineImpulse ρ ω, memℓp_irrationalCosineImpulse hρ0 hρ1 ω⟩).mpr
    (irrationalCosineImpulse_nonneg hρ0 ω)

/-- Finite Hankel rank of `irrationalCosineImpulse ρ ω`, witnessed by its third-order constant-
coefficient linear recurrence. -/
theorem hasFiniteHankelRank_irrationalCosineImpulse (ρ ω : ℝ) :
    HasFiniteHankelRank (irrationalCosineImpulse ρ ω) := by
  rw [hasFiniteHankelRank_iff_exists_recurrence]
  let θ : ℝ := 2 * Real.pi * ω
  let c : ℝ := Real.cos θ
  let coeff : Fin 3 → ℝ := fun k ↦
    match k.val with
    | 0 => -ρ ^ 3
    | 1 => ρ ^ 2 * (2 * c + 1)
    | _ => -ρ * (1 + 2 * c)
  refine ⟨3, by omega, coeff, fun t ↦ ?_⟩
  rw [Fin.sum_univ_three]
  dsimp only [coeff, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [irrationalCosineImpulse_apply]
  have hcheb : ∀ s : ℝ,
      Real.cos (θ * (s + 2)) - 2 * c * Real.cos (θ * (s + 1)) + Real.cos (θ * s) = 0 := by
    intro s
    have h1 : θ * (s + 2) = θ * (s + 1) + θ := by ring
    have h2 : θ * s = θ * (s + 1) - θ := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    dsimp only [c]
    ring
  have hc1 := hcheb ((t + 1 : ℕ) : ℝ)
  have hc2 := hcheb ((t + 2 : ℕ) : ℝ)
  have ha0 : 2 * Real.pi * ω * ((t + 0 + 1 : ℕ) : ℝ) = θ * ((t + 1 : ℕ) : ℝ) := by dsimp [θ]
  have ha1 : 2 * Real.pi * ω * ((t + 1 + 1 : ℕ) : ℝ) = θ * (((t + 1 : ℕ) : ℝ) + 1) := by
    dsimp [θ]; push_cast; ring
  have ha2 : 2 * Real.pi * ω * ((t + 2 + 1 : ℕ) : ℝ) = θ * (((t + 2 : ℕ) : ℝ) + 1) := by
    dsimp [θ]; push_cast; ring
  have ha2' : θ * (((t + 1 : ℕ) : ℝ) + 2) = θ * (((t + 2 : ℕ) : ℝ) + 1) := by push_cast; ring
  have ha1' : θ * ((t + 2 : ℕ) : ℝ) = θ * (((t + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
  have ha3 : 2 * Real.pi * ω * ((t + 3 + 1 : ℕ) : ℝ) = θ * (((t + 2 : ℕ) : ℝ) + 2) := by
    dsimp [θ]; push_cast; ring
  rw [ha2'] at hc1
  rw [ha1'] at hc2
  rw [ha0, ha1, ha2, ha3]
  have hp1 : ρ ^ (t + 1 + 1) = ρ * ρ ^ (t + 0 + 1) := by simp [pow_succ']
  have hp2 : ρ ^ (t + 2 + 1) = ρ ^ 2 * ρ ^ (t + 0 + 1) := by ring
  have hp3 : ρ ^ (t + 3 + 1) = ρ ^ 3 * ρ ^ (t + 0 + 1) := by ring
  rw [hp1, hp2, hp3]
  linear_combination ρ ^ 3 * ρ ^ (t + 0 + 1) * hc2 - ρ ^ 3 * ρ ^ (t + 0 + 1) * hc1

private lemma tendsto_inv_succ_mul_const (C : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * C) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 1)
  simpa using h1.mul_const C

private lemma cesaro_geom_tendsto_zero {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), z ^ (t + 1))
      Filter.atTop (nhds 0) := by
  have hsub_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have hpos_sub : 0 < ‖1 - z‖ := norm_pos_iff.mpr hsub_ne
  have hgeom_bound : ∀ k : ℕ, ‖∑ t ∈ Finset.range (k + 1), z ^ (t + 1)‖ ≤ 2 / ‖1 - z‖ := by
    intro k
    have hid : (1 - z) * ∑ t ∈ Finset.range (k + 1), z ^ (t + 1) = z * (1 - z ^ (k + 1)) := by
      induction k with
      | zero => simp; ring
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hnorm := congr_arg norm hid
    rw [norm_mul, norm_mul, hz_norm, one_mul] at hnorm
    have hle2 : ‖1 - z ^ (k + 1)‖ ≤ 2 := by
      calc
        ‖1 - z ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (k + 1)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, norm_pow, hz_norm, one_pow]
        _ = 2 := by norm_num
    exact (le_div_iff₀' hpos_sub).mpr (hnorm.le.trans hle2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (2 / ‖1 - z‖))
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_inv_succ_mul_const _)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hgeom_bound k) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma exp_two_pi_mul_ne_one_of_irrational {ω : ℝ} (hω : Irrational ω) {k : ℕ}
    (hk : 1 ≤ k) :
    Complex.exp (((2 * Real.pi * ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨q, hq⟩ := hexp
  have hpiI_ne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcancel : ((ω * (k : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
    apply mul_right_cancel₀ hpiI_ne
    calc
      ((ω * (k : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)
        = ((2 * Real.pi * ω * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (q : ℂ) * (2 * ↑Real.pi * Complex.I) := hq
      _ = (q : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by ring
  have hreal : ω * (k : ℝ) = (q : ℝ) := by exact_mod_cast hcancel
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : ω = (q : ℝ) / ((k : ℤ) : ℝ) := by
    push_cast
    exact eq_div_of_mul_eq hk_ne hreal
  exact hω.ne_rational q (k : ℤ) hrat

/-- **Irrational-Frequency Cosine Non-Positivity Theorem**: for any $\rho > 0$ and any irrational
normalized frequency $\omega \in \mathbb{R}$, `irrationalCosineImpulse ρ ω` is *not* internally
positive (in particular, for $\rho \in (0, 1)$, despite belonging to $\ell^1(\mathbb{N})$, being
externally positive, and having finite Hankel rank). -/
theorem not_isInternallyPositive_irrationalCosine {ρ ω : ℝ} (hρ0 : 0 < ρ)
    (hω : Irrational ω) :
    ¬ IsInternallyPositive (irrationalCosineImpulse ρ ω) := by
  classical
  intro hg
  obtain ⟨_, n, S, hS, himp⟩ :=
    (isInternallyPositive_iff_exists_entrywiseNonneg (irrationalCosineImpulse ρ ω)).mp hg
  obtain ⟨hA, hb, hc, _⟩ := (isEntrywiseNonneg_iff S).mp hS
  let B : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • S.A
  have hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hρ0.le) (hA i j)
  have hBt_b_nonneg : ∀ (t : ℕ) (i : Fin n), 0 ≤ ((B ^ t) *ᵥ S.b) i := fun t i ↦ by
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_pow_entry hB_nonneg t i j) (hb j)
  have hBT_nonneg : ∀ i j : Fin n, 0 ≤ Bᵀ i j := fun i j ↦ hB_nonneg j i
  have hBTt_c_nonneg : ∀ (s : ℕ) (i : Fin n), 0 ≤ ((Bᵀ ^ s) *ᵥ S.c) i := fun s i ↦ by
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_pow_entry hBT_nonneg s i j) (hc j)
  have hcBtb : ∀ t : ℕ,
      S.c ⬝ᵥ ((B ^ t) *ᵥ S.b) = ρ * (1 + Real.cos (2 * Real.pi * ω * ((t + 1 : ℕ) : ℝ))) := by
    intro t
    have hpow : B ^ t = (ρ⁻¹) ^ t • (S.A ^ t) := smul_pow _ _ _
    have ht := congr_fun himp (t + 1)
    rw [LinearStateSpace.impulseResponse_succ, irrationalCosineImpulse_apply] at ht
    rw [hpow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ht, pow_succ', inv_pow]
    field_simp [hρ0.ne']
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦
    (∃ r : ℕ, 0 < ((B ^ r) *ᵥ S.b) i) ∧ (∃ s : ℕ, 0 < ((Bᵀ ^ s) *ᵥ S.c) i)
  have hI_fwd : ∀ u ∈ I, ∀ v ∉ I, ∀ t : ℕ, B u v * ((B ^ t) *ᵥ S.b) v = 0 := by
    intro u hu v hv t
    by_contra hne
    have hBuv : 0 < B u v :=
      lt_of_le_of_ne (hB_nonneg u v) (fun h0 ↦ hne (by rw [← h0, zero_mul]))
    have hBv : 0 < ((B ^ t) *ᵥ S.b) v :=
      lt_of_le_of_ne (hBt_b_nonneg t v) (fun h0 ↦ hne (by rw [← h0, mul_zero]))
    obtain ⟨_, s, hs⟩ := (Finset.mem_filter.mp hu).2
    have hBTv : 0 < ((Bᵀ ^ (s + 1)) *ᵥ S.c) v := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
      refine lt_of_lt_of_le (mul_pos hBuv hs) ?_
      exact Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (hBT_nonneg v w) (hBTt_c_nonneg s w)) (Finset.mem_univ u)
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨t, hBv⟩, ⟨s + 1, hBTv⟩⟩)
  have hI_bwd : ∀ v ∈ I, ∀ u ∉ I, ∀ s : ℕ, Bᵀ v u * ((Bᵀ ^ s) *ᵥ S.c) u = 0 := by
    intro v hv u hu s
    by_contra hne
    have hBuv : 0 < B u v :=
      lt_of_le_of_ne (hB_nonneg u v) (fun h0 ↦ hne (by simp [Matrix.transpose_apply, ← h0]))
    have hBu : 0 < ((Bᵀ ^ s) *ᵥ S.c) u :=
      lt_of_le_of_ne (hBTt_c_nonneg s u) (fun h0 ↦ hne (by rw [← h0, mul_zero]))
    obtain ⟨⟨r, hr⟩, _⟩ := (Finset.mem_filter.mp hv).2
    have hBru : 0 < ((B ^ (r + 1)) *ᵥ S.b) u := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
      refine lt_of_lt_of_le (mul_pos hBuv hr) ?_
      exact Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (hB_nonneg u w) (hBt_b_nonneg r w)) (Finset.mem_univ v)
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨r + 1, hBru⟩, ⟨s, hBu⟩⟩)
  let m : ℕ := I.card
  let e : Fin m ≃ {i : Fin n // i ∈ I} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let B₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ B (e i).val (e j).val
  let b₀ : Fin m → ℝ := fun i ↦ S.b (e i).val
  let c₀ : Fin m → ℝ := fun i ↦ S.c (e i).val
  have hB₀_nonneg : ∀ i j : Fin m, 0 ≤ B₀ i j := fun i j ↦ hB_nonneg (e i).val (e j).val
  have hB₀T_nonneg : ∀ i j : Fin m, 0 ≤ B₀ᵀ i j := fun i j ↦ hB₀_nonneg j i
  have hB₀b_eq : ∀ (t : ℕ) (i : Fin m), ((B₀ ^ t) *ᵥ b₀) i = ((B ^ t) *ᵥ S.b) (e i).val := by
    intro t
    induction t with
    | zero => intro i; simp [b₀]
    | succ t ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct]
      simp only [Matrix.row_apply, B₀, Matrix.of_apply, ih]
      rw [e.sum_comp
            (fun x : {k : Fin n // k ∈ I} ↦ B (e i).val x.val * ((B ^ t) *ᵥ S.b) x.val),
        Finset.sum_coe_sort I (fun k ↦ B (e i).val k * ((B ^ t) *ᵥ S.b) k)]
      exact Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦
        hI_fwd (e i).val (e i).property v hv t
  have hB₀Tc_eq : ∀ (s : ℕ) (i : Fin m), ((B₀ᵀ ^ s) *ᵥ c₀) i = ((Bᵀ ^ s) *ᵥ S.c) (e i).val := by
    intro s
    induction s with
    | zero => intro i; simp [c₀]
    | succ s ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct]
      simp only [Matrix.row_apply, Matrix.transpose_apply, B₀, Matrix.of_apply, ih]
      rw [e.sum_comp
            (fun x : {k : Fin n // k ∈ I} ↦ B x.val (e i).val * ((Bᵀ ^ s) *ᵥ S.c) x.val),
        Finset.sum_coe_sort I (fun k ↦ B k (e i).val * ((Bᵀ ^ s) *ᵥ S.c) k)]
      exact Finset.sum_subset (Finset.subset_univ I) fun u _ hu ↦
        hI_bwd (e i).val (e i).property u hu s
  have hc₀B₀b : ∀ t : ℕ,
      c₀ ⬝ᵥ ((B₀ ^ t) *ᵥ b₀) = ρ * (1 + Real.cos (2 * Real.pi * ω * ((t + 1 : ℕ) : ℝ))) := by
    intro t
    rw [← hcBtb t, dotProduct, dotProduct]
    simp only [c₀, hB₀b_eq]
    rw [e.sum_comp (fun x : {k : Fin n // k ∈ I} ↦ S.c x.val * ((B ^ t) *ᵥ S.b) x.val),
      Finset.sum_coe_sort I (fun k ↦ S.c k * ((B ^ t) *ᵥ S.b) k)]
    refine Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦ ?_
    by_contra hne
    have hcv : 0 < S.c v := lt_of_le_of_ne (hc v) (fun h0 ↦ hne (by rw [← h0, zero_mul]))
    have hBv : 0 < ((B ^ t) *ᵥ S.b) v :=
      lt_of_le_of_ne (hBt_b_nonneg t v) (fun h0 ↦ hne (by rw [← h0, mul_zero]))
    have hc0 : 0 < ((Bᵀ ^ 0) *ᵥ S.c) v := by simpa using hcv
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨t, hBv⟩, ⟨0, hc0⟩⟩)
  have hB₀_entry_bdd : ∀ i j : Fin m, ∃ M_ij : ℝ, 0 ≤ M_ij ∧ ∀ t : ℕ, (B₀ ^ t) i j ≤ M_ij := by
    intro i j
    obtain ⟨⟨r, hr⟩, _⟩ := (Finset.mem_filter.mp (e j).property).2
    obtain ⟨_, s, hs⟩ := (Finset.mem_filter.mp (e i).property).2
    rw [← hB₀b_eq r j] at hr
    rw [← hB₀Tc_eq s i] at hs
    refine ⟨2 * ρ / (((B₀ᵀ ^ s) *ᵥ c₀) i * ((B₀ ^ r) *ᵥ b₀) j),
      div_nonneg (by positivity) (mul_nonneg hs.le hr.le), fun t ↦ ?_⟩
    rw [le_div_iff₀ (mul_pos hs hr)]
    have htot : c₀ ⬝ᵥ ((B₀ ^ (s + t + r)) *ᵥ b₀) ≤ 2 * ρ := by
      rw [hc₀B₀b]
      have hcos := Real.cos_le_one (2 * Real.pi * ω * ((s + t + r + 1 : ℕ) : ℝ))
      nlinarith
    refine le_trans ?_ htot
    have hsplit : c₀ ⬝ᵥ ((B₀ ^ (s + t + r)) *ᵥ b₀) =
        ((B₀ᵀ ^ s) *ᵥ c₀) ⬝ᵥ ((B₀ ^ t) *ᵥ ((B₀ ^ r) *ᵥ b₀)) := by
      rw [pow_add, pow_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.transpose_pow, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hsplit, dotProduct]
    have hB₀b_nn : ∀ u : Fin m, 0 ≤ ((B₀ ^ r) *ᵥ b₀) u := fun u ↦ by
      rw [hB₀b_eq]
      exact hBt_b_nonneg r (e u).val
    have hB₀Tc_nn : ∀ u : Fin m, 0 ≤ ((B₀ᵀ ^ s) *ᵥ c₀) u := fun u ↦ by
      rw [hB₀Tc_eq]
      exact hBTt_c_nonneg s (e u).val
    have hi_le := Finset.single_le_sum
      (f := fun u : Fin m ↦ ((B₀ᵀ ^ s) *ᵥ c₀) u * ((B₀ ^ t) *ᵥ ((B₀ ^ r) *ᵥ b₀)) u)
      (fun u _ ↦ mul_nonneg (hB₀Tc_nn u)
        (by
          rw [Matrix.mulVec_apply, dotProduct]
          exact Finset.sum_nonneg fun w _ ↦
            mul_nonneg (nonneg_pow_entry hB₀_nonneg t u w) (hB₀b_nn w)))
      (Finset.mem_univ i)
    refine le_trans ?_ hi_le
    rw [Matrix.mulVec_apply, dotProduct]
    have hj_le := Finset.single_le_sum
      (f := fun w : Fin m ↦ (B₀ ^ t) i w * ((B₀ ^ r) *ᵥ b₀) w)
      (fun w _ ↦ mul_nonneg (nonneg_pow_entry hB₀_nonneg t i w) (hB₀b_nn w))
      (Finset.mem_univ j)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hj_le hs.le)
  choose M_ij hM_ij_nonneg hM_ij using fun i j : Fin m ↦ hB₀_entry_bdd i j
  let M_unif : ℝ := ∑ p : Fin m, ∑ q : Fin m, M_ij p q
  have hM_unif : ∀ (t : ℕ) (i j : Fin m), (B₀ ^ t) i j ≤ M_unif := fun t i j ↦ by
    refine (hM_ij i j t).trans ?_
    refine le_trans
      (Finset.single_le_sum (fun q _ ↦ hM_ij_nonneg i q) (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hM_ij_nonneg p q) (Finset.mem_univ i)
  have hB₀_bdd : ∃ M : ℝ, ∀ t : ℕ, ∀ i j : Fin m, (B₀ ^ t) i j ≤ M := ⟨M_unif, hM_unif⟩
  let M' : ℝ := max M_unif 0
  let K_b : ℝ := ∑ j : Fin m, M' * b₀ j
  have hKb_nonneg : 0 ≤ K_b :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_max_right _ _) (hb (e j).val)
  have hB₀b_le : ∀ (t : ℕ) (i : Fin m), ‖(((B₀ ^ t) *ᵥ b₀) i : ℂ)‖ ≤ K_b := by
    intro t i
    have hnn : 0 ≤ ((B₀ ^ t) *ᵥ b₀) i := by
      rw [hB₀b_eq]
      exact hBt_b_nonneg t (e i).val
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right ((hM_unif t i j).trans (le_max_left _ _)) (hb (e j).val)
  let μ : ℂ := Complex.exp (((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I)
  let ζ : ℂ := μ⁻¹
  have hμ_norm : ‖μ‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ω)
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, hμ_norm]
  have hμ_ne_zero : μ ≠ 0 := Complex.exp_ne_zero _
  have hμ_ne_one : μ ≠ 1 := by
    simpa [μ] using exp_two_pi_mul_ne_one_of_irrational hω (le_rfl : 1 ≤ 1)
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    exact hμ_ne_one (inv_eq_one.mp h1)
  have hζ2_ne_one : ζ ^ 2 ≠ 1 := by
    intro h1
    have hμ2 : μ ^ 2 = 1 := by
      dsimp only [ζ] at h1
      rw [inv_pow] at h1
      exact inv_eq_one.mp h1
    have hexp2 : Complex.exp (((2 * Real.pi * ω * ((2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← hμ2, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    exact exp_two_pi_mul_ne_one_of_irrational hω (by omega : 1 ≤ 2) hexp2
  let vSeq : ℕ → Fin m → ℂ := fun k i ↦
    ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)
  have hvSeq_mem : ∀ k : ℕ, vSeq k ∈ Metric.closedBall (0 : Fin m → ℂ) K_b := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hKb_nonneg]
    intro i
    dsimp only [vSeq]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)‖ ≤
        ((k + 1 : ℕ) : ℝ) * K_b := by
      calc
        ‖∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)‖
          ≤ ∑ t ∈ Finset.range (k + 1), ‖ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.range (k + 1), K_b := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
            exact hB₀b_le t i
        _ = ((k + 1 : ℕ) : ℝ) * K_b := by simp
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    exact (inv_mul_le_iff₀ hk_pos).mpr hsum_le
  obtain ⟨v, _, φ, hφ_mono, hv_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hvSeq_mem
  have hdiff_zero : Filter.Tendsto
      (fun k : ℕ ↦ (B₀.map Complex.ofReal) *ᵥ vSeq k - μ • vSeq k)
      Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have htele : ∀ k : ℕ,
        ((B₀.map Complex.ofReal) *ᵥ vSeq k - μ • vSeq k) i =
          ((k + 1 : ℕ) : ℂ)⁻¹ *
            (ζ ^ (k + 1) * (((B₀ ^ (k + 1)) *ᵥ b₀) i : ℂ) - (b₀ i : ℂ)) := by
      intro k
      have hmap_mv : ((B₀.map Complex.ofReal) *ᵥ vSeq k) i =
          ∑ j : Fin m, (B₀ i j : ℂ) * vSeq k j := by
        simp [Matrix.mulVec_apply, dotProduct]
      rw [Pi.sub_apply, hmap_mv, Pi.smul_apply, smul_eq_mul]
      dsimp only [vSeq]
      have hlhs : (∑ j : Fin m, (B₀ i j : ℂ) *
            (((k + 1 : ℕ) : ℂ)⁻¹ *
              ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) j : ℂ))) =
          ((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ (t + 1)) *ᵥ b₀) i : ℂ) := by
        have hcomm_inv : ∀ j : Fin m,
            (B₀ i j : ℂ) * (((k + 1 : ℕ) : ℂ)⁻¹ *
                ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) j : ℂ)) =
              ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1),
                (B₀ i j : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) j : ℂ)) := fun j ↦ by
          rw [← mul_assoc, mul_comm (B₀ i j : ℂ) (((k + 1 : ℕ) : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
        simp_rw [hcomm_inv]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ' B₀, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.row_apply]; ring
      have hrhs : μ * (((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) =
          ((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ t * (((B₀ ^ t) *ᵥ b₀) i : ℂ) := by
        rw [← mul_assoc, mul_comm μ, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hμζ : μ * ζ ^ (t + 1) = ζ ^ t := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ_ne_zero, one_mul]
        rw [← mul_assoc, hμζ]
      rw [hlhs, hrhs, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub (fun t : ℕ ↦ ζ ^ t * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) (k + 1)]
      simp
    simp_rw [htele]
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (K_b + ‖(b₀ i : ℂ)‖))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_inv_succ_mul_const _)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      ‖ζ ^ (k + 1) * (((B₀ ^ (k + 1)) *ᵥ b₀) i : ℂ) - (b₀ i : ℂ)‖
        ≤ ‖ζ ^ (k + 1) * (((B₀ ^ (k + 1)) *ᵥ b₀) i : ℂ)‖ + ‖(b₀ i : ℂ)‖ := norm_sub_le _ _
      _ ≤ K_b + ‖(b₀ i : ℂ)‖ := by
          rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; linarith [hB₀b_le (k + 1) i]
  have heig : (B₀.map Complex.ofReal) *ᵥ v = μ • v := by
    have h1 : Filter.Tendsto
        (fun j : ℕ ↦ (B₀.map Complex.ofReal) *ᵥ vSeq (φ j) - μ • vSeq (φ j))
        Filter.atTop (nhds ((B₀.map Complex.ofReal) *ᵥ v - μ • v)) := by
      rw [tendsto_pi_nhds]; intro i
      simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        Matrix.map_apply]
      exact (tendsto_finsetSum Finset.univ fun l _ ↦
        (tendsto_pi_nhds.mp hv_lim l).const_mul _).sub ((tendsto_pi_nhds.mp hv_lim i).const_smul μ)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 (hdiff_zero.comp hφ_mono.tendsto_atTop))
  have hread_lim : Filter.Tendsto
      (fun k : ℕ ↦ ∑ i : Fin m, (c₀ i : ℂ) * vSeq k i)
      Filter.atTop (nhds ((ρ / 2 : ℝ) : ℂ)) := by
    have hexpand : ∀ k : ℕ, (∑ i : Fin m, (c₀ i : ℂ) * vSeq k i) =
        ((ρ / 2 : ℝ) : ℂ) +
          (ρ : ℂ) * (((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1)) +
          ((ρ / 2 : ℝ) : ℂ) *
            (((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), (ζ ^ 2) ^ (t + 1)) := by
      intro k
      dsimp only [vSeq]
      have hcomm_c : ∀ i : Fin m,
          (c₀ i : ℂ) * (((k + 1 : ℕ) : ℂ)⁻¹ *
              ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) =
            ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1),
              (c₀ i : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) := fun i ↦ by
        rw [← mul_assoc, mul_comm (c₀ i : ℂ) (((k + 1 : ℕ) : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
      simp_rw [hcomm_c]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ t : ℕ,
          (∑ i : Fin m, (c₀ i : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ))) =
            ((ρ / 2 : ℝ) : ℂ) + (ρ : ℂ) * ζ ^ (t + 1) + ((ρ / 2 : ℝ) : ℂ) * (ζ ^ 2) ^ (t + 1) := by
        intro t
        have hdot : (∑ i : Fin m, (c₀ i : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ))) =
            ζ ^ (t + 1) * ((c₀ ⬝ᵥ ((B₀ ^ t) *ᵥ b₀) : ℝ) : ℂ) := by
          rw [dotProduct]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hdot, hc₀B₀b t]
        have hμt : μ ^ (t + 1) =
            Complex.exp (((2 * Real.pi * ω * ((t + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [μ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        have hζt : ζ ^ (t + 1) =
            Complex.exp (-(((2 * Real.pi * ω * ((t + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) := by
          dsimp only [ζ]; rw [inv_pow, hμt, ← Complex.exp_neg]
        have heuler : 2 * (Real.cos (2 * Real.pi * ω * ((t + 1 : ℕ) : ℝ)) : ℂ) =
            μ ^ (t + 1) + ζ ^ (t + 1) := by
          rw [hμt, hζt, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
            Complex.sin_neg, ← Complex.ofReal_cos]; ring
        have hcosC : (Real.cos (2 * Real.pi * ω * ((t + 1 : ℕ) : ℝ)) : ℂ) =
            2⁻¹ * (μ ^ (t + 1) + ζ ^ (t + 1)) := by linear_combination (1 / 2 : ℂ) * heuler
        simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, hcosC]
        have hζμ : ζ ^ (t + 1) * μ ^ (t + 1) = 1 := by
          dsimp only [ζ]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (t + 1) hμ_ne_zero)]
        have hζζ : ζ ^ (t + 1) * ζ ^ (t + 1) = (ζ ^ 2) ^ (t + 1) := by ring
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination (ρ / 2 : ℂ) * hζμ + (ρ / 2 : ℂ) * hζζ
      simp_rw [hinner]
      have hkC_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hkC_ne]
    simp_rw [hexpand]
    have h1 := (cesaro_geom_tendsto_zero hζ_norm hζ_ne_one).const_mul (ρ : ℂ)
    have hζ2_norm : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
    have h2 := (cesaro_geom_tendsto_zero hζ2_norm hζ2_ne_one).const_mul ((ρ / 2 : ℝ) : ℂ)
    simpa using (tendsto_const_nhds (x := ((ρ / 2 : ℝ) : ℂ)).add h1).add h2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsub1 := hread_lim.comp hφ_mono.tendsto_atTop
    have hsub2 : Filter.Tendsto (fun j : ℕ ↦ ∑ i : Fin m, (c₀ i : ℂ) * vSeq (φ j) i)
        Filter.atTop (nhds (∑ i : Fin m, (c₀ i : ℂ) * v i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_pi_nhds.mp hv_lim i).const_mul _
    have heq := tendsto_nhds_unique hsub2 hsub1
    rw [hv0] at heq
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at heq
    have hρ0_eq : ρ / 2 = 0 := by exact_mod_cast heq.symm
    linarith
  obtain ⟨k, hk1, _, hμk⟩ := exists_pow_eq_one_of_nonneg_powerBounded_eigenvector B₀
    hB₀_nonneg hB₀_bdd hμ_norm hv_ne heig
  have hexpk : Complex.exp (((2 * Real.pi * ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← hμk]; dsimp only [μ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  exact exp_two_pi_mul_ne_one_of_irrational hω hk1 hexpk

/-- Strict inclusion of internally positive systems inside externally positive finite-Hankel-rank
$\ell^1(\mathbb{N})$ systems ($\mathcal{P} \subsetneq \underline{\mathcal{P}}$): there exists an
impulse response $g \in \ell^1(\mathbb{N})$ of finite Hankel rank that is externally positive but
not internally positive. -/
theorem exists_hasFiniteHankelRank_externallyPositive_not_internallyPositive :
    ∃ g : ℕ → ℝ,
      Memℓp g 1 ∧ HasFiniteHankelRank g ∧ IsExternallyPositive g ∧ ¬ IsInternallyPositive g := by
  refine ⟨irrationalCosineImpulse (1 / 2) (Real.sqrt 2),
    memℓp_irrationalCosineImpulse (by norm_num) (by norm_num) _,
    hasFiniteHankelRank_irrationalCosineImpulse _ _,
    isExternallyPositive_irrationalCosineImpulse (by norm_num) (by norm_num) _,
    not_isInternallyPositive_irrationalCosine (by norm_num) irrational_sqrt_two⟩

end PositiveSystem
